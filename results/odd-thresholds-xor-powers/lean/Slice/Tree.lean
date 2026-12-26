import Slice.Volume

/- Finite adaptive protocols. A rejection can be completed with an arbitrary
   output. A program prefix is a sequence of probes to reserved fresh keys. -/
namespace Slice

inductive Tree (K : Type) (n : Nat)
  | out (w : Word n)
  | ask (key : K) (next : Bool → Tree K n)

variable {n : Nat} {K : Type} [DecidableEq K]

abbrev Cache (K : Type) := K → Option Bool
def empty : Cache K := fun _ => none

def put (c : Cache K) (k : K) (b : Bool) : Cache K :=
  fun j => if j = k then some b else c j

def answer (a : K → Bool) : Tree K n → Word n
  | .out w => w
  | .ask k f => answer a (f (a k))

def path (a : K → Bool) : Tree K n → List K
  | .out _ => []
  | .ask k f => k :: path a (f (a k))

/-- Keys in first-occurrence order, with those already in the cache removed. -/
def fresh (c : Cache K) : List K → List K
  | [] => []
  | k :: ks => match c k with
    | some _ => fresh c ks
    | none => k :: fresh (put c k false) ks

theorem mem_fresh (j : K) (c : Cache K) (xs : List K) :
    j ∈ fresh c xs ↔ c j = none ∧ j ∈ xs := by
  induction xs generalizing c with
  | nil => simp [fresh]
  | cons k ks ih =>
    by_cases hj : j = k
    · subst j; cases hc : c k <;> simp [fresh, hc, ih]
    · cases hc : c k <;> simp [fresh, hc, ih, put, hj]

theorem fresh_nodup (c : Cache K) (xs : List K) : (fresh c xs).Nodup := by
  induction xs generalizing c with
  | nil => simp [fresh]
  | cons k ks ih =>
    cases hc : c k <;> simp [fresh, hc, ih, mem_fresh, put]

theorem fresh_eq (c d : Cache K) (h : ∀ j, c j = none ↔ d j = none) (xs : List K) :
    fresh c xs = fresh d xs := by
  induction xs generalizing c d with
  | nil => rfl
  | cons k ks ih =>
    by_cases hc : c k = none
    · simp only [fresh, hc, (h k).mp hc]
      rw [ih (put c k false) (put d k false) (by
        intro j; by_cases hj : j = k <;> simp [put, hj, h])]
    · have hd := mt (h k).mpr hc
      cases ec : c k <;> cases ed : d k <;> simp_all [fresh]
      exact ih c d h

def probes (a : K → Bool) (p : Tree K n) : Nat := (fresh empty (path a p)).length

/-- Maximal positive saving, over all consistent ways to answer the as yet
    unknown keys. A cached answer has only one legal continuation. -/
def gain (c : Cache K) (k : Nat) (y : Word n) : Tree K n → Nat
  | .out x => k - bits (volume n (dist x y))
  | .ask j f => match c j with
    | some b => gain c k y (f b)
    | none => max (gain (put c j false) (k-1) y (f false))
                  (gain (put c j true) (k-1) y (f true))

theorem gain_zero (p : Tree K n) (c : Cache K) (y : Word n) : gain c 0 y p = 0 := by
  induction p generalizing c with
  | out => simp [gain]
  | ask j f ih => cases e : c j <;> simp [gain, e, ih]

theorem gain_mass (p : Tree K n) (c : Cache K) (k : Nat) :
    total (fun y => gain c k y p) < 2^k := by
  induction p generalizing c k with
  | out x => exact leaf_mass x k
  | ask j f ih =>
    cases e : c j with
    | some b => simpa only [gain, e] using ih b c k
    | none =>
      cases k with
      | zero => simp [gain_zero, total_const]
      | succ k =>
        simp only [gain, e, Nat.add_sub_cancel, Nat.pow_succ]
        apply Nat.lt_of_le_of_lt (total_mono (g := fun y =>
          gain (put c j false) k y (f false) + gain (put c j true) k y (f true))
          (fun _ => Nat.max_le.mpr ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩))
        rw [total_add]
        have := ih false (put c j false) k
        have := ih true (put c j true) k
        omega

theorem observed (p : Tree K n) (a : K → Bool) (c : Cache K)
    (h : ∀ j b, c j = some b → a j = b) (k : Nat) (y : Word n) :
    k - ((fresh c (path a p)).length + bits (volume n (dist (answer a p) y))) ≤
      gain c k y p := by
  induction p generalizing c k with
  | out => simp [fresh, path, answer, gain]
  | ask j f ih =>
    cases e : c j with
    | some b => simpa only [gain, path, answer, fresh, e, h j b e] using ih b c h k
    | none =>
      have hp : ∀ i b, put c j (a j) i = some b → a i = b := by
        intro i b
        by_cases hi : i = j
        · simp [put, hi]
        · simpa [put, hi] using h i b
      have hh := ih (a j) (put c j (a j)) hp (k-1)
      have he := fresh_eq (put c j false) (put c j (a j)) (by
        intro i; by_cases hi : i = j <;> simp [put, hi]) (path a (f (a j)))
      simp only [path, answer, gain, fresh, e, he, List.length_cons]
      cases b : a j <;> rw [b] at hh <;> omega

end Slice
