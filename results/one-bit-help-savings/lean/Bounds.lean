import Sharing

namespace Sharing
open List
variable {X W : Type}

/-- A term for each subset of the coordinates. Select coordinate i to double
the threshold or skip it to multiply the coefficient by nᵢ - 2. -/
def bound : List Nat → Nat → Nat → Nat
  | [], c, s => c - s
  | n :: ns, c, s => (n - 2) * bound ns c s + bound ns (2*c) s

theorem bound_floor (ns : List Nat) (c s : Nat) :
    c * 2^ns.length - s ≤ bound ns c s := by
  induction ns generalizing c with
  | nil => simp [bound]
  | cons n ns ih =>
    rw [bound, length_cons, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 2,
      ← Nat.mul_assoc]
    exact Nat.le_trans (ih (2*c)) (Nat.le_add_left _ _)

theorem bound_mono (ns : List Nat) (c : Nat) {s t : Nat} (st : s ≤ t) :
    bound ns c t ≤ bound ns c s := by
  induction ns generalizing c with
  | nil => simp [bound]; omega
  | cons n ns ih =>
    simp only [bound]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (ih _)) (ih _)

theorem bound_pair (ns : List Nat) (c a b s : Nat) (h : a + b ≤ s) :
    bound ns (2*c) s ≤ bound ns c a + bound ns c b := by
  induction ns generalizing c with
  | nil => simp only [bound]; omega
  | cons n ns ih =>
    simp only [bound]
    have h1 := Nat.mul_le_mul_left (n-2) (ih c)
    rw [Nat.mul_add] at h1
    have h2 := ih (2*c)
    omega

theorem balanced_pair (ns : List Nat) (c a b : Nat) (ab : a ≤ b) (ba : b ≤ a+1) :
    bound ns (2*c) (a+b) = bound ns c a + bound ns c b := by
  induction ns generalizing c with
  | nil => simp only [bound]; omega
  | cons n ns ih =>
    simp only [bound, ih c, ih (2*c), Nat.mul_add]
    omega

theorem sum_lower (xs : List X) (f : X → Nat) (c : Nat)
    (h : ∀ x ∈ xs, c ≤ f x) : xs.length * c ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have a := h x (by simp)
    have b := ih fun y hy => h y (by simp [hy])
    rw [length_cons, Nat.succ_mul, map_cons, sum_cons]
    omega

theorem sum_mono (xs : List X) (f g : X → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [map_cons, sum_cons]
    exact Nat.add_le_add (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

/-- The one-level bound is valid simultaneously for every remaining shape. -/
theorem branch_bound (ns : List Nat) (c : Nat) (p : X → W → Bool)
    (xs : List X) (ws : List W) (len : 2 ≤ xs.length) (hard : Hard p xs ws) :
    bound (xs.length :: ns) c ws.length ≤
      (xs.map fun x => bound ns c (ws.filter (p x)).length).sum := by
  obtain ⟨x,y,r,hperm,hxy⟩ := two_rows p xs ws len hard
  let f := fun z => bound ns c (ws.filter (p z)).length
  have h := sum_lower r f (bound ns c ws.length)
      fun z _ => bound_mono ns c (length_filter_le _ _)
  have a : bound ns (2*c) ws.length ≤ f x + f y := bound_pair ns c _ _ _ hxy
  change _ ≤ (xs.map f).sum
  rw [(hperm.map f).sum_nat, bound, hperm.length_eq]
  simp only [length_cons,map_cons,sum_cons]
  rw [show r.length + 1 + 1 - 2 = r.length by omega]
  omega

/-- The current decoder may inspect the entire prefix, the local input and
the message. Future inputs are unavailable to it. -/
abbrev Table (X W : Type) := List X → X → W → Bool

def after (p : Table X W) (x : X) : Table X W := fun h => p (x :: h)

/-- Local majority obstruction on every history in the ambient grid. -/
def Local (ws : List W) : List (List X) → Table X W → Prop
  | [], _ => True
  | xs :: tail, p => Hard (p []) xs ws ∧ ∀ x ∈ xs, Local ws tail (after p x)

theorem Local.restrict {ws vs : List W} {as : List (List X)} {p : Table X W}
    (h : Local ws as p) (sub : vs.Sublist ws) : Local vs as p := by
  induction as generalizing p with
  | nil => trivial
  | cons xs tail ih =>
    exact ⟨h.1.restrict sub, fun x hx => ih (h.2 x hx)⟩

/-- Counts leaves with no successful message. -/
def misses : List (List X) → Table X W → List W → Nat
  | [], _, ws => 1 - ws.length
  | xs :: tail, p, ws =>
    (xs.map fun x => misses tail (after p x) (ws.filter (p [] x))).sum

def sizes (as : List (List X)) : List Nat := as.map List.length

theorem converse (as : List (List X)) (p : Table X W) (ws : List W)
    (len : ∀ xs ∈ as, 2 ≤ xs.length) (hard : Local ws as p) :
    bound (sizes as) 1 ws.length ≤ misses as p ws := by
  induction as generalizing p ws with
  | nil => exact Nat.le_refl _
  | cons xs tail ih =>
    apply Nat.le_trans (branch_bound (sizes tail) 1 (p []) xs ws (len xs (by simp)) hard.1)
    rw [misses]
    apply sum_mono
    intro x hx
    apply ih
    · exact fun r hr => len r (by simp [hr])
    · exact (hard.2 x hx).restrict filter_sublist
end Sharing
