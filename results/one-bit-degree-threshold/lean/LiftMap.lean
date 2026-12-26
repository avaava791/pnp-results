import LiftSpec
/- Replace coordinate a by the parity of two raw coordinates.  The parent
   mask regards it as visible iff both new coordinates are visible. -/
namespace LiftMap
open List HalfFamily Cone LiftSpec ShrinkCore

def parent (a : Nat) (W : Nat → Bool) (i : Nat) : Bool :=
  W (i+1) && (i != a || W 0)

def Same (n : Nat) (V : Nat → Bool) (x y : Bits) :=
  ∀ i < n, V i = true → x[i]? = y[i]?

def Robust (n H : Nat) (f : Bits → Bool) (V : Nat → Bool) :=
  (∀ E : Circuit, E.gates.length < H → ∃ x ∈ cube n, ∃ y ∈ cube n,
    Same n V x y ∧ eval E x [] = eval E y [] ∧ f x ≠ f y) ∧
  (∀ a < n, ∃ x ∈ cube n, ∃ y ∈ cube n, ∃ z ∈ cube n,
    Same n V x y ∧ Same n V x z ∧ Three f a x y z)

def merge (n a : Nat) (y : Bits) : Bits :=
  (range n).map fun i => if i = a then y[0]?.getD false ^^ y[i+1]?.getD false
                          else y[i+1]?.getD false

def perm (a : Nat) (W : Nat → Bool) (j : Nat) :=
  if W 0 then j else if j = 0 then a+1 else if j = a+1 then 0 else j

def sectionAt (n a : Nat) (W : Nat → Bool) (b : Bool) (x : Bits) :=
  pick (n+1) (perm a W) (b::x)

variable {n a : Nat} {W : Nat → Bool} {x y : Bits}

theorem bits_eq (hx : x.length = n) (hy : y.length = n)
    (p : ∀ i < n, x[i]?.getD false = y[i]?.getD false) : x = y := by
  apply List.ext_getElem (hx.trans hy.symm)
  intro i hi hj
  simpa only [getElem?_eq_getElem hi,getElem?_eq_getElem hj,Option.getD_some] using
    p i (by omega)

theorem look {i : Nat} (h : i < n) (a : Nat) (y : Bits) :
    (merge n a y)[i]?.getD false =
      if i = a then y[0]?.getD false ^^ y[i+1]?.getD false else y[i+1]?.getD false := by
  simp [merge,h]

theorem merge_len (n a : Nat) (y : Bits) : (merge n a y).length = n := by simp [merge]

theorem mem (n a : Nat) (W : Nat → Bool) (b : Bool) (x : Bits) :
    sectionAt n a W b x ∈ cube (n+1) := inside _ _

theorem agree (ha : a < n) (s : Same n (parent a W) x y) (b : Bool) :
    Same (n+1) W (sectionAt n a W b x) (sectionAt n a W b y) := by
  intro j hj v
  simp only [sectionAt, pick, getElem?_map, getElem?_range, hj, Option.map_some]
  cases j with
  | zero => simp [perm,v]
  | succ i =>
    have hi : i < n := by omega
    by_cases e : i = a
    · subst i
      cases c : W 0
      · simp [perm,c]
      · simp [perm,c,s a ha (by simp [parent,c,v])]
    · have t := s i hi (by simp [parent,e,v])
      cases c : W 0 <;> simp [perm,c,e,t]

theorem section_eq (ha : a < n) (W : Nat → Bool) (hx : x ∈ cube n) (b : Bool) :
    merge n a (sectionAt n a W b x) = if b then flip x a else x := by
  have l := (cube_mem _ _).mp hx
  apply bits_eq (merge_len ..) (by split <;> simp [flip_length,l])
  intro i hi
  rw [look hi]
  unfold sectionAt
  rw [at_idx _ _ (show 0 < n+1 by omega),at_idx _ _ (show i+1 < n+1 by omega)]
  by_cases e : i = a
  · subst i
    cases c : W 0 <;> cases b <;> simp [perm,c,flip_get x a (by omega)]
  · cases c : W 0 <;> cases b <;> simp [perm,c,e,flip_other x a i (Ne.symm e)]

def origin (a j : Nat) := if j = 0 then a else j-1

theorem on_flip (a : Nat) {j : Nat} (hj : j < n+1) (hy : y ∈ cube (n+1)) :
    merge n a (flip y j) = flip (merge n a y) (origin a j) := by
  have l := (cube_mem _ _).mp hy
  have u := merge_len n a y
  apply bits_eq (merge_len ..) (by rw [flip_length,u])
  intro i hi
  rw [look hi]
  by_cases e : origin a j = i
  · rw [e,flip_get _ _ (by omega),look hi]
    unfold origin at e
    by_cases z : j = 0
    · subst j
      simp at e
      subst i
      simp [flip_get y 0 (by omega),flip_other y 0 (a+1) (by omega)]
    · have k : j = i+1 := by simp [z] at e;omega
      subst j
      rw [flip_other y (i+1) 0 (by omega),flip_get y (i+1) (by omega)]
      by_cases k : i = a <;> simp [k]
  · rw [flip_other _ _ _ e,look hi]
    have ne : j ≠ i+1 := by intro r;subst j;simp [origin] at e
    rw [flip_other _ _ _ ne]
    by_cases k : i = a
    · have z : j ≠ 0 := by intro r;subst j;simp [origin,k] at e
      rw [flip_other _ _ _ z]
    · simp [k]

theorem cost (n a : Nat) (f : Bits → Bool) :
    TailMin.solo (n+1) (fun y => f (merge n a y)) ≤ TailMin.solo n f + 1 := by
  let g : Gate := ⟨Bool.xor,.input 0,.input (a+1)⟩
  let p := fun i => if i = a then 0 else i+2
  obtain ⟨C,l,v⟩ := TailMin.solo_optimal n f
  obtain ⟨K,u,c⟩ := Peel.charge (TailTable.change (rename n p) C) g (fun _ => [])
  apply Nat.le_trans (TailMin.solo_le (D:=K) ?_) (by rw [u,TailTable.length_eq,l];exact Nat.le_refl _)
  intro x _
  change eval K x [] = _
  rw [c,eval_eq,v _ (inside _ _)]
  apply congrArg f
  apply bits_eq ((cube_mem _ _).mp (inside _ _)) (merge_len ..)
  intro i hi
  rw [at_idx _ _ hi,look hi]
  by_cases e : i = a
  · subst i; simp only [p,ite_true]; rfl
  · simp [p,e]

end LiftMap

