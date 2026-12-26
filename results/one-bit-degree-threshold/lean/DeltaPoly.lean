import DeltaForm

/- Each section on the last two bits is one point, up to an
   arbitrary complement. Its two coordinate differences identify
   both accumulated products. -/
namespace DeltaPoly
open Cone DeltaSpec DeltaForm

private theorem signature : ∀ a b c d p q e r s : Bool,
    (∀ h k : Bool, ((((h ^^ r) ^^ c) && ((k ^^ s) ^^ d)) ^^ q) =
      ((((h ^^ a) && (k ^^ b)) ^^ p) ^^ e)) →
    c = (a ^^ r) ∧ d = (b ^^ s) := by
  decide +kernel

private theorem exchange : ∀ a b c : Bool,
    ((a ^^ c) ^^ (b ^^ c)) = (a ^^ b) := by decide +kernel

private theorem sum_agree (n c : Nat) (hc : c ≤ 2) (x y : Vec)
    (h : ∀ i < 3*n, x i = y i) :
    sum n c x = sum n c y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum,sum,ih fun i hi => h i (by omega)]
    rw [term,term,h (3*n) (by omega),h (3*n+c) (by omega)]

private theorem sum_diff {n j : Nat} (hj : j < n) (c : Nat) (hc : c ≤ 2) (x y : Vec)
    (h : ∀ i, i < 3*j ∨ 3*j+2 < i → x i = y i) :
    (sum n c x ^^ sum n c y) = (term j c x ^^ term j c y) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sum,sum]
    by_cases e : j = n
    · subst j
      rw [sum_agree n c hc x y (fun i hi => h i (.inl hi))]
      exact (by decide +kernel : ∀ a b c : Bool,
        ((c ^^ a) ^^ (c ^^ b)) = (a ^^ b)) _ _ _
    · have step : term n c x = term n c y := by
        rw [term,term,h (3*n) (.inr (by omega)),h (3*n+c) (.inr (by omega))]
      rw [step,exchange,ih (by omega)]

private def add (x d : Vec) : Vec := fun i => x i ^^ d i

private theorem sum_period {t : Nat} (d : Vec) (c : Nat) (hc : 1 ≤ c) (hc' : c ≤ 2)
    (e : Bool) (h : ∀ z : Vec, sum t c (add z d) = (sum t c z ^^ e)) :
    ∀ j < t, d (3*j) = false ∧ d (3*j+c) = false := by
  intro j hj
  let O : Vec := fun _ => false
  have test (a b : Bool) : (((a ^^ d (3*j)) && (b ^^ d (3*j+c))) ^^
      (d (3*j) && d (3*j+c))) = (a && b) := by
    let z : Vec := fun i => if i = 3*j then a else if i = 3*j+c then b else false
    have outside (i : Nat) (hi : i < 3*j ∨ 3*j+2 < i) : z i = O i := by
      simp [z,O,show i ≠ 3*j by omega,show i ≠ 3*j+c by omega]
    have r := sum_diff hj c hc' (add z d) (add O d)
      (fun i hi => by simp only [add,outside i hi])
    rw [h,h,exchange,sum_diff hj c hc' z O outside] at r
    simpa [term,add,z,O,show c ≠ 0 by omega] using r.symm
  exact (by decide +kernel : ∀ p q : Bool,
    (∀ a b : Bool, (((a ^^ p) && (b ^^ q)) ^^ (p && q)) = (a && b)) →
      p = false ∧ q = false) _ _ test

variable (C : Circuit) (t : Nat) (good : Anchored C t)
include good

theorem rigid : ∀ x y : Nat → Bool,
    (∀ z : Nat → Bool, value C (3*t+2) (fun i => z i ^^ (x i ^^ y i)) =
      (value C (3*t+2) z ^^ (value C (3*t+2) x ^^ value C (3*t+2) y))) →
    ∀ i < 3*t+2, x i = y i := by
  intro x y rel
  let d : Vec := fun i => x i ^^ y i
  let e := value C (3*t+2) x ^^ value C (3*t+2) y
  have drift (z : Vec) :
      sum t 1 (add z d) = (sum t 1 z ^^ d (3*t)) ∧
      sum t 2 (add z d) = (sum t 2 z ^^ d (3*t+1)) := by
    obtain ⟨p,hp⟩ := good z
    obtain ⟨q,hq⟩ := good (add z d)
    apply signature _ _ _ _ p q e
    intro h k
    have id : add (pair t z h k) d = pair t (add z d) (h ^^ d (3*t)) (k ^^ d (3*t+1)) := by
      funext i
      by_cases ei : i = 3*t
      · simp [add,pair,ei]
      by_cases ej : i = 3*t+1
      · simp [add,pair,ej]
      simp [add,pair,ei,ej]
    have hr : value C (3*t+2) (add (pair t z h k) d) =
        (value C (3*t+2) (pair t z h k) ^^ e) := rel _
    rwa [id,hq,hp] at hr
  have left := sum_period (t:=t) d 1 (by omega) (by omega) _ (fun z => (drift z).1)
  have right := sum_period (t:=t) d 2 (by omega) (by omega) _ (fun z => (drift z).2)
  have empty (i : Nat) (hi : i < 3*t) : d i = false := by
    have l := left (i/3) (by omega)
    have r := right (i/3) (by omega)
    rcases (show i = 3*(i/3) ∨ i = 3*(i/3)+1 ∨ i = 3*(i/3)+2 by omega) with h | h | h
    · exact h.symm ▸ l.1
    · exact h.symm ▸ l.2
    · exact h.symm ▸ r.2
  have anchors := drift x
  rw [sum_agree t 1 (by omega) (add x d) x (fun i hi => by simp [add,empty i hi]),
      sum_agree t 2 (by omega) (add x d) x (fun i hi => by simp [add,empty i hi])] at anchors
  have unxor : ∀ a b : Bool, a = (a ^^ b) → b = false := by decide +kernel
  intro i hi
  apply (by decide +kernel : ∀ a b : Bool, (a ^^ b) = false → a = b)
  change d i = false
  rcases (show i < 3*t ∨ i = 3*t ∨ i = 3*t+1 by omega) with h | h | h
  · exact empty i h
  · rw [h]; exact unxor _ _ anchors.1
  · rw [h]; exact unxor _ _ anchors.2

omit good in
private theorem put_pair {j t : Nat} (hj : j < t) (x z : Vec) (h k : Bool) :
    put (3*j) x (pair t z h k) = pair t (put (3*j) x z) h k := by
  funext i
  by_cases hi : 3*j ≤ i ∧ i ≤ 3*j+2
  · simp [put,pair,hi,show i ≠ 3*t by omega,show i ≠ 3*t+1 by omega]
  simp [put,pair,hi]

theorem sep (j : Nat) (hj : j < t) :
    ∀ x y : Nat → Bool, ((x (3*j) && x (3*j+1)) ≠ (y (3*j) && y (3*j+1)) ∨
      (x (3*j) && x (3*j+2)) ≠ (y (3*j) && y (3*j+2))) →
      ∃ z : Nat → Bool, value C (3*t+2) (put (3*j) x z) ≠
        value C (3*t+2) (put (3*j) y z) := by
  intro x y bad
  apply Classical.byContradiction
  intro no
  let u := put (3*j) x x
  let v := put (3*j) y x
  obtain ⟨p,hp⟩ := good u
  obtain ⟨q,hq⟩ := good v
  have eq (h k : Bool) : value C (3*t+2) (pair t v h k) =
      value C (3*t+2) (pair t u h k) := by
    unfold v u
    rw [← put_pair hj,← put_pair hj]
    exact Eq.symm (Classical.byContradiction fun ne => no ⟨_,ne⟩)
  have same := signature (sum t 1 u) (sum t 2 u) (sum t 1 v) (sum t 2 v)
      p q false false false (fun h k => by simpa [hp,hq] using eq h k)
  simp only [Bool.xor_false] at same
  have equal (c : Nat) (hc : c ≤ 2) (he : sum t c v = sum t c u) :
      (x (3*j) && x (3*j+c)) = (y (3*j) && y (3*j+c)) := by
    have outside (i : Nat) (hi : i < 3*j ∨ 3*j+2 < i) : u i = v i := by
      simp [u,v,put,show ¬(3*j ≤ i ∧ i ≤ 3*j+2) by omega]
    have e := sum_diff hj c hc u v outside
    rw [he] at e
    have r := (by decide +kernel : ∀ a b d : Bool, (a ^^ a) = (b ^^ d) → b = d) _ _ _ e
    simpa [term,u,v,put,hc] using r
  exact bad.elim (fun h => h (equal 1 (by omega) same.1)) (fun h => h (equal 2 (by omega) same.2))

theorem non (j : Nat) (hj : j < t) :
    ∀ x : Nat → Bool, ∃ y z : Nat → Bool, value C (3*t+2) (put (3*j) x y) ≠
      value C (3*t+2) (put (3*j) x z) := by
  intro x
  let u := put (3*j) x x
  obtain ⟨p,hp⟩ := good u
  refine ⟨pair t x (sum t 1 u) (sum t 2 u),
    pair t x (!(sum t 1 u)) (!(sum t 2 u)), ?_⟩
  rw [put_pair hj,put_pair hj]
  change value C (3*t+2) (pair t u _ _) ≠ value C (3*t+2) (pair t u _ _)
  rw [hp,hp]
  exact (by decide +kernel : ∀ a b p : Bool,
    (((a ^^ a) && (b ^^ b)) ^^ p) ≠ (((!a ^^ a) && (!b ^^ b)) ^^ p)) _ _ _

end DeltaPoly
