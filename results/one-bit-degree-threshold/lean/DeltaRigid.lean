import DeltaFloor

/- A nonzero translation of the four coefficients can switch a visibly
   rank-one face to an invertible one. The four-bit parity of the hidden
   face detects the switch, even after arbitrary output flips. -/
namespace DeltaRigid
open Cone DeltaSpec DeltaForm DeltaCore DeltaFloor

private def det (a b c d : Bool) := (a && d) ^^ (b && c)
private def score (p q a b c d h k : Bool) :=
  ((p ^^ (h && a)) ^^ (k && c)) && ((q ^^ (h && b)) ^^ (k && d))

private def parity (f : Bool → Bool → Bool) :=
  (f false false ^^ f false true) ^^ (f true false ^^ f true true)

private theorem switch :
    ∀ i j l m : Bool, (i = false ∧ j = false ∧ l = false ∧ m = false) ∨
      ∃ a b c d : Bool, det a b c d = false ∧
        (a || b || c || d) = true ∧ det (a ^^ i) (b ^^ j) (c ^^ l) (d ^^ m) = true := by
  decide +kernel

private theorem determinant :
    ∀ p q a b c d r s : Bool,
      parity (fun h k => score p q a b c d (h ^^ r) (k ^^ s)) = det a b c d := by
  decide +kernel

private theorem varied :
    ∀ a b c d : Bool, (a || b || c || d) = true →
      score true true a b c d false false ≠ score true true a b c d false true ∨
      score true true a b c d false false ≠ score true true a b c d true false := by
  decide +kernel

private theorem transfer (f g : Bool → Bool → Bool)
    (ok : ∀ h k r s, f h k = f r s → g h k = g r s)
    (diff : parity g = true ∨ g false false ≠ g false true ∨ g false false ≠ g true false) :
    parity f = parity g := by
  have finite : ∀ a b c d p q r s : Bool,
      (a=b → p=q) → (a=c → p=r) → (a=d → p=s) →
      (b=c → q=r) → (b=d → q=s) → (c=d → r=s) →
      (((p ^^ q) ^^ (r ^^ s)) = true ∨ p≠q ∨ p≠r) →
      ((a ^^ b) ^^ (c ^^ d)) = ((p ^^ q) ^^ (r ^^ s)) := by decide +kernel
  exact finite _ _ _ _ _ _ _ _ (ok false false false true) (ok false false true false)
    (ok false false true true) (ok false true true false) (ok false true true true)
    (ok true false true true) diff

private def inputs (t : Nat) (a b c d h k : Bool) (i : Nat) : Bool :=
  if i = 3*t then h else if i = 3*t+1 then a else if i = 3*t+2 then b else
  if i = 3*t+3 then k else if i = 3*t+4 then c else if i = 3*t+5 then d else decide (i<3)

private def face (t : Nat) (a b c d : Bool) (u : Vec) (h k : Bool) : Vec :=
  fun i => inputs t a b c d h k i ^^ u i

private theorem on_prefix (t : Nat) (a b c d : Bool) (u : Vec) (h k : Bool) (i : Nat)
    (hi : i < 3*t) : face t a b c d u h k i = (decide (i<3) ^^ u i) := by
  simp [face, inputs, show i ≠ 3*t by omega, show i ≠ 3*t+1 by omega,
    show i ≠ 3*t+2 by omega, show i ≠ 3*t+3 by omega, show i ≠ 3*t+4 by omega,
    show i ≠ 3*t+5 by omega]

private def seed (u : Vec) (i : Nat) := decide (i<3) ^^ u i

private theorem sums (t : Nat) (a b c d : Bool) (u : Vec) (h k : Bool) :
    target (t+2) (face t a b c d u h k) =
      score (sum t 1 (seed u)) (sum t 2 (seed u))
        (a ^^ u (3*t+1)) (b ^^ u (3*t+2)) (c ^^ u (3*t+4)) (d ^^ u (3*t+5))
        (h ^^ u (3*t)) (k ^^ u (3*t+3)) := by
  have pref (r : Nat) (hr : r ≤ 2) : sum t r (face t a b c d u h k) = sum t r (seed u) := by
    apply sum_agree _ _ r hr
    intro j hj
    rw [term,term,on_prefix t a b c d u h k (3*j) (by omega),on_prefix t a b c d u h k (3*j+r) (by omega)]
    rfl
  unfold target
  rw [sum,sum,pref 1 (by omega),sum,sum,pref 2 (by omega)]
  simp [term,face,inputs,Nat.mul_add,score,Nat.add_assoc]

private theorem start (t : Nat) (pos : 1 ≤ t) (r : Nat) (hr : r ≤ 2) :
    sum t r (seed (fun _ => false)) = true := by
  induction t with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · subst n; simp [sum,term,seed,show r < 3 by omega]
    rw [sum,ih (by omega)]
    simp [term,seed,show ¬(3*n < 3) by omega]

private theorem read_face (C : Circuit) (t : Nat) (ok : Omits C t)
    (a b c d : Bool) (u : Vec) :
    ∀ h k r s, value C (3*(t+2)) (face t a b c d u h k) =
      value C (3*(t+2)) (face t a b c d u r s) →
      target (t+2) (face t a b c d u h k) = target (t+2) (face t a b c d u r s) := by
  intro h k r s
  apply ok
  intro i _ l p
  simp [face,inputs,l,show i ≠ 3*t+3 by omega]

private theorem flip_parity (f g : Bool → Bool → Bool) (b : Bool)
    (eq : ∀ h k, f h k = (g h k ^^ b)) : parity f = parity g := by
  unfold parity
  rw [eq,eq,eq,eq]
  have exchange : ∀ u v r : Bool, ((u ^^ r) ^^ (v ^^ r)) = (u ^^ v) := by decide +kernel
  rw [exchange,exchange]

theorem rigid (C : Circuit) (t : Nat) (pos : 1 ≤ t) (ok : Omits C t)
    (zero : ∀ x y : Vec, (∀ z : Vec, value C (3*(t+2)) (fun i => z i ^^ (x i ^^ y i)) =
          (value C (3*(t+2)) z ^^ (value C (3*(t+2)) x ^^ value C (3*(t+2)) y))) →
        x (3*t+1)=y (3*t+1) → x (3*t+2)=y (3*t+2) →
        x (3*t+4)=y (3*t+4) → x (3*t+5)=y (3*t+5) → ∀ i < 3*(t+2), x i = y i) :
    DeltaRank.NoPeriod C (3*(t+2)) := by
  intro x y rel
  let u : Vec := fun i => x i ^^ y i
  rcases switch (u (3*t+1)) (u (3*t+2)) (u (3*t+4)) (u (3*t+5)) with
      ⟨p,q,r,s⟩ | ⟨a,b,c,d,singular,live,regular⟩
  · have same (i : Nat) (h : u i = false) : x i = y i :=
      (by decide +kernel : ∀ v w : Bool, (v ^^ w) = false → v = w) _ _ h
    exact zero x y rel (same _ p) (same _ q) (same _ r) (same _ s)
  exfalso
  let z : Vec := fun _ => false
  let f := fun (v : Vec) h k => value C (3*(t+2)) (face t a b c d v h k)
  let g := fun (v : Vec) h k => target (t+2) (face t a b c d v h k)
  have dets (v : Vec) : parity (g v) =
      det (a ^^ v (3*t+1)) (b ^^ v (3*t+2)) (c ^^ v (3*t+4)) (d ^^ v (3*t+5)) := by
    simp only [g,parity,sums]
    exact determinant _ _ _ _ _ _ _ _
  have left : parity (f z) = false := by
    have varies : g z false false ≠ g z false true ∨ g z false false ≠ g z true false := by
      simp only [g,z,sums,start t pos 1 (by decide),start t pos 2 (by decide),Bool.xor_false]
      exact varied _ _ _ _ live
    rw [transfer (f z) (g z) (read_face C t ok a b c d z) (Or.inr varies),dets]
    simpa [z] using singular
  have right : parity (f u) = true := by
    have one := (dets u).trans regular
    exact (transfer (f u) (g u) (read_face C t ok a b c d u) (Or.inl one)).trans one
  have eq : parity (f u) = parity (f z) := by
    apply flip_parity _ _ (value C (3*(t+2)) x ^^ value C (3*(t+2)) y)
    intro h k
    have hz : face t a b c d z h k = inputs t a b c d h k := by
      funext i; simp [face,z]
    unfold f
    rw [hz]
    exact rel (inputs t a b c d h k)
  rw [left,right] at eq
  contradiction

end DeltaRigid
