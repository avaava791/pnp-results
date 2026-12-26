import DeltaAnchorShape

namespace DeltaTriTight
variable {m : Nat} {a : Option Bool} {p q : Bool} {f : Wire}

theorem Shape.both (sh : Shape m a p q f) : BothHidden f := by
  let x : Vec := fun _ => false
  constructor
  · refine ⟨x,!(L m a p x),?_⟩
    intro eq
    have z := sh.left x (!(L m a p x))
    rw [eq,Bool.xor_self] at z
    exact (by decide : ∀ b : Bool, false ≠ ((!b) ^^ b)) _ z
  · refine ⟨x,!(M m a p q x),?_⟩
    intro eq
    have z := sh.right x (!(M m a p q x))
    rw [eq,Bool.xor_self] at z
    exact (by decide : ∀ b : Bool, false ≠ ((!b) ^^ b)) _ z

theorem of_target {E : Bool → Bool → Bool} {u v : Bool}
    (h : ∀ s t s' t', E s t = E s' t' →
      ((s && t) ^^ (s && u) ^^ (t && v)) = ((s' && t') ^^ (s' && u) ^^ (t' && v))) :
    (∀ t, (E false t ^^ E true t) = (t ^^ u)) ∧ (∀ s, (E s false ^^ E s true) = (s ^^ v)) := by
  let R (x y : Bool) := if x then (if y then E true true else E true false) else
    (if y then E false true else E false false)
  have e : E = R := by funext x y;cases x <;> cases y <;> rfl
  rw [e] at h ⊢
  clear e
  unfold R at *
  generalize E false false = b0, E false true = b1, E true false = b2, E true true = b3 at *
  revert u v b0 b1 b2 b3
  decide +kernel

end DeltaTriTight
