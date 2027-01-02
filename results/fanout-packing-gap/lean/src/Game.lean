module
public import Complete
@[expose] public section
namespace Pairing

/-- A two-step schedule with an injective carry into the next pair. -/
def Game (p h : Nat) : Prop :=
  ∀ (c : Fin p → Nat) (d : Fin p → Bool → Nat),
    ∃ (a b : Fin p → Bool) (f : Fin p → Nat),
      Rank.Assigned c a ∧ Rank.Assigned (fun i => d i (a i)) b ∧
      (∀ i, a i = false → c i < p) ∧
      (∀ i, b i = false → d i (a i) < p) ∧
      Function.Injective f ∧ (∀ i, f i < p) ∧
      ∀ i, (if a i then 0 else c i) + (if b i then 0 else d i (a i)) + f i ≤ h+i.val

end Pairing
#print axioms Pairing.Game
