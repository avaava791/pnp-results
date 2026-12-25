import Std

namespace Slice.Block
open Lean.Grind

variable {K H : Type} [Field K] [IsCharP K 2] [Field H] [IsCharP H 2]

theorem tag_cube (a b c : K) :
    a^3 + b^3 + c^3 + (a + b + c)^3 = (a + b) * (b + c) * (c + a) := by
  grind

/-- Three distinct labels and their affine completion cannot all be tags. -/
theorem tag_cap {a b c : K} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    a^3 + b^3 + c^3 ≠ (a + b + c)^3 := by
  have h := tag_cube a b c
  grind

/-- The affine completion of two points at s and one at t has slope t.
    Thus the payload difference at s must vanish. -/
theorem payload_rigid {s t : H} (hne : s ≠ t) {u v w : H}
    (h : s*u + s*v + t*w = t*(u+v+w)) : u = v := by
  grind

/-- A set of projected (tag, payload) pairs, closed under affine completion. -/
def ternaryFlat (P : K → K → H → H → Prop) : Prop :=
  ∀ a b c x y z u v w p q r, P a x u p → P b y v q → P c z w r →
    P (a+b+c) (x+y+z) (u+v+w) (p+q+r)

def insideTags (P : K → K → H → H → Prop) (s : K → H) : Prop :=
  ∀ a x u p, P a x u p → x = a^3 ∧ p = s a * u

variable {P : K → K → H → H → Prop} {s : K → H}

theorem tagged_fiber (hf : ternaryFlat P) (hi : insideTags P s)
    {a b : K} {x y z : K} {u v w p q r : H}
    (hne : s a ≠ s b) (ha : P a x u p) (ha' : P a y v q) (hb : P b z w r) :
    u = v := by
  have ht := (hi _ _ _ _ (hf _ _ _ _ _ _ _ _ _ _ _ _ ha ha' hb)).2
  rw [show a+a+b = b by grind, (hi _ _ _ _ ha).2, (hi _ _ _ _ ha').2,
    (hi _ _ _ _ hb).2] at ht
  exact payload_rigid hne ht

/-- If two tags occur, the projection forgetting only the free word
    is contained in the two displayed points. -/
theorem two_tag_projection (hf : ternaryFlat P) (hi : insideTags P s)
    {a b : K} {x y : K} {u v p q : H}
    (hne : s a ≠ s b) (ha : P a x u p) (hb : P b y v q) :
    ∀ c z w r, P c z w r →
      (c = a ∧ z = x ∧ w = u ∧ r = p) ∨ (c = b ∧ z = y ∧ w = v ∧ r = q) := by
  intro c z w r hc
  obtain ⟨hz,hr⟩ := hi _ _ _ _ hc
  by_cases hca : c = a
  · subst c
    have hw := tagged_fiber hf hi hne hc ha hb
    exact Or.inl ⟨rfl,hz.trans (hi _ _ _ _ ha).1.symm, hw,
      by rw [hr,hw,(hi _ _ _ _ ha).2]⟩
  by_cases hcb : c = b
  · subst c
    have hw := tagged_fiber hf hi (Ne.symm hne) hc hb ha
    exact Or.inr ⟨rfl,hz.trans (hi _ _ _ _ hb).1.symm, hw,
      by rw [hr,hw,(hi _ _ _ _ hb).2]⟩
  have ht := (hi _ _ _ _ (hf _ _ _ _ _ _ _ _ _ _ _ _ ha hb hc)).1
  rw [(hi _ _ _ _ ha).1, (hi _ _ _ _ hb).1, hz] at ht
  exact False.elim (tag_cap (fun h => hne (congrArg s h)) (Ne.symm hcb) (Ne.symm hca) ht)

end Slice.Block
