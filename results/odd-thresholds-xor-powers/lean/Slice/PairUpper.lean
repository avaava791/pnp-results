import Slice.BlockCount

namespace Slice.Block
open scoped Classical
variable {d : Nat} {P D : Word d → Prop} {f : Word d → Bool}

/-- A subspace in the product of two copies of the cube. -/
structure PairSub (E : Word d → Word d → Prop) : Prop where
  z : E (zero d) (zero d)
  add : ∀ {u w u' w'}, E u w → E u' w' → E (xorWord u u') (xorWord w w')

noncomputable def pairSize (E : Word d → Word d → Prop) : Nat :=
  total (fun u => sizeOfSet (E u))

/-- The coordinates lie in P and their difference is a direction in D. -/
def pairFlat (P D : Word d → Prop) (u w : Word d) : Prop :=
  P u ∧ P w ∧ D (xorWord u w)

theorem pair_sub (hp : Sub P) (hd : Sub D) : PairSub (pairFlat P D) := by
  constructor
  · exact ⟨hp.z,hp.z,by rw [selfAdd]; exact hd.z⟩
  · rintro u w u' w' ⟨hu,hw,h⟩ ⟨hu',hw',h'⟩
    exact ⟨hp.add hu hu',hp.add hw hw',by rw [shuffle]; exact hd.add h h'⟩

theorem pair_size (hp : Sub P) (hsub : ∀ x, D x → P x) :
    pairSize (pairFlat P D) = sizeOfSet P * sizeOfSet D := by
  have row (u : Word d) : sizeOfSet (pairFlat P D u) = sizeOfSet D * mark (P u) := by
    by_cases hu : P u
    · have e : pairFlat P D u = (fun w => D (xorWord w u)) := by
        funext w
        unfold pairFlat
        rw [comm u w]
        apply propext
        exact ⟨fun h => h.2.2,fun h => ⟨hu,(sub_translate hp hu w).mp (hsub _ h),h⟩⟩
      rw [e,show mark (P u) = 1 by simp [mark,hu],Nat.mul_one]
      exact shift_sum u (fun w => mark (D w))
    · simp [sizeOfSet,pairFlat,mark,hu,total_const]
  unfold pairSize
  simp only [row,total_scale]
  exact Nat.mul_comm _ _

/-- The pair output is the change along the difference of its coordinates. -/
theorem pair_slope (cross : ∀ x y, P x → D y → Diff f x y)
    {u w : Word d} (he : pairFlat P D u w) :
    (f u ^^ f w) = (f (xorWord u w) ^^ f (zero d)) := by
  have hx := cross u (xorWord u w) he.1 he.2.2
  unfold Diff at hx
  rw [← assoc,selfAdd,zeroAdd] at hx
  rw [hx]
  cases f u <;> cases f (xorWord u w) <;> cases f (zero d) <;> rfl

/-- The two copies have identical anchors, so the affine constant cancels. -/
theorem pair_affine (hp : Sub P) (hd : Sub D) (hsub : ∀ x, D x → P x)
    (cross : ∀ x y, P x → D y → Diff f x y)
    {u w u' w' : Word d} (he : pairFlat P D u w) (he' : pairFlat P D u' w') :
    (f (xorWord u u') ^^ f (xorWord w w')) = ((f u ^^ f w) ^^ (f u' ^^ f w')) := by
  rw [pair_slope cross ((pair_sub hp hd).add he he'),pair_slope cross he,
      pair_slope cross he',shuffle,cross _ _ (hsub _ he.2.2) he'.2.2]
  cases f (xorWord u w) <;> cases f (xorWord u' w') <;> cases f (zero d) <;> rfl

theorem pair_zero_iff (hp : Sub P) (hsub : ∀ x, D x → P x)
    (cross : ∀ x y, P x → D y → Diff f x y) :
    (∀ u w, pairFlat P D u w → (f u ^^ f w) = false) ↔
      (∀ v, D v → f v = f (zero d)) := by
  constructor
  · intro hz v hv
    have he : pairFlat P D v (zero d) := ⟨hsub v hv,hp.z,by rw [add0]; exact hv⟩
    have bit : ∀ a b : Bool, (a ^^ b) = false → a = b := by decide
    exact bit _ _ (hz _ _ he)
  · intro hz u w he
    rw [pair_slope cross he,hz _ he.2.2,Bool.xor_self]

end Slice.Block
