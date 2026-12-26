import Slice.PairUpper
import Slice.PairLower

namespace Slice.Block
open scoped Classical
variable {d a b : Nat} {f g : Word d → Bool}
variable {U W : Word d → Word d → Prop}

/-- Mixed differences at the anchor for the disjoint XOR of f and g. -/
def PairCross (f g : Word d → Bool) (U W : Word d → Word d → Prop) : Prop :=
  ∀ x y u v, U x y → W u v →
    (f (xorWord x u) ^^ g (xorWord y v)) =
    ((f x ^^ g y) ^^ (f u ^^ g v) ^^ (f (zero d) ^^ g (zero d)))

/-- Each nonempty fiber is a translate of the fiber at zero. -/
theorem pair_factor (hu : PairSub U) :
    pairSize U = sizeOfSet (fun x => ∃ y, U x y) * sizeOfSet (U (zero d)) := by
  have row (x : Word d) :
      sizeOfSet (U x) = sizeOfSet (U (zero d)) * mark (∃ y, U x y) := by
    by_cases he : ∃ y, U x y
    · rw [show mark (∃ y, U x y) = 1 by simp [mark,he], Nat.mul_one]
      obtain ⟨y,hy⟩ := he
      have e : U x = (fun v => U (zero d) (xorWord v y)) := by
        funext v
        apply propext
        exact ⟨fun hv => by simpa only [selfAdd] using hu.add hv hy,
               fun hv => by simpa only [zeroAdd,cancel] using hu.add hv hy⟩
      rw [e]
      exact shift_sum y (fun v => mark (U (zero d) v))
    · simp [empty_mass (U x) he,mark,he]
  unfold pairSize
  rw [show (fun x => sizeOfSet (U x)) =
        (fun x => sizeOfSet (U (zero d)) * mark (∃ y, U x y)) from funext row,
      total_scale]
  exact Nat.mul_comm _ _

private theorem pair_proj (hu : PairSub U) : Sub (fun x => ∃ y, U x y) := by
  constructor
  · exact ⟨_,hu.z⟩
  · rintro x x' ⟨y,hy⟩ ⟨y',hy'⟩
    exact ⟨_,hu.add hy hy'⟩

private theorem pair_fiber (hu : PairSub U) : Sub (U (zero d)) :=
  ⟨hu.z,fun hx hy => by simpa only [selfAdd] using hu.add hx hy⟩

/-- No containment W ⊆ U is needed for the lower bound. -/
theorem additive_lower (hf : CoreBound f a false) (hg : CoreBound g b false)
    (hu : PairSub U) (hw : PairSub W) (hc : PairCross f g U W) :
    2^(a+b) * (pairSize U * pairSize W) ≤ (2^d * 2^d) * (2^d * 2^d) := by
  let T := fun y x => W x y
  have ht : PairSub T := ⟨hw.z, fun h h' => hw.add h h'⟩
  have hs : pairSize W = pairSize T := total_swap (fun x y => mark (W x y))
  have h₁ := cross_core (pair_proj hu) (pair_fiber ht) hf (by
    rintro x u ⟨y,hy⟩ hu'
    have e := hc x y u (zero d) hy hu'
    rw [add0] at e
    have bit : ∀ p q r s t z : Bool,
        (p ^^ q) = ((r ^^ q) ^^ (s ^^ t) ^^ (z ^^ t)) → p = (r ^^ s ^^ z) := by decide
    exact bit _ _ _ _ _ _ e)
  have h₂ := cross_core (pair_fiber hu) (pair_proj ht) hg (by
    rintro y v hy ⟨u,hu'⟩
    have e := hc (zero d) y u v hy hu'
    rw [zeroAdd] at e
    have bit : ∀ p q r s t z : Bool,
        (p ^^ q) = ((r ^^ s) ^^ (p ^^ t) ^^ (r ^^ z)) → q = (s ^^ t ^^ z) := by decide
    exact bit _ _ _ _ _ _ e)
  rw [hs,pair_factor hu,pair_factor ht,Nat.pow_add]
  apply Nat.le_trans _ (Nat.mul_le_mul h₁ h₂)
  exact Nat.le_of_eq (by ac_rfl)

/-- A pair of nested spaces attaining the given one-block cost. -/
def CoreWitness (f : Word d → Bool) (a : Nat) : Prop :=
  ∃ P D : Word d → Prop, Sub P ∧ Sub D ∧ (∀ x, D x → P x) ∧
    (∀ x y, P x → D y → Diff f x y) ∧
    2^a * (sizeOfSet P * sizeOfSet D) = 2^d * 2^d

private theorem sub_product {P Q : Word d → Prop} (hp : Sub P) (hq : Sub Q) :
    PairSub (fun x y => P x ∧ Q y) :=
  ⟨⟨hp.z,hq.z⟩, fun h h' => ⟨hp.add h.1 h'.1,hq.add h.2 h'.2⟩⟩

private theorem size_product (P Q : Word d → Prop) :
    pairSize (fun x y => P x ∧ Q y) = sizeOfSet P * sizeOfSet Q := by
  have row (x) : sizeOfSet (fun y => P x ∧ Q y) = sizeOfSet Q * mark (P x) := by
    by_cases h : P x <;> simp [sizeOfSet,mark,h,total_const]
  unfold pairSize
  simp only [row,total_scale]
  exact Nat.mul_comm _ _

/-- The direct product preserves containment as well as the optimum. -/
theorem additive_upper (hf : CoreWitness f a) (hg : CoreWitness g b) :
    ∃ U W : Word d → Word d → Prop, PairSub U ∧ PairSub W ∧
      (∀ u v, W u v → U u v) ∧ PairCross f g U W ∧
      2^(a+b) * (pairSize U * pairSize W) = (2^d * 2^d) * (2^d * 2^d) := by
  obtain ⟨P,D,hp,hd,hi,hm,he⟩ := hf
  obtain ⟨Q,E,hq,he',hj,hn,hg'⟩ := hg
  refine ⟨_,_,sub_product hp hq,sub_product hd he',
    fun _ _ h => ⟨hi _ h.1,hj _ h.2⟩,?_,?_⟩
  · rintro x y u v ⟨hx,hy⟩ ⟨hu,hv⟩
    rw [hm x u hx hu,hn y v hy hv]
    have bit : ∀ p q r s t z : Bool,
        ((p ^^ q ^^ r) ^^ (s ^^ t ^^ z)) = ((p ^^ s) ^^ (q ^^ t) ^^ (r ^^ z)) := by decide
    exact bit _ _ _ _ _ _
  · rw [size_product,size_product,Nat.pow_add]
    calc
      _ = (2^a * (sizeOfSet P * sizeOfSet D)) * (2^b * (sizeOfSet Q * sizeOfSet E)) := by ac_rfl
      _ = _ := by rw [he,hg']

end Slice.Block
