import Slice.Additive

namespace Slice.Block
open scoped Classical
variable {d : Nat}

theorem sub_size {P : Word d → Prop} (hp : Sub P) :
    ∃ i, i ≤ d ∧ sizeOfSet P = 2^i := by
  induction d with
  | zero =>
    have h : P .nil := hp.z
    exact ⟨0, Nat.le_refl _, by simp [sizeOfSet,total,mark,h]⟩
  | succ n ih =>
    let B (b : Bool) (w : Word n) := P (.cons b w)
    have hs : Sub (B false) := ⟨hp.z,fun hx hy => hp.add hx hy⟩
    obtain ⟨i,hi,he⟩ := ih hs
    have hc : Closed3 P := fun _ _ _ hx hy hz => hp.add hx (hp.add hy hz)
    have splitP : sizeOfSet P = sizeOfSet (B false) + sizeOfSet (B true) := rfl
    rw [splitP]
    by_cases hb : ∃ w, B true w
    · have h₁ : sizeOfSet (B false) ≤ sizeOfSet (B true) := fiber_le P hc false hb
      have h₂ : sizeOfSet (B true) ≤ sizeOfSet (B false) :=
        fiber_le P hc true ⟨_,hp.z⟩
      exact ⟨i+1,Nat.succ_le_succ hi,by rw [Nat.le_antisymm h₂ h₁,he,Nat.pow_succ,Nat.mul_two]⟩
    · exact ⟨i, Nat.le_succ_of_le hi, by rw [empty_mass _ hb, Nat.add_zero,he]⟩

private theorem minimum (p : Nat → Prop) (n : Nat) (hn : p n) :
    ∃ i, p i ∧ ∀ j, p j → i ≤ j := by
  suffices ∀ k m, m ≤ k → p m → ∃ i, p i ∧ ∀ j, p j → i ≤ j from
    this n n (Nat.le_refl _) hn
  intro k
  induction k with
  | zero => intro m hm h; exact ⟨m,h,fun j _ => by omega⟩
  | succ k ih =>
    intro m hm h
    by_cases hx : ∃ i, i ≤ k ∧ p i
    · obtain ⟨i,hi,he⟩ := hx
      exact ih i hi he
    · refine ⟨m,h,fun j hj => ?_⟩
      have : ¬ j ≤ k := fun h' => hx ⟨j,h',hj⟩
      omega

/-- The integer optimum is attained even for the empty word. -/
theorem core_optimum (f : Word d → Bool) :
    ∃ k, k ≤ d ∧ CoreBound f k false ∧ CoreWitness f k := by
  have hd : CoreWitness f d := by
    refine ⟨fun _ => True,fun x => zero d = x,⟨trivial,fun _ _ => trivial⟩,
      ⟨rfl,?_⟩,fun _ _ => trivial,?_,?_⟩
    · rintro x y rfl rfl; exact (selfAdd _).symm
    · rintro x y _ rfl; simp [Diff]
    · have h : sizeOfSet (fun v => zero d = v) = 1 := singleton (zero d)
      rw [h, Nat.mul_one]
      simp [sizeOfSet,mark,total_const]
  obtain ⟨k,hk,hmin⟩ := minimum _ d hd
  refine ⟨k,hmin d hd,?_,hk⟩
  intro P D hp hs hi hm _
  obtain ⟨i,hi',he⟩ := sub_size hp
  obtain ⟨j,hj',he'⟩ := sub_size hs
  have eq : 2^(d+d-(i+j)) * (sizeOfSet P * sizeOfSet D) = 2^d * 2^d := by
    rw [he,he',← Nat.pow_add,← Nat.pow_add, Nat.sub_add_cancel (by omega),Nat.pow_add]
  have hb := hmin _ ⟨P,D,hp,hs,hi,hm,eq⟩
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hb))
    (Nat.le_of_eq eq)

/-- Exact optimum over all pairs of crossed subspaces on a disjoint sum. -/
theorem additive_exact (f g : Word d → Bool) :
    ∃ a b, (CoreBound f a false ∧ CoreWitness f a) ∧
      (CoreBound g b false ∧ CoreWitness g b) ∧
      (∀ U W, PairSub U → PairSub W → PairCross f g U W →
        2^(a+b) * (pairSize U * pairSize W) ≤ (2^d * 2^d) * (2^d * 2^d)) ∧
      (∃ U W, PairSub U ∧ PairSub W ∧ (∀ u v, W u v → U u v) ∧ PairCross f g U W ∧
        2^(a+b) * (pairSize U * pairSize W) = (2^d * 2^d) * (2^d * 2^d)) := by
  obtain ⟨a,_,ha,he⟩ := core_optimum f
  obtain ⟨b,_,hb,he'⟩ := core_optimum g
  exact ⟨a,b,⟨ha,he⟩,⟨hb,he'⟩,fun _ _ => additive_lower ha hb,additive_upper he he'⟩

end Slice.Block
