import Slice.BlockCount

namespace Slice.Block
open scoped Classical
variable {d c : Nat} {P : Word d → Prop} {f : Word d → Bool}

/-- The two cosets obtained by adjoining a single direction. -/
private def extend (P : Word d → Prop) (v x : Word d) : Prop :=
  P x ∨ ∃ u, P u ∧ x = xorWord u v

private theorem sub_extend (hp : Sub P) (v : Word d) : Sub (extend P v) := by
  constructor
  · exact .inl hp.z
  · rintro x y (hx | ⟨a,ha,rfl⟩) (hy | ⟨b,hb,rfl⟩)
    · exact .inl (hp.add hx hy)
    · exact .inr ⟨_, hp.add hx hb, (assoc _ _ _).symm⟩
    · exact .inr ⟨_, hp.add ha hy, by rw [assoc, comm v y, assoc]⟩
    · exact .inl (by rw [shuffle,selfAdd,add0]; exact hp.add ha hb)

private theorem size_extend (hp : Sub P) {v : Word d} (hv : ¬P v) :
    sizeOfSet (extend P v) = 2 * sizeOfSet P := by
  have h (x : Word d) :
      mark (extend P v x) = mark (P x) + mark (P (xorWord x v)) := by
    have e : (∃ u, P u ∧ x = xorWord u v) ↔ P (xorWord x v) := by
      constructor
      · rintro ⟨u,hu,rfl⟩; simpa only [cancel]
      · exact fun hx => ⟨_,hx,(cancel _ _).symm⟩
    by_cases hx : P x
    · have hxv : ¬P (xorWord x v) := fun h' => hv ((sub_translate hp hx v).mp
        (by rw [comm]; exact h'))
      simp [extend,mark,hx,hxv]
    · simp [extend,mark,e,hx]
  unfold sizeOfSet
  simp only [h,total_add,shift_sum v (fun x => mark (P x)),Nat.two_mul]

/-- A bit affine on P is fixed by at most one additional linear test. -/
private theorem affine_cost (hp : Sub P) (hc : Hard f c)
    (hd : ∀ x y, P x → P y → Diff f x y) :
    2^c * sizeOfSet P ≤ 2 * 2^d := by
  let K := fun x => P x ∧ f x = f (zero d)
  have hk : Sub K := by
    constructor
    · exact ⟨hp.z,rfl⟩
    · rintro x y ⟨hx,ex⟩ ⟨hy,ey⟩
      refine ⟨hp.add hx hy, ?_⟩
      rw [hd x y hx hy,ex,ey]
      cases f (zero d) <;> rfl
  have hb := hc K hk (fun _ hx => hx.2)
  by_cases hs : ∀ x, P x → f x = f (zero d)
  · have := hc P hp hs
    omega
  · obtain ⟨v,hv,hn⟩ : ∃ v, P v ∧ f v ≠ f (zero d) := by
      exact Classical.byContradiction (fun h => hs (fun x hx =>
        Classical.byContradiction (fun hn => h ⟨x,hx,hn⟩)))
    have he : P = extend K v := by
      funext x
      apply propext
      constructor
      · intro hx
        by_cases hu : f x = f (zero d)
        · exact .inl ⟨hx,hu⟩
        · refine .inr ⟨xorWord x v, ⟨hp.add hx hv, ?_⟩, (cancel _ _).symm⟩
          rw [hd x v hx hv]
          have bit : ∀ a b z : Bool, a ≠ z → b ≠ z → (a ^^ b ^^ z) = z := by decide
          exact bit _ _ _ hu hn
      · rintro (hx | ⟨u,hu,rfl⟩)
        · exact hx.1
        · exact hp.add hu.1 hv
    rw [he,size_extend hk (fun hv' => hn hv'.2),Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ hb

/-- Only differences at the origin are assumed. Expand both cosets explicitly. -/
private theorem diff_extend (hp : Sub P) {v : Word d}
    (hd : ∀ x y, P x → P y → Diff f x y) (hv : ∀ x, P x → Diff f x v) :
    ∀ x y, extend P v x → extend P v y → Diff f x y := by
  rintro x y (hx | ⟨a,ha,rfl⟩) (hy | ⟨b,hb,rfl⟩)
  · exact hd _ _ hx hy
  · unfold Diff
    rw [← assoc,hv _ (hp.add hx hb),hd _ _ hx hb,hv _ hb]
    cases f x <;> cases f b <;> cases f v <;> cases f (zero d) <;> rfl
  · unfold Diff
    rw [assoc,comm v y,← assoc,hv _ (hp.add ha hy),hd _ _ ha hy,hv _ ha]
    cases f a <;> cases f y <;> cases f v <;> cases f (zero d) <;> rfl
  · unfold Diff
    rw [shuffle,selfAdd,add0,hd _ _ ha hb,hv _ ha,hv _ hb]
    cases f a <;> cases f b <;> cases f v <;> cases f (zero d) <;> rfl

/-- A charge of c requires every linearity subspace through the anchor
    to have codimension at least c-1. This subsumes constant certificates. -/
def Charge (f : Word d → Bool) (c : Nat) : Prop :=
  ∀ P, Sub P → (∀ x y, P x → P y → Diff f x y) →
    2^c * sizeOfSet P ≤ 2 * 2^d

theorem charge_of_hard (hc : Hard f c) : Charge f c :=
  fun _ hp hd => affine_cost hp hc hd

theorem charge_two (hn : Nonlinear f) : Charge f 2 := by
  intro L hl hd
  obtain ⟨x,y,hxy⟩ := hn
  obtain ⟨v,hv⟩ : ∃ v, ¬L v := by
    by_cases hx : L x
    · exact ⟨y,fun hy => hxy (hd x y hx hy)⟩
    · exact ⟨x,hx⟩
  have hs : 2 * sizeOfSet L ≤ 2^d := by
    rw [← size_extend hl hv]
    apply Nat.le_trans (m := total (fun _ : Word d => 1))
    · apply total_mono
      intro u
      unfold mark
      split <;> decide
    · simp [total_const]
  omega

theorem charge_max (hn : Nonlinear f) (hc : Hard f c) : Charge f (max 2 c) := by
  by_cases h : 2 ≤ c
  · rw [Nat.max_eq_right h]; exact charge_of_hard hc
  · rw [Nat.max_eq_left (by omega : c ≤ 2)]; exact charge_two hn

/-- Opposite directions in one block pay the cost of a constant certificate. -/
theorem local_charge {d c : Nat} {L R : Word d → Prop} {f : Word d → Bool}
    (hl : Sub L) (hr : Sub R) (hn : Nonlinear f) (hc : Charge f c)
    (hd : ∀ x y, L x → R y → Diff f x y) :
    2^c * (sizeOfSet L * sizeOfSet R) ≤ 2^d * 2^d := by
  by_cases he : L = R
  · subst R
    obtain ⟨x,y,hxy⟩ := hn
    obtain ⟨v,hv⟩ : ∃ v, ¬L v := by
      by_cases hx : L x
      · exact ⟨y,fun hy => hxy (hd x y hx hy)⟩
      · exact ⟨x,hx⟩
    have hs : 2 * sizeOfSet L ≤ 2^d := by
      rw [← size_extend hl hv]
      apply Nat.le_trans (m := total (fun _ : Word d => 1))
      · apply total_mono
        intro u
        unfold mark
        split <;> decide
      · simp [total_const]
    rw [← Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_right _ (hc _ hl hd))
    rw [Nat.mul_comm 2, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hs
  · let M := fun x => L x ∧ R x
    have hm : Sub M :=
      ⟨⟨hl.z,hr.z⟩,fun hx hy => ⟨hl.add hx.1 hy.1,hr.add hx.2 hy.2⟩⟩
    obtain ⟨v,hv,hout⟩ : ∃ v, (L v ∨ R v) ∧ ¬M v := by
      apply Classical.byContradiction
      intro h
      apply he
      funext u
      apply propext
      exact ⟨fun hu => Classical.byContradiction (fun hn => h ⟨u,.inl hu,fun e => hn e.2⟩),
             fun hu => Classical.byContradiction (fun hn => h ⟨u,.inr hu,fun e => hn e.1⟩)⟩
    have hcross (x) (hx : M x) : Diff f x v := by
      rcases hv with hv | hv
      · unfold Diff
        rw [comm,hd _ _ hv hx.2,Bool.xor_comm (f v)]
      · exact hd _ _ hx.1 hv
    have ha := hc _ (sub_extend hm v)
      (diff_extend hm (fun _ _ hx hy => hd _ _ hx.1 hy.2) hcross)
    rw [size_extend hm hout, Nat.mul_left_comm] at ha
    have hbound : 2^c * sizeOfSet M ≤ 2^d := by omega
    apply Nat.le_trans (Nat.mul_le_mul_left _ (inter_count hl hr))
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ hbound

theorem local_cost {d c : Nat} {L R : Word d → Prop} {f : Word d → Bool}
    (hl : Sub L) (hr : Sub R) (hn : Nonlinear f) (hc : Hard f c)
    (hd : ∀ x y, L x → R y → Diff f x y) :
    2^c * (sizeOfSet L * sizeOfSet R) ≤ 2^d * 2^d :=
  local_charge hl hr hn (charge_of_hard hc) hd

end Slice.Block
