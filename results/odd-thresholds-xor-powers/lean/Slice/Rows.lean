import Slice.Header

namespace Slice
open scoped Classical
variable {d r n : Nat}

/-- An external table agrees with a reference on these (possibly repeated)
    parity questions. The order of the list is irrelevant to agreement. -/
def Agrees (rows : List (Word d)) (a b : Word d) : Prop :=
  ∀ v ∈ rows, dot v b = dot v a

theorem agrees_cons (v : Word d) (vs : List (Word d)) (a b : Word d) :
    Agrees (v::vs) a b ↔ dot v b = dot v a ∧ Agrees vs a b := by
  simp [Agrees]

theorem agrees_self (vs : List (Word d)) (a : Word d) : Agrees vs a a :=
  fun _ _ => rfl

theorem character (L : Word d → Word r) (hi : independent L) (j : Word r) :
    ∃ v : Word d, ∃ b : Bool, ∀ x, dot j (L x) = (dot v x ^^ b) := by
  by_cases hj : j = zero r
  · exact ⟨zero d,false,fun x => by simp [hj,dot_zero]⟩
  · obtain ⟨v,_,b,h⟩ := hi j hj
    exact ⟨v,b,h⟩

def prependRow (v a : Word d) (L : Word d → Word r) (x : Word d) : Word (r+1) :=
  .cons (dot v x ^^ dot v a) (L x)

theorem prepend_independent (v a : Word d) (L : Word d → Word r)
    (hi : independent L) (ha : L a = zero r)
    (b : Word d) (hb : L b = zero r) (hne : dot v b ≠ dot v a) :
    independent (prependRow v a L) := by
  intro j hj
  cases j with
  | cons c j =>
    cases c with
    | false =>
      have hn : j ≠ zero r := fun h => hj (by simp [h,zero])
      obtain ⟨w,hw,z,he⟩ := hi j hn
      exact ⟨w,hw,z,fun x => by simp [prependRow,dot,he]⟩
    | true =>
      obtain ⟨w,z,he⟩ := character L hi j
      have ne : xorWord v w ≠ zero d := by
        intro eq
        have hv := (xor_zero v w).mp eq
        have h1 := he a
        have h2 := he b
        rw [ha,dot_comm j,dot_zero,← hv] at h1
        rw [hb,dot_comm j,dot_zero,← hv] at h2
        exact hne (by cases z <;> cases a1 : dot v a <;> cases b1 : dot v b <;> simp [a1,b1] at h1 h2 ⊢)
      refine ⟨xorWord v w,ne,dot v a ^^ z,fun x => ?_⟩
      rw [prependRow,dot,Bool.true_and,he,dot_comm (xorWord v w),dot_xor,
        dot_comm x v, dot_comm x w]
      cases dot v x <;> cases dot w x <;> cases dot v a <;> cases z <;> rfl

/-- Eliminate dependent equations without choosing coordinates for a basis. -/
theorem compress_rows (vs : List (Word d)) (a : Word d) :
    ∃ r, r ≤ vs.length ∧ ∃ L : Word d → Word r, independent L ∧
      ∀ x, L x = zero r ↔ Agrees vs a x := by
  induction vs with
  | nil =>
    refine ⟨0,Nat.zero_le _,fun _ => .nil,?_,fun x => by simp [Agrees,zero]⟩
    intro j hj
    cases j
    exact (hj rfl).elim
  | cons v vs ih =>
    obtain ⟨r,hr,L,hi,hL⟩ := ih
    by_cases ex : ∃ b, L b = zero r ∧ dot v b ≠ dot v a
    · obtain ⟨b,hb,hne⟩ := ex
      refine ⟨r+1, Nat.succ_le_succ hr,prependRow v a L,
        prepend_independent v a L hi ((hL a).mpr (agrees_self _ _)) b hb hne,?_⟩
      intro x
      rw [agrees_cons]
      change Word.cons _ (L x) = Word.cons false (zero r) ↔ _
      rw [Word.cons.injEq,hL]
      cases dot v x <;> cases dot v a <;> simp
    · refine ⟨r, Nat.le_succ_of_le hr,L,hi,?_⟩
      intro x
      rw [agrees_cons,← hL]
      exact ⟨fun h => ⟨Classical.byContradiction (fun hn => ex ⟨x,h,hn⟩), h⟩,And.right⟩

/-- Codimension measured from the size of the zero fiber. -/
noncomputable def rowRank (vs : List (Word d)) :=
  d - (total (fun x => mark (Agrees vs (zero d) x))).log2

theorem rank_witness (vs : List (Word d)) (a : Word d) :
    rowRank vs ≤ vs.length ∧
    ∃ L : Word d → Word (rowRank vs), independent L ∧
      ∀ x, L x = zero (rowRank vs) ↔ Agrees vs a x := by
  obtain ⟨r,hr,L,hi,hl⟩ := compress_rows vs (zero d)
  have ht := flat_size L hi
  have eq (x : Word d) : mark (Agrees vs (zero d) x) = ok (!iszero (L x)) := by
    unfold mark
    split
    · rename_i h
      rw [(iszero_iff _).mpr ((hl x).mpr h)]
      rfl
    · rename_i h
      have hn : iszero (L x) = false := by
        cases he : iszero (L x)
        · rfl
        · exact (h ((hl x).mp ((iszero_iff _).mp he))).elim
      rw [hn]; rfl
  let m := total (fun x => ok (!iszero (L x)))
  change 2^r * m = 2^d at ht
  have hd : r ≤ d := by
    have hm : 1 ≤ m := by
      by_cases hz : m = 0
      · rw [hz,Nat.mul_zero] at ht
        have := Nat.two_pow_pos d
        omega
      · omega
    have hh := Nat.mul_le_mul_left (2^r) hm
    rw [Nat.mul_one,ht] at hh
    exact Nat.le_of_not_lt (fun h => Nat.not_lt_of_ge hh (Nat.pow_lt_pow_right (by decide) h))
  have hm : m = 2^(d-r) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos r)
    rw [ht, ← Nat.pow_add,Nat.add_sub_of_le hd]
  have er : rowRank vs = r := by
    unfold rowRank
    simp only [eq]
    change d - m.log2 = r
    rw [hm,Nat.log2_two_pow]
    omega
  rw [er]
  refine ⟨hr,fun x => L (xorWord x a),?_,?_⟩
  · intro j hj
    obtain ⟨v,hv,c,hc⟩ := hi j hj
    refine ⟨v,hv,dot v a ^^ c,fun x => ?_⟩
    rw [hc,dot_xor,Bool.xor_assoc]
  · intro x
    rw [hl]
    unfold Agrees
    apply forall_congr'
    intro v
    apply forall_congr'
    intro _
    rw [dot_xor,dot_comm v (zero d),dot_zero]
    cases dot v x <;> cases dot v a <;> decide

theorem rows_certify (vs : List (Word d)) (a : Word d) (F : Word d → Word n)
    (hp : ∀ b, Agrees vs a b → F b = F a) :
    Certified F (F a) (rowRank vs) := by
  obtain ⟨_,L,hi,hl⟩ := rank_witness vs a
  exact ⟨L,fun b hb => hp b ((hl b).mp hb), hi⟩

end Slice
