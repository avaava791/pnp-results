import Slice.Rows
import Slice.BlockBase

/-!
The row-space step for finiteness of the first odd equality. A signature
is any binary word. The input may contain duplicate signatures. A sublist
selects a subset of occurrences without repetition. The extra parity bit
is placed first, which only permutes the columns of the paper matrix.
-/
namespace Slice.OddRank
open scoped Classical
variable {d : Nat}

def addRows : List (Word d) → Word d
  | [] => zero d
  | a :: as => xorWord a (addRows as)

def orthogonalTo (rows : List (Word d)) (x : Word d) : Prop :=
  ∀ a ∈ rows, dot a x = false

theorem orthogonal_iff (rows : List (Word d)) (x : Word d) :
    orthogonalTo rows x ↔ Agrees rows (zero d) x := by
  unfold orthogonalTo Agrees
  simp only [dot_comm _ (zero d), dot_zero]

theorem dot_left (a b x : Word d) :
    dot (xorWord a b) x = (dot a x ^^ dot b x) := by
  rw [dot_comm, dot_xor, dot_comm x a, dot_comm x b]

theorem dot_separates (a : Word d) (h : ∀ x, dot a x = false) : a = zero d := by
  induction a with
  | nil => rfl
  | @cons d b a ih =>
    have ha : a = zero d := by
      apply ih
      intro x
      simpa [dot] using h (.cons false x)
    have hb := h (.cons true (zero d))
    rw [ha, dot, dot_zero] at hb
    cases b
    · rw [ha]; rfl
    · contradiction

theorem sublist_orthogonal (rows ys : List (Word d)) (hy : ys.Sublist rows)
    (x : Word d) (hx : orthogonalTo rows x) : dot (addRows ys) x = false := by
  have all : orthogonalTo ys x := fun a ha => hx a (hy.subset ha)
  clear hy hx
  induction ys with
  | nil => exact dot_zero _
  | cons a ys ih =>
    rw [addRows, dot_left, all a (by simp), ih (fun b hb => all b (by simp [hb]))]
    rfl

/-- A word that annihilates the kernel is an XOR of selected rows.
The induction either omits the first row or uses a separating point to
show that subtracting the first row annihilates the remaining kernel. -/
theorem sublist_of_orthogonal (rows : List (Word d)) (e : Word d)
    (h : ∀ x, orthogonalTo rows x → dot e x = false) :
    ∃ ys, ys.Sublist rows ∧ addRows ys = e := by
  induction rows generalizing e with
  | nil =>
    exact ⟨[], .refl _, (dot_separates e fun x => h x (by simp [orthogonalTo])).symm⟩
  | cons a rows ih =>
    have extend (x : Word d) (hx : orthogonalTo rows x) (ha : dot a x = false) :
        dot e x = false := by
      apply h
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ha
      · exact hx b hb
    by_cases ex : ∃ x, orthogonalTo rows x ∧ dot e x = true
    · obtain ⟨x, hx, he⟩ := ex
      have ha : dot a x = true := by
        cases hax : dot a x
        · rw [extend x hx hax] at he
          contradiction
        · rfl
      have sub (y : Word d) (hy : orthogonalTo rows y) :
          dot (xorWord a e) y = false := by
        rw [dot_left]
        cases hay : dot a y
        · rw [extend y hy hay]; rfl
        · have hs : orthogonalTo rows (xorWord x y) := by
            intro b hb
            rw [dot_xor,hx b hb,hy b hb]
            rfl
          have hh := extend (xorWord x y) hs (by rw [dot_xor,ha,hay]; rfl)
          rw [dot_xor,he] at hh
          exact hh
      obtain ⟨ys,hy,hs⟩ := ih _ sub
      exact ⟨a::ys,hy.cons_cons a,by rw [addRows,hs,← Block.assoc,Block.selfAdd,Block.zeroAdd]⟩
    · obtain ⟨ys,hy,hs⟩ := ih e (fun x hx =>
        Bool.eq_false_iff.mpr fun bad => ex ⟨x,hx,bad⟩)
      exact ⟨ys,hy.cons a,hs⟩

noncomputable def kernelSize (rows : List (Word d)) :=
  total (fun x => mark (Agrees rows (zero d) x))

theorem kernel_size (rows : List (Word d)) :
    2 ^ rowRank rows * kernelSize rows = 2 ^ d := by
  obtain ⟨_,L,hi,hl⟩ := rank_witness rows (zero d)
  have hs := flat_size L hi
  have point (x : Word d) : mark (Agrees rows (zero d) x) = ok (!iszero (L x)) := by
    rw [← hl, ← iszero_iff]
    cases iszero (L x) <;> simp [mark, ok]
  unfold kernelSize
  simp only [point]
  exact hs

theorem rank_eq_iff (rows : List (Word d)) (e : Word d) :
    rowRank (e::rows) = rowRank rows ↔ ∃ ys, ys.Sublist rows ∧ addRows ys = e := by
  constructor
  · intro hr
    have hs : kernelSize (e::rows) = kernelSize rows := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (rowRank rows))
      rw [kernel_size, ← hr, kernel_size]
    apply sublist_of_orthogonal
    intro x hx
    apply Bool.eq_false_iff.mpr
    intro bad
    have hx' := (orthogonal_iff _ _).mp hx
    have hlt (y : Word d) :
        mark (Agrees (e::rows) (zero d) y) + mark (x = y) ≤ mark (Agrees rows (zero d) y) := by
      rw [agrees_cons, dot_comm e (zero d), dot_zero]
      by_cases eq : x = y
      · subst y
        simp [mark, hx', bad]
      · simp only [mark, ite_eq_right eq, Nat.add_zero]
        split
        · rename_i hy
          simp [hy.2]
        · exact Nat.zero_le _
    have ht := total_mono hlt
    rw [total_add, Slice.singleton] at ht
    change kernelSize (e::rows) + 1 ≤ kernelSize rows at ht
    omega
  · rintro ⟨ys,hy,rfl⟩
    have point (x : Word d) :
        mark (Agrees (addRows ys :: rows) (zero d) x) = mark (Agrees rows (zero d) x) := by
      have h : Agrees rows (zero d) x → dot (addRows ys) x = false :=
        fun hx => sublist_orthogonal rows ys hy x ((orthogonal_iff _ _).mpr hx)
      rw [agrees_cons,dot_comm _ (zero d),dot_zero]
      by_cases hx : Agrees rows (zero d) x
      · simp [mark, hx, h hx]
      · simp [mark, hx]
    unfold rowRank
    simp only [point]

def tagged (a : Word d) : Word (d+1) := .cons true a

theorem tagged_sum (xs : List (Word d)) :
    addRows (xs.map tagged) = Word.cons (decide (xs.length % 2 = 1)) (addRows xs) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.map_cons, addRows, ih, List.length_cons, tagged, xorWord, addRows]
    rw [Word.cons.injEq]
    rcases Nat.mod_two_eq_zero_or_one xs.length with h | h
    · simp [h, show (xs.length+1)%2=1 by omega]
    · simp [h, show (xs.length+1)%2=0 by omega]

/-- Exact row-rank criterion for an odd zero sum of given signatures. -/
theorem odd_zero_iff_rank (signatures : List (Word d)) :
    (∃ xs, xs.Sublist signatures ∧ xs.length % 2 = 1 ∧ addRows xs = zero d) ↔
    rowRank (tagged (zero d) :: signatures.map tagged) = rowRank (signatures.map tagged) := by
  rw [rank_eq_iff]
  constructor
  · rintro ⟨xs,hx,ho,hz⟩
    exact ⟨xs.map tagged,hx.map tagged,by simp [tagged_sum,ho,hz,tagged]⟩
  · rintro ⟨ys,hy,he⟩
    obtain ⟨xs,hx,rfl⟩ := List.sublist_map_iff.mp hy
    rw [tagged_sum,tagged,Word.cons.injEq] at he
    exact ⟨xs,hx,of_decide_eq_true he.1,he.2⟩

end Slice.OddRank
