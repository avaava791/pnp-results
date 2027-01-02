module
public import Seed
@[expose] public section
open LocalTree Tree Profile
open scoped Classical
noncomputable section
namespace Enumeration
variable {k b r : Nat} {T : Grove k}

/-- Syntactic order, with an arbitrary fixed dummy signature size. -/
def valid (T : Grove k) := ∀ i, ∃ x : Sig (k+1) 0 0, Enc Fin.val i (T i) x

theorem changeSize {t : Tree} {i : Fin (k+1)} {a : Sig (k+1) r b}
    (h : Enc Fin.val i t a) (s c : Nat) :
    ∃ x : Sig (k+1) s c, Enc Fin.val i t x := by
  induction h with
  | base => exact ⟨_,.base⟩
  | tap j lt => exact ⟨_,.tap j lt⟩
  | step op _ _ ih il =>
    obtain ⟨_,x⟩ := ih
    obtain ⟨_,y⟩ := il
    exact ⟨_,.step op x y⟩

theorem order (h : valid T) : ordered T := by
  intro i
  obtain ⟨_,hi⟩ := h i
  exact earlier hi

theorem block (ord : ordered T) (v : Reading) (off : v k = false)
    (ok : ∀ i : Fin (k+1), v i.val = false → (T i).price b v < b) :
    ∃ (x : Inputs T) (w : Reading), semantics T x w ∧ w k = false ∧
      (∑ i, (T i).removed (x i)) = ∑ i, if v i.val then 0 else (T i).price b v := by
  have localCut (i : Fin (k+1)) : ∃ y : (T i).Input,
      (v i.val = false → ¬(T i).holds v y) ∧
      (T i).removed y = (if v i.val then 0 else (T i).price b v) := by
    cases h : v i.val with
    | true => exact ⟨_,by simp, (T i).full_cost⟩
    | false =>
      obtain ⟨y,hy,d⟩ := (T i).deletion _ _ (ok i h)
      exact ⟨y,fun _ => hy,d⟩
  choose x hx dx using localCut
  obtain ⟨w,hw⟩ := evaluate ord x
  refine ⟨x,w,hw,?_,Finset.sum_congr rfl (fun i _ => dx i)⟩
  suffices ∀ i : Fin (k+1), w i.val = true → v i.val = true from
    Bool.eq_false_iff.mpr fun h => Bool.false_ne_true
      (off.symm.trans (this (Fin.last k) h))
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro wi
    by_contra hn
    apply hx i (Bool.eq_false_iff.mpr hn)
    apply ord i w v _ _ ((hw i).mp wi)
    intro j hj
    exact ih ⟨j,by omega⟩ hj

theorem iffHigh (ord : ordered T) : resistant T b ↔ high Fin.val T b := by
  refine ⟨?_,protection⟩
  intro h v off
  by_contra! low
  have ok (i : Fin (k+1)) (hi : v i.val = false) : (T i).price b v < b := by
    have eq := Finset.univ.sum_erase_add
      (fun j : Fin (k+1) => if v j.val then 0 else (T j).price b v) (Finset.mem_univ i)
    rw [hi] at eq
    simp only [Bool.false_eq_true,ite_false] at eq
    omega
  obtain ⟨x,w,hw,o,d⟩ := block ord v off ok
  exact low.not_ge ((h x w hw o).trans d.le)


def strongAt (T : Grove k) (r : Nat) (i : Fin (k+1)) (v : Reading) :=
  ¬ ∃ x : (T i).Input, ¬(T i).holds v x ∧ (T i).removed x ≤ r

theorem greedy (ord : ordered T) (r : Nat) :
    ∃ v : Reading, ∀ i : Fin (k+1), v i.val = true ↔ strongAt T r i v := by
  let can := strongAt T r
  suffices ∀ n : Nat, ∃ v : Reading, ∀ i : Fin (k+1), i.val < n →
      (v i.val = true ↔ can i v) by
    obtain ⟨v,h⟩ := this (k+1)
    exact ⟨v,fun i => h i i.isLt⟩
  intro n
  induction n with
  | zero => exact ⟨fun _ => false,fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨v,hv⟩ := ih
    by_cases inRange : n < k+1
    · let a : Fin (k+1) := ⟨n,inRange⟩
      let w := fun j => if j = n then decide (can a v) else v j
      refine ⟨w,fun i hi => ?_⟩
      have same (j) (hj : j < i.val) : w j = v j := by
        simp [w,show j ≠ n by omega]
      have eq : can i w ↔ can i v := by
        unfold can strongAt
        have hh (x : (T i).Input) : (T i).holds w x ↔ (T i).holds v x :=
          ⟨ord i w v (fun j hj => (same j hj) ▸ id) _,
           ord i v w (fun j hj => by rw [same j hj]; exact id) _⟩
        simp_rw [hh]
      rw [eq]
      by_cases e : i.val = n
      · have f : i = a := Fin.ext e
        subst i
        simp [w,a]
      · simpa only [w,ite_eq_right e] using hv i (by omega)
    · exact ⟨v,fun i _ => hv i (by omega)⟩



theorem ceiling (ord : ordered T) (no : ¬successful T (r+1)) (h : resistant T b) :
    b ≤ bound k r := by
  obtain ⟨v,hv⟩ := greedy ord r
  have switch (i : Fin (k+1)) : v i.val = true ↔ r < (T i).price (r+1) v := by
    rw [hv,strongAt,← price_le_iff _ _ (Nat.lt_succ_self r),not_le]
  have off : v k = false := by
    apply Bool.eq_false_iff.mpr
    intro vk
    apply no
    apply (exactPack ord).mpr
    refine ⟨fun _ => v,fun _ => vk,fun i => ?_⟩
    obtain ⟨x,hx,d⟩ := (T i).assigned_witnesses (fun _ : Fin (r+1) => v) (fun _ => v i.val)
      ⟨Fin.val,fun _ _ => Fin.ext,fun j hj =>
        lt_of_le_of_lt (Nat.le_of_lt_succ j.isLt) ((switch i).mp hj)⟩
    exact ⟨x,d,hx⟩
  have ok (i : Fin (k+1)) (hi : v i.val = false) : (T i).price (r+1) v < r+1 := by
    exact Nat.lt_succ_of_le (le_of_not_gt fun hc => Bool.false_ne_true
      (hi.symm.trans ((switch i).mpr hc)))
  obtain ⟨x,w,hw,o,d⟩ := block ord v off ok
  have goal := h x w hw o
  rw [d] at goal
  apply goal.trans
  calc
    _ ≤ ∑ _ : Fin (k+1), r := by
      apply Finset.sum_le_sum
      intro i _
      split
      · exact Nat.zero_le _
      · exact Nat.le_of_lt_succ (ok i (Bool.eq_false_iff.mpr (by assumption)))
    _ = bound k r := by simp [bound]

def classOf (k r : Nat) (T : Grove k) :=
  valid T ∧ successful T r ∧ ¬successful T (r+1)

theorem universal (h : classOf k r T) (res : resistant T b) : b ≤ M k r := by
  obtain ⟨validT,y,n⟩ := h
  have ord := order validT
  apply Nat.le_findGreatest (ceiling ord n res)
  have inj : Function.Injective (Fin.val : Fin (k+1) → Nat) := fun _ _ => Fin.ext
  apply (realize inj).mpr
  refine ⟨T,?_,(exactPack ord).mp y,mt (exactPack ord).mpr n,(iffHigh ord).mp res⟩
  intro i
  obtain ⟨_,hi⟩ := validT i
  exact changeSize hi _ _

theorem maximum (k r : Nat) (pos : 0 < r) :
    IsGreatest {b : Nat | ∃ T : Grove k, classOf k r T ∧ resistant T b} (M k r) := by
  constructor
  · obtain ⟨T,h,_,y,n,z⟩ := (sandwich (pos.trans_le (nonempty k r pos))).2
    refine ⟨T,⟨?_,y,n⟩,z⟩
    intro i
    obtain ⟨_,hi⟩ := h i
    exact changeSize hi 0 0
  · rintro b ⟨T,h,z⟩
    exact universal h z

#print axioms block
#print axioms iffHigh
#print axioms greedy
#print axioms ceiling
#print axioms universal
#print axioms maximum
end Enumeration
end
