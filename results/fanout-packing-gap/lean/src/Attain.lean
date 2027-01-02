module
public import UpperDAG
@[expose] public section
open LocalTree Tree Profile
open scoped Classical
noncomputable section
namespace Enumeration
variable {k b r p : Nat}
abbrev Inputs (T : Grove k) := ∀ i, (T i).Input
def semantics (T : Grove k) (x : Inputs T) (v : Reading) :=
  ∀ i : Fin (k+1), v i.val = true ↔ (T i).holds v (x i)
def successful (T : Grove k) (p : Nat) :=
  ∃ (x : Fin p → Inputs T) (v : Fin p → Reading),
    (∀ j, semantics T (x j) (v j) ∧ v j k = true) ∧
    ∀ j l, j ≠ l → ∀ i, (T i).disj (x j i) (x l i)
def resistant (T : Grove k) (b : Nat) :=
  ∀ (x : Inputs T) (v : Reading), semantics T x v → v k = false →
    b ≤ ∑ i, (T i).removed (x i)

def ordered (T : Grove k) :=
  ∀ (i : Fin (k+1)) (v w : Reading), (∀ j < i.val, v j = true → w j = true) →
    ∀ x, (T i).holds v x → (T i).holds w x

theorem earlier {i : Fin (k+1)} {t : Tree} {a : Sig (k+1) r b}
    (h : Enc Fin.val i t a) (v w : Reading)
    (le : ∀ j < i.val, v j = true → w j = true) :
    ∀ x, t.holds v x → t.holds w x := by
  induction h with
  | base => exact fun _ => id
  | tap j lt => exact fun _ => le _ lt
  | step op _ _ ih ig =>
    cases op
    · exact fun x => Or.imp (ih x.1) (ig x.2)
    · exact fun x hx => ⟨ih x.1 hx.1,ig x.2 hx.2⟩

variable {T : Grove k}

theorem evaluate (ord : ordered T) (x : Inputs T) : ∃ v, semantics T x v := by
  suffices ∀ n : Nat, ∃ v : Reading, ∀ i : Fin (k+1), i.val < n →
      (v i.val = true ↔ (T i).holds v (x i)) by
    obtain ⟨v,h⟩ := this (k+1)
    exact ⟨v,fun i => h i i.isLt⟩
  intro n
  induction n with
  | zero => exact ⟨fun _ => false,fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨v,hv⟩ := ih
    by_cases inRange : n < k+1
    · let a : Fin (k+1) := ⟨n,inRange⟩
      let w := fun j => if j = n then decide ((T a).holds v (x a)) else v j
      refine ⟨w,fun i hi => ?_⟩
      have same (j) (hj : j < i.val) : w j = v j := by
        simp [w,show j ≠ n by omega]
      have eq : (T i).holds w (x i) ↔ (T i).holds v (x i) :=
        ⟨ord i w v (fun j hj => (same j hj) ▸ id) _,
         ord i v w (fun j hj => by rw [same j hj]; exact id) _⟩
      rw [eq]
      by_cases e : i.val = n
      · have f : i = a := Fin.ext e
        subst i
        simp [w,a]
      · simpa only [w,ite_eq_right e] using hv i (by omega)
    · exact ⟨v,fun i _ => hv i (by omega)⟩


theorem exactPack (ord : ordered T) : successful T p ↔ many Fin.val T p := by
  constructor
  · rintro ⟨x,v,h,d⟩
    exact ⟨v,fun j => (h j).2,fun i => ⟨fun j => x j i,fun j l ne => d j l ne i,
      fun j hj => ((h j).1 i).mp hj⟩⟩
  · rintro ⟨v,o,h⟩
    unfold Able at h
    choose y dy hy using h
    let x : Fin p → Inputs T := fun j i => y i j
    choose w hw using fun j => evaluate ord (x j)
    refine ⟨x,w,fun j => ⟨hw j,?_⟩,fun j l ne i => dy i j l ne⟩
    suffices ∀ i : Fin (k+1), v j i.val = true → w j i.val = true from
      this (Fin.last k) (o j)
    intro i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      intro vi
      apply (hw j i).mpr
      apply ord i (v j) (w j) _ _ (hy i j vi)
      intro u hu
      exact ih ⟨u,by omega⟩ hu

theorem protection (h : high Fin.val T b) : resistant T b := by
  intro x v ok no
  apply le_trans (h v no)
  apply Finset.sum_le_sum
  intro i _
  split
  · exact Nat.zero_le _
  · exact min_cost _ _ _ _ (fun t => (by assumption : ¬v i.val = true) ((ok i).mpr t))

theorem attain {r : Nat} (h : feasible k r b) :
    ∃ T : Grove k, (∀ i, ∃ x : Sig (k+1) r b, Enc Fin.val i (T i) x) ∧ ordered T ∧ successful T r ∧ ¬successful T (r+1) ∧ resistant T b := by
  have inj : Function.Injective (Fin.val : Fin (k+1) → Nat) := fun _ _ => Fin.ext
  obtain ⟨T,ok,y,n,z⟩ := (realize inj).mp h
  have ord : ordered T := by
    intro i
    obtain ⟨a,ha⟩ := ok i
    exact earlier ha
  exact ⟨T,ok,ord,(exactPack ord).mpr y,mt (exactPack ord).mp n,protection z⟩

theorem sandwich (pos : 0 < M k r) :
    (∀ G : DAG.Graph, G.shared.card = k → G.Packed r → ¬G.Packed (r+1) → G.Stop (M k r)) ∧
    ∃ T : Grove k, (∀ i, ∃ x : Sig (k+1) r (M k r), Enc Fin.val i (T i) x) ∧ ordered T ∧ successful T r ∧ ¬successful T (r+1) ∧ resistant T (M k r) := by
  constructor
  · intro G eq y n
    rw [← eq]
    exact G.finite_upper y n
  · apply attain (r:=r)
    by_contra bad
    unfold M at *
    have eq : Nat.findGreatest (feasible k r) (bound k r) = 0 := Nat.findGreatest_eq_zero_iff.mpr (by
      intro i hi lt hi'
      exact bad (Nat.findGreatest_spec lt hi'))
    omega

#print axioms evaluate
#print axioms exactPack
#print axioms protection
#print axioms attain
#print axioms sandwich
end Enumeration
end
