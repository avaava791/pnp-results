module
public import Exchange
public import Flat
public import Mathlib.Data.Finset.Max
@[expose] public section
open scoped Classical
open Upper History
namespace Sharp
variable {p b m : Nat}

theorem finalStep (hp : 2 ≤ p) (big : p < H p)
    (eq : (m+1)*H p = p*b) (d c : Fin p → Nat)
    (run : Run p m (List.ofFn d)) : Fits d c (p-2+b) := by
  obtain ⟨a,s,inj,_,yes,no,low,ok⟩ := early d c 0
  have off (i) (hi : a i = false) : c i < p := (no i hi).trans_lt (by simp)
  let rs := List.ofFn fun i => (⟨d i,a i,if a i then 0 else c i⟩ : Upper.Row)
  let d' := fun i => Network.pay (d i) (c i) (a i)
  obtain ⟨e,he,perm,sorted⟩ := reorder d'
  have sur := Finite.surjective_of_injective he
  have next : Run p (m+1) (List.ofFn (d' ∘ e)) := by
    have priorEq : rs.map Row.old = List.ofFn d := by rw [List.map_ofFn]; rfl
    have newEq : rs.map Row.next = List.ofFn d' := by rw [List.map_ofFn]; rfl
    apply Run.step (rs:=rs) _ ok _ sorted
    · rw [priorEq]; exact run
    · rw [newEq]; exact perm
  rcases dichotomy _ (by omega) eq next with good|flat
  · let f := fun i => (sur i).choose
    have fe (i) : e (f i) = i := (sur i).choose_spec
    refine ⟨a,fun i => (f i).val,⟨s,inj,yes⟩,?_,fun i => (f i).isLt,off,?_⟩
    · intro i j h
      exact (fe i).symm.trans ((congrArg e (Fin.ext h)).trans (fe j))
    · intro i
      have h := good (f i)
      rw [Function.comp_apply,fe] at h
      exact h
  · apply repair hp d c a s inj yes off (by simpa using low)
    · intro i
      obtain ⟨j,rfl⟩ := sur i
      exact flat j
    · intro i hi
      by_contra! hn
      have pos := position run i.val (by simp)
      rw [List.getElem_ofFn,cap] at pos
      change p * (d i + (i.val+1)) ≤ p*p + m*H p at pos
      rw [Nat.add_mul,Nat.one_mul] at eq
      have h := Nat.mul_le_mul_left p (show b+p ≤ d i + (i.val+1) + 1 by omega)
      rw [Nat.mul_add, Nat.mul_add p (d i + _), Nat.mul_one] at h
      omega

#print axioms finalStep
end Sharp

namespace DAG.Graph
open Sharp
variable (G : Graph) {p b : Nat}
theorem beforeLast (p n : Nat) : G.ready p (G.shared.filter (fun j => j<n)) := by
    induction n with
    | zero =>
      simp only [Nat.not_lt_zero,Finset.filter_false]
      refine ⟨fun _ _ => false,by simp,?_⟩
      simpa [List.ofFn_const] using (Run.start (p:=p))
    | succ n ih =>
      by_cases hn : n ∈ G.shared
      · have eq : G.shared.filter (fun j => j < n+1) =
            insert n (G.shared.filter (fun j => j < n)) := by
          ext j
          simp only [Finset.mem_filter,Finset.mem_insert]
          by_cases e : j = n
          · subst j; simp [hn]
          · simp only [e,false_or]; rw [show j < n+1 ↔ j < n by omega]
        rw [eq]
        exact G.advance ih (fun _ hk => (Finset.mem_filter.mp hk).2)
      · have eq : G.shared.filter (fun j => j < n+1) =
            G.shared.filter (fun j => j < n) := by
          ext j
          simp only [Finset.mem_filter]
          by_cases e : j = n
          · subst j; simp [hn]
          · rw [show j < n+1 ↔ j < n by omega]
        rwa [eq]

open LocalTree.Tree

theorem closeLast {S : Finset Nat} {j : Nat} {v : Fin p → Reading}
    (splitS : G.shared = insert j S) (later : ∀ k ∈ S, k < j)
    (old : ∀ k ∈ S, G.Yes v k ∧ ∀ i, G.No p (v i) k)
    (absent : ¬G.Packed p)
    (fit : Fits (fun i => ∑ k ∈ S, G.due p (v i) k)
      (fun i => G.cost p (v i) j) b) : G.Stop b := by
  have fresh : j ∉ S := fun h => (later _ h).false
  let d := fun i => ∑ k ∈ S, G.due p (v i) k
  let c := fun i => G.cost p (v i) j
  obtain ⟨a,t,⟨s,inj,yes⟩,ti,tl,no,bill⟩ := fit
  let w := fun i => setBit (v i) j (a i)
  have prev (i) (k) (hk : k ∈ S) : w i k = v i k := by simp [w,setBit,(later k hk).ne]
  have same (i) (k) (hk : k ∈ S) : G.cost p (w i) k = G.cost p (v i) k :=
    G.stable _ _ _ _ (later k hk).le
  have now (i) : G.cost p (w i) j = c i := G.stable _ _ _ _ le_rfl
  have flag (i) : w i j = a i := by simp [w,setBit]
  apply G.finish absent w _ t ti tl
  · intro i
    rw [splitS,Finset.sum_insert fresh,Nat.add_comm (G.due _ _ _)]
    have bal : (∑ k ∈ S, G.due p (w i) k) = d i := by
      apply Finset.sum_congr rfl
      intro k hk
      simp only [due,prev i k hk,same i k hk]
    rw [bal,due,now,flag]
    exact bill i
  · rw [splitS]
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · unfold Yes No
      simp_rw [flag,now]
      exact ⟨⟨s,inj,yes⟩,no⟩
    · unfold Yes No
      simp_rw [prev _ _ hk,same _ _ hk]
      exact old k hk

theorem strict (hp : 2 ≤ p) (big : p < H p) (ne : 0 < G.shared.card)
    (eq : G.shared.card * H p = p*b) (absent : ¬G.Packed p) :
    G.Stop (p-2+b) := by
  let j := G.shared.max' (Finset.card_pos.mp ne)
  let S := G.shared.filter (fun k => k < j)
  have later (k) (hk : k ∈ S) : k < j := (Finset.mem_filter.mp hk).2
  have fresh : j ∉ S := fun h => (later _ h).false
  have splitS : G.shared = insert j S := by
    ext k
    rw [Finset.mem_insert]
    constructor
    · intro h
      have le : k ≤ j := Finset.le_max' _ _ h
      exact or_iff_not_imp_left.mpr fun he => Finset.mem_filter.mpr ⟨h,lt_of_le_of_ne le he⟩
    · rintro (rfl|h)
      · exact Finset.max'_mem _ _
      exact (Finset.mem_filter.mp h).1
  rw [splitS,Finset.card_insert_of_notMem fresh] at eq
  obtain ⟨v,old,run⟩ := G.beforeLast p j
  let d := fun i => ∑ k ∈ S, G.due p (v i) k
  let c := fun i => G.cost p (v i) j
  obtain ⟨a,t,⟨s,inj,yes⟩,ti,tl,no,bill⟩ := finalStep hp big eq d c run
  exact G.closeLast splitS later old absent ⟨a,t,⟨s,inj,yes⟩,ti,tl,no,bill⟩

theorem fifteen (ne : 0 < G.shared.card) (absent : ¬G.Packed 16) :
    G.Stop (14+4*G.shared.card) := by
  apply G.strict (p:=16) (b:=4*G.shared.card) (by decide) (by decide) ne _ absent
  change G.shared.card * 64 = 16 * (4*G.shared.card)
  omega

#print axioms beforeLast
#print axioms strict
#print axioms fifteen
end DAG.Graph
