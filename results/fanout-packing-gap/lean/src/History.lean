module
public import Output
public import Network
@[expose] public section
namespace History
open Upper LocalTree LocalTree.Tree Network
variable {p m : Nat}

theorem reorder (d : Fin p → Nat) : ∃ e : Fin p → Fin p, Function.Injective e ∧
    (List.ofFn d).Perm (List.ofFn (d ∘ e)) ∧ Desc (List.ofFn (d ∘ e)) := by
  let cmp := fun i j => decide (d i ≥ d j)
  let xs := List.ofFn (id : Fin p → Fin p)
  let ys := xs.mergeSort cmp
  have perm : xs.Perm ys := (List.mergeSort_perm xs cmp).symm
  have len : ys.length = p := perm.length_eq.symm.trans List.length_ofFn
  let e := fun i : Fin p => ys.get (Fin.cast len.symm i)
  have eq : List.ofFn e = ys := (List.ofFn_congr len ys.get).symm.trans (List.ofFn_get ys)
  refine ⟨e,List.nodup_ofFn.mp ?_,?_,?_⟩
  · rw [eq]
    exact perm.nodup_iff.mp (List.nodup_ofFn.mpr Function.injective_id)
  · rw [← List.map_ofFn,eq]
    simpa [xs,List.map_ofFn] using perm.map d
  · rw [← List.map_ofFn,eq]
    apply List.pairwise_map.mpr
    have tr : ∀ i j k, cmp i j = true → cmp j k = true → cmp i k = true := by
      simp only [cmp,decide_eq_true_eq]; omega
    have tot : ∀ i j, (cmp i j || cmp j i) = true := by
      simp only [cmp,Bool.or_eq_true,decide_eq_true_eq]; omega
    simpa only [cmp,decide_eq_true_eq] using List.pairwise_mergeSort tr tot xs

theorem plan (d c : Fin p → Nat) (b : Nat) :
    ∃ (a : Fin p → Bool) (s : Fin p → Nat),
      Rank.Separate s ∧ (∀ i, b ≤ s i ∧ s i < b+p) ∧
      (∀ i, a i = true → s i < c i) ∧
      (∀ i, a i = false → c i ≤ b+i.val) ∧
      Legal b (List.ofFn (fun i => (⟨d i,a i,if a i then 0 else c i⟩ : Upper.Row))) := by
  induction p generalizing b with
  | zero =>
    exact ⟨fun _ => false, fun _ => 0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i, by simp [Legal]⟩
  | succ n ih =>
    let a0 := decide (b < c 0)
    let r := if a0 then b+1 else b
    let s0 := if a0 then b else b+n
    obtain ⟨a,s,inj,lim,yes,no,leg⟩ := ih (fun i => d i.succ) (fun i => c i.succ) r
    have dis (i : Fin n) : s0 ≠ s i := by
      have := lim i
      unfold r at this
      unfold s0
      split_ifs at * <;> omega
    refine ⟨Fin.cons a0 a,Fin.cons s0 s,?_,?_,?_,?_,?_⟩
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp [dis,Ne.symm (dis _)]
      exact inj _ _
    · intro i
      cases i using Fin.cases with
      | zero => simp only [Fin.cons_zero,s0]; split <;> omega
      | succ i =>
        rw [Fin.cons_succ]
        have := lim i
        unfold r at this
        split at this <;> omega
    · intro i
      cases i using Fin.cases with
      | zero => simp [a0,s0]; split <;> omega
      | succ i => exact yes i
    · intro i
      cases i using Fin.cases with
      | zero => simp [a0]
      | succ i =>
        rw [Fin.cons_succ,Fin.val_succ]
        intro h
        have := no i h
        unfold r at this
        split at this <;> omega
    · rw [List.ofFn_succ]
      by_cases h : b < c 0
      · simpa [Legal,r,a0,h] using (show Legal r _ from leg)
      · simp [Legal,a0,h,le_of_not_gt h]
        simpa [r,a0,h] using leg


def Active (p m : Nat) (A : Net) :=
  ∃ (v : Fin p → Reading) (d : Fin p → Nat), Realized A v d ∧ Run p m (List.ofFn d)

theorem step {A : Net} (h : Active p m A) (t : Tree) : Active p (m+1) (add A t) := by
  obtain ⟨v,d,real,run⟩ := h
  let c := fun i => t.price p (v i)
  obtain ⟨a,s,inj,_,yes,no,ok⟩ := plan d c 0
  let rs := List.ofFn fun i => (⟨d i,a i,if a i then 0 else c i⟩ : Upper.Row)
  let d' := fun i => pay (d i) (c i) (a i)
  have next := extend real t a ⟨s,inj,yes⟩ (fun i hi =>
    (no i hi).trans_lt (by simp))
  obtain ⟨e,he,perm,sorted⟩ := reorder d'
  refine ⟨(fun i => push (v (e i)) (a (e i))),d' ∘ e,?_,?_⟩
  · obtain ⟨⟨x,dx,hx⟩,hy⟩ := next
    exact ⟨⟨x ∘ e,fun i j ne => dx _ _ (he.ne ne),fun i => hx (e i)⟩,fun i => hy (e i)⟩
  · have old : rs.map Upper.Row.old = List.ofFn d := by rw [List.map_ofFn]; rfl
    have new : rs.map Upper.Row.next = List.ofFn d' := by rw [List.map_ofFn]; rfl
    exact Run.step (old.symm ▸ run : Run p m (rs.map Upper.Row.old)) ok
      (new.symm ▸ perm) sorted

theorem all_histories (p : Nat) (ts : List Tree) :
    Active p ts.length (ts.foldl add start) := by
  suffices ∀ (ls : List Tree) (m : Nat) (A : Net), Active p m A →
      Active p (m+ls.length) (ls.foldl add A) by
    simpa using this ts 0 start ⟨_,_,initial p,by rw [List.ofFn_const]; exact Run.start⟩
  intro ls
  induction ls with
  | nil => exact fun _ _ h => h
  | cons t ts ih =>
    intro m A h
    rw [List.foldl_cons,List.length_cons,←Nat.add_assoc, Nat.add_right_comm]
    exact ih _ _ (step h t)

theorem limit {A : Net} (h : Active p m A) (o : Tree) (no : ¬ Many p A o) :
    Cut A o (p-1 + m*H p/p) := by
  obtain ⟨v,d,⟨⟨a,da,ha⟩,hb⟩,run⟩ := h
  by_cases all : ∀ i : Fin p, i.val < o.price p (v i)
  · obtain ⟨b,ok,dis⟩ := o.assigned_witnesses v (fun _ => true)
      ⟨Fin.val, fun _ _ => Fin.ext, fun i _ => all i⟩
    exact (no ⟨a,b,da,dis,fun i => o.mono_holds (ha i) _ (ok i rfl)⟩).elim
  · obtain ⟨i,hi⟩ := not_forall.mp all
    obtain ⟨x,hx,dx⟩ := hb i
    obtain ⟨y,hy,dy⟩ := o.deletion p (v i) (by omega)
    have hi' := output_bound run i.val (by simp) _ (Nat.le_of_not_lt hi)
    rw [List.getElem_ofFn] at hi'
    refine ⟨x,y,fun hh => hy (o.mono_holds hx y hh),?_⟩
    rw [dy]
    exact le_trans (Nat.add_le_add_right dx _) hi'

theorem general (p : Nat) (ts : List Tree) (o : Tree)
    (no : ¬ Many p (ts.foldl add start) o) :
    Cut (ts.foldl add start) o (p-1 + ts.length*H p/p) :=
  limit (all_histories p ts) o no

#print axioms plan
#print axioms reorder
#print axioms step
#print axioms all_histories
#print axioms general
end History
