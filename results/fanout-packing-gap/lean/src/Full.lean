module
public import Glue
@[expose] public section
namespace DAG.Graph
open LocalTree LocalTree.Tree Upper History
open scoped Classical
noncomputable section
variable (G : Graph) {p : Nat}

def Packed (p : Nat) :=
  ∃ x : Fin p → Reading, (∀ i, G.run (x i) G.out = true) ∧
    ∀ i j, i ≠ j → ∀ u ∈ G.nodes, G.pred u = ∅ →
      ¬(x i u = true ∧ x j u = true)

def Stop (b : Nat) :=
  ∃ x, G.run x G.out = false ∧
    (∑ i ∈ G.nodes, if G.pred i = ∅ then leafDebt (x i) else 0) ≤ b

def cost (p : Nat) (v : Reading) (j : Nat) :=
  (G.tree j).erase.price p v

def due (p : Nat) (v : Reading) (j : Nat) :=
  if v j then 0 else G.cost p v j

def Yes (v : Fin p → Reading) (j : Nat) :=
  Rank.Assigned (fun i => G.cost p (v i) j) (fun i => v i j)

def No (p : Nat) (v : Reading) (j : Nat) :=
  v j = false → G.cost p v j < p

theorem lift_yes (v : Fin p → Reading) (a : ∀ j ∈ G.roots, G.Yes v j)
    (o : ∀ i, v i G.out = true) : G.Packed p := by
  have get (j : Nat) : ∃ x : Fin p → (G.tree j).erase.Input, j ∈ G.roots →
      (∀ i, v i j = true → (G.tree j).erase.holds (v i) (x i)) ∧
      ∀ i k, i ≠ k → (G.tree j).erase.disj (x i) (x k) := by
    by_cases hj : j ∈ G.roots
    · obtain ⟨x,h⟩ := (G.tree j).erase.assigned_witnesses v _ (a j hj)
      exact ⟨x,fun _ => h⟩
    · exact ⟨fun _ => (G.tree j).erase.full,fun h => (hj h).elim⟩
  choose y hy using get
  choose x hx using fun i => G.glue (fun j => y j i)
  refine ⟨x,fun i => ?_,?_⟩
  · suffices ∀ j, j ∈ G.roots → v i j = true → G.run (x i) j = true from
      this G.out (Finset.mem_insert_self _ _) (o i)
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj flag
      apply (G.semantics _ _).mp
      apply (G.tree j).monotone (r:=v i) (G.tree_safe j)
        (fun k hk => ih k hk.2 (Finset.mem_insert_of_mem hk.1))
      unfold Expr.eval
      rw [hx i j hj]
      exact (hy j hj).1 i flag
  · rintro i k ne u hu inpt ⟨ai,ak⟩
    have h := G.uses u
    rw [ite_eq_left ⟨hu,inpt⟩] at h
    have z : (∑ j ∈ G.roots, (G.tree j).useAt u) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      apply (G.tree j).apart (x i) (x k) _ u ai ak
      rw [hx i j hj,hx k j hj]
      exact (hy j hj).2 i k ne
    omega


theorem lift_no (p : Nat) (v : Reading) (a : ∀ j ∈ G.roots, G.No p v j)
    (o : v G.out = false) : G.Stop (∑ j ∈ G.roots, G.due p v j) := by
  have get (j : Nat) : ∃ x : (G.tree j).erase.Input, j ∈ G.roots →
      (v j = false → ¬(G.tree j).erase.holds v x) ∧
      (G.tree j).erase.removed x = G.due p v j := by
    by_cases hj : j ∈ G.roots
    · cases h : v j with
      | false =>
        obtain ⟨x,no,eq⟩ := (G.tree j).erase.deletion p v (a j hj h)
        exact ⟨x,fun _ => ⟨fun _ => no,by simpa [due,h,cost] using eq⟩⟩
      | true =>
        exact ⟨_,fun _ => ⟨by simp,by simpa [due,h] using (G.tree j).erase.full_cost⟩⟩
    · exact ⟨(G.tree j).erase.full,fun h => (hj h).elim⟩
  choose y hy using get
  obtain ⟨x,hx⟩ := G.glue y
  refine ⟨x,?_,?_⟩
  · suffices ∀ j, j ∈ G.roots → G.run x j = true → v j = true from
      Bool.eq_false_iff.mpr fun h => Bool.false_ne_true
        (o.symm.trans (this G.out (Finset.mem_insert_self _ _) h))
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj flag
      by_contra no
      apply (hy j hj).1 (Bool.eq_false_iff.mpr no)
      rw [← hx j hj]
      exact (G.tree j).monotone (G.tree_safe j)
        (fun k hk => ih k hk.2 (Finset.mem_insert_of_mem hk.1)) ((G.semantics _ _).mpr flag)
  · rw [← G.deletion_count]
    exact le_of_eq (Finset.sum_congr rfl (fun j hj => by rw [hx j hj];exact (hy j hj).2))

def ready (p : Nat) (S : Finset Nat) :=
  ∃ v : Fin p → Reading,
    (∀ j ∈ S, G.Yes v j ∧ ∀ i, G.No p (v i) j) ∧
    Run p S.card (List.ofFn fun i => ∑ j ∈ S, G.due p (v i) j)

def setBit (v : Reading) (j : Nat) (a : Bool) : Reading :=
  fun k => if k=j then a else v k

theorem stable (v : Reading) (j k : Nat) (a : Bool) (le : k ≤ j) :
    G.cost p (setBit v j a) k = G.cost p v k := by
  apply Expr.price_eq _ _ (G.tree_safe k)
  intro i hi
  have : i<j := lt_of_lt_of_le hi.2 le
  simp [setBit,this.ne]

theorem advance {S : Finset Nat} (prior : G.ready p S) {j : Nat}
    (later : ∀ k ∈ S, k < j) : G.ready p (insert j S) := by
  obtain ⟨v,old,run⟩ := prior
  have fresh : j ∉ S := fun h => (later _ h).false
  let d := fun i => ∑ k ∈ S, G.due p (v i) k
  let c := fun i => G.cost p (v i) j
  obtain ⟨a,s,inj,_,yes,no,ok⟩ := plan d c 0
  let w := fun i => setBit (v i) j (a i)
  let rs := List.ofFn fun i => (⟨d i,a i,if a i then 0 else c i⟩ : Upper.Row)
  let d' := fun i => Network.pay (d i) (c i) (a i)
  obtain ⟨e,he,perm,sorted⟩ := reorder d'
  have prev (i) (k) (hk : k ∈ S) : w i k = v i k := by simp [w,setBit,(later k hk).ne]
  have same (i) (k) (hk : k ∈ S) : G.cost p (w i) k = G.cost p (v i) k :=
    G.stable _ _ _ _ (later k hk).le
  have now (i) : G.cost p (w i) j = c i := G.stable _ _ _ _ le_rfl
  have flag (i) : w i j = a i := by simp [w,setBit]
  refine ⟨w ∘ e,?_,?_⟩
  · intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · refine ⟨⟨s ∘ e,fun _ _ eq => he (inj _ _ eq),?_⟩,?_⟩
      · intro i hi
        simp only [Function.comp_apply,flag,now] at *
        exact yes _ hi
      · intro i hi
        change w (e i) k = false at hi
        rw [flag] at hi
        change G.cost p (w (e i)) k < p
        rw [now]
        exact (no _ hi).trans_lt (by simp)
    · obtain ⟨⟨t,ht,yt⟩,off⟩ := old k hk
      refine ⟨⟨t ∘ e,fun _ _ eq => he (ht _ _ eq),?_⟩,?_⟩
      · intro i hi
        simp only [Function.comp_apply,prev _ _ hk,same _ _ hk] at hi ⊢
        exact yt _ hi
      · intro i hi
        change w (e i) k = false at hi
        rw [prev _ _ hk] at hi
        change G.cost p (w (e i)) k < p
        rw [same _ _ hk]
        exact off _ hi
  · have total (i) : (∑ k ∈ insert j S, G.due p (w i) k) = d' i := by
      rw [Finset.sum_insert fresh, Nat.add_comm]
      have eq : (∑ k ∈ S, G.due p (w i) k) = d i := by
        apply Finset.sum_congr rfl
        intro k hk
        simp only [due,prev i k hk,same i k hk]
      rw [eq]
      simp only [d',Network.pay,due,now,flag]
    have priorEq : rs.map Row.old = List.ofFn d := by rw [List.map_ofFn]; rfl
    have newEq : rs.map Row.next = List.ofFn d' := by rw [List.map_ofFn]; rfl
    simp only [Finset.card_insert_of_notMem fresh,Function.comp_apply,total]
    apply Run.step (rs:=rs) _ ok _ sorted
    · rw [priorEq]; exact run
    · rw [newEq]; exact perm

theorem coverage (p : Nat) : G.ready p G.shared := by
  have all (n : Nat) : G.ready p (G.shared.filter (fun j => j<n)) := by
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
  have eq : G.shared.filter (fun j => j < G.out+1) = G.shared := by
    ext j
    simp only [Finset.mem_filter,and_iff_left_iff_imp]
    intro h
    exact Nat.lt_succ_of_le (G.inside.mp (Finset.mem_filter.mp h).1)
  rw [← eq]
  exact all _

theorem finish {B : Nat} (absent : ¬G.Packed p) (v : Fin p → Reading)
    (ok : ∀ j ∈ G.shared, G.Yes v j ∧ ∀ i, G.No p (v i) j)
    (rank : Fin p → Nat) (inj : Rank.Separate rank) (small : ∀ i, rank i < p)
    (bill : ∀ i, (∑ j ∈ G.shared, G.due p (v i) j) + rank i ≤ B) :
    G.Stop B := by
  have fresh : G.out ∉ G.shared := by
    intro h
    have eq := G.root_count
    rw [roots, Finset.insert_eq_of_mem h] at eq
    omega
  have earlier (j) (h : j ∈ G.shared) : j < G.out :=
    lt_of_le_of_ne (G.inside.mp (Finset.mem_filter.mp h).1) (fun he => fresh (he ▸ h))
  let w := fun i b => setBit (v i) G.out b
  have fee (i b) (j) (hj : j ∈ G.shared) :
      G.cost p (w i b) j = G.cost p (v i) j := G.stable _ _ _ _ (earlier j hj).le
  have old (i b) (j) (hj : j ∈ G.shared) : w i b j = v i j := by
    simp [w,setBit,(earlier j hj).ne]
  have last (i b) : G.cost p (w i b) G.out = G.cost p (v i) G.out :=
    G.stable _ _ _ _ le_rfl
  by_cases yes : ∀ i : Fin p, rank i < G.cost p (v i) G.out
  · exfalso
    apply absent
    apply G.lift_yes (fun i => w i true) _ (by simp [w,setBit])
    intro j hj
    rcases Finset.mem_insert.mp hj with hj|hj
    · subst j
      exact ⟨rank,inj,fun i _ => by change rank i < G.cost p (w i true) G.out; rw [last]; exact yes i⟩
    · unfold Yes
      simp_rw [old _ _ _ hj,fee _ _ _ hj]
      exact (ok _ hj).1
  · obtain ⟨i,hi⟩ := not_forall.mp yes
    have costBound := bill i
    have ri := small i
    have stop := G.lift_no p (w i false) (by
      intro j hj
      rcases Finset.mem_insert.mp hj with hj|hj
      · subst j; intro _; rw [last]; omega
      · unfold No; rw [old _ _ _ hj,fee _ _ _ hj]
        exact (ok _ hj).2 i) (by simp [w,setBit])
    have eq : (∑ j ∈ G.shared, G.due p (w i false) j) =
        ∑ j ∈ G.shared, G.due p (v i) j := by
      apply Finset.sum_congr rfl
      intro j hj
      simp only [due,fee i false j hj,old i false j hj]
    rw [roots,Finset.sum_insert fresh,eq,Nat.add_comm] at stop
    have val : G.due p (w i false) G.out = G.cost p (v i) G.out := by
      unfold due; rw [last]; simp [w,setBit]
    rw [val] at stop
    obtain ⟨x,hx,dx⟩ := stop
    exact ⟨x,hx,dx.trans (le_trans (Nat.add_le_add_left (Nat.le_of_not_lt hi) _) costBound)⟩

theorem upper (p : Nat) (absent : ¬G.Packed p) :
    G.Stop (p-1 + G.shared.card * H p / p) := by
  obtain ⟨v,ok,run⟩ := G.coverage p
  apply G.finish absent v ok Fin.val (fun _ _ => Fin.ext) (fun i => i.isLt)
  intro i
  have h := output_bound run i.val (by simp) i.val le_rfl
  rw [List.getElem_ofFn] at h
  exact h

#print axioms finish
#print axioms glue
#print axioms lift_yes
#print axioms lift_no
#print axioms advance
#print axioms coverage
#print axioms upper
end
end DAG.Graph
