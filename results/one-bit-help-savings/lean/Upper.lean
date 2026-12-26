import Grouped

namespace Cut
open List HalfFamily Cone GatePartition
variable {V : Type}
noncomputable section
open scoped Classical

/-- The private circuit cost, correctness, and invariance for every frozen message. -/
def Ticket (own : V → List Nat) (t : V → Nat) (terms : List (List Nat))
    (i : V) (g : List V) (C : Circuit) :=
  C.gates.length + 2*t i = (own i).length + (g.map t).sum ∧
  (∀ x : Bits, eval C x (terms.map (xorOn x)) = xorOn x (own i)) ∧
  (∀ a ∈ choose own t i, ∀ x msg, eval C (Cone.flip x a) msg = eval C x msg) ∧
  (∃ vars idx, C = Compile.privateXor vars idx)

theorem tickets {ids : List V} {own : V → List Nat} {n : Nat} {parts : List (List V)}
    {t : V → Nat} (blk : Blocks ids own n) (fit : ∀ i ∈ ids, t i ≤ (own i).length)
    (pr : parts.flatten.Perm ids) :
    ∃ D : V → Circuit, ∀ g ∈ parts, ∀ i ∈ g,
      Ticket own t (parts.map (pieces own t)) i g (D i) := by
  have each : ∀ i, ∃ C : Circuit, ∀ g ∈ parts, i ∈ g →
      Ticket own t (parts.map (pieces own t)) i g C := by
    intro i
    by_cases hi : i ∈ ids
    · obtain ⟨g,hg,hiG⟩ := mem_flatten.mp (pr.symm.subset hi)
      have ⟨nd,un⟩ := unique_group (pr.symm.nodup blk.unique) hg
      have sub : g ⊆ ids := fun _ h => pr.subset (mem_flatten.mpr ⟨_,hg,h⟩)
      obtain ⟨idx,hidx,eq⟩ := mem_iff_getElem.mp hg
      let vars := direct own t g i
      let C := Compile.privateXor vars idx
      let s : Compile.State := ⟨[],.message idx,[]⟩
      have len : C.gates.length = vars.length :=
        (Compile.chain_size vars s).1.trans (Nat.zero_add _)
      have val : ∀ x msg : Bits, eval C x msg = (xorOn x vars ^^ msg[idx]?.getD false) :=
        fun x msg => Compile.chain_value vars s x msg
      refine ⟨C,?_⟩
      intro r hr hir
      have e := un r hr i hiG hir
      subst r
      refine ⟨?_,?_,?_,⟨_,_,rfl⟩⟩
      · rw [len]
        exact direct_size hiG (fun j hj => fit j (sub hj))
      · intro x
        rw [val,getElem?_map,getElem?_map,getElem?_eq_getElem hidx,eq]
        exact direct_value hiG x
      · intro a ha x msg
        rw [val,val]
        unfold vars
        rw [away _ _ _ (direct_omits blk nd sub hiG ha)]
    · exact ⟨⟨[],.fixed false⟩,fun _ hg hiG =>
        False.elim (hi (pr.subset (mem_flatten.mpr ⟨_,hg,hiG⟩)))⟩
  obtain ⟨D,h⟩ := Classical.axiomOfChoice each
  exact ⟨D,fun g hg i hiG => h i g hg hiG⟩

theorem group_count {g : List V} (ne : g ≠ []) (own : V → List Nat)
    (t c : V → Nat) (eq : ∀ i ∈ g, c i + 2*t i = (own i).length + (g.map t).sum) :
    (g.map c).sum + (g.map t).sum =
      (g.flatMap own).length + (g.length-1)*(g.map t).sum := by
  have sub : ∀ js : List V, js ⊆ g →
      (js.map c).sum + 2*(js.map t).sum =
        (js.flatMap own).length + js.length*(g.map t).sum := by
    intro js
    induction js with
    | nil => simp
    | cons i js ih =>
      intro inc
      have ⟨hi,tail⟩ := cons_subset.mp inc
      have a := eq i hi
      have b := ih tail
      rw [map_cons,map_cons,sum_cons,sum_cons,flatMap_cons,length_append,length_cons,Nat.add_mul js.length 1,Nat.one_mul]
      omega
  have a := sub g (fun _ h => h)
  have b := Nat.succ_mul (g.length-1) (g.map t).sum
  rw [Nat.succ_eq_add_one,Nat.sub_add_cancel (show 1 ≤ g.length from length_pos_iff.mpr ne)] at b
  omega

theorem total_count (p : List (List V)) (own : V → List Nat) (t c : V → Nat)
    (ne : ∀ g ∈ p, g ≠ []) (fit : ∀ i ∈ p.flatten, t i ≤ (own i).length)
    (eq : ∀ g ∈ p, ∀ i ∈ g, c i + 2*t i = (own i).length + (g.map t).sum) :
    (p.flatten.map c).sum + ((p.map (pieces own t)).map List.length).sum =
      (p.flatten.flatMap own).length + price t p := by
  induction p with
  | nil => simp [price]
  | cons g p ih =>
    have h := group_count (ne g mem_cons_self) own t c (eq g mem_cons_self)
    have a := ih (fun y hy => ne y (mem_cons_of_mem _ hy))
      (fun i hi => fit i (mem_flatten.mpr (by
        obtain ⟨y,hy,hi⟩ := mem_flatten.mp hi
        exact ⟨y,mem_cons_of_mem _ hy,hi⟩)))
      (fun y hy => eq y (mem_cons_of_mem _ hy))
    have size : (pieces own t g).length = (g.map t).sum :=
      pieces_size fun i hi => fit i (mem_flatten.mpr ⟨_,mem_cons_self,hi⟩)
    rw [flatten_cons,map_append,sum_append,map_cons,map_cons,sum_cons,size,
      flatMap_append,length_append]
    unfold price at *
    rw [map_cons,sum_cons]
    omega


def ViaXor (P : Plan V) (ids : List V) :=
  (∃ terms, (P.gates,P.out) = Compile.shared terms) ∧
  (∀ i ∈ ids, ∃ vars idx, P.localD i = Compile.privateXor vars idx)

theorem upper {ids : List V} {own : V → List Nat} {n b : Nat} {parts : List (List V)}
    {t : V → Nat} (blk : Blocks ids own n) (pos : ∀ i ∈ ids, 0 < t i)
    (fit : ∀ i ∈ ids, t i ≤ (own i).length) (grp : groupsOf ids b parts) :
    ∃ P : Plan V, Fits P n ids own t b ∧ ViaXor P ids ∧
      cost P ids + b = (ids.flatMap own).length + price t parts := by
  obtain ⟨pr,len,ne⟩ := grp
  let terms := parts.map (pieces own t)
  have sub : ∀ g ∈ parts, g ⊆ ids := fun g hg _ hi => pr.subset (mem_flatten.mpr ⟨g,hg,hi⟩)
  have good : ∀ vs ∈ terms, vs ≠ [] := by
    intro vs hv
    obtain ⟨g,hg,rfl⟩ := mem_map.mp hv
    obtain ⟨i,hi⟩ := exists_mem_of_ne_nil g (ne g hg)
    have h : 0 < (choose own t i).length := by
      rw [chosen_count (fit i (sub g hg hi))]
      exact pos i (sub g hg hi)
    obtain ⟨a,ha⟩ := exists_mem_of_ne_nil _ (length_pos_iff.mp h)
    exact ne_nil_of_mem (show a ∈ pieces own t g from mem_flatMap.mpr ⟨i,hi,ha⟩)
  obtain ⟨D,tix⟩ := tickets blk fit pr
  let P : Plan V := ⟨(Compile.shared terms).1,(Compile.shared terms).2,D⟩
  have ticket : ∀ i ∈ ids, ∃ g, Ticket own t terms i g (D i) := by
    intro i hi
    obtain ⟨g,hg,hiG⟩ := mem_flatten.mp (pr.symm.subset hi)
    exact ⟨g,tix g hg i hiG⟩
  have tl : terms.length = b := (length_map (f:=pieces own t) (as:=parts)).trans len
  obtain ⟨ports,sz⟩ := Compile.shared_size terms good
  have width : P.out.length = b := ports.trans tl
  have ok : Solves P ids own n := by
    intro x _ i hi
    obtain ⟨g,hit⟩ := ticket i hi
    have encEq : enc P x = terms.map (xorOn x) := Compile.shared_value terms x
    rw [encEq]
    exact hit.2.1 x
  refine ⟨P,⟨width,ok,?_⟩,⟨⟨terms,rfl⟩,?_⟩,?_⟩
  · obtain ⟨m,hm,big⟩ := large_exists P n
    rw [width] at hm
    refine ⟨m,hm,big,?_⟩
    intro i hi
    obtain ⟨g,hit⟩ := ticket i hi
    have sb : (choose own t i).Sublist (own i) := take_sublist _ _
    rw [← chosen_count (fit i hi)]
    apply ((blk.distinct i hi).sublist sb).length_le_of_subset
    intro a ha
    refine lost_mem.mpr ⟨sb.subset ha,?_⟩
    rintro ⟨x,_,ne'⟩
    exact ne' (hit.2.2.1 a ha x m)
  · intro i hi
    obtain ⟨g,hit⟩ := ticket i hi
    exact hit.2.2.2
  · let c : V → Nat := fun i => (D i).gates.length
    have total := total_count parts own t c ne (fun i hi => fit i (pr.subset hi))
      (fun g hg i hi => (tix g hg i hi).1)
    rw [(pr.map c).sum_nat,(pr.flatMap_right own).length_eq] at total
    change (ids.map c).sum + (terms.map List.length).sum = _ at total
    change (Compile.shared terms).1.length + (ids.map c).sum + b = _
    omega

end
end Cut
