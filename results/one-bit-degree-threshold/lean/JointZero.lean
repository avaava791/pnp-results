import JointCircuit

/- Complete characterization at zero private budget. -/
namespace JointZero
open List HalfFamily Cone Joint Front Cut
variable {V : Type} {n d : Nat} {ids : List V} {u v : List Nat} {leaf : V → Nat}

theorem upper (s : Setting ids n d u v leaf) :
    Front.Can ids n (task u v leaf) ids.length (fun _ => 0) (2*d + ids.length - 1) := by
  classical
  obtain ⟨gs,out,len,ok⟩ := JointCircuit.upper s
  let P : Plan V := ⟨gs,ids.map out,fun i => ⟨[],.message (ids.idxOf i)⟩⟩
  refine ⟨P,Nat.le_of_eq (length_map _),Nat.le_of_eq len,fun _ _ => Nat.le_refl _,?_⟩
  intro x hx i hi
  have lt := idxOf_lt_length_of_mem hi
  change (Bank.encode gs (ids.map out) x)[ids.idxOf i]?.getD false = _
  rw [Bank.encode,getElem?_map,getElem?_map,getElem?_eq_getElem lt,getElem_idxOf lt]
  exact ok x hx i hi

theorem width (s : Setting ids n d u v leaf) (nd : (ids.map leaf).Nodup)
    {b h : Nat} (c : Front.Can ids n (task u v leaf) b (fun _ => 0) h) :
    ids.length ≤ b := by
  obtain ⟨P,w,_,zero,ok⟩ := c
  let label := fun i => Budget.leaf P.out (P.localD i).out
  have actual : ∀ i ∈ ids, ∀ x ∈ cube n,
      Cone.read x [] (run x [] P.gates) (label i) = task u v leaf i x := by
    intro i hi x hx
    have nil : (P.localD i).gates = [] := length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (zero i hi))
    have eq := ok x hx i hi
    rw [eval,nil,run,Budget.leaf_value] at eq
    exact eq
  have all : ids.map label ⊆ P.out := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
    apply Classical.byContradiction
    intro miss
    have bypass : ∀ x : Bits, Cone.read x [] (run x [] P.gates) (label i) =
        Cone.read x [] [] (label i) := by
      intro x
      unfold label at *
      cases eq : (P.localD i).out with
      | message j =>
        rw [eq] at miss
        cases e : P.out[j]? with
        | none => simp [Budget.leaf,e,Cone.read]
        | some wire =>
          have mem := mem_of_getElem? e
          simp [Budget.leaf,e,mem] at miss
      | _ => rfl
    have part : Setting [i] n d u v leaf :=
      ⟨s.hu,s.hv,s.hd,fun j hj => s.nd j (mem_singleton.mp hj ▸ hi),
        fun j hj => s.range j (mem_singleton.mp hj ▸ hi)⟩
    have cheap : DAG.Computes [] label [i] n (task u v leaf) := by
      intro x hx j hj
      rw [mem_singleton.mp hj]
      exact (bypass x).symm.trans (actual i hi x hx)
    have fee := JointCircuit.lower part (by simp) (by simp) cheap
    have hd := s.hd
    simp only [length_singleton,length_nil] at fee
    omega
  have unique : (ids.map label).Nodup := by
    rw [List.Nodup,List.pairwise_map] at nd ⊢
    apply nd.imp_of_mem
    intro i j hi hj ne eq
    have equal : ∀ x ∈ cube n, task u v leaf i x = task u v leaf j x := by
      intro x hx
      rw [← actual i hi x hx,← actual j hj x hx,eq]
    let x := replicate n true
    have hx : x ∈ cube n := (cube_mem _ _).mpr (length_replicate ..)
    have hy := Rows.flip_mem hx (leaf i)
    have diff := (AtomCorners.general (s.nd i hi) (s.range i hi)).base (leaf i) (by simp)
    have away : leaf i ∉ [u,v,[leaf j]].flatten := by
      have e := tag_out s hi
      simp only [mem_append,not_or] at e
      simp [e.1,e.2,ne]
    have same : task u v leaf j (flip x (leaf i)) = task u v leaf j x :=
      AtomCorners.away_mix _ _ _ away
    exact diff ((equal _ hy).trans (same.trans (equal _ hx).symm))
  have low := Nat.le_trans (unique.length_le_of_subset all) w
  rwa [length_map] at low

theorem exact_iff (s : Setting ids n d u v leaf) (ne : ids ≠ []) (nd : (ids.map leaf).Nodup)
    (b h : Nat) :
    Front.Can ids n (task u v leaf) b (fun _ => 0) h ↔
      ids.length ≤ b ∧ 2*d + ids.length - 1 ≤ h :=
  ⟨fun c => ⟨width s nd c,JointCircuit.zero_lower s ne nd c⟩,
   fun h => Front.relax (upper s) h.1 h.2⟩

end JointZero
