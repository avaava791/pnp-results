import Invariant
import Bundles
import SharedUpper

namespace Joint
open List HalfFamily Cone Cut Ports Rows Front
variable {V : Type} {n d g h b : Nat} {u v : List Nat} {ids : List V}
  {leaf : V → Nat}

structure Setting (ids : List V) (n d : Nat) (u v : List Nat) (leaf : V → Nat) : Prop where
  hu : u.length = d
  hv : v.length = d
  hd : 2 ≤ d
  nd : ∀ i ∈ ids, [u,v,[leaf i]].flatten.Nodup
  range : ∀ i ∈ ids, ∀ a ∈ [u,v,[leaf i]].flatten, a < n

def DistinctLeaves (ids : List V) (leaf : V → Nat) :=
  ∃ i ∈ ids, ∃ j ∈ ids, leaf i ≠ leaf j

theorem tag_out (s : Setting ids n d u v leaf) {i : V} (hi : i ∈ ids) :
    leaf i ∉ u ++ v := by
  have a := s.nd i hi
  have eq : [u,v,[leaf i]].flatten = (u ++ v) ++ [leaf i] := by simp
  rw [eq] at a
  exact fun mem => (nodup_append.mp a).2.2 _ mem _ mem_cons_self rfl

theorem base (s : Setting ids n d u v leaf) {i : V} (hi : i ∈ ids)
    (c : Can ids n (task u v leaf) b (fun _ => g) h) :
    2*d ≤ h + g := by
  let p := [u,v,[leaf i]]
  have corner := AtomCorners.general (s.nd i hi) (s.range i hi)
  have l := Budget.support_cut (forget c) [i] (by simp [hi]) p.flatten (s.nd i hi)
    (fun a ha => ⟨i,mem_cons_self,replicate n true,(cube_mem _ _).mpr (length_replicate ..),
      corner.base a ha⟩)
  simp [p,s.hu,s.hv] at l
  omega

/-- At private size at most d and bank size below 2d-1, a whole
    d-bit block must be read by this output. No other data bit fits. -/
theorem saturated (s : Setting ids n d u v leaf) {i : V} (hi : i ∈ ids)
    {D E : Circuit} (small : D.gates.length ≤ d) (cheap : E.gates.length < 2*d-1)
    (ok : Realizes n (task u v leaf i) D E) :
    d ≤ D.gates.length ∧ ∀ a, a ∉ u ++ v → ¬ Depends D a := by
  let p := [u,v,[leaf i]]
  let x := replicate n true
  have hx : x ∈ cube n := (cube_mem _ _).mpr (length_replicate ..)
  have nd : p.flatten.Nodup := s.nd i hi
  have pattern : Corners p n (task u v leaf i) :=
    AtomCorners.general nd (s.range i hi)
  have len : p.flatten.length = 2*d+1 := by simp [p,s.hu,s.hv];omega
  let ys := missed D p.flatten
  have plenty : d < ys.length := by
    have hd := s.hd
    have t := miss_count ok hx nd pattern.base (by omega)
    unfold ys
    omega
  have un : ys.Nodup := nd.sublist filter_sublist
  have sub : ys ⊆ p.flatten := filter_sublist.subset
  have use : ∃ r a b, eval D r a ≠ eval D r b := by
    obtain ⟨y,hy⟩ := exists_mem_of_ne_nil ys (length_pos_iff.mp (by omega))
    have h' := miss_mem.mp hy
    exact (transmitted ok hx (pattern.base y h'.1) h'.2).2
  have whole : ∀ w ∈ p, w.length = d → (∀ a ∈ w, Depends D a) ∨
      (∀ a ∈ w, Depends E a) := by
    intro w hw sz
    by_cases all : ∀ a ∈ w, Depends D a
    · exact Or.inl all
    have gap : ∃ y ∈ w, ¬Depends D y := by
      apply Classical.byContradiction
      intro no
      exact all (fun a ha => Classical.byContradiction (fun e => no ⟨a,ha,e⟩))
    obtain ⟨y,hy,no⟩ := gap
    have hy' : y ∈ ys := miss_mem.mpr ⟨mem_flatten.mpr ⟨_,hw,hy⟩,no⟩
    have cl := Bundles.closure_block pattern sub un hw (by omega) hy' hy
    exact Or.inr (fun a ha => required ok hx pattern.base (ys:=ys) (fun _ e => e) (cl ha))
  have core : (u ++ v).Nodup := by
    have eq : p.flatten = (u ++ v) ++ [leaf i] := by simp [p]
    rw [eq] at nd
    exact (nodup_append.mp nd).1
  have haveD : ∃ w : List Nat, w ⊆ u ++ v ∧ w.Nodup ∧ w.length = d ∧
      ∀ a ∈ w, Depends D a := by
    rcases whole u mem_cons_self s.hu with okD|eu
    · exact ⟨u,fun _ h' => mem_append_left _ h',(nodup_append.mp core).1,s.hu,okD⟩
    rcases whole v (by simp [p]) s.hv with okD|ev
    · exact ⟨v,fun _ h' => mem_append_right _ h',(nodup_append.mp core).2.1,s.hv,okD⟩
    have too := Cone.bound E (u++v) core
      (fun a ha => (mem_append.mp ha).elim (eu a) (ev a))
    rw [length_append,s.hu,s.hv] at too
    omega
  obtain ⟨w,inc,nw,size,all⟩ := haveD
  refine ⟨size ▸ Bank.private_bound D w nw all use,?_⟩
  intro a away dep
  have more := Bank.private_bound D (a::w)
    (nodup_cons.mpr ⟨fun e => away (inc e),nw⟩)
    (fun y hy => (mem_cons.mp hy).elim (fun eq => eq.symm ▸ dep) (all y)) use
  rw [length_cons,size] at more
  omega

theorem obstruction (s : Setting ids n d u v leaf) (diff : DistinctLeaves ids leaf)
    (budget : g ≤ d)
    (c : Can ids n (task u v leaf) 1 (fun _ => g) h) : 2*d-1 ≤ h := by
  obtain ⟨i,hi,j,hj,ne⟩ := diff
  obtain ⟨E,he,each⟩ := one_bank c
  obtain ⟨D,hd,oi⟩ := each i hi
  obtain ⟨D',hd',oj⟩ := each j hj
  apply Nat.le_of_not_lt
  intro low
  have cheap := Nat.lt_of_le_of_lt he low
  have ni := (saturated s hi (Nat.le_trans hd budget) cheap oi).2
  have nj := (saturated s hj (Nat.le_trans hd' budget) cheap oj).2
  let x := replicate n true
  have hx : x ∈ cube n := (cube_mem _ _).mpr (length_replicate ..)
  have live (l : V) (hl : l ∈ ids) :
      task u v leaf l (flip x (leaf l)) ≠ task u v leaf l x :=
    (AtomCorners.general (s.nd l hl) (s.range l hl)).base _ (by simp)
  have a := (transmitted (f:=task u v leaf i) oi hx (live i hi) (ni _ (tag_out s hi))).1
  have b' := (transmitted (f:=task u v leaf j) oj hx (live j hj) (nj _ (tag_out s hj))).1
  have msg := (Bool.eq_not_of_ne a).trans (Bool.eq_not_of_ne b').symm
  have away : leaf j ∉ [u,v,[leaf i]].flatten := by
    have e := tag_out s hj
    simp only [mem_append,not_or] at e
    simp [e.1,e.2,Ne.symm ne]
  have stable : task u v leaf i (flip x (leaf j)) = task u v leaf i x :=
    AtomCorners.away_mix _ _ _ away
  apply live i hi
  calc
    _ = task u v leaf i (flip x (leaf j)) := by
      rw [← oi _ (flip_mem hx _),← oi _ (flip_mem hx _),msg,
        off (ni _ (tag_out s hi)),off (ni _ (tag_out s hj))]
    _ = _ := stable

end Joint
