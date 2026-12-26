import PairEnd

/- Exact cost of an arbitrary number of copies, as a function of
   the support lengths admitted by the disjoint AND blocks. -/
namespace CopyBlocks
open List HalfFamily Cone Cut JointGain Ports PairBlocks TailMin Bundles TotalMin
variable {V : Type} {ids : List V} {p : List (List Nat)} {n h t b m r : Nat}

theorem low {f : Bits → Bool} :
    WithCap ids n (fun _ => f) 1 h t ↔
      ∃ a ≤ h, ∃ d, a+ids.length*d ≤ t ∧ One n f d a := by
  constructor
  · intro ok
    obtain ⟨u,cap,le⟩ := Excess.factor.mp ok
    simp only [Excess.charge,map_const',sum_replicate_nat] at le
    obtain ⟨E,l,v⟩ := solo_optimal n u
    obtain ⟨D,j,w⟩ := optimal n u f
    exact ⟨_,cap,_,le,E,D,Nat.le_of_eq l,Nat.le_of_eq j,fun x hx => by rw [v x hx,w x hx]⟩
  · rintro ⟨a,le,d,cap,E,D,e,q,ok⟩
    let P : Plan V := ⟨E.gates,[E.out],fun _ => D⟩
    refine ⟨P,Nat.le_refl _,Nat.le_trans e le,?_,fun x hx _ _ => ok x hx⟩
    simp only [P,cost,map_const',sum_replicate_nat]
    exact Nat.le_trans (Nat.add_le_add e (Nat.mul_le_mul_left _ q)) cap

theorem best (s : Family p n) (ne : ids ≠ [])
    (allow : Allowed p r) (fits : r ≤ h+1) (le : r ≤ n)
    (top : ∀ j, Allowed p j → j ≤ h+1 → j ≤ r) :
    value ids n (fun _ => target p) 1 h = n-1 + (ids.length-1)*(n-r) := by
  obtain ⟨i,ys,eq⟩ := exists_cons_of_ne_nil ne
  subst ids
  have pos := allow.1
  apply (TotalMin.exact _).mpr
  intro t
  rw [low,length_cons,Nat.add_sub_cancel]
  constructor
  · rintro ⟨a,cap,d,c,ok⟩
    obtain ⟨j,good,ja,lo⟩ := (criterion s).mp ok
    have jle := top j good (by omega)
    have ml := Nat.mul_le_mul_left ys.length (show n-r ≤ d by omega)
    rw [Nat.succ_mul] at c
    omega
  · intro l
    exact ⟨r-1,by omega,n-r,by rw [Nat.succ_mul];omega,(criterion s).mpr ⟨r,allow,by omega,by omega⟩⟩

theorem high (s : Family p n) (ne : ids ≠ []) (cap : n-1 ≤ h) :
    value ids n (fun _ => target p) 1 h = n-1 := by
  have allow : Allowed p n := ⟨nonempty s,Or.inr ⟨p,[],by simp,s.full⟩⟩
  have le (j) (hj : Allowed p j) (_ : j ≤ h+1) : j ≤ n := by
    rcases hj.2 with ⟨u,hu,l⟩|⟨a,b,pr,eq⟩
    · have len := (perm_cons_erase hu).flatten.length_eq
      rw [s.full,flatten_cons,length_append] at len
      omega
    · have len := pr.flatten.length_eq
      rw [s.full,flatten_append,length_append] at len
      omega
  simpa only [Nat.sub_self,Nat.mul_zero,Nat.add_zero] using
    best s ne allow (by omega : n ≤ h+1) (Nat.le_refl _) le

theorem terminal (s : Family p n) (many : 2 ≤ p.length)
    (mn : PairEnd.Shortest p m) (ne : ids ≠ []) :
    Jump.dropAt ids n (fun _ => target p) 1 (n-2) = (ids.length-1)*m := by
  obtain ⟨pos,le⟩ := PairEnd.packing s many mn
  obtain ⟨allow,top⟩ := PairEnd.preceding s many mn
  unfold Jump.dropAt
  rw [high (h:=n-2+1) s ne (by omega),best s ne allow (by omega) (by omega)
    (fun j hj cap => top j hj (by omega)),show n-(n-m)=m by omega]
  omega

/-- Every cap h has an allowed predecessor, even when h is larger
    than the unrestricted cost. The maximum gives the exact answer. -/
theorem all_caps (s : Family p n) (ne : ids ≠ []) (h : Nat) :
    ∃ r, Allowed p r ∧ r ≤ h+1 ∧ (∀ j, Allowed p j → j ≤ h+1 → j ≤ r) ∧
      value ids n (fun _ => target p) 1 h = n-1 + (ids.length-1)*(n-r) := by
  obtain ⟨r,allow,cap,top⟩ := exists_best s h
  refine ⟨r,allow,cap,top,?_⟩
  by_cases fit : r ≤ n
  · exact best s ne allow cap fit top
  · have ge : n-1 ≤ h := by omega
    rw [high s ne ge,show n-r = 0 by omega,Nat.mul_zero,Nat.add_zero]

end CopyBlocks
