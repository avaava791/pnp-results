import SharpJump

/- A single signal controls the worst jump. No common optimal-split
   or support assumption is used in the upper bound. -/
namespace ScalarCost
open List HalfFamily Cone Ports TailMin TotalMin Excess Jump Rewire
variable {V : Type} {ids : List V} {n k h d a : Nat} {f : V → Bits → Bool} {q u : Bits → Bool}

noncomputable def price (n k h : Nat) (q : Bits → Bool) :=
  value (range k) n (fun _ => q) 1 h

theorem iff_le {t : Nat} :
    price n k h q ≤ t ↔ ∃ a ≤ h, ∃ d, a + k*d ≤ t ∧ One n q d a := by
  unfold price
  rw [← TotalMin.iff_le,CopyBlocks.low,length_range]

theorem bound (w : One n q d a) : solo n q ≤ a+d := by
  obtain ⟨_,_,l,m,v⟩ := w
  exact Nat.le_trans (PairFlip.direct v) (Nat.add_le_add l m)

theorem fits (le : solo n q ≤ a) : One n q 0 a := by
  obtain ⟨E,l,v⟩ := solo_optimal n q
  exact ⟨E,⟨[],.message 0⟩,l ▸ le,Nat.le_refl _,v⟩

theorem capped (q : Bits → Bool) (n k h : Nat) : price n k h q ≤ k*solo n q := by
  obtain ⟨E,l,v⟩ := solo_optimal n q
  let K := TailTable.change KeepChild.clear E
  have ok : One n q (solo n q) 0 := by
    refine ⟨⟨[],.fixed false⟩,K,Nat.le_refl _,by simp [K,TailTable.length_eq,l],?_⟩
    intro x hx
    rw [← v x hx]
    apply TailTable.change_ok
    intro s w
    cases w with
    | message j => cases j <;> rfl
    | _ => rfl
  exact iff_le.mpr ⟨0,Nat.zero_le _,_,by simp,ok⟩

theorem pair (n k h : Nat) (q : Bits → Bool) :
    ∃ a ≤ h, ∃ d ≤ solo n q, One n q d a ∧ a + k*d = price n k h q := by
  obtain ⟨a,cap,d,le,w⟩ := iff_le.mp (Nat.le_refl (price n k h q))
  by_cases small : d ≤ solo n q
  · exact ⟨a,cap,d,small,w,Nat.le_antisymm le (iff_le.mpr ⟨a,cap,d,Nat.le_refl _,w⟩)⟩
  · obtain ⟨s,c,t,m,z⟩ := iff_le.mp (capped q n 1 0)
    have l := bound z
    rw [Nat.one_mul] at m
    have eq : t = solo n q := by omega
    subst t
    refine ⟨s,by omega,_,Nat.le_refl _,z,?_⟩
    have r := Nat.mul_le_mul_left k (show solo n q ≤ d by omega)
    exact Nat.le_antisymm (by omega) (iff_le.mpr ⟨s,by omega,_,Nat.le_refl _,z⟩)

theorem lower (pos : 0 < k) (n h : Nat) (q : Bits → Bool) : solo n q ≤ price n k h q := by
  obtain ⟨a,_,d,_,w,eq⟩ := pair n k h q
  rw [← eq]
  exact Nat.le_trans (bound w) (Nat.add_le_add_left (by simpa using Nat.mul_le_mul_right d pos) _)

theorem full (pos : 0 < k) (cap : solo n q ≤ h) : price n k h q = solo n q := by
  apply Nat.le_antisymm _ (lower pos n h q)
  exact iff_le.mpr ⟨_,cap,0,by simp,fits (Nat.le_refl _)⟩

def readout (D : Circuit) : Nat → Wire
  | 0 => D.out
  | _+1 => .fixed false

theorem chain (n : Nat) (u q g : Bits → Bool) :
    fee n u g ≤ fee n u q + fee n q g := by
  obtain ⟨D,d,v⟩ := optimal n u q
  obtain ⟨J,j,t⟩ := optimal n q g
  have good : Provides (fun x => [u x]) (fun x => [eval D x [u x]]) D.gates (readout D) := by
    intro x i
    cases i <;> rfl
  obtain ⟨K,l,r⟩ := tail good J
  apply TailMin.iff_le.mp
  refine ⟨K,by rw [l,d,j,Nat.add_comm]; exact Nat.le_refl _,?_⟩
  intro x hx
  rw [r,v x hx,t x hx]

theorem swap (ids : List V) (f : V → Bits → Bool) (cap : a ≤ h) (w : One n q d a) :
    value ids n f 1 h ≤ a + ids.length*d + (ids.map fun i => fee n q (f i)).sum := by
  obtain ⟨E,D,e,l,v⟩ := w
  let u := fun x => eval E x []
  have ucost : solo n u ≤ a := Nat.le_trans (solo_le (D:=E) fun _ _ => rfl) e
  have paid : fee n u q ≤ d := TailMin.iff_le.mp ⟨D,l,v⟩
  have each (i : V) (_ : i ∈ ids) : fee n u (f i) ≤ d + fee n q (f i) :=
    Nat.le_trans (chain n u q (f i)) (Nat.add_le_add_right paid _)
  have total := Inline.sum_le each
  rw [Savings.add_each] at total
  rw [Nat.add_assoc]
  exact Nat.le_trans (TotalMin.iff_le.mp (from_signal u (Nat.le_trans ucost cap)))
    (Nat.add_le_add ucost total)

theorem dominates (jump : 0 < dropAt ids n f 1 h) :
    ∃ q, solo n q = h+1 ∧ dropAt ids n f 1 h + (h+1) ≤ price n ids.length h q := by
  obtain ⟨q,cap,t⟩ := choose_min ids n f (h+1)
  have sz := exact_size jump cap t
  obtain ⟨a,c,d,_,w,e⟩ := pair n ids.length h q
  have r := swap ids f c w
  refine ⟨q,sz,?_⟩
  unfold charge at t
  unfold dropAt at *
  omega

theorem realize (q : Bits → Bool) (many : 2 ≤ k)
    (sz : solo n q = h+1) (z : q (CenterPlan.base n) = false) :
    let F := TagList.add q (range k)
    SharpJump.Different (range k) (n+k) F ∧ Tight (range k) (n+k) F (h+1) ∧
    value (range k) (n+k) F 1 h = price n k h q + k ∧
    value (range k) (n+k) F 1 (h+1) = h+1+k ∧
    dropAt (range k) (n+k) F 1 h = price n k h q - (h+1) := by
  intro F
  have live : ∃ x ∈ cube n, q x = true := by
    apply Classical.byContradiction
    intro no
    have cheap : solo n q ≤ 0 := by
      apply solo_le (D:=⟨[],.fixed false⟩)
      intro x hx
      exact (Bool.eq_false_iff.mpr (fun a => no ⟨x,hx,a⟩)).symm
    omega
  have eq (s : Nat) : value (range k) (n+k) F 1 s = price n k s q + k := by
    have p := TagList.lift z live (ids:=range k) nodup_range (Subset.refl _) 1 s
    rw [length_range] at p
    exact p
  have low := eq 0
  have high := eq (h+1)
  rw [full (by omega) (Nat.le_of_eq sz),sz] at high
  unfold price at low
  rw [TotalMin.zero,TotalMin.zero] at low
  have sep : Savings.separate (range k) n (fun _ => q) = k * (h+1) := by
    have t : (range k).map (Savings.solo n (fun _ => q)) = (range k).map (fun _ => h+1) :=
      map_congr_left fun i _ => (Excess.same n _ i).trans sz
    rw [Savings.separate,t,map_const',sum_replicate_nat,length_range]
  refine ⟨?_,(tight_iff (by simpa)).mp ?_,eq _,high,?_⟩
  · intro i hi j _ ne
    have b := TagList.distinct z hi ne
    rw [length_range] at b
    exact b
  · rw [slack,low,sep,high,length_range,Nat.sub_mul,Nat.one_mul]
    have w := Nat.mul_le_mul_right (h+1) (show 1 ≤ k by omega)
    omega
  · rw [dropAt,eq,high]
    omega

end ScalarCost
