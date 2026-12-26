import DeltaTriAnchor

/- The only assumption is robustness if two among the n multipliers
   and the two additional inputs are hidden. The n ordinary coefficients
   retain weight one. Equalizing the n+2 other block lengths gives
   s*(s+12) ≤ 8*H at every positive budget for s = H-D₃(H). -/
namespace DeltaTriAnchor
open List HalfFamily DeltaDescent LiftWeight DeltaExpand DeltaCone MaxAffine
open DeltaDegree (AtMost)
open TailMin (solo fee)

def TwoOmissions : Prop :=
  ∀ n, 1 ≤ n → ∀ V, 2 ≤ (miss (heavy n) V).length →
    LiftMap.Robust (2*n+2) (3*n+1) (fn n) V

private def block (q r i : Nat) :=
  if i % 2 = 0 then q - 2 + (if i / 2 ≤ r then 1 else 0) else 1

private theorem leading (q r i : Nat) :
    block q r (2*i) = q - 2 + (if i ≤ r then 1 else 0) := by
  simp [block,show 2*i%2 = 0 by omega,show 2*i/2 = i by omega]

private theorem next (n : Nat) (w : Nat → Nat) :
    total (2*(n+1)) w = total (2*n) w + w (2*n) + w (2*n+1) := by
  rw [show 2*(n+1) = 2*n+1+1 by omega]
  simp only [total,range_succ,map_append,sum_append,map_cons,map_nil,sum_cons,
    sum_nil,Nat.add_zero]

private theorem mass (n q r : Nat) :
    total (2*n) (block q r) = n + (q-2)*n + min n (r+1) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [next,ih,leading,Nat.mul_succ (q-2)]
    have one : block q r (2*n+1) = 1 := ite_eq_right (by omega)
    rw [one]
    split <;> omega

private theorem hidden (n q r : Nat) (hq : 2 ≤ q) (V : Nat → Bool) :
    total (2*n) (block q r) ≤ cost (2*n) (block q r) V + n +
      (q-1)*(miss (DeltaTri.markers n) V).length := by
  unfold LiftWeight.cost
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have one : block q r (2*n+1) = 1 := ite_eq_right (by omega)
    have step : miss (DeltaTri.markers (n+1)) V =
        miss (DeltaTri.markers n) V ++ (if V (2*n) then [] else [2*n]) := by
      simp only [miss,DeltaTri.markers,range_succ (n:=n),map_append,map_cons,map_nil,filter_append]
      cases e : V (2*n) <;> simp [e]
    rw [next,next,step,length_append,Nat.mul_add (q-1),one]
    have cap : (if n ≤ r then 1 else 0) ≤ 1 := by split <;> omega
    cases V (2*n) <;> simp only [leading,ite_true,Bool.false_eq_true,ite_false,
      length_nil,length_cons,Nat.mul_zero] <;> omega

/-- The last input is an additional offset with its own parity block. -/
def weights (n q r i : Nat) :=
  if i = 2*n+1 then block q r (2*(n+1)) else block q r i

private theorem append (n : Nat) (w : Nat → Nat) :
    total (n+2) w = total n w + w n + w (n+1) := by
  simp only [total,range_succ,map_append,sum_append,map_cons,map_nil,sum_cons,
    sum_nil,Nat.add_zero]

private theorem counts (n q r : Nat) :
    total (2*n+2) (weights n q r) =
      total (2*n) (block q r) + block q r (2*n) + block q r (2*(n+1)) := by
  rw [append]
  have e : total (2*n) (weights n q r) = total (2*n) (block q r) := by
    unfold total
    congr 1
    apply map_congr_left
    intro i hi
    have := mem_range.mp hi
    simp [weights,show i ≠ 2*n+1 by omega]
  rw [e]
  simp [weights]

private theorem paid (n q r : Nat) (V : Nat → Bool) :
    cost (2*n+2) (weights n q r) V = cost (2*n) (block q r) V +
      (if V (2*n) then block q r (2*n) else 0) +
      (if V (2*n+1) then block q r (2*(n+1)) else 0) := by
  have eq : cost (2*n) (weights n q r) V = cost (2*n) (block q r) V := by
    unfold cost total
    congr 1
    apply map_congr_left
    intro i hi
    have := mem_range.mp hi
    simp [weights,show i ≠ 2*n+1 by omega]
  unfold cost at eq ⊢
  rw [append,eq]
  simp [weights]

theorem hidden_bound (n q r : Nat) (hq : 2 ≤ q) (V : Nat → Bool) :
    total (2*n+2) (weights n q r) ≤ cost (2*n+2) (weights n q r) V +
      n + (q-1)*(miss (heavy n) V).length := by
  have base := hidden n q r hq V
  have cap (i : Nat) : block q r (2*i) ≤ q-1 := by rw [leading];split <;> omega
  have a := cap n
  have b := cap (n+1)
  have step : miss (heavy n) V = miss (DeltaTri.markers n) V ++
      (if V (2*n) then [] else [2*n]) ++ (if V (2*n+1) then [] else [2*n+1]) := by
    unfold miss heavy
    cases h : V (2*n) <;> cases k : V (2*n+1) <;> simp [filter_append,h,k]
  rw [counts,paid,step,length_append,length_append,Nat.mul_add (q-1),Nat.mul_add (q-1)]
  cases V (2*n) <;> cases V (2*n+1) <;>
    simp only [ite_true,Bool.false_eq_true,ite_false,length_nil,length_cons,
      Nat.mul_zero] <;> omega

def w (H e : Nat) := weights e ((H+4)/(e+2)) ((H+4)%(e+2))
def required (H e : Nat) := H+2-2*e-(H+4)/(e+2)
def saving (H e : Nat) := 2*e+(H+4)/(e+2)-2

variable {H e : Nat}

theorem div_lower (room : 3*e+1 ≤ H) : 2 ≤ (H+4)/(e+2) :=
  (Nat.le_div_iff_mul_le (by omega : 0 < e+2)).mpr (by omega)

theorem size (room : 3*e+1 ≤ H) : total (2*e+2) (w H e) = 2*e+2+(H-(3*e+1)) := by
  have hq := div_lower room
  have div := Nat.mod_add_div (H+4) (e+2)
  rw [Nat.mul_comm (e+2),Nat.mul_add] at div
  have r := Nat.mod_lt (H+4) (by omega : 0 < e+2)
  have p := Nat.mul_le_mul_right e hq
  unfold w
  rw [counts,mass,leading,leading,Nat.sub_mul]
  split <;> split <;> omega

theorem positive (room : 3*e+1 ≤ H) : ∀ i < 2*e+2, 1 ≤ w H e i := by
  have hq := div_lower room
  have enough : 3 ≤ (H+4)/(e+2) ∨ e+1 ≤ (H+4)%(e+2) := by
    by_cases high : 3 ≤ (H+4)/(e+2)
    · exact .inl high
    have div := Nat.mod_add_div (H+4) (e+2)
    rw [show (H+4)/(e+2)=2 by omega] at div
    omega
  intro i hi
  unfold w weights block
  repeat' split
  all_goals omega

theorem range (pos : 1 ≤ e) (room : 3*e+1 ≤ H) :
    0 < required H e ∧ required H e + saving H e = H := by
  have hq := div_lower room
  have le := Nat.div_mul_le_self (H+4) (e+2)
  rw [Nat.mul_add] at le
  have p := Nat.mul_le_mul_right e hq
  unfold required saving
  omega

theorem missed (room : 3*e+1 ≤ H) (V : Nat → Bool) (low : cost (2*e+2) (w H e) V < required H e) :
    2 ≤ (miss (heavy e) V).length := by
  apply Nat.le_of_not_gt
  intro small
  have a := hidden_bound e _ ((H+4)%(e+2)) (div_lower room) V
  rw [← w,size room] at a
  have cap := Nat.mul_le_mul_left ((H+4)/(e+2)-1)
    (show (miss (heavy e) V).length ≤ 1 by omega)
  rw [Nat.mul_one] at cap
  have hq := div_lower room
  unfold required at low
  omega

theorem exists_path (room : 3*e+1 ≤ H) :
    ∃ P, Path (2*e+2) (H-(3*e+1)) (w H e) P :=
  DeltaExpand.exists_path (positive room) (size room)

/-- Every order of splitting the prescribed blocks works. The final
    conclusion records the visibility lower bound separately. -/
theorem construction (strong : TwoOmissions) (pos : 1 ≤ e) (room : 3*e+1 ≤ H) {P : HalfFamily.Bits → HalfFamily.Bits}
    (path : Path (2*e+2) (H-(3*e+1)) (w H e) P) :
    let f := fun x => fn e (P x)
    Essential (H+1-e) f ∧ AtMost (H+1-e) 3 f ∧ Hard (H+1-e) H (required H e) f ∧
      DeltaVisibility.Requires (H+1-e) H (required H e) f := by
  have pay (V : Nat → Bool) (low : cost (2*e+2) (w H e) V < required H e) :=
    strong e pos V (missed room V low)
  have cert := degree e path
  obtain ⟨need,all⟩ := range pos room
  have c := DeltaExpand.family path (by omega : 0 < 3*e+1) (fn e) (upper e)
    pay need (by omega)
  have rb := transfer path (by omega : 0 < 3*e+1) (fn e) pay
  have total : 3*e+1+(H-(3*e+1)) = H := by omega
  have n : 2*e+2+(H-(3*e+1)) = H+1-e := by omega
  rw [total,n] at c rb
  rw [n] at cert
  refine ⟨DeltaProfile.essential (rb _ ?_),cert,c,DeltaVisibility.of_robust rb⟩
  have none (xs : List Nat) : xs.filter (fun _ => false) = [] :=
    eq_nil_iff_forall_not_mem.mpr fun j h => Bool.false_ne_true (mem_filter.mp h).2
  rw [LiftWeight.count,none,length_nil]
  exact need

theorem family (strong : TwoOmissions) (pos : 1 ≤ e) (room : 3*e+1 ≤ H) :
    ∃ F, Essential (H+1-e) F ∧ AtMost (H+1-e) 3 F ∧ Hard (H+1-e) H (required H e) F ∧
      DeltaVisibility.Requires (H+1-e) H (required H e) F := by
  obtain ⟨_,path⟩ := exists_path room
  exact ⟨_,construction strong pos room path⟩

/-- Choose the number of ordinary pairs. The width parameter in the
    rounding lemma is the number e+2 of protected coordinates. -/
theorem choose (H : Nat) (big : 7 ≤ H) :
    ∃ e, 1 ≤ e ∧ 3*e+1 ≤ H ∧ saving H e * (saving H e + 12) ≤ 8*H := by
  by_cases first : H = 7
  · subst H
    exact ⟨1,by decide,by decide,by decide⟩
  obtain ⟨r,hr,hq,_,bd⟩ := DeltaTri.choose (H+4) (by omega)
  obtain ⟨e,rfl⟩ : ∃ e, r=e+2 := ⟨r-2,by omega⟩
  have size := (Nat.le_div_iff_mul_le (by omega : 0 < e+2)).mp hq
  have eq : 2*(e+2)+(H+4)/(e+2) = saving H e + 6 := by unfold saving;omega
  rw [eq] at bd
  refine ⟨e,by omega,by omega,?_⟩
  simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add] at bd ⊢
  omega

theorem witness (strong : TwoOmissions) (H : Nat) (pos : 1 ≤ H) :
    ∃ N F v, Essential N F ∧ AtMost N 3 F ∧ Hard N H v F ∧ v ≤ H ∧
      (H-v)*(H-v+12) ≤ 8*H := by
  by_cases big : 7 ≤ H
  · obtain ⟨e,he,room,bd⟩ := choose H big
    obtain ⟨F,full,cert,hard,_⟩ := family strong he room
    have sum := (range he room).2
    rw [show saving H e = H-required H e by omega] at bd
    exact ⟨_,F,_,full,cert,hard,by omega,bd⟩
  obtain ⟨N,F,full,cert,hard⟩ := DeltaTri.fallback H pos
  have tab : ∀ h : Fin 7, (h.val/2)*(h.val/2+12) ≤ 8*h.val := by decide +kernel
  refine ⟨N,F,_,full,cert,hard,by omega,?_⟩
  rw [show H-(H-H/2)=H/2 by omega]
  exact tab ⟨H,by omega⟩

theorem bounds (strong : TwoOmissions) (H : Nat) (pos : 1 ≤ H) :
    ∃ d, DeltaTri.Optimal H d ∧ d ≤ rate H ∧ rate H ≤ H ∧ (H-d)*(H-d+12) ≤ 8*H := by
  obtain ⟨_,_,_,full,q,hard,le,bd⟩ := witness strong H pos
  obtain ⟨d,ok,lo,hi,top⟩ := DeltaTri.optimize pos full q hard le
  exact ⟨d,ok,hi,top,Nat.le_trans (Nat.mul_le_mul (by omega) (by omega)) bd⟩

theorem unrestricted (strong : TwoOmissions) (H : Nat) (pos : 1 ≤ H) :
    (H-rate H)*(H-rate H+12) ≤ 8*H := by
  obtain ⟨_,_,hi,_,bd⟩ := bounds strong H pos
  exact Nat.le_trans (Nat.mul_le_mul (by omega) (by omega)) bd

theorem modulus (strong : TwoOmissions) (j H : Nat) (pos : 1 ≤ H) (large : 8*j^2 < H+12*j) :
    ∃ d, DeltaTri.Optimal H d ∧ d ≤ H ∧ j*(H-d) < H := by
  obtain ⟨d,ok,low,le,bd⟩ := bounds strong H pos
  refine ⟨d,ok,by omega,?_⟩
  apply Nat.lt_of_not_ge
  intro bad
  have h := Nat.mul_le_mul bad (Nat.add_le_add_right bad (12*j))
  have eq : j*(H-d)*(j*(H-d)+12*j) = j^2*((H-d)*(H-d+12)) := by
    rw [Nat.mul_comm 12 j,← Nat.mul_add,Nat.pow_two];ac_rfl
  rw [eq] at h
  have m := Nat.le_trans h (Nat.mul_le_mul_left _ bd)
  have t : j^2*(8*H) = H*(8*j^2) := by ac_rfl
  rw [t] at m
  exact Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_left large (by omega : 0 < H)) m

/-- An integer convergence criterion for the cubic optimum divided by H. -/
theorem limit (strong : TwoOmissions) (j : Nat) :
    ∃ H₀, ∀ H ≥ H₀, ∃ d, DeltaTri.Optimal H d ∧ d ≤ H ∧ j*(H-d) < H := by
  refine ⟨8*j^2+1,fun H h => modulus strong j H (by omega) (by omega)⟩

/-- Cubic optimum restricted to H+1-e essential coordinates. -/
def Profile (H e d : Nat) :=
  (∃ f, Essential (H+1-e) f ∧ AtMost (H+1-e) 3 f ∧ Hard (H+1-e) H d f) ∧
  ∀ f, Essential (H+1-e) f → AtMost (H+1-e) 3 f → solo (H+1-e) f = H →
    ∃ E, solo (H+1-e) E < H ∧ fee (H+1-e) E f ≤ d

theorem unique {d d' : Nat} (a : Profile H e d) (b : Profile H e d') : d=d' := by
  obtain ⟨⟨f,y,q,h⟩,lo⟩ := a
  obtain ⟨⟨g,z,t,k⟩,up⟩ := b
  obtain ⟨E,c,u⟩ := up _ y q h.1
  obtain ⟨A,s,w⟩ := lo _ z t k.1
  exact Nat.le_antisymm (Nat.le_trans (h.2 E c) u) (Nat.le_trans (k.2 A s) w)

theorem profile (strong : TwoOmissions) (pos : 1 ≤ e) (room : 3*e+1 ≤ H) :
    ∃ d, Profile H e d ∧ required H e ≤ d ∧ d ≤ H ∧ H ≤ (e+2)*(H-d)+1 := by
  obtain ⟨f,ess,deg,cost,_⟩ := family strong pos room
  have eq := (range pos room).2
  let Q := fun s => ∃ g, Essential (H+1-e) g ∧ AtMost (H+1-e) 3 g ∧ Hard (H+1-e) H (H-s) g
  have init : Q (saving H e) := by
    refine ⟨f,ess,deg,?_⟩
    rw [show H-saving H e = required H e by omega]
    exact cost
  obtain ⟨s,⟨g,full,cert,hard⟩,best⟩ := DeltaProfile.first Q _ init
  have a := best _ init
  have b := (DeltaCone.bound hard full).2
  rw [show H+1-(H+1-e)+2 = e+2 by omega] at b
  have nz : 0 < s := by
    apply Nat.pos_of_ne_zero
    intro z
    rw [z,Nat.sub_zero,Nat.sub_self,Nat.mul_zero] at b
    omega
  refine ⟨H-s,⟨⟨g,full,cert,hard⟩,?_⟩,by omega,by omega,b⟩
  intro h need cube price
  apply Classical.byContradiction
  intro fail
  have better : Q (s-1) := by
    refine ⟨h,need,cube,price,?_⟩
    intro E small
    have bad : ¬fee (H+1-e) E h ≤ H-s := fun le => fail ⟨E,small,le⟩
    omega
  have := best _ better
  omega

theorem profile_bounds (strong : TwoOmissions) (pos : 1 ≤ e) (room : 3*e+1 ≤ H) :
    ∃ d, Profile H e d ∧ (e+1)*H ≤ (e+2)*d + 2*e*(e+1) ∧ (e+2)*d ≤ (e+1)*H + 1 := by
  obtain ⟨d,ok,lower,le,hi⟩ := profile strong pos room
  have mul := Nat.mul_le_mul_left (e+2) (show H-d+2 ≤ 2*e+(H+4)/(e+2) by
    unfold required at lower
    omega)
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_comm (e+2) (2*e),Nat.mul_add (2*e),
    Nat.add_mul e 2 2] at mul
  have bound := Nat.mul_div_le (H+4) (e+2)
  have low : (e+2)*(H-d) ≤ H+2*e*(e+1) := by
    rw [Nat.mul_add (2*e),Nat.mul_one]
    omega
  have eq := congrArg ((e+2) * ·) (Nat.sub_add_cancel le)
  rw [Nat.mul_add,Nat.add_mul e 2 H] at eq
  rw [Nat.add_mul e 1 H,Nat.one_mul]
  exact ⟨d,ok,by omega,by omega⟩

/-- For fixed positive excess e the cubic optimum divided by H
    tends to (e+1)/(e+2). -/
theorem profile_limit (strong : TwoOmissions) (pos : 1 ≤ e) (j : Nat) :
    ∃ H₀, ∀ H ≥ H₀, ∃ d, Profile H e d ∧
      j*((e+1)*H) < j*((e+2)*d)+H ∧ j*((e+2)*d) < j*((e+1)*H)+H := by
  refine ⟨3*e+1+j*(2*e*(e+1))+j,?_⟩
  intro H room
  obtain ⟨d,ok,lo,hi⟩ := profile_bounds strong pos (H:=H) (by omega)
  have a := Nat.mul_le_mul_left j lo
  have b := Nat.mul_le_mul_left j hi
  rw [Nat.mul_add] at a
  rw [Nat.mul_add,Nat.mul_one] at b
  exact ⟨d,ok,by omega,by omega⟩

end DeltaTriAnchor
