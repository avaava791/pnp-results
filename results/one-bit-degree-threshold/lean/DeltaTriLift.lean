import DeltaDegree

/- Conditional reduction for cubic targets. The two-omission property,
   the ordinary construction and the degree certificate are hypotheses.
   All estimates after those hypotheses hold at every positive budget. -/
namespace DeltaTri
open List HalfFamily DeltaDescent LiftWeight DeltaExpand DeltaCone MaxAffine
open DeltaDegree (AtMost)
open TailMin (solo fee)

def markers (n : Nat) := (List.range n).map (fun i => 2*i)

structure Core (fn : Nat → Bits → Bool) : Prop where
  robust : ∀ n, 3 ≤ n → ∀ V, 2 ≤ (miss (markers n) V).length →
    LiftMap.Robust (2*n) (3*n-1) (fn n) V
  upper : ∀ n, 3 ≤ n → solo (2*n) (fn n) ≤ 3*n-1
  degree : ∀ n, 3 ≤ n → ∀ {k w P}, Path (2*n) k w P →
    AtMost (2*n+k) 3 (fun x => fn n (P x))

variable {fn : Nat → Bits → Bool} {n H : Nat}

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

private theorem hidden (n q r : Nat) (hq : 3 ≤ q) (V : Nat → Bool) :
    total (2*n) (block q r) ≤ cost (2*n) (block q r) V + n +
      (q-1)*(miss (markers n) V).length := by
  unfold LiftWeight.cost
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have one : block q r (2*n+1) = 1 := ite_eq_right (by omega)
    have step : miss (markers (n+1)) V =
        miss (markers n) V ++ (if V (2*n) then [] else [2*n]) := by
      simp only [miss,markers,range_succ (n:=n),map_append,map_cons,map_nil,filter_append]
      cases e : V (2*n) <;> simp [e]
    rw [next,next,step,length_append,Nat.mul_add (q-1),one]
    have cap : (if n ≤ r then 1 else 0) ≤ 1 := by split <;> omega
    cases V (2*n) <;> simp only [leading,ite_true,Bool.false_eq_true,ite_false,
      length_nil,length_cons,Nat.mul_zero] <;> omega

/-- The first H%n+1 marked inputs receive one extra bit. -/
def weights (H n : Nat) := block (H/n) (H%n)
def required (H n : Nat) := H+2-2*n-H/n

theorem exists_path (hn : 3 ≤ n) (room : 3*n ≤ H) :
    ∃ P, Path (2*n) (H+1-3*n) (weights H n) P := by
  have hq := (Nat.le_div_iff_mul_le (by omega : 0 < n)).mpr room
  apply DeltaExpand.exists_path
  · intro i _
    unfold weights block
    split <;> omega
  · have div := Nat.mod_add_div H n
    rw [Nat.mul_comm n] at div
    have rem := Nat.mod_lt H (show 0 < n by omega)
    have mul := Nat.mul_le_mul_right n hq
    rw [weights,mass,Nat.sub_mul,Nat.min_eq_right (by omega)]
    omega

theorem construction (data : Core fn) (hn : 3 ≤ n) (room : 3*n ≤ H)
    {P : Bits → Bits} (path : Path (2*n) (H+1-3*n) (weights H n) P) :
    let f := fun x => fn n (P x)
    Essential (H+1-n) f ∧ AtMost (H+1-n) 3 f ∧ Hard (H+1-n) H (required H n) f ∧
      DeltaVisibility.Requires (H+1-n) H (required H n) f := by
  have hq := (Nat.le_div_iff_mul_le (by omega : 0 < n)).mpr room
  have div := Nat.mod_add_div H n
  rw [Nat.mul_comm n] at div
  have rem := Nat.mod_lt H (show 0 < n by omega)
  have mul := Nat.mul_le_mul_right n hq
  have pay (V : Nat → Bool) (low : cost (2*n) (weights H n) V < required H n) :
      LiftMap.Robust (2*n) (3*n-1) (fn n) V := by
    apply data.robust n hn
    apply Nat.le_of_not_gt
    intro small
    have lost := hidden n (H/n) (H%n) hq V
    have cap := Nat.mul_le_mul_left (H/n-1) (show (miss (markers n) V).length ≤ 1 by omega)
    rw [Nat.mul_one] at cap
    rw [mass,Nat.sub_mul,Nat.min_eq_right (by omega)] at lost
    unfold weights required at low
    omega
  have t := Nat.mul_le_mul_left (H/n-2) (by omega : 2 ≤ n)
  rw [Nat.sub_mul (H/n) 2 n] at t
  have pos : 0 < required H n := by unfold required;omega
  have c := DeltaExpand.family path (by omega : 0 < 3*n-1) (fn n) (data.upper n hn)
    pay pos (by unfold required;omega)
  have rb := transfer path (by omega : 0 < 3*n-1) (fn n) pay
  have deg := data.degree n hn path
  have total : 3*n-1+(H+1-3*n) = H := by omega
  have arity : 2*n+(H+1-3*n) = H+1-n := by omega
  rw [total,arity] at c rb
  rw [arity] at deg
  refine ⟨DeltaProfile.essential (rb _ ?_),deg,c,DeltaVisibility.of_robust rb⟩
  have none (xs : List Nat) : xs.filter (fun _ => false) = [] :=
    eq_nil_iff_forall_not_mem.mpr fun j h => Bool.false_ne_true (mem_filter.mp h).2
  rw [LiftWeight.count,none,length_nil]
  exact pos

private theorem interval (H : Nat) (big : 12 ≤ H) :
    ∃ n : Nat, 3 ≤ n ∧ 2*(n-1)*n ≤ H ∧ H < 2*n*(n+1) := by
  suffices ∀ u : Nat, H < 2*(u+3)*(u+4) →
      ∃ n : Nat, 3 ≤ n ∧ 2*(n-1)*n ≤ H ∧ H < 2*n*(n+1) from
    this H (by
      have a := Nat.mul_le_mul_right (H+4) (show 1 ≤ 2*(H+3) by omega)
      rw [Nat.one_mul] at a
      omega)
  intro u
  induction u with
  | zero => intro h; exact ⟨3,by decide,big,h⟩
  | succ u ih =>
    intro h
    by_cases low : H < 2*(u+3)*(u+4)
    · exact ih low
    · exact ⟨u+4,by omega,Nat.le_of_not_gt low,h⟩

private theorem nearby (a b : Nat) (lo : a ≤ b+2) (hi : b ≤ a+2) :
    (a+b)^2 ≤ 4*a*b+4 := by
  have step (x y : Nat) (l : x ≤ y) (h : y ≤ x+2) : (x+y)^2 ≤ 4*x*y+4 := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
    have e : (x+(x+d))^2 = 4*x*(x+d)+d^2 := by
      simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add]
      rw [Nat.mul_assoc 4 x x,Nat.mul_assoc 4 x d,Nat.mul_comm d x]
      omega
    have bound := Nat.pow_le_pow_left (show d ≤ 2 by omega) 2
    omega
  rcases Nat.le_total a b with l|l
  · exact step a b l hi
  · rw [Nat.add_comm a b,Nat.mul_right_comm 4 a b]
    exact step b a l lo

theorem choose (H : Nat) (big : 12 ≤ H) :
    ∃ n : Nat, 3 ≤ n ∧ 3 ≤ H/n ∧ 2*n ≤ H/n+2 ∧ (2*n+H/n)^2 ≤ 8*H+4 := by
  obtain ⟨n,hn,down,up⟩ := interval H big
  have lo := (Nat.le_div_iff_mul_le (by omega : 0 < n)).mpr down
  rw [Nat.mul_right_comm 2] at up
  have hi := (Nat.div_lt_iff_lt_mul (by omega : 0 < n)).mpr up
  refine ⟨n,hn,by omega,by omega,?_⟩
  have h := nearby (2*n) (H/n) (by omega) (by omega)
  rw [← Nat.mul_assoc 4 2 n,Nat.mul_assoc (4*2)] at h
  exact Nat.le_trans h (Nat.add_le_add_right (Nat.mul_le_mul_left 8 (Nat.mul_div_le H n)) 4)


/-- For small budgets use the unconditional product of two parities. -/
theorem fallback (H : Nat) (pos : 1 ≤ H) :
    ∃ N F, Essential N F ∧ AtMost N 3 F ∧ Hard N H (H-H/2) F := by
  have deg {k w P} (path : Path 2 k w P) :
      AtMost (2+k) 3 (fun x => DeltaBias.fn 0 (P x)) := by
    refine .raise (.agree (.product (DeltaDegree.linear path 0 (by decide))
      (DeltaDegree.linear path 1 (by decide))) ?_) (by decide)
    intro x _
    simp [DeltaBias.fn,DeltaBias.goal,DeltaForm.sum]
  by_cases room : 2 ≤ H
  · have ready : 4*0+2 ≤ H := room
    obtain ⟨P,path⟩ := DeltaBias.exists_path ready
    obtain ⟨full,hard,_⟩ := DeltaBias.construction ready path
    have cubic := deg path
    rw [show 2+(H-(4*0+1)) = H+1-0 by omega] at cubic
    have eq : DeltaBias.required H 0 = H-H/2 := by unfold DeltaBias.required;omega
    rw [eq] at hard
    exact ⟨_,_,full,cubic,hard⟩
  have e : H = 1 := by omega
  subst H
  have rb : LiftMap.Robust 2 1 (DeltaBias.fn 0) (fun _ => false) :=
    DeltaBias.robust_pair (n:=0) (by decide)
  have sz := DeltaBias.exact_size 0
  have req : DeltaVisibility.Requires 2 1 1 (DeltaBias.fn 0) := by
    apply DeltaVisibility.of_robust
    intro W h
    apply DeltaBias.robust_pair (n:=0) (V:=W)
    change ((range 2).filter W).length < 1 at h
    cases a : W 0 <;> cases b : W 1 <;>
      simp [DeltaDescent.miss,DeltaBias.heavy,DeltaCore.all,range_succ,a,b] at h ⊢
  refine ⟨2,DeltaBias.fn 0,DeltaProfile.essential rb,?_,
    ⟨sz,DeltaVisibility.gates sz (by decide) req⟩⟩
  exact deg (k:=0) (w:=fun _ => 1) (.done (fun _ _ => rfl))

theorem witness (data : Core fn) (H : Nat) (pos : 1 ≤ H) :
    ∃ N F v, Essential N F ∧ AtMost N 3 F ∧ Hard N H v F ∧ v ≤ H ∧
      (H-v)*(H-v+4) ≤ 8*H := by
  by_cases big : 12 ≤ H
  · obtain ⟨n,hn,hq,_,bd⟩ := choose H big
    have room := (Nat.le_div_iff_mul_le (by omega : 0 < n)).mp hq
    obtain ⟨P,path⟩ := exists_path hn room
    obtain ⟨ess,deg,hard,_⟩ := construction data hn room path
    have t := Nat.mul_le_mul_left (H/n-2) (by omega : 2 ≤ n)
    rw [Nat.sub_mul (H/n) 2 n] at t
    have div := Nat.div_mul_le_self H n
    refine ⟨_,_,_,ess,deg,hard,by unfold required;omega,?_⟩
    have eq : H-required H n+2 = 2*n+H/n := by unfold required;omega
    rw [← eq] at bd
    simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add] at bd ⊢
    omega
  obtain ⟨N,F,e,q,h⟩ := fallback H pos
  have tab : ∀ h : Fin 12, (h.val/2)*(h.val/2+4) ≤ 8*h.val := by decide +kernel
  refine ⟨N,F,_,e,q,h,by omega,?_⟩
  rw [show H-(H-H/2)=H/2 by omega]
  exact tab ⟨H,by omega⟩

def Optimal (H d : Nat) :=
  (∃ N F, Essential N F ∧ AtMost N 3 F ∧ Hard N H d F) ∧
  ∀ N F, Essential N F → AtMost N 3 F → solo N F = H →
    ∃ E, solo N E < H ∧ fee N E F ≤ d

theorem unique {d d' : Nat} (a : Optimal H d) (b : Optimal H d') : d = d' := by
  obtain ⟨⟨N,F,full,q,h⟩,lo⟩ := a
  obtain ⟨⟨M,G,live,z,k⟩,up⟩ := b
  obtain ⟨E,c,u⟩ := up _ _ full q h.1
  obtain ⟨A,s,t⟩ := lo _ _ live z k.1
  exact Nat.le_antisymm (Nat.le_trans (h.2 E c) u) (Nat.le_trans (k.2 A s) t)

theorem optimize {N v : Nat} {F : Bits → Bool} (pos : 1 ≤ H)
    (full : Essential N F) (q : AtMost N 3 F) (hard : Hard N H v F) (le : v ≤ H) :
    ∃ d, Optimal H d ∧ v ≤ d ∧ d ≤ rate H ∧ rate H ≤ H := by
  let P := fun s => ∃ N F, Essential N F ∧ AtMost N 3 F ∧ Hard N H (H-s) F
  have init : P (H-v) := by
    unfold P
    rw [show H-(H-v)=v by omega]
    exact ⟨_,_,full,q,hard⟩
  obtain ⟨s,⟨M,G,live,z,k⟩,best⟩ := DeltaProfile.first P _ init
  have m := best _ init
  obtain ⟨A,c,l⟩ := (LimitRate.minimax (H:=H) (by omega)).1 M G k.1
  have low := k.2 A c
  refine ⟨H-s,⟨⟨_,_,live,z,k⟩,?_⟩,by omega,by omega,(coefficients H pos).2.2.1⟩
  intro n f ess deg size
  by_cases small : s=0
  · obtain ⟨E,p,r⟩ := (LimitRate.minimax (H:=H) (by omega)).1 n f size
    exact ⟨E,p,Nat.le_trans r (by rw [small,Nat.sub_zero];exact (coefficients H (by omega)).2.2.1)⟩
  apply Classical.byContradiction
  intro no
  have bad : P (s-1) := by
    refine ⟨n,f,ess,deg,size,?_⟩
    intro E cheap
    have lt : ¬ fee n E f ≤ H-s := fun w => no ⟨E,cheap,w⟩
    omega
  have := best _ bad
  omega

/-- Existence of the cubic optimum does not require the core hypothesis. -/
theorem exists_optimal (H : Nat) (pos : 1 ≤ H) :
    ∃ d, Optimal H d ∧ H-H/2 ≤ d ∧ d ≤ rate H ∧ rate H ≤ H := by
  obtain ⟨_,_,full,q,hard⟩ := fallback H pos
  exact optimize pos full q hard (by omega)

theorem bounds (data : Core fn) (H : Nat) (pos : 1 ≤ H) :
    ∃ d, Optimal H d ∧ d ≤ rate H ∧ rate H ≤ H ∧ (H-d)*(H-d+4) ≤ 8*H := by
  obtain ⟨_,_,_,full,q,hard,le,bd⟩ := witness data H pos
  obtain ⟨d,ok,lo,hi,top⟩ := optimize pos full q hard le
  exact ⟨d,ok,hi,top,Nat.le_trans (Nat.mul_le_mul (by omega) (by omega)) bd⟩

theorem unrestricted (data : Core fn) (H : Nat) (pos : 1 ≤ H) :
    (H-rate H)*(H-rate H+4) ≤ 8*H := by
  obtain ⟨_,_,hi,_,bd⟩ := bounds data H pos
  exact Nat.le_trans (Nat.mul_le_mul (by omega) (by omega)) bd

theorem modulus (data : Core fn) (j H : Nat) (pos : 1 ≤ H) (large : 8*j^2 < H+4*j) :
    ∃ d, Optimal H d ∧ d ≤ H ∧ j*(H-d) < H := by
  obtain ⟨d,ok,low,le,bd⟩ := bounds data H pos
  refine ⟨d,ok,by omega,?_⟩
  apply Nat.lt_of_not_ge
  intro bad
  have h := Nat.mul_le_mul bad (Nat.add_le_add_right bad (4*j))
  have eq : j*(H-d)*(j*(H-d)+4*j) = j^2*((H-d)*(H-d+4)) := by
    rw [Nat.mul_comm 4 j,← Nat.mul_add,Nat.pow_two];ac_rfl
  rw [eq] at h
  have m := Nat.le_trans h (Nat.mul_le_mul_left _ bd)
  have t : j^2*(8*H) = H*(8*j^2) := by ac_rfl
  rw [t] at m
  exact Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_left large (by omega : 0 < H)) m

/-- An integer convergence criterion for the cubic optimum divided by H. -/
theorem limit (data : Core fn) (j : Nat) :
    ∃ H₀, ∀ H ≥ H₀, ∃ d, Optimal H d ∧ d ≤ H ∧ j*(H-d) < H := by
  refine ⟨8*j^2+1,fun H h => modulus data j H (by omega) (by omega)⟩

end DeltaTri
