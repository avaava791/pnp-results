import CenterPlan

/- A strict saving when fixing one live raw variable to zero leaves
   the output nonconstant. All wire polarities are handled by CenterPlan. -/
namespace SevenShrink
open List HalfFamily Cone CenterGate CenterPlan

def put (i : Nat) (x : Bits) := x.take i ++ [false] ++ x.drop i

def shift (i : Nat) : Wire → Wire
  | .input j => .input (if j < i then j+1 else if j = i then 0 else j)
  | w => w

theorem insert (C : Circuit) (b : Bool) (s t : Bits) :
    eval (TailTable.change (shift s.length) C) (b::(s++t)) [] =
      eval C (s++b::t) [] := by
  apply TailTable.change_ok
  intro state w
  cases w with
  | input j =>
    simp only [shift,Cone.read]
    by_cases h : j < s.length
    · rw [ite_eq_left h,getElem?_cons_succ,getElem?_append_left h,getElem?_append_left h]
    rw [ite_eq_right h,getElem?_append_right (Nat.le_of_not_lt h)]
    by_cases e : j = s.length
    · simp [e]
    rw [ite_eq_right e]
    obtain ⟨d,rfl⟩ : ∃ d, j = d+1 := ⟨j-1,by omega⟩
    rw [getElem?_cons_succ,getElem?_append_right (show s.length ≤ d by omega),
      show d+1-s.length = d-s.length+1 by omega,getElem?_cons_succ]
  | _ => rfl

theorem fixed (C : Circuit) (i : Nat) (x : Bits) (l : i ≤ x.length) :
    eval (TailTable.change (shift i) C) (false::x) [] = eval C (put i x) [] := by
  have b := insert C false (x.take i) (x.drop i)
  rw [length_take_of_le l,take_append_drop] at b
  rw [put,append_assoc]
  exact b

theorem drop_bit (s t : Bits) (b : Bool) :
    flip (s++b::t) s.length = s++(!b)::t := by
  rw [Cone.flip,getElem?_append_right (Nat.le_refl _),set_append_right _ _ (Nat.le_refl _)]
  simp

theorem pos {n i : Nat} (C : Circuit) (iok : i ≤ n)
    (live : ∃ x ∈ cube (n+1), eval C (flip x i) [] ≠ eval C x []) :
    ∃ x : Bits, eval (TailTable.change (shift i) C) (false::x) [] ≠
      eval (TailTable.change (shift i) C) (true::x) [] := by
  obtain ⟨x,hx,v⟩ := live
  have hi : i < x.length := by rw [(cube_mem _ _).mp hx]; omega
  obtain ⟨s,t,b,e,eq⟩ : ∃ (s t : Bits) (b : Bool), s.length = i ∧ s++b::t = x :=
    ⟨x.take i,x.drop (i+1),x[i],length_take_of_le (by omega),
       by rw [← drop_eq_getElem_cons hi,take_append_drop]⟩
  rw [← eq,← e,drop_bit] at v
  refine ⟨s++t,?_⟩
  rw [← e,insert,insert]
  cases b
  · exact Ne.symm v
  · exact v

theorem put_zero {n i : Nat} (iok : i ≤ n) : put i (base n) = base (n+1) := by
  rw [put,base,base,take_replicate,drop_replicate,Nat.min_eq_left iok]
  rw [show ([false] : Bits) = replicate 1 false from rfl,
    replicate_append_replicate,replicate_append_replicate,show i+1+(n-i) = n+1 by omega]

theorem shrink (C : Circuit) {n i : Nat} (iok : i ≤ n)
    (live : ∃ x ∈ cube (n+1), eval C (flip x i) [] ≠ eval C x [])
    (non : ∃ x ∈ cube n, ∃ y ∈ cube n, eval C (put i x) [] ≠ eval C (put i y) []) :
    ∃ K : Circuit, K.gates.length < C.gates.length ∧
      ∀ x ∈ cube n, eval K x [] = (eval C (put i x) [] ^^ eval C (base (n+1)) []) := by
  let D := TailTable.change (shift i) C
  have r : ∀ x ∈ cube n, eval D (false::x) [] = eval C (put i x) [] :=
    fun x h => fixed C i x (by rw [(cube_mem _ _).mp h]; exact iok)
  have m : ∀ j, bit nilMsg j = norm (base n) (bit nilMsg j) := by
    intro j; funext x; simp [bit,nilMsg,norm]
  obtain ⟨qs,tr,l,p,g⟩ := CenterPlan.first n True nilMsg nilMsg nilMsg m
    (fun _ _ => Or.inr (fun _ => rfl)) D.gates
  have eq : D.gates.length = C.gates.length := TailTable.length_eq _ _
  refine ⟨⟨qs,tr D.out⟩,?_,?_⟩
  · change qs.length < C.gates.length
    rw [← eq]
    apply Nat.lt_of_le_of_ne l
    intro same
    rcases g trivial same D.out with flat|indep
    · obtain ⟨x,hx,y,hy,v⟩ := non
      apply v
      rw [← r x hx,← r y hy]
      exact (flat x).trans (flat y).symm
    · obtain ⟨x,v⟩ := pos C iok live
      exact v (indep x)
  · intro x hx
    have t := congrFun (p D.out) x
    change eval ⟨qs,tr D.out⟩ x [] =
      (eval D (false::x) [] ^^ eval D (false::base n) []) at t
    rw [r x hx,r _ (by simp [cube_mem,base]),put_zero iok] at t
    exact t

end SevenShrink

