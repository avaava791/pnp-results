module
public import Narrow
public import Seven
public import Parity
public import Mathlib.Tactic.NormNum
@[expose] public section
namespace Spread
open Upper Enumeration DAG

theorem last_case (d : Fin 7 → Nat) (x : Nat)
    (no : ¬Split5 [d 0,d 1,d 2,d 3,d 4,d 5,d 6])
    (spec : (d 0 : Int) - x = 2 ∧ (d 1 : Int) - x = 2 ∧ (d 2 : Int) - x = 2 ∧ (d 3 : Int) - x = 2 ∧ (d 4 : Int) - x = (-3) ∧ (d 5 : Int) - x = (-3) ∧ (d 6 : Int) - x = (-3)) : False := by
  apply no
  refine ⟨d 6,?_,by simp,?_⟩
  · intro i hi; simp only [List.mem_cons,List.not_mem_nil,or_false] at hi; omega
  · exact List.mem_cons.mpr (Or.inl (by omega))

theorem fits {m x : Nat} (d : Fin 7 → Nat)
    (run : Run 7 (m+1) (List.ofFn d)) (budget : (m+1)*12 ≤ x*7) :
    ∃ s t, Rank.Fits (fun i => (d i : Int) - x) s t := by
  rcases Seven.penultimate d run budget with ok|bad
  · exact ok
  exfalso
  have li : List.ofFn d = [d 0,d 1,d 2,d 3,d 4,d 5,d 6] := by
    simp only [List.ofFn_succ,List.ofFn_zero]
    rfl
  have t := total run
  have h := narrow run
  rw [li] at h t
  simp only [List.sum_cons,List.sum_nil,Nat.add_zero] at h t
  have eqs {v : Fin 7 → Int} (eq : (fun i => (d i : Int) - x) = v) :=
    And.intro (congrFun eq 0) (And.intro (congrFun eq 1) (And.intro (congrFun eq 2)
      (And.intro (congrFun eq 3) (And.intro (congrFun eq 4)
        (And.intro (congrFun eq 5) (congrFun eq 6))))))
  have wall : d 0 ≤ d 6+4 ∨ d 0+(d 1+(d 2+(d 3+(d 4+(d 5+d 6))))) < 7*x := by
    by_cases eq : d 0+(d 1+(d 2+(d 3+(d 4+(d 5+d 6))))) = 12*(m+1)
    · have width := (narrow run (by rw [li]; simp only [List.sum_cons,List.sum_nil,Nat.add_zero]; omega)).1
      have same : (List.ofFn d).sum = 12*(m+1) := by rw [li]; simpa only [List.sum_cons,List.sum_nil,Nat.add_zero] using eq
      rw [ite_eq_left same,li] at width
      exact Or.inl (width (d 0) (by simp) (d 6) (by simp))
    · right; omega
  rcases bad with e|e|e|e|e <;> have spec := eqs e <;>
    norm_num [Seven.row] at spec <;> clear e eqs run li
  all_goals
    first | (clear budget t h; omega) | exact last_case d x (h (by omega)).2 spec

theorem upper6 (m : Nat) :
    M (m+2) 6 ≤ 6 + ((m+1)*12 + 6)/7 := by
  obtain ⟨G,size,_,no,_,lb⟩ := Build.sharp (m+2) 6 (by decide)
  obtain ⟨j,S,splitS,later,cnt⟩ := Pairing.peelLast (n:=m+1) size
  have selected : G.shared.filter (fun k => k < j) = S := by
    ext k
    rw [splitS,Finset.mem_filter,Finset.mem_insert]
    constructor
    · rintro ⟨eq|hs,lt⟩
      · omega
      · exact hs
    · exact fun h => ⟨Or.inr h,later k h⟩
  have before := G.beforeLast 7 j
  rw [selected] at before
  obtain ⟨v,ok,run⟩ := before
  rw [cnt] at run
  let x := ((m+1)*12 + 6)/7
  obtain ⟨s,t,f⟩ := fits (x:=x) _ run (by unfold x; omega)
  have cut := G.attach (x:=x) v splitS later ok no (fun _ => by omega) f
  rw [Nat.add_comm 6]
  exact le_of_not_gt fun gt => lb _ gt cut

theorem exact6 (k : Nat) : M k 6 = Lower.candidate k 6 := by
  by_cases small : k ≤ 3
  · exact Lower.few_shared k 6 (by decide) small
  refine le_antisymm ?_ (Lower.uniform k _ (by decide))
  have hi := upper6 (k-2)
  rw [show k-2+2=k by omega,show k-2+1=k-1 by omega] at hi
  rw [Lower.candidate,ite_eq_right (by omega)]
  split
  · rcases (show k=4 ∨ k=6 by omega) with rfl|rfl <;> exact hi
  exact hi

#print axioms fits
#print axioms upper6
#print axioms exact6
end Spread
