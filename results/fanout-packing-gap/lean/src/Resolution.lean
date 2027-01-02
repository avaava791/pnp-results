module
public import Central
public import Five
@[expose] public section
namespace Short
open Enumeration Upper DAG

/-- Pass from the proper strict prefix estimates to a two-permutation
    certificate without retaining any local costs of the last vertex. -/
theorem penultimate {m x : Nat} (d : Fin 5 → Nat)
    (run : Run 5 (m+1) (List.ofFn d)) (budget : (m+1)*6 ≤ x*5) :
    ∃ (w : Fin 5 → Int) (s t : Fin 5 → Nat),
      (∀ i, (d i : Int) ≤ (x : Int) + w i) ∧ Rank.Fits w s t := by
  obtain ⟨len,ord,est⟩ := invariant run
  have a := strict_prefix run 1 (by decide) (by decide)
  have b := strict_prefix run 2 (by decide) (by decide)
  have c := strict_prefix run 3 (by decide) (by decide)
  have e := strict_prefix run 4 (by decide) (by decide)
  have f := est 5 len.ge
  have li : List.ofFn d = [d 0,d 1,d 2,d 3,d 4] := by
    simp only [List.ofFn_succ,List.ofFn_zero]
    rfl
  simp only [li,Desc,List.pairwise_cons,List.mem_cons,List.not_mem_nil,
    or_false,forall_eq_or_imp,forall_eq] at ord
  simp only [li,cap,H,List.take_succ_cons,List.take_zero,List.sum_cons,
    List.sum_nil,Nat.add_zero] at a b c e f
  let w := fun i : Fin 5 => (d i : Int) - x
  obtain ⟨s,t,fit⟩ := complete_five (w 0) (w 1) (w 2) (w 3) (w 4)
    (by unfold w; omega) (by unfold w; omega)
  refine ⟨_,s,t,?_,fit⟩
  intro i
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl <;> simp [five,w]

theorem four_upper (m : Nat) :
    M (m+2) 4 ≤ 4 + ((m+1)*6 + 4)/5 := by
  obtain ⟨G,size,_,no,_,lb⟩ := Build.sharp (m+2) 4 (by decide)
  obtain ⟨j,S,splitS,later,cnt⟩ := Pairing.peelLast (n:=m+1) size
  have selected : G.shared.filter (fun k => k < j) = S := by
    ext k
    rw [splitS,Finset.mem_filter,Finset.mem_insert]
    constructor
    · rintro ⟨eq|hs,lt⟩
      · omega
      · exact hs
    · exact fun h => ⟨Or.inr h,later k h⟩
  have before := G.beforeLast 5 j
  rw [selected] at before
  obtain ⟨v,ok,run⟩ := before
  rw [cnt] at run
  let x := ((m+1)*6 + 4)/5
  obtain ⟨w,s,t,h,f⟩ := penultimate (x:=x) _ run (by unfold x; omega)
  have cut := G.attach v splitS later ok no h f
  rw [Nat.add_comm 4]
  exact le_of_not_gt fun gt => lb _ gt cut

theorem four (k : Nat) :
    M k 4 = 4 + ((k-1)*6+4)/5 := by
  by_cases lo : k < 3
  · rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl
    · have h := major 0 4 (by decide)
      have := nonempty 0 4 (by decide)
      simp only [Nat.zero_mul,Nat.zero_div] at h
      omega
    · have h : M 1 4 ≤ 4 := Pairing.odd_bound 0 4 (by decide)
      have := nonempty 1 4 (by decide)
      omega
    · have := Triangle.two 4 (by decide)
      omega
  have h := central_core k 2 (by omega) (by decide)
  have hi := four_upper (k-2)
  rw [show k-2+2=k by omega,show k-2+1=k-1 by omega] at hi
  exact Nat.le_antisymm hi h

theorem two (k : Nat) : M k 2 = 2 + k*2/3 := by
  have ub := major k 2 (by decide)
  change M k 2 ≤ 2+k*2/3 at ub
  apply Nat.le_antisymm ub
  by_cases h : k < 3
  · rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl
    · exact nonempty 0 2 (by decide)
    · exact nonempty 1 2 (by decide)
    · exact (Triangle.two 2 (by decide)).ge
  have lb : 2+((k-1)*2+2)/3 ≤ M k 2 := central_core k 1 (by omega) (by decide)
  omega

theorem six (k : Nat) (ne : 0<k) (res : k%7=0 ∨ k%7=4) :
    M k 6 = 6+((k-1)*12+6)/7 := by
  have lb : 6+((k-1)*12+6)/7 ≤ M k 6 := central_core k 3 (by omega) (by decide)
  apply Nat.le_antisymm _ lb
  rcases res with e|e
  · have up := reduced k 6 (k*12/7) (by decide) (by decide) ne
      (by change k*12=7*(k*12/7); omega)
    omega
  · have up : M k 6 ≤ 6+k*12/7 := major k 6 (by decide)
    omega

#print axioms penultimate
#print axioms four_upper
#print axioms four
#print axioms two
#print axioms six
end Short
