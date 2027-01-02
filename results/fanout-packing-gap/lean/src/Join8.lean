module
public import Eight
public import Parity
@[expose] public section
namespace Eight
open Pairing DAG DAG.Graph LocalTree.Tree Enumeration

theorem complete (G : Graph) {S : Finset Nat} {j l : Nat}
    (prev : ∀ i ∈ S, i < j) (last : ∀ i ∈ insert j S, i < l)
    (v : Fin 8 → Reading) (old : ValidRows G S v)
    (bill : ∀ i, (∑ a ∈ S, G.due 8 (v i) a) = base i)
    (x y z : Fin 9) (eq : ∀ i, G.cost 8 (v i) j = (group x y z i).val) :
    Funded G (insert l (insert j S)) 8 13 := by
  obtain ⟨u,s,t,hu,hs,ht,ok⟩ := fits x y z
  let a := fun i => decide (u i < G.cost 8 (v i) j)
  have off (i) (h : a i = false) : G.cost 8 (v i) j < 8 := by
    simp only [a,decide_eq_false_iff_not] at h
    exact (Nat.le_of_not_lt h).trans_lt (hu.1 i)
  obtain ⟨rows,add⟩ := appendFlag G prev v a old ⟨u,hu.2,fun _ h => of_decide_eq_true h⟩ off
  let w := fun i => setBit (v i) j (a i)
  let b := fun i => decide (s i < G.cost 8 (w i) l)
  have off' (i) (h : b i = false) : G.cost 8 (w i) l < 8 := by
    simp only [b,decide_eq_false_iff_not] at h
    exact (Nat.le_of_not_lt h).trans_lt (hs.1 i)
  obtain ⟨new,add'⟩ := appendFlag G last w b rows ⟨s,hs.2,fun _ h => of_decide_eq_true h⟩ off'
  let f : Fin 8 → Fin 8 := fun i => ⟨7-t i,by omega⟩
  have inj : Function.Injective f := by
    intro i j h
    apply ht.2
    have e : 7-t i = 7-t j := congrArg Fin.val h
    have := ht.1 i
    have := ht.1 j
    omega
  refine ⟨_,Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩,new,fun i => ?_⟩
  rw [add']
  have h : (∑ k ∈ insert j S, G.due 8 (w i) k) + s i ≤ 6+t i := by
    unfold w
    rw [add,bill]
    simp only [a,eq,decide_eq_true_eq]
    exact ok i
  change _ + (7-t i) ≤ 13
  have := ht.1 i
  simp only [b,decide_eq_true_eq]
  split <;> omega

theorem four (G : Graph) {x y j l : Nat} (lt : x < y)
    (prev : ∀ i ∈ ({x,y} : Finset Nat), i < j)
    (last : ∀ i ∈ insert j ({x,y} : Finset Nat), i < l) :
    Funded G (insert l (insert j {x,y})) 8 13 := by
  let T := G.twoTable 7 (by decide) x y
  by_cases small : T.value ≤ 9
  · obtain ⟨v,r,yes,lim⟩ := seed G (r:=7) (by decide) lt
    have first : Funded G {x,y} 8 9 :=
      ⟨v,r,yes,fun i => (lim i).trans small⟩
    exact extend G (game (h:=4) (by decide)) prev last first
  have tr : T.r = 7 := rfl
  have eq : T.value = T.r+T.ceiling := by
    have := T.bound
    unfold Two.Table.ceiling at *
    omega
  obtain ⟨bb,_,_,mn,hi⟩ := T.sharp_range eq
  unfold Two.Table.ceiling Two.Table.hi at hi
  unfold Two.Table.ceiling at mn
  have mono := T.mono
  have a5 : T.a = 5 := by omega
  have c5 : T.c = 5 := by omega
  have b5 : T.high = 5 := by omega
  let A := group false true true
  let B := group true false true
  let v := fun i => setBit (setBit baseline x (A i)) y (B i)
  have vx (i) : v i x = A i := by simp [v,setBit,lt.ne]
  have vy (i) : v i y = B i := by simp [v,setBit]
  have cx (i) : G.cost 8 (v i) x = 5 := by
    unfold v
    rw [G.stable _ _ _ _ lt.le,G.stable _ _ _ _ le_rfl]
    exact a5
  have cy (i) : G.cost 8 (v i) y = 5 := by
    unfold v
    rw [G.stable _ _ _ _ le_rfl]
    cases A i
    · exact c5
    · exact b5
  let q (i : Fin 8) : Fin 9 := ⟨G.cost 8 (v i) j,Nat.lt_succ_of_le (priceCap _ _ _)⟩
  apply complete G prev last v _ _ (q 0) (q 3) (q 6)
  · intro i
    have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl|hz
    · unfold Yes No
      simp_rw [vx,cx]
      exact ⟨⟨vec 5 6 7 0 1 2 3 4,by unfold Rank.Separate; decide,by unfold A; decide⟩,by decide⟩
    · obtain rfl := Finset.mem_singleton.mp hz
      unfold Yes No
      simp_rw [vy,cy]
      exact ⟨⟨vec 0 1 2 5 6 7 3 4,by unfold Rank.Separate; decide,by unfold B; decide⟩,by decide⟩
  · intro i
    rw [Finset.sum_pair lt.ne,due,due,vx,vy,cx,cy]
    revert i
    unfold A B
    decide

theorem cascade (G : Graph) (m : Nat) (S : Finset Nat)
    (size : S.card = 2*m+4) : Funded G S 8 (13+m*4) := by
  induction m generalizing S with
  | zero =>
    obtain ⟨l,T,rfl,last,ct⟩ := peelLast (n:=3) size
    obtain ⟨j,U,rfl,prev,cu⟩ := peelLast (n:=2) ct
    obtain ⟨x,y,ne,h⟩ := Finset.card_eq_two.mp cu
    rcases Nat.lt_or_gt_of_ne ne with lt|lt
    · subst U; exact four G lt prev last
    · rw [Finset.pair_comm] at h
      subst U
      exact four G lt prev last
  | succ m ih =>
    obtain ⟨l,T,rfl,last,ct⟩ := peelLast (S:=S) (n:=2*m+5) (by omega)
    obtain ⟨j,U,rfl,prev,cu⟩ := peelLast ct
    rw [Nat.succ_mul,← Nat.add_assoc]
    exact extend G (game (by decide)) prev last (ih U cu)

theorem exact7 (k : Nat) : M k 7 = Lower.candidate k 7 := by
  by_cases odd : k%2 = 1
  · exact Lower.parity _ _ (by decide) (Or.inr (Or.inl ⟨odd,rfl⟩))
  by_cases sm : k ≤ 3
  · exact Lower.few_shared _ _ (by decide) sm
  obtain ⟨m,rfl⟩ : ∃ m, k = 2*m+4 := ⟨k/2-2,by omega⟩
  apply le_antisymm _ (Lower.uniform _ _ (by decide))
  obtain ⟨G,h,_,no,_,lb⟩ := Build.sharp (2*m+4) 7 (by decide)
  obtain ⟨v,u,mask,bill⟩ := cascade G m _ h
  have stop := G.finish no v mask (fun i => (u i).val)
    (fun _ _ e => u.injective (Fin.ext e)) (fun i => (u i).isLt) bill
  have bound : M (2*m+4) 7 ≤ 13+m*4 := le_of_not_gt (fun lt => lb _ lt stop)
  rw [Lower.candidate,ite_eq_right (by omega)]
  split
  · rcases (show m=0 ∨ m=1 by omega) with rfl|rfl <;> exact bound
  unfold Upper.H
  omega

#print axioms complete
#print axioms four
#print axioms cascade
#print axioms exact7
end Eight
