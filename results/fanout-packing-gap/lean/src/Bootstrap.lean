module
public import Laws
@[expose] public section
namespace Pairing
open Enumeration DAG DAG.Graph LocalTree.Tree

/-- The sole missing finite certificate. 7 shared flags, no output or
    suffix assumptions, only the exceptional two-column tables. -/
def FrontSeven : Prop :=
  ∀ (G : Graph) (S : Finset Nat) (x y : Nat), S.card = 7 → S ⊆ G.shared →
    x ∈ S → y ∈ S → x < y → (∀ z ∈ S, z ≠ x → y ≤ z) →
    19 < (G.twoTable 15 (by decide) x y).value →
    ∃ (v : Fin 16 → Reading) (s t : Fin 16 → Nat),
      ValidRows G S v ∧ Rank.Separate s ∧ Rank.Separate t ∧
      ∀ i, s i < 16 ∧ t i < 16 ∧ (∑ k ∈ S, G.due 16 (v i) k) + s i ≤ 28 + t i

theorem eight (cert : FrontSeven) (G : Graph) (S : Finset Nat) (sub : S ⊆ G.shared)
    (size : S.card = 8) : Funded G S 16 43 := by
  obtain ⟨x,y,hx,hy,lt,lo,v,u,mask,bill⟩ := series G (m:=3) (r:=15) (by decide) size
  by_cases small : (G.twoTable 15 (by decide) x y).value ≤ 19
  · exact ⟨v,u,mask,fun i => (bill i).trans (Nat.add_le_add_right small 24)⟩
  obtain ⟨j,T,rfl,late,ct⟩ := peelLast (n:=7) size
  have xx : x ∈ T := by
    rcases Finset.mem_insert.mp hx with eq|h
    · subst x
      rcases Finset.mem_insert.mp hy with eq|h
      · omega
      · have := late _ h
        omega
    exact h
  have yy : y ∈ T := by
    rcases Finset.mem_insert.mp hy with eq|h
    · obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < (T.erase x).card by
        rw [Finset.card_erase_of_mem xx,ct]; decide)
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hz
      have := lo z (Finset.mem_insert_of_mem mem) ne
      have := late z mem
      omega
    exact h
  obtain ⟨w,s,t,rows,inj,sep,ok⟩ := cert G T x y ct
    (fun _ h => sub (Finset.mem_insert_of_mem h)) xx yy lt
    (fun _ h => lo _ (Finset.mem_insert_of_mem h)) (lt_of_not_ge small)
  let a := fun i => decide (s i < G.cost 16 (w i) j)
  have off (i) (e : a i = false) : G.cost 16 (w i) j < 16 := by
    simp only [a,decide_eq_false_iff_not] at e
    exact (Nat.le_of_not_lt e).trans_lt (ok i).1
  obtain ⟨new,add⟩ := appendFlag G late w a rows
    ⟨s,inj,fun _ hi => of_decide_eq_true hi⟩ off
  let f : Fin 16 → Fin 16 := fun i => ⟨15-t i,by omega⟩
  have fi : Function.Injective f := by
    intro i j e
    apply sep
    have h : 15-t i = 15-t j := congrArg Fin.val e
    have := (ok i).2.1
    have := (ok j).2.1
    omega
  refine ⟨_,Equiv.ofBijective f ⟨fi,Finite.surjective_of_injective fi⟩,new,fun i => ?_⟩
  rw [add]
  obtain ⟨_,le,ineq⟩ := ok i
  change _ + (15-t i) ≤ 43
  simp only [a,decide_eq_true_eq]
  split <;> omega

theorem allEven (cert : FrontSeven) (G : Graph) (m : Nat) (S : Finset Nat)
    (sub : S ⊆ G.shared) (size : S.card = 2*m+8) : Funded G S 16 (43+m*8) := by
  induction m generalizing S with
  | zero => simpa using eight cert G S sub size
  | succ m ih =>
    obtain ⟨j,T,rfl,late,ct⟩ := peelLast (S:=S) (n:=2*m+9) (by omega)
    obtain ⟨i,U,rfl,prev,cu⟩ := peelLast ct
    rw [Nat.succ_mul,← Nat.add_assoc]
    exact extend G (game (by decide)) prev late (ih U
      (fun _ h => sub (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))) cu)

theorem conditional (cert : FrontSeven) (m : Nat) : M (2*m+8) 15 = 43+m*8 := by
  have lo := Lower.even_fifteen (m+4) (by omega)
  rw [show 2*(m+4) = 2*m+8 by omega] at lo
  obtain ⟨G,h,_,no,_,lb⟩ := Build.sharp (2*m+8) 15 (by decide)
  obtain ⟨v,u,mask,bill⟩ := allEven cert G m _ (Finset.Subset.refl _) h
  have stop := G.finish no v mask (fun i => (u i).val)
    (fun _ _ e => u.injective (Fin.ext e)) (fun i => (u i).isLt) bill
  exact le_antisymm (le_of_not_gt (fun lt => lb _ lt stop)) (by omega)

theorem smallFifteen : M 4 15 = 28 ∧ M 6 15 = 36 :=
  ⟨le_antisymm (evenM 1 15 (by decide)) Lower.small_pair.1,
   le_antisymm (evenM 2 15 (by decide)) Lower.small_pair.2⟩

#print axioms eight
#print axioms allEven
#print axioms conditional
#print axioms smallFifteen
end Pairing
