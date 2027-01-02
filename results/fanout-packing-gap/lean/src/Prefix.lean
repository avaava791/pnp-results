module
public import Results
public import TwoDAG
@[expose] public section
namespace Pairing
open LocalTree.Tree DAG DAG.Graph Enumeration
variable {p r m : Nat}

def Funded (G : Graph) (S : Finset Nat) (p B : Nat) : Prop :=
  ∃ (v : Fin p → Reading) (u : Equiv.Perm (Fin p)), ValidRows G S v ∧
    ∀ i, (∑ k ∈ S, G.due p (v i) k) + (u i).val ≤ B

theorem extend (G : Graph) {S : Finset Nat} {j k B h : Nat} (gm : Game p h)
    (late : ∀ i ∈ S, i < j) (next : ∀ i ∈ insert j S, i < k)
    (old : Funded G S p B) : Funded G (insert k (insert j S)) p (B+h) := by
  obtain ⟨v,u,mask,bill⟩ := old
  let c := fun i => G.cost p (v i) j
  let d := fun i flag => G.cost p (setBit (v i) j flag) k
  obtain ⟨a,b,r,yesA,yesB,noA,noB,limit⟩ := carryPair gm u c d
  let w := fun i => setBit (v i) j (a i)
  obtain ⟨rowsA,sumA⟩ := appendFlag G late v a mask yesA noA
  obtain ⟨rowsB,sumB⟩ := appendFlag G next w b rowsA yesB noB
  refine ⟨_,r,rowsB,fun i => ?_⟩
  rw [sumB]
  change (∑ q ∈ insert j S, G.due p (setBit (v i) j (a i)) q) +
       (if b i then 0 else d i (a i)) + (r i).val ≤ B+h
  rw [sumA]
  have h1 := bill i
  have h2 := limit i
  dsimp only [c] at h2
  omega

theorem seed (G : Graph) (hr : 1 ≤ r) {x y : Nat} (lt : x < y) :
    Funded G {x,y} (r+1) (G.twoTable r hr x y).value := by
  let T := G.twoTable r hr x y
  let v := fun i : Fin (r+1) =>
    setBit (setBit baseline x (T.flagX i)) y (T.flagY i)
  have vx (i) : v i x = T.flagX i := by simp [v,setBit,lt.ne]
  have vy (i) : v i y = T.flagY i := by simp [v,setBit]
  have cx (i) : G.cost (r+1) (v i) x = T.a := by
    unfold v
    rw [G.stable _ _ _ _ lt.le,G.stable _ _ _ _ le_rfl]
    rfl
  have cy (i) : G.cost (r+1) (v i) y = T.py i := by
    unfold v Two.Table.py
    rw [G.stable _ _ _ _ le_rfl]
    cases T.flagX i <;> rfl
  let f : Fin (r+1) → Fin (r+1) := fun i => ⟨T.rank i,T.in_range i⟩
  have inj : Function.Injective f := fun i j e => T.separate i j (congrArg Fin.val e)
  refine ⟨v,Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩,?_,?_⟩
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · unfold Yes No
      simp_rw [vx,cx]
      exact ⟨T.assignedX,T.offX⟩
    · obtain rfl := Finset.mem_singleton.mp hj
      unfold Yes No
      simp_rw [vy,cy]
      exact ⟨T.assignedY,fun i h => (T.offY i h).1⟩
  · intro i
    rw [Finset.sum_pair lt.ne,due,due,vx,vy,cx,cy]
    exact T.invoice i

theorem series (G : Graph) (hr : 1 ≤ r) {S : Finset Nat}
    (count : S.card = 2*m+2) :
    ∃ x y, x ∈ S ∧ y ∈ S ∧ x < y ∧
      (∀ z ∈ S, z ≠ x → y ≤ z) ∧
      Funded G S (r+1) ((G.twoTable r hr x y).value + m*((r+2)/2)) := by
  induction m generalizing S with
  | zero =>
    obtain ⟨x,y,ne,eq⟩ := Finset.card_eq_two.mp (show S.card = 2 by omega)
    have aux (a b : Nat) (lt : a < b) (rep : S = {a,b}) :
        ∀ z ∈ S, z ≠ a → b ≤ z := by simp [rep]
    rcases Nat.lt_or_gt_of_ne ne with lt|lt
    · exact ⟨x,y,by simp [eq],by simp [eq],lt,aux x y lt eq,by simpa [eq] using seed G hr lt⟩
    · have rev := eq.trans (Finset.pair_comm x y)
      exact ⟨y,x,by simp [eq],by simp [eq],lt,aux y x lt rev,by simpa [rev] using seed G hr lt⟩
  | succ m ih =>
    obtain ⟨k,T,rfl,last,ct⟩ := peelLast (S := S) (n := 2*m+3) (by omega)
    obtain ⟨j,U,rfl,prev,cu⟩ := peelLast ct
    obtain ⟨x,y,hx,hy,lt,lo,old⟩ := ih cu
    refine ⟨x,y,by simp [hx],by simp [hy],lt,?_,?_⟩
    · intro z hz h
      simp only [Finset.mem_insert] at hz
      rcases hz with rfl|rfl|hz
      · exact (last _ (Finset.mem_insert_of_mem hy)).le
      · exact (prev _ hy).le
      · exact lo _ hz h
    · rw [Nat.succ_mul,← Nat.add_assoc]
      exact extend G (game (by omega)) prev last old

theorem evenBound (G : Graph) (hr : 1 ≤ r) (count : G.shared.card = 2*m+2)
    (no : ¬G.Packed (r+1)) :
    G.Stop (r+(r+2)/3+m*((r+2)/2)) := by
  obtain ⟨x,y,_,_,_,_,v,u,mask,bill⟩ := series G hr count
  apply G.finish no v mask (fun i => (u i).val)
    (fun _ _ e => u.injective (Fin.ext e)) (fun i => (u i).isLt)
  exact fun i => (bill i).trans (Nat.add_le_add_right (G.twoTable r hr x y).bound _)

theorem evenM (m r : Nat) (hr : 1 ≤ r) :
    M (2*m+2) r ≤ r+(r+2)/3+m*((r+2)/2) := by
  obtain ⟨G,card,_,no,_,lb⟩ := Build.sharp (2*m+2) r hr
  exact le_of_not_gt fun lt => lb _ lt (evenBound G hr card no)

#print axioms extend
#print axioms seed
#print axioms series
#print axioms evenBound
#print axioms evenM
end Pairing
