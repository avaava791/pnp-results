module
public import Complete
public import Game
@[expose] public section

namespace Pairing
open LocalTree.Tree DAG DAG.Graph
variable {p h m : Nat}

/-- Run a pair in increasing order of the incoming rank u, then undo the
    permutation. The original row identities never change. -/
theorem carryPair (game : Game p h) (u : Equiv.Perm (Fin p))
    (c : Fin p → Nat) (d : Fin p → Bool → Nat) :
    ∃ (a b : Fin p → Bool) (w : Equiv.Perm (Fin p)),
      Rank.Assigned c a ∧ Rank.Assigned (fun i => d i (a i)) b ∧
      (∀ i, a i = false → c i < p) ∧
      (∀ i, b i = false → d i (a i) < p) ∧
      ∀ i, (if a i then 0 else c i) + (if b i then 0 else d i (a i)) +
        (w i).val ≤ h + (u i).val := by
  obtain ⟨a,b,f,⟨s,hs,ys⟩,⟨t,ht,yt⟩,na,nb,inj,lt,bound⟩ :=
    game (fun i => c (u.symm i)) (fun i => d (u.symm i))
  let F (i : Fin p) : Fin p := ⟨f (u i),lt _⟩
  have fi : Function.Injective F := by
    intro i j e
    exact u.injective (inj (congrArg Fin.val e))
  refine ⟨a ∘ u,b ∘ u,Equiv.ofBijective F ⟨fi,Finite.surjective_of_injective fi⟩,
    ⟨s ∘ u,fun i j e => u.injective (hs _ _ e),?_⟩,
    ⟨t ∘ u,fun i j e => u.injective (ht _ _ e),?_⟩,?_,?_,?_⟩
  · intro i hi
    simpa only [u.symm_apply_apply,Function.comp_apply] using ys (u i) hi
  · intro i hi
    simpa only [u.symm_apply_apply,Function.comp_apply] using yt (u i) hi
  · intro i hi
    simpa only [u.symm_apply_apply,Function.comp_apply] using na (u i) hi
  · intro i hi
    simpa only [u.symm_apply_apply,Function.comp_apply] using nb (u i) hi
  · intro i
    have lim := bound (u i)
    simp only [u.symm_apply_apply] at lim
    exact lim

def ValidRows (G : Graph) (S : Finset Nat) (v : Fin p → Reading) : Prop :=
  ∀ k ∈ S, G.Yes v k ∧ ∀ i, G.No p (v i) k

/-- Append one column. Its own old price and every earlier price are
    independent of the new bit by topological order. -/
theorem appendFlag (G : Graph) {S : Finset Nat} {j : Nat}
    (late : ∀ k ∈ S, k < j) (v : Fin p → Reading) (a : Fin p → Bool)
    (old : ValidRows G S v)
    (yes : Rank.Assigned (fun i => G.cost p (v i) j) a)
    (off : ∀ i, a i = false → G.cost p (v i) j < p) :
    let w := fun i => setBit (v i) j (a i)
    ValidRows G (insert j S) w ∧
    ∀ i, (∑ k ∈ insert j S, G.due p (w i) k) =
      (∑ k ∈ S, G.due p (v i) k) + (if a i then 0 else G.cost p (v i) j) := by
  intro w
  have fresh : j ∉ S := fun e => (late _ e).false
  have same (i k) (lt : k ≤ j) : G.cost p (w i) k = G.cost p (v i) k :=
    G.stable _ _ _ _ lt
  have prior (i k) (hk : k ∈ S) : w i k = v i k := by simp [w,setBit,(late k hk).ne]
  have newBit (i) : w i j = a i := by simp [w,setBit]
  constructor
  · intro k hk
    rcases Finset.mem_insert.mp hk with rfl|hk
    · unfold Yes No
      simp_rw [newBit,same _ _ le_rfl]
      exact ⟨yes,off⟩
    · unfold Yes No
      simp_rw [prior _ _ hk,same _ _ (late k hk).le]
      exact old k hk
  · intro i
    have keep : (∑ k ∈ S, G.due p (w i) k) = ∑ k ∈ S, G.due p (v i) k := by
      refine Finset.sum_congr rfl ?_
      intro k hk
      rw [due,due,prior _ _ hk,same _ _ (late k hk).le]
    rw [Finset.sum_insert fresh, keep, Nat.add_comm, due, newBit, same _ _ le_rfl]

def Carries (G : Graph) (S : Finset Nat) (p budget : Nat) : Prop :=
  ∃ (v : Fin p → Reading) (u : Equiv.Perm (Fin p)), ValidRows G S v ∧
    ∀ i, (∑ k ∈ S, G.due p (v i) k) + (u i).val ≤ budget + i.val

theorem appendPair (G : Graph) (game : Game p h) {S : Finset Nat} {j k B : Nat}
    (late : ∀ i ∈ S, i < j) (next : ∀ i ∈ insert j S, i < k)
    (old : Carries G S p B) : Carries G (insert k (insert j S)) p (B+h) := by
  obtain ⟨v,u,mask,bill⟩ := old
  let c := fun i => G.cost p (v i) j
  let d := fun i flag => G.cost p (setBit (v i) j flag) k
  obtain ⟨a,b,r,yesA,yesB,noA,noB,limit⟩ := carryPair game u c d
  let w := fun i => setBit (v i) j (a i)
  obtain ⟨rowsA,sumA⟩ := appendFlag G late v a mask yesA noA
  obtain ⟨rowsB,sumB⟩ := appendFlag G next w b rowsA yesB noB
  refine ⟨_,r,rowsB,fun i => ?_⟩
  rw [sumB]
  change (∑ q ∈ insert j S, G.due p (setBit (v i) j (a i)) q) +
       (if b i then 0 else d i (a i)) + (r i).val ≤ B+h+i.val
  rw [sumA]
  have h1 := bill i
  have h2 := limit i
  dsimp only [c] at h2
  omega

theorem peelLast {S : Finset Nat} {n : Nat} (card : S.card = n + 1) :
    ∃ j T, S = insert j T ∧ (∀ k ∈ T, k < j) ∧ T.card = n := by
  have pos : S.Nonempty := Finset.card_pos.mp (by omega)
  let j := S.max' pos
  have mem : j ∈ S := Finset.max'_mem _ _
  refine ⟨j,S.erase j,(Finset.insert_erase mem).symm,?_,?_⟩
  · intro k hk
    obtain ⟨hne,hk⟩ := Finset.mem_erase.mp hk
    exact lt_of_le_of_ne (Finset.le_max' _ _ hk) hne
  · have := Finset.card_erase_add_one mem
    omega

/-- The incoming rank starts at the row number. Each pair replaces it by a
    permutation, so all intermediate ranks cancel in the row's cost bound. -/
theorem paired (G : Graph) (game : Game p h) {S : Finset Nat}
    (card : S.card = 2*m) : Carries G S p (m*h) := by
  induction m generalizing S with
  | zero =>
    have empty : S = ∅ := Finset.card_eq_zero.mp (by omega)
    subst S
    exact ⟨fun _ _ => false,Equiv.refl _,by simp [ValidRows],by simp⟩
  | succ m ih =>
    obtain ⟨k,T,rfl,last,ct⟩ := peelLast (S := S) (n := 2*m+1) (by omega)
    obtain ⟨j,U,rfl,prev,cu⟩ := peelLast ct
    rw [Nat.succ_mul]
    exact appendPair G game prev last (ih cu)

/-- Leave the greatest shared node for the final two-tree bound. -/
theorem odd_upper (G : Graph) {p h m : Nat} (game : Game p h)
    (card : G.shared.card = 2*m+1) (no : ¬G.Packed p) : G.Stop (m*h+(p-1)) := by
  obtain ⟨j,S,splitS,later,cnt⟩ := peelLast card
  obtain ⟨v,u,old,bill⟩ := paired G game cnt
  refine G.attach (d := fun i => (i.val : Int) - (u i).val)
    (s := fun i => (u i).val) (t := Fin.val) v splitS later old no ?_ ?_
  · intro i
    have := bill i
    omega
  · refine ⟨fun _ _ eq => u.injective (Fin.ext eq),fun _ _ => Fin.ext,fun i => ?_⟩
    exact ⟨(u i).isLt,i.isLt,le_of_eq (sub_add_cancel (i.val : Int) ((u i).val : Int))⟩

end Pairing

#print axioms Pairing.carryPair
#print axioms Pairing.appendFlag
#print axioms Pairing.appendPair
#print axioms Pairing.peelLast
#print axioms Pairing.paired
#print axioms Pairing.odd_upper
