module
public import Summary15
@[expose] public section
namespace Pairing
open DAG DAG.Graph LocalTree.Tree Enumeration

def invoice (a b : Nat) (i : Fin 16) :=
  if i.val < 16-a then a else if i.val < b then 0 else b

/-- Six unordered input profiles, since only a and b affect the multiset.
    Rows can be permuted. Five new columns precede the rank test. -/
def FiveMore : Prop :=
  ∀ (G : Graph) (S : Finset Nat) (x y : Nat), S.card = 7 → S ⊆ G.shared →
    x ∈ S → y ∈ S → x < y → (∀ z ∈ S, z ≠ x → y ≤ z) →
    ∀ a b : Nat, 9 ≤ a → a ≤ 11 → 9 ≤ b → b ≤ 11 →
    ∀ w : Fin 16 → Reading, ValidRows G {x,y} w →
    (∀ i, G.due 16 (w i) x + G.due 16 (w i) y = invoice a b i) →
    ∃ (v : Fin 16 → Reading) (s t : Fin 16 → Nat),
      ValidRows G S v ∧ Rank.Separate s ∧ Rank.Separate t ∧
      ∀ i, s i < 16 ∧ t i < 16 ∧ (∑ k ∈ S, G.due 16 (v i) k) + s i ≤ 28 + t i

theorem reduce (h : FiveMore) : FrontSeven := by
  intro G S x y size sub hx hy lt lo big
  let T := G.twoTable 15 (by decide) x y
  change 19 < T.value at big
  have tr : T.r = 15 := rfl
  have eq : T.value = T.r + T.ceiling := by
    have := T.bound
    unfold Two.Table.ceiling at *
    omega
  obtain ⟨b,_,_,mn,hi⟩ := T.sharp_range eq
  unfold Two.Table.ceiling Two.Table.hi at hi
  unfold Two.Table.ceiling at mn
  have mono := T.mono
  have aa : 9 ≤ T.a ∧ T.a ≤ 11 := by omega
  have bb : 9 ≤ T.high ∧ T.high ≤ 11 := by omega
  let A := fun i : Fin 16 => decide (16-T.a ≤ i.val)
  let B := fun i : Fin 16 => decide (i.val < T.high)
  let v := fun i => setBit (setBit baseline x (A i)) y (B i)
  have vx (i) : v i x = A i := by simp [v,setBit,lt.ne]
  have vy (i) : v i y = B i := by simp [v,setBit]
  have cx (i) : G.cost 16 (v i) x = T.a := by
    unfold v
    rw [G.stable _ _ _ _ lt.le,G.stable _ _ _ _ le_rfl]
    rfl
  have cy (i) : G.cost 16 (v i) y = if A i then T.high else T.c := by
    unfold v
    rw [G.stable _ _ _ _ le_rfl]
    cases A i <;> rfl
  apply h G S x y size sub hx hy lt lo T.a T.high aa.1 aa.2 bb.1 bb.2 v
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · unfold Yes No
      simp_rw [vx,cx]
      refine ⟨⟨fun i => 15-i.val,Rank.reverse_separate _ (fun _ _ => Fin.ext)
        (fun i => i.isLt),fun i e => ?_⟩,fun _ _ => by omega⟩
      have := of_decide_eq_true e
      change 15-i.val < T.a
      omega
    · obtain rfl := Finset.mem_singleton.mp hj
      unfold Yes No
      simp_rw [vy,cy]
      refine ⟨⟨Fin.val,fun _ _ => Fin.ext,fun i e => ?_⟩,fun _ _ => ?_⟩
      · simp only [A,B,decide_eq_true_eq] at *
        split <;> omega
      · split <;> omega
  · intro i
    rw [due,due,vx,vy,cx,cy]
    simp only [invoice,A,B,decide_eq_true_eq]
    split_ifs <;> omega

theorem fromProfiles (h : FiveMore) (k : Nat) : M k 15 = value15 k :=
  whole (reduce h) k

#print axioms reduce
#print axioms fromProfiles
end Pairing
