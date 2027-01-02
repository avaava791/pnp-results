module
public import Mathlib.Data.Fintype.Prod
public import Profiles
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Sort
@[expose] public section
open LocalTree Tree Profile
open scoped Classical
noncomputable section
namespace Enumeration
variable {α : Type} [Fintype α] [DecidableEq α] (F : Finset α → Finset α)
def chain : Nat → Finset α
  | 0 => ∅
  | n+1 => chain n ∪ F (chain n)

theorem stable (n : Nat) (big : Fintype.card α ≤ n) :
    chain F (n+1) = chain F n := by
  have grow (i : Nat) : chain F (i+1) ≠ chain F i → i < (chain F (i+1)).card := by
    induction i with
    | zero =>
      intro ne
      exact Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr ne)
    | succ i ih =>
      intro ne
      have prev : chain F (i+1) ≠ chain F i := by
        intro e
        apply ne
        conv => lhs; rw [chain,e]
        rw [chain]
      have sub : chain F (i+1) ⊆ chain F (i+1+1) := by
        conv => rhs; rw [chain]
        exact Finset.subset_union_left
      exact lt_of_le_of_lt (ih prev) (Finset.card_lt_card
        ⟨sub,fun h => ne (Finset.Subset.antisymm h sub)⟩)
  by_contra h
  have := grow n h
  have := Finset.card_le_univ (chain F (n+1))
  omega

abbrev Bits (n : Nat) := Fin n → Bool
abbrev Test (n p : Nat) := (Fin p → Bits n) → Bits p → Prop
abbrev Sig (n r cap : Nat) := (Bits n → Fin (cap+1)) × Test n r × Test n (r+1)
variable {n r cap : Nat}

def source : Sig n r cap :=
  (fun _ => ⟨min cap 1,by omega⟩, fun _ a => ∀ i j, a i = true → a j = true → i = j,
    fun _ a => ∀ i j, a i = true → a j = true → i = j)

def wire (j : Fin n) : Sig n r cap :=
  (fun v => ⟨if v j then cap else 0,by split <;> omega⟩,
    fun v a => ∀ i, a i = true → v i j = true,
    fun v a => ∀ i, a i = true → v i j = true)

def merge {p : Nat} (op : Bool) (l u : Test n p) : Test n p :=
  if op then fun v a => l v a ∧ u v a else fun v a =>
    ∃ b : Bits p, l v (fun i => a i && b i) ∧ u v (fun i => a i && !(b i))

def join (op : Bool) (l u : Sig n r cap) : Sig n r cap :=
  (fun v => if op then min (l.1 v) (u.1 v)
    else ⟨min cap ((l.1 v).val + (u.1 v).val),by omega⟩,
   merge op l.2.1 u.2.1, merge op l.2.2 u.2.2)

def expand (i : Fin n) (S : Finset (Sig n r cap)) : Finset (Sig n r cap) :=
  Finset.univ.filter fun x => x = source ∨ (∃ j < i, x = wire j) ∨
    ∃ l ∈ S, ∃ u ∈ S, ∃ op, x = join op l u

def pool (i : Fin n) : Finset (Sig n r cap) :=
  chain (expand i) (Fintype.card (Sig n r cap))


def node (op : Bool) (l u : Tree) := if op then Tree.both l u else Tree.either l u
variable {e : Fin n → Nat} {i : Fin n}
inductive Enc (e : Fin n → Nat) (i : Fin n) : Tree → Sig n r cap → Prop
  | base : Enc e i .leaf source
  | tap (j) (h : j < i) : Enc e i (.tap (e j)) (wire j)
  | step {l u x y} (op : Bool) : Enc e i l x → Enc e i u y →
      Enc e i (node op l u) (join op x y)

theorem complete {t : Tree} {x : Sig n r cap} (h : Enc e i t x) : x ∈ pool i := by
  have close : ∀ z : Sig n r cap, z ∈ expand i (pool i) → z ∈ pool i := by
    intro z hz
    let N := Fintype.card (Sig n r cap)
    have eq := stable (expand (r:=r) (cap:=cap) i) N le_rfl
    rw [chain] at eq
    change z ∈ chain (expand i) N
    rw [← eq]
    exact Finset.mem_union_right _ hz
  induction h with
  | base => exact close _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl rfl⟩)
  | tap j hj => exact close _ (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,Or.inr (Or.inl ⟨j,hj,rfl⟩)⟩)
  | step op _ _ hl hu => exact close _ (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,Or.inr (Or.inr ⟨_,hl,_,hu,op,rfl⟩)⟩)

theorem reconstruct (e : Fin n → Nat) {x : Sig n r cap} (h : x ∈ pool i) :
    ∃ t, Enc e i t x := by
  unfold pool at h
  generalize Fintype.card (Sig n r cap) = m at h
  induction m generalizing x with
  | zero => simp [chain] at h
  | succ m ih =>
    rw [chain] at h
    rcases Finset.mem_union.mp h with old|new
    · exact ih old
    rcases (Finset.mem_filter.mp new).2 with rfl|⟨j,hj,rfl⟩|⟨l,hl,u,hu,op,rfl⟩
    · exact ⟨_,.base⟩
    · exact ⟨_,.tap j hj⟩
    · obtain ⟨a,ha⟩ := ih hl
      obtain ⟨b,hb⟩ := ih hu
      exact ⟨_,.step op ha hb⟩


variable {x : Sig n r cap} {t : Tree}
theorem cost (h : Enc e i t x) (v : Reading) :
    (x.1 (v ∘ e)).val = t.price cap v := by
  induction h with
  | base => rfl
  | tap => rfl
  | step op _ _ hl hu =>
    cases op
    · simp [node,join,price,hl,hu]
    · simp [node,join,price,hl,hu,Fin.val_min]

def correct {p : Nat} (e : Fin n → Nat) (t : Tree) (z : Test n p) :=
  ∀ (v : Fin p → Reading) a, z (fun j => v j ∘ e) a ↔ Able t v a

theorem merge_ok {p : Nat} {l u : Tree} {f g : Test n p} (op : Bool)
    (hl : correct e l f) (hu : correct e u g) :
    correct e (node op l u) (merge op f g) := by
  intro v a
  cases op
  · simp only [node,merge,Bool.false_eq_true,ite_false,either_iff,hl v,hu v]
  · simp only [node,merge,ite_true,both_iff,hl v,hu v]

theorem tests (h : Enc e i t x) :
    correct e t x.2.1 ∧ correct e t x.2.2 := by
  induction h with
  | base => exact ⟨fun v a => (leaf_iff v a).symm, fun v a => (leaf_iff v a).symm⟩
  | tap j _ => exact ⟨fun v a => (tap_iff (e j) v a).symm,fun v a => (tap_iff (e j) v a).symm⟩
  | step op _ _ hl hu => exact ⟨merge_ok op hl.1 hu.1,merge_ok op hl.2 hu.2⟩

#print axioms stable
#print axioms complete
#print axioms reconstruct
#print axioms cost
#print axioms tests
end Enumeration
end
