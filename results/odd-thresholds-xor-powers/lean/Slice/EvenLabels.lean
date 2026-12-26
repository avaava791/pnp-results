import Slice.Isolation
import Slice.Cycle

/-!
Counting labelled projections after matching. The list representation
counts occurrences even when several pieces or labels are identical.
-/
namespace Slice.EvenLabels
open Slice.Block

variable {m e k q : Nat} {β : Type u}

/-- A label test using only two equal-width, injectively parametrized
    restrictions and vanishing second differences of their XOR. -/
def RigidLabels (e : Nat) (xs : List (Piece m)) (lab : Piece m → β) : Prop :=
  ∀ a ∈ xs, ∀ b ∈ xs, ∀ H : Word m → Prop, a.d = b.d → Sub H →
    a.d ≤ dimS H + e →
    (∀ u v, H u → H v → a.h u = a.h v → u = v) →
    (∀ u v, H u → H v → b.h u = b.h v → u = v) →
    (∀ u v, H u → H v → ∀ x, mixed (board [a,b]) u v x = false) →
    lab a = lab b

/-- PairFlat is sufficient to apply the projected label test. -/
theorem pair_label {xs : List (Piece m)} {lab : Piece m → β}
    (hr : RigidLabels e xs lab) (a b : Piece m) (rest : List (Piece m))
    (hp : xs.Perm (a::b::rest)) (hf : PairFlat a b rest e) : lab a = lab b := by
  obtain ⟨width,sub,large,injA,injB,mix⟩ := pair_restrictions hf
  exact hr a (hp.mem_iff.mpr (by simp)) b (hp.mem_iff.mpr (by simp))
    (vanish rest) width sub large injA injB mix

/-- Evenness of any predicate constant on the matched pairs. -/
theorem matching_countP (xs : List (Piece m)) (mat : Matching e xs) (p : Piece m → Bool)
    (same : ∀ a b rest, xs.Perm (a::b::rest) → PairFlat a b rest e → p a = p b) :
    xs.countP p % 2 = 0 := by
  obtain ⟨pairs,perm,good⟩ := mat
  rw [perm.countP_eq p]
  clear perm
  induction pairs with
  | nil => simp
  | cons x pairs ih =>
    obtain ⟨rest,pr,hx⟩ := good x (by simp)
    have eq := same _ _ _ pr hx
    have prev := ih (fun t ht => good t (by simp [ht]))
    simp only [List.flatMap_cons,List.cons_append,List.nil_append,List.countP_cons,eq]
    split <;> omega

theorem matching_labels [BEq β] [LawfulBEq β] (xs : List (Piece m)) (mat : Matching e xs)
    (lab : Piece m → β)
    (same : ∀ a b rest, xs.Perm (a::b::rest) → PairFlat a b rest e → lab a = lab b) :
    ∀ label, (xs.map lab).count label % 2 = 0 := by
  intro label
  rw [List.count_eq_countP,List.countP_map]
  apply matching_countP xs mat
  intro a b rest hp hf
  simp only [Function.comp_apply,same a b rest hp hf]

/-- Every width, in particular the width of unexpanded whole blocks,
    occurs an even number of times. This does not require a label test. -/
theorem matching_widths (xs : List (Piece m)) (mat : Matching e xs) :
    ∀ width, (xs.map Piece.d).count width % 2 = 0 := by
  exact matching_labels xs mat Piece.d (fun _ _ _ _ hf => hf.width)

/-- From the hypotheses of the block lemma, all vertex counts and all
    width counts are even. A label may group many equivalent restrictions. -/
theorem near_counts [BEq β] [LawfulBEq β] (xs : List (Piece m)) (lab : Piece m → β)
    (hf : flatOutput xs) (hi : faithful xs) (hk : 2 ≤ k) (he : e+2*k < q)
    (hw : ∀ a ∈ xs, 0 < a.units ∧ a.d = a.units*q ∧ ThirdAt k a)
    (hm : unitCount xs * q = 2 * (m+e)) (even : unitCount xs % 2 = 0)
    (hr : RigidLabels e xs lab) :
    (∀ label, (xs.map lab).count label % 2 = 0) ∧
    (∀ width, (xs.map Piece.d).count width % 2 = 0) := by
  have mat := near_matching xs hf hi hk he hw hm even
  exact ⟨matching_labels xs mat lab (pair_label hr),matching_widths xs mat⟩

/-- The incidence representation uses label none for a whole block and
    some i for normalized vertex i. Only interior degree equations are needed.
    Their evenness and the evenness of the number of whole blocks are derived. -/
theorem near_odd_cycle (xs : List (Piece m)) (lab : Piece m → Option Nat)
    (hf : flatOutput xs) (hi : faithful xs) (hk : 2 ≤ k) (he : e+2*k < q)
    (hw : ∀ a ∈ xs, 0 < a.units ∧ a.d = a.units*q ∧ ThirdAt k a)
    (hm : unitCount xs * q = 2 * (m+e)) (even : unitCount xs % 2 = 0)
    (hr : RigidLabels e xs lab)
    {L n : Nat} (mult : Nat → Nat) (hl : 0 < L)
    (degree : ∀ i, 0 < i → i < L → (xs.map lab).count (some i) = mult (i-1) + mult i)
    (count : n = cycle_total mult L + (xs.map lab).count none)
    (odd : n % 2 = 1) :
    L ≤ n := by
  have ec := (near_counts xs lab hf hi hk he hw hm even hr).1
  apply cycle_block_lower (m := mult) (pairs := (xs.map lab).count none / 2) hl _ _ odd
  · intro i hi ht
    rw [← degree i hi ht]
    exact ec (some i)
  · have := ec none
    omega

end Slice.EvenLabels
