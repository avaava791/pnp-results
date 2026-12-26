import FiniteTests

namespace PNP
open Turing
set_option autoImplicit false

/-- This RHS is the resource specification of Complexitylib's
    mem_P_iff_exists_decidableInTimeAndSpace, specialized to binary CNF. -/
def Statement : Prop :=
  ∃ t s : ℕ → ℕ, Cslib.PolynomiallyBounded t ∧ Cslib.PolynomiallyBounded s ∧
    MultiTapeTM.DecidableInTimeAndSpace {φ | Satisfiable φ} encCNF
      (fun φ => t (encCNF φ).length) (fun φ => s (encCNF φ).length)

theorem statement_iff : Statement ↔ SatP := by
  have eq : MultiTapeTM.indicator {φ | Satisfiable φ} = satBit := by
    funext φ
    apply Bool.eq_iff_iff.mpr
    simp [MultiTapeTM.indicator, satBit_true]
  unfold Statement MultiTapeTM.DecidableInTimeAndSpace
  rw [eq]
  rfl

def Pass (a : ℕ) : Prop := ∀ x, test a x = true
def Within (a b : ℕ) : Prop := ∀ x < b, test a x = true

theorem positive : Statement ↔ ∃ a, Pass a := statement_iff.trans sat_normal
theorem negative : ¬Statement ↔ ∀ a, ∃ x, test a x = false :=
  (not_congr statement_iff).trans sep_normal

/-- A finite list of tests can always be passed by a machine which is wrong
    outside that list. This uses no conjecture and is about the actual test. -/
theorem finite_can_mislead (b : ℕ) :
    ∃ a, Within a b ∧ ∃ x, b ≤ x ∧ test a x = false := by
  let S := (List.range b).map formula
  let z : Formula := List.replicate ((S.map List.length).sum+1) []
  have fresh : z ∉ S := by
    intro mem
    have le : z.length ≤ (S.map List.length).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem mem)
    simp [z] at le
  obtain ⟨n,u,t,h⟩ := realize (z :: S) (fun φ => decide (φ ∈ S))
  let p : Program := ⟨0,n,u,t,1,1⟩
  have within : Within (index p) b := by
    intro x hx
    have m : formula x ∈ S := List.mem_map_of_mem (List.mem_range.mpr hx)
    rw [test,program_index]
    exact (h _ (List.mem_cons.mpr (.inr m))).trans (decide_eq_true m)
  obtain ⟨x,rflx⟩ := formula_onto z
  have bad : test (index p) x = false := by
    rw [test, program_index, rflx]
    exact (h _ List.mem_cons_self).trans (decide_eq_false fresh)
  refine ⟨_,within,x,?_,bad⟩
  by_contra! lt
  have a := within x lt
  simp [bad] at a

/-- Uniformity in the machine code, even only along arbitrarily long tests. -/
theorem bounded_catalogue :
    Statement ↔ ∃ K : ℕ, ∀ b, ∃ a ≤ K, Within a b := by
  constructor
  · rintro h
    obtain ⟨a,ha⟩ := positive.mp h
    exact ⟨a,fun _ => ⟨a,le_rfl,fun x _ => ha x⟩⟩
  · rintro ⟨K,h⟩
    by_contra no
    have allfail := negative.mp no
    choose f hf using allfail
    let L := (List.range (K+1)).map f
    obtain ⟨a,ha,last⟩ := h (L.sum+1)
    have mem : f a ∈ L := List.mem_map_of_mem (List.mem_range.mpr (by omega))
    have ok := last (f a) (Nat.lt_succ_of_le (List.le_sum_of_mem mem))
    simp [hf] at ok

theorem escape :
    ¬ Statement ↔ ∀ K, ∃ b, ∀ a ≤ K, ∃ x < b, test a x = false := by
  rw [bounded_catalogue]
  simp [Within]

/- A restricted infinitary rule with ONE layer of infinitely many premises.
   A plan has a finite description but its validity is not a finite check. -/
inductive Plan
  | solver (a : ℕ)
  | refute
  deriving Repr

def conclusion : Plan → Prop
  | .solver _ => Statement
  | .refute => ¬ Statement

/-- A leaf is a concrete finite computation. A solver uses the sole label 0.
    A refutation supplies one failing formula number at its i-th branch. -/
def leaf : Plan → ℕ → ℕ → Bool
  | .solver a, i, z => (z == 0) && test a i
  | .refute, i, z => !(test i z)

def Valid (d : Plan) : Prop := ∀ i : ℕ, ∃ z : ℕ, leaf d i z = true

theorem solver_valid (a : ℕ) : Valid (.solver a) ↔ Pass a := by
  simp [Valid,leaf,Pass]
theorem refute_valid : Valid .refute ↔ ¬Statement := by
  simp [Valid,leaf,negative]

theorem plan_sound (d : Plan) (h : Valid d) : conclusion d := by
  cases d with
  | solver a => exact positive.mpr ⟨a,(solver_valid a).mp h⟩
  | refute => exact refute_valid.mp h

/-- Classical existence in the specified infinitary calculus.
    This theorem does NOT output a side or a finitary proof in PA, ZFC or Lean. -/
theorem one_omega : ∃ d : Plan, Valid d := by
  by_cases p : Statement
  · obtain ⟨a,h⟩ := positive.mp p
    exact ⟨.solver a,(solver_valid a).mpr h⟩
  · exact ⟨.refute,refute_valid.mpr p⟩

/-- Once the plan and a validity proof have actually been supplied,
    each branch is obtained by least search. -/
def branch (d : Plan) (h : Valid d) (i : ℕ) : ℕ := Nat.find (h i)

theorem branch_ok (d : Plan) (h : Valid d) (i : ℕ) :
    leaf d i (branch d h i) = true := Nat.find_spec (h i)

/- An ordinary verifier has finite certificates and returns a Boolean.
   Its parameter must be instantiated separately. -/
abbrev Verifier := Bool → ℕ → Bool
def FiniteDecision (V : Verifier) := ∃ n, V true n = true ∨ V false n = true
def Sound (V : Verifier) :=
  (∀ n, V true n = true → Statement) ∧ (∀ n, V false n = true → ¬ Statement)

def first (V : Verifier) (h : FiniteDecision V) : ℕ := Nat.find h
def answer (V : Verifier) (h : FiniteDecision V) : Bool := V true (first V h)

theorem extract (V : Verifier) (h : FiniteDecision V) :
    V (answer V h) (first V h) = true := by
  have e : V true (first V h) = true ∨ V false (first V h) = true := Nat.find_spec h
  unfold answer
  cases hv : V true (first V h) <;> simp_all

theorem correct (V : Verifier) (sound : Sound V) (h : FiniteDecision V) :
    (answer V h = true ↔ Statement) ∧ (answer V h = false ↔ ¬Statement) := by
  have e := extract V h
  cases hv : answer V h
  · rw [hv] at e
    simp [sound.2 _ e]
  · rw [hv] at e
    simp [sound.1 _ e]

#print axioms statement_iff
#print axioms positive
#print axioms negative
#print axioms finite_can_mislead
#print axioms bounded_catalogue
#print axioms escape
#print axioms plan_sound
#print axioms one_omega
#print axioms branch_ok
#print axioms extract
#print axioms correct
end PNP
