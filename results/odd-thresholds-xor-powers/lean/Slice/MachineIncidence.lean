import Slice.EvenLabels
import Slice.MachineColour

/-!
Transfer of matching to all binary cuts of the deterministic
configuration graph. No decidable equality or enumeration of the
state set is required. Each whole block contributes a single none,
and an edge contributes its two incident vertices in the same order.
-/

namespace Slice.MachineIncidence
open Slice.Block Slice.EvenLabels Slice.MachineColour

variable {α : Type} {m e k q : Nat}

def endpoints (es : List (V α × V α)) : List (Option (V α)) :=
  es.flatMap fun edge => [some edge.1, some edge.2]

def expanded (full : Nat) (es : List (V α × V α)) : List (Option (V α)) :=
  List.replicate full none ++ endpoints es

def marked (c : V α → Bool) : Option (V α) → Bool
  | none => false
  | some v => c v

theorem whole_count (full : Nat) (es : List (V α × V α)) :
    (expanded full es).countP Option.isNone = full := by
  have empty : (endpoints es).countP Option.isNone = 0 := by
    unfold endpoints
    induction es with
    | nil => simp
    | cons edge es ih => simp [ih]
  simp [expanded,List.countP_replicate,empty]

theorem cut_endpoint_parity (c : V α → Bool) (es : List (V α × V α)) :
    (endpoints es).countP (marked c) % 2 = crossings c es % 2 := by
  induction es with
  | nil => simp [endpoints,crossings]
  | cons edge es ih =>
    rw [crossing_cons,show endpoints (edge::es) =
      some edge.1::some edge.2::endpoints es from rfl]
    rw [List.countP_cons,List.countP_cons]
    simp only [marked,cut]
    by_cases h1 : c edge.1 = true <;> by_cases h2 : c edge.2 = true <;> simp_all <;> omega

theorem cut_expanded_parity (c : V α → Bool) (full : Nat) (es : List (V α × V α)) :
    (expanded full es).countP (marked c) % 2 = crossings c es % 2 := by
  simpa [expanded,List.countP_replicate,marked] using cut_endpoint_parity c es

theorem expanded_even (xs : List (Piece m)) (lab : Piece m → Option (V α))
    (mat : Matching e xs) (hr : RigidLabels e xs lab)
    (full : Nat) (es : List (V α × V α))
    (perm : (xs.map lab).Perm (expanded full es))
    (p : Option (V α) → Bool) :
    (expanded full es).countP p % 2 = 0 := by
  rw [← perm.countP_eq p,List.countP_map]
  apply matching_countP xs mat
  intro a b rest hp hf
  simp only [Function.comp_apply,pair_label hr a b rest hp hf]

/-- A matched expansion is balanced across every cut, including those
    defined from a semantic reachability predicate. -/
theorem matching_balanced (xs : List (Piece m)) (lab : Piece m → Option (V α))
    (mat : Matching e xs) (hr : RigidLabels e xs lab)
    (full : Nat) (es : List (V α × V α))
    (perm : (xs.map lab).Perm (expanded full es)) :
    full % 2 = 0 ∧ balanced es := by
  have evenP := expanded_even xs lab mat hr full es perm
  constructor
  · rw [← whole_count full es]
    exact evenP Option.isNone
  · intro c
    rw [← cut_expanded_parity c full es]
    exact evenP (marked c)

/-- The oddness premise counts original occurrences, before expansion.
    Reachability follows even when edge multiplicities and order are free. -/
theorem matching_hits {step : α → α} {start goal : α} (fix : step goal = goal)
    (xs : List (Piece m)) (lab : Piece m → Option (V α))
    (mat : Matching e xs) (hr : RigidLabels e xs lab)
    (full : Nat) (es : List (V α × V α))
    (perm : (xs.map lab).Perm (expanded full es))
    (legal : ∀ edge ∈ es, Legal step start goal edge)
    (odd : (full + es.length) % 2 = 1) :
    Hits step goal start := by
  obtain ⟨evenFull,hbal⟩ := matching_balanced xs lab mat hr full es perm
  exact (odd_iff step start goal fix).mp ⟨es,legal,hbal,by omega⟩

theorem near_hits {step : α → α} {start goal : α} (fix : step goal = goal)
    (xs : List (Piece m)) (lab : Piece m → Option (V α))
    (hf : flatOutput xs) (hi : faithful xs) (hk : 2 ≤ k) (he : e+2*k < q)
    (hw : ∀ a ∈ xs, 0 < a.units ∧ a.d = a.units*q ∧ ThirdAt k a)
    (hm : unitCount xs * q = 2 * (m+e)) (even : unitCount xs % 2 = 0)
    (hr : RigidLabels e xs lab)
    (full : Nat) (es : List (V α × V α))
    (perm : (xs.map lab).Perm (expanded full es))
    (legal : ∀ edge ∈ es, Legal step start goal edge)
    (odd : (full + es.length) % 2 = 1) :
    Hits step goal start := by
  exact matching_hits fix xs lab (near_matching xs hf hi hk he hw hm even)
    hr full es perm legal odd

end Slice.MachineIncidence
