/-
  A shortest right inverse for the two-bit SAT decoder.
  The input may be odd in length, have leading zero digits in a literal,
  or end in an unfinished literal or clause. No well-formedness premise.
  Theorems concern bit lengths and decoding. No running-time claim.
-/
import BDHEncoding

namespace PNPProvability.Recoding

/-- The written portion of a decoder state, measured in two-bit tokens. -/
def weight (s : DState) : ℕ :=
  (Nat.digits 2 s.1).length + (s.2.1.flatMap litTokens).length + (cnfTokens s.2.2).length

private lemma digit_step (a d : ℕ) (hd : d < 2) :
    (Nat.digits 2 (2 * a + d)).length ≤ (Nat.digits 2 a).length + 1 := by
  by_cases h : 2 * a + d = 0
  · rw [h, Nat.digits_zero, List.length_nil]
    omega
  · rw [Nat.add_comm, Nat.digits_add 2 (by decide) d a hd (by omega), List.length_cons]

/-- One token pays for at most one additional token of written data. -/
lemma weight_step (s : DState) (t : ℕ) : weight (dstep s t) ≤ weight s + 1 := by
  rcases s with ⟨a, C, cs⟩
  rcases t with _ | _ | _ | t
  · have h := digit_step a 0 (by decide)
    simp only [Nat.add_zero] at h
    simp [weight, dstep]
    omega
  · have h := digit_step a 1 (by decide)
    simp [weight, dstep, -Nat.digits_of_two_le_of_pos]
    omega
  · simp [weight, dstep, litTokens]
    omega
  · simp [weight, dstep, cnfTokens, clauseTokens]
    omega

lemma weight_fold (ts : List ℕ) (s : DState) :
    weight (ts.foldl dstep s) ≤ weight s + ts.length := by
  induction ts generalizing s with
  | nil => simp
  | cons t ts ih =>
    rw [List.foldl_cons, List.length_cons]
    have h := weight_step s t
    have hf := ih (dstep s t)
    omega

/-- The decoder cannot manufacture any extra written tokens. -/
theorem written_le_tokens (ts : List ℕ) :
    (cnfTokens (cnfOfTokens ts)).length ≤ ts.length := by
  have h := weight_fold ts (0, [], [])
  have hz : weight (0, [], []) = 0 := rfl
  rw [hz, Nat.zero_add] at h
  exact (Nat.le_add_left _ _).trans h

theorem written_le_half (N : ℕ) :
    (cnfTokens (cnf2 N)).length ≤ Nat.size N / 2 := by
  have h := written_le_tokens (tokens N)
  rwa [show (tokens N).length = Nat.size N / 2 by simp [tokens]] at h

/-- The original encoder preserves SAT and cannot lengthen a raw input. -/
theorem reencode_le (N : ℕ) :
    Nat.size (encode2 (cnf2 N)) ≤ Nat.size N := by
  rw [size_encode2]
  have h := written_le_half N
  omega

/-- Cancel the two changes of order in the upstream round-trip theorem. -/
def section2 (x : CNF) : ℕ := encode2 ((x.map List.reverse).reverse)

@[simp] theorem decode_section2 (x : CNF) : cnf2 (section2 x) = x := by
  simp [section2, cnf2_encode2, List.map_reverse, List.map_map]

theorem section2_rightInverse : Function.RightInverse section2 cnf2 := decode_section2

theorem size_section2 (x : CNF) :
    Nat.size (section2 x) = 2 * (cnfTokens x).length := by
  simp [section2, size_encode2, length_cnfTokens, List.map_reverse, List.map_map,
    Function.comp_def, List.sum_reverse]

/-- An exact right inverse of minimum bit length in each fibre of cnf2. -/
theorem section2_shortest {x : CNF} {N : ℕ} (h : cnf2 N = x) :
    Nat.size (section2 x) ≤ Nat.size N := by
  rw [← h, size_section2, ← size_encode2]
  exact reencode_le N

def normalize (N : ℕ) : ℕ := section2 (cnf2 N)

theorem normalize_spec (N : ℕ) :
    cnf2 (normalize N) = cnf2 N ∧ normalize (normalize N) = normalize N ∧
    Nat.size (normalize N) ≤ 2 * (Nat.size N / 2) ∧
    2 * (Nat.size N / 2) ≤ Nat.size N := by
  refine ⟨decode_section2 _, ?_, ?_, by omega⟩
  · simp [normalize]
  · rw [normalize, size_section2]
    exact Nat.mul_le_mul_left 2 (written_le_half N)

#print axioms written_le_tokens
#print axioms written_le_half
#print axioms reencode_le
#print axioms decode_section2
#print axioms section2_rightInverse
#print axioms size_section2
#print axioms section2_shortest
#print axioms normalize_spec

end PNPProvability.Recoding
