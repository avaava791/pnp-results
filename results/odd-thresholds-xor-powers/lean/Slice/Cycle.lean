import Slice.Optimum

namespace Slice.Block

/-- Edge i joins vertex i to its successor modulo L. -/
def cycle_total (m : Nat → Nat) (L : Nat) := ((List.range L).map m).sum

private theorem cycle_total_succ (m : Nat → Nat) (j : Nat) :
    cycle_total m (j+1) = cycle_total m j + m j := by
  simp [cycle_total, List.range_succ]

/-- Even degrees at vertices 1 through L-1 suffice to propagate parity.
    No condition at the wraparound vertex is needed. -/
theorem cycle_odd_edges {m : Nat → Nat} {L : Nat} (_hl : 0 < L)
    (even : ∀ i, 0 < i → i < L → (m (i-1) + m i) % 2 = 0)
    (odd : cycle_total m L % 2 = 1) :
    (∀ i, i < L → m i % 2 = 1) ∧ L ≤ cycle_total m L := by
  have same (i : Nat) (hi : i < L) : m i % 2 = m 0 % 2 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have he := even (i+1) (Nat.succ_pos _) hi
      rw [Nat.add_sub_cancel] at he
      have := ih (by omega)
      omega
  have first : m 0 % 2 = 1 := by
    by_cases h : m 0 % 2 = 0
    · have all_even (j : Nat) (hj : j ≤ L) : cycle_total m j % 2 = 0 := by
        induction j with
        | zero => rfl
        | succ j ih =>
          have hm := (same j hj).trans h
          have ht := ih (by omega)
          rw [cycle_total_succ]
          omega
      have := all_even L (Nat.le_refl _)
      omega
    · omega
  have all_odd (i : Nat) (hi : i < L) := (same i hi).trans first
  refine ⟨all_odd, ?_⟩
  have lower (j : Nat) (hj : j ≤ L) : j ≤ cycle_total m j := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have hm := all_odd j hj
      have ht := ih (by omega)
      rw [cycle_total_succ]
      omega
  exact lower L (Nat.le_refl _)

/-- Fully projected blocks contribute in pairs. At odd total length the
    remaining edge blocks must cover the entire cycle. -/
theorem cycle_block_lower {m : Nat → Nat} {L n pairs : Nat} (hl : 0 < L)
    (even : ∀ i, 0 < i → i < L → (m (i-1) + m i) % 2 = 0)
    (count : n = cycle_total m L + 2 * pairs) (odd : n % 2 = 1) :
    L ≤ n := by
  have he : cycle_total m L % 2 = 1 := by omega
  have := (cycle_odd_edges hl even he).2
  omega

end Slice.Block
