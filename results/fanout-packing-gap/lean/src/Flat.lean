module
public import Full
@[expose] public section
namespace Sharp

/-- When every entry is at least the target, a matching upper bound on the
    total leaves no room for any entry strictly above it. -/
theorem uniform_cost (xs : List Nat) (b : Nat) (lo : ∀ a ∈ xs, b ≤ a) :
    xs.length * b ≤ xs.sum ∧
      (xs.sum ≤ xs.length * b → ∀ a ∈ xs, a = b) := by
  induction xs with
  | nil => simp
  | cons a tail ih =>
    have ha := lo a (by simp)
    obtain ⟨ht,eq⟩ := ih (fun x hx => lo x (List.mem_cons_of_mem _ hx))
    rw [List.length_cons,Nat.succ_mul,List.sum_cons]
    refine ⟨by omega,?_⟩
    intro bound x hx
    rcases List.mem_cons.mp hx with rfl|mem
    · omega
    · exact eq (by omega) x mem

/-- Extract the integral total-cost bound at the full prefix. -/
theorem total_cost {p t b : Nat} (d : Fin p → Nat) (hp : 0 < p)
    (eq : t*Upper.H p = p*b) (run : Upper.Run p t (List.ofFn d)) :
    (List.ofFn d).sum ≤ (List.ofFn d).length * b := by
  obtain ⟨len,_,budget⟩ := Upper.invariant run
  have h := budget _ (le_refl _)
  rw [List.take_length,len,Upper.cap,eq,Nat.mul_comm (p*p+p*b) p] at h
  have h' := Nat.le_of_mul_le_mul_left h hp
  rw [len]
  omega

/-- At every proper position the exact average improves the integer bound.
    Equality in the older bound can therefore occur only for a flat list. -/
theorem dichotomy {p m b : Nat} (d : Fin p → Nat) (hp : 0 < p)
    (eq : (m+1)*Upper.H p = p*b) (run : Upper.Run p (m+1) (List.ofFn d)) :
    (∀ i, d i + i.val ≤ p-2+b) ∨ (∀ i, d i = b) := by
  by_cases good : ∀ i, d i + i.val ≤ p-2+b
  · exact Or.inl good
  right
  obtain ⟨i,hi⟩ := not_forall.mp good
  have last : i.val + 1 = p := by
    by_contra hn
    have proper : i.val + 1 < p := by omega
    have strict := Upper.strict_position run i.val (by simp) proper
    rw [List.getElem_ofFn,Upper.cap,eq,← Nat.mul_add] at strict
    have h : d i + (i.val+1) < p+b := Nat.lt_of_mul_lt_mul_left strict
    omega
  have lo : ∀ a ∈ List.ofFn d, b ≤ a := by
    intro a ha
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
    have hbi : b ≤ d i := by omega
    by_cases e : j = i
    · exact e.symm ▸ hbi
    have lt : j.val < i.val := by omega
    have sorted := (Upper.invariant run).2.1
    have hj := List.pairwise_iff_getElem.mp sorted j.val i.val (by simp) (by simp) lt
    rw [List.getElem_ofFn,List.getElem_ofFn] at hj
    exact hbi.trans hj
  intro j
  exact (uniform_cost _ b lo).2 (total_cost d hp eq run) _ (List.mem_ofFn.mpr ⟨j,rfl⟩)

end Sharp
#print axioms Sharp.uniform_cost
#print axioms Sharp.total_cost
#print axioms Sharp.dichotomy
