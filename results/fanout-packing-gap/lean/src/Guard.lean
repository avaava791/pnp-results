module
public import Complete
@[expose] public section
namespace Lower
open LocalTree Tree Enumeration

def weight (k : Nat) (v : Reading) :=
  ∑ i : Fin k, if v i.val then 1 else (0 : Nat)

theorem weight_step (k : Nat) (v : Reading) :
    weight (k+1) v = weight k v + (if v k then 1 else 0) := by
  have as_range (m : Nat) : weight m v = ∑ j ∈ Finset.range m, if v j then 1 else (0 : Nat) := by
    unfold weight
    apply Finset.sum_bij (fun i _ => i.val)
    · intro i _; exact Finset.mem_range.mpr i.isLt
    · intro i _ j _ e; exact Fin.ext e
    · intro j hj; exact ⟨⟨j,Finset.mem_range.mp hj⟩,Finset.mem_univ _,rfl⟩
    · intro i _; rfl
  rw [as_range,as_range,Finset.sum_range_succ]

theorem weight_bound (k : Nat) (v : Reading) : weight k v ≤ k := by
  induction k with
  | zero => simp [weight]
  | succ k ih =>
    rw [weight_step]
    split <;> omega

/-- Positive parameters represented by their predecessors. The last tap
    can contribute exactly one success to the count. -/
def guardCore : Nat → Nat → Tree
  | 0, _ => .tap 0
  | n+1, e =>
    if e = 0 then .either (.tap (n+1)) (guardCore n e)
    else if e ≤ n then .either (.both (.tap (n+1)) (guardCore n (e-1))) (guardCore n e)
    else .both (.tap (n+1)) (guardCore n (e-1))

def guard (k d : Nat) : Tree := guardCore (k-1) (d-1)

theorem guard_core_ok {k n : Nat} (lt : n < k) (e : Nat) :
    ∃ x : Sig (k+1) 0 0, Enc Fin.val (Fin.last k) (guardCore n e) x := by
  induction n generalizing e with
  | zero =>
    let j : Fin (k+1) := ⟨0,by omega⟩
    exact ⟨_,.tap j (show 0 < k from lt)⟩
  | succ n ih =>
    let j : Fin (k+1) := ⟨n+1,by omega⟩
    have tapOk : Enc Fin.val (Fin.last k) (.tap (n+1))
        (wire j : Sig (k+1) 0 0) := .tap j (show n+1 < k from lt)
    obtain ⟨x,hx⟩ := ih (by omega) e
    obtain ⟨y,hy⟩ := ih (by omega) (e-1)
    rw [guardCore]
    split
    · exact ⟨_,.step false tapOk hx⟩
    split
    · exact ⟨_,.step false (.step true tapOk hy) hx⟩
    · exact ⟨_,.step true tapOk hy⟩

theorem guard_ok {k d : Nat} (pos : 0 < d) (le : d ≤ k) :
    ∃ x : Sig (k+1) 0 0, Enc Fin.val (Fin.last k) (guard k d) x :=
  guard_core_ok (by omega) (d-1)

theorem guard_core_iff {n e : Nat} (le : e ≤ n) (v : Reading) :
    ∀ x : (guardCore n e).Input, (guardCore n e).holds v x ↔ e+1 ≤ weight (n+1) v := by
  induction n generalizing e with
  | zero =>
    have hz : e = 0 := by omega
    subst e
    rw [guardCore,weight_step]
    intro x
    simp only [holds]
    have h := weight_bound 0 v
    cases v 0 <;> simp; omega
  | succ n ih =>
    rw [guardCore,weight_step]
    by_cases z : e = 0
    · rw [ite_eq_left z]
      intro x
      rw [holds,holds,ih (show e ≤ n by omega)]
      cases v (n+1) <;> simp; omega
    · rw [ite_eq_right z]
      by_cases h : e ≤ n
      · rw [ite_eq_left h]
        intro x
        rw [holds,holds,holds,ih (show e-1 ≤ n by omega),ih h]
        cases v (n+1) <;> simp; omega
      · rw [ite_eq_right h]
        intro x
        rw [holds,holds,ih (show e-1 ≤ n by omega)]
        have := weight_bound (n+1) v
        cases v (n+1) <;> simp <;> omega

theorem guard_iff {k d : Nat} (pos : 0 < d) (le : d ≤ k) (v : Reading)
    (x : (guard k d).Input) : (guard k d).holds v x ↔ d ≤ weight k v := by
  have h := guard_core_iff (show d-1 ≤ k-1 by omega) v x
  rw [Nat.sub_add_cancel (show 1 ≤ d by omega),
      Nat.sub_add_cancel (show 1 ≤ k by omega)] at h
  exact h

#print axioms weight_step
#print axioms weight_bound
#print axioms guard_ok
#print axioms guard_iff
end Lower
