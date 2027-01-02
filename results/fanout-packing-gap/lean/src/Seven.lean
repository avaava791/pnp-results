module
public import SevenCert
@[expose] public section
namespace Seven
open Upper

/-- For a negative total, increase the entry just after the last tight
    proper prefix. This removes any lower bound on the individual entries. -/
theorem ascend (n : Nat) (a b c d e f g : Int)
    (desc : a ≥ b ∧ b ≥ c ∧ c ≥ d ∧ d ≥ e ∧ e ≥ f ∧ f ≥ g)
    (caps : a ≤ 5 ∧ a+b ≤ 9 ∧ a+b+c ≤ 11 ∧ a+b+c+d ≤ 11 ∧ a+b+c+d+e ≤ 9 ∧
      a+b+c+d+e+f ≤ 5 ∧ a+b+c+d+e+f+g ≤ 0)
    (sum : a+b+c+d+e+f+g = -(n : Int)) : Covered a b c d e f g := by
  induction n generalizing a b c d e f g with
  | zero => exact zero _ _ _ _ _ _ _ desc caps (by omega)
  | succ n ih =>
    by_cases hf : a+b+c+d+e+f = 5
    · exact down (ih a b c d e f (g+1) (by omega) (by omega) (by omega)) (by omega)
    by_cases he : a+b+c+d+e = 9
    · exact down (ih a b c d e (f+1) g (by omega) (by omega) (by omega)) (by omega)
    by_cases hd : a+b+c+d = 11
    · exact down (ih a b c d (e+1) f g (by omega) (by omega) (by omega)) (by omega)
    by_cases hc : a+b+c = 11
    · exact down (ih a b c (d+1) e f g (by omega) (by omega) (by omega)) (by omega)
    by_cases hb : a+b = 9
    · exact down (ih a b (c+1) d e f g (by omega) (by omega) (by omega)) (by omega)
    by_cases ha : a = 5
    · exact down (ih a (b+1) c d e f g (by omega) (by omega) (by omega)) (by omega)
    exact down (ih (a+1) b c d e f g (by omega) (by omega) (by omega)) (by omega)

theorem complete (v : Fin 7 → Int)
    (desc : v 0 ≥ v 1 ∧ v 1 ≥ v 2 ∧ v 2 ≥ v 3 ∧ v 3 ≥ v 4 ∧ v 4 ≥ v 5 ∧ v 5 ≥ v 6)
    (caps : v 0 ≤ 5 ∧ v 0+v 1 ≤ 9 ∧ v 0+v 1+v 2 ≤ 11 ∧ v 0+v 1+v 2+v 3 ≤ 11 ∧
       v 0+v 1+v 2+v 3+v 4 ≤ 9 ∧ v 0+v 1+v 2+v 3+v 4+v 5 ≤ 5 ∧
       v 0+v 1+v 2+v 3+v 4+v 5+v 6 ≤ 0) :
    (∃ s t, Rank.Fits v s t) ∨ Bad v := by
  have res := ascend (-(v 0+v 1+v 2+v 3+v 4+v 5+v 6)).toNat
    _ _ _ _ _ _ _ desc caps (by omega)
  have solved := res _ _ _ _ _ _ _ desc (by omega)
  have e : row (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) = v := by
    funext i
    have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  rwa [e] at solved

/-- The actual penultimate input used by the DAG upper-bound argument. -/
theorem penultimate {m x : Nat} (d : Fin 7 → Nat)
    (run : Run 7 (m+1) (List.ofFn d)) (budget : (m+1)*12 ≤ x*7) :
    (∃ s t, Rank.Fits (fun i => (d i : Int) - x) s t) ∨
      Bad (fun i => (d i : Int) - x) := by
  obtain ⟨len,ord,est⟩ := invariant run
  have a := strict_prefix run 1 (by decide) (by decide)
  have b := strict_prefix run 2 (by decide) (by decide)
  have c := strict_prefix run 3 (by decide) (by decide)
  have d' := strict_prefix run 4 (by decide) (by decide)
  have e := strict_prefix run 5 (by decide) (by decide)
  have f := strict_prefix run 6 (by decide) (by decide)
  have g := est 7 len.ge
  have li : List.ofFn d = [d 0,d 1,d 2,d 3,d 4,d 5,d 6] := by
    simp only [List.ofFn_succ,List.ofFn_zero]
    rfl
  simp only [li,Desc,List.pairwise_cons,List.mem_cons,List.not_mem_nil,
    or_false,forall_eq_or_imp,forall_eq] at ord
  simp only [li,cap,H,List.take_succ_cons,List.take_zero,List.sum_cons,
    List.sum_nil,Nat.add_zero] at a b c d' e f g
  exact complete _ (by omega) (by omega)

#print axioms ascend
#print axioms complete
#print axioms penultimate
end Seven
