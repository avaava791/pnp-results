import M4bT3poly.Shim
import CslibFrontier.Computability.Circuit.Simulation
import CslibFrontier.Computability.Circuit.Monotone.Basic
import CslibFrontier.Computability.Circuit.Boolean.MarkovFischer

/-!
# Building circuits while counting size and NOT gates

`Realizes s k f`: the function `f : BitString n → BitString m` is computed by a De Morgan circuit
(`Cslib.Circuits.Circuit Boolean.signature n m`) with at most `s` gates, of which at most `k` are
NOT gates. Size is `Circuit.size` (all gates, including constants, NOT gates and unused gates),
and the NOT count is `Program.cost Boolean.notCost`, exactly as in the main statements.

For circuit composition (`Circuit.comp`, `Circuit.append`, `Circuit.pi`, `Circuit.wiring`,
`Circuit.oneGate`, `Circuit.mapOp`) size and NOT count add up, by lemmas of CSLib and
CSLib Frontier; these become building rules for the predicate.
-/

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.MarkovFischer
  Cslib.BitString

namespace M4bT3poly

/-- `f` is computed by a De Morgan circuit with at most `s` gates and at most `k` NOT gates. -/
def Realizes {n m : ℕ} (s k : ℕ) (f : BitString n → BitString m) : Prop :=
  ∃ c : Circuit Boolean.signature n m, c.size ≤ s ∧ c.program.cost Boolean.notCost ≤ k ∧
    ∀ x, c.eval Boolean.interpretation x = f x

namespace Realizes

variable {n m p : ℕ} {s s' k k' : ℕ}

theorem mono {f : BitString n → BitString m} (h : Realizes s k f) (hs : s ≤ s') (hk : k ≤ k') :
    Realizes s' k' f := by
  obtain ⟨c, h1, h2, h3⟩ := h
  exact ⟨c, h1.trans hs, h2.trans hk, h3⟩

theorem congr {f g : BitString n → BitString m} (h : Realizes s k f) (e : ∀ x, f x = g x) :
    Realizes s k g := by
  obtain ⟨c, h1, h2, h3⟩ := h
  exact ⟨c, h1, h2, fun x => (h3 x).trans (e x)⟩

/-- Sequential composition: sizes and NOT counts add. -/
theorem comp {f : BitString n → BitString m} {g : BitString m → BitString p}
    (hf : Realizes s k f) (hg : Realizes s' k' g) :
    Realizes (s + s') (k + k') (fun x => g (f x)) := by
  obtain ⟨c, c1, c2, c3⟩ := hf
  obtain ⟨d, d1, d2, d3⟩ := hg
  refine ⟨d.comp c, ?_, ?_, ?_⟩
  · rw [Circuit.size_comp]; omega
  · rw [Circuit.cost_program_comp]; omega
  · intro x; rw [Circuit.eval_comp, c3, d3]

/-- Parallel composition on the same input: the outputs of `f` followed by those of `g`. -/
theorem append {f : BitString n → BitString m} {g : BitString n → BitString p}
    (hf : Realizes s k f) (hg : Realizes s' k' g) :
    Realizes (s + s') (k + k') (fun x => Fin.append (f x) (g x)) := by
  obtain ⟨c, c1, c2, c3⟩ := hf
  obtain ⟨d, d1, d2, d3⟩ := hg
  refine ⟨c.append d, ?_, ?_, ?_⟩
  · rw [Circuit.size_append]; omega
  · rw [Circuit.cost_program_append]; omega
  · intro x; rw [Circuit.eval_append, c3, d3]

/-- Put `m` single-output circuits side by side. -/
theorem pi {m : ℕ} {s k : Fin m → ℕ} {f : Fin m → BitString n → Bool}
    (h : ∀ j, Realizes (s j) (k j) (fun x (_ : Fin 1) => f j x)) :
    Realizes (∑ j, s j) (∑ j, k j) (fun x j => f j x) := by
  choose c c1 c2 c3 using h
  refine ⟨Circuit.pi c, ?_, ?_, ?_⟩
  · rw [Circuit.size_pi]; exact Finset.sum_le_sum fun j _ => c1 j
  · rw [Circuit.cost_program_pi]; exact Finset.sum_le_sum fun j _ => c2 j
  · intro x; rw [Circuit.eval_pi]; funext j; exact congrFun (c3 j x) 0

/-- Rewiring (no gates). -/
theorem wiring (sel : Fin m → Fin n) : Realizes 0 0 (fun (x : BitString n) j => x (sel j)) :=
  ⟨Circuit.wiring _ sel, le_rfl, le_rfl, fun _ => rfl⟩

/-- Input rewiring: apply `f` to the coordinates of `x` selected by `e`. -/
theorem mapIn {n' : ℕ} {f : BitString n → BitString m} (hf : Realizes s k f) (e : Fin n → Fin n') :
    Realizes s k (fun x : BitString n' => f (fun i => x (e i))) := by
  simpa using (wiring e).comp hf

/-- A constant (one gate). -/
theorem const (b : Bool) : Realizes 1 0 (fun (_ : BitString n) (_ : Fin 1) => b) := by
  refine ⟨Circuit.oneGate (σ := Boolean.signature) (.const b) Fin.elim0, by simp, ?_, ?_⟩
  · rw [Circuit.cost_program_oneGate]; rfl
  · intro x; funext j; rw [Circuit.eval_oneGate]; rfl

/-- AND of two single-output functions (one extra gate). -/
theorem and {f g : BitString n → Bool} (hf : Realizes s k (fun x (_ : Fin 1) => f x))
    (hg : Realizes s' k' (fun x (_ : Fin 1) => g x)) :
    Realizes (s + s' + 1) (k + k') (fun x (_ : Fin 1) => f x && g x) := by
  have hgate : Realizes 1 0 (fun (y : BitString (1 + 1)) (_ : Fin 1) => y 0 && y 1) := by
    refine ⟨Circuit.oneGate (σ := Boolean.signature) .and id, by simp, ?_, ?_⟩
    · rw [Circuit.cost_program_oneGate]; rfl
    · intro y; funext j; rw [Circuit.eval_oneGate]; rfl
  have h := (hf.append hg).comp hgate
  simp only [Nat.add_zero] at h
  exact h.congr fun x => rfl

/-- OR of two single-output functions (one extra gate). -/
theorem or {f g : BitString n → Bool} (hf : Realizes s k (fun x (_ : Fin 1) => f x))
    (hg : Realizes s' k' (fun x (_ : Fin 1) => g x)) :
    Realizes (s + s' + 1) (k + k') (fun x (_ : Fin 1) => f x || g x) := by
  have hgate : Realizes 1 0 (fun (y : BitString (1 + 1)) (_ : Fin 1) => y 0 || y 1) := by
    refine ⟨Circuit.oneGate (σ := Boolean.signature) .or id, by simp, ?_, ?_⟩
    · rw [Circuit.cost_program_oneGate]; rfl
    · intro y; funext j; rw [Circuit.eval_oneGate]; rfl
  have h := (hf.append hg).comp hgate
  simp only [Nat.add_zero] at h
  exact h.congr fun x => rfl

/-- OR of a family of single-output functions (`k` OR gates and one constant are added). -/
theorem orFam : ∀ {k : ℕ} {s : Fin k → ℕ} {f : Fin k → BitString n → Bool},
    (∀ j, Realizes (s j) 0 (fun x (_ : Fin 1) => f j x)) →
    Realizes (∑ j, s j + k + 1) 0 (fun x (_ : Fin 1) => decide (∃ j, f j x = true))
  | 0, s, f, _ => by
    simpa using (const (n := n) false)
  | k + 1, s, f, h => by
    have ih := orFam (k := k) (s := fun j => s j.castSucc) (f := fun j => f j.castSucc)
      (fun j => h j.castSucc)
    have h' := ih.or (h (Fin.last k))
    refine (h'.mono ?_ le_rfl).congr ?_
    · rw [Fin.sum_univ_castSucc]; omega
    · intro x
      funext j
      simp only [Fin.exists_fin_succ', Bool.decide_or, Bool.decide_eq_true]

/-- A monotone circuit (constants, AND, OR) becomes a De Morgan circuit of the same size with no
NOT gates. -/
theorem ofMonotone (c : Circuit Monotone.signature n m) :
    Realizes c.size 0 (c.eval Monotone.interpretation) := by
  refine ⟨c.mapOp Monotone.toDeMorgan, by simp, ?_, ?_⟩
  · exact (cost_notCost_mapOp_toDeMorgan c.program).le
  · intro x; exact Circuit.eval_mapOp c x

/-- The inverter (`markovFischer_inverter`) negates all `M` inputs using exactly
`Nat.clog 2 (M + 1)` NOT gates. -/
theorem inverter (M : ℕ) :
    Realizes (windowedInverterBinaryBound M (M + 1) + Nat.clog 2 (M + 1) + 2)
      (Nat.clog 2 (M + 1)) (fun (x : BitString M) i => !x i) := by
  obtain ⟨hnot, hbin, hsz, -, hev⟩ := markovFischer_inverter M
  exact ⟨_, by omega, hnot.le, hev⟩

/-- Substituting constants (only two constant gates, independent of the number of outputs). -/
theorem subst {N' : ℕ} (ρ : Fin N' → Fin n ⊕ Bool) :
    Realizes 2 0 (fun (x : BitString n) j => (ρ j).elim x id) := by
  have h1 := (wiring (n := n) (m := n) id).append ((const (n := n) false).append (const true))
  have h2 := h1.comp (wiring (fun j => (ρ j).elim (Fin.castAdd (1 + 1))
    (fun b => Fin.natAdd n (if b then (1 : Fin (1 + 1)) else 0))))
  refine (h2.mono (by omega) (by omega)).congr ?_
  intro x
  funext j
  rcases hj : ρ j with i | b
  · simp only [Sum.elim_inl, Fin.append_left, id]
  · cases b <;> simp only [Sum.elim_inr, Fin.append_right, id] <;> rfl

end Realizes

end M4bT3poly
