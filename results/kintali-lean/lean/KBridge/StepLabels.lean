import NC1Level

/-!
# The inductive step of Proposition 7.1: concrete labels and teams

Fortnow's `NC1.Level` proves the ingredients of the inductive step for labels given abstractly
as "the polynomial in `Y` of a coordinate at `X = c`, `Z = β`". Here the labels are concrete:
a row label coordinate is a polynomial in `X, Y, Z` with individual degrees below `d, R, R`,
stored as its coefficient array; a player label is `(c, f)` with `f` a `κ`-tuple of polynomials
in `Y, Z` with degrees below `R` (lines 948-962 of `nexp-nc1-direct-proof.tex`).
-/

noncomputable section
namespace KBridge.Step
open Finset Polynomial NC1 NC1.Level

variable {K : Type} [Field K]

/-- `∑_{k<R} v_k Y^k`. -/
def pY {R : ℕ} (v : Fin R → K) : K[X] := ∑ k : Fin R, C (v k) * X ^ (k : ℕ)

theorem coeff_pY {R : ℕ} (v : Fin R → K) (k : Fin R) : (pY v).coeff k = v k := by
  unfold pY
  rw [finset_sum_coeff, Finset.sum_eq_single k]
  · simp
  · intro k' _ hk'
    rw [coeff_C_mul, coeff_X_pow, if_neg (fun h => hk' (Fin.ext h.symm)), mul_zero]
  · simp

theorem natDegree_pY_lt {R : ℕ} (hR : 0 < R) (v : Fin R → K) : (pY v).natDegree < R := by
  unfold pY
  refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ fun k _ => ?_) (Nat.sub_lt hR one_pos)
  refine (natDegree_C_mul_X_pow_le _ _).trans ?_
  have := k.2; omega

theorem pY_sub {R : ℕ} (v w : Fin R → K) : pY v - pY w = pY (v - w) := by
  simp only [pY, ← Finset.sum_sub_distrib, Pi.sub_apply, C_sub, sub_mul]

theorem pY_add {R : ℕ} (v w : Fin R → K) : pY v + pY w = pY (v + w) := by
  simp only [pY, ← Finset.sum_add_distrib, Pi.add_apply, C_add, add_mul]

theorem pY_eq_zero {R : ℕ} {v : Fin R → K} : pY v = 0 ↔ v = 0 := by
  constructor
  · intro h; funext k; rw [← coeff_pY v k, h, coeff_zero, Pi.zero_apply]
  · rintro rfl; simp [pY]

theorem eval_pY {R : ℕ} (v : Fin R → K) (b : K) : (pY v).eval b = ∑ k, v k * b ^ (k : ℕ) := by
  simp [pY, eval_finset_sum]

/-- The array of `Y - b`. -/
def linY {R : ℕ} (b : K) : Fin R → K :=
  fun k => (if (k : ℕ) = 1 then 1 else 0) - (if (k : ℕ) = 0 then b else 0)

theorem pY_linY {R : ℕ} (hR : 2 ≤ R) (b : K) : pY (linY (R := R) b) = X - C b := by
  apply Polynomial.ext
  intro k
  by_cases hk : k < R
  · rw [show k = ((⟨k, hk⟩ : Fin R) : ℕ) from rfl, coeff_pY]
    simp only [linY, coeff_sub, coeff_X, coeff_C]
    rcases k with _ | _ | k <;> simp
  · have h1 : (pY (linY (R := R) b)).coeff k = 0 :=
      coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (natDegree_pY_lt (by omega) _) (by omega))
    rw [h1]
    simp only [coeff_sub, coeff_X, coeff_C]
    rw [if_neg (by omega), if_neg (by omega)]; simp

/-! ## Labels -/

/-- A row label coordinate: degrees below `d, R, R` in `X, Y, Z`. -/
abbrev C3 (K : Type) (d R : ℕ) := Fin d → Fin R → Fin R → K
/-- A player label coordinate: degrees below `R, R` in `Y, Z`. -/
abbrev C2 (K : Type) (R : ℕ) := Fin R → Fin R → K

variable {d R : ℕ}

/-- `s(c, Y, β)`. -/
def sS (s : C3 K d R) (c β : K) : K[X] :=
  pY fun k => ∑ i, ∑ l, s i k l * c ^ (i : ℕ) * β ^ (l : ℕ)

/-- `f(Y, β)`. -/
def fS (f : C2 K R) (β : K) : K[X] := pY fun k => ∑ l, f k l * β ^ (l : ℕ)

/-- `s(X, b, Z)`, a polynomial in `X, Z`. -/
def proj (s : C3 K d R) (b : K) : Fin d → Fin R → K := fun i l => ∑ k, s i k l * b ^ (k : ℕ)

/-- `s(X, Y, β)`, a polynomial in `X, Y`. -/
def projZ (s : C3 K d R) (β : K) : Fin d → Fin R → K := fun i k => ∑ l, s i k l * β ^ (l : ℕ)

/-- `w(c, Y)` for `w` a polynomial in `X, Y`. -/
def pYX (w : Fin d → Fin R → K) (c : K) : K[X] := pY fun k => ∑ i, w i k * c ^ (i : ℕ)

theorem sS_eq_pYX (s : C3 K d R) (c β : K) : sS s c β = pYX (projZ s β) c := by
  unfold sS pYX projZ
  congr 1; funext k
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem eval_sS (s : C3 K d R) (c β b : K) :
    (sS s c β).eval b = ∑ i, ∑ l, proj s b i l * c ^ (i : ℕ) * β ^ (l : ℕ) := by
  rw [sS, eval_pY]
  simp only [proj, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring

/-- The key condition makes the specialized polynomials agree at `Y = b`. -/
theorem eval_sS_eq {s s' : C3 K d R} {b : K} (h : proj s b = proj s' b) (c β : K) :
    (sS s c β).eval b = (sS s' c β).eval b := by
  rw [eval_sS, eval_sS, h]

/-- A player label for the target `s` at `X = c`, corrected by `Y - b` or by nothing:
`f(Y, Z) = s(c, Y, Z) (+ Y - b)`. -/
def corr (hR : 2 ≤ R) (s : C3 K d R) (c : K) (a : Option K) : C2 K R := fun k l =>
  (∑ i, s i k l * c ^ (i : ℕ)) +
    (match a with
     | none => 0
     | some b => if (l : ℕ) = 0 then linY (R := R) b k else 0)

theorem fS_corr (hR : 2 ≤ R) (s : C3 K d R) (c : K) (a : Option K) (β : K) :
    fS (corr hR s c a) β = sS s c β + (match a with | none => 0 | some b => X - C b) := by
  have hR0 : 0 < R := by omega
  unfold fS sS corr
  cases a with
  | none =>
    simp only [add_zero]
    congr 1; funext k
    rw [Finset.sum_comm]; simp only [Finset.sum_mul]
  | some b =>
    dsimp only
    rw [← pY_linY hR b, pY_add]
    congr 1; funext k
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]; simp only [Finset.sum_mul]
    · rw [Finset.sum_eq_single (⟨0, hR0⟩ : Fin R)]
      · simp
      · intro l _ hl; rw [if_neg (fun h => hl (Fin.ext h)), zero_mul]
      · simp

/-! ## Players and the teams `U_b(S, s)` -/

/-- Players: one for every `(c, f)`. -/
abbrev PL (K : Type) (κ R : ℕ) := K × (Fin κ → C2 K R)

variable {κ : ℕ}

/-- The team `U_b(S, s)`. -/
def U [Fintype K] [DecidableEq K] (Z : Finset K) (A : Finset (Fin κ)) (s : Fin κ → C3 K d R)
    (b : K) : Finset (PL K κ R) := by
  classical
  exact univ.filter fun p => Slots.Member Z (fun j : {j // j ∈ A} => sS (s j.1)) b p.1
    (fun j => fS (p.2 j.1))

theorem mem_U [Fintype K] [DecidableEq K] {Z : Finset K} {A : Finset (Fin κ)}
    {s : Fin κ → C3 K d R} {b : K} {p : PL K κ R} :
    p ∈ U Z A s b ↔ Slots.Member Z (fun j : {j // j ∈ A} => sS (s j.1)) b p.1
      (fun j => fS (p.2 j.1)) := by
  classical
  unfold U; simp

/-- **Every team is nonempty** (line 970). -/
theorem U_nonempty [Fintype K] [DecidableEq K] (hR : 2 ≤ R) {Z : Finset K} (hZ : Z.Nonempty)
    {A : Finset (Fin κ)} (hA : A.Nonempty) (s : Fin κ → C3 K d R) (b : K) :
    (U Z A s b).Nonempty := by
  classical
  obtain ⟨j₀, hj₀⟩ := hA
  refine ⟨(0, fun j => corr hR (s j) 0 (if j = j₀ then some b else none)), ?_⟩
  rw [mem_U]
  have h := Slots.nonempty Z hZ (fun j : {j // j ∈ A} => sS (s j.1)) b 0 ⟨j₀, hj₀⟩
  have hf : (fun j : {j // j ∈ A} =>
      fS (corr hR (s j.1) 0 (if j.1 = j₀ then some b else none))) =
      (fun (i : {j // j ∈ A}) β => sS (s i.1) 0 β + if i = ⟨j₀, hj₀⟩ then X - C b else 0) := by
    funext j β
    rw [fS_corr]
    by_cases hj : j.1 = j₀
    · have : j = ⟨j₀, hj₀⟩ := Subtype.ext hj
      simp [hj, this]
    · have : j ≠ ⟨j₀, hj₀⟩ := fun h => hj (congrArg Subtype.val h)
      simp [hj, this]
  show Slots.Member Z _ b 0 (fun j : {j // j ∈ A} =>
    fS (corr hR (s j.1) 0 (if j.1 = j₀ then some b else none)))
  rw [hf]; exact h

/-- **Each variable is missed by at most `Δ J (R - 1)` teams** (line 978). -/
theorem U_missed [Fintype K] [DecidableEq K] {n : ℕ} (hR : 2 ≤ R)
    (view : PL K κ R → Finset (Fin n)) (Z : Finset K) (A : Finset (Fin κ))
    (s : Fin κ → C3 K d R) (Δ : ℕ)
    (miss : ∀ j, (univ.filter fun p => j ∉ view p).card ≤ Δ) (j : Fin n) :
    (univ.filter fun b => j ∉ teamView view (U Z A s b)).card ≤ Δ * (Z.card * (R - 1)) := by
  classical
  refine slotTeams_missed view (fun p => p.1) (fun p (i : {j // j ∈ A}) β => fS (p.2 i.1) β) Z
    (fun i c β => sS (s i.1) c β) R Δ (fun p i β => ?_) miss (U Z A s) (fun b p => mem_U) j
  unfold fS sS
  rw [pY_sub]
  exact natDegree_pY_lt (by omega) _

/-- **A single player sees each product** (line 1012), for concrete labels: for disjoint
nonempty slots `S ∈ M`, roots `b S` and shares `σ S` seen by the teams `U_{b S}(S, ζ'|_S)`,
some player sees their product. -/
theorem seen_product [Fintype K] [DecidableEq K] {n : ℕ} (hR : 2 ≤ R)
    (view : PL K κ R → Finset (Fin n)) (Z : Finset K) (hZ : Z.Nonempty)
    (M : Finset (Finset (Fin κ))) (disj : ∀ S ∈ M, ∀ S' ∈ M, S ≠ S' → Disjoint S S')
    (ne : ∀ S ∈ M, S.Nonempty) (ζ' : Fin κ → C3 K d R) (b : Finset (Fin κ) → K)
    (s : Finset (Fin κ) → Fin κ → C3 K d R) (hs : ∀ S ∈ M, ∀ j ∈ S, s S j = ζ' j)
    (Ψ : List (Fn n)) (σ : Finset (Fin κ) → Fn n)
    (hσ : ∀ S ∈ M, Sees (teamView view (U Z S (s S) (b S))) Ψ (σ S)) :
    ∃ p, Sees (view p) Ψ (fun z => ∏ S ∈ M, σ S z) := by
  classical
  refine product_seen view (fun p => p.1) (fun p j β => fS (p.2 j) β) Z hZ
    (Set.range fun F : Fin κ → C2 K R => fun j β => fS (F j) β) ?_ M disj ne
    (fun j c β => sS (ζ' j) c β) b 0 ?_ (fun S => U Z S (s S) (b S)) ?_ Ψ σ hσ
  · rintro c₀ f₀ ⟨F, rfl⟩
    exact ⟨(c₀, F), rfl, rfl⟩
  · intro add hadd
    let a : Fin κ → Option K := fun j =>
      if h : ∃ b₀, add j = X - C b₀ then some h.choose else none
    refine ⟨fun j => corr hR (ζ' j) 0 (a j), ?_⟩
    funext j β
    show fS (corr hR (ζ' j) 0 (a j)) β = sS (ζ' j) 0 β + add j
    rw [fS_corr]
    by_cases h : ∃ b₀, add j = X - C b₀
    · simp only [a, dif_pos h]
      exact congrArg _ h.choose_spec.symm
    · simp only [a, dif_neg h]
      rw [(hadd j).resolve_right h, add_zero]
  · intro S hS p hp
    rw [mem_U]
    have e : (fun j : {j // j ∈ S} => sS (s S j.1)) = fun j => sS (ζ' j.1) := by
      funext j; rw [hs S hS j.1 j.2]
    rw [e]
    exact hp

end KBridge.Step
