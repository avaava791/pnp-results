import Kintali.Frob
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Lemma 2.1, "A determinant step"

Polynomial-valued functions are polynomials `RY := MvPolynomial σ (Free I J O → Bit)`.
`GoodP B d p` says every coefficient of `p` is good at `d`.  `LinP B p` says every
coefficient of `p` is visible and of degree at most one in `y` (the paper: "linear in `y`").

`det_step` is the paper's determinant step: if `u_a v_{a'} + [a = a'] µ` and `u₀ v_{a'}` are
good at `d` for `1 ≤ a, a' ≤ 2N - 1` and every `u₀` in a family `𝒰` (the `j`-sections of
`Y₀`) that has every `y`-bit as a coefficient and individual degrees below `N`, then `µ` is
good at `2Nd + 1`.  Here `N = 2^t`, and the indices `1, …, 2N-1` are `Fin n` with
`n + 1 = 2N`.
-/

noncomputable section
namespace Kintali
open Finset

variable {I J O σ : Type}

/-- Polynomial-valued functions on the free space. -/
abbrev RY (I J O σ : Type) := MvPolynomial σ (Free I J O → Bit)

/-- Every coefficient is good at `d`. -/
def GoodP (B : (I → Bit) → (J → Bit) → O → Bit) (d : ℕ) (p : RY I J O σ) : Prop :=
  ∀ m, Good B d (p.coeff m)

/-- Every coefficient is visible and of `y`-degree at most one. -/
def LinP (B : (I → Bit) → (J → Bit) → O → Bit) (p : RY I J O σ) : Prop :=
  CW (Vis B ⊓ Low I J O 1) p

/-- The tuple whose functions are the visible ones. -/
abbrev visTuple (B : (I → Bit) → (J → Bit) → O → Bit) :
    Free I J O → (J → Bit) × (O → Bit) := fun ω => (fY ω, fW ω + B (fX ω) (fY ω))

/-- A set of `k d` elements is a union of `k` sets of `d` elements. -/
theorem exists_blocks [DecidableEq J] (d : ℕ) : ∀ (k : ℕ) (S : Finset J), S.card = k * d →
    ∃ blk : Fin k → Finset J, (∀ a, (blk a).card = d) ∧ ∀ j, j ∈ S ↔ ∃ a, j ∈ blk a := by
  intro k
  induction k with
  | zero =>
    intro S hS
    refine ⟨Fin.elim0, fun a => a.elim0, ?_⟩
    simp only [zero_mul, card_eq_zero] at hS
    subst hS; simp
  | succ k ih =>
    intro S hS
    obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq (s := S) (n := d)
      (by rw [hS]; exact Nat.le_mul_of_pos_left d (Nat.succ_pos k))
    obtain ⟨blk, hc, hu⟩ := ih (S \ T) (by rw [card_sdiff_of_subset hT, hS, hTc]; ring_nf; omega)
    refine ⟨Fin.cons T blk, fun a => ?_, fun j => ?_⟩
    · refine Fin.cases ?_ (fun a => ?_) a
      · simpa using hTc
      · simpa using hc a
    · rw [Fin.exists_fin_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, ← hu, mem_sdiff]
      constructor
      · intro hj; by_cases h : j ∈ T
        · exact Or.inl h
        · exact Or.inr ⟨hj, h⟩
      · rintro (h | ⟨h, _⟩)
        · exact hT h
        · exact h

theorem mono_blocks [DecidableEq J] {k : ℕ} (S : Finset J) (ξ : J) (blk : Fin k → Finset J)
    (hS : ∀ j, j ∈ S ↔ j = ξ ∨ ∃ a, j ∈ blk a) :
    (mono fY S : Free I J O → Bit) = (fun ω => ω.2.1 ξ) * ∏ a, mono fY (blk a) := by
  funext ω
  simp only [mono, Pi.mul_apply, Finset.prod_apply, prod_bit, Finset.prod_boole]
  have hξ : ω.2.1 ξ = 0 ∨ ω.2.1 ξ = 1 := bit01 _
  by_cases h : ∀ j ∈ S, ω.2.1 j = 1
  · have h1 : ω.2.1 ξ = 1 := h ξ ((hS ξ).mpr (Or.inl rfl))
    have h2 : ∀ a ∈ (univ : Finset (Fin k)), ∀ j ∈ blk a, ω.2.1 j = 1 :=
      fun a _ j hj => h j ((hS j).mpr (Or.inr ⟨a, hj⟩))
    rw [if_pos h, if_pos h2, h1, mul_one]
  · rw [if_neg h]
    push Not at h
    obtain ⟨j, hj, hne⟩ := h
    have hj0 : ω.2.1 j = 0 := (bit01 _).resolve_right hne
    rcases (hS j).mp hj with rfl | ⟨a, ha⟩
    · rw [hj0, zero_mul]
    · have : ¬ ∀ a ∈ (univ : Finset (Fin k)), ∀ j ∈ blk a, ω.2.1 j = 1 :=
        fun h' => hne (h' a (mem_univ _) j ha)
      rw [if_neg this, mul_zero]

variable [DecidableEq J]

section Lemmas
variable (B : (I → Bit) → (J → Bit) → O → Bit)

theorem vis_le_sup (d : ℕ) : Vis B ≤ Vis B ⊔ Low I J O d := le_sup_left
theorem low_le_sup (d : ℕ) : Low I J O d ≤ Vis B ⊔ Low I J O d := le_sup_right

theorem CWZ.prod_low {ι : Type} (s : Finset ι) (d : ℕ)
    (P : ι → Polynomial (RY I J O σ)) (h : ∀ i ∈ s, CWZ (Low I J O d) (P i)) :
    CWZ (Low I J O (s.card * d)) (∏ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty, card_empty, zero_mul]
    have : CWZ (Low I J O 0) (Polynomial.C (MvPolynomial.C 1) : Polynomial (RY I J O σ)) :=
      CWZ.C (CW.C Low.one)
    simpa using this
  | insert a s ha ih =>
    rw [prod_insert ha, card_insert_of_notMem ha]
    have := CWZ.mul (fun x hx y hy => Low.mul hx hy) (h a (mem_insert_self _ _))
      (ih fun i hi => h i (mem_insert_of_mem hi))
    have e : d + s.card * d = (s.card + 1) * d := by ring
    rwa [e] at this

end Lemmas

/-- **The determinant step of Lemma 2.1.** -/
theorem det_step (B : (I → Bit) → (J → Bit) → O → Bit) (t d n : ℕ) (hn : n + 1 = 2 * 2 ^ t)
    (𝒰 : Set (RY I J O σ))
    (hUlin : ∀ u ∈ 𝒰, LinP B u)
    (hUdeg : ∀ u ∈ 𝒰, ∀ f ∈ u.support, ∀ i, f i < 2 ^ t)
    (hUcov : ∀ j : J, ∃ u ∈ 𝒰, ∃ ν : σ →₀ ℕ, u.coeff ν = fun ω => ω.2.1 j)
    (u v : Fin n → RY I J O σ) (μ : RY I J O σ)
    (hu : ∀ a, LinP B (u a))
    (h1 : ∀ a a', GoodP B d (u a * v a' + if a = a' then μ else 0))
    (h2 : ∀ u₀ ∈ 𝒰, ∀ a', GoodP B d (u₀ * v a')) :
    GoodP B (2 * 2 ^ t * d + 1) μ := by
  classical
  intro m S hS
  -- split `S` into one bit `ξ` and `2N` blocks of `d` bits
  obtain ⟨ξ, hξ⟩ : S.Nonempty := card_pos.mp (by omega)
  obtain ⟨blk, hblk, hblkS⟩ := exists_blocks d (n + 1) (S.erase ξ)
    (by rw [card_erase_of_mem hξ, hS, hn]; omega)
  have hSdec : ∀ j, j ∈ S ↔ j = ξ ∨ ∃ a, j ∈ blk a := by
    intro j
    rw [← hblkS, mem_erase]
    constructor
    · intro hj; by_cases h : j = ξ
      · exact Or.inl h
      · exact Or.inr ⟨h, hj⟩
    · rintro (rfl | ⟨_, h⟩)
      · exact hξ
      · exact h
  obtain ⟨u₀, hu₀, ν, hν⟩ := hUcov ξ
  have hνsupp : ν ∈ u₀.support := by
    rw [MvPolynomial.mem_support_iff, hν]
    intro h0
    have := congrFun h0 ((fun _ => 0), (fun _ => 1), (fun _ => 0))
    simp at this
  have hνlt : ∀ i, ν i < 2 ^ t := hUdeg u₀ hu₀ ν hνsupp
  -- rows: `U 0 = u₀`, `U (a+1) = u a`
  set U : Fin (n + 1) → RY I J O σ := Fin.cons u₀ u with hUdef
  have hUlin' : ∀ a, LinP B (U a) := fun a =>
    Fin.cases (by simpa [hUdef] using hUlin u₀ hu₀) (fun a => by simpa [hUdef] using hu a) a
  set ma : Fin (n + 1) → Free I J O → Bit := fun a => mono fY (blk a) with hma
  have hmaV : ∀ a, ma a ∈ Vis B := fun a => Vis.mono_mem B _
  have hmaL : ∀ a, ma a ∈ Low I J O d := fun a => by
    have := Low.mono_mem (I := I) (O := O) (blk a); rwa [hblk a] at this
  -- goodness of the entries, multiplied by the block monomials
  have hg : ∀ (a : Fin (n + 1)) (a' : Fin n), CW (Vis B ⊔ Low I J O d)
      (MvPolynomial.C (ma a) * (U a * v a' + if a = a'.succ then μ else 0)) := by
    intro a a' m'
    rw [MvPolynomial.coeff_C_mul, mul_comm]
    refine Fin.cases ?_ (fun b => ?_) a
    · have := h2 u₀ hu₀ a' m' (blk 0) (hblk 0)
      simpa [hUdef, Fin.succ_ne_zero, eq_comm (a := (0 : Fin (n + 1)))] using this
    · have := h1 b a' m' (blk b.succ) (hblk b.succ)
      simpa [hUdef, Fin.succ_inj] using this
  choose qq rr hqr hqq hrr using fun a a' => CW.sup_split (hg a a')
  -- the matrix `P` (with `Z` in place of `Z + µ`)
  let MP : Matrix (Fin (n + 1)) (Fin (n + 1)) (Polynomial (RY I J O σ)) :=
    Matrix.of fun a j => Fin.cases (Polynomial.C (MvPolynomial.C (ma a) * U a))
      (fun a' => Polynomial.C (-(rr a a')) +
        if a = a'.succ then Polynomial.C (MvPolynomial.C (ma a)) * Polynomial.X else 0) j
  let φ : Polynomial (RY I J O σ) →+* Polynomial (RY I J O σ) :=
    Polynomial.compRingHom (Polynomial.X + Polynomial.C μ)
  let Un : Matrix (Fin (n + 1)) (Fin (n + 1)) (Polynomial (RY I J O σ)) :=
    Matrix.of fun i j => if i = j then 1 else
      if i = 0 then Fin.cases 0 (fun a' => Polynomial.C (v a')) j else 0
  let M := MP.map φ * Un
  -- entries of `M`
  have hM0 : ∀ a, M a 0 = Polynomial.C (MvPolynomial.C (ma a) * U a) := by
    intro a
    simp only [M, Un, MP, φ, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.map_apply,
      Matrix.of_apply, Fin.cases_zero, Fin.succ_ne_zero, if_true, if_false, mul_one, mul_zero,
      Finset.sum_const_zero, add_zero, Polynomial.coe_compRingHom_apply, Polynomial.C_comp]
  have hMs : ∀ a (a' : Fin n), M a a'.succ = Polynomial.C (qq a a') +
      if a = a'.succ then Polynomial.C (MvPolynomial.C (ma a)) * Polynomial.X else 0 := by
    intro a a'
    simp only [M, Un, MP, φ, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.map_apply,
      Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Fin.succ_ne_zero, if_true, if_false,
      Polynomial.coe_compRingHom_apply, Polynomial.C_comp, Fin.succ_inj, mul_ite, mul_one,
      mul_zero, ite_true]
    rw [if_neg (Fin.succ_ne_zero a').symm, Finset.sum_ite_eq']
    simp only [mem_univ, if_true, Polynomial.add_comp, Polynomial.C_comp]
    have hq := hqr a a'
    split_ifs with h
    · subst h
      simp only [if_true] at hq
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
      have : qq a'.succ a' = MvPolynomial.C (ma a'.succ) * (U a'.succ * v a' + μ) - rr a'.succ a' :=
        by rw [hq]; ring
      rw [this]
      simp only [map_add, map_sub, map_mul, map_neg]
      ring
    · simp only [h, if_false, add_zero] at hq
      have : qq a a' = MvPolynomial.C (ma a) * (U a * v a') - rr a a' := by rw [hq]; ring
      rw [this, Polynomial.zero_comp]
      simp only [map_sub, map_mul, map_neg]
      ring
  -- `M` is visible entrywise, hence so is its determinant
  have hVR : ∀ a j, CWZ (Vis B) (M a j) := by
    intro a j
    refine Fin.cases ?_ (fun a' => ?_) j
    · rw [hM0]
      exact CWZ.C (CW.C_mul (fun b hb => Det.mul (hmaV a) hb) (fun m' => (hUlin' a m').1))
    · rw [hMs]
      refine CWZ.add (CWZ.C (hqq a a')) ?_
      split_ifs
      · exact CWZ.C_mul_X (CW.C (hmaV a))
      · exact CWZ.zero
  have hdetV : CWZ (Vis B) M.det := by
    rw [Matrix.det_apply]
    refine CWZ.sum _ _ fun σ' _ => ?_
    rw [Units.smul_def]
    refine CWZ.zsmul _ ?_
    have : ∀ s : Finset (Fin (n + 1)), CWZ (Vis B) (∏ i ∈ s, M (σ' i) i) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp only [prod_empty]
        have : CWZ (Vis B) (Polynomial.C (MvPolynomial.C 1) : Polynomial (RY I J O σ)) :=
          CWZ.C (CW.C Det.one)
        simpa using this
      | insert a s ha ih =>
        rw [prod_insert ha]
        exact CWZ.mul (fun x hx y hy => Det.mul hx hy) (hVR _ _) ih
    exact this univ
  -- `det M = P(Z + µ)` with `P = det MP`
  have hUn : Un.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular]
    · simp [Un]
    · intro i j hij
      have hne : i ≠ j := fun h => (lt_irrefl _ (h ▸ hij))
      have hi0 : i ≠ 0 := fun h => by subst h; exact absurd hij (Fin.not_lt_zero _)
      simp [Un, hne, hi0]
  have hdetM : M.det = (MP.det).comp (Polynomial.X + Polynomial.C μ) := by
    rw [Matrix.det_mul, hUn, mul_one]
    show (MP.map φ).det = φ MP.det
    simp only [Matrix.det_apply, Matrix.map_apply, map_sum, map_prod, Units.smul_def,
      map_zsmul]
  -- degree bounds on `P`
  have hMP0 : ∀ a, MP a 0 = Polynomial.C (MvPolynomial.C (ma a) * U a) := fun a => rfl
  have hMPs : ∀ a (a' : Fin n), MP a a'.succ = Polynomial.C (-(rr a a')) +
      if a = a'.succ then Polynomial.C (MvPolynomial.C (ma a)) * Polynomial.X else 0 :=
    fun a a' => rfl
  have hcolL : ∀ a, CWZ (Low I J O (d + 1)) (MP a 0) := by
    intro a
    rw [hMP0]
    refine CWZ.C (CW.C_mul (fun b hb => Low.mul (hmaL a) hb) (fun m' => (hUlin' a m').2))
  have hentL : ∀ a (a' : Fin n), CWZ (Low I J O d) (MP a a'.succ) := by
    intro a a'
    rw [hMPs]
    refine CWZ.add (CWZ.C (hrr a a').neg) ?_
    split_ifs
    · exact CWZ.C_mul_X (CW.C (hmaL a))
    · exact CWZ.zero
  have hPL : CWZ (Low I J O (2 * 2 ^ t * d + 1)) MP.det := by
    rw [Matrix.det_apply]
    refine CWZ.sum _ _ fun σ' _ => ?_
    rw [Units.smul_def]
    refine CWZ.zsmul _ ?_
    rw [Fin.prod_univ_succ]
    have hrest := CWZ.prod_low (Finset.univ : Finset (Fin n)) d
      (fun i => MP (σ' i.succ) i.succ) (fun i _ => hentL _ _)
    rw [card_univ, Fintype.card_fin] at hrest
    have := CWZ.mul (fun x hx y hy => Low.mul hx hy) (hcolL (σ' 0)) hrest
    have e : d + 1 + n * d = 2 * 2 ^ t * d + 1 := by rw [← hn]; ring
    rwa [e] at this
  have hdeg1 : ∀ a (a' : Fin n), (MP a a'.succ).natDegree ≤ 1 := by
    intro a a'
    rw [hMPs]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    split_ifs
    · refine le_trans Polynomial.natDegree_mul_le ?_
      rw [Polynomial.natDegree_C, zero_add]
      exact Polynomial.natDegree_X_le
    · simp
  have hPdeg : MP.det.natDegree < 2 * 2 ^ t := by
    rw [Matrix.det_apply]
    refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le _ _ (n := n) ?_) (by omega)
    intro σ' _
    refine (Polynomial.natDegree_smul_le _ _).trans ?_
    rw [Fin.prod_univ_succ]
    refine (Polynomial.natDegree_mul_le).trans ?_
    rw [hMP0, Polynomial.natDegree_C, zero_add]
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    calc ∑ i : Fin n, (MP (σ' i.succ) i.succ).natDegree ≤ ∑ _i : Fin n, 1 :=
          Finset.sum_le_sum fun i _ => hdeg1 _ _
      _ = n := by simp
  have hPlead : MP.det.coeff n = MvPolynomial.C (∏ a, ma a) * u₀ := by
    rw [Matrix.det_apply, Polynomial.finsetSum_coeff, Finset.sum_eq_single 1]
    · simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq]
      rw [Fin.prod_univ_succ, hMP0, Polynomial.coeff_C_mul]
      have hc := Polynomial.coeff_prod_of_natDegree_le (s := (Finset.univ : Finset (Fin n)))
        (fun i => MP i.succ i.succ) 1 (fun i _ => hdeg1 _ _)
      rw [card_univ, Fintype.card_fin, mul_one] at hc
      rw [hc]
      have : ∀ i : Fin n, (MP i.succ i.succ).coeff 1 = MvPolynomial.C (ma i.succ) := by
        intro i
        rw [hMPs, if_pos rfl, Polynomial.coeff_add, Polynomial.coeff_C, if_neg one_ne_zero,
          zero_add, Polynomial.coeff_C_mul_X, if_pos rfl]
      simp only [this, Fin.prod_univ_succ (fun a => ma a), map_mul, map_prod]
      simp only [hUdef, Fin.cons_zero]
      ring
    · intro σ' _ hσ'
      have : ∃ i : Fin n, σ' i.succ ≠ i.succ := by
        by_contra hc
        push Not at hc
        apply hσ'
        refine Equiv.ext fun k => Fin.cases ?_ (fun i => by simp [hc i]) k
        show σ' 0 = 0
        by_contra h0
        obtain ⟨i, hi⟩ := Fin.exists_succ_eq.mpr h0
        have := σ'.injective (hi.symm.trans (hc i).symm)
        exact Fin.succ_ne_zero i this.symm
      obtain ⟨i, hi⟩ := this
      rw [Units.smul_def, Polynomial.coeff_smul, Fin.prod_univ_succ, hMP0,
        Polynomial.coeff_C_mul]
      have hc := Polynomial.coeff_prod_of_natDegree_le (s := (Finset.univ : Finset (Fin n)))
        (fun i => MP (σ' i.succ) i.succ) 1 (fun i _ => hdeg1 _ _)
      rw [card_univ, Fintype.card_fin, mul_one] at hc
      rw [hc, Finset.prod_eq_zero (mem_univ i)]
      · simp
      · rw [hMPs, if_neg hi, add_zero, Polynomial.coeff_C, if_neg one_ne_zero]
    · intro h; exact absurd (mem_univ _) h
  -- the coefficient of `Z^{N-1}`
  haveI : Nonempty (Free I J O) := ⟨((fun _ => 0), (fun _ => 0), (fun _ => 0))⟩
  haveI : CharP (Free I J O → Bit) 2 := inferInstance
  have hcoef := coeff_comp_X_add_C MP.det μ t hPdeg
  have hn' : 2 * 2 ^ t - 1 = n := by omega
  rw [hn', hPlead, ← hdetM] at hcoef
  -- take the coefficient at `N • m + ν`
  have hkey := congrArg (fun p : RY I J O σ => p.coeff (2 ^ t • m + ν)) hcoef
  rw [MvPolynomial.coeff_add, pow_two_pow_eq_expand,
    coeff_expand_mul (Nat.two_pow_pos t) μ _ ?_ m ν hνlt, MvPolynomial.coeff_C_mul, hν] at hkey
  · have hvis : (M.det.coeff (2 ^ t - 1)).coeff (2 ^ t • m + ν) ∈ Vis B := hdetV _ _
    have hlow := hPL (2 ^ t - 1) (2 ^ t • m + ν)
    have hmono : μ.coeff m * mono fY S =
        (M.det.coeff (2 ^ t - 1)).coeff (2 ^ t • m + ν) -
          (MP.det.coeff (2 ^ t - 1)).coeff (2 ^ t • m + ν) := by
      rw [hkey, mono_blocks S ξ blk hSdec]
      ring
    rw [hmono]
    exact Submodule.sub_mem _ (vis_le_sup B _ hvis) (low_le_sup B _ hlow)
  · intro f hf i
    apply hUdeg u₀ hu₀ f _ i
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at hf
    rw [MvPolynomial.mem_support_iff]
    intro h0; rw [h0, mul_zero] at hf; exact hf rfl

end Kintali
