import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Algebra.Algebra.Basic

/-!
# Section 3.3: packed labels

Kintali, Section 3.3, "Labels and child calls". Rows are labelled by `κ`-tuples of polynomials
in `K[X,Y,Z]` with individual degrees below `d, v, M`; players by `(c, f)` with `c ∈ K` and
`f ∈ K[Y,Z]^κ` with degrees below `v, M`. A slot `S = {j₁ < … < j_r}` packs an `S`-tuple into
`E = K^r` (a degree-`r` extension with basis `e`) by `H_S(s) = ∑ₗ eₗ s_{jₗ}`.

A polynomial with bounded individual degrees is stored by its coefficient array, so
"polynomial equality" is equality of arrays. The team test: `(c, f) ∈ U_b(S, s)` if for some
chosen `β` the polynomial `H_S(f)(Y, β) - H_S(s)(c, Y, β) ∈ E[Y]` is nonzero and vanishes at
`Y = b`.

Proved here:
* `member_card`: a player is in at most `J (v - 1)` teams `U_b(S, s)`, `b ∈ E`;
* `exists_viewer`: for disjoint slots and any roots `b_S`, there is a player in every
  `U_{b_S}(S, ζ'|_S)` (this gives "every team is nonempty" and the viewer of a product in
  "Publishing the first sum");
* `pack_ne`: packing is injective;
* `bad_beta_card`, `bad_c_card`, `projected_member`: the second-sum argument — a nonzero slot
  difference survives all but `M - 1` points `β`, then all but `d - 1` values of `c`, and every
  player of the projected team with such a `c` is in the required team.
-/

noncomputable section
namespace Kintali.Labels
open Finset Polynomial

variable {K E : Type} [Field K] [Field E] [Algebra K E]

/-! ## Polynomials from coefficient arrays -/

/-- `∑_{k<v} p_k Y^k`. -/
def polyY {v : ℕ} (p : Fin v → E) : E[X] := ∑ k : Fin v, C (p k) * X ^ (k : ℕ)

theorem coeff_polyY {v : ℕ} (p : Fin v → E) (k : Fin v) : (polyY p).coeff k = p k := by
  unfold polyY
  rw [finsetSum_coeff]
  rw [Finset.sum_eq_single k]
  · simp
  · intro k' _ hk'
    rw [coeff_C_mul, coeff_X_pow, if_neg (fun h => hk' (Fin.ext h.symm)), mul_zero]
  · simp

theorem polyY_ne_zero {v : ℕ} {p : Fin v → E} (hp : p ≠ 0) : polyY p ≠ 0 := by
  intro h
  apply hp
  funext k
  rw [← coeff_polyY p k, h, coeff_zero, Pi.zero_apply]

theorem natDegree_polyY_le {v : ℕ} (p : Fin v → E) : (polyY p).natDegree ≤ v - 1 := by
  unfold polyY
  refine natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
  refine (natDegree_C_mul_X_pow_le _ _).trans ?_
  have := k.2; omega

theorem eval_polyY {v : ℕ} (p : Fin v → E) (b : E) : (polyY p).eval b = ∑ k, p k * b ^ (k : ℕ) := by
  simp [polyY, eval_finsetSum]

open Classical in
/-- A nonzero array of length `n` has at most `n - 1` roots in `K` (`K ⊆ E`). -/
theorem card_roots_K {n : ℕ} (w : Fin n → E) (hw : w ≠ 0) (T : Finset K) :
    (T.filter fun β => ∑ l, w l * (algebraMap K E β) ^ (l : ℕ) = 0).card ≤ n - 1 := by
  classical
  have hinj : Function.Injective (algebraMap K E) := (algebraMap K E).injective
  calc (T.filter fun β => ∑ l, w l * (algebraMap K E β) ^ (l : ℕ) = 0).card
      = ((T.filter fun β => ∑ l, w l * (algebraMap K E β) ^ (l : ℕ) = 0).image
          (algebraMap K E)).card := (card_image_of_injective _ hinj).symm
    _ ≤ (polyY w).roots.toFinset.card := by
        refine card_le_card fun x hx => ?_
        obtain ⟨β, hβ, rfl⟩ := mem_image.mp hx
        rw [Multiset.mem_toFinset, mem_roots (polyY_ne_zero hw), IsRoot.def, eval_polyY]
        exact (mem_filter.mp hβ).2
    _ ≤ (polyY w).roots.card := Multiset.toFinset_card_le _
    _ ≤ (polyY w).natDegree := card_roots' _
    _ ≤ n - 1 := natDegree_polyY_le w

/-! ## Labels and packing -/

/-- A label coordinate: a polynomial in `X, Y, Z` with degrees below `d, v, M`. -/
abbrev C3 (R : Type) (d v M : ℕ) := Fin d → Fin v → Fin M → R
/-- A player coordinate: a polynomial in `Y, Z` with degrees below `v, M`. -/
abbrev C2 (R : Type) (v M : ℕ) := Fin v → Fin M → R

variable {d v M r : ℕ} {α : Type}

/-- `H_S(s) = ∑ₗ eₗ s_{jₗ}` for the slot `j : Fin r → α`, coefficientwise. -/
def pack3 (e : Fin r → E) (j : Fin r → α) (s : α → C3 K d v M) : C3 E d v M :=
  fun i k l => ∑ ℓ, e ℓ * algebraMap K E (s (j ℓ) i k l)

def pack2 (e : Fin r → E) (j : Fin r → α) (f : α → C2 K v M) : C2 E v M :=
  fun k l => ∑ ℓ, e ℓ * algebraMap K E (f (j ℓ) k l)

/-- `A(c, Y, β)` as an array in `Y`. -/
def specL (A : C3 E d v M) (c β : E) : Fin v → E := fun k => ∑ i, ∑ l, A i k l * c ^ (i : ℕ) * β ^ (l : ℕ)
/-- `f(Y, β)` as an array in `Y`. -/
def specP (F : C2 E v M) (β : E) : Fin v → E := fun k => ∑ l, F k l * β ^ (l : ℕ)
/-- `A(X, b, Z)` as an array in `X, Z`. -/
def evalY (A : C3 E d v M) (b : E) : Fin d → Fin M → E := fun i l => ∑ k, A i k l * b ^ (k : ℕ)

/-- The team test: `(c, F)` is in `U_b(S, s)` (with `F = H_S(f)`, `A = H_S(s)`). -/
def Member (Z : Finset K) (F : C2 E v M) (A : C3 E d v M) (c : K) (b : E) : Prop :=
  ∃ β ∈ Z, specP F (algebraMap K E β) - specL A (algebraMap K E c) (algebraMap K E β) ≠ 0 ∧
    (polyY (specP F (algebraMap K E β) - specL A (algebraMap K E c) (algebraMap K E β))).eval b = 0

/-! ## A player is in at most `J (v - 1)` teams -/

open Classical in
theorem member_card [Fintype E] (Z : Finset K) (F : C2 E v M) (A : C3 E d v M) (c : K) :
    (univ.filter fun b => Member Z F A c b).card ≤ Z.card * (v - 1) := by
  classical
  let D : K → Fin v → E := fun β =>
    specP F (algebraMap K E β) - specL A (algebraMap K E c) (algebraMap K E β)
  let R : K → Finset E := fun β => if D β = 0 then ∅ else (polyY (D β)).roots.toFinset
  have hsub : (univ.filter fun b => Member Z F A c b) ⊆ Z.biUnion R := by
    intro b hb
    obtain ⟨β, hβ, hne, hev⟩ := (mem_filter.mp hb).2
    refine mem_biUnion.mpr ⟨β, hβ, ?_⟩
    show b ∈ R β
    simp only [R, D, if_neg hne]
    rw [Multiset.mem_toFinset, mem_roots (polyY_ne_zero hne)]
    exact hev
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  refine (sum_le_card_nsmul Z _ (v - 1) fun β _ => ?_).trans (by simp)
  simp only [R]
  split
  · simp
  · exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (natDegree_polyY_le _))

/-! ## Packing is injective -/

theorem pack3_ne (e : Module.Basis (Fin r) K E) (j : Fin r → α) {s s' : α → C3 K d v M}
    (h : ∃ ℓ, s (j ℓ) ≠ s' (j ℓ)) : pack3 e j s ≠ pack3 e j s' := by
  obtain ⟨ℓ, hℓ⟩ := h
  have : ∃ i k l, s (j ℓ) i k l ≠ s' (j ℓ) i k l := by
    by_contra hc; push Not at hc
    exact hℓ (funext fun i => funext fun k => funext fun l => hc i k l)
  obtain ⟨i, k, l, hikl⟩ := this
  intro hp
  have h1 := congrFun (congrFun (congrFun hp i) k) l
  simp only [pack3] at h1
  have hx : e.equivFun.symm (fun ℓ => s (j ℓ) i k l) = e.equivFun.symm (fun ℓ => s' (j ℓ) i k l) := by
    simp only [e.equivFun_symm_apply, Algebra.smul_def]
    simpa [mul_comm] using h1
  exact hikl (congrFun (e.equivFun.symm.injective hx) ℓ)

/-! ## Packing commutes with specialization at points of `K` -/

theorem specP_pack2 (e : Fin r → E) (j : Fin r → α) (f : α → C2 K v M) (β : K) (k : Fin v) :
    specP (pack2 e j f) (algebraMap K E β) k =
      ∑ ℓ, e ℓ * algebraMap K E (∑ l, f (j ℓ) k l * β ^ (l : ℕ)) := by
  unfold specP pack2
  simp only [map_sum, map_mul, map_pow, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem specL_pack3 (e : Fin r → E) (j : Fin r → α) (s : α → C3 K d v M) (c β : K) (k : Fin v) :
    specL (pack3 e j s) (algebraMap K E c) (algebraMap K E β) k =
      ∑ ℓ, e ℓ * algebraMap K E (∑ i, ∑ l, s (j ℓ) i k l * c ^ (i : ℕ) * β ^ (l : ℕ)) := by
  unfold specL pack3
  simp only [map_sum, map_mul, map_pow, Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem specL_sub (A A' : C3 E d v M) (c β : E) :
    specL (A - A') c β = specL A c β - specL A' c β := by
  funext k
  simp only [specL, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-! ## Viewers: a player in every team of a family of disjoint slots -/

/-- The difference `Y - b` as an array. -/
def linY (b : E) : Fin v → E := fun k => (if (k : ℕ) = 1 then 1 else 0) - (if (k : ℕ) = 0 then b else 0)

theorem linY_ne_zero (hv : 2 ≤ v) (b : E) : (linY b : Fin v → E) ≠ 0 := by
  intro h
  have := congrFun h ⟨1, by omega⟩
  simp [linY] at this

theorem eval_linY (hv : 2 ≤ v) (b : E) : (polyY (linY b : Fin v → E)).eval b = 0 := by
  rw [eval_polyY]
  simp only [linY, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin v), Finset.sum_eq_single (⟨0, by omega⟩ : Fin v)]
  · simp
  · intro k _ hk; rw [if_neg (fun h => hk (Fin.ext h))]
  · simp
  · intro k _ hk; rw [if_neg (fun h => hk (Fin.ext h))]
  · simp

/-- The target `H_S(s)(c, Y, Z) + (Y - b)` as an array in `Y, Z`. -/
def target (A : C3 E d v M) (c b : E) : C2 E v M := fun k l =>
  (∑ i, A i k l * c ^ (i : ℕ)) + (if (l : ℕ) = 0 then linY b k else 0)

theorem specP_target (hM : 1 ≤ M) (A : C3 E d v M) (c b β : E) :
    specP (target A c b) β - specL A c β = linY b := by
  funext k
  simp only [specP, target, specL, Pi.sub_apply]
  have h1 : ∑ l : Fin M, ((∑ i, A i k l * c ^ (i : ℕ)) + (if (l : ℕ) = 0 then linY b k else 0)) *
      β ^ (l : ℕ) = (∑ i, ∑ l, A i k l * c ^ (i : ℕ) * β ^ (l : ℕ)) + linY b k := by
    rw [Finset.sum_congr rfl (fun l _ => add_mul _ _ _), Finset.sum_add_distrib]
    congr 1
    · simp only [Finset.sum_mul]; rw [Finset.sum_comm]
    · rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin M)]
      · simp
      · intro l _ hl; rw [if_neg (fun h => hl (Fin.ext h)), zero_mul]
      · simp
  rw [h1]; ring

/-- **Viewers** ("every team is nonempty"; "one viewer can be designated in the intersection of
the teams for all its shares"). For disjoint slots `j S`, `S ∈ Ms`, any row `s`, any `c` and
any roots `b S ∈ E`, some player `(c, f)` belongs to every team `U_{b S}(S, s|_S)`. -/
theorem exists_viewer (e : Module.Basis (Fin r) K E) (hv : 2 ≤ v) (hM : 1 ≤ M)
    {ι : Type} (Ms : Finset ι) (j : ι → Fin r → α) (hj : ∀ S ∈ Ms, Function.Injective (j S))
    (disj : ∀ S ∈ Ms, ∀ S' ∈ Ms, ∀ ℓ ℓ', j S ℓ = j S' ℓ' → S = S')
    (s : α → C3 K d v M) (b : ι → E) (c : K) (Z : Finset K) (hZ : Z.Nonempty) :
    ∃ f : α → C2 K v M, ∀ S ∈ Ms,
      Member Z (pack2 e (j S) f) (pack3 e (j S) s) c (b S) := by
  classical
  let T : ι → C2 E v M := fun S => target (pack3 e (j S) s) (algebraMap K E c) (b S)
  let f : α → C2 K v M := fun a =>
    if h : ∃ S ∈ Ms, ∃ ℓ, j S ℓ = a then
      fun k l => e.repr (T h.choose k l) h.choose_spec.2.choose
    else 0
  have hf : ∀ S ∈ Ms, ∀ ℓ, f (j S ℓ) = fun k l => e.repr (T S k l) ℓ := by
    intro S hS ℓ
    have h : ∃ S' ∈ Ms, ∃ ℓ', j S' ℓ' = j S ℓ := ⟨S, hS, ℓ, rfl⟩
    simp only [f, dif_pos h]
    have h1 : h.choose = S := disj _ h.choose_spec.1 S hS _ ℓ h.choose_spec.2.choose_spec
    have h2 : h.choose_spec.2.choose = ℓ := by
      have := h.choose_spec.2.choose_spec
      revert this
      generalize h.choose_spec.2.choose = ℓ'
      intro this
      rw [h1] at this
      exact hj S hS this
    rw [h2, h1]
  have hpack : ∀ S ∈ Ms, pack2 e (j S) f = T S := by
    intro S hS
    funext k l
    simp only [pack2, hf S hS]
    have := e.sum_repr (T S k l)
    simpa [Algebra.smul_def, mul_comm] using this
  obtain ⟨β, hβ⟩ := hZ
  refine ⟨f, fun S hS => ⟨β, hβ, ?_⟩⟩
  rw [hpack S hS, specP_target hM]
  exact ⟨linY_ne_zero hv _, eval_linY hv _⟩

/-! ## The second sum: projected teams -/

open Classical in
/-- A nonzero slot difference `P` (in `X, Y, Z`) stays nonzero in `X, Y` at all but `M - 1`
points `β ∈ K`. -/
theorem bad_beta_card (P : C3 E d v M) (hP : P ≠ 0) (T : Finset K) :
    (T.filter fun β => ∀ i k, ∑ l, P i k l * (algebraMap K E β) ^ (l : ℕ) = 0).card ≤ M - 1 := by
  classical
  have : ∃ i k, (fun l => P i k l) ≠ 0 := by
    by_contra h; push Not at h
    exact hP (funext fun i => funext fun k => h i k)
  obtain ⟨i, k, hw⟩ := this
  refine le_trans (card_le_card fun β hβ => ?_) (card_roots_K _ hw T)
  simp only [mem_filter] at hβ ⊢
  exact ⟨hβ.1, hβ.2 i k⟩

open Classical in
/-- At a point `β` where the difference stays nonzero in `X, Y`, its specialization at `X = c`
stays nonzero in `Y` for all but `d - 1` values `c ∈ K`. -/
theorem bad_c_card (P : C3 E d v M) (β : K)
    (hβ : ¬ ∀ i k, ∑ l, P i k l * (algebraMap K E β) ^ (l : ℕ) = 0) (T : Finset K) :
    (T.filter fun c => specL P (algebraMap K E c) (algebraMap K E β) = 0).card ≤ d - 1 := by
  classical
  push Not at hβ
  obtain ⟨i₀, k, hik⟩ := hβ
  let w : Fin d → E := fun i => ∑ l, P i k l * (algebraMap K E β) ^ (l : ℕ)
  have hw : w ≠ 0 := fun h => hik (congrFun h i₀)
  refine le_trans (card_le_card fun c hc => ?_) (card_roots_K w hw T)
  simp only [mem_filter] at hc ⊢
  refine ⟨hc.1, ?_⟩
  have := congrFun hc.2 k
  simp only [specL, Pi.zero_apply] at this
  rw [← this]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [w, Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ => by ring

/-- The key condition `H_S(ζ)(X, b, Z) = H_S(ζ')(X, b, Z)` makes every specialization of the
difference vanish at `Y = b`. -/
theorem eval_specL_eq_zero (P : C3 E d v M) (b : E) (hP : evalY P b = 0) (c β : E) :
    (polyY (specL P c β)).eval b = 0 := by
  rw [eval_polyY]
  simp only [specL, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun l _ => ?_
  have := congrFun (congrFun hP i) l
  simp only [evalY, Pi.zero_apply] at this
  calc ∑ k, P i k l * c ^ (i : ℕ) * β ^ (l : ℕ) * b ^ (k : ℕ) = c ^ (i : ℕ) * β ^ (l : ℕ) * ∑ k, P i k l * b ^ (k : ℕ) := by
        simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    _ = 0 := by rw [this, mul_zero]

/-- **Members of a projected team are in the required team** (Kintali p. 15). A player `(c, f)`
whose labels agree with the target at `Z = β` (`f(Y, β) = ζ(c, Y, β)` on the slot) belongs to
`U_b(S, ζ'|_S)` as soon as the difference `H_S(ζ) - H_S(ζ')` at `(c, Y, β)` is nonzero; it
vanishes at `Y = b` by the key condition. -/
theorem projected_member (e : Fin r → E) (j : Fin r → α) (ζ ζ' : α → C3 K d v M)
    (f : α → C2 K v M) (Z : Finset K) (β : K) (hβ : β ∈ Z) (c : K) (b : E)
    (hf : ∀ ℓ k, ∑ l, f (j ℓ) k l * β ^ (l : ℕ) =
      ∑ i, ∑ l, ζ (j ℓ) i k l * c ^ (i : ℕ) * β ^ (l : ℕ))
    (hkey : evalY (pack3 e j ζ - pack3 e j ζ') b = 0)
    (hc : specL (pack3 e j ζ - pack3 e j ζ') (algebraMap K E c) (algebraMap K E β) ≠ 0) :
    Member Z (pack2 e j f) (pack3 e j ζ') c b := by
  have hD : specP (pack2 e j f) (algebraMap K E β) -
      specL (pack3 e j ζ') (algebraMap K E c) (algebraMap K E β) =
      specL (pack3 e j ζ - pack3 e j ζ') (algebraMap K E c) (algebraMap K E β) := by
    rw [specL_sub]
    congr 1
    funext k
    rw [specP_pack2, specL_pack3]
    exact Finset.sum_congr rfl fun ℓ _ => by rw [hf ℓ k]
  refine ⟨β, hβ, ?_⟩
  rw [hD]
  exact ⟨hc, eval_specL_eq_zero _ b hkey _ _⟩

/-- **Choosing `β`**: with `D` slots, each forbidding at most `M - 1` points, `J = D(M-1)+1`
points leave one good for all slots. -/
theorem exists_good_beta {ι : Type} (Ms : Finset ι) (Z : Finset K) (bad : ι → K → Prop)
    [∀ S, DecidablePred (bad S)] (h : ∀ S ∈ Ms, (Z.filter (bad S)).card ≤ M - 1)
    (hZ : Ms.card * (M - 1) < Z.card) : ∃ β ∈ Z, ∀ S ∈ Ms, ¬ bad S β := by
  classical
  by_contra hc
  push Not at hc
  have hsub : Z ⊆ Ms.biUnion fun S => Z.filter (bad S) := by
    intro β hβ
    obtain ⟨S, hS, hb⟩ := hc β hβ
    exact mem_biUnion.mpr ⟨S, hS, mem_filter.mpr ⟨hβ, hb⟩⟩
  have := (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_card_nsmul Ms _ (M - 1) h))
  simp at this
  omega

/-- **The miss bound for a product** (Kintali p. 15): only the projected teams `θ(c)_β` of the
bad values `c` across the `D` slots can miss it, at most `D (d - 1)` of them. -/
theorem projected_miss {ι L : Type} [DecidableEq L] [DecidableEq K] (θ : K → L)
    (Ms : Finset ι) (bad : ι → Finset K) (h : ∀ S ∈ Ms, (bad S).card ≤ d - 1) :
    ((Ms.biUnion bad).image θ).card ≤ Ms.card * (d - 1) := by
  refine card_image_le.trans (card_biUnion_le.trans ?_)
  exact (sum_le_card_nsmul Ms _ (d - 1) h).trans (by simp)

end Kintali.Labels
