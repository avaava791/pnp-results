import Kintali.Basic

/-!
# Section 3.3: recovering the arguments

Kintali, Section 3.3, "Recovering the arguments", "Publishing the first sum" and "Splitting the
second sum", over `𝔽₂`, for any `G` satisfying the disjoint matching identity (3):
`G((z_S + σ α_S)_S, α) + G(z, α) = σ α_{[κ]}`.

* `recover`: identity (4), `a_ζ = ∑_{ζ'} G(z, α) + ∑_{ζ'} G(z', α)` with `z'_S = z_S + a_{ζ'} α_S`.
  It holds for every choice of `z`; only the uniqueness of the labels is used.
* `zprime_of_agree`, `zprime_of_differ`: with the paper's `z_S`, `z'_S = 0` on agreeing slots and
  `z'_S = z_S` on differing ones.
* `first_sum`: for `G` of the form `∑_M g_M α_{I_M} ∏_{S ∈ M} z_S`, the first sum is a sum over
  matchings and root tuples of published values indexed by the key
  `(ζ'|_{I_M}, (H_S(ζ')(X, b_S, Z))_S)`, read at the key of `ζ`.
* `second_sum`: the second sum expands into the retained product occurrences (all slots
  differ, the evaluated polynomials agree at the roots, the labels agree on `I_M`).
-/

noncomputable section
namespace Kintali.Recover
open Finset

variable {α ρ Lab : Type} [Fintype α] [DecidableEq α] [Fintype ρ] [DecidableEq ρ] [DecidableEq Lab]

/-- `α_S = ∏_{j ∈ S} α_j`. -/
def aP (x : α → Bit) (S : Finset α) : Bit := ∏ j ∈ S, x j

/-- `α_j = 1_{ζ_j = ζ'_j}`. -/
def eqv (lab : ρ → α → Lab) (ζ ζ' : ρ) : α → Bit := fun j => if lab ζ j = lab ζ' j then 1 else 0

theorem aP_eqv (lab : ρ → α → Lab) (ζ ζ' : ρ) (S : Finset α) :
    aP (eqv lab ζ ζ') S = if ∀ j ∈ S, lab ζ j = lab ζ' j then 1 else 0 := by
  unfold aP eqv
  rw [Finset.prod_boole]; congr

/-- **Identity (4)**. -/
theorem recover (G : (Finset α → Bit) → (α → Bit) → Bit)
    (h3 : ∀ z x σ, G (fun S => z S + σ * aP x S) x + G z x = σ * aP x univ)
    (lab : ρ → α → Lab) (hinj : Function.Injective lab) (a : ρ → Bit)
    (z : ρ → ρ → Finset α → Bit) (ζ : ρ) :
    a ζ = ∑ ζ', (G (z ζ ζ') (eqv lab ζ ζ') +
      G (fun S => z ζ ζ' S + a ζ' * aP (eqv lab ζ ζ') S) (eqv lab ζ ζ')) := by
  have h : ∀ ζ', G (z ζ ζ') (eqv lab ζ ζ') +
      G (fun S => z ζ ζ' S + a ζ' * aP (eqv lab ζ ζ') S) (eqv lab ζ ζ') =
      if ζ = ζ' then a ζ' else 0 := by
    intro ζ'
    rw [add_comm, h3, aP_eqv]
    by_cases e : ζ = ζ'
    · subst e; simp
    · have : ¬ ∀ j ∈ (univ : Finset α), lab ζ j = lab ζ' j := fun hc =>
        e (hinj (funext fun j => hc j (mem_univ j)))
      rw [if_neg this, if_neg e, mul_zero]
  rw [Finset.sum_congr rfl fun ζ' _ => h ζ', Finset.sum_ite_eq]
  simp

variable {B Key : Type} [Fintype B] [DecidableEq Key]

/-- The paper's `z_S = ∑_{b : H_S(ζ)(X,b,Z) = H_S(ζ')(X,b,Z)} σ_{S,b}(ζ')`; `φ S ζ b` stands
for `H_S(ζ)(X, b, Z)`. -/
def zS (φ : Finset α → ρ → B → Key) (σ : Finset α → B → ρ → Bit) (ζ ζ' : ρ) (S : Finset α) :
    Bit := ∑ b, if φ S ζ b = φ S ζ' b then σ S b ζ' else 0

theorem zprime_of_agree (lab : ρ → α → Lab) (φ : Finset α → ρ → B → Key)
    (hφ : ∀ S ζ ζ', (∀ j ∈ S, lab ζ j = lab ζ' j) → ∀ b, φ S ζ b = φ S ζ' b)
    (σ : Finset α → B → ρ → Bit) (a : ρ → Bit) (hσ : ∀ S ζ', ∑ b, σ S b ζ' = a ζ')
    (ζ ζ' : ρ) (S : Finset α) (h : ∀ j ∈ S, lab ζ j = lab ζ' j) :
    zS φ σ ζ ζ' S + a ζ' * aP (eqv lab ζ ζ') S = 0 := by
  have h1 : zS φ σ ζ ζ' S = a ζ' := by
    unfold zS
    rw [← hσ S ζ']
    exact Finset.sum_congr rfl fun b _ => if_pos (hφ S ζ ζ' h b)
  rw [h1, aP_eqv, if_pos h, mul_one]
  exact CharTwo.add_self_eq_zero (a ζ')

theorem zprime_of_differ (lab : ρ → α → Lab) (φ : Finset α → ρ → B → Key)
    (σ : Finset α → B → ρ → Bit) (a : ρ → Bit) (ζ ζ' : ρ) (S : Finset α)
    (h : ¬ ∀ j ∈ S, lab ζ j = lab ζ' j) :
    zS φ σ ζ ζ' S + a ζ' * aP (eqv lab ζ ζ') S = zS φ σ ζ ζ' S := by
  rw [aP_eqv, if_neg h, mul_zero, add_zero]

/-! ## The first sum -/

/-- `G(z, α) = ∑_M g_M α_{I_M} ∏_{S ∈ M} z_S` with `I_M = [κ] \ ⋃ M`. -/
def Gform (Mt : Finset (Finset (Finset α))) (g : Finset (Finset α) → Bit)
    (z : Finset α → Bit) (x : α → Bit) : Bit :=
  ∑ M ∈ Mt, g M * aP x (univ \ M.biUnion id) * ∏ S ∈ M, z S

/-- The key of a row for a matching `M` and roots `bt`: its labels on `I_M` and its evaluated
slot polynomials. -/
def key (lab : ρ → α → Lab) (φ : Finset α → ρ → B → Key) (M : Finset (Finset α))
    (bt : M → B) (ζ' : ρ) : ({j // j ∈ univ \ M.biUnion id} → Lab) × (M → Key) :=
  (fun j => lab ζ' j.1, fun S => φ S.1 ζ' (bt S))

/-- The published value for a matching, a root tuple and a key: the XOR over the rows with that
key of the products of their shares. -/
def Pub (lab : ρ → α → Lab) (φ : Finset α → ρ → B → Key) (σ : Finset α → B → ρ → Bit)
    (M : Finset (Finset α)) (bt : M → B) (k : ({j // j ∈ univ \ M.biUnion id} → Lab) × (M → Key)) :
    Bit :=
  ∑ ζ', if key lab φ M bt ζ' = k then ∏ S : M, σ S.1 (bt S) ζ' else 0

theorem key_eq_iff (lab : ρ → α → Lab) (φ : Finset α → ρ → B → Key) (M : Finset (Finset α))
    (bt : M → B) (ζ ζ' : ρ) :
    key lab φ M bt ζ' = key lab φ M bt ζ ↔
      (∀ j ∈ univ \ M.biUnion id, lab ζ j = lab ζ' j) ∧ ∀ S : M, φ S.1 ζ (bt S) = φ S.1 ζ' (bt S) := by
  unfold key
  constructor
  · intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact ⟨fun j hj => (congrFun h1 ⟨j, hj⟩).symm, fun S => (congrFun h2 S).symm⟩
  · rintro ⟨h1, h2⟩
    exact Prod.ext (funext fun j => (h1 j.1 j.2).symm) (funext fun S => (h2 S).symm)

/-- One matching: `α_{I_M} ∏_{S ∈ M} z_S` is a sum over root tuples of keyed products. -/
theorem one_matching (lab : ρ → α → Lab) (φ : Finset α → ρ → B → Key)
    (σ : Finset α → B → ρ → Bit) (M : Finset (Finset α)) (ζ ζ' : ρ) :
    aP (eqv lab ζ ζ') (univ \ M.biUnion id) * ∏ S ∈ M, zS φ σ ζ ζ' S =
      ∑ bt : M → B, if key lab φ M bt ζ' = key lab φ M bt ζ then ∏ S : M, σ S.1 (bt S) ζ' else 0 := by
  classical
  rw [← Finset.prod_coe_sort M]
  simp only [zS]
  rw [Finset.prod_univ_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun bt _ => ?_
  rw [Finset.prod_ite_zero, aP_eqv]
  have hk := key_eq_iff lab φ M bt ζ ζ'
  by_cases h1 : ∀ j ∈ univ \ M.biUnion id, lab ζ j = lab ζ' j <;>
    by_cases h2 : ∀ S : M, φ S.1 ζ (bt S) = φ S.1 ζ' (bt S)
  · rw [if_pos h1, if_pos (fun S _ => h2 S), if_pos (hk.mpr ⟨h1, h2⟩), one_mul]
  · rw [if_pos h1, if_neg (fun h => h2 fun S => h S (mem_univ _)),
      if_neg (fun h => h2 (hk.mp h).2), mul_zero]
  · rw [if_neg h1, zero_mul, if_neg (fun h => h1 (hk.mp h).1)]
  · rw [if_neg h1, zero_mul, if_neg (fun h => h1 (hk.mp h).1)]

/-- **The first sum is read from published values at the key of `ζ`.** -/
theorem first_sum (Mt : Finset (Finset (Finset α))) (g : Finset (Finset α) → Bit)
    (lab : ρ → α → Lab) (φ : Finset α → ρ → B → Key) (σ : Finset α → B → ρ → Bit) (ζ : ρ) :
    ∑ ζ', Gform Mt g (zS φ σ ζ ζ') (eqv lab ζ ζ') =
      ∑ M ∈ Mt, g M * ∑ bt : M → B, Pub lab φ σ M bt (key lab φ M bt ζ) := by
  unfold Gform Pub
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun M _ => ?_
  simp only [mul_assoc, ← Finset.mul_sum]
  congr 1
  simp only [one_matching]
  exact Finset.sum_comm

/-! ## The second sum -/

/-- **The second sum expands into the retained occurrences**: matchings and root tuples where
the labels agree on `I_M`, every slot differs, and the evaluated slot polynomials agree. -/
theorem second_sum (Mt : Finset (Finset (Finset α))) (g : Finset (Finset α) → Bit)
    (lab : ρ → α → Lab) (φ : Finset α → ρ → B → Key)
    (hφ : ∀ S ζ ζ', (∀ j ∈ S, lab ζ j = lab ζ' j) → ∀ b, φ S ζ b = φ S ζ' b)
    (σ : Finset α → B → ρ → Bit) (a : ρ → Bit) (hσ : ∀ S ζ', ∑ b, σ S b ζ' = a ζ')
    (ζ ζ' : ρ) :
    Gform Mt g (fun S => zS φ σ ζ ζ' S + a ζ' * aP (eqv lab ζ ζ') S) (eqv lab ζ ζ') =
      ∑ M ∈ Mt, g M * ∑ bt : M → B,
        if (∀ j ∈ univ \ M.biUnion id, lab ζ j = lab ζ' j) ∧
            ∀ S : M, (¬ ∀ j ∈ S.1, lab ζ j = lab ζ' j) ∧ φ S.1 ζ (bt S) = φ S.1 ζ' (bt S)
        then ∏ S : M, σ S.1 (bt S) ζ' else 0 := by
  classical
  unfold Gform
  refine Finset.sum_congr rfl fun M _ => ?_
  rw [mul_assoc]
  congr 1
  -- on each slot, `z'_S = [slot differs] z_S`
  have hz : ∀ S, zS φ σ ζ ζ' S + a ζ' * aP (eqv lab ζ ζ') S =
      ∑ b, if (¬ ∀ j ∈ S, lab ζ j = lab ζ' j) ∧ φ S ζ b = φ S ζ' b then σ S b ζ' else 0 := by
    intro S
    by_cases h : ∀ j ∈ S, lab ζ j = lab ζ' j
    · rw [zprime_of_agree lab φ hφ σ a hσ ζ ζ' S h]
      symm
      exact Finset.sum_eq_zero fun b _ => if_neg fun hc => hc.1 h
    · rw [zprime_of_differ lab φ σ a ζ ζ' S h]
      unfold zS
      exact Finset.sum_congr rfl fun b _ => by simp only [h, not_false_eq_true, true_and]
  rw [Finset.prod_congr rfl fun S _ => hz S, ← Finset.prod_coe_sort M,
    Finset.prod_univ_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun bt _ => ?_
  rw [Finset.prod_ite_zero, aP_eqv]
  by_cases h1 : ∀ j ∈ univ \ M.biUnion id, lab ζ j = lab ζ' j <;>
    by_cases h2 : ∀ S : M, (¬ ∀ j ∈ S.1, lab ζ j = lab ζ' j) ∧ φ S.1 ζ (bt S) = φ S.1 ζ' (bt S)
  · rw [if_pos h1, if_pos (fun S _ => h2 S), if_pos ⟨h1, h2⟩, one_mul]
  · rw [if_pos h1, if_neg (fun h => h2 fun S => h S (mem_univ _)), if_neg (fun h => h2 h.2),
      mul_zero]
  · rw [if_neg h1, zero_mul, if_neg (fun h => h1 h.1)]
  · rw [if_neg h1, zero_mul, if_neg (fun h => h1 h.1)]

end Kintali.Recover
