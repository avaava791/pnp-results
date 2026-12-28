import Kintali.DT

/-!
# Lemma 2.1, "Extending the derivative orders": the algebra

Given families `𝓕_a` of subsets of `T` with the properties the paper derives from random
linear maps (each member has at least `κ` elements; the directed difference of two distinct
indexed members is large; `|𝓕_a|` is odd and every nonempty `R ⊆ T` with `|R| < κ` lies in
an even number of members), put

  `u_a = ∑_{c ∈ 𝓕_a} ∂^c u`,  `v_a = ∑_{c ∈ 𝓕_a} ∂^{T∖c} v`,  `µ = u ∂^T v`.

If every `u' ∂^{T'} v` with `|T'| ≤ h` and `u'` in the family `𝒰` is good at `d`, then the
hypotheses of the determinant step hold: `u₀ v_{a'}` and `u_a v_{a'} + [a = a'] µ` are good
at `d`.
-/

noncomputable section
namespace Kintali
open Finset MvPolynomial

variable {I J O σ : Type} [DecidableEq σ] [DecidableEq J]

local notation "RYp" => MvPolynomial σ (Free I J O → Bit)

theorem RYp_add_self (p : RYp) : p + p = 0 := by
  refine MvPolynomial.ext _ _ fun m => ?_
  rw [MvPolynomial.coeff_add]
  funext ω
  exact bit_add_self _

theorem RYp_even_nsmul {k : ℕ} (hk : Even k) (p : RYp) : k • p = 0 := by
  obtain ⟨r, rfl⟩ := hk
  rw [add_smul, ← smul_add, RYp_add_self, smul_zero]

theorem RYp_odd_nsmul {k : ℕ} (hk : Odd k) (p : RYp) : k • p = p := by
  obtain ⟨r, rfl⟩ := hk
  rw [add_smul, one_smul, RYp_even_nsmul ⟨r, two_mul r⟩, zero_add]

theorem GoodP.nsmul {B : (I → Bit) → (J → Bit) → O → Bit} {d : ℕ} {p : RYp}
    (h : GoodP B d p) (k : ℕ) : GoodP B d (k • p) := by
  induction k with
  | zero => rw [zero_smul]; exact GoodP.zero
  | succ k ih => rw [add_smul, one_smul]; exact ih.add h

/-- The algebra of the derivative-order extension. -/
theorem ext_algebra (B : (I → Bit) → (J → Bit) → O → Bit) (d h κ n : ℕ)
    (𝒰 : Set RYp) (u v : RYp) (hu : u ∈ 𝒰) (T : Finset σ) (hT : T.card ≤ h + κ)
    (F : Fin n → Finset (Finset σ))
    (hFsub : ∀ a, ∀ c ∈ F a, c ⊆ T)
    (hFbig : ∀ a, ∀ c ∈ F a, κ ≤ c.card)
    (hFdiff : ∀ a a', ∀ c ∈ F a, ∀ c' ∈ F a', (a ≠ a' ∨ c ≠ c') →
      T.card ≤ h + (c' \ c).card)
    (hFodd : ∀ a, Odd (F a).card)
    (hFpar : ∀ a, ∀ R ⊆ T, R.Nonempty → R.card < κ →
      Even ((F a).filter (fun c => R ⊆ c)).card)
    (hgood : ∀ u' ∈ 𝒰, ∀ T' : Finset σ, T'.card ≤ h → GoodP B d (u' * dT T' v)) :
    (∀ u₀ ∈ 𝒰, ∀ a', GoodP B d (u₀ * ∑ c ∈ F a', dT (T \ c) v)) ∧
    (∀ a a', GoodP B d ((∑ c ∈ F a, dT c u) * (∑ c ∈ F a', dT (T \ c) v) +
      if a = a' then u * dT T v else 0)) := by
  constructor
  · intro u₀ hu₀ a'
    rw [mul_sum]
    refine GoodP.sum _ _ fun c hc => hgood u₀ hu₀ _ ?_
    rw [card_sdiff_of_subset (hFsub a' c hc)]
    have := hFbig a' c hc
    omega
  · -- one product `∂^c u · ∂^{T∖c'} v`
    have expand : ∀ c c' : Finset σ, dT c u * dT (T \ c') v =
        ∑ R ∈ c.powerset, dT R (u * (if Disjoint (c \ R) (T \ c') then
          dT ((c \ R) ∪ (T \ c')) v else 0)) := by
      intro c c'
      rw [leibniz_dT]
      refine sum_congr rfl fun R _ => ?_
      rw [dT_dT]
    have off : ∀ a a', ∀ c ∈ F a, ∀ c' ∈ F a', (a ≠ a' ∨ c ≠ c') →
        GoodP B d (dT c u * dT (T \ c') v) := by
      intro a a' c hc c' hc' hne
      rw [expand]
      refine GoodP.sum _ _ fun R hR => ?_
      split_ifs with hdis
      · refine (hgood u hu _ ?_).dT R
        have hsub : (c \ R) ∪ (T \ c') ⊆ T \ (c' \ c) := by
          intro x hx
          rcases mem_union.mp hx with hx | hx
          · have hxc := (mem_sdiff.mp hx).1
            exact mem_sdiff.mpr ⟨hFsub a c hc hxc, fun h' => (mem_sdiff.mp h').2 hxc⟩
          · obtain ⟨hxT, hxc'⟩ := mem_sdiff.mp hx
            exact mem_sdiff.mpr ⟨hxT, fun h' => hxc' (mem_sdiff.mp h').1⟩
        have h1 := card_le_card hsub
        have h2 : (c' \ c) ⊆ T := fun x hx => hFsub a' c' hc' (mem_sdiff.mp hx).1
        rw [card_sdiff_of_subset h2] at h1
        have h3 := hFdiff a a' c hc c' hc' hne
        omega
      · rw [mul_zero, map_zero]; exact GoodP.zero
    intro a a'
    rw [sum_mul_sum]
    by_cases haa : a = a'
    · subst haa
      rw [if_pos rfl]
      -- separate the diagonal
      have hsplit : ∀ c ∈ F a, ∑ c' ∈ F a, dT c u * dT (T \ c') v =
          dT c u * dT (T \ c) v + ∑ c' ∈ (F a).erase c, dT c u * dT (T \ c') v :=
        fun c hc => (add_sum_erase _ _ hc).symm
      rw [sum_congr rfl hsplit, sum_add_distrib]
      have hoff : GoodP B d (∑ c ∈ F a, ∑ c' ∈ (F a).erase c, dT c u * dT (T \ c') v) :=
        GoodP.sum _ _ fun c hc => GoodP.sum _ _ fun c' hc' =>
          off a a c hc c' (mem_of_mem_erase hc') (Or.inr (ne_of_mem_erase hc').symm)
      -- the diagonal: `∑_c ∑_{R ⊆ c} g R = ∑_{R ⊆ T} #{c ∋ R} • g R`
      set g : Finset σ → RYp := fun R => dT R (u * dT (T \ R) v) with hg
      have hdiag1 : ∀ c ∈ F a, dT c u * dT (T \ c) v = ∑ R ∈ T.powerset,
          if R ⊆ c then g R else 0 := by
        intro c hc
        rw [leibniz_dT, ← sum_filter]
        have : T.powerset.filter (fun R => R ⊆ c) = c.powerset := by
          ext R; simp only [mem_filter, mem_powerset]
          exact ⟨fun h => h.2, fun h => ⟨h.trans (hFsub a c hc), h⟩⟩
        rw [this]
        refine sum_congr rfl fun R hR => ?_
        have hRc := mem_powerset.mp hR
        have hcT := hFsub a c hc
        have e : (c \ R) ∪ ((T \ c)) = T \ R := by
          ext x; simp only [mem_union, mem_sdiff]
          constructor
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact ⟨hcT h1, h2⟩
            · exact ⟨h1, fun h => h2 (hRc h)⟩
          · rintro ⟨h1, h2⟩
            by_cases hx : x ∈ c
            · exact Or.inl ⟨hx, h2⟩
            · exact Or.inr ⟨h1, hx⟩
        have hdis : Disjoint (c \ R) (T \ c) :=
          disjoint_left.mpr fun x hx hx' => (mem_sdiff.mp hx').2 (mem_sdiff.mp hx).1
        rw [hg, dT_dT, if_pos hdis, e]
      rw [sum_congr rfl hdiag1, sum_comm]
      have hcount : ∀ R ∈ T.powerset, ∑ c ∈ F a, (if R ⊆ c then g R else 0) =
          ((F a).filter (fun c => R ⊆ c)).card • g R := by
        intro R _
        rw [← sum_filter, sum_const]
      rw [sum_congr rfl hcount, ← add_sum_erase _ _ (empty_mem_powerset T)]
      have hempty : ((F a).filter (fun c => (∅ : Finset σ) ⊆ c)).card • g ∅ = u * dT T v := by
        rw [filter_true_of_mem (fun c _ => empty_subset c), RYp_odd_nsmul (hFodd a), hg]
        simp only [sdiff_empty]
        rw [dT_empty]
      rw [hempty]
      have hrest : GoodP B d (∑ R ∈ T.powerset.erase ∅,
          ((F a).filter (fun c => R ⊆ c)).card • g R) := by
        refine GoodP.sum _ _ fun R hR => ?_
        have hRT := mem_powerset.mp (mem_of_mem_erase hR)
        have hRne : R.Nonempty := nonempty_of_ne_empty (ne_of_mem_erase hR)
        by_cases hRk : R.card < κ
        · rw [RYp_even_nsmul (hFpar a R hRT hRne hRk)]; exact GoodP.zero
        · refine GoodP.nsmul ?_ _
          refine (hgood u hu _ ?_).dT R
          rw [card_sdiff_of_subset hRT]
          omega
      have e : u * dT T v + (∑ R ∈ T.powerset.erase ∅,
          ((F a).filter (fun c => R ⊆ c)).card • g R) +
          (∑ c ∈ F a, ∑ c' ∈ (F a).erase c, dT c u * dT (T \ c') v) + u * dT T v =
          (∑ R ∈ T.powerset.erase ∅, ((F a).filter (fun c => R ⊆ c)).card • g R) +
          (∑ c ∈ F a, ∑ c' ∈ (F a).erase c, dT c u * dT (T \ c') v) := by
        have := RYp_add_self (u * dT T v)
        linear_combination this
      rw [e]
      exact hrest.add hoff
    · rw [if_neg haa, add_zero]
      exact GoodP.sum _ _ fun c hc => GoodP.sum _ _ fun c' hc' =>
        off a a' c hc c' hc' (Or.inl haa)

end Kintali
