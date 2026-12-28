import Kintali.Count

/-!
# Lemma 2.1: existence of the families `𝓕_a` ("Choose independent uniformly random linear maps")

For `κ ≥ 2`, `n ≤ 2^κ`, `T` with `|T| ≥ 64κ`, there are linear maps `Γ_a : F₂^κ → F₂^T`
(`a < n`) such that every directed difference of the supports of `Γ_a(z)`, `Γ_{a'}(z')`
(`z, z' ≠ 0`, `(a,z) ≠ (a',z')`) has more than `4κ` elements.  The paper's argument is a union
bound over pairs of Markov's inequality for `2^{-Z₀}`; here it is a count.  The families
`𝓕_a = {supp Γ_a(z) : z ≠ 0}` then have the properties used in `ext_algebra`.
-/

noncomputable section
namespace Kintali
open Finset

theorem dot_add_right {κ : ℕ} (x z z' : Fin κ → Bit) : dot x (z + z') = dot x z + dot x z' := by
  simp [dot, mul_add, sum_add_distrib]

section Union
variable {τ : Type} [Fintype τ] [DecidableEq τ] (κ n : ℕ)

/-- The random object: `n` linear maps `F₂^κ → F₂^τ`, as rows. -/
abbrev Rows := Fin n → τ → (Fin κ → Bit)

/-- The additive map `r ↦ (t ↦ (r_a(t)·z, r_{a'}(t)·z'))`. -/
def pairMap (a a' : Fin n) (z z' : Fin κ → Bit) : Rows (τ := τ) κ n →+ (τ → Bit × Bit) :=
  AddMonoidHom.mk' (fun r t => (dot (r a t) z, dot (r a' t) z')) (fun r r' => by
    funext t; simp [dot_add_left])

theorem pairMap_surj (a a' : Fin n) (z z' : Fin κ → Bit) (hz : z ≠ 0) (hz' : z' ≠ 0)
    (hne : (a, z) ≠ (a', z')) : Function.Surjective (pairMap (τ := τ) κ n a a' z z') := by
  classical
  intro s
  by_cases haa : a = a'
  · subst haa
    have hzz : z ≠ z' := fun h => hne (by rw [h])
    obtain ⟨e1, he1, he1'⟩ := exists_dot_pair hz hzz
    obtain ⟨e2, he2', he2⟩ := exists_dot_pair hz' (Ne.symm hzz)
    refine ⟨fun b t => if b = a then (s t).1 • e1 + (s t).2 • e2 else 0, ?_⟩
    funext t
    simp only [pairMap, AddMonoidHom.mk'_apply, if_true, dot_add_left, dot_smul_left,
      he1, he1', he2, he2', mul_one, mul_zero, add_zero, zero_add]
  · obtain ⟨e, he⟩ := exists_dot_single hz
    obtain ⟨e', he'⟩ := exists_dot_single hz'
    refine ⟨fun b t => if b = a then (s t).1 • e else if b = a' then (s t).2 • e' else 0, ?_⟩
    funext t
    simp only [pairMap, AddMonoidHom.mk'_apply, if_true, if_neg (Ne.symm haa),
      dot_smul_left, he, he', mul_one]

/-- The bad set for one pair. -/
def badSet (a a' : Fin n) (z z' : Fin κ → Bit) : Finset (Rows (τ := τ) κ n) :=
  univ.filter (fun r => (univ.filter (fun t =>
    pairMap (τ := τ) κ n a a' z z' r t = (1, 0))).card ≤ 4 * κ)

theorem badSet_card (a a' : Fin n) (z z' : Fin κ → Bit) (hz : z ≠ 0) (hz' : z' ≠ 0)
    (hne : (a, z) ≠ (a', z')) :
    (badSet (τ := τ) κ n a a' z z').card * 8 ^ Fintype.card τ ≤
      2 ^ (4 * κ) * 7 ^ Fintype.card τ * Fintype.card (Rows (τ := τ) κ n) := by
  classical
  have h1 := card_preimage_of_surj (pairMap (τ := τ) κ n a a' z z')
    (pairMap_surj κ n a a' z z' hz hz' hne)
    (univ.filter (fun s : τ → Bit × Bit => (univ.filter (fun t => s t = (1, 0))).card ≤ 4 * κ))
  have h2 := weight_bound (τ := τ) (4 * κ)
  have hc : Fintype.card (τ → Bit × Bit) = 4 ^ Fintype.card τ := by
    simp [Fintype.card_prod, ZMod.card]
  rw [hc] at h1
  have e8 : (8 : ℕ) ^ Fintype.card τ = 4 ^ Fintype.card τ * 2 ^ Fintype.card τ := by
    rw [← mul_pow]; norm_num
  have hb : badSet (τ := τ) κ n a a' z z' = univ.filter (fun g =>
      pairMap (τ := τ) κ n a a' z z' g ∈ univ.filter (fun s : τ → Bit × Bit =>
        (univ.filter (fun t => s t = (1, 0))).card ≤ 4 * κ)) := by
    ext r; simp [badSet]
  rw [hb, e8, ← mul_assoc, h1]
  calc _ = (univ.filter (fun s : τ → Bit × Bit =>
        (univ.filter (fun t => s t = (1, 0))).card ≤ 4 * κ)).card * 2 ^ Fintype.card τ *
          Fintype.card (Rows (τ := τ) κ n) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ h2

/-- There are rows for which no pair is bad. -/
theorem exists_good_rows (hκ : 1 ≤ κ) (hn : n ≤ 2 ^ κ) (hτ : 64 * κ ≤ Fintype.card τ) :
    ∃ r : Rows (τ := τ) κ n, ∀ a a' : Fin n, ∀ z z' : Fin κ → Bit, z ≠ 0 → z' ≠ 0 →
      (a, z) ≠ (a', z') → 4 * κ < (univ.filter (fun t =>
        dot (r a t) z = 1 ∧ dot (r a' t) z' = 0)).card := by
  classical
  let Ix := Fin n × (Fin κ → Bit)
  let P : Finset (Ix × Ix) := univ.filter (fun q => q.1.2 ≠ 0 ∧ q.2.2 ≠ 0 ∧ q.1 ≠ q.2)
  by_contra hcon
  push Not at hcon
  have hcov : (univ : Finset (Rows (τ := τ) κ n)) ⊆
      P.biUnion (fun q => badSet (τ := τ) κ n q.1.1 q.2.1 q.1.2 q.2.2) := by
    intro r _
    obtain ⟨a, a', z, z', hz, hz', hne, hle⟩ := hcon r
    refine mem_biUnion.mpr ⟨((a, z), (a', z')), mem_filter.mpr ⟨mem_univ _, hz, hz', hne⟩, ?_⟩
    simp only [badSet, mem_filter, mem_univ, true_and]
    convert hle using 3
    all_goals first | rfl | simp [pairMap, Prod.ext_iff]
  have hcard := (card_le_card hcov).trans card_biUnion_le
  rw [card_univ] at hcard
  have hP : P.card ≤ 2 ^ (4 * κ) := by
    calc P.card ≤ (univ : Finset (Ix × Ix)).card := card_le_card (filter_subset _ _)
      _ = (n * 2 ^ κ) * (n * 2 ^ κ) := by
          simp [Ix, Fintype.card_prod, Fintype.card_fun, ZMod.card]
      _ ≤ (2 ^ κ * 2 ^ κ) * (2 ^ κ * 2 ^ κ) := by
          have := Nat.mul_le_mul_right (2 ^ κ) hn
          exact Nat.mul_le_mul this this
      _ = 2 ^ (4 * κ) := by rw [← pow_add, ← pow_add]; congr 1; ring
  have hsum : (∑ q ∈ P, (badSet (τ := τ) κ n q.1.1 q.2.1 q.1.2 q.2.2).card) *
      8 ^ Fintype.card τ ≤ P.card * (2 ^ (4 * κ) * 7 ^ Fintype.card τ *
        Fintype.card (Rows (τ := τ) κ n)) := by
    rw [sum_mul]
    calc _ ≤ ∑ q ∈ P, 2 ^ (4 * κ) * 7 ^ Fintype.card τ * Fintype.card (Rows (τ := τ) κ n) :=
          sum_le_sum fun q hq => by
            obtain ⟨_, hz, hz', hne⟩ := mem_filter.mp hq
            exact badSet_card κ n _ _ _ _ hz hz' hne
      _ = _ := by rw [sum_const, smul_eq_mul]
  have hfin := final_ineq hκ hτ
  have hG : 0 < Fintype.card (Rows (τ := τ) κ n) := Fintype.card_pos
  have : Fintype.card (Rows (τ := τ) κ n) * 8 ^ Fintype.card τ <
      Fintype.card (Rows (τ := τ) κ n) * 8 ^ Fintype.card τ := by
    calc Fintype.card (Rows (τ := τ) κ n) * 8 ^ Fintype.card τ
        ≤ (∑ q ∈ P, (badSet (τ := τ) κ n q.1.1 q.2.1 q.1.2 q.2.2).card) *
            8 ^ Fintype.card τ := Nat.mul_le_mul_right _ hcard
      _ ≤ P.card * (2 ^ (4 * κ) * 7 ^ Fintype.card τ * Fintype.card (Rows (τ := τ) κ n)) :=
          hsum
      _ ≤ 2 ^ (4 * κ) * (2 ^ (4 * κ) * 7 ^ Fintype.card τ *
            Fintype.card (Rows (τ := τ) κ n)) := Nat.mul_le_mul_right _ hP
      _ = (2 ^ (8 * κ) * 7 ^ Fintype.card τ) * Fintype.card (Rows (τ := τ) κ n) := by
          rw [show 8 * κ = 4 * κ + 4 * κ by ring, pow_add]; ring
      _ < 8 ^ Fintype.card τ * Fintype.card (Rows (τ := τ) κ n) :=
          Nat.mul_lt_mul_of_pos_right hfin hG
      _ = _ := by ring
  exact lt_irrefl _ this

end Union

/-- A fiber of an additive map from `F₂^κ` to a space of fewer than `κ` bits has even size. -/
theorem even_fiber {κ : ℕ} {ρ : Type} [Fintype ρ] [DecidableEq ρ]
    (L : (Fin κ → Bit) →+ (ρ → Bit)) (hρ : Fintype.card ρ < κ) (y : ρ → Bit) :
    Even (univ.filter (fun z => L z = y)).card := by
  classical
  by_cases hy : ∃ z, L z = y
  · obtain ⟨z₀, rfl⟩ := hy
    set K := (univ.filter (fun z => L z = 0)).card with hK
    have hfib : ∀ y' ∈ univ.image L, (univ.filter (fun z => L z = y')).card = K := by
      intro y' hy'
      obtain ⟨z', _, rfl⟩ := mem_image.mp hy'
      exact AddMonoidHom.card_fiber_eq_of_mem_range L ⟨z', rfl⟩ ⟨0, map_zero L⟩
    have htot : 2 ^ κ = K * (univ.image L).card := by
      have := card_eq_sum_card_fiberwise (f := L) (s := (univ : Finset (Fin κ → Bit)))
        (t := univ.image L) (fun z _ => mem_image_of_mem L (mem_univ z))
      rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at this
      have h2 : ∀ y' ∈ univ.image L,
          ({a ∈ (univ : Finset (Fin κ → Bit)) | L a = y'}).card = K := fun y' hy' => hfib y' hy'
      rw [this, sum_congr rfl h2, sum_const, smul_eq_mul, mul_comm]
    have himg : (univ.image L).card < 2 ^ κ := by
      calc (univ.image L).card ≤ Fintype.card (ρ → Bit) := card_le_univ _
        _ = 2 ^ Fintype.card ρ := by rw [Fintype.card_fun, ZMod.card]
        _ < 2 ^ κ := Nat.pow_lt_pow_right (by norm_num) hρ
    have hdvd : K ∣ 2 ^ κ := ⟨_, htot⟩
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
    rw [AddMonoidHom.card_fiber_eq_of_mem_range L ⟨z₀, rfl⟩ ⟨0, map_zero L⟩, ← hK, hj]
    rcases j with _ | j
    · rw [hj, pow_zero, one_mul] at htot; omega
    · exact ⟨2 ^ j, by ring⟩
  · push Not at hy
    rw [filter_false_of_mem (fun z _ => hy z), card_empty]
    exact ⟨0, rfl⟩

variable {σ : Type} [DecidableEq σ]

/-- **The families of Lemma 2.1, step "Extending the derivative orders".** -/
theorem families_exist (κ n : ℕ) (hκ : 2 ≤ κ) (hn : n ≤ 2 ^ κ) (T : Finset σ)
    (hT : 64 * κ ≤ T.card) :
    ∃ F : Fin n → Finset (Finset σ),
      (∀ a, ∀ c ∈ F a, c ⊆ T) ∧
      (∀ a, ∀ c ∈ F a, κ ≤ c.card) ∧
      (∀ a a', ∀ c ∈ F a, ∀ c' ∈ F a', (a ≠ a' ∨ c ≠ c') → 4 * κ < (c' \ c).card) ∧
      (∀ a, Odd (F a).card) ∧
      (∀ a, ∀ R ⊆ T, R.Nonempty → R.card < κ → Even ((F a).filter (fun c => R ⊆ c)).card) := by
  classical
  obtain ⟨r, hr⟩ := exists_good_rows (τ := T) κ n (by omega) hn (by simpa using hT)
  let cs : Fin n → (Fin κ → Bit) → Finset σ := fun a z =>
    (univ.filter (fun t : T => dot (r a t) z = 1)).map (Function.Embedding.subtype _)
  have mem_cs : ∀ a z x, x ∈ cs a z ↔ ∃ hx : x ∈ T, dot (r a ⟨x, hx⟩) z = 1 := by
    intro a z x
    simp [cs]
  have hsub : ∀ a z, cs a z ⊆ T := fun a z x hx => ((mem_cs a z x).mp hx).1
  have hdiff : ∀ a a' z z', z ≠ 0 → z' ≠ 0 → (a, z) ≠ (a', z') →
      4 * κ < (cs a' z' \ cs a z).card := by
    intro a a' z z' hz hz' hne
    have := hr a' a z' z hz' hz (Ne.symm hne)
    have e : cs a' z' \ cs a z = (univ.filter (fun t : T =>
        dot (r a' t) z' = 1 ∧ dot (r a t) z = 0)).map (Function.Embedding.subtype _) := by
      ext x
      simp only [mem_sdiff, mem_cs, mem_map, mem_filter, mem_univ, true_and,
        Function.Embedding.coe_subtype]
      constructor
      · rintro ⟨⟨hx, h1⟩, h2⟩
        refine ⟨⟨x, hx⟩, ⟨h1, ?_⟩, rfl⟩
        rcases bit01 (dot (r a ⟨x, hx⟩) z) with h | h
        · exact h
        · exact absurd ⟨hx, h⟩ h2
      · rintro ⟨⟨x, hx⟩, ⟨h1, h2⟩, rfl⟩
        refine ⟨⟨hx, h1⟩, ?_⟩
        rintro ⟨_, h3⟩
        rw [h2] at h3; exact absurd h3 (by decide)
    rw [e, card_map]
    exact this
  let NZ : Finset (Fin κ → Bit) := univ.filter (fun z => z ≠ 0)
  have hinj : ∀ a, Set.InjOn (cs a) NZ := by
    intro a z hz z' hz' heq
    by_contra hne
    have := hdiff a a z z' (mem_filter.mp hz).2 (mem_filter.mp hz').2
      (fun h => hne (Prod.mk.inj h).2)
    rw [heq, sdiff_self] at this
    simp at this
  have hNZcard : NZ.card = 2 ^ κ - 1 := by
    simp only [NZ, filter_ne', card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fun,
      ZMod.card, Fintype.card_fin]
  refine ⟨fun a => NZ.image (cs a), ?_, ?_, ?_, ?_, ?_⟩
  · intro a c hc
    obtain ⟨z, _, rfl⟩ := mem_image.mp hc
    exact hsub a z
  · intro a c hc
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hc
    have h2 : 1 < NZ.card := by
      rw [hNZcard]
      have : 4 ≤ 2 ^ κ := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ κ := Nat.pow_le_pow_right (by norm_num) hκ
      omega
    obtain ⟨z', hz', hne⟩ := exists_mem_ne h2 z
    have := hdiff a a z' z (mem_filter.mp hz').2 (mem_filter.mp hz).2
      (fun h => hne (Prod.mk.inj h).2)
    have := card_le_card (sdiff_subset (s := cs a z) (t := cs a z'))
    omega
  · intro a a' c hc c' hc' hne
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hc
    obtain ⟨z', hz', rfl⟩ := mem_image.mp hc'
    refine hdiff a a' z z' (mem_filter.mp hz).2 (mem_filter.mp hz').2 ?_
    intro h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rcases hne with h' | h'
    · exact h' rfl
    · exact h' rfl
  · intro a
    rw [card_image_of_injOn (hinj a), hNZcard]
    have : 2 ≤ 2 ^ κ := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ κ := Nat.pow_le_pow_right (by norm_num) (by omega)
    obtain ⟨k, hk⟩ : Even (2 ^ κ) := (Nat.even_pow' (by omega)).mpr even_two
    exact ⟨k - 1, by omega⟩
  · intro a R hRT hRne hRk
    rw [filter_image, card_image_of_injOn ((hinj a).mono (filter_subset _ _))]
    let L : (Fin κ → Bit) →+ (R → Bit) :=
      AddMonoidHom.mk' (fun z x => dot (r a ⟨x.1, hRT x.2⟩) z) (fun z z' => by
        funext x; simp [dot_add_right])
    have heq : NZ.filter (fun z => R ⊆ cs a z) = univ.filter (fun z => L z = fun _ => 1) := by
      ext z
      simp only [NZ, mem_filter, mem_univ, true_and, L, AddMonoidHom.mk'_apply]
      constructor
      · rintro ⟨_, h⟩
        funext x
        obtain ⟨_, h'⟩ := (mem_cs a z x).mp (h x.2)
        exact h'
      · intro h
        refine ⟨?_, fun x hx => (mem_cs a z x).mpr ⟨hRT hx, ?_⟩⟩
        · rintro rfl
          obtain ⟨x, hx⟩ := hRne
          have := congrFun h ⟨x, hx⟩
          simp [dot_zero_right] at this
        · exact congrFun h ⟨x, hx⟩
    rw [heq]
    exact even_fiber L (by simpa using hRk) _

end Kintali
