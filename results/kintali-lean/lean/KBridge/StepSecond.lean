import KBridge.StepLabels

/-!
# The inductive step: the second sum (lines 1020-1048), for concrete labels

* `exists_good_beta`: an occurrence whose slots all differ is assigned a point `β ∈ 𝒵` where
  every slot difference stays nonzero as a tuple in `X, Y` (`J = R(R-1)+1`).
* `V`: the projected teams `V_l(β, sb)`; `V_nonempty`; the named player
  `(c, (ζ_j(c,Y,Z))_j)` lies in `V_{θ(c)_β}(β, ζ(X,Y,β))`.
* `projected_bad`: outside at most `|M| (d - 1)` names `l`, every member of `V_l(β, sb)` lies in
  each team `U_{b_S}(S, ζ'|_S)` that the product needs. The set of names depends only on
  `β, sb, ζ'` and the matching, not on the target.
-/

noncomputable section
namespace KBridge.Step
open Finset Polynomial NC1 NC1.Level

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {d R κ : ℕ}

/-- The slot `S` of `ζ` and `ζ'` still differs at `Z = β`, as a tuple in `X, Y`. -/
def Differs (S : Finset (Fin κ)) (sb : Fin κ → Fin d → Fin R → K) (ζ' : Fin κ → C3 K d R)
    (β : K) : Prop :=
  ∃ j ∈ S, sb j ≠ projZ (ζ' j) β

/-- **Choosing `β`** (lines 1022-1025). -/
theorem exists_good_beta (hR : 1 ≤ R) (Z : Finset K) (M : Finset (Finset (Fin κ)))
    (hZ : Z.card = R * (R - 1) + 1) (hM : M.card = R) (ζ ζ' : Fin κ → C3 K d R)
    (hdiff : ∀ S ∈ M, ¬ ∀ j ∈ S, ζ' j = ζ j) :
    ∃ β ∈ Z, ∀ S ∈ M, Differs S (fun j => projZ (ζ j) β) ζ' β := by
  classical
  have hw : ∀ S ∈ M, ∃ w : K[X], w ≠ 0 ∧ w.natDegree ≤ R - 1 ∧
      ∀ β, w.eval β ≠ 0 → Differs S (fun j => projZ (ζ j) β) ζ' β := by
    intro S hS
    have h := hdiff S hS
    push Not at h
    obtain ⟨j, hj, hne⟩ := h
    obtain ⟨i, k, hik⟩ : ∃ i k, (fun l => ζ j i k l - ζ' j i k l) ≠ 0 := by
      by_contra hc; push Not at hc
      exact hne (funext fun i => funext fun k => funext fun l => by
        have := congrFun (hc i k) l; simp only [Pi.zero_apply, sub_eq_zero] at this
        first | exact this.symm | exact this)
    refine ⟨pY fun l => ζ j i k l - ζ' j i k l, fun h0 => hik (pY_eq_zero.mp h0),
      Nat.le_sub_one_of_lt (natDegree_pY_lt (by omega) _), fun β hβ => ⟨j, hj, fun he => hβ ?_⟩⟩
    have := congrFun (congrFun he i) k
    simp only [projZ] at this
    rw [eval_pY]
    simp only [sub_mul, Finset.sum_sub_distrib, this, sub_self]
  choose! w hw0 hwdeg hwit using hw
  obtain ⟨β, hβ, h⟩ := assignBeta M R Z hM hZ w hw0 hwdeg
  exact ⟨β, hβ, fun S hS => hwit S hS β (h S hS)⟩

/-- The projected team `V_l(β, sb)`: first labels named `l` by `θ(c)_β`, labels agreeing with
`sb` at `Z = β`. -/
def V {Zi Ul : Type} [DecidableEq Ul] (θ : K → Zi → Ul) (zβ : Zi → K) (β : Zi)
    (sb : Fin κ → Fin d → Fin R → K) (l : Ul) : Finset (PL K κ R) := by
  classical
  exact univ.filter fun p => θ p.1 β = l ∧ ∀ j, fS (p.2 j) (zβ β) = pYX (sb j) p.1

theorem mem_V {Zi Ul : Type} [DecidableEq Ul] {θ : K → Zi → Ul} {zβ : Zi → K} {β : Zi}
    {sb : Fin κ → Fin d → Fin R → K} {l : Ul} {p : PL K κ R} :
    p ∈ V θ zβ β sb l ↔ θ p.1 β = l ∧ ∀ j, fS (p.2 j) (zβ β) = pYX (sb j) p.1 := by
  classical
  unfold V; simp

/-- The player `(c, (ζ_j(c, Y, Z))_j)`. -/
def named (ζ : Fin κ → C3 K d R) (c : K) : PL K κ R :=
  (c, fun j k l => ∑ i, ζ j i k l * c ^ (i : ℕ))

theorem named_mem_V {Zi Ul : Type} [DecidableEq Ul] (θ : K → Zi → Ul) (zβ : Zi → K) (β : Zi)
    (ζ : Fin κ → C3 K d R) (c : K) :
    named ζ c ∈ V θ zβ β (fun j => projZ (ζ j) (zβ β)) (θ c β) := by
  rw [mem_V]
  refine ⟨rfl, fun j => ?_⟩
  show fS (fun k l => ∑ i, ζ j i k l * c ^ (i : ℕ)) (zβ β) = pYX (projZ (ζ j) (zβ β)) c
  rw [← sS_eq_pYX]
  unfold fS sS
  congr 1; funext k
  rw [Finset.sum_comm]; simp only [Finset.sum_mul]

theorem V_nonempty {Zi Ul : Type} [DecidableEq Ul] (hR : 1 ≤ R) (θ : K → Zi → Ul)
    (onto : Function.Surjective θ) (zβ : Zi → K) (β : Zi) (sb : Fin κ → Fin d → Fin R → K)
    (l : Ul) : (V θ zβ β sb l).Nonempty := by
  obtain ⟨c, hc⟩ := onto (fun _ => l)
  refine ⟨(c, fun j k l' => if (l' : ℕ) = 0 then ∑ i, sb j i k * c ^ (i : ℕ) else 0), ?_⟩
  rw [mem_V]
  refine ⟨congrFun hc β, fun j => ?_⟩
  unfold fS pYX
  congr 1; funext k
  rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin R)]
  · simp
  · intro l' _ hl'
    show (if (l' : ℕ) = 0 then _ else 0) * _ = 0
    rw [if_neg (fun h => hl' (Fin.ext h)), zero_mul]
  · simp

/-- **The miss bound for the products assigned to `β`** (lines 1031-1040). -/
theorem projected_bad {Zi Ul : Type} [DecidableEq Ul] (hR : 1 ≤ R) (θ : K → Zi → Ul)
    (zβ : Zi → K) (β : Zi) (Z : Finset K) (hβZ : zβ β ∈ Z)
    (sb : Fin κ → Fin d → Fin R → K) (ζ' : Fin κ → C3 K d R) (M : Finset (Finset (Fin κ)))
    (hgood : ∀ S ∈ M, Differs S sb ζ' (zβ β)) :
    ∃ Bad : Finset Ul, Bad.card ≤ M.card * (d - 1) ∧
      ∀ (b : Finset (Fin κ) → K) (s : Finset (Fin κ) → Fin κ → C3 K d R),
        (∀ S ∈ M, ∀ j ∈ S, s S j = ζ' j) →
        (∀ S ∈ M, ∀ j ∈ S, ∀ c, (pYX (sb j) c).eval (b S) = (sS (ζ' j) c (zβ β)).eval (b S)) →
        ∀ l ∉ Bad, ∀ S ∈ M, V θ zβ β sb l ⊆ U Z S (s S) (b S) := by
  classical
  have hw : ∀ S ∈ M, ∃ w : K[X], w ≠ 0 ∧ w.natDegree ≤ d - 1 ∧
      ∀ c, w.eval c ≠ 0 → ∃ j ∈ S, pYX (sb j) c - sS (ζ' j) c (zβ β) ≠ 0 := by
    intro S hS
    obtain ⟨j, hj, hne⟩ := hgood S hS
    obtain ⟨k, hk⟩ : ∃ k, (fun i => sb j i k - projZ (ζ' j) (zβ β) i k) ≠ 0 := by
      by_contra hc; push Not at hc
      exact hne (funext fun i => funext fun k => by
        have := congrFun (hc k) i; simp only [Pi.zero_apply, sub_eq_zero] at this
        exact this)
    have hd : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h | h
      · subst h; exact absurd (_root_.funext fun i : Fin 0 => Fin.elim0 i) hk
      · exact h
    refine ⟨pY fun i => sb j i k - projZ (ζ' j) (zβ β) i k, fun h0 => hk (pY_eq_zero.mp h0),
      Nat.le_sub_one_of_lt (natDegree_pY_lt hd _), fun c hc => ⟨j, hj, fun he => hc ?_⟩⟩
    have := congrArg (fun p => p.coeff k) he
    simp only [coeff_sub, coeff_zero] at this
    rw [sS_eq_pYX, pYX, pYX, coeff_pY, coeff_pY] at this
    rw [eval_pY]
    simp only [sub_mul, Finset.sum_sub_distrib]
    exact this
  choose! w hw0 hwdeg hwit using hw
  obtain ⟨Bad, small, good⟩ := Teams.missed (I := {S // S ∈ M})
    (fun S => w S.1) (fun c => θ c β) (d - 1) (fun S => hw0 S.1 S.2) (fun S => hwdeg S.1 S.2)
  refine ⟨Bad, by rwa [Fintype.card_coe] at small, fun b s hs hkey l hl S hS p hp => ?_⟩
  rw [mem_V] at hp
  obtain ⟨hθ, hf⟩ := hp
  obtain ⟨j, hj, hne⟩ := hwit S hS p.1 (good l hl p.1 hθ ⟨S, hS⟩)
  rw [mem_U]
  have e : (fun j : {j // j ∈ S} => sS (s S j.1)) = fun j => sS (ζ' j.1) := by
    funext j; rw [hs S hS j.1 j.2]
  rw [e]
  exact Slots.projected Z (fun (i : {j // j ∈ S}) c _ => pYX (sb i.1) c)
    (fun i => sS (ζ' i.1)) (b S) p.1 (zβ β) hβZ (fun i => fS (p.2 i.1)) (fun i => hf i.1)
    ⟨⟨j, hj⟩, hne⟩ (fun i => hkey S hS i.1 i.2 p.1)

end KBridge.Step
