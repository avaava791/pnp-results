/-
  A control for the provability criterion. The constructed predicates
  depend on a finite rectangle and are not the actual SAT error predicate.
-/
import BDHOrdinal

namespace PNPProvability.Boundary
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment ONote
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.OrdinalNotation

/-- Totality of each fixed level cannot be made uniform at the diagonal. -/
theorem no_diagonal_bound :
    ¬ ∃ f : NumFun, PT f ∧ ∀ k, fastGrowingε₀ k ≤ f ![k] := by
  rintro ⟨f, hf, hf'⟩
  let E : ℕ → ℕ → Prop := fun m N ↦ fastGrowingε₀ m ≤ N
  have he : BDHCondition E :=
    pointwise_iff.mpr ⟨f, hf, fun m ↦ ⟨_, le_rfl, hf' m⟩⟩
  obtain ⟨o, ho, M, hb⟩ := (codeBound_iff_condition E).mpr he
  obtain ⟨p, hp⟩ := fastGrowing_lt_fastGrowingε₀ o ho
  obtain ⟨N, hn, he'⟩ := hb (max M p) (le_max_left _ _) _ le_rfl
  exact (hp _ (le_max_right _ _)).not_ge (le_trans he' hn)

theorem no_diagonal_total : ¬ PT (fun v ↦ fastGrowingε₀ (v 0)) :=
  fun h ↦ no_diagonal_bound ⟨_, h, fun _ ↦ le_rfl⟩

def towerCode (n : ℕ) := OrdinalNotation.encode (ONote.tower n)

lemma tower_pr : Primrec towerCode := by
  let bump : ℕ → ℕ := fun t ↦ Nat.pair t (Nat.pair 0 0) + 1
  have hb : Primrec bump := Primrec.succ.comp (Primrec₂.natPair.comp .id (.const _))
  have h : Primrec (fun n : ℕ ↦ bump^[n] 0) :=
    Primrec.nat_iterate .id (.const _) (hb.comp Primrec.snd).to₂
  apply h.of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold towerCode
    rw [ONote.tower_succ]
    rfl

theorem diagonal_computable : Computable fastGrowingε₀ := by
  have hRe : REPred fun p : ℕ × ℕ ↦
      fastGrowingDef.val.Eval
        (p.2 ::ᵥ towerCode p.1 ::ᵥ p.1 ::ᵥ List.Vector.nil : List.Vector ℕ 3).get Empty.elim :=
    (sigma1_re Empty.elim fastGrowingDef.sigma_prop).comp
      (Primrec.to_comp <| Primrec.vector_cons.comp .snd
        (Primrec.vector_cons.comp (tower_pr.comp .fst)
          (Primrec.vector_cons.comp .fst (.const List.Vector.nil))))
  apply ComputablePred.of_graph_rePred
  apply hRe.of_eq
  intro p
  have eq : (ℕ ⊧/![p.2, towerCode p.1, p.1] fastGrowingDef.val) ↔ p.2 = fastGrowingε₀ p.1 := by
    rw [fastGrowing_defined.iff]
    simpa [quote_def, towerCode, ONote.tower, fastGrowingε₀] using
      (fastGrowing_quote_iff (V := ℕ) (ONote.tower p.1) p.1 (y := p.2))
  simpa [List.Vector.cons_get] using eq

open Nat.Partrec

theorem diagonal_code : ∃ c : Code, ∀ m, c.eval m = Part.some (fastGrowingε₀ m) := by
  obtain ⟨c,hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp diagonal_computable.partrec)
  exact ⟨c, fun m ↦ congrFun hc m⟩

/-- Finite tests can be preserved by reserving a complete initial rectangle.
Elsewhere the witness must pay for both time and output. -/
def Late (c : Code) (m N : ℕ) : Prop :=
  (Code.evaln N c m).getD (N+1) ≤ N

theorem late_pr (c : Code) : PrimrecPred (fun p : ℕ × ℕ ↦ Late c p.1 p.2) := by
  have hv : Primrec (fun p : ℕ × ℕ ↦ Code.evaln p.2 c p.1) :=
    Code.primrec_evaln.comp (Primrec.pair (Primrec.pair .snd (.const c)) .fst)
  exact Primrec.nat_le.comp (Primrec.option_getD.comp hv (Primrec.succ.comp .snd)) .snd

lemma late_large {c : Code} (hc : ∀ m, c.eval m = Part.some (fastGrowingε₀ m))
    {m N : ℕ} (h : Late c m N) : fastGrowingε₀ m ≤ N := by
  unfold Late at h
  cases e : Code.evaln N c m with
  | none => simp [e] at h
  | some y =>
    have hm : y ∈ c.eval m := Code.evaln_sound e
    rw [hc, Part.mem_some_iff] at hm
    simpa [e, hm] using h

lemma late_exists {c : Code} (hc : ∀ m, c.eval m = Part.some (fastGrowingε₀ m))
    (B m : ℕ) : ∃ N ≥ B, Late c m N := by
  obtain ⟨t,ht⟩ := Code.evaln_complete.mp (show fastGrowingε₀ m ∈ c.eval m by simp [hc])
  let N := max B (max t (fastGrowingε₀ m))
  have e : Code.evaln N c m = some (fastGrowingε₀ m) :=
    Code.evaln_mono (le_trans (le_max_left _ _) (le_max_right _ _)) ht
  exact ⟨N, le_max_left _ _, by
    rw [Late,e,Option.getD_some]
    exact le_trans (le_max_right _ _) (le_max_right _ _)⟩

abbrev Error := ℕ → ℕ → Prop
abbrev PR (E : Error) := PrimrecPred fun p : ℕ × ℕ ↦ E p.1 p.2

def Agrees (B : ℕ) (E : Error) : Prop :=
  ∀ m < B, ∀ N < B, E m N ↔ ErrSAT2 m N

/-- Hide a primitive recursive relation outside of the square m,N < B. -/
def splice (B : ℕ) (R : Error) (m N : ℕ) : Prop :=
  ((m < B ∧ N < B) ∧ ErrSAT2 m N) ∨ (¬(m < B ∧ N < B) ∧ R m N)

lemma splice_pr (B : ℕ) {R : Error} (h : PR R) : PR (splice B R) := by
  have a : PrimrecPred fun p : ℕ × ℕ ↦ p.1 < B ∧ p.2 < B :=
    (Primrec.nat_lt.comp .fst (.const B)).and (Primrec.nat_lt.comp .snd (.const B))
  exact (a.and errSAT2_primrec).or (a.not.and h)

lemma agrees (B : ℕ) (R : Error) : Agrees B (splice B R) :=
  fun _ hm _ hn ↦ by simp [splice, hm, hn]

theorem independent_control (B : ℕ) :
    ∃ E : Error, ∃ h : PR E, Agrees B E ∧ (∀ m, ∃ N, E m N) ∧
      ¬ PA1Provable (sentenceAOf E h) ∧ ¬ PA1Provable (sentenceDOf E h) := by
  obtain ⟨c,hc⟩ := diagonal_code
  let E := splice B (Late c)
  have pr : PR E := splice_pr B (late_pr c)
  have truth : ∀ m, ∃ N, E m N := by
    intro m
    obtain ⟨N, hN, h⟩ := late_exists hc B m
    exact ⟨N, Or.inr ⟨fun h' ↦ hN.not_gt h'.2, h⟩⟩
  refine ⟨E, pr, agrees B _, truth, ?_, ?_⟩
  · intro hp
    obtain ⟨m, h⟩ := (models_sentenceAOf_iff E pr).mp hp.sound
    obtain ⟨N,hN⟩ := truth m
    exact h N hN
  · intro hp
    obtain ⟨o, ho, M, hb⟩ := (bdh_d_iff_of E pr).mp hp
    obtain ⟨p,hp'⟩ := fastGrowing_lt_fastGrowingε₀ o ho
    let k := max M (max p B)
    have hk : B ≤ k := le_trans (le_max_right _ _) (le_max_right _ _)
    obtain ⟨N,hn,h⟩ := hb k (le_max_left _ _) k le_rfl
    rcases h with ⟨⟨hbad,_⟩,_⟩ | ⟨_, hl⟩
    · exact hk.not_gt hbad
    exact (hp' k (le_trans (le_max_left _ _) (le_max_right _ _))).not_ge
      ((late_large hc hl).trans hn)

theorem positive_control (B : ℕ) :
    ∃ E : Error, ∃ h : PR E, Agrees B E ∧ PA1Provable (sentenceAOf E h) := by
  let R : Error := fun m _ ↦ m < m
  have pr : PR R := Primrec.nat_lt.comp .fst .fst
  refine ⟨splice B R, splice_pr B pr, agrees B _, bdh_a_of _ _ ⟨B, ?_⟩⟩
  intro N
  simp [splice,R]

theorem negative_control (B : ℕ) :
    ∃ E : Error, ∃ h : PR E, Agrees B E ∧ PA1Provable (sentenceDOf E h) := by
  let R : Error := fun m _ ↦ m ≤ m
  have pr : PR R := Primrec.nat_le.comp .fst .fst
  refine ⟨splice B R, splice_pr B pr, agrees B _, (bdh_d_iff_of _ _).mpr ?_⟩
  refine ⟨0, ONote.NF.zero, B, fun k hk m _ ↦ ⟨B, hk.trans (ONote.le_fastGrowing _ _), ?_⟩⟩
  simp [splice,R]

end PNPProvability.Boundary

#print axioms PNPProvability.Boundary.no_diagonal_bound
#print axioms PNPProvability.Boundary.no_diagonal_total
#print axioms PNPProvability.Boundary.tower_pr
#print axioms PNPProvability.Boundary.diagonal_computable
#print axioms PNPProvability.Boundary.diagonal_code
#print axioms PNPProvability.Boundary.late_pr
#print axioms PNPProvability.Boundary.late_large
#print axioms PNPProvability.Boundary.late_exists
#print axioms PNPProvability.Boundary.splice_pr
#print axioms PNPProvability.Boundary.agrees
#print axioms PNPProvability.Boundary.independent_control
#print axioms PNPProvability.Boundary.positive_control
#print axioms PNPProvability.Boundary.negative_control
