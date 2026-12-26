/-
  The PA-total function can be taken to compute the FIRST actual error.
  This is an equivalence in the metatheory. Correctness is required in ℕ.
-/
import OwnIndex
namespace PNPProvability
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped Classical

noncomputable def scan (E : ℕ → ℕ → Prop) (m n : ℕ) : ℕ :=
  n.rec (motive := fun _ => ℕ) 0 (fun i a => if E m a then a else i + 1)

theorem scan_pr {E : ℕ → ℕ → Prop} (h : PrimrecPred fun p : ℕ × ℕ => E p.1 p.2) :
    Primrec₂ (scan E) := by
  apply Primrec.nat_rec (g := fun m p => if E m p.2 then p.2 else p.1 + 1)
    (Primrec.const 0)
  have hp : PrimrecPred (fun p : ℕ × ℕ × ℕ => E p.1 p.2.2) :=
    h.comp (Primrec.pair Primrec.fst (Primrec.snd.comp Primrec.snd))
  exact (Primrec.ite hp (Primrec.snd.comp Primrec.snd)
    (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))).to₂

lemma scan_spec (E : ℕ → ℕ → Prop) (m n : ℕ) :
    scan E m n ≤ n ∧ (∀ i < scan E m n, ¬ E m i) ∧
      (¬ E m (scan E m n) → scan E m n = n) := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    have he : scan E m (n+1) = if E m (scan E m n) then scan E m n else n+1 := rfl
    rw [he]
    split
    · rename_i hx
      exact ⟨ih.1.trans (Nat.le_succ _), ih.2.1, fun h => False.elim (h hx)⟩
    · rename_i hx
      refine ⟨le_rfl, fun i hi => ?_, fun _ => rfl⟩
      have ha := ih.2.2 hx
      by_cases h : i = scan E m n
      · exact h.symm ▸ hx
      · exact ih.2.1 i (by omega)

lemma scan_first {E : ℕ → ℕ → Prop} {m n : ℕ} (he : ∃ i ≤ n, E m i) :
    E m (scan E m n) ∧ ∀ i < scan E m n, ¬ E m i := by
  obtain ⟨i, hi, hei⟩ := he
  obtain ⟨_, hprev, hz⟩ := scan_spec E m n
  refine ⟨?_, hprev⟩
  by_contra h
  by_cases h' : i = scan E m n
  · exact h (h' ▸ hei)
  · have := hz h
    exact hprev i (by omega) hei

theorem scan_total {E : ℕ → ℕ → Prop} (h : PrimrecPred fun p : ℕ × ℕ => E p.1 p.2)
    {f : NumFun} (hf : PT f) : PT (fun v => scan E (v 0) (f v)) := by
  let g : List.Vector ℕ 2 → ℕ := fun v => scan E (v.get 0) (v.get 1)
  have hg : Primrec g :=
    (scan_pr h).comp (Primrec.vector_get.comp .id (.const 0))
      (Primrec.vector_get.comp .id (.const 1))
  have pg := (provablyTotal_of_primrec hg).mono
    (inferInstance : (𝗜𝚺₁ : ArithmeticTheory) ⪯ 𝗣𝗔)
  have pid : PT (fun v => v 0) := by
    have hp : Primrec (fun v : List.Vector ℕ 1 => v.get 0) :=
      Primrec.vector_get.comp .id (.const 0)
    simpa [PT, List.Vector.get_ofFn] using (provablyTotal_of_primrec hp).mono
      (inferInstance : (𝗜𝚺₁ : ArithmeticTheory) ⪯ 𝗣𝗔)
  let a : Fin 2 → NumFun := ![fun v => v 0, f]
  have hall : ∀ i, PT (a i) := by
    intro i
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · exact pid
    · exact hf
  simpa [PT, g, List.Vector.get_ofFn, a] using pg.comp (h := a) hall

theorem first_failure_iff {E : ℕ → ℕ → Prop} (h : PrimrecPred fun p : ℕ × ℕ => E p.1 p.2) :
    BDHCondition E ↔ ∃ g : NumFun, PT g ∧ ∀ m, E m (g ![m]) ∧ ∀ i < g ![m], ¬ E m i := by
  rw [pointwise_iff]
  constructor
  · rintro ⟨f, hf, hb⟩
    exact ⟨_, scan_total h hf, fun m => scan_first (hb m)⟩
  · rintro ⟨g, hg, hb⟩
    exact ⟨g, hg, fun m => ⟨_, le_rfl, (hb m).1⟩⟩

theorem actual_first_failure :
    (PAall ⊢ ∼sentenceA) ↔ ∃ g : NumFun, PT g ∧
      ∀ m, ErrSAT2 m (g ![m]) ∧ ∀ i < g ![m], ¬ ErrSAT2 m i :=
  negative_sentence.trans (infinite_iff.trans (bdh_b.trans (first_failure_iff errSAT2_primrec)))

end PNPProvability

#print axioms PNPProvability.scan_pr
#print axioms PNPProvability.scan_spec
#print axioms PNPProvability.scan_first
#print axioms PNPProvability.scan_total
#print axioms PNPProvability.first_failure_iff
#print axioms PNPProvability.actual_first_failure
