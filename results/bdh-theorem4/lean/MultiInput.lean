/-
  Primitive recursion for the typed input word of the CSLib machine and
  for the answer bit used in checking it.  The primitive recursion here
  is external to the clock of the machine being tested.
-/
import TypedCNF

namespace MultiBridge
open PNPProvability

private theorem read_bit_pr : Primrec₂ Nat.testBit := by
  have h : Primrec (fun p : ℕ × ℕ => decide (p.1 / 2 ^ p.2 % 2 = 1)) :=
    (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.nat_div.comp Primrec.fst
      (primrec_pow.comp (Primrec.const 2) Primrec.snd)) (Primrec.const 2))
      (Primrec.const 1)).decide
  exact h.to₂.of_eq fun n i => by simp only [Nat.testBit_eq_decide_div_mod_eq]

private theorem bits_pr : Primrec Nat.bits := by
  refine (Primrec.list_map (Primrec.list_range.comp primrec_size) read_bit_pr).of_eq ?_
  intro n
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n h ih =>
    have hn : Nat.bit b n ≠ 0 := by simpa [Nat.bit_eq_zero_iff]
    rw [Nat.size_bit hn, Nat.bits_append_bit _ _ h, List.range_succ_eq_map,
      List.map_cons, Nat.testBit_bit_zero, List.map_map]
    simp only [Function.comp_def, Nat.testBit_bit_succ, ih]

private theorem frame_pr : Primrec PNP.frame := by
  have h : Primrec (fun b : Bool => [true,b]) := Primrec.dom_bool _
  exact Primrec.list_concat.comp
    (Primrec.list_flatMap (f := fun w : List Bool => w) Primrec.id
      (h.comp₂ Primrec₂.right)) (Primrec.const false)

private theorem many_pr {α : Type} [Primcodable α] {e : α → List Bool}
    (he : Primrec e) : Primrec (PNP.many e) :=
  Primrec.list_flatMap (f := fun xs : List α => xs) Primrec.id
    ((frame_pr.comp he).comp₂ Primrec₂.right)

private theorem lit_pr : Primrec PNP.lit :=
  Primrec.list_concat.comp (frame_pr.comp (bits_pr.comp Primrec.fst)) Primrec.snd

private theorem unpack_pr : Primrec TypedCNF.unpack := by
  have h : Primrec (fun n : ℕ => decide (n % 2 = 0)) :=
    (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))
      (Primrec.const 0)).decide
  exact Primrec.pair (Primrec.nat_div.comp Primrec.id (Primrec.const 2)) h

theorem decode_pr : Primrec TypedCNF.decode := by
  have h : Primrec (List.map TypedCNF.unpack) :=
    Primrec.list_map (f := fun xs : List ℕ => xs) Primrec.id
      (unpack_pr.comp₂ Primrec₂.right)
  exact Primrec.list_map primrec_cnf2 (h.comp₂ Primrec₂.right)

/-- The actual binary word passed to the multi-tape machine. -/
theorem input_pr : Primrec (fun N : ℕ => PNP.encodeCNF (TypedCNF.decode N)) :=
  (many_pr (many_pr lit_pr)).comp decode_pr

/-- The answer specification, via the verified finite-assignment characterization. -/
theorem sat_pr : Primrec (fun N : ℕ => PNP.satBit (TypedCNF.decode N)) := by
  refine primrecPred_satBits2.decide.of_eq ?_
  intro N
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff, PNP.satBit_true, TypedCNF.sat_decode, satisfiable_iff_satBits]

end MultiBridge
