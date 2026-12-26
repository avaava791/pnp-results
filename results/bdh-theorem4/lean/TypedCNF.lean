/-
  Typed formulas from the proof-existence project vs. the actual BDH decoder.
  Plain semantics and lengths only. No machine-time cost is implicit.
-/
import Formula
import Recoding

namespace PNPProvability.TypedCNF
open Recoding

def pack (p : PNP.Literal) := 2 * p.1 + if p.2 then 0 else 1
def unpack (l : ℕ) : PNP.Literal := (l / 2, decide (l % 2 = 0))
def raw (φ : PNP.Formula) : CNF := φ.map (List.map pack)
def typed (x : CNF) : PNP.Formula := x.map (List.map unpack)
def encode (φ : PNP.Formula) := section2 (raw φ)
def decode (N : ℕ) := typed (cnf2 N)

@[simp] theorem pack_unpack (l : ℕ) : pack (unpack l) = l := by
  simp [pack, unpack]
  split <;> omega

@[simp] theorem unpack_pack (p : PNP.Literal) : unpack (pack p) = p := by
  obtain ⟨n,b⟩ := p
  cases b <;> simp [pack, unpack]
  omega

@[simp] theorem raw_typed (x : CNF) : raw (typed x) = x := by
  simp [raw, typed, List.map_map, Function.comp_def]

@[simp] theorem typed_raw (φ : PNP.Formula) : typed (raw φ) = φ := by
  simp [raw, typed, List.map_map, Function.comp_def]

@[simp] theorem decode_encode (φ : PNP.Formula) : decode (encode φ) = φ := by
  simp [decode, encode]

theorem sat_typed (x : CNF) : PNP.Satisfiable (typed x) ↔ Satisfiable x := by
  simp [PNP.Satisfiable, typed, Satisfiable, LitTrue, unpack]
  simp only [eq_comm (a := decide _)]

theorem sat_decode (N : ℕ) : PNP.Satisfiable (decode N) ↔ Satisfiable (cnf2 N) :=
  sat_typed _

theorem sat_encode (φ : PNP.Formula) : Satisfiable (cnf2 (encode φ)) ↔ PNP.Satisfiable φ := by
  rw [← sat_decode, decode_encode]

private lemma digitlen (n : ℕ) : (Nat.digits 2 n).length = n.size := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n h ih =>
    have hn : Nat.bit b n ≠ 0 := by simpa [Nat.bit_eq_zero_iff]
    rw [Nat.digits_eq_cons_digits_div (by decide) hn, List.length_cons, Nat.size_bit hn,
      show Nat.bit b n / 2 = n by cases b <;> simp [Nat.bit]; omega, ih]

private lemma framelen (w : List Bool) : (PNP.frame w).length = 2 * w.length + 1 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change (true :: a :: PNP.frame w).length = _
    simp only [List.length_cons, ih]
    omega

private lemma litlens (p : PNP.Literal) :
    (litTokens (pack p)).length ≤ (PNP.frame (PNP.lit p)).length ∧
    (PNP.frame (PNP.lit p)).length ≤ 5 * (litTokens (pack p)).length := by
  have lo : p.1.size ≤ (pack p).size :=
    Nat.size_le_size (by unfold pack; split <;> omega)
  have hi : (pack p).size ≤ p.1.size + 1 := by
    rw [Nat.size_le, pow_succ]
    have := Nat.lt_size_self p.1
    unfold pack
    split <;> omega
  simp only [litTokens, PNP.lit, framelen, List.length_append, List.length_reverse,
    List.length_cons, List.length_nil, Nat.size_eq_bits_len, digitlen]
  omega

private lemma rowlens (c : PNP.Clause) :
    ((c.map pack).flatMap litTokens).length ≤ (PNP.many PNP.lit c).length ∧
    (PNP.many PNP.lit c).length ≤ 5 * ((c.map pack).flatMap litTokens).length := by
  induction c with
  | nil => simp [PNP.many]
  | cons p c ih =>
    have h := litlens p
    simp only [PNP.many, List.map_cons, List.flatMap_cons, List.length_append,
      Function.comp_apply] at ih ⊢
    omega

private lemma total (φ : PNP.Formula) :
    (cnfTokens (raw φ)).length ≤ (PNP.encodeCNF φ).length ∧
    (PNP.encodeCNF φ).length ≤ 10 * (cnfTokens (raw φ)).length := by
  induction φ with
  | nil => simp [cnfTokens, raw, PNP.encodeCNF, PNP.many]
  | cons c φ ih =>
    have h := rowlens c
    simp only [cnfTokens, raw, clauseTokens, PNP.encodeCNF, PNP.many, List.map_cons,
      List.flatMap_cons, List.length_append, List.length_cons, List.length_nil,
      Function.comp_apply, framelen] at ih h ⊢
    omega

/-- Both lengths count bits. No additive allowance for empty inputs. -/
theorem encode_bounds (φ : PNP.Formula) :
    (encode φ).size ≤ 2 * (PNP.encodeCNF φ).length ∧
    (PNP.encodeCNF φ).length ≤ 5 * (encode φ).size := by
  rw [encode, size_section2]
  have := total φ
  omega

/-- Even malformed raw inputs (including odd lengths) are covered. -/
theorem decode_bound (N : ℕ) : (PNP.encodeCNF (decode N)).length ≤ 5 * N.size := by
  have h := (encode_bounds (decode N)).2
  have h' : (encode (decode N)).size ≤ N.size := by
    apply section2_shortest
    simp [decode]
  omega

#print axioms pack_unpack
#print axioms unpack_pack
#print axioms raw_typed
#print axioms typed_raw
#print axioms decode_encode
#print axioms sat_typed
#print axioms sat_decode
#print axioms sat_encode
#print axioms encode_bounds
#print axioms decode_bound
end PNPProvability.TypedCNF
