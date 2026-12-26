import DeltaDerivative

/- Both parity signals can feed a single binary gate. Its truth table
   absorbs the shared X term and both polarities. Only the final XOR
   with the encoder message costs another gate. -/
namespace DeltaQuad
open List HalfFamily Cone DeltaCone DeltaDerivative TailMin

private theorem parity_append (X Z : List Nat) (x : Bits) :
    parity (X ++ Z) x = (parity X x ^^ parity Z x) := by
  induction X with
  | nil => simp [parity]
  | cons i X ih => rw [cons_append,parity,parity,ih,Bool.xor_assoc]

theorem decode_sharp {N H d : Nat} {f E : Bits → Bool} {X Z : List Nat} {b c r : Bool}
    (hard : Hard N H d f) (cheap : solo N E < H) (nx : X ≠ []) (nz : Z ≠ [])
    (spec : ∀ x ∈ cube N,
      (E x ^^ c ^^ ((parity X x ^^ b) && (parity (X ++ Z) x ^^ r))) = f x) :
    d ≤ X.length + Z.length := by
  have joint := Aggregate.join (realize X) (realize Z)
    (fun u v => (u ^^ b) && ((u ^^ v) ^^ r))
  obtain ⟨D,len,ok⟩ := Aggregate.circuit
    (Aggregate.join Aggregate.port joint (fun m y => m ^^ c ^^ y))
  apply Nat.le_trans (hard.2 E cheap)
  refine TailMin.iff_le.mp ⟨D,?_,fun x hx => ?_⟩
  · have px := length_pos_iff.mpr nx
    have pz := length_pos_iff.mpr nz
    omega
  · rw [ok,← parity_append]
    exact spec x hx

theorem decode {N H d : Nat} {f E : Bits → Bool} {X Z : List Nat} {b c r : Bool}
    (hard : Hard N H d f) (cheap : solo N E < H) (nx : X ≠ []) (nz : Z ≠ [])
    (spec : ∀ x ∈ cube N,
      (E x ^^ c ^^ ((parity X x ^^ b) && (parity (X ++ Z) x ^^ r))) = f x) :
    d ≤ X.length + Z.length + 1 :=
  Nat.le.step (decode_sharp hard cheap nx nz spec)

end DeltaQuad
