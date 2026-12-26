import DeltaDerivative

namespace DeltaQuad
open HalfFamily Cone DeltaDerivative TailMin

def twist (X : List Nat) (b : Bool) (i j : Nat) (x : Bits) :=
  if (parity X x ^^ b) then flip (flip x i) j else x

def Gain (N H : Nat) (f : Bits → Bool) : Prop :=
  ∃ (X : List Nat) (b : Bool), X.Nodup ∧ X ≠ [] ∧ (∀ i ∈ X, i < N) ∧
    (∀ i ∈ X, ∀ k ∈ X, ∀ x ∈ cube N, diff f i x = diff f k x) ∧
    ∀ i ∈ X, ∀ j < N, j ∉ X → ∃ E, solo N E < H ∧ ∃ c : Bool, ∀ x ∈ cube N,
      (E x ^^ c) = f (twist X b i j x)

end DeltaQuad
