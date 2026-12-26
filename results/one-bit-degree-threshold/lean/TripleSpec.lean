import ScalarCost
import Compile

/- Three nonempty, disjoint blocks. Their union need not exhaust the
   ambient cube. The order in the definition of q is fixed. -/
namespace TripleSpec
open List HalfFamily

def q (A B C : List Nat) (r : Bits) :=
  (Cut.xorOn r A ^^ Cut.xorOn r C) && (Cut.xorOn r B ^^ Cut.xorOn r C)

structure Setting (n : Nat) (A B C : List Nat) : Prop where
  nd : (A ++ B ++ C).Nodup
  within : ∀ i ∈ A ++ B ++ C, i < n
  a : A ≠ []
  b : B ≠ []
  c : C ≠ []

end TripleSpec
