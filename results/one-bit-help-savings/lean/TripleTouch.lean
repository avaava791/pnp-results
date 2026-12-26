import TripleMix
namespace TripleTouch
open List HalfFamily Cone Rows
variable {D : Circuit} {i n : Nat}

def Touch (n : Nat) (D : Circuit) (i : Nat) :=
  ∃ x ∈ cube n, ∃ b : Bool, eval D (flip x i) [b] ≠ eval D x [b]

def All (n : Nat) (D : Circuit) (A : List Nat) := ∀ i ∈ A, Touch n D i

theorem off (h : ¬ Touch n D i) {x : Bits} (hx : x ∈ cube n) (b : Bool) :
    eval D (flip x i) [b] = eval D x [b] :=
  Classical.byContradiction fun w => h ⟨x,hx,b,w⟩

end TripleTouch
