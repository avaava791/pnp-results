import DeltaTriTight
import DeltaTriCore

/- A free pair of coefficients (none), or complementary fixed coefficients
   (some a). The two shifts are independent. -/
namespace DeltaTriTight
open DeltaBase

def size (m : Nat) (a : Option Bool) := 2*m + (if a.isSome then 0 else 2)
def req (m : Nat) (a : Option Bool) := m + (if a.isSome then 1 else 2)
def target (m : Nat) (a : Option Bool) (p q : Bool) (x : Vec) (s t : Bool) : Bool :=
  (DeltaTri.sums m 1 x ^^ (s && a.getD (x (2*m))) ^^
    (t && (a.map Bool.not).getD (x (2*m+1))) ^^ q) &&
  (DeltaTri.sums m 0 x ^^ s ^^ t ^^ p)

def Enc (m : Nat) (a : Option Bool) (p q : Bool) (f : Wire) :=
  ∀ x s t u v, f (x,s,t) = f (x,u,v) → target m a p q x s t = target m a p q x u v

def Hard (m : Nat) (a : Option Bool) :=
  ∀ p q f, Enc m a p q f → ∀ b, Recipe f b (start (size m a)) → req m a ≤ b

end DeltaTriTight
