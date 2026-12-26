import DeltaTriFace

/- Two related nonconstant-face problems. Fixed extra coefficient
   gives the two hidden anchors. The free case has two more visible bits. -/
namespace DeltaTriTight
open DeltaTri (sums)
def L (m : Nat) (a : Option Bool) (p : Bool) (x : Vec) :=
  sums m 0 x ^^ (if a.isSome then false else x (2*m)) ^^ p
def M (m : Nat) (a : Option Bool) (p q : Bool) (x : Vec) :=
  sums m 1 x ^^ q ^^ (a.getD (x (2*m+1)) && !(L m a p x))

structure Shape (m : Nat) (a : Option Bool) (p q : Bool) (f : Wire) : Prop where
  left : ∀ x t, (f (x,false,t) ^^ f (x,true,t)) = (t ^^ L m a p x)
  right : ∀ x s, (f (x,s,false) ^^ f (x,s,true)) = (s ^^ M m a p q x)

def Firm (m : Nat) (a : Option Bool) :=
  ∀ p q f, Shape m a p q f → ∀ b, DeltaBase.Recipe f b (start (size m a)) →
    m + (if a.isSome then 0 else 1) ≤ b

end DeltaTriTight
