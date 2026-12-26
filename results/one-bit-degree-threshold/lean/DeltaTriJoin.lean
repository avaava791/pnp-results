import DeltaTriPath

/- Operational model for the marked live signals in a mixed slice.
   Fixed visible bits are absorbed into free complementations. -/
namespace DeltaTriJoin
open DeltaTriPath List

inductive Recipe (f : Signal) : List Signal → List Nat → Nat → Prop
| done {is : List Nat} : Recipe f [f] is 0
| perm {gs gs' : List Signal} {is is' : List Nat} {d : Nat}
    (w : gs.Perm gs') (v : is.Perm is') (next : Recipe f gs' is' d) :
    Recipe f gs is d
| copy {gs : List Signal} {is : List Nat} {g : Signal} {d : Nat}
    (next : Recipe f (g::g::gs) is d) : Recipe f (g::gs) is (d+1)
| bit {gs : List Signal} {is : List Nat} {g : Signal} {d i : Nat} (c : Bool)
    (next : Recipe f ((fun x h k => g x h k ^^ x i ^^ c)::gs) is d) :
    Recipe f (g::gs) (i::is) d
| sign {gs : List Signal} {is : List Nat} {g : Signal} {d : Nat} (c : Bool)
    (next : Recipe f ((fun x h k => g x h k ^^ c)::gs) is d) :
    Recipe f (g::gs) is d
| join {gs : List Signal} {is : List Nat} {g l : Signal} {d : Nat}
    (op : Bool → Bool → Bool)
    (next : Recipe f ((fun x h k => op (g x h k) (l x h k))::gs) is d) :
    Recipe f (g::l::gs) is d

end DeltaTriJoin
