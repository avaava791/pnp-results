import Std
namespace Color15
abbrev Word := List Bool
def s (b : Bool) : Int := if b then 1 else -1
def weight : Word → Int
  | [] => 0
  | a::x => s a + weight x
def point (i : Nat) (x : Word) : Int := s (x[i]?.getD false)
def neg (x : Word) := x.map (!·)
def singles : Word → Word
  | a::b::x => if a=b then singles x else a::singles x
  | _ => []
def solid : Word → Word
  | a::b::x => if a=b then a::solid x else solid x
  | _ => []
def char : Nat → Word → Int
  | 0, _ => 1
  | _+1, [] => 0
  | t+1, a::x => s a * char t x
def mode (t : Nat) (F : Nat → Word → Int) (x : Word) :=
  char t (singles x) * F (singles x).length (solid x)
def pack (F : Word → Int) (x : Word) :=
  if singles x = [] then F (solid x) else 0
def lone (F : Word → Int) (x : Word) :=
  mode 1 (fun r z => if r=1 then F z else 0) x
def flat (b : Bool) (x : Word) : Int :=
  if solid x = [] ∧ (singles x).all (· == b) then 1 else 0
def options (r : Nat) (z : Word) : Int :=
  if r=2 ∧ weight z=0 then point 0 z else 0
def ok (_ : Nat) (z : Word) : Int := if weight z=0 then 1 else 0
def star (x : Word) : Int := if weight x=0 then point 0 x else 0
def special (n : Nat) : Int := if 2 ≤ n ∧ 2^n.log2=n then 1 else 0

/-- n is the bit length. Recursion on odd lengths returns zero. -/
def help : Nat → Word → Int
  | 0,_ => 0
  | n+1,x =>
    if (n+1)%2 ≠ 0 then 0 else
    if n+1=2 then ok 0 x else
    pack (help ((n+1)/2)) x +
    mode 1 (fun r z => if r=1 ∧ weight z=0 then point 0 z else 0) x +
    mode 2 ok x
termination_by n _ => n

def paint : Nat → Word → Int
  | 0,_ => 0
  | n+1,x =>
    if n+1 < 4 ∨ (n+1)%2 ≠ 0 then 0 else
    if n+1=4 then star x else
    pack (paint ((n+1)/2)) x + lone (help ((n+1)/2 - 1)) x +
    mode 2 options x + mode 3 ok x -
    2*special ((n+1)/2 - 1)*(flat true x - flat false x)
termination_by n _ => n

def E : Nat → (Word → Int) → Int
  | 0,F => F []
  | n+1,F => E n (fun x => F (false::x)) + E n (fun x => F (true::x))
end Color15
