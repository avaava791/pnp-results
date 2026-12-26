/- A first-order, fully enumerable interpreter. The only clock is the
   machine's own c(n+1)^d. No complexity bound on the interpreter is used. -/
import AlphaCentauri.Tactic.Primrec

namespace MultiBridge
set_option autoImplicit false

abbrev Cell := Option Bool
abbrev Dir := Option Bool
abbrev Pos := ℕ × ℕ
abbrev Tape := Pos × List (Pos × Cell)
abbrev Op := Option Cell × Dir
abbrev Instr := Dir × List Op × Cell × Option ℕ
abbrev Key := ℕ × Cell × List Cell
abbrev Rules := List (Key × Instr)
-- (number of work tapes, number of states minus one), start, rules
abbrev Core := (ℕ × ℕ) × ℕ × Rules
abbrev Desc := Core × ℕ × ℕ
abbrev Snap := Option ℕ × ℕ × List Tape × List Bool
def empty : Tape := ((0,0),[])
def quiet : Op := (none,none)
def halt : Instr := (none,[],none,none)
def fallback : Desc := (((0,0),0,[]),0,0)
def desc (m : ℕ) : Desc := (Encodable.decode (α := Desc) m).getD fallback
theorem desc_onto (p : Desc) : desc (Encodable.encode p) = p := by
  simp [desc, Encodable.encodek]

def probe {A B : Type} [DecidableEq A] (x : A) (l : List (A × B)) (d : B) :=
  (List.lookup x l).getD d

theorem probe_cons {A B : Type} [DecidableEq A] (x y : A) (b d : B) (l : List (A × B)) :
    probe x ((y,b)::l) d = if x = y then b else probe x l d := by
  by_cases h : x = y
  · simp [probe, List.lookup, h]
  · have e : (x == y) = false := by simp [h]
    simp [probe, List.lookup, h, e]

def canon (p : Pos) : Pos := (p.1 - p.2, p.2 - p.1)
def shift (p : Pos) (d : Dir) : Pos :=
  if d = some true then (p.1 + 1,p.2) else
  if d = some false then (p.1,p.2 + 1) else p
def readCell (t : Tape) : Cell := probe (canon t.1) t.2 none
def writeMove (t : Tape) (o : Op) : Tape :=
  (shift t.1 o.2, (canon t.1,o.1.getD (readCell t)) :: t.2)
def inSym (w : List Bool) (i : ℕ) : Cell := if i = 0 then none else w[i-1]?
def move (n i : ℕ) (d : Dir) : ℕ :=
  if d = some true then min (n + 1) (i + 1)
  else if d = some false then i - 1 else i
def readAll (k : ℕ) (ts : List Tape) : List Cell :=
  (List.range k).map fun i => readCell (ts.getD i empty)
def changeAll (k : ℕ) (ts : List Tape) (ops : List Op) : List Tape :=
  (List.range k).map fun i => writeMove (ts.getD i empty) (ops.getD i quiet)
def initial (p : Core) : Snap :=
  (some (p.2.1 % (p.1.2+1)), 1, (List.range p.1.1).map (fun _ => empty), [])
def fetch (p : Core) (w : List Bool) (s : Snap) : Instr :=
  probe (s.1.getD 0, inSym w s.2.1, readAll p.1.1 s.2.2.1) p.2.2 halt
def act (h : ℕ × ℕ) (n : ℕ) (s : Snap) (a : Instr) : Snap :=
  (a.2.2.2.map (fun q => q % (h.2 + 1)), move n s.2.1 a.1,
    changeAll h.1 s.2.2.1 a.2.1, s.2.2.2 ++ a.2.2.1.toList)
def step (p : Core) (w : List Bool) (s : Snap) : Snap :=
  if s.1 = none then s else act p.1 w.length s (fetch p w s)
def result (p : Desc) (w : List Bool) : Snap :=
  (step p.1 w)^[p.2.1 * (w.length + 1)^p.2.2] (initial p.1)
def ok (s : Snap) (b : Bool) : Prop := s.1 = none ∧ s.2.2.2 = [b]

end MultiBridge
