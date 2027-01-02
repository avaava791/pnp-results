import Pairs15
open Color15
def allWords : Nat → List Word
  | 0 => [[]]
  | n+1 => (allWords n).map (false :: ·) ++ (allWords n).map (true :: ·)
def enc (x : Word) : String := String.ofList (x.map (fun b => if b then '1' else '0'))
def main : IO Unit := do
  for m in [2,3,4,5,6,7,8] do
    for x in allWords (2*m) do
      if x.count true == m then
        IO.println s!"{m} {enc x} {paint (2*m) x}"
