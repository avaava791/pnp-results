import Pairs15
open Color15
partial def loop (h : IO.FS.Stream) : IO Unit := do
  let line ← h.getLine
  if line.isEmpty then return
  let w := line.trimAsciiEnd.toString
  let x : Word := w.toList.map (· == '1')
  IO.println s!"{w.length/2} {w} {paint w.length x}"
  loop h
def main : IO Unit := do loop (← IO.getStdin)
