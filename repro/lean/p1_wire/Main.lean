import Wire
open PW

def line : Verdict → String
  | .Accept => "A 0 0"
  | .Reject k i => s!"R {k} {i}"
  | .Inconclusive k => s!"I {k} 0"

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected framed corpus")
  let b ← IO.FS.readBinFile path
  let mut i := 0
  while i < b.size do
    if i + 4 > b.size then throw (IO.userError "short frame")
    let n := atB b i + 256 * (atB b (i+1) + 256 * (atB b (i+2) + 256 * atB b (i+3)))
    i := i + 4
    if i+n > b.size then throw (IO.userError "missing frame")
    IO.println (line (wire (b.extract i (i+n))))
    i := i+n

#print axioms main
