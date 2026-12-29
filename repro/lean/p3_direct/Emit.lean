import Latch
open Direct
abbrev P := StateT (List Nat) (Except String)
def takeN : P Nat := do
  match ← get with
  | [] => throw "short"
  | a::s => set s; return a
def idx (n : Nat) : Idx := ⟨n%16,by omega⟩
def ty : Nat → P D.Ty
 | 0 => throw "fuel"
 | f+1 => do
   let x ← takeN
   if x < 16 then return .p (idx x)
   if x = 16 then return .arr (← ty f) (← ty f)
   if x = 17 then return .nat
   if x < 274 then return .eqn (idx ((x-18)/16)) (idx (x-18))
   if x < 290 then return .beta (idx (x-274))
   if x = 290 then return .prop
   if x = 291 then return .univ
   throw "type"
def term : Nat → P D.Term
 | 0 => throw "fuel"
 | f+1 => do
   let x ← takeN
   if x < 256 then return .var x
   if x = 256 then return .lam (← term f)
   if x = 257 then return .app (← ty f) (← term f) (← term f)
   if x = 258 then return .sort
   if x = 259 then
     let a ← takeN
     if a ≥ 256 then throw "pi"
     return .pi (idx (a/16)) (idx a)
   if x = 260 then return .nat
   if x = 261 then return .zero
   if x = 262 then return .succ (← term f)
   if x < 279 then return .recN (idx (x-263)) (← term f)
   if x < 295 then return .refl (idx (x-279))
   if x < 4391 then
     let n := x-295
     return .subst (idx (n/256)) (idx (n/16)) (idx n) (← term f) (← term f)
   if x < 4407 then return .cnst (idx (x-4391))
   if x < 4423 then return .conv (idx (x-4407)) (← term f)
   throw "term"
def lit (n : Nat) : L.Lit := (idx (n/2),n%2 == 1)
def clause : P L.Clause := do
  let n ← takeN
  if n > 256 then throw "clause"
  let mut a := []
  for _ in [:n] do
    let x ← takeN
    if x ≥ 32 then throw "literal"
    a := lit x :: a
  return a.reverse
def hints : Nat → P L.Hints
 | 0 => throw "fuel"
 | f+1 => do
   let n ← takeN
   if n < 131072 then return .unit (n/32) (lit (n%32)) (← hints f)
   if n < 135168 then return .clash (n-131072)
   throw "hint"
def proof : Nat → P L.Proof
 | 0 => throw "fuel"
 | f+1 => do
   let n ← takeN
   if n = 0 then return .finish (← hints f)
   let i ← takeN
   if i ≥ 4096 then throw "address"
   if n = 1 then return .add i (← clause) (← hints f) (← proof f)
   if n = 2 then return .del i (← proof f)
   throw "step"
def body (fuel : Nat) : P Request := do
  if (← takeN) != 248040 then throw "trigger"
  match ← takeN with
  | 0 =>
    let a ← ty fuel
    return .dtt (← term fuel) a
  | 1 =>
    let n ← takeN
    if n > 4096 then throw "DB size"
    let mut cs := []
    for _ in [:n] do cs := (← clause)::cs
    return .lrat cs.reverse (← proof fuel)
  | _ => throw "mode"
def parse (xs : List Nat) : Request :=
 match (body xs.length).run xs with
 | .ok (r,[]) => r
 | _ => .malformed
theorem parserSafe (xs : List Nat) (h : checker (parse xs) = true) : Valid (parse xs) :=
 safety _ h
def main (args : List String) : IO Unit := do
  IO.FS.writeBinFile "weights/checker.bf16" ⟨Direct.compile.toArray⟩
  for file in args do
    let out ← IO.FS.Handle.mk (file ++ ".wire") .write
    for line in ← IO.FS.lines file do
      let xs ← (line.splitOn " ").mapM fun s => match s.toNat? with
        | some n => pure n
        | _ => throw (IO.userError "token")
      let bytes := wire (lower (parse xs))
      out.write ⟨(bytes ++ [255]).toArray⟩
    out.flush
