import Lean
open Lean
structure State where
  taskName : String
  stack : List Expr
  cont : Expr
  orig : Expr

def atom (id : String) (j : String) := Name.str (Name.str .anonymous id) j
def initS (e : Environment) (id : String) : IO State := do
  let some (.defnInfo d) := e.find? (atom id "target") | throw (IO.userError "target")
  let t := d.value
  return ⟨id,[t],mkLambda .anonymous .default t (mkBVar 0),t⟩

def peel : Expr → List Expr × Expr
| .forallE _ a b _ => let z := peel b; (a :: z.1,z.2)
| t => ([],t)

def applyOne (e : Environment) (s : State) (a : Nat) : IO (Nat × State) := do
  let goal :: gs := s.stack | throw (IO.userError "closed")
  if a == 4 then return (1,s)
  if a == 5 then return (2,s)
  let f := mkConst (atom s.taskName ("r" ++ toString a))
  let .ok ty := Kernel.check e {} f | throw (IO.userError "constant")
  let (args,result) := peel ty
  let variables := (List.range args.length).reverse.map mkBVar
  let term := mkApp s.cont (mkAppN f variables.toArray)
  let k := args.foldr (fun t q => mkLambda .anonymous .default t q) term
  -- Run the actual external kernel on the growing derivation, including failed applications.
  let .ok inferred := Kernel.check e {} k | return (0,s)
  if result != goal then return (0,s)
  let stack := args ++ gs
  if stack.length > 4 then return (3,s)
  let expected := stack.foldr (fun t q => mkForall .anonymous .default t q) s.orig
  unless Kernel.isDefEqGuarded e {} inferred expected do throw (IO.userError "type invariant")
  return (if stack.isEmpty then 5 else 4, {s with stack, cont := k})

def stateWords (s : State) : List Nat :=
  (List.range 4).flatMap fun i => (List.range 8).map fun j =>
    if s.stack[i]? == some (mkConst (atom s.taskName ("t" ++ toString (j+1)))) then 1 else 0

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := Name.mkSimple "Primitives"}] {}
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let mut st : Option State := none
  stdout.putStrLn "READY"
  stdout.flush
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let [id,step,choice] := line.trimAscii.toString.splitOn " " | throw (IO.userError "wire")
    if step == "0" then st := some (← initS env id)
    let some s := st | throw (IO.userError "state")
    if s.taskName != id then throw (IO.userError "task")
    let some a := choice.toNat? | throw (IO.userError "action")
    let (c,t) ← applyOne env s a
    st := some t
    let w := stateWords t ++ (List.range 6).map (fun j => if c == j then 1 else 0)
    stdout.putStrLn (String.intercalate " " (w.map toString))
    stdout.flush
