import Kernel
namespace PW

structure Page where
  fuel : Nat
  atStep : Nat
  ty : E
  term : E

def atB (b : ByteArray) (i : Nat) : Nat := (b[i]?.getD 0).toNat

def build : Nat → Nat → List E → Option E
  | 0, u, [] => some (.sort u)
  | 1, i, [] => some (.v i)
  | 2, 0, [a,b] => some (.pi a b)
  | 3, 0, [a,b] => some (.lam a b)
  | 4, 0, [f,x] => some (.ap f x)
  | 5, 0, [] => some (.nat)
  | 6, 0, [] => some (.z)
  | 7, 0, [x] => some (.s x)
  | 8, 0, [p,w,f,x] => some (.ind p w f x)
  | 9, 0, [a,x,y] => some (.eq a x y)
  | 10, 0, [a,x] => some (.refl a x)
  | 11, 0, [p,x,y,h,w] => some (.sub p x y h w)
  | 12, i, [] => some (.con i)
  | _, _, _ => none

def arity : List Nat := [0,0,2,2,2,0,0,1,4,3,2,5,0,2]

abbrev Stack := List (Nat × E)
abbrev Parse := Except Fault

def word (b : ByteArray) (base j count : Nat) (s : Stack) : Parse Stack := do
  let pos := base + 8*j
  let op := atB b pos
  let imm := atB b (pos+1)
  if op = 254 then throw (.bad 23)
  let some k := arity[op]? | throw (.inc 4)
  if (op == 13) != (j == count) then throw (.bad 22)
  if imm != 0 && op != 0 && op != 1 && op != 12 then throw (.bad 24)
  if atB b (pos+7) != 0 then throw (.bad 24)
  if s.length < k then throw (.bad 25)
  let inputs := (s.take k).reverse
  for m in [0:5] do
    let ref := atB b (pos+2+m)
    if m < k then
      if ref = 0 || ref ≥ j then throw (.bad 26)
      if ref != (inputs[m]?.map Prod.fst).getD 0 then throw (.bad 27)
    else if ref != 0 then throw (.bad 24)
  if op = 13 then
    if s.length != 2 then throw (.bad 25)
    return s
  let some x := build op imm (inputs.map Prod.snd) | throw (.bad 24)
  return (j,x)::(s.drop k)

def parse (b : ByteArray) : Except Verdict (List Page) := do
  if b.size = 0 then throw (.Reject 20 0)
  if b.size > 32768 then throw (.Inconclusive 5)
  let mut base := 0
  let mut pages : List Page := []
  for p in [0:16] do
    let t := 256*p
    if base + 8 > b.size then throw (.Reject 20 t)
    if atB b base != 14 || atB b (base+1) != 87 then throw (.Reject 21 t)
    if atB b (base+2) != 1 then throw (.Inconclusive 4)
    let fuel := atB b (base+3)
    let count := atB b (base+4)
    if fuel = 0 || fuel > 96 then throw (.Inconclusive 1)
    if count < 3 || atB b (base+5) + atB b (base+6) + atB b (base+7) != 0 then
      throw (.Reject 21 t)
    if base + 8*(count+1) > b.size then throw (.Reject 20 t)
    let mut stack : Stack := []
    for j in [1:count+1] do
      match word b base j count stack with
      | .error f => throw (failV (t+j) f)
      | .ok xs => stack := xs
    let [(_,v),(_,a)] := stack | throw (.Reject 25 (t+count))
    pages := ⟨fuel,t+count,a,v⟩::pages
    base := base + 8*(count+1)
    if base = b.size then return pages.reverse
  throw (.Inconclusive 5)

def grow (g : Env) : List Page → Env
  | [] => g
  | p::ps => grow (g ++ [(p.ty,p.term)]) ps

inductive Chain : Env → List Page → Prop where
  | done : Chain g []
  | push : HasType g [] p.term p.ty → Chain (g ++ [(p.ty,p.term)]) ps → Chain g (p::ps)

theorem grown {g : Env} {ps : List Page} (c : Chain g ps) (v : Valid g) : Valid (grow g ps) := by
  induction c with
  | done => exact v
  | push h _ ih => exact ih (.extend v h)

def batch (g : Env) : (ps : List Page) → Except Fault (PLift (Chain g ps)) × Nat
  | [] => (.ok ⟨.done⟩,0)
  | p::ps =>
    match runCert g [] p.term p.ty p.fuel with
    | .error f => (.error f,p.atStep)
    | .ok (⟨h⟩,_) =>
      match batch (g ++ [(p.ty,p.term)]) ps with
      | (.ok ⟨ch⟩,k) => (.ok ⟨.push h ch⟩,k)
      | (.error f,k) => (.error f,k)

def packet (b : ByteArray) : Verdict :=
  match parse b with
  | .error (.Reject k j) => .Reject k j
  | .error (.Inconclusive k) => .Inconclusive k
  | .error .Accept => .Reject 23 0
  | .ok [] => .Reject 20 0
  | .ok (p::ps) =>
    let r := batch [] (p::ps)
    verdictOf r.2 r.1

theorem packetSound (b : ByteArray) (h : packet b = .Accept) :
    ∃ p ps, parse b = .ok (p::ps) ∧ Chain [] (p::ps) ∧ Valid (grow [] (p::ps)) := by
  unfold packet at h
  cases he : parse b with
  | error e => rw [he] at h; cases e <;> cases h
  | ok xs =>
    rw [he] at h
    cases xs with
    | nil => cases h
    | cons p ps =>
      obtain ⟨⟨c⟩⟩ := got (r := (batch [] (p::ps)).1) (k := (batch [] (p::ps)).2) h
      exact ⟨p,ps,rfl,c,grown c .empty⟩

end PW
#print axioms PW.packetSound
#print axioms PW.grown
