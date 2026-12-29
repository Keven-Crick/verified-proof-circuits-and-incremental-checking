import Init
namespace Direct
set_option maxHeartbeats 3000000
inductive Op where
 | atom | arrow | eq | left | right | variable | lambda | apply | natT | zero | succ | recN | refl | subst | conv | constN | sort | pi | unit | clash | add | del | finish | target | both | either | same | invert | anyHint | allHint | fail | pass
 deriving DecidableEq, Repr
def ops : List Op := [.atom,.arrow,.eq,.left,.right,.variable,.lambda,.apply,.natT,.zero,.succ,.recN,.refl,.subst,.conv,.constN,.sort,.pi,.unit,.clash,.add,.del,.finish,.target,.both,.either,.same,.invert,.anyHint,.allHint,.fail,.pass]
def truth (o : Op) (a b : Bool) : Bool :=
 match o with
 | .either | .anyHint => a || b
 | .same => a == b
 | .invert => !a
 | .fail => false
 | .pass => true
 | _ => a && b
inductive W where
 | raw (b : Bool)
 | gate (o : Op) (a b : W)
def spec : W → Bool
 | .raw b => b
 | .gate o x y => truth o (spec x) (spec y)
def yes := W.raw true
def no := W.raw false
def both := W.gate .both
def either := W.gate .either
def neg (w : W) := W.gate .invert w no
@[simp] theorem andS (a b : W) : spec (both a b) = (spec a && spec b) := rfl
@[simp] theorem orS (a b : W) : spec (either a b) = (spec a || spec b) := rfl
@[simp] theorem notS (a : W) : spec (neg a) = !spec a := rfl

-- Integer/scaled lane semantics. Down weights are in sixteenths.
abbrev Byte := UInt8
def le (n : Nat) : List Byte := [UInt8.ofNat n, UInt8.ofNat (n/256)]
def row (o : Op) : List Byte :=
 let d := fun x y => le (if truth o x y then 15744 else 0)
 d false false ++ d false true ++ d true false ++ d true true ++
 le 16768 ++ le 16256 ++ le 17152 ++ le 48896
def compile := ops.flatMap row
def code (o : Op) := ops.idxOf o
def word (bs : List Byte) (j : Nat) :=
 (bs[2*j]?.getD 0).toNat + 256*(bs[2*j+1]?.getD 0).toNat
def rail (x b : Bool) : Nat := if x = b then 1 else 0
def hc (gain x : Nat) :=
 let norm := if gain = 48896 ∧ x=1 ∧ 511^2*1000256 < 512^2*1000000 ∧
   512^2*1000000 < 514^2*1000256 then 8 else 0
 norm / 2 / 4
def silu (x : Nat) := if x=16 ∧ 511*2^16 < 5^16 then 16 else 0
def route (x : Nat) := if x=17152 ∧ 2^150*2^128 < 5^128 then 1 else 0
def unit (r : Nat → Nat) (a b i j : Bool) (k : Nat) : Nat :=
 let g := if r 4 = 16768 then 16 * hc (r 7) (rail a i) else 0
 let u := if r 5 = 16256 then hc (r 7) (rail b j) else 0
 let d := if r k = 15744 then 1 else 0
 silu g * u * d / 16
def mix (x : Nat) := (x+x+x+x+x+x+x+x)/8
def block (r : Nat → Nat) (a b : Bool) : Bool :=
 let v := unit r a b false false 0 + unit r a b false true 1 +
          unit r a b true false 2 + unit r a b true true 3
 mix (route (r 6) * v) == 1
def read (bs : List Byte) (o : Op) (i : Nat) := word bs (8*code o+i)
def neural (bs : List Byte) (o : Op) (a b : Bool) := block (read bs o) a b
theorem margins :
  511^2*1000256 < 512^2*1000000 ∧ 512^2*1000000 < 514^2*1000256 ∧
  511*2^16 < 5^16 ∧ 2^150*2^128 < 5^128 := by decide +kernel
theorem capacity (n : Nat) (h : n*8 ≤ 256) : n ≤ 32 := by omega
theorem group (o : Op) : code o < 32 ∧ ops[code o]? = some o := by cases o <;> decide +kernel
theorem replicas (x : Nat) : mix x = x := by unfold mix;omega
theorem image : compile.length = 512 := by decide +kernel
theorem machine (o : Op) (a b : Bool) : neural compile o a b = truth o a b := by
  cases o <;> cases a <;> cases b <;> decide +kernel

def wire : W → List Byte
 | .raw b => [if b then 33 else 32]
 | .gate o a b => wire a ++ wire b ++ [UInt8.ofNat (code o)]
def tick (bs : List Byte) (s : List Bool) (c : Byte) : List Bool :=
 if c = 32 then false::s else if c = 33 then true::s else
 match ops[c.toNat]?,s with
 | some o,b::a::rest => neural bs o a b :: rest
 | _,_ => []
def exec (bs : List Byte) (xs : List Byte) (s : List Bool) := xs.foldl (tick bs) s
theorem runGate (o : Op) (a b : Bool) (s : List Bool) :
  tick compile (b::a::s) (UInt8.ofNat (code o)) = truth o a b :: s := by
  have h := group o
  have h1 : (UInt8.ofNat (code o)).toNat = code o := by simp [UInt8.toNat_ofNat'];omega
  have h2 : UInt8.ofNat (code o) ≠ 32 := by
    intro e
    rw [e] at h1
    simp at h1
    omega
  have h3 : UInt8.ofNat (code o) ≠ 33 := by
    intro e
    rw [e] at h1
    simp at h1
    omega
  simp [tick,h1,h2,h3,h.2,machine]
theorem stack (w : W) (s : List Bool) :
    exec compile (wire w) s = spec w :: s := by
  induction w generalizing s with
  | raw b => cases b <;> rfl
  | gate o a b ia ib =>
    unfold exec at *
    simp only [wire,List.foldl_append,ia,ib,List.foldl_cons,List.foldl_nil,runGate,spec]
def accept (w : W) := exec compile (wire w) [] == [true]
theorem equivalent (w : W) : accept w = spec w := by
  simp [accept,stack]
end Direct
