import Gate
import Port
namespace Unified
open Direct
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

inductive KernelSpec where
 | qwen4 | glimmer
 deriving DecidableEq
def tag : KernelSpec → UInt8 | .qwen4 => 4 | .glimmer => 15
-- magic PW7, version, profile, then a little-endian service header.
-- profile is transport metadata. The very same numerical body runs for both.
def fields : List Nat :=
 [2048,4,32,8,30,127,124,33,43,0,0,0,16256,15872,17152,17536,16,8,511,15748]
def rowNV (o : Op) : List UInt8 :=
 let x := fun a b => if truth o a b then (4 : UInt8) else 0
 [x false false + 16*x false true, x true false + 16*x true true,
  0,0,0,0,0,0,16]
def payload : List UInt8 := fields.flatMap le ++ Direct.compile ++ ops.flatMap rowNV
def compileUnified (s : KernelSpec) : ByteArray :=
 ⟨((80:UInt8)::87::55::1::tag s::payload).toArray⟩

structure DeployedWeights where
 data : Array UInt8
 deriving DecidableEq
def pinned : DeployedWeights := ⟨payload.toArray⟩
def decodeImage (b : ByteArray) : Option DeployedWeights :=
 match b.data.toList with
 | 80::87::55::1::id::xs =>
   if (id=4 ∨ id=15) ∧ xs=payload then some ⟨xs.toArray⟩ else none
 | _ => none

theorem parseCompile (s : KernelSpec) :
    decodeImage (compileUnified s)=some pinned := by
  cases s <;> simp [compileUnified,tag,decodeImage,pinned]
theorem onlyImage (b : ByteArray) (w : DeployedWeights) (h : decodeImage b=some w) :
    w=pinned := by
  unfold decodeImage at h
  split at h
  · split at h
    · rename_i a
      rw [a.2] at h
      exact (Option.some.inj h).symm
    · contradiction
  · contradiction

def oct (w : DeployedWeights) (i : Nat) := (w.data[i]?.getD 255).toNat
def u16 (w : DeployedWeights) (i : Nat) := oct w (2*i)+256*oct w (2*i+1)
def bfUnits (w : DeployedWeights) (i factor : Nat) :=
 PW.mag (u16 w i) * factor / 2^133
def address (o : Op) : Fin 32 := ⟨code o,(group o).1⟩
def col (a b : Bool) : Nat := (if a then 2 else 0)+(if b then 1 else 0)
-- One active feature in a 16-channel block. Decode both planes independently.
def value (w : DeployedWeights) (i : Fin 32) (k : Nat) : Nat :=
 let g := 20+8*i.val
 let p := 552+9*i.val
 let n := PW.nibble (oct w (p+k/2)) k
 let d := (PW.nv n (oct w (p+8))).getD (-1)
 let gate := PW.readNat (bfUnits w (g+4) 1 * bfUnits w (g+5) 1)
 let a := PW.readNat (gate*d.toNat/1024)
 let b := PW.readNat (bfUnits w (g+k) gate)
 -- Exact group mean with eight replicas, in eighths. Rescale only once.
 let amp := bfUnits w (g+6) 1
 let mix := PW.readNat ((8*a*bfUnits w 13 8)/8)
 if a=b ∧ u16 w (g+7)=48896 ∧ amp=128 ∧ amp=bfUnits w 14 1 then mix else 2
theorem table (o : Op) (a b : Bool) :
    value pinned (address o) (col a b) = (if truth o a b then 1 else 0) := by
  cases o <;> cases a <;> cases b <;> decide +kernel

def gates (w : DeployedWeights) : Array (Array Nat) :=
 Array.ofFn fun i : Fin 32 => Array.ofFn fun k : Fin 4 => value w i k.val
def fetchGate (bank : Array (Array Nat)) (o : Op) (a b : Bool) :=
 ((bank[(address o).val]?.getD #[])[col a b]?.getD 2) == 1
theorem fromBank (o : Op) (a b : Bool) :
    fetchGate (gates pinned) o a b = truth o a b := by
  have k : col a b < 4 := by cases a <;> cases b <;> decide
  have i := (address o).isLt
  simp [fetchGate,gates,i,k,table]
  cases truth o a b <;> rfl
structure Rails where
 first : Nat
 second : Nat
 third : Nat
 deriving DecidableEq
def port (w : DeployedWeights) (g : Rails) (x : Nat) :=
 let pass := fun i y => if u16 w i=0 then 0 else bfUnits w i 1*y
 pass 9 g.first + pass 10 g.second + pass 11 g.third + pass 12 x
theorem housing : u16 pinned 9=0 ∧ u16 pinned 10=0 ∧ u16 pinned 11=0 ∧
    u16 pinned 12=16256 ∧ bfUnits pinned 12 1=1 ∧
    u16 pinned 18=511 ∧ u16 pinned 19=15748 ∧
    u16 pinned 7=33 ∧ u16 pinned 8=43 ∧ u16 pinned 16=16 ∧ u16 pinned 17=8 :=
  by decide +kernel
theorem masked (g : Rails) (x : Nat) : port pinned g x=x := by
  obtain ⟨a,b,c,d,e,_⟩ := housing
  simp [port,a,b,c,d,e]
end Unified
