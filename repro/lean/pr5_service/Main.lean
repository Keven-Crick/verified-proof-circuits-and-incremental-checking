import Join
open Unified
namespace Unified
def flag : Verdict → Nat
 | .Accept => 0 | .Reject => 1 | .Inconclusive => 2 | .Abort => 3 | .Frame => 4

def published (r : Result) (old : Nat) :=
 if r.verdict = .Accept then r.seen else old
theorem publication (p : Packet) (g : Rails) (old : Nat) :
    published (runRounded pinned p g) old =
    if (runRounded pinned p g).verdict=.Accept then 255 else old := by
  unfold published
  split
  · rename_i h
    have hp := (iffAccept p g).mp h
    simp [runRounded,operational,logical,Nat.not_lt.mpr hp.1,Nat.not_lt.mpr hp.2.1,hp.2.2.2,symbol]
  · rfl

def record (r : Result) (q : Bool) : List UInt8 :=
 [flag r.verdict,r.seen,published r 73,if q then 1 else 0,
   r.count,r.count/256,r.count/65536,r.count/16777216].map Nat.toUInt8

def loadFile (name : String) (s : KernelSpec) : IO DeployedWeights := do
 let raw ← IO.FS.readBinFile name
 if raw.data[4]? != some (tag s) then throw (IO.userError "profile")
 let some w := decodeImage raw | throw (IO.userError "invalid weight bytes")
 return w
def stream (src dst : String) : IO Unit := do
 let q ← loadFile "weights/qwen4.pw7" .qwen4
 let m ← loadFile "weights/glimmer.pw7" .glimmer
 let a := gates q
 let b := gates m
 let fin ← IO.FS.Handle.mk src .read
 let out ← IO.FS.Handle.mk dst .write
 repeat
  let s ← fin.getLine
  if s.isEmpty then break
  let some ns := (s.trimAscii.toString.splitOn " ").mapM String.toNat? |
     throw (IO.userError "decimal framing")
  let profile := ns.headD 0 == 1
  let result := serve (if profile then m else q) (if profile then b else a) ns ⟨32705,65408,65535⟩
  out.write ⟨(record result profile).toArray⟩
 out.flush
end Unified

def main (args : List String) : IO Unit := do
 match args with
 | ["emit"] =>
   IO.FS.writeBinFile "weights/qwen4.pw7" (compileUnified .qwen4)
   IO.FS.writeBinFile "weights/glimmer.pw7" (compileUnified .glimmer)
 | ["run",src,dst] => stream src dst
 | _ => throw (IO.userError "emit | run input output")
