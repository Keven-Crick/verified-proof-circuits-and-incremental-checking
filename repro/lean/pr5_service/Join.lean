import Stack
import Interface
import Witness
import Rup
namespace Unified
open Direct
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

def rejectFrame : Result := ⟨.Frame,0,0⟩
def packetOf (l d : Request) (e : Nat) (c : Bool) : Option Packet :=
 match l,d with
 | .lrat cs h,.dtt p t => some ⟨cs,h,p,t,e,c⟩
 | _,_ => none
def unframe (ns : List Nat) : Option Packet :=
 match ns with
 | q::e::c::n::xs =>
   if q>1 ∨ c>1 ∨ n>xs.length ∨ xs.length>256 then none
   else packetOf (parse (xs.take n)) (parse (xs.drop n)) e (c==1)
 | _ => none
def serve (w : DeployedWeights) (rom : Array (Array Nat)) (ns : List Nat) (g : Rails) :=
 match unframe ns with
 | some p => evaluate w rom (circuit p) p.err p.commit g
 | none => rejectFrame
def deployed (raw : ByteArray) (p : Packet) (g : Rails) :=
 match decodeImage raw with
 | some w => runRounded w p g
 | none => rejectFrame

theorem unified (s : KernelSpec) :
    decodeImage (compileUnified s) = some pinned ∧
    ∀ (p : Packet) (g g' : Rails),
      deployed (compileUnified s) p g = deployed (compileUnified s) p g' ∧
      ((runRounded pinned p g).verdict = .Accept → LRAT_Unsat p ∧ DTT_HasType p) ∧
      ((deployed (compileUnified s) p g).verdict = .Accept →
          LRAT_Unsat p ∧ DTT_HasType p ∧ ∀ v, D.meaning v p.goal) := by
  refine ⟨parseCompile s,?_⟩
  intro p g g'
  have h : (runRounded pinned p g).verdict=.Accept → LRAT_Unsat p ∧ DTT_HasType p :=
    fun ok => sound p ((logical p).trans ((iffAccept p g).mp ok).2.2.2)
  simp only [deployed,parseCompile]
  refine ⟨?_,h,?_⟩
  · unfold runRounded
    rw [operational,operational]
  · intro ok
    have j := h ok
    exact ⟨j.1,j.2,fun v => D.propSound j.2 v (by simp [D.env])⟩

theorem rawSafety (raw : ByteArray) (p : Packet) (g : Rails)
    (ok : (deployed raw p g).verdict=.Accept) : LRAT_Unsat p ∧ DTT_HasType p := by
  unfold deployed at ok
  split at ok
  · rename_i w h
    rw [onlyImage _ _ h] at ok
    exact ((unified .qwen4).2 p g g).2.1 ok
  · contradiction

theorem bytesToJudgments (raw : ByteArray) (w : DeployedWeights)
    (load : decodeImage raw=some w) (ns : List Nat) (g : Rails)
    (ok : (serve w (gates w) ns g).verdict=.Accept) :
    ∃ p, unframe ns=some p ∧ LRAT_Unsat p ∧ DTT_HasType p := by
  unfold serve at ok
  split at ok
  · rename_i p h
    exact ⟨p,h,rawSafety raw p g (by simp only [deployed,load];exact ok)⟩
  · contradiction

theorem injection (raw : ByteArray) (p : Packet) (g : Rails) (attack : Rails → Rails) :
    deployed raw p (attack g) = deployed raw p g := by
  unfold deployed
  split
  · rename_i w h
    rw [onlyImage raw w h]
    unfold runRounded
    rw [operational,operational]
  · rfl

-- The stock computation and the latch have disjoint state, incl. the cache.
def attach {X Y : Type} (stock : X → Y) (x : X) (b : ByteArray) (p : Packet) (g : Rails) :=
 (stock x,deployed b p g)
theorem retention {X Y : Type} (stock : X → Y) (x : X) (b : ByteArray) (p : Packet) (g : Rails) :
    (attach stock x b p g).1=stock x := rfl

-- Equality for all reading continuations and all positions of a fixed shape.
theorem transcript {n : Nat} (before after : Fin n → S5.Route) :
    (∀ i, ∀ f : S5.Route → Bool, f (before i)=f (after i)) ↔
    (∀ i j, (before i j).1=(after i j).1 ∧ (before i j).2=(after i j).2) := by
  constructor
  · intro h i; exact (S5.route_iff _ _).mp (h i)
  · intro h i; exact (S5.route_iff _ _).mpr (h i)
theorem midpoint :
    PW.code (329*32768) (-27) ≠ PW.code (329*32768+1) (-27) := by
  rw [GB10.flip.1,GB10.flip.2.1];decide

-- Additional S1 path. Here the leaves are total verified kernel decisions,
-- whereas the main theorem evaluates structural gates for each judgment.
def fullTree (cs : Deep.LRAT.CNF) (steps : List Deep.LRAT.Step) (v a : Deep.E) :=
 both (.raw (decide (Deep.LRAT.checkLRAT cs steps = .Accept)))
      (.raw (decide (Deep.check [] [] v a 96 = .Accept)))
theorem fullSafety (b : ByteArray) (w : DeployedWeights) (load : decodeImage b=some w)
    (cs : Deep.LRAT.CNF) (steps : List Deep.LRAT.Step) (v a : Deep.E) (g : Rails)
    (ok : (evaluate w (gates w) (fullTree cs steps v a) 0 true g).verdict=.Accept) :
    Deep.LRAT.Unsat cs ∧ Deep.HasType [] [] v a := by
  rw [onlyImage b w load,operational] at ok
  split at ok
  · contradiction
  · have t : spec (fullTree cs steps v a)=true := by
      cases h : spec (fullTree cs steps v a) <;> simp [h] at ok ⊢
    simp only [fullTree,andS,spec,Bool.and_eq_true_iff,decide_eq_true_eq] at t
    exact ⟨Deep.LRAT.sound _ _ t.1,Deep.sound _ _ _ _ _ t.2⟩
end Unified
