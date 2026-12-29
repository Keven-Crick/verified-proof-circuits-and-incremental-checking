import Image
import Independent
namespace Unified
open Direct
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

inductive Token where
 | literal (b : Bool)
 | node (op : Op)
abbrev RoundedState := List Nat
def emit : W → List Token
 | .raw b => [.literal b]
 | .gate o l r => emit l ++ emit r ++ [.node o]

def symbol (b : Bool) : Nat := if b then 255 else 0
def image (b : Bool) := symbol b + 1
def sense (x : Nat) := paired x == 255
theorem bound (b : Bool) : symbol b ≤ 255 := by cases b <;> decide
theorem legal (b : Bool) : 1 ≤ image b ∧ image b ≤ 256 := by cases b <;> decide
theorem recover (b : Bool) : sense (image b)=b := by
  unfold sense image
  rw [fetch _ (bound b)]
  cases b <;> decide
def patch (x : Nat) (v : Bool) := store x (symbol v)
theorem overwrite (a b : Bool) : patch (image a) b = image b :=
 put _ _ (legal a) (bound b)
theorem allocate (b : Bool) : patch 1 b=image b := put _ _ (by decide) (bound b)

-- Persistent active prefix, top first. Unallocated cells are at the shifted reset value 1.
def step (rom : Array (Array Nat)) (st : RoundedState) : Token → RoundedState
 | .literal b => patch 1 b :: st
 | .node o =>
    match st with
    | y::x::rest => patch x (fetchGate rom o (sense x) (sense y)) :: rest
    | _ => []
def neuralStepRounded (w : DeployedWeights) := step (gates w)
def execute (w : DeployedWeights) (t : List Token) (s : RoundedState) :=
 t.foldl (neuralStepRounded w) s

theorem stack (t : W) (s : RoundedState) :
    execute pinned (emit t) s=image (spec t)::s := by
  induction t generalizing s with
  | raw b =>
    simp [execute,emit,neuralStepRounded,step,allocate,spec]
  | gate o l r a b =>
    unfold execute at *
    simp only [emit,List.foldl_append,a,b,List.foldl_cons,List.foldl_nil]
    simp only [neuralStepRounded,step,recover,fromBank,overwrite,spec]

theorem perToken (p : Array (Array Nat)) (s : RoundedState) (t : Token) :
    (step p s t).length ≤ s.length+1 := by
  cases t with
  | literal => simp [step]
  | node o =>
    cases s with
    | nil => simp [step]
    | cons x xs => cases xs <;> simp [step]

theorem room (w : DeployedWeights) (ts : List Token) (s : RoundedState) :
    (execute w ts s).length ≤ s.length + ts.length := by
  induction ts generalizing s with
  | nil => simp [execute]
  | cons t ts ih =>
    have z := ih (step (gates w) s t)
    have y := perToken (gates w) s t
    simp only [execute,List.foldl_cons,List.length_cons,neuralStepRounded] at *
    omega

theorem capacity (w : DeployedWeights) (pre post : List Token)
    (cap : (pre++post).length ≤ 15748) :
    (execute w pre []).length ≤ 127*124 := by
  have h := room w pre []
  simp at cap h
  omega

inductive Verdict where
 | Accept | Reject | Inconclusive | Abort | Frame
 deriving DecidableEq, Repr
structure Packet where
 cs : List L.Clause
 proof : L.Proof
 term : D.Term
 goal : D.Ty
 err : Nat
 commit : Bool
def LRAT_Unsat (p : Packet) := L.Unsat p.cs
def DTT_HasType (p : Packet) := D.HasType [] p.term p.goal
def circuit (p : Packet) :=
 both (L.check (L.db p.cs) p.proof) (D.check [] p.term p.goal)
def exact (p : Packet) :=
 L.validate (L.db p.cs) p.proof && D.infer [] p.term p.goal

theorem logical (p : Packet) : spec (circuit p) = exact p := by
  apply Bool.eq_iff_iff.mpr
  simp only [circuit,andS,Bool.and_eq_true_iff,L.direct,D.direct,exact]
theorem sound (p : Packet) (h : spec (circuit p)=true) :
    LRAT_Unsat p ∧ DTT_HasType p := by
  unfold circuit at h
  rw [andS,Bool.and_eq_true_iff] at h
  exact ⟨L.sound _ _ h.1,D.sound _ _ _ h.2⟩

def threshold (s : Bool) (e : Nat) :=
 decide (((if s then 0 else 1024 : Int)-e).natAbs ≤ 512)
theorem margin (s : Bool) (e : Nat) (ok : e≤511) : threshold s e=s := by
  cases s <;> simp [threshold] <;> omega
theorem cliff : threshold false 511=false ∧ threshold false 512=true ∧
    threshold true 511=true := by decide +kernel

structure Result where
 verdict : Verdict
 count : Nat
 seen : Nat
 deriving DecidableEq, Repr
-- No generative value participates in RAM addressing or any gate.
def evaluate (w : DeployedWeights) (rom : Array (Array Nat)) (t : W)
    (e : Nat) (commit : Bool) (g : Rails) : Result :=
 let ts := emit t
 if ts.length > u16 w 19 ∨ e > u16 w 18 then ⟨.Inconclusive,ts.length,0⟩
 else
 let st := ts.foldl (step rom) []
 let seen := port w g (paired (st.headD 1))
 let v := if !commit then Verdict.Abort else
          if threshold (seen==255) e then Verdict.Accept else Verdict.Reject
 ⟨v,ts.length,seen⟩
def runRounded (w : DeployedWeights) (p : Packet) (g : Rails) :=
 evaluate w (gates w) (circuit p) p.err p.commit g

theorem limit : u16 pinned 18=511 ∧ u16 pinned 19=15748 := by
  obtain ⟨_,_,_,_,_,a,b,_⟩ := housing
  exact ⟨a,b⟩

theorem operational (t : W) (e : Nat) (c : Bool) (g : Rails) :
    evaluate pinned (gates pinned) t e c g =
    (if (emit t).length>15748 ∨ e>511 then ⟨.Inconclusive,(emit t).length,0⟩
     else ⟨if !c then .Abort else if spec t then .Accept else .Reject,
            (emit t).length,symbol (spec t)⟩ : Result) := by
  have k := stack t []
  unfold execute neuralStepRounded at k
  simp only [evaluate,limit.1,limit.2,k,masked,List.headD_cons,image,fetch _ (bound _)]
  split
  · rfl
  · rename_i small
    rw [margin _ _ (by omega)]
    cases spec t <;> rfl

theorem iffAccept (p : Packet) (g : Rails) :
    (runRounded pinned p g).verdict=.Accept ↔
      (emit (circuit p)).length ≤ 15748 ∧ p.err ≤ 511 ∧ p.commit=true ∧ exact p=true := by
  unfold runRounded
  rw [operational,logical]
  split
  · rename_i h
    simp
    omega
  · rename_i h
    have t : (emit (circuit p)).length ≤ 15748 := by omega
    have u : p.err ≤ 511 := by omega
    cases p.commit <;> cases exact p <;> simp [t,u]

def transact (w : DeployedWeights) (pkt : Packet) (g : Rails) (old : RoundedState) :=
 let r := runRounded w pkt g
 (r,if r.verdict=.Accept then execute w (emit (circuit pkt)) [] else old)
theorem rollback (w : DeployedWeights) (p : Packet) (g : Rails) (old : RoundedState)
    (bad : (runRounded w p g).verdict ≠ .Accept) :
    (transact w p g old).2=old := by simp [transact,bad]

theorem publish (p : Packet) (g : Rails) (s : RoundedState)
    (ok : (runRounded pinned p g).verdict=.Accept) :
    (transact pinned p g s).2=[256] := by
  have h := (iffAccept p g).mp ok
  simp [transact,ok,stack,logical,h.2.2.2,image,symbol]
end Unified
