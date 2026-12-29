import Join
import Bridge
namespace Unified
set_option maxHeartbeats 3000000

-- Layout: materialize the logical stack from its bottom, with a reset suffix.
def slots (s : RoundedState) (i : Nat) := s.reverse[i]?.getD 1
def valid (s : RoundedState) := ∀ x ∈ s, ∃ b : Bool, x=image b
theorem slotBound (s : RoundedState) (h : valid s) (i : Nat) :
    1 ≤ slots s i ∧ slots s i ≤ 256 := by
  unfold slots
  cases e : s.reverse[i]? with
  | none => decide
  | some x =>
    have t := List.mem_of_getElem? e
    obtain ⟨b,rfl⟩ := h x (List.mem_reverse.mp t)
    exact legal b

theorem preserves (w : DeployedWeights) (t : Token) (s : RoundedState)
    (h : valid s) : valid (neuralStepRounded w s t) := by
  cases t with
  | literal b =>
    simp only [neuralStepRounded,step,allocate]
    intro x hx;rcases List.mem_cons.mp hx with rfl|m
    · exact ⟨_,rfl⟩
    · exact h x m
  | node o =>
    cases s with
    | nil => simp [valid,neuralStepRounded,step]
    | cons y ys =>
      cases ys with
      | nil => simp [valid,neuralStepRounded,step]
      | cons x xs =>
        obtain ⟨a,rfl⟩ := h x (by simp)
        simp only [neuralStepRounded,step,overwrite]
        intro v hv;rcases List.mem_cons.mp hv with rfl|m
        · exact ⟨_,rfl⟩
        · exact h v (by simp [m])
theorem validPrefix (w : DeployedWeights) (ts : List Token) (s : RoundedState) (h : valid s) :
    valid (execute w ts s) := by
  induction ts generalizing s with
  | nil => exact h
  | cons t ts ih => exact ih _ (preserves w t s h)

def address2 (i : Nat) := (i/124,4+i%124)
theorem indexed (i : Nat) (h : i<15748) :
    (address2 i).1 <127 ∧ 4≤(address2 i).2 ∧ (address2 i).2 <128 ∧
    (address2 i).1*124+((address2 i).2-4)=i := by
  simp only [address2];omega

-- A full coordinate refinement, including resets of popped slots.
def issue (old new : Nat → Nat) (i : Nat) :=
 if old i = new i then old i else store (old i) (new i-1)
theorem embodied (w : DeployedWeights) (ts : List Token) (t : Token) :
    let s := execute w ts []
    let r := neuralStepRounded w s t
    issue (slots s) (slots r)=slots r := by
  intro s r
  have h : valid s := validPrefix w ts [] (by simp [valid])
  have k : valid r := preserves w t s h
  funext i
  have u := slotBound r k i
  unfold issue
  split
  · assumption
  · rw [put _ _ (slotBound s h i) (by omega)]
    omega

-- An unchanged ballast cell under a zero pulse, in units of 2^-76.
-- 2^10 / 2^-43 = 2^53.
theorem ballast :
    r32 (2^86 + r32 (-(2^53))) = 2^86 ∧
    r32 (2^94*(128*8^2) + 124*256^2)=2^94*(128*8^2) := by
  decide +kernel

theorem endToEnd (s : KernelSpec) (p : Packet) (g : Rails) (old : RoundedState)
    {X Y : Type} (stock : X → Y) (x : X) :
    decodeImage (compileUnified s)=some pinned ∧
    (∀ edit : Rails → Rails, deployed (compileUnified s) p (edit g)=deployed (compileUnified s) p g) ∧
    (attach stock x (compileUnified s) p g).1=stock x ∧
    ((deployed (compileUnified s) p g).verdict=.Accept →
      LRAT_Unsat p ∧ DTT_HasType p ∧ (transact pinned p g old).2=[256]) ∧
    ((deployed (compileUnified s) p g).verdict≠.Accept → (transact pinned p g old).2=old) := by
  refine ⟨parseCompile _,injection _ _ _,rfl,?_,?_⟩
  · intro h
    have r := ((unified s).2 p g g).2.2 h
    exact ⟨r.1,r.2.1,publish p g old (by simpa only [deployed,parseCompile] using h)⟩
  · intro h;exact rollback _ _ _ _ (by simpa only [deployed,parseCompile] using h)
end Unified
