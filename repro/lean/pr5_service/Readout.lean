import Physical
import Main
namespace Unified
set_option maxHeartbeats 4000000
-- Sum of squares in units 2^-94, accumulated from the two ballast
-- coordinates. Each following payload square rounds away separately.
def accumulate (z : Int) (ns : List Nat) :=
 ns.foldl (fun a x => r32 (a+(x*x:Nat))) z
theorem smallSquare (u : Nat) (h : u≤65536) :
    r32 ((2:Int)^107+u)=2^107 := by
  let a := (2:Int)^107+u
  have g : a.natAbs.log2=107 := by
    have k : 2^107 ≤ a.natAbs := by unfold a;omega
    have l : a.natAbs < 2^108 := by unfold a;omega
    have nz : a.natAbs≠0 := by omega
    have x := (Nat.le_log2 nz).mpr k
    have y := (Nat.log2_lt nz).mpr l
    omega
  change r32 a=_
  unfold r32
  rw [g,ite_eq_right (show ¬a.natAbs<16777216 by unfold a;omega)]
  change evenRound a (2^84)=_
  unfold evenRound a
  dsimp only
  split <;> omega

theorem stable (ns : List Nat) (h : ∀ i ∈ ns, i≤256) :
    accumulate (2^107) ns=2^107 := by
  induction ns with
  | nil => rfl
  | cons x xs ih =>
    have b := h x (by simp)
    have m : x*x≤65536 := Nat.mul_le_mul b b
    simp only [accumulate,List.foldl_cons,smallSquare (x*x) m]
    exact ih (fun j hj => h j (by simp [hj]))

-- Divide by 128 and convert from units 2^-94 to units 2^-43.
-- Epsilon is RN32(10^-6) in units of 2^-43.
def energy (ns : List Nat) :=
 r32 (accumulate (2^107) ns / 2^58 + (PW.rn (2^43) 1000000 : Nat))
theorem rms (ns : List Nat) (h : ∀ i ∈ ns, i≤256) :
    energy ns=(8*8)*2^43 := by
  unfold energy
  rw [stable ns h]
  decide +kernel

-- Query gain 1/16, zero partner, BF16 conversion, RMS denominator 8
-- (a perfect square test), BF16 mantissa at exponent -50, then gain 2^50.
def readHead (ns : List Nat) (x : Nat) :=
 if energy ns=64*2^43 then
   PW.readNat (PW.mag (PW.code (castRead x) (-50)) / 2^83)-1
 else 256
theorem scaled : ∀ x : Fin 257, PW.mag (PW.code x.val (-50)) / 2^83=x.val :=
  by decide +kernel
theorem readRefines (ns : List Nat) (h : ∀ i ∈ ns, i≤256) (x : Nat) (hx : x≤256) :
    readHead ns x=paired x := by
  have a := (bytePorts ⟨x,by omega⟩).2
  have b := scaled ⟨x,by omega⟩
  change castRead x=x at a
  change PW.mag (PW.code x (-50)) / 2^83=x at b
  simp [readHead,rms ns h,paired,a,b]

-- Every active wire reads correctly even with arbitrary other bounded lanes.
theorem writeRead (ns : List Nat) (h : ∀ i ∈ ns, i≤256)
    (x b : Nat) (hx : 1≤x ∧ x≤256) (hb : b≤255) :
    readHead ns (store x b)=b := by
  rw [readRefines ns h _ (by rw [put _ _ hx hb];omega),roundtrip x b hx hb]
-- BF16 at every expert multiply and each partial addition (units 1/8).
def eight (t : Nat) :=
 (List.range 8).foldl (fun s _ => PW.mag (PW.code (s+PW.readNat t) (-3))/2^130) 0
theorem replicas : eight 0=0 ∧ eight 1=8 := by decide +kernel
theorem routed (o : Direct.Op) (a b : Bool) :
    eight (value pinned (address o) (col a b)) =
    8*(if Direct.truth o a b then 1 else 0) := by
  rw [table]
  cases Direct.truth o a b
  · exact replicas.1
  · exact replicas.2

theorem service (s : KernelSpec) (w : DeployedWeights)
    (h : decodeImage (compileUnified s)=some w) (xs : List Nat) (g : Rails) :
    let res := serve w (gates w) xs g
    (∀ f : Rails → Rails, serve w (gates w) xs (f g)=res) ∧
    (flag res.verdict=0 → ∃ p, unframe xs=some p ∧ LRAT_Unsat p ∧ DTT_HasType p ∧
       published res 73=255) ∧
    (flag res.verdict≠0 → published res 73=73) := by
  intro res
  have e : flag res.verdict=0 ↔ res.verdict=.Accept := by cases res.verdict <;> decide
  refine ⟨?_,?_,?_⟩
  · intro f
    unfold res serve
    rw [onlyImage _ _ h]
    split
    · rw [operational,operational]
    · rfl
  · intro a
    obtain ⟨p,hp,j,k⟩ := bytesToJudgments _ _ h xs g (e.mp a)
    refine ⟨p,hp,j,k,?_⟩
    have eq : res=runRounded pinned p g := by
      simp only [res,serve,hp,onlyImage _ _ h,runRounded]
    have z := e.mp a
    rw [eq] at z ⊢
    rw [publication,ite_eq_left z]
  · intro a;exact ite_eq_right (fun z => a (e.mpr z))
end Unified
