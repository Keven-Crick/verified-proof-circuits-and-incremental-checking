import Format
namespace Unified
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

-- FP32 in units 2^-43 at the inner operation and 2^-76 at the outer.
-- For this finite envelope every nonzero input is normal.
def evenRound (z s : Int) : Int :=
 let q := (z+s/2)/s
 if z%s=s/2 ∧ q%2=1 then (q-1)*s else q*s
def r32 (z : Int) : Int :=
 if z.natAbs < 16777216 then z else
 evenRound z (2^(z.natAbs.log2-23))

theorem localGrid (q x : Int) (k : Nat) (lo : 9≤k) (hi : k≤18)
    (hx : 0≤x) (xx : x≤256) :
    evenRound (8589934592*q-x) (2^k) = 8589934592*q := by
  have h : k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    unfold evenRound <;> dsimp only <;> split <;> omega

theorem corridor (q x : Int) (hq : q≠0) (b : -256 ≤ q ∧ q ≤ 256)
    (hx : 0≤x) (xx : x≤256) :
    r32 (8589934592*q-x) = 8589934592*q := by
  let a := (8589934592*q-x).natAbs
  have lb : 4294967296 ≤ a := by unfold a;omega
  have ub : a < 4398046511104 := by unfold a;omega
  have nz : a ≠ 0 := by omega
  have h : 32 ≤ a.log2 := (Nat.le_log2 nz).mpr (by exact lb)
  have k : a.log2 < 42 := (Nat.log2_lt nz).mpr (by exact ub)
  unfold r32
  rw [ite_eq_right (show ¬ a < 16777216 by omega)]
  exact localGrid q x (a.log2-23) (by omega) (by omega) hx xx

def castDelta (n : Nat) := PW.mag (PW.code n (-10)) / 2^123
def castRead (n : Nat) := PW.mag (PW.code n (-47)) / 2^86
theorem bytePorts : ∀ i : Fin 257, castDelta i.val=i.val ∧ castRead i.val=i.val :=
  by decide +kernel

def signed (d : Int) : Int :=
 if d<0 then -(castDelta d.natAbs : Int) else castDelta d.natAbs
theorem signedExact (d : Int) (lo : -256≤d) (hi : d≤256) : signed d=d := by
  have h : castDelta d.natAbs=d.natAbs := (bytePorts ⟨d.natAbs,by change d.natAbs < 257;omega⟩).1
  unfold signed
  rw [h]
  split <;> omega

-- The inner BF16 signed pulse and the state subtraction feed the rounded MAC.
-- A stored tick x denotes x*2^-43, with x = byte+1.
def pulse (x d : Int) : Int :=
 r32 (8589934592*x + r32 (8589934592*signed d-x))
theorem exactPulse (x y : Int) (hx : 1≤x ∧ x≤256) (hy : 1≤y ∧ y≤256) :
    pulse x (y-x)=8589934592*y := by
  unfold pulse
  rw [signedExact _ (by omega) (by omega)]
  by_cases e : y=x
  · subst y
    rw [show 8589934592*(x-x)-x = -x by omega]
    have a : r32 (-x) = -x := ite_eq_left (by omega)
    rw [a, Int.add_neg_eq_sub]
    exact corridor x x (by omega) (by omega) (by omega) (by omega)
  · rw [corridor (y-x) x (by omega) (by omega) (by omega) (by omega)]
    rw [show 8589934592*x+8589934592*(y-x)=8589934592*y-0 by omega]
    exact corridor y 0 (by omega) (by omega) (by omega) (by omega)

def store (x b : Nat) : Nat := (pulse x (((b+1:Nat):Int)-x)).toNat / 8589934592
def paired (x : Nat) : Nat := PW.readNat (castRead x * 8 / 8) - 1
theorem put (x b : Nat) (hx : 1≤x ∧ x≤256) (hb : b≤255) : store x b=b+1 := by
  unfold store
  rw [exactPulse x (↑(b+1:Nat)) (by omega) (by omega)]
  omega
theorem fetch (b : Nat) (hb : b≤255) : paired (b+1)=b := by
  have l : castRead (b+1)=b+1 := (bytePorts ⟨_,by omega⟩).2
  have r : PW.exactAt (b+1) := PW.consecutive ⟨_,by omega⟩
  unfold PW.exactAt at r
  simp [paired,l,PW.readNat,r,Nat.mul_div_cancel _ (show 0 < 2^133 by decide)]
theorem roundtrip (x b : Nat) (hx : 1≤x ∧ x≤256) (hb : b≤255) :
    paired (store x b)=b := by rw [put x b hx hb,fetch _ hb]

abbrev RAM := Fin 127 → Fin 124 → Fin 256
def writeRow (m : RAM) (i : Fin 127) (b : Fin 124 → Fin 256) : RAM :=
 fun k j => if k=i then ⟨paired (store ((m k j).val+1) (b j).val),by
   rw [roundtrip _ _ (by omega) (by omega)];exact (b j).isLt⟩ else m k j
theorem selected (m : RAM) (i : Fin 127) (b : Fin 124 → Fin 256) :
    writeRow m i b i=b := by
  funext j;apply Fin.ext
  simp only [writeRow]
  exact roundtrip _ _ (by omega) (by omega)
theorem disjoint (m : RAM) (i k : Fin 127) (b : Fin 124 → Fin 256) (h : k≠i) :
    writeRow m i b k=m k := by funext j;simp [writeRow,h]
theorem footprint :
    416*15748 < 100*(128*128*4) ∧ 100*(128*128*4)<417*15748 ∧
    2*(1024/16)^2=128*8^2 ∧ 124*256^2 < (2:Nat)^43 := by decide +kernel
end Unified
