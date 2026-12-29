import Init
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
namespace PW

/-- Signed finite values are in units of 2^(-133). Signed zero retained in sign bit. -/
inductive Value where
  | finite (sign : Bool) (mag : Nat)
  | inf (sign : Bool)
  | nan (sign : Bool) (payload : Nat)
  deriving DecidableEq, Repr
def mag (w : Nat) : Nat :=
  if w < 128 then w else (128 + w % 128) * 2^(w/128 - 1)
def classify (raw : Fin 65536) : Value :=
  let w := raw.val % 32768
  let neg := decide (32768 ≤ raw.val)
  if w < 32640 then .finite neg (mag w)
  else if w = 32640 then .inf neg else .nan neg (w-32640)

/-- Nearest integer, ties to even. Denominators in the converter are powers of two. -/
def rn (a b : Nat) : Nat :=
  let q := a/b
  let r := a%b
  if 2*r > b ∨ (2*r = b ∧ q%2=1) then q+1 else q

theorem halfUnit (a b : Nat) (hb : 0 < b) :
    2*a ≤ 2*(b*rn a b)+b ∧ 2*(b*rn a b) ≤ 2*a+b := by
  have h := Nat.mod_add_div a b
  have k := Nat.mod_lt a hb
  simp only [rn]
  split
  · rw [Nat.mul_add,Nat.mul_one]
    omega
  · omega

/-- Finite dyadic m * 2^e to unsigned BF16 encoding. A rounded significand
    of 256 carries through the code boundary, including overflow to infinity. -/
def code (m : Nat) (e : Int) : Nat :=
  if m=0 then 0 else
  let j := max (-126 : Int) (e + m.log2)
  let shift := e + 7 - j
  let q := rn (m * 2^shift.toNat) (2^(-shift).toNat)
  min 32640 ((j+126).toNat*128+q)
def encode (neg : Bool) (m : Nat) (e : Int) : Nat :=
  (if neg then 32768 else 0) + code m e
theorem width (m : Nat) (e : Int) : code m e ≤ 32640 := by
  unfold code
  split
  · decide
  · exact Nat.min_le_left _ _

def exactAt (n : Nat) : Prop := mag (code n 0) = n * 2^133
instance (n : Nat) : Decidable (exactAt n) := inferInstanceAs (Decidable (_ = (_ : Nat)))
theorem consecutive : ∀ i : Fin 257, exactAt i.val := by decide +kernel
theorem scalarCliff : code 257 0 = code 256 0 ∧ code 259 0 = code 260 0 ∧
    ¬ exactAt 257 := by decide +kernel
theorem exceptional :
    classify 32768 = .finite true 0 ∧ classify 32640 = .inf false ∧
    classify 65408 = .inf true ∧ classify 32705 = .nan false 65 ∧
    code 1 (-134) = 0 ∧ code 3 (-134) = 2 ∧ code 511 119 = 32640 := by decide +kernel

def readNat (n : Nat) : Nat := mag (code n 0) / 2^133
def bf (n : Int) : Int := if n<0 then -(readNat n.natAbs : Int) else ↑(readNat n.natAbs)
theorem integerExact (a : Int) (ha : -256 ≤ a ∧ a ≤ 256) : bf a = a := by
  have h : exactAt a.natAbs := consecutive ⟨a.natAbs, by omega⟩
  unfold exactAt at h
  have v : readNat a.natAbs = a.natAbs := by
    unfold readNat
    rw [h,Nat.mul_div_cancel _ (by decide : 0 < 2^133)]
  unfold bf
  rw [v]
  split <;> omega

/-- Twice an E2M1 number. The sign on zero is irrelevant in the comparison lane. -/
def twice (i : Nat) : Int :=
  let m : Int := match i%8 with
    | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 6 | 6 => 8 | _ => 12
  if i < 8 then m else -m
/-- UE4M3 in units of 2^(-9). Invalid bytes never enter the linear map. -/
def scale (s : Nat) : Option Nat :=
  if s>126 then none else if s<8 then some s else some ((8+s%8)*2^(s/8-1))
def nv (n s : Nat) : Option Int :=
  if n≥16 then none else (scale s).map fun z => twice n * z
theorem alphabet :
    nv 4 48 = some 1024 ∧ nv 12 48 = some (-1024) ∧ nv 0 48 = some 0 ∧
    nv 7 126 = some 2752512 ∧ nv 8 0 = some 0 ∧ nv 1 127 = none ∧
    nv 16 48 = none ∧ nv 4 128 = none := by decide +kernel

def nibble (byte pos : Nat) := if pos%2=0 then byte%16 else (byte/16)%16
def entry (i j : Nat) := nv (nibble (if i=j/2 then 196 else 0) j) 48
def want (i j : Nat) : Int :=
  if 2*i=j then 1024 else if 2*i+1=j then -1024 else 0
theorem group16 : ∀ i : Fin 8, ∀ j : Fin 16, entry i.val j.val = some (want i.val j.val) := by
  decide +kernel
def rowNorm (i : Nat) := ((List.range 16).map fun j => ((entry i j).getD 0).natAbs).sum
theorem rowBudget : ∀ i : Fin 8, rowNorm i.val = 2048 := by decide +kernel

end PW
