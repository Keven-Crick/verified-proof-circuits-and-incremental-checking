prelude
import Registers
namespace SWSP.Tape
open SWSP.Registers

-- Data are the body bytes, after the outer offsets and sentinel checks.
abbrev Table := Nat → Nat → Nat
def Bits (w : Table) := ∀ i j, i < 32 → j < 4 → w i j < 2

def encode : Circuit → List Nat → List Nat
  | .input b _, rest => (32+b)::rest
  | .gate g _ a b, rest => encode a (encode b (g::rest))

def fits : Circuit → Nat → Prop
  | .input .., d => d < 64
  | .gate _ _ a b, d => fits a d ∧ fits b (d+1)

def run (w : Table) : List Nat → Nat → Nat → Option Nat
  | [], d, u => if d = 1 then some u else none
  | g::xs, d, u =>
    if g < 32 then
      if 2 ≤ d then run w xs (d-1) (pop2 u (w g (u%4))) else none
    else if g < 34 ∧ d < 64 then run w xs (d+1) (push u (g-32)) else none

def check (w : Table) (xs : List Nat) :=
  if xs.length ≤ 8192 then run w xs 0 0 else none

theorem bit {w : Table} (hw : Bits w) (a : Circuit) : eval (dense w) a < 2 := by
  rw [(whole w hw a).1]
  exact (whole w hw a).2

theorem safe {w : Table} (hw : Bits w) (xs : List Nat) (d u v : Nat)
    (s : inv u d) (ok : run w xs d u = some v) : v < 2 := by
  induction xs generalizing d u with
  | nil =>
    simp [run] at ok
    rcases ok with ⟨rfl, rfl⟩
    exact s.1
  | cons g xs ih =>
    rw [run] at ok
    split at ok
    · rename_i h
      split at ok
      · rename_i hd
        have e := replaceBound u (d-2) _ (by rwa [show d-2+2=d by omega])
          (hw g (u%4) h (by omega))
        rw [show d-2+1=d-1 by omega] at e
        exact ih _ _ e ok
      · contradiction
    · rename_i h
      split at ok
      · rename_i hd
        exact ih _ _ (put u d _ s hd.2 (by omega)) ok
      · contradiction

theorem emit {w : Table} (hw : Bits w) (a : Circuit) (xs : List Nat)
    (d u : Nat) (h : fits a d) :
    run w (encode a xs) d u = run w xs (d+1) (push u (eval (dense w) a)) := by
  induction a generalizing xs d u with
  | input b hb =>
    rw [fits] at h
    have off : ¬32+b < 32 := by omega
    have room : 32+b < 34 ∧ d < 64 := by omega
    simp only [encode,run,ite_eq_right off,ite_eq_left room,eval,Nat.add_sub_cancel_left]
  | gate g hg a b ia ib =>
    rw [fits] at h
    rw [encode,ia _ _ _ h.1,ib _ _ _ h.2,run,ite_eq_left hg,ite_eq_left (by omega)]
    rw [reduce u _ _ g w (bit hw a) (bit hw b),eval]
    rfl

def forest : List Circuit → List Nat → List Nat
  | [], xs => xs
  | a::s, xs => forest s (encode a xs)
def ready : List Circuit → Prop
  | [] => True
  | a::s => fits a s.length ∧ ready s
def value (w : Table) : List Circuit → Nat
  | [] => 0
  | a::s => push (value w s) (eval (dense w) a)

-- Parse every successful execution back into a bounded tree.
theorem recover {w : Table} (hw : Bits w) (xs : List Nat) (s : List Circuit)
    (r : ready s) (v : Nat) (ok : run w xs s.length (value w s) = some v) :
    ∃ c, forest s xs = encode c [] ∧ fits c 0 ∧ v = eval (dense w) c := by
  induction xs generalizing s with
  | nil =>
    simp [run] at ok
    match s with
    | [] => simp at ok
    | [a] => exact ⟨a,rfl,r.1,by simpa [value,push] using ok.2.symm⟩
    | _::_::_ => simp at ok;omega
  | cons g xs ih =>
    rw [run] at ok
    by_cases h : g < 32
    · rw [ite_eq_left h] at ok
      match s with
      | [] => simp at ok
      | [_] => simp at ok
      | b::a::s =>
        rw [ite_eq_left (by simp)] at ok
        simp only [List.length_cons,value,Nat.add_sub_cancel] at ok
        rw [reduce _ _ _ g w (bit hw a) (bit hw b)] at ok
        simp only [ready,List.length_cons] at r
        exact ih (.gate g h a b :: s) ⟨⟨r.2.1,r.1⟩,r.2.2⟩ ok
    · rw [ite_eq_right h] at ok
      split at ok
      · rename_i hg
        have hb : g-32 < 2 := by omega
        have q := ih (.input (g-32) hb :: s) ⟨hg.2,r⟩ ok
        rw [forest,encode,show 32+(g-32)=g by omega] at q
        exact q
      · contradiction

theorem iffDense {w : Table} (hw : Bits w) (xs : List Nat) (v : Nat) :
    check w xs = some v ↔ xs.length ≤ 8192 ∧
      ∃ c, xs = encode c [] ∧ fits c 0 ∧ v = eval (dense w) c := by
  unfold check
  constructor
  · intro ok
    split at ok
    · rename_i h
      exact ⟨h,recover hw xs [] (by trivial) v ok⟩
    · contradiction
  · rintro ⟨h,c,rfl,fit,rfl⟩
    rw [ite_eq_left h,emit hw c [] 0 0 fit]
    simp [run,push]

def masks (i : Nat) :=
  match i with
  | 25 | 28 => 14
  | 26 => 9
  | 27 => 3
  | 30 => 0
  | 31 => 15
  | _ => 8
def sealed (i j : Nat) := (masks i / 2^j)%2

theorem wire (xs : List Nat) (v : Nat) :
    check sealed xs = some v ↔ xs.length ≤ 8192 ∧
      ∃ c, xs = encode c [] ∧ fits c 0 ∧ v = eval (dense sealed) c :=
  iffDense (by intro i j _ _;unfold sealed;omega) xs v

#print axioms safe
#print axioms emit
#print axioms recover
#print axioms iffDense
#print axioms wire
end SWSP.Tape
