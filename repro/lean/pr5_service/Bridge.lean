import Interface
import Witness
import Port
namespace Unified
set_option maxHeartbeats 4000000
-- 256 positive masses after exponentiation, eight strictly largest.
def mass (u i : Nat) := if i=0 then 539 else if i<7 then 538 else
 if i=7 then 329 else if i=8 then u else 1
theorem oneRow (i : Nat) :
    (mass 188 i ≠ mass 187 i ↔ i=8) ∧
    (328 < mass 188 i ↔ i<8) ∧ (328 < mass 187 i ↔ i<8) := by
  unfold mass
  repeat' first | split | omega
def total (u : Nat) := ((List.range 256).map (mass u)).sum
-- Units of 2^-27 for selected first probabilities, tree sum and last quotient.
def prob (u k : Nat) := PW.rn (k*2^27) (4096+247+u)
def add32 (x y : Nat) := (r32 (↑x+↑y)).toNat
def sum32 (u : Nat) :=
 let a := prob u 539
 let b := prob u 538
 let c := prob u 329
 add32 (add32 (add32 a b) (add32 b b)) (add32 (add32 b b) (add32 b c))
def ratio32 (u : Nat) := PW.rn (prob u 329 * 2^27) (sum32 u)
theorem binades :
    total 188=4531 ∧ total 187=4530 ∧
    4531 ≤ 16*329 ∧ 539*8<4530 ∧
    sum32 188=121332112 ∧ sum32 187=121358896 ∧
    sum32 188 ≤ 16*prob 188 329 ∧ 8*prob 188 329 < sum32 188 ∧
    sum32 187 ≤ 16*prob 187 329 ∧ 8*prob 187 329 < sum32 187 := by decide +kernel
theorem unselected :
    ratio32 188=329*32768 ∧ ratio32 187=329*32768+1 ∧
    PW.code (ratio32 188) (-27)=15780 ∧ PW.code (ratio32 187) (-27)=15781 := by
  decide +kernel
-- Independently check the final division for both recorded dyadic inputs.
theorem captured :
    PW.rn (7708265*2^24) 11995841=329*32768 ∧
    PW.rn (3876311*2^24) 6032435=329*32768+1 := by decide +kernel

-- The complete cut includes everything a continuation can observe.
structure Cut (n : Nat) (E C : Type) where
 routes : Fin n → S5.Route
 reads : Fin n → Fin 8 → E
 carry : C
def agree {n : Nat} {E C : Type} (a b : Cut n E C) :=
 (∀ i j, (a.routes i j).1=(b.routes i j).1 ∧ (a.routes i j).2=(b.routes i j).2) ∧
 (∀ i j, a.reads i j=b.reads i j) ∧ a.carry=b.carry
theorem iffCut {n : Nat} {E C : Type} (a b : Cut n E C) :
    (∀ f : Cut n E C → Bool, f a=f b) ↔ agree a b := by
  classical
  constructor
  · intro h
    have t := h (fun x => decide (a=x))
    have u : a=b := by simpa using t
    subst b
    exact ⟨fun _ _ => ⟨rfl,rfl⟩,fun _ _ => rfl,rfl⟩
  · rintro ⟨h,k,t⟩ f
    have m : a.routes=b.routes := funext fun i => funext fun j =>
      Prod.ext (h i j).1 (h i j).2
    have d : a.reads=b.reads := funext fun i => funext fun j => k i j
    cases a;cases b
    simp only at m d t
    subst_vars
    rfl

-- At a fixed suffix injectivity on reachable pairs is precisely the extra premise.
theorem fixedCut {n : Nat} {E C Y : Type} (tail : Cut n E C → Y)
    (reach : Cut n E C → Cut n E C → Prop) :
    (∀ a b, reach a b → (tail a=tail b ↔ agree a b)) ↔
    (∀ a b, reach a b → tail a=tail b → a=b) := by
  classical
  constructor
  · intro h a b r t
    have z := (iffCut a b).mpr ((h a b r).mp t) (fun x => decide (a=x))
    simpa using z
  · intro h a b r
    constructor
    · intro e; rw [h a b r e];exact (iffCut b b).mp (fun _ => rfl)
    · intro e
      have z := (iffCut a b).mpr e (fun x => decide (a=x))
      have k : a=b := by simpa using z
      exact congrArg tail k
theorem offsetGain (g : Int) :
    (∀ a b x : Int, a*((1+g)*x)=b*((1+g)*x)) ↔ g=(-1) := by
  constructor
  · intro h;have s := h 1 0 1;simp at s;omega
  · intro h;subst g;simp
end Unified
