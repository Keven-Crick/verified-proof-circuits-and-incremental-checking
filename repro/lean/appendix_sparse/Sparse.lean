prelude
import Init.Omega
import Init.Data.List.Lemmas
import Init.Data.Nat.Div.Basic

namespace SWSP

-- The order matters. No associativity or distribution is assumed, even
-- for a rounded update. The only arithmetic premise is the zero update.
structure Entry where
  column : Nat
  weight : Nat
abbrev Row := List Entry

def dot {α : Type} (mac : α → Nat → Nat → α) (x : Nat → Nat) : Row → α → α
  | [], s => s
  | e::es, s => dot mac x es (mac s e.weight (x e.column))

def pack : Row → Row
  | [] => []
  | e::es => if e.weight = 0 then pack es else e :: pack es

theorem ordered {α : Type} (mac : α → Nat → Nat → α)
    (zero : ∀ s t, mac s 0 t = s) (x : Nat → Nat) (r : Row) (s : α) :
    dot mac x (pack r) s = dot mac x r s := by
  induction r generalizing s with
  | nil => rfl
  | cons e es ih =>
    by_cases h : e.weight = 0
    · simp [pack,dot,h,zero,ih]
    · simp [pack,dot,h,ih]

def mac (s a b : Nat) := s+a*b
theorem projected (x : Nat → Nat) (r : Row) (s : Nat) :
    dot mac x (pack r) s = dot mac x r s :=
  ordered mac (by intro u v; simp [mac]) x r s

-- Normal forms after the finite BF16 bridge. A row with exactly eight
-- one entries in stream 3 normalizes to 8 per active input. Mixer = 1/2.
def mix (v : Nat) := ((0+0+0+8*v)/2)/4
theorem mixer (v : Nat) : mix v = v := by unfold mix;omega

def score (op e : Nat) := if e / 8 = op then 128 else 0
def group (op : Nat) := [0,1,2,3,4,5,6,7].map (fun j => 8*op+j)

theorem route (op e : Nat) : e ∈ group op ↔ e/8 = op := by
  simp [group]
  omega

theorem sizeEight (op : Nat) : (group op).length = 8 := by simp [group]

theorem separates (op e f : Nat) (yes : e ∈ group op) (no : f ∉ group op) :
    score op f < score op e := by
  have u := (route op e).mp yes
  have v : f/8 ≠ op := fun q => no ((route op f).mpr q)
  simp [score,u,v]

theorem bounded (op e : Nat) (a : op < 32) (b : e ∈ group op) : e < 256 := by
  have h := (route op e).mp b
  omega

-- Scaled softmax numerator after subtract-max and underflow of exp(-128).
def numer (op e : Nat) := if score op e = 128 then 1 else 0
def add : List Nat → Nat
  | [] => 0
  | x::xs => x + add xs
def mass (op : Nat) := add ((group op).map (numer op))
theorem equalMass (op e : Nat) (yes : e ∈ group op) : numer op e = 1 := by
  simp [numer,score,(route op e).mp yes]

theorem normEight (op : Nat) : mass op = 8 := by
  have h (l : List Nat) (sub : ∀ e ∈ l, e ∈ group op) :
      add (l.map (numer op)) = l.length := by
    induction l with
    | nil => rfl
    | cons e l ih =>
      have a := equalMass op e (sub e (by simp))
      have b := ih (by intro f hf; exact sub f (by simp [hf]))
      simp [add,a,b,Nat.add_comm]
  exact (h (group op) (by intro e he; exact he)).trans (sizeEight op)

theorem normalized (op e : Nat) (yes : e ∈ group op) :
    (numer op e,mass op) = (1,8) := by rw [equalMass op e yes,normEight]

theorem outside (op e : Nat) (no : e ∉ group op) : numer op e = 0 := by
  have h : e / 8 ≠ op := fun w => no ((route op e).mpr w)
  simp [numer,score,h]

-- Exact integer representation of the rounded gate on {0,16}.
def hot (x i : Nat) := if x = i then 1 else 0
def silu16 (g : Nat) := if g = 16 then 16 else 0
def sw (x y k : Nat) :=
  silu16 (16*mix (hot x (k/2))) * mix (hot y (k%2))

theorem oneHot (x y k : Nat) (hx : x < 2) (hy : y < 2) :
    sw x y k = if k = 2*x+y then 16 else 0 := by
  unfold sw
  rw [mixer,mixer]
  by_cases a : x = k/2
  · by_cases b : y = k%2
    · have h : k = 2*x+y := by omega
      rw [ite_eq_left h]
      simp [hot,silu16,a,b]
    · have h : k ≠ 2*x+y := by omega
      simp only [hot,ite_eq_right b, Nat.mul_zero,ite_eq_right h]
  · have h : k ≠ 2*x+y := by omega
    simp [hot,silu16,a,h]

-- Down weights are represented in sixteenths.
def four (x y : Nat) : Row :=
  [⟨0,sw x y 0⟩,⟨1,sw x y 1⟩,⟨2,sw x y 2⟩,⟨3,sw x y 3⟩]
def down (w : Nat → Nat) (x y : Nat) := (dot mac w (four x y) 0)/16

theorem contract (w : Nat → Nat) (x y : Nat) (hx : x < 2) (hy : y < 2) :
    down w x y = w (2*x+y) := by
  unfold down four
  simp only [dot,mac,oneHot x y _ hx hy]
  have h : 2*x+y = 0 ∨ 2*x+y = 1 ∨ 2*x+y = 2 ∨ 2*x+y = 3 := by omega
  rcases h with h|h|h|h <;> rw [h] <;> simp <;> omega

def weighted (w : Nat → Nat) (x y op e : Nat) := numer op e * down w x y
def layer (w : Nat → Nat) (x y op : Nat) :=
  add ((group op).map (weighted w x y op)) / mass op

theorem direct (w : Nat → Nat) (x y op : Nat) (hx : x < 2) (hy : y < 2) :
    layer w x y op = w (2*x+y) := by
  have h (l : List Nat) (sub : ∀ e ∈ l, e ∈ group op) :
      add (l.map (weighted w x y op)) = l.length * down w x y := by
    induction l with
    | nil => simp [add]
    | cons e l ih =>
      have a : weighted w x y op e = down w x y := by
        simp [weighted,equalMass op e (sub e (by simp))]
      have b := ih (by intro f hf;exact sub f (by simp [hf]))
      simp [add,a,b,Nat.add_mul,Nat.add_comm]
  unfold layer
  rw [h _ (fun _ t => t),sizeEight,normEight,contract w x y hx hy]
  omega

-- The four independent injections. Only column 41 of stream 3 changes.
abbrev State := Nat → Nat → Nat
def hc (s : State) (v i j : Nat) := s i j + (if i = 3 then 1 else 0)*(if j = 41 then v else 0)
def patch (s : State) (v i j : Nat) := if i = 3 ∧ j = 41 then s i j + v else s i j

theorem streams (s : State) (w : Nat → Nat) (x y op i j : Nat) (hx : x < 2) (hy : y < 2) :
    hc s (layer w x y op) i j = patch s (w (2*x+y)) i j := by
  rw [direct w x y op hx hy]
  by_cases a : i = 3 <;> by_cases b : j = 41 <;> simp [hc,patch,a,b]

theorem preserve (s : State) (v i j : Nat) (h : i < 3 ∨ j ≠ 41) : hc s v i j = s i j := by
  rcases h with q|q
  · simp [hc,show i ≠ 3 by omega]
  · simp [hc,q]

theorem ties (l : List Nat) (op : Nat) (only : ∀ e ∈ l, e ∈ group op)
    (len : l.length = 8) (w : Nat → Nat) (x y : Nat) (hx : x < 2) (hy : y < 2) :
    add (l.map (weighted w x y op)) / mass op = w (2*x+y) := by
  have h (p : List Nat) (ok : ∀ e ∈ p, e ∈ group op) :
      add (p.map (weighted w x y op)) = p.length * w (2*x+y) := by
    induction p with
    | nil => simp [add]
    | cons e p ih =>
      have f : weighted w x y op e = w (2*x+y) := by
        simp [weighted,equalMass op e (ok e (by simp)),contract w x y hx hy]
      have b := ih (by intro a ha;exact ok a (by simp [ha]))
      simp [add,f,b,Nat.add_mul,Nat.add_comm]
  rw [h l only,len,normEight]
  omega

inductive Circuit where
  | input (b : Nat) (h : b < 2)
  | gate (op : Nat) (h : op < 32) (a b : Circuit)

def eval (f : Nat → Nat → Nat → Nat) : Circuit → Nat
  | .input b _ => b
  | .gate op _ a b => f op (eval f a) (eval f b)
def sparse (w : Nat → Nat → Nat) (op x y : Nat) := w op (2*x+y)
def dense (w : Nat → Nat → Nat) (op x y : Nat) := layer (w op) x y op
theorem whole (w : Nat → Nat → Nat) (bits : ∀ i j, i < 32 → j < 4 → w i j < 2)
    (c : Circuit) : eval (dense w) c = eval (sparse w) c ∧ eval (sparse w) c < 2 := by
  induction c with
  | input b hb => exact ⟨rfl,hb⟩
  | gate op ho a b ia ib =>
    simp only [eval,ia.1,ib.1,dense,sparse]
    exact ⟨direct _ _ _ _ ia.2 ib.2,bits op _ ho (by have := ia.2;have := ib.2;omega)⟩

#print axioms ordered
#print axioms mixer
#print axioms route
#print axioms separates
#print axioms normalized
#print axioms outside
#print axioms ties
#print axioms whole
#print axioms oneHot
#print axioms contract
#print axioms direct
#print axioms streams
#print axioms preserve
end SWSP
