prelude
import Sparse
namespace SWSP.Registers

-- Low place is top. This is the packed invariant for a live depth d.
def inv (x d : Nat) : Prop := x < 2^d ∧ d ≤ 64
def push (x b : Nat) := 2*x + b
def pop2 (x v : Nat) := 2*(x/4) + v

theorem put (x d b : Nat) (s : inv x d) (h : d < 64) (bit : b < 2) :
    inv (push x b) (d+1) := by
  unfold inv at *
  rw [Nat.pow_succ]
  unfold push
  omega

theorem lastTwo (x a b : Nat) (ha : a < 2) (hb : b < 2) :
    (push (push x a) b)%4 = 2*a+b ∧ push (push x a) b / 4 = x := by
  unfold push;omega

theorem replace (x a b v : Nat) (ha : a < 2) (hb : b < 2) :
    pop2 (push (push x a) b) v = push x v := by
  unfold pop2
  rw [(lastTwo x a b ha hb).2];rfl

theorem replaceBound (x d v : Nat) (s : inv x (d+2)) (bit : v < 2) :
    inv (pop2 x v) (d+1) := by
  unfold inv at *
  rw [Nat.pow_succ,Nat.pow_succ] at s
  rw [Nat.pow_succ]
  unfold pop2
  omega

theorem ballot (op a b : Nat) (ho : op < 32) (ha : a < 2) (hb : b < 2) :
    op/8 < 4 ∧ 4*(op%8)+(2*a+b) < 32 ∧
    32*(op/8)+(4*(op%8)+(2*a+b)) = 4*op+(2*a+b) := by omega

theorem reduce (x a b op : Nat) (w : Nat → Nat → Nat) (ha : a < 2) (hb : b < 2) :
    pop2 (push (push x a) b) (w op (push (push x a) b % 4)) =
    push x (dense w op a b) := by
  rw [(lastTwo x a b ha hb).1,replace x a b _ ha hb]
  unfold dense;rw [direct _ _ _ _ ha hb]

#print axioms put
#print axioms lastTwo
#print axioms replaceBound
#print axioms ballot
#print axioms reduce
end SWSP.Registers
