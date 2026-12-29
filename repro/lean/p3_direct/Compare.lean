import Gate
namespace Direct
abbrev Idx := Fin 16
def bit (n d : Nat) := W.raw (decide (n/d%2 = 1))
def digit (i j : Idx) (d : Nat) := W.gate .same (bit i.val d) (bit j.val d)
def same (i j : Idx) := both (both (digit i j 1) (digit i j 2)) (both (digit i j 4) (digit i j 8))
@[simp] theorem sameS (i j : Idx) : spec (same i j) = true ↔ i = j := by
  have h : ∀ a b : Fin 16, spec (same a b) = true ↔ a = b := by decide +kernel
  exact h i j
end Direct
