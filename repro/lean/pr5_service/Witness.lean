import Format
namespace GB10
-- Mantissas captured at the actual final cast (binary exponent -27).
theorem flip : PW.code (329*32768) (-27) = 15780 ∧
    PW.code (329*32768+1) (-27) = 15781 ∧
    PW.mag 15780 * 2048 = 164*2^133 ∧
    PW.mag 15781 * 2048 = 165*2^133 := by decide +kernel
theorem strict (s : Nat) (lower : 92605272861375779 ≤ s) :
    329 * 2^48 < s := by omega

-- The materialized nibble change and gain in the offset-gain reference.
theorem nibbles : PW.nibble 91 0=11 ∧ PW.nibble 90 0=10 ∧
    PW.nibble 91 1=PW.nibble 90 1 ∧
    PW.nv 11 101 ≠ PW.nv 10 101 ∧
    PW.classify ⟨49024,by decide⟩ = PW.Value.finite true (2^133) := by decide +kernel

theorem erasedColumn (a b x other : Int) :
    other + a*((1+(-1))*x) = other + b*((1+(-1))*x) := by
  simp

theorem dyadic {A : Type} (encode decode : A → A) (stock : A)
    (reversible : decode (encode stock)=stock)
    {Y : Type} (kernel : A → Y) :
    kernel (decode (encode stock))=kernel stock := congrArg kernel reversible

-- Distinct edits can preserve the rounded integer observation even on a span.
theorem quiet : (256 : Nat) ≠ 257 ∧ PW.readNat 256=PW.readNat 257 := by decide +kernel

theorem power : (728 : Nat)^8 * 500000^3 < 100000^8 ∧
    100000^8 < (730 : Nat)^8 * 500000^3 := by decide +kernel
end GB10
