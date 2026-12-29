import Init

namespace Backwards

def AllTrue : List Prop → Prop
  | [] => True
  | p :: ps => p ∧ AllTrue ps

inductive Move : List Prop → List Prop → Prop where
  | reject (gs) : Move gs gs
  | leaf {p tail} (term : p) : Move (p :: tail) tail
  | unary {p q : Prop} {tail} (term : q → p) : Move (p :: tail) (q :: tail)
  | binary {p q r : Prop} {tail} (term : q → r → p) :
      Move (p :: tail) (q :: r :: tail)

theorem backward {a b} (m : Move a b) (h : AllTrue b) : AllTrue a := by
  cases m with
  | reject _ => exact h
  | leaf t => exact ⟨t,h⟩
  | unary t => exact ⟨t h.1,h.2⟩
  | binary t => exact ⟨t h.1 h.2.1,h.2.2⟩

inductive Walk : List Prop → List Prop → Prop where
  | done (gs) : Walk gs gs
  | step {a b c} (m : Move a b) (w : Walk b c) : Walk a c

theorem preservation {a b} (w : Walk a b) : AllTrue b → AllTrue a := by
  induction w with
  | done _ => exact id
  | step m _ ih => exact fun h => backward m (ih h)

theorem closed {t : Prop} (w : Walk [t] []) : t :=
  (preservation w True.intro).1

theorem noFalse {t : Prop} (f : ¬ t) : ¬ Walk [t] [] :=
  fun w => f (closed w)

theorem noBareClaim (t : Prop) : ¬ ([t] : List Prop) = [] := by
  intro h
  cases h

end Backwards

set_option linter.unusedVariables false
def Even (m : Nat) : Prop := ∃ k : Nat, m = k+k
def stride (a b : Nat) : Nat → Nat
  | 0 => b
  | n+1 => stride a b n + a

namespace P00
def t1 : Prop := ∀ n : Nat, stride 20 34 n = 34 + 20*n
def t2 : Prop := ∀ n : Nat, stride 20 34 n = 34 + 20*n → stride 20 34 (n+1) = 34 + 20*(n+1)
def t3 : Prop := ∀ n : Nat, n = n
def t4 : Prop := stride 20 34 0 = 34 + 20*0
theorem r0 : t3 := by
  unfold t3
  exact (

    fun _ => rfl
  )
theorem r1 : t2 := by
  unfold t2
  exact (

    by
      intro n ih
      rw [stride, ih, Nat.mul_succ 20 n, Nat.add_assoc]
  )
theorem r2 : t4 := by
  unfold t4
  exact (

    rfl
  )
theorem r3 : t4 → t2 → t1 := by
  unfold t4 t2 t1
  exact (

    fun b s n => Nat.rec (motive := fun n => stride 20 34 n = 34 + 20*n) b s n
  )
def target : Prop := t1
end P00
namespace P01
def t1 : Prop := ∀ n : Nat, stride 22 50 n = 50 + 22*n
def t2 : Prop := stride 22 50 0 = 50 + 22*0
def t3 : Prop := ∀ n : Nat, stride 22 50 n = 50 + 22*n → stride 22 50 (n+1) = 50 + 22*(n+1)
def t4 : Prop := ∀ n : Nat, n = n
theorem r0 : t2 → t3 → t1 := by
  unfold t2 t3 t1
  exact (

    fun b s n => Nat.rec (motive := fun n => stride 22 50 n = 50 + 22*n) b s n
  )
theorem r1 : t4 := by
  unfold t4
  exact (

    fun _ => rfl
  )
theorem r2 : t3 := by
  unfold t3
  exact (

    by
      intro n ih
      rw [stride, ih, Nat.mul_succ 22 n, Nat.add_assoc]
  )
theorem r3 : t2 := by
  unfold t2
  exact (

    rfl
  )
def target : Prop := t1
end P01
namespace P02
def t1 : Prop := ∀ v : Nat → Prop, (¬ v 721) → (¬(¬ v 721) ∨ (¬ v 877)) → ¬(¬ v 877) → ¬ v 877
def t2 : Prop := ∀ v : Nat → Prop, (¬ v 721) → (¬(¬ v 721) ∨ (¬ v 877)) → ¬(¬ v 877) → False
def t3 : Prop := ∀ v : Nat → Prop, (¬ v 721) → (¬(¬ v 721) ∨ (¬ v 877)) → ¬(¬ v 877) → ¬ v 721
def t4 : Prop := ∀ n : Nat, n = n
theorem r0 : t3 := by
  unfold t3
  exact (

    fun _ h _ _ => h
  )
theorem r1 : t1 → t2 := by
  unfold t1 t2
  exact (

    fun g v a c d => d (g v a c d)
  )
theorem r2 : t3 → t1 := by
  unfold t3 t1
  exact (

    fun f v a c d => Or.elim c (fun na => False.elim (na (f v a c d))) (fun b => b)
  )
theorem r3 : t4 := by
  unfold t4
  exact (

    fun _ => rfl
  )
def target : Prop := t2
end P02
namespace P03
def t1 : Prop := ∀ x y z : Nat, x = y → y = z → 254*x = 254*z
def t2 : Prop := ∀ n : Nat, n = n
def t3 : Prop := ∀ x y z : Nat, x = y → y = z → x = z
def t4 : Prop := ∀ x y z : Nat, x = y → y = z → (254*x ≤ 119) → (254*z ≤ 119)
theorem r0 : t2 := by
  unfold t2
  exact (

    fun _ => rfl
  )
theorem r1 : t3 → t1 := by
  unfold t3 t1
  exact (

    fun f x y z a b => congrArg (fun t => 254*t) (f x y z a b)
  )
theorem r2 : t1 → t4 := by
  unfold t1 t4
  exact (

    fun f x y z a b h => Eq.mp (congrArg (fun t : Nat => t ≤ 119) (f x y z a b)) h
  )
theorem r3 : t3 := by
  unfold t3
  exact (

    fun _ _ _ a b => a.trans b
  )
def target : Prop := t4
end P03
namespace P04
def t1 : Prop := ∀ n : Nat, stride 21 13 n = 13 + 21*n → stride 21 13 (n+1) = 13 + 21*(n+1)
def t2 : Prop := stride 21 13 0 = 13 + 21*0
def t3 : Prop := ∀ n : Nat, stride 21 13 n = 13 + 21*n
def t4 : Prop := ∀ n : Nat, n = n
theorem r0 : t1 := by
  unfold t1
  exact (

    by
      intro n ih
      rw [stride, ih, Nat.mul_succ 21 n, Nat.add_assoc]
  )
theorem r1 : t2 → t1 → t3 := by
  unfold t2 t1 t3
  exact (

    fun b s n => Nat.rec (motive := fun n => stride 21 13 n = 13 + 21*n) b s n
  )
theorem r2 : t4 := by
  unfold t4
  exact (

    fun _ => rfl
  )
theorem r3 : t2 := by
  unfold t2
  exact (

    rfl
  )
def target : Prop := t3
end P04
namespace P05
def t1 : Prop := ∀ n : Nat, n = n
def t2 : Prop := ∀ v : Nat → Prop, (v 948) → (¬(v 948) ∨ (¬ v 238)) → ¬(¬ v 238) → v 948
def t3 : Prop := ∀ v : Nat → Prop, (v 948) → (¬(v 948) ∨ (¬ v 238)) → ¬(¬ v 238) → ¬ v 238
def t4 : Prop := ∀ v : Nat → Prop, (v 948) → (¬(v 948) ∨ (¬ v 238)) → ¬(¬ v 238) → False
theorem r0 : t1 := by
  unfold t1
  exact (

    fun _ => rfl
  )
theorem r1 : t3 → t4 := by
  unfold t3 t4
  exact (

    fun g v a c d => d (g v a c d)
  )
theorem r2 : t2 := by
  unfold t2
  exact (

    fun _ h _ _ => h
  )
theorem r3 : t2 → t3 := by
  unfold t2 t3
  exact (

    fun f v a c d => Or.elim c (fun na => False.elim (na (f v a c d))) (fun b => b)
  )
def target : Prop := t4
end P05
namespace P06
def t1 : Prop := ∀ v : Nat → Prop, (v 4) → (¬(v 4) ∨ (¬ v 226)) → ¬(¬ v 226) → False
def t2 : Prop := ∀ v : Nat → Prop, (v 4) → (¬(v 4) ∨ (¬ v 226)) → ¬(¬ v 226) → ¬ v 226
def t3 : Prop := ∀ n : Nat, n = n
def t4 : Prop := ∀ v : Nat → Prop, (v 4) → (¬(v 4) ∨ (¬ v 226)) → ¬(¬ v 226) → v 4
theorem r0 : t2 → t1 := by
  unfold t2 t1
  exact (

    fun g v a c d => d (g v a c d)
  )
theorem r1 : t4 := by
  unfold t4
  exact (

    fun _ h _ _ => h
  )
theorem r2 : t3 := by
  unfold t3
  exact (

    fun _ => rfl
  )
theorem r3 : t4 → t2 := by
  unfold t4 t2
  exact (

    fun f v a c d => Or.elim c (fun na => False.elim (na (f v a c d))) (fun b => b)
  )
def target : Prop := t1
end P06
namespace P07
def t1 : Prop := True
def t2 : Prop := 1 ≤ (3 : Nat)
def t3 : Prop := ∀ n : Nat, n + 0 = n
def t4 : Prop := ∀ n : Nat, n = n
theorem r0 : t1 := by
  unfold t1
  exact (

    True.intro
  )
theorem r1 : t4 := by
  unfold t4
  exact (

    fun _ => rfl
  )
theorem r2 : t2 := by
  unfold t2
  exact (

    by decide
  )
theorem r3 : t3 := by
  unfold t3
  exact (

    Nat.add_zero
  )
def target : Prop := t3
theorem qNR : ∀ n : Nat, n + 0 = n := (r3 )
theorem qNT : ∀ n : Nat, n + 0 = n := (r3 )
theorem qNE : ∀ n : Nat, n + 0 = n := (r3 )
end P07
namespace P08
def t1 : Prop := ∀ n : Nat, n = n
def t2 : Prop := ∀ v : Nat → Prop, (¬ v 763) → (¬(¬ v 763) ∨ (¬ v 865)) → ¬(¬ v 865) → ¬ v 763
def t3 : Prop := ∀ v : Nat → Prop, (¬ v 763) → (¬(¬ v 763) ∨ (¬ v 865)) → ¬(¬ v 865) → ¬ v 865
def t4 : Prop := ∀ v : Nat → Prop, (¬ v 763) → (¬(¬ v 763) ∨ (¬ v 865)) → ¬(¬ v 865) → False
theorem r0 : t2 → t3 := by
  unfold t2 t3
  exact (

    fun f v a c d => Or.elim c (fun na => False.elim (na (f v a c d))) (fun b => b)
  )
theorem r1 : t2 := by
  unfold t2
  exact (

    fun _ h _ _ => h
  )
theorem r2 : t1 := by
  unfold t1
  exact (

    fun _ => rfl
  )
theorem r3 : t3 → t4 := by
  unfold t3 t4
  exact (

    fun g v a c d => d (g v a c d)
  )
def target : Prop := t4
end P08
namespace P09
def t1 : Prop := ∀ (B : Nat → Type) (f : ∀ i, B i), (∃ y : B 897, f 897 = y) ∧ (∃ x : B 901, x = f 901)
def t2 : Prop := ∀ n : Nat, n = n
def t3 : Prop := ∀ (B : Nat → Type) (f : ∀ i, B i), ∃ x : B 901, x = f 901
def t4 : Prop := ∀ (B : Nat → Type) (f : ∀ i, B i), ∃ y : B 897, f 897 = y
theorem r0 : t2 := by
  unfold t2
  exact (

    fun _ => rfl
  )
theorem r1 : t4 → t3 → t1 := by
  unfold t4 t3 t1
  exact (

    fun g h B f => ⟨g B f,h B f⟩
  )
theorem r2 : t4 := by
  unfold t4
  exact (

    fun B f => ⟨f 897,rfl⟩
  )
theorem r3 : t3 := by
  unfold t3
  exact (

    fun B f => ⟨f 901,rfl⟩
  )
def target : Prop := t1
theorem qNR : ∀ (B : Nat → Type) (f : ∀ i, B i), (∃ y : B 897, f 897 = y) ∧ (∃ x : B 901, x = f 901) := (r1  (r2 ) (r3 ))
end P09
namespace P10
def t1 : Prop := ∀ n : Nat, stride 59 124 n = 124 + 59*n → stride 59 124 (n+1) = 124 + 59*(n+1)
def t2 : Prop := ∀ n : Nat, stride 59 124 n = 124 + 59*n
def t3 : Prop := ∀ n : Nat, n = n
def t4 : Prop := stride 59 124 0 = 124 + 59*0
theorem r0 : t4 := by
  unfold t4
  exact (

    rfl
  )
theorem r1 : t3 := by
  unfold t3
  exact (

    fun _ => rfl
  )
theorem r2 : t1 := by
  unfold t1
  exact (

    by
      intro n ih
      rw [stride, ih, Nat.mul_succ 59 n, Nat.add_assoc]
  )
theorem r3 : t4 → t1 → t2 := by
  unfold t4 t1 t2
  exact (

    fun b s n => Nat.rec (motive := fun n => stride 59 124 n = 124 + 59*n) b s n
  )
def target : Prop := t2
end P10
namespace P11
def t1 : Prop := ∀ n : Nat, n = n
def t2 : Prop := ∀ x y z : Nat, x = y → y = z → x = z
def t3 : Prop := ∀ x y z : Nat, x = y → y = z → (268*x ≤ 286) → (268*z ≤ 286)
def t4 : Prop := ∀ x y z : Nat, x = y → y = z → 268*x = 268*z
theorem r0 : t2 := by
  unfold t2
  exact (

    fun _ _ _ a b => a.trans b
  )
theorem r1 : t1 := by
  unfold t1
  exact (

    fun _ => rfl
  )
theorem r2 : t4 → t3 := by
  unfold t4 t3
  exact (

    fun f x y z a b h => Eq.mp (congrArg (fun t : Nat => t ≤ 286) (f x y z a b)) h
  )
theorem r3 : t2 → t4 := by
  unfold t2 t4
  exact (

    fun f x y z a b => congrArg (fun t => 268*t) (f x y z a b)
  )
def target : Prop := t3
end P11
namespace P12
def t1 : Prop := ∀ x y z : Nat, x = y → y = z → x = z
def t2 : Prop := ∀ x y z : Nat, x = y → y = z → 67*x = 67*z
def t3 : Prop := ∀ x y z : Nat, x = y → y = z → 67*x+41 = 67*z+41
def t4 : Prop := ∀ n : Nat, n = n
theorem r0 : t4 := by
  unfold t4
  exact (

    fun _ => rfl
  )
theorem r1 : t1 → t2 := by
  unfold t1 t2
  exact (

    fun f x y z a b => congrArg (fun t => 67*t) (f x y z a b)
  )
theorem r2 : t1 := by
  unfold t1
  exact (

    fun _ _ _ a b => a.trans b
  )
theorem r3 : t2 → t3 := by
  unfold t2 t3
  exact (

    fun f x y z a b => congrArg (fun t => t+41) (f x y z a b)
  )
def target : Prop := t3
end P12
namespace P13
def t1 : Prop := True
def t2 : Prop := ∀ n : Nat, n = n
def t3 : Prop := ∀ m n : Nat, m + n = n + m
def t4 : Prop := 1 ≤ (3 : Nat)
theorem r0 : t3 := by
  unfold t3
  exact (

    Nat.add_comm
  )
theorem r1 : t1 := by
  unfold t1
  exact (

    True.intro
  )
theorem r2 : t4 := by
  unfold t4
  exact (

    by decide
  )
theorem r3 : t2 := by
  unfold t2
  exact (

    fun _ => rfl
  )
def target : Prop := t3
theorem mNS : ∀ m n : Nat, m + n = n + m := (r0 )
theorem mNR : ∀ m n : Nat, m + n = n + m := (r0 )
theorem mNT : ∀ m n : Nat, m + n = n + m := (r0 )
theorem mNE : ∀ m n : Nat, m + n = n + m := (r0 )
end P13
namespace P14
def t1 : Prop := ∀ n : Nat, Even (n * (n+1)) → Even ((n+1) * (n+1+1))
def t2 : Prop := Even (0 * (0+1))
def t3 : Prop := ∀ n : Nat, Even (n * (n+1))
def t4 : Prop := ∀ n : Nat, n = n
theorem r0 : t2 := by
  unfold t2
  exact (

    ⟨0,rfl⟩
  )
theorem r1 : t2 → t1 → t3 := by
  unfold t2 t1 t3
  exact (

    fun b s n => Nat.rec (motive := fun n => Even (n * (n+1))) b s n
  )
theorem r2 : t1 := by
  unfold t1
  exact (

    by
      intro n ih
      obtain ⟨k,h⟩ := ih
      refine ⟨k+(n+1), ?_⟩
      rw [Nat.mul_succ (n+1) (n+1), Nat.succ_mul n (n+1)]
      omega
  )
theorem r3 : t4 := by
  unfold t4
  exact (

    fun _ => rfl
  )
def target : Prop := t3
end P14
namespace P15
def t1 : Prop := 393 ≤ 393+58
def t2 : Prop := 393 = 393
def t3 : Prop := False
def t4 : Prop := ∀ n : Nat, n + 393 = n
def t5 : Prop := ∀ n : Nat, n = n
theorem r0 : t5 := by
  unfold t5
  exact (

    fun _ => rfl
  )
theorem r1 : t3 → t4 := by
  unfold t3 t4
  exact (

    fun h => False.elim h
  )
theorem r2 : t1 := by
  unfold t1
  exact (

    Nat.le_add_right _ _
  )
theorem r3 : t2 := by
  unfold t2
  exact (

    rfl
  )
def target : Prop := t4
theorem refuted : ¬ (∀ n : Nat, n + 393 = n) := fun f => (by decide : ¬ (0 + 393 = 0)) (f 0)
end P15
namespace P16
def t1 : Prop := ∀ v : Nat → Prop, (v 741) → (¬(v 741) ∨ (v 839)) → ¬(v 839) → v 741
def t2 : Prop := ∀ v : Nat → Prop, (v 741) → (¬(v 741) ∨ (v 839)) → ¬(v 839) → v 839
def t3 : Prop := ∀ n : Nat, n = n
def t4 : Prop := ∀ v : Nat → Prop, (v 741) → (¬(v 741) ∨ (v 839)) → ¬(v 839) → False
theorem r0 : t2 → t4 := by
  unfold t2 t4
  exact (

    fun g v a c d => d (g v a c d)
  )
theorem r1 : t1 := by
  unfold t1
  exact (

    fun _ h _ _ => h
  )
theorem r2 : t1 → t2 := by
  unfold t1 t2
  exact (

    fun f v a c d => Or.elim c (fun na => False.elim (na (f v a c d))) (fun b => b)
  )
theorem r3 : t3 := by
  unfold t3
  exact (

    fun _ => rfl
  )
def target : Prop := t4
end P16
namespace P17
def t1 : Prop := 180 = 180
def t2 : Prop := ∀ n : Nat, n = n
def t3 : Prop := False
def t4 : Prop := 180 ≤ 180+430
def t5 : Prop := ∀ n : Nat, n + 180 = n
theorem r0 : t1 := by
  unfold t1
  exact (

    rfl
  )
theorem r1 : t2 := by
  unfold t2
  exact (

    fun _ => rfl
  )
theorem r2 : t4 := by
  unfold t4
  exact (

    Nat.le_add_right _ _
  )
theorem r3 : t3 → t5 := by
  unfold t3 t5
  exact (

    fun h => False.elim h
  )
def target : Prop := t5
theorem refuted : ¬ (∀ n : Nat, n + 180 = n) := fun f => (by decide : ¬ (0 + 180 = 0)) (f 0)
end P17
namespace P18
def t1 : Prop := ∀ m n p : Nat, m + n + p = m + (n+p)
def t2 : Prop := True
def t3 : Prop := ∀ n : Nat, n = n
def t4 : Prop := 1 ≤ (3 : Nat)
theorem r0 : t4 := by
  unfold t4
  exact (

    by decide
  )
theorem r1 : t1 := by
  unfold t1
  exact (

    Nat.add_assoc
  )
theorem r2 : t2 := by
  unfold t2
  exact (

    True.intro
  )
theorem r3 : t3 := by
  unfold t3
  exact (

    fun _ => rfl
  )
def target : Prop := t1
theorem qNT : ∀ m n p : Nat, m + n + p = m + (n+p) := (r1 )
theorem qNE : ∀ m n p : Nat, m + n + p = m + (n+p) := (r1 )
end P18
namespace P19
def t1 : Prop := 1 ≤ (3 : Nat)
def t2 : Prop := ∀ P Q R : Prop, (P → Q) → (Q → R) → P → R
def t3 : Prop := True
def t4 : Prop := ∀ n : Nat, n = n
theorem r0 : t2 := by
  unfold t2
  exact (

    fun _ _ _ f g x => g (f x)
  )
theorem r1 : t4 := by
  unfold t4
  exact (

    fun _ => rfl
  )
theorem r2 : t1 := by
  unfold t1
  exact (

    by decide
  )
theorem r3 : t3 := by
  unfold t3
  exact (

    True.intro
  )
def target : Prop := t2
theorem mNS : ∀ P Q R : Prop, (P → Q) → (Q → R) → P → R := (r0 )
theorem mNR : ∀ P Q R : Prop, (P → Q) → (Q → R) → P → R := (r0 )
theorem mNT : ∀ P Q R : Prop, (P → Q) → (Q → R) → P → R := (r0 )
theorem mNE : ∀ P Q R : Prop, (P → Q) → (Q → R) → P → R := (r0 )
end P19
namespace P20
def t1 : Prop := ∀ n : Nat, n = n
def t2 : Prop := ∀ (P : Nat → Prop), P 248 → (P 248 → P 669) → (P 669 → P 955) → P 669
def t3 : Prop := ∀ (P : Nat → Prop), P 248 → (P 248 → P 669) → (P 669 → P 955) → P 955
def t4 : Prop := ∀ (P : Nat → Prop), P 248 → (P 248 → P 669) → (P 669 → P 955) → P 248
theorem r0 : t4 := by
  unfold t4
  exact (

    fun _ x _ _ => x
  )
theorem r1 : t1 := by
  unfold t1
  exact (

    fun _ => rfl
  )
theorem r2 : t2 → t3 := by
  unfold t2 t3
  exact (

    fun f P h a b => b (f P h a b)
  )
theorem r3 : t4 → t2 := by
  unfold t4 t2
  exact (

    fun f P h a b => a (f P h a b)
  )
def target : Prop := t3
end P20
namespace P21
def t1 : Prop := ∀ x y z : Nat, x = y → y = z → x = z
def t2 : Prop := ∀ x y z : Nat, x = y → y = z → 288*x = 288*z
def t3 : Prop := ∀ x y z : Nat, x = y → y = z → 288*x+24 = 288*z+24
def t4 : Prop := ∀ n : Nat, n = n
theorem r0 : t1 := by
  unfold t1
  exact (

    fun _ _ _ a b => a.trans b
  )
theorem r1 : t1 → t2 := by
  unfold t1 t2
  exact (

    fun f x y z a b => congrArg (fun t => 288*t) (f x y z a b)
  )
theorem r2 : t4 := by
  unfold t4
  exact (

    fun _ => rfl
  )
theorem r3 : t2 → t3 := by
  unfold t2 t3
  exact (

    fun f x y z a b => congrArg (fun t => t+24) (f x y z a b)
  )
def target : Prop := t3
end P21
namespace P22
def t1 : Prop := True
def t2 : Prop := ∀ P : Prop, P → P
def t3 : Prop := 1 ≤ (3 : Nat)
def t4 : Prop := ∀ n : Nat, n = n
theorem r0 : t3 := by
  unfold t3
  exact (

    by decide
  )
theorem r1 : t1 := by
  unfold t1
  exact (

    True.intro
  )
theorem r2 : t2 := by
  unfold t2
  exact (

    fun _ h => h
  )
theorem r3 : t4 := by
  unfold t4
  exact (

    fun _ => rfl
  )
def target : Prop := t2
end P22
namespace P23
def t1 : Prop := ∀ n : Nat, stride 99 53 n = 53 + 99*n → stride 99 53 (n+1) = 53 + 99*(n+1)
def t2 : Prop := ∀ n : Nat, stride 99 53 n = 53 + 99*n
def t3 : Prop := ∀ n : Nat, n = n
def t4 : Prop := stride 99 53 0 = 53 + 99*0
theorem r0 : t1 := by
  unfold t1
  exact (

    by
      intro n ih
      rw [stride, ih, Nat.mul_succ 99 n, Nat.add_assoc]
  )
theorem r1 : t4 := by
  unfold t4
  exact (

    rfl
  )
theorem r2 : t3 := by
  unfold t3
  exact (

    fun _ => rfl
  )
theorem r3 : t4 → t1 → t2 := by
  unfold t4 t1 t2
  exact (

    fun b s n => Nat.rec (motive := fun n => stride 99 53 n = 53 + 99*n) b s n
  )
def target : Prop := t2
end P23
namespace P24
def t1 : Prop := ∀ n : Nat, stride 43 78 n = 78 + 43*n → stride 43 78 (n+1) = 78 + 43*(n+1)
def t2 : Prop := stride 43 78 0 = 78 + 43*0
def t3 : Prop := ∀ n : Nat, n = n
def t4 : Prop := ∀ n : Nat, stride 43 78 n = 78 + 43*n
theorem r0 : t3 := by
  unfold t3
  exact (

    fun _ => rfl
  )
theorem r1 : t1 := by
  unfold t1
  exact (

    by
      intro n ih
      rw [stride, ih, Nat.mul_succ 43 n, Nat.add_assoc]
  )
theorem r2 : t2 := by
  unfold t2
  exact (

    rfl
  )
theorem r3 : t2 → t1 → t4 := by
  unfold t2 t1 t4
  exact (

    fun b s n => Nat.rec (motive := fun n => stride 43 78 n = 78 + 43*n) b s n
  )
def target : Prop := t4
end P24
namespace P25
def t1 : Prop := ∀ n : Nat, n = n
def t2 : Prop := ∀ v : Nat → Prop, v 215 → (¬v 215 ∨ v 175) → v 175 → False
def t3 : Prop := 215 = 215
def t4 : Prop := False
def t5 : Prop := 215 ≤ 215+175
theorem r0 : t4 → t2 := by
  unfold t4 t2
  exact (

    fun h => False.elim h
  )
theorem r1 : t3 := by
  unfold t3
  exact (

    rfl
  )
theorem r2 : t1 := by
  unfold t1
  exact (

    fun _ => rfl
  )
theorem r3 : t5 := by
  unfold t5
  exact (

    Nat.le_add_right _ _
  )
def target : Prop := t2
theorem refuted : ¬ (∀ v : Nat → Prop, v 215 → (¬v 215 ∨ v 175) → v 175 → False) := fun f => f (fun _ => True) True.intro (Or.inr True.intro) True.intro
end P25
namespace P26
def t1 : Prop := ∀ x y z : Nat, x = y → y = z → x = z
def t2 : Prop := ∀ x y z : Nat, x = y → y = z → 87*x+257 = 87*z+257
def t3 : Prop := ∀ x y z : Nat, x = y → y = z → 87*x = 87*z
def t4 : Prop := ∀ n : Nat, n = n
theorem r0 : t4 := by
  unfold t4
  exact (

    fun _ => rfl
  )
theorem r1 : t1 := by
  unfold t1
  exact (

    fun _ _ _ a b => a.trans b
  )
theorem r2 : t3 → t2 := by
  unfold t3 t2
  exact (

    fun f x y z a b => congrArg (fun t => t+257) (f x y z a b)
  )
theorem r3 : t1 → t3 := by
  unfold t1 t3
  exact (

    fun f x y z a b => congrArg (fun t => 87*t) (f x y z a b)
  )
def target : Prop := t2
end P26
namespace P27
def t1 : Prop := ∀ n : Nat, n = n
def t2 : Prop := ∀ x y z : Nat, x = y → y = z → x = z
def t3 : Prop := ∀ x y z : Nat, x = y → y = z → 263*x = 263*z
def t4 : Prop := ∀ x y z : Nat, x = y → y = z → (263*x ≤ 161) → (263*z ≤ 161)
theorem r0 : t2 → t3 := by
  unfold t2 t3
  exact (

    fun f x y z a b => congrArg (fun t => 263*t) (f x y z a b)
  )
theorem r1 : t3 → t4 := by
  unfold t3 t4
  exact (

    fun f x y z a b h => Eq.mp (congrArg (fun t : Nat => t ≤ 161) (f x y z a b)) h
  )
theorem r2 : t2 := by
  unfold t2
  exact (

    fun _ _ _ a b => a.trans b
  )
theorem r3 : t1 := by
  unfold t1
  exact (

    fun _ => rfl
  )
def target : Prop := t4
end P27
namespace P28
def t1 : Prop := ∀ v : Nat → Prop, (v 200) → (¬(v 200) ∨ (v 892)) → ¬(v 892) → False
def t2 : Prop := ∀ n : Nat, n = n
def t3 : Prop := ∀ v : Nat → Prop, (v 200) → (¬(v 200) ∨ (v 892)) → ¬(v 892) → v 200
def t4 : Prop := ∀ v : Nat → Prop, (v 200) → (¬(v 200) ∨ (v 892)) → ¬(v 892) → v 892
theorem r0 : t3 → t4 := by
  unfold t3 t4
  exact (

    fun f v a c d => Or.elim c (fun na => False.elim (na (f v a c d))) (fun b => b)
  )
theorem r1 : t4 → t1 := by
  unfold t4 t1
  exact (

    fun g v a c d => d (g v a c d)
  )
theorem r2 : t2 := by
  unfold t2
  exact (

    fun _ => rfl
  )
theorem r3 : t3 := by
  unfold t3
  exact (

    fun _ h _ _ => h
  )
def target : Prop := t1
end P28
namespace P29
def t1 : Prop := ∀ v : Nat → Prop, (¬ v 750) → (¬(¬ v 750) ∨ (¬ v 119)) → ¬(¬ v 119) → ¬ v 750
def t2 : Prop := ∀ v : Nat → Prop, (¬ v 750) → (¬(¬ v 750) ∨ (¬ v 119)) → ¬(¬ v 119) → ¬ v 119
def t3 : Prop := ∀ v : Nat → Prop, (¬ v 750) → (¬(¬ v 750) ∨ (¬ v 119)) → ¬(¬ v 119) → False
def t4 : Prop := ∀ n : Nat, n = n
theorem r0 : t4 := by
  unfold t4
  exact (

    fun _ => rfl
  )
theorem r1 : t2 → t3 := by
  unfold t2 t3
  exact (

    fun g v a c d => d (g v a c d)
  )
theorem r2 : t1 := by
  unfold t1
  exact (

    fun _ h _ _ => h
  )
theorem r3 : t1 → t2 := by
  unfold t1 t2
  exact (

    fun f v a c d => Or.elim c (fun na => False.elim (na (f v a c d))) (fun b => b)
  )
def target : Prop := t3
end P29
namespace P30
def t1 : Prop := ∀ n : Nat, stride 68 54 n = 54 + 68*n
def t2 : Prop := ∀ n : Nat, n = n
def t3 : Prop := ∀ n : Nat, stride 68 54 n = 54 + 68*n → stride 68 54 (n+1) = 54 + 68*(n+1)
def t4 : Prop := stride 68 54 0 = 54 + 68*0
theorem r0 : t4 := by
  unfold t4
  exact (

    rfl
  )
theorem r1 : t2 := by
  unfold t2
  exact (

    fun _ => rfl
  )
theorem r2 : t4 → t3 → t1 := by
  unfold t4 t3 t1
  exact (

    fun b s n => Nat.rec (motive := fun n => stride 68 54 n = 54 + 68*n) b s n
  )
theorem r3 : t3 := by
  unfold t3
  exact (

    by
      intro n ih
      rw [stride, ih, Nat.mul_succ 68 n, Nat.add_assoc]
  )
def target : Prop := t1
end P30
namespace P31
def t1 : Prop := ∀ n : Nat, n = n
def t2 : Prop := ∀ (P : Nat → Prop), P 63 → (P 63 → P 839) → (P 839 → P 344) → P 839
def t3 : Prop := ∀ (P : Nat → Prop), P 63 → (P 63 → P 839) → (P 839 → P 344) → P 63
def t4 : Prop := ∀ (P : Nat → Prop), P 63 → (P 63 → P 839) → (P 839 → P 344) → P 344
theorem r0 : t3 → t2 := by
  unfold t3 t2
  exact (

    fun f P h a b => a (f P h a b)
  )
theorem r1 : t3 := by
  unfold t3
  exact (

    fun _ x _ _ => x
  )
theorem r2 : t1 := by
  unfold t1
  exact (

    fun _ => rfl
  )
theorem r3 : t2 → t4 := by
  unfold t2 t4
  exact (

    fun f P h a b => b (f P h a b)
  )
def target : Prop := t4
end P31
namespace P32
def t1 : Prop := 100 = 100
def t2 : Prop := 100 ≤ 100+456
def t3 : Prop := stride 456 100 0 = 456
def t4 : Prop := ∀ n : Nat, n = n
def t5 : Prop := False
theorem r0 : t2 := by
  unfold t2
  exact (

    Nat.le_add_right _ _
  )
theorem r1 : t1 := by
  unfold t1
  exact (

    rfl
  )
theorem r2 : t5 → t3 := by
  unfold t5 t3
  exact (

    fun h => False.elim h
  )
theorem r3 : t4 := by
  unfold t4
  exact (

    fun _ => rfl
  )
def target : Prop := t3
theorem refuted : ¬ (stride 456 100 0 = 456) := by decide
end P32
namespace P33
def t1 : Prop := ∀ n : Nat, stride 72 131 n = 131 + 72*n
def t2 : Prop := stride 72 131 0 = 131 + 72*0
def t3 : Prop := ∀ n : Nat, n = n
def t4 : Prop := ∀ n : Nat, stride 72 131 n = 131 + 72*n → stride 72 131 (n+1) = 131 + 72*(n+1)
theorem r0 : t4 := by
  unfold t4
  exact (

    by
      intro n ih
      rw [stride, ih, Nat.mul_succ 72 n, Nat.add_assoc]
  )
theorem r1 : t2 → t4 → t1 := by
  unfold t2 t4 t1
  exact (

    fun b s n => Nat.rec (motive := fun n => stride 72 131 n = 131 + 72*n) b s n
  )
theorem r2 : t2 := by
  unfold t2
  exact (

    rfl
  )
theorem r3 : t3 := by
  unfold t3
  exact (

    fun _ => rfl
  )
def target : Prop := t1
end P33
namespace P34
def t1 : Prop := ∀ x y z : Nat, x = y → y = z → 32*x = 32*z
def t2 : Prop := ∀ n : Nat, n = n
def t3 : Prop := ∀ x y z : Nat, x = y → y = z → x = z
def t4 : Prop := ∀ x y z : Nat, x = y → y = z → 32*x+18 = 32*z+18
theorem r0 : t2 := by
  unfold t2
  exact (

    fun _ => rfl
  )
theorem r1 : t3 → t1 := by
  unfold t3 t1
  exact (

    fun f x y z a b => congrArg (fun t => 32*t) (f x y z a b)
  )
theorem r2 : t1 → t4 := by
  unfold t1 t4
  exact (

    fun f x y z a b => congrArg (fun t => t+18) (f x y z a b)
  )
theorem r3 : t3 := by
  unfold t3
  exact (

    fun _ _ _ a b => a.trans b
  )
def target : Prop := t4
end P34
namespace P35
def t1 : Prop := ∀ (P : Nat → Prop), P 275 → (P 275 → P 16) → (P 16 → P 280) → P 16
def t2 : Prop := ∀ (P : Nat → Prop), P 275 → (P 275 → P 16) → (P 16 → P 280) → P 280
def t3 : Prop := ∀ (P : Nat → Prop), P 275 → (P 275 → P 16) → (P 16 → P 280) → P 275
def t4 : Prop := ∀ n : Nat, n = n
theorem r0 : t3 := by
  unfold t3
  exact (

    fun _ x _ _ => x
  )
theorem r1 : t4 := by
  unfold t4
  exact (

    fun _ => rfl
  )
theorem r2 : t1 → t2 := by
  unfold t1 t2
  exact (

    fun f P h a b => b (f P h a b)
  )
theorem r3 : t3 → t1 := by
  unfold t3 t1
  exact (

    fun f P h a b => a (f P h a b)
  )
def target : Prop := t2
end P35
namespace P36
def t1 : Prop := ∀ x y z : Nat, x = y → y = z → 194*x+62 = 194*z+62
def t2 : Prop := ∀ x y z : Nat, x = y → y = z → x = z
def t3 : Prop := ∀ x y z : Nat, x = y → y = z → 194*x = 194*z
def t4 : Prop := ∀ n : Nat, n = n
theorem r0 : t3 → t1 := by
  unfold t3 t1
  exact (

    fun f x y z a b => congrArg (fun t => t+62) (f x y z a b)
  )
theorem r1 : t2 := by
  unfold t2
  exact (

    fun _ _ _ a b => a.trans b
  )
theorem r2 : t2 → t3 := by
  unfold t2 t3
  exact (

    fun f x y z a b => congrArg (fun t => 194*t) (f x y z a b)
  )
theorem r3 : t4 := by
  unfold t4
  exact (

    fun _ => rfl
  )
def target : Prop := t1
end P36
namespace P37
def t1 : Prop := ∀ n : Nat, stride 2 35 n = 35 + 2*n → stride 2 35 (n+1) = 35 + 2*(n+1)
def t2 : Prop := ∀ n : Nat, n = n
def t3 : Prop := ∀ n : Nat, stride 2 35 n = 35 + 2*n
def t4 : Prop := stride 2 35 0 = 35 + 2*0
theorem r0 : t1 := by
  unfold t1
  exact (

    by
      intro n ih
      rw [stride, ih, Nat.mul_succ 2 n, Nat.add_assoc]
  )
theorem r1 : t4 := by
  unfold t4
  exact (

    rfl
  )
theorem r2 : t2 := by
  unfold t2
  exact (

    fun _ => rfl
  )
theorem r3 : t4 → t1 → t3 := by
  unfold t4 t1 t3
  exact (

    fun b s n => Nat.rec (motive := fun n => stride 2 35 n = 35 + 2*n) b s n
  )
def target : Prop := t3
end P37
namespace P38
def t1 : Prop := ∀ (B : Nat → Type) (f : ∀ i, B i), ∃ x : B 558, x = f 558
def t2 : Prop := ∀ (B : Nat → Type) (f : ∀ i, B i), (∃ y : B 778, f 778 = y) ∧ (∃ x : B 558, x = f 558)
def t3 : Prop := ∀ n : Nat, n = n
def t4 : Prop := ∀ (B : Nat → Type) (f : ∀ i, B i), ∃ y : B 778, f 778 = y
theorem r0 : t4 := by
  unfold t4
  exact (

    fun B f => ⟨f 778,rfl⟩
  )
theorem r1 : t1 := by
  unfold t1
  exact (

    fun B f => ⟨f 558,rfl⟩
  )
theorem r2 : t4 → t1 → t2 := by
  unfold t4 t1 t2
  exact (

    fun g h B f => ⟨g B f,h B f⟩
  )
theorem r3 : t3 := by
  unfold t3
  exact (

    fun _ => rfl
  )
def target : Prop := t2
end P38
namespace P39
def t1 : Prop := ∀ n : Nat, n = n
def t2 : Prop := ∀ x y z : Nat, x = y → y = z → x = z
def t3 : Prop := ∀ x y z : Nat, x = y → y = z → 275*x = 275*z
def t4 : Prop := ∀ x y z : Nat, x = y → y = z → (275*x ≤ 224) → (275*z ≤ 224)
theorem r0 : t1 := by
  unfold t1
  exact (

    fun _ => rfl
  )
theorem r1 : t3 → t4 := by
  unfold t3 t4
  exact (

    fun f x y z a b h => Eq.mp (congrArg (fun t : Nat => t ≤ 224) (f x y z a b)) h
  )
theorem r2 : t2 := by
  unfold t2
  exact (

    fun _ _ _ a b => a.trans b
  )
theorem r3 : t2 → t3 := by
  unfold t2 t3
  exact (

    fun f x y z a b => congrArg (fun t => 275*t) (f x y z a b)
  )
def target : Prop := t4
end P39
namespace P40
def t1 : Prop := ∀ n : Nat, n = n
def t2 : Prop := False
def t3 : Prop := 316 = 316
def t4 : Prop := stride 336 316 0 = 336
def t5 : Prop := 316 ≤ 316+336
theorem r0 : t3 := by
  unfold t3
  exact (

    rfl
  )
theorem r1 : t2 → t4 := by
  unfold t2 t4
  exact (

    fun h => False.elim h
  )
theorem r2 : t1 := by
  unfold t1
  exact (

    fun _ => rfl
  )
theorem r3 : t5 := by
  unfold t5
  exact (

    Nat.le_add_right _ _
  )
def target : Prop := t4
theorem refuted : ¬ (stride 336 316 0 = 336) := by decide
end P40
namespace P41
def t1 : Prop := 72 = 72
def t2 : Prop := ∀ n : Nat, n + 72 = n
def t3 : Prop := ∀ n : Nat, n = n
def t4 : Prop := 72 ≤ 72+169
def t5 : Prop := False
theorem r0 : t1 := by
  unfold t1
  exact (

    rfl
  )
theorem r1 : t3 := by
  unfold t3
  exact (

    fun _ => rfl
  )
theorem r2 : t5 → t2 := by
  unfold t5 t2
  exact (

    fun h => False.elim h
  )
theorem r3 : t4 := by
  unfold t4
  exact (

    Nat.le_add_right _ _
  )
def target : Prop := t2
theorem refuted : ¬ (∀ n : Nat, n + 72 = n) := fun f => (by decide : ¬ (0 + 72 = 0)) (f 0)
end P41
namespace P42
def t1 : Prop := ∀ (P : Nat → Prop), (P 539 ∧ P 984) → P 539
def t2 : Prop := ∀ n : Nat, n = n
def t3 : Prop := ∀ (P : Nat → Prop), (P 539 ∧ P 984) → P 984
def t4 : Prop := ∀ (P : Nat → Prop), (P 539 ∧ P 984) → P 984 ∧ (P 539 ∨ P 499)
theorem r0 : t3 := by
  unfold t3
  exact (

    fun _ h => h.2
  )
theorem r1 : t3 → t1 → t4 := by
  unfold t3 t1 t4
  exact (

    fun g f P h => ⟨g P h,Or.inl (f P h)⟩
  )
theorem r2 : t1 := by
  unfold t1
  exact (

    fun _ h => h.1
  )
theorem r3 : t2 := by
  unfold t2
  exact (

    fun _ => rfl
  )
def target : Prop := t4
end P42
namespace P43
def t1 : Prop := ∀ x y z : Nat, x = y → y = z → 93*x = 93*z
def t2 : Prop := ∀ x y z : Nat, x = y → y = z → x = z
def t3 : Prop := ∀ x y z : Nat, x = y → y = z → 93*x+283 = 93*z+283
def t4 : Prop := ∀ n : Nat, n = n
theorem r0 : t2 := by
  unfold t2
  exact (

    fun _ _ _ a b => a.trans b
  )
theorem r1 : t2 → t1 := by
  unfold t2 t1
  exact (

    fun f x y z a b => congrArg (fun t => 93*t) (f x y z a b)
  )
theorem r2 : t4 := by
  unfold t4
  exact (

    fun _ => rfl
  )
theorem r3 : t1 → t3 := by
  unfold t1 t3
  exact (

    fun f x y z a b => congrArg (fun t => t+283) (f x y z a b)
  )
def target : Prop := t3
end P43
namespace P44
def t1 : Prop := ∀ n : Nat, n = n
def t2 : Prop := ∀ v : Nat → Prop, (¬ v 187) → (¬(¬ v 187) ∨ (v 320)) → ¬(v 320) → False
def t3 : Prop := ∀ v : Nat → Prop, (¬ v 187) → (¬(¬ v 187) ∨ (v 320)) → ¬(v 320) → ¬ v 187
def t4 : Prop := ∀ v : Nat → Prop, (¬ v 187) → (¬(¬ v 187) ∨ (v 320)) → ¬(v 320) → v 320
theorem r0 : t4 → t2 := by
  unfold t4 t2
  exact (

    fun g v a c d => d (g v a c d)
  )
theorem r1 : t1 := by
  unfold t1
  exact (

    fun _ => rfl
  )
theorem r2 : t3 := by
  unfold t3
  exact (

    fun _ h _ _ => h
  )
theorem r3 : t3 → t4 := by
  unfold t3 t4
  exact (

    fun f v a c d => Or.elim c (fun na => False.elim (na (f v a c d))) (fun b => b)
  )
def target : Prop := t2
end P44
namespace P45
def t1 : Prop := ∀ (P : Nat → Prop), P 731 → (P 731 → P 405) → (P 405 → P 936) → P 936
def t2 : Prop := ∀ n : Nat, n = n
def t3 : Prop := ∀ (P : Nat → Prop), P 731 → (P 731 → P 405) → (P 405 → P 936) → P 731
def t4 : Prop := ∀ (P : Nat → Prop), P 731 → (P 731 → P 405) → (P 405 → P 936) → P 405
theorem r0 : t3 → t4 := by
  unfold t3 t4
  exact (

    fun f P h a b => a (f P h a b)
  )
theorem r1 : t3 := by
  unfold t3
  exact (

    fun _ x _ _ => x
  )
theorem r2 : t2 := by
  unfold t2
  exact (

    fun _ => rfl
  )
theorem r3 : t4 → t1 := by
  unfold t4 t1
  exact (

    fun f P h a b => b (f P h a b)
  )
def target : Prop := t1
end P45
namespace P46
def t1 : Prop := ∀ (P : Nat → Prop), (P 279 ∧ P 378) → P 378 ∧ (P 279 ∨ P 165)
def t2 : Prop := ∀ n : Nat, n = n
def t3 : Prop := ∀ (P : Nat → Prop), (P 279 ∧ P 378) → P 378
def t4 : Prop := ∀ (P : Nat → Prop), (P 279 ∧ P 378) → P 279
theorem r0 : t3 := by
  unfold t3
  exact (

    fun _ h => h.2
  )
theorem r1 : t4 := by
  unfold t4
  exact (

    fun _ h => h.1
  )
theorem r2 : t2 := by
  unfold t2
  exact (

    fun _ => rfl
  )
theorem r3 : t3 → t4 → t1 := by
  unfold t3 t4 t1
  exact (

    fun g f P h => ⟨g P h,Or.inl (f P h)⟩
  )
def target : Prop := t1
end P46
namespace P47
def t1 : Prop := ∀ n : Nat, n = n
def t2 : Prop := ∀ (B : Nat → Type) (f : ∀ i, B i), ∃ y : B 811, f 811 = y
def t3 : Prop := ∀ (B : Nat → Type) (f : ∀ i, B i), (∃ y : B 811, f 811 = y) ∧ (∃ x : B 702, x = f 702)
def t4 : Prop := ∀ (B : Nat → Type) (f : ∀ i, B i), ∃ x : B 702, x = f 702
theorem r0 : t2 → t4 → t3 := by
  unfold t2 t4 t3
  exact (

    fun g h B f => ⟨g B f,h B f⟩
  )
theorem r1 : t2 := by
  unfold t2
  exact (

    fun B f => ⟨f 811,rfl⟩
  )
theorem r2 : t4 := by
  unfold t4
  exact (

    fun B f => ⟨f 702,rfl⟩
  )
theorem r3 : t1 := by
  unfold t1
  exact (

    fun _ => rfl
  )
def target : Prop := t3
theorem qNR : ∀ (B : Nat → Type) (f : ∀ i, B i), (∃ y : B 811, f 811 = y) ∧ (∃ x : B 702, x = f 702) := (r0  (r1 ) (r2 ))
end P47
namespace P48
def t1 : Prop := ∀ n : Nat, n = n
def t2 : Prop := ∀ x y z : Nat, x = y → y = z → 294*x = 294*z
def t3 : Prop := ∀ x y z : Nat, x = y → y = z → (294*x ≤ 171) → (294*z ≤ 171)
def t4 : Prop := ∀ x y z : Nat, x = y → y = z → x = z
theorem r0 : t4 := by
  unfold t4
  exact (

    fun _ _ _ a b => a.trans b
  )
theorem r1 : t1 := by
  unfold t1
  exact (

    fun _ => rfl
  )
theorem r2 : t4 → t2 := by
  unfold t4 t2
  exact (

    fun f x y z a b => congrArg (fun t => 294*t) (f x y z a b)
  )
theorem r3 : t2 → t3 := by
  unfold t2 t3
  exact (

    fun f x y z a b h => Eq.mp (congrArg (fun t : Nat => t ≤ 171) (f x y z a b)) h
  )
def target : Prop := t3
end P48
namespace P49
def t1 : Prop := ∀ x y z : Nat, x = y → y = z → x = z
def t2 : Prop := ∀ x y z : Nat, x = y → y = z → 266*x+122 = 266*z+122
def t3 : Prop := ∀ n : Nat, n = n
def t4 : Prop := ∀ x y z : Nat, x = y → y = z → 266*x = 266*z
theorem r0 : t3 := by
  unfold t3
  exact (

    fun _ => rfl
  )
theorem r1 : t1 := by
  unfold t1
  exact (

    fun _ _ _ a b => a.trans b
  )
theorem r2 : t4 → t2 := by
  unfold t4 t2
  exact (

    fun f x y z a b => congrArg (fun t => t+122) (f x y z a b)
  )
theorem r3 : t1 → t4 := by
  unfold t1 t4
  exact (

    fun f x y z a b => congrArg (fun t => 266*t) (f x y z a b)
  )
def target : Prop := t2
end P49
namespace P50
def t1 : Prop := ∀ v : Nat → Prop, v 59 → (¬v 59 ∨ v 408) → v 408 → False
def t2 : Prop := 59 ≤ 59+408
def t3 : Prop := ∀ n : Nat, n = n
def t4 : Prop := 59 = 59
def t5 : Prop := False
theorem r0 : t5 → t1 := by
  unfold t5 t1
  exact (

    fun h => False.elim h
  )
theorem r1 : t3 := by
  unfold t3
  exact (

    fun _ => rfl
  )
theorem r2 : t2 := by
  unfold t2
  exact (

    Nat.le_add_right _ _
  )
theorem r3 : t4 := by
  unfold t4
  exact (

    rfl
  )
def target : Prop := t1
theorem refuted : ¬ (∀ v : Nat → Prop, v 59 → (¬v 59 ∨ v 408) → v 408 → False) := fun f => f (fun _ => True) True.intro (Or.inr True.intro) True.intro
end P50
namespace P51
def t1 : Prop := ∀ (P : Nat → Prop), (P 794 ∧ P 402) → P 402
def t2 : Prop := ∀ (P : Nat → Prop), (P 794 ∧ P 402) → P 794
def t3 : Prop := ∀ (P : Nat → Prop), (P 794 ∧ P 402) → P 402 ∧ (P 794 ∨ P 181)
def t4 : Prop := ∀ n : Nat, n = n
theorem r0 : t1 := by
  unfold t1
  exact (

    fun _ h => h.2
  )
theorem r1 : t4 := by
  unfold t4
  exact (

    fun _ => rfl
  )
theorem r2 : t1 → t2 → t3 := by
  unfold t1 t2 t3
  exact (

    fun g f P h => ⟨g P h,Or.inl (f P h)⟩
  )
theorem r3 : t2 := by
  unfold t2
  exact (

    fun _ h => h.1
  )
def target : Prop := t3
end P51
namespace P52
def t1 : Prop := ∀ n : Nat, n = n
def t2 : Prop := ∀ x y z : Nat, x = y → y = z → x = z
def t3 : Prop := ∀ x y z : Nat, x = y → y = z → 246*x = 246*z
def t4 : Prop := ∀ x y z : Nat, x = y → y = z → (246*x ≤ 154) → (246*z ≤ 154)
theorem r0 : t3 → t4 := by
  unfold t3 t4
  exact (

    fun f x y z a b h => Eq.mp (congrArg (fun t : Nat => t ≤ 154) (f x y z a b)) h
  )
theorem r1 : t1 := by
  unfold t1
  exact (

    fun _ => rfl
  )
theorem r2 : t2 → t3 := by
  unfold t2 t3
  exact (

    fun f x y z a b => congrArg (fun t => 246*t) (f x y z a b)
  )
theorem r3 : t2 := by
  unfold t2
  exact (

    fun _ _ _ a b => a.trans b
  )
def target : Prop := t4
end P52
namespace P53
def t1 : Prop := ∀ n : Nat, n = n
def t2 : Prop := 76 ≤ 76+66
def t3 : Prop := ∀ n : Nat, n + 76 = n
def t4 : Prop := 76 = 76
def t5 : Prop := False
theorem r0 : t2 := by
  unfold t2
  exact (

    Nat.le_add_right _ _
  )
theorem r1 : t1 := by
  unfold t1
  exact (

    fun _ => rfl
  )
theorem r2 : t4 := by
  unfold t4
  exact (

    rfl
  )
theorem r3 : t5 → t3 := by
  unfold t5 t3
  exact (

    fun h => False.elim h
  )
def target : Prop := t3
theorem refuted : ¬ (∀ n : Nat, n + 76 = n) := fun f => (by decide : ¬ (0 + 76 = 0)) (f 0)
end P53
namespace P54
def t1 : Prop := ∀ v : Nat → Prop, (¬ v 99) → (¬(¬ v 99) ∨ (v 696)) → ¬(v 696) → False
def t2 : Prop := ∀ n : Nat, n = n
def t3 : Prop := ∀ v : Nat → Prop, (¬ v 99) → (¬(¬ v 99) ∨ (v 696)) → ¬(v 696) → v 696
def t4 : Prop := ∀ v : Nat → Prop, (¬ v 99) → (¬(¬ v 99) ∨ (v 696)) → ¬(v 696) → ¬ v 99
theorem r0 : t4 → t3 := by
  unfold t4 t3
  exact (

    fun f v a c d => Or.elim c (fun na => False.elim (na (f v a c d))) (fun b => b)
  )
theorem r1 : t3 → t1 := by
  unfold t3 t1
  exact (

    fun g v a c d => d (g v a c d)
  )
theorem r2 : t4 := by
  unfold t4
  exact (

    fun _ h _ _ => h
  )
theorem r3 : t2 := by
  unfold t2
  exact (

    fun _ => rfl
  )
def target : Prop := t1
end P54
namespace P55
def t1 : Prop := ∀ n : Nat, n = n
def t2 : Prop := ∀ (P : Nat → Prop), P 891 → (P 891 → P 469) → (P 469 → P 145) → P 469
def t3 : Prop := ∀ (P : Nat → Prop), P 891 → (P 891 → P 469) → (P 469 → P 145) → P 891
def t4 : Prop := ∀ (P : Nat → Prop), P 891 → (P 891 → P 469) → (P 469 → P 145) → P 145
theorem r0 : t3 := by
  unfold t3
  exact (

    fun _ x _ _ => x
  )
theorem r1 : t3 → t2 := by
  unfold t3 t2
  exact (

    fun f P h a b => a (f P h a b)
  )
theorem r2 : t2 → t4 := by
  unfold t2 t4
  exact (

    fun f P h a b => b (f P h a b)
  )
theorem r3 : t1 := by
  unfold t1
  exact (

    fun _ => rfl
  )
def target : Prop := t4
end P55
namespace P56
def t1 : Prop := ∀ n : Nat, stride 122 94 n = 94 + 122*n
def t2 : Prop := ∀ n : Nat, stride 122 94 n = 94 + 122*n → stride 122 94 (n+1) = 94 + 122*(n+1)
def t3 : Prop := stride 122 94 0 = 94 + 122*0
def t4 : Prop := ∀ n : Nat, n = n
theorem r0 : t4 := by
  unfold t4
  exact (

    fun _ => rfl
  )
theorem r1 : t3 → t2 → t1 := by
  unfold t3 t2 t1
  exact (

    fun b s n => Nat.rec (motive := fun n => stride 122 94 n = 94 + 122*n) b s n
  )
theorem r2 : t3 := by
  unfold t3
  exact (

    rfl
  )
theorem r3 : t2 := by
  unfold t2
  exact (

    by
      intro n ih
      rw [stride, ih, Nat.mul_succ 122 n, Nat.add_assoc]
  )
def target : Prop := t1
theorem qNR : ∀ n : Nat, stride 122 94 n = 94 + 122*n := (r1  (r2 ) (r3 ))
end P56
namespace P57
def t1 : Prop := 223 = 223
def t2 : Prop := ∀ n : Nat, n = n
def t3 : Prop := 223 ≤ 223+408
def t4 : Prop := False
def t5 : Prop := ∀ v : Nat → Prop, v 223 → (¬v 223 ∨ v 408) → v 408 → False
theorem r0 : t2 := by
  unfold t2
  exact (

    fun _ => rfl
  )
theorem r1 : t3 := by
  unfold t3
  exact (

    Nat.le_add_right _ _
  )
theorem r2 : t1 := by
  unfold t1
  exact (

    rfl
  )
theorem r3 : t4 → t5 := by
  unfold t4 t5
  exact (

    fun h => False.elim h
  )
def target : Prop := t5
theorem refuted : ¬ (∀ v : Nat → Prop, v 223 → (¬v 223 ∨ v 408) → v 408 → False) := fun f => f (fun _ => True) True.intro (Or.inr True.intro) True.intro
end P57
namespace P58
def t1 : Prop := ∀ v : Nat → Prop, (v 175) → (¬(v 175) ∨ (¬ v 818)) → ¬(¬ v 818) → False
def t2 : Prop := ∀ v : Nat → Prop, (v 175) → (¬(v 175) ∨ (¬ v 818)) → ¬(¬ v 818) → ¬ v 818
def t3 : Prop := ∀ n : Nat, n = n
def t4 : Prop := ∀ v : Nat → Prop, (v 175) → (¬(v 175) ∨ (¬ v 818)) → ¬(¬ v 818) → v 175
theorem r0 : t3 := by
  unfold t3
  exact (

    fun _ => rfl
  )
theorem r1 : t4 := by
  unfold t4
  exact (

    fun _ h _ _ => h
  )
theorem r2 : t2 → t1 := by
  unfold t2 t1
  exact (

    fun g v a c d => d (g v a c d)
  )
theorem r3 : t4 → t2 := by
  unfold t4 t2
  exact (

    fun f v a c d => Or.elim c (fun na => False.elim (na (f v a c d))) (fun b => b)
  )
def target : Prop := t1
end P58
namespace P59
def t1 : Prop := ∀ (B : Nat → Type) (f : ∀ i, B i), ∃ x : B 400, x = f 400
def t2 : Prop := ∀ (B : Nat → Type) (f : ∀ i, B i), ∃ y : B 445, f 445 = y
def t3 : Prop := ∀ (B : Nat → Type) (f : ∀ i, B i), (∃ y : B 445, f 445 = y) ∧ (∃ x : B 400, x = f 400)
def t4 : Prop := ∀ n : Nat, n = n
theorem r0 : t1 := by
  unfold t1
  exact (

    fun B f => ⟨f 400,rfl⟩
  )
theorem r1 : t4 := by
  unfold t4
  exact (

    fun _ => rfl
  )
theorem r2 : t2 → t1 → t3 := by
  unfold t2 t1 t3
  exact (

    fun g h B f => ⟨g B f,h B f⟩
  )
theorem r3 : t2 := by
  unfold t2
  exact (

    fun B f => ⟨f 445,rfl⟩
  )
def target : Prop := t3
end P59
namespace P60
def t1 : Prop := ∀ n : Nat, n = n
def t2 : Prop := ∀ v : Nat → Prop, (v 157) → (¬(v 157) ∨ (v 507)) → ¬(v 507) → v 507
def t3 : Prop := ∀ v : Nat → Prop, (v 157) → (¬(v 157) ∨ (v 507)) → ¬(v 507) → False
def t4 : Prop := ∀ v : Nat → Prop, (v 157) → (¬(v 157) ∨ (v 507)) → ¬(v 507) → v 157
theorem r0 : t4 → t2 := by
  unfold t4 t2
  exact (

    fun f v a c d => Or.elim c (fun na => False.elim (na (f v a c d))) (fun b => b)
  )
theorem r1 : t2 → t3 := by
  unfold t2 t3
  exact (

    fun g v a c d => d (g v a c d)
  )
theorem r2 : t4 := by
  unfold t4
  exact (

    fun _ h _ _ => h
  )
theorem r3 : t1 := by
  unfold t1
  exact (

    fun _ => rfl
  )
def target : Prop := t3
end P60
namespace P61
def t1 : Prop := ∀ P : Nat → Prop, P 92 → P 145
def t2 : Prop := 92 = 92
def t3 : Prop := False
def t4 : Prop := ∀ n : Nat, n = n
def t5 : Prop := 92 ≤ 92+145
theorem r0 : t5 := by
  unfold t5
  exact (

    Nat.le_add_right _ _
  )
theorem r1 : t2 := by
  unfold t2
  exact (

    rfl
  )
theorem r2 : t3 → t1 := by
  unfold t3 t1
  exact (

    fun h => False.elim h
  )
theorem r3 : t4 := by
  unfold t4
  exact (

    fun _ => rfl
  )
def target : Prop := t1
theorem refuted : ¬ (∀ P : Nat → Prop, P 92 → P 145) := fun h => (by decide : ¬ (145 = 92)) (h (fun n => n = 92) rfl)
end P61
namespace P62
def t1 : Prop := 374 ≤ 374+194
def t2 : Prop := ∀ v : Nat → Prop, v 374 → (¬v 374 ∨ v 194) → v 194 → False
def t3 : Prop := ∀ n : Nat, n = n
def t4 : Prop := 374 = 374
def t5 : Prop := False
theorem r0 : t1 := by
  unfold t1
  exact (

    Nat.le_add_right _ _
  )
theorem r1 : t3 := by
  unfold t3
  exact (

    fun _ => rfl
  )
theorem r2 : t4 := by
  unfold t4
  exact (

    rfl
  )
theorem r3 : t5 → t2 := by
  unfold t5 t2
  exact (

    fun h => False.elim h
  )
def target : Prop := t2
theorem refuted : ¬ (∀ v : Nat → Prop, v 374 → (¬v 374 ∨ v 194) → v 194 → False) := fun f => f (fun _ => True) True.intro (Or.inr True.intro) True.intro
end P62
namespace P63
def t1 : Prop := 102 ≤ 102+466
def t2 : Prop := 102 = 102
def t3 : Prop := False
def t4 : Prop := ∀ n : Nat, n = n
def t5 : Prop := stride 466 102 0 = 466
theorem r0 : t3 → t5 := by
  unfold t3 t5
  exact (

    fun h => False.elim h
  )
theorem r1 : t4 := by
  unfold t4
  exact (

    fun _ => rfl
  )
theorem r2 : t2 := by
  unfold t2
  exact (

    rfl
  )
theorem r3 : t1 := by
  unfold t1
  exact (

    Nat.le_add_right _ _
  )
def target : Prop := t5
theorem refuted : ¬ (stride 466 102 0 = 466) := by decide
end P63
namespace P64
def t1 : Prop := ∀ v : Nat → Prop, (¬ v 337) → (¬(¬ v 337) ∨ (¬ v 351)) → ¬(¬ v 351) → ¬ v 337
def t2 : Prop := ∀ n : Nat, n = n
def t3 : Prop := ∀ v : Nat → Prop, (¬ v 337) → (¬(¬ v 337) ∨ (¬ v 351)) → ¬(¬ v 351) → ¬ v 351
def t4 : Prop := ∀ v : Nat → Prop, (¬ v 337) → (¬(¬ v 337) ∨ (¬ v 351)) → ¬(¬ v 351) → False
theorem r0 : t2 := by
  unfold t2
  exact (

    fun _ => rfl
  )
theorem r1 : t3 → t4 := by
  unfold t3 t4
  exact (

    fun g v a c d => d (g v a c d)
  )
theorem r2 : t1 := by
  unfold t1
  exact (

    fun _ h _ _ => h
  )
theorem r3 : t1 → t3 := by
  unfold t1 t3
  exact (

    fun f v a c d => Or.elim c (fun na => False.elim (na (f v a c d))) (fun b => b)
  )
def target : Prop := t4
end P64
namespace P65
def t1 : Prop := 386 = 386
def t2 : Prop := False
def t3 : Prop := 386 ≤ 386+137
def t4 : Prop := ∀ P : Nat → Prop, P 386 → P 137
def t5 : Prop := ∀ n : Nat, n = n
theorem r0 : t2 → t4 := by
  unfold t2 t4
  exact (

    fun h => False.elim h
  )
theorem r1 : t3 := by
  unfold t3
  exact (

    Nat.le_add_right _ _
  )
theorem r2 : t1 := by
  unfold t1
  exact (

    rfl
  )
theorem r3 : t5 := by
  unfold t5
  exact (

    fun _ => rfl
  )
def target : Prop := t4
theorem refuted : ¬ (∀ P : Nat → Prop, P 386 → P 137) := fun h => (by decide : ¬ (137 = 386)) (h (fun n => n = 386) rfl)
end P65
namespace P66
def t1 : Prop := ∀ v : Nat → Prop, v 416 → (¬v 416 ∨ v 419) → v 419 → False
def t2 : Prop := 416 ≤ 416+419
def t3 : Prop := ∀ n : Nat, n = n
def t4 : Prop := False
def t5 : Prop := 416 = 416
theorem r0 : t5 := by
  unfold t5
  exact (

    rfl
  )
theorem r1 : t3 := by
  unfold t3
  exact (

    fun _ => rfl
  )
theorem r2 : t4 → t1 := by
  unfold t4 t1
  exact (

    fun h => False.elim h
  )
theorem r3 : t2 := by
  unfold t2
  exact (

    Nat.le_add_right _ _
  )
def target : Prop := t1
theorem refuted : ¬ (∀ v : Nat → Prop, v 416 → (¬v 416 ∨ v 419) → v 419 → False) := fun f => f (fun _ => True) True.intro (Or.inr True.intro) True.intro
end P66
namespace P67
def t1 : Prop := stride 105 38 0 = 38 + 105*0
def t2 : Prop := ∀ n : Nat, n = n
def t3 : Prop := ∀ n : Nat, stride 105 38 n = 38 + 105*n
def t4 : Prop := ∀ n : Nat, stride 105 38 n = 38 + 105*n → stride 105 38 (n+1) = 38 + 105*(n+1)
theorem r0 : t1 → t4 → t3 := by
  unfold t1 t4 t3
  exact (

    fun b s n => Nat.rec (motive := fun n => stride 105 38 n = 38 + 105*n) b s n
  )
theorem r1 : t1 := by
  unfold t1
  exact (

    rfl
  )
theorem r2 : t2 := by
  unfold t2
  exact (

    fun _ => rfl
  )
theorem r3 : t4 := by
  unfold t4
  exact (

    by
      intro n ih
      rw [stride, ih, Nat.mul_succ 105 n, Nat.add_assoc]
  )
def target : Prop := t3
end P67
namespace P68
def t1 : Prop := ∀ n : Nat, n = n
def t2 : Prop := ∀ v : Nat → Prop, (¬ v 705) → (¬(¬ v 705) ∨ (v 58)) → ¬(v 58) → v 58
def t3 : Prop := ∀ v : Nat → Prop, (¬ v 705) → (¬(¬ v 705) ∨ (v 58)) → ¬(v 58) → ¬ v 705
def t4 : Prop := ∀ v : Nat → Prop, (¬ v 705) → (¬(¬ v 705) ∨ (v 58)) → ¬(v 58) → False
theorem r0 : t1 := by
  unfold t1
  exact (

    fun _ => rfl
  )
theorem r1 : t3 := by
  unfold t3
  exact (

    fun _ h _ _ => h
  )
theorem r2 : t2 → t4 := by
  unfold t2 t4
  exact (

    fun g v a c d => d (g v a c d)
  )
theorem r3 : t3 → t2 := by
  unfold t3 t2
  exact (

    fun f v a c d => Or.elim c (fun na => False.elim (na (f v a c d))) (fun b => b)
  )
def target : Prop := t4
end P68
namespace P69
def t1 : Prop := ∀ n : Nat, n = n
def t2 : Prop := ∀ P : Nat → Prop, P 29 → P 219
def t3 : Prop := 29 ≤ 29+219
def t4 : Prop := 29 = 29
def t5 : Prop := False
theorem r0 : t1 := by
  unfold t1
  exact (

    fun _ => rfl
  )
theorem r1 : t3 := by
  unfold t3
  exact (

    Nat.le_add_right _ _
  )
theorem r2 : t4 := by
  unfold t4
  exact (

    rfl
  )
theorem r3 : t5 → t2 := by
  unfold t5 t2
  exact (

    fun h => False.elim h
  )
def target : Prop := t2
theorem refuted : ¬ (∀ P : Nat → Prop, P 29 → P 219) := fun h => (by decide : ¬ (219 = 29)) (h (fun n => n = 29) rfl)
end P69
namespace P70
def t1 : Prop := ∀ (B : Nat → Type) (f : ∀ i, B i), ∃ x : B 372, x = f 372
def t2 : Prop := ∀ (B : Nat → Type) (f : ∀ i, B i), ∃ y : B 807, f 807 = y
def t3 : Prop := ∀ n : Nat, n = n
def t4 : Prop := ∀ (B : Nat → Type) (f : ∀ i, B i), (∃ y : B 807, f 807 = y) ∧ (∃ x : B 372, x = f 372)
theorem r0 : t3 := by
  unfold t3
  exact (

    fun _ => rfl
  )
theorem r1 : t1 := by
  unfold t1
  exact (

    fun B f => ⟨f 372,rfl⟩
  )
theorem r2 : t2 → t1 → t4 := by
  unfold t2 t1 t4
  exact (

    fun g h B f => ⟨g B f,h B f⟩
  )
theorem r3 : t2 := by
  unfold t2
  exact (

    fun B f => ⟨f 807,rfl⟩
  )
def target : Prop := t4
end P70
namespace P71
def t1 : Prop := ∀ x y z : Nat, x = y → y = z → (127*x ≤ 261) → (127*z ≤ 261)
def t2 : Prop := ∀ x y z : Nat, x = y → y = z → 127*x = 127*z
def t3 : Prop := ∀ n : Nat, n = n
def t4 : Prop := ∀ x y z : Nat, x = y → y = z → x = z
theorem r0 : t2 → t1 := by
  unfold t2 t1
  exact (

    fun f x y z a b h => Eq.mp (congrArg (fun t : Nat => t ≤ 261) (f x y z a b)) h
  )
theorem r1 : t4 → t2 := by
  unfold t4 t2
  exact (

    fun f x y z a b => congrArg (fun t => 127*t) (f x y z a b)
  )
theorem r2 : t4 := by
  unfold t4
  exact (

    fun _ _ _ a b => a.trans b
  )
theorem r3 : t3 := by
  unfold t3
  exact (

    fun _ => rfl
  )
def target : Prop := t1
end P71
namespace P72
def t1 : Prop := ∀ v : Nat → Prop, (v 527) → (¬(v 527) ∨ (v 249)) → ¬(v 249) → v 249
def t2 : Prop := ∀ v : Nat → Prop, (v 527) → (¬(v 527) ∨ (v 249)) → ¬(v 249) → v 527
def t3 : Prop := ∀ n : Nat, n = n
def t4 : Prop := ∀ v : Nat → Prop, (v 527) → (¬(v 527) ∨ (v 249)) → ¬(v 249) → False
theorem r0 : t2 → t1 := by
  unfold t2 t1
  exact (

    fun f v a c d => Or.elim c (fun na => False.elim (na (f v a c d))) (fun b => b)
  )
theorem r1 : t3 := by
  unfold t3
  exact (

    fun _ => rfl
  )
theorem r2 : t2 := by
  unfold t2
  exact (

    fun _ h _ _ => h
  )
theorem r3 : t1 → t4 := by
  unfold t1 t4
  exact (

    fun g v a c d => d (g v a c d)
  )
def target : Prop := t4
end P72
namespace P73
def t1 : Prop := 44 ≤ 44+380
def t2 : Prop := 44 = 44
def t3 : Prop := False
def t4 : Prop := ∀ P : Nat → Prop, P 44 → P 380
def t5 : Prop := ∀ n : Nat, n = n
theorem r0 : t2 := by
  unfold t2
  exact (

    rfl
  )
theorem r1 : t1 := by
  unfold t1
  exact (

    Nat.le_add_right _ _
  )
theorem r2 : t3 → t4 := by
  unfold t3 t4
  exact (

    fun h => False.elim h
  )
theorem r3 : t5 := by
  unfold t5
  exact (

    fun _ => rfl
  )
def target : Prop := t4
theorem refuted : ¬ (∀ P : Nat → Prop, P 44 → P 380) := fun h => (by decide : ¬ (380 = 44)) (h (fun n => n = 44) rfl)
end P73
namespace P74
def t1 : Prop := False
def t2 : Prop := ∀ n : Nat, n = n
def t3 : Prop := 348 ≤ 348+54
def t4 : Prop := ∀ P : Nat → Prop, P 348 → P 54
def t5 : Prop := 348 = 348
theorem r0 : t5 := by
  unfold t5
  exact (

    rfl
  )
theorem r1 : t2 := by
  unfold t2
  exact (

    fun _ => rfl
  )
theorem r2 : t1 → t4 := by
  unfold t1 t4
  exact (

    fun h => False.elim h
  )
theorem r3 : t3 := by
  unfold t3
  exact (

    Nat.le_add_right _ _
  )
def target : Prop := t4
theorem refuted : ¬ (∀ P : Nat → Prop, P 348 → P 54) := fun h => (by decide : ¬ (54 = 348)) (h (fun n => n = 348) rfl)
end P74
namespace P75
def t1 : Prop := ∀ n : Nat, stride 50 122 n = 122 + 50*n
def t2 : Prop := ∀ n : Nat, stride 50 122 n = 122 + 50*n → stride 50 122 (n+1) = 122 + 50*(n+1)
def t3 : Prop := ∀ n : Nat, n = n
def t4 : Prop := stride 50 122 0 = 122 + 50*0
theorem r0 : t4 := by
  unfold t4
  exact (

    rfl
  )
theorem r1 : t4 → t2 → t1 := by
  unfold t4 t2 t1
  exact (

    fun b s n => Nat.rec (motive := fun n => stride 50 122 n = 122 + 50*n) b s n
  )
theorem r2 : t3 := by
  unfold t3
  exact (

    fun _ => rfl
  )
theorem r3 : t2 := by
  unfold t2
  exact (

    by
      intro n ih
      rw [stride, ih, Nat.mul_succ 50 n, Nat.add_assoc]
  )
def target : Prop := t1
end P75
namespace P76
def t1 : Prop := ∀ n : Nat, n = n
def t2 : Prop := ∀ n : Nat, stride 38 119 n = 119 + 38*n → stride 38 119 (n+1) = 119 + 38*(n+1)
def t3 : Prop := ∀ n : Nat, stride 38 119 n = 119 + 38*n
def t4 : Prop := stride 38 119 0 = 119 + 38*0
theorem r0 : t4 → t2 → t3 := by
  unfold t4 t2 t3
  exact (

    fun b s n => Nat.rec (motive := fun n => stride 38 119 n = 119 + 38*n) b s n
  )
theorem r1 : t2 := by
  unfold t2
  exact (

    by
      intro n ih
      rw [stride, ih, Nat.mul_succ 38 n, Nat.add_assoc]
  )
theorem r2 : t4 := by
  unfold t4
  exact (

    rfl
  )
theorem r3 : t1 := by
  unfold t1
  exact (

    fun _ => rfl
  )
def target : Prop := t3
end P76
namespace P77
def t1 : Prop := stride 109 124 0 = 124 + 109*0
def t2 : Prop := ∀ n : Nat, stride 109 124 n = 124 + 109*n
def t3 : Prop := ∀ n : Nat, n = n
def t4 : Prop := ∀ n : Nat, stride 109 124 n = 124 + 109*n → stride 109 124 (n+1) = 124 + 109*(n+1)
theorem r0 : t1 → t4 → t2 := by
  unfold t1 t4 t2
  exact (

    fun b s n => Nat.rec (motive := fun n => stride 109 124 n = 124 + 109*n) b s n
  )
theorem r1 : t4 := by
  unfold t4
  exact (

    by
      intro n ih
      rw [stride, ih, Nat.mul_succ 109 n, Nat.add_assoc]
  )
theorem r2 : t1 := by
  unfold t1
  exact (

    rfl
  )
theorem r3 : t3 := by
  unfold t3
  exact (

    fun _ => rfl
  )
def target : Prop := t2
end P77
namespace P78
def t1 : Prop := ∀ v : Nat → Prop, (v 371) → (¬(v 371) ∨ (¬ v 390)) → ¬(¬ v 390) → False
def t2 : Prop := ∀ v : Nat → Prop, (v 371) → (¬(v 371) ∨ (¬ v 390)) → ¬(¬ v 390) → ¬ v 390
def t3 : Prop := ∀ v : Nat → Prop, (v 371) → (¬(v 371) ∨ (¬ v 390)) → ¬(¬ v 390) → v 371
def t4 : Prop := ∀ n : Nat, n = n
theorem r0 : t3 := by
  unfold t3
  exact (

    fun _ h _ _ => h
  )
theorem r1 : t2 → t1 := by
  unfold t2 t1
  exact (

    fun g v a c d => d (g v a c d)
  )
theorem r2 : t4 := by
  unfold t4
  exact (

    fun _ => rfl
  )
theorem r3 : t3 → t2 := by
  unfold t3 t2
  exact (

    fun f v a c d => Or.elim c (fun na => False.elim (na (f v a c d))) (fun b => b)
  )
def target : Prop := t1
end P78
namespace P79
def t1 : Prop := ∀ n : Nat, n = n
def t2 : Prop := ∀ x y z : Nat, x = y → y = z → 130*x = 130*z
def t3 : Prop := ∀ x y z : Nat, x = y → y = z → (130*x ≤ 102) → (130*z ≤ 102)
def t4 : Prop := ∀ x y z : Nat, x = y → y = z → x = z
theorem r0 : t1 := by
  unfold t1
  exact (

    fun _ => rfl
  )
theorem r1 : t2 → t3 := by
  unfold t2 t3
  exact (

    fun f x y z a b h => Eq.mp (congrArg (fun t : Nat => t ≤ 102) (f x y z a b)) h
  )
theorem r2 : t4 := by
  unfold t4
  exact (

    fun _ _ _ a b => a.trans b
  )
theorem r3 : t4 → t2 := by
  unfold t4 t2
  exact (

    fun f x y z a b => congrArg (fun t => 130*t) (f x y z a b)
  )
def target : Prop := t3
end P79
namespace P80
def t1 : Prop := stride 498 21 0 = 498
def t2 : Prop := 21 ≤ 21+498
def t3 : Prop := ∀ n : Nat, n = n
def t4 : Prop := 21 = 21
def t5 : Prop := False
theorem r0 : t5 → t1 := by
  unfold t5 t1
  exact (

    fun h => False.elim h
  )
theorem r1 : t4 := by
  unfold t4
  exact (

    rfl
  )
theorem r2 : t3 := by
  unfold t3
  exact (

    fun _ => rfl
  )
theorem r3 : t2 := by
  unfold t2
  exact (

    Nat.le_add_right _ _
  )
def target : Prop := t1
theorem refuted : ¬ (stride 498 21 0 = 498) := by decide
end P80
namespace P81
def t1 : Prop := ∀ (P : Nat → Prop), (P 617 ∧ P 562) → P 562
def t2 : Prop := ∀ (P : Nat → Prop), (P 617 ∧ P 562) → P 617
def t3 : Prop := ∀ (P : Nat → Prop), (P 617 ∧ P 562) → P 562 ∧ (P 617 ∨ P 108)
def t4 : Prop := ∀ n : Nat, n = n
theorem r0 : t2 := by
  unfold t2
  exact (

    fun _ h => h.1
  )
theorem r1 : t1 := by
  unfold t1
  exact (

    fun _ h => h.2
  )
theorem r2 : t1 → t2 → t3 := by
  unfold t1 t2 t3
  exact (

    fun g f P h => ⟨g P h,Or.inl (f P h)⟩
  )
theorem r3 : t4 := by
  unfold t4
  exact (

    fun _ => rfl
  )
def target : Prop := t3
end P81
namespace P82
def t1 : Prop := True
def t2 : Prop := ∀ n : Nat, n = n
def t3 : Prop := ∀ m n p : Nat, m * n * p = m * (n*p)
def t4 : Prop := 1 ≤ (3 : Nat)
theorem r0 : t1 := by
  unfold t1
  exact (

    True.intro
  )
theorem r1 : t2 := by
  unfold t2
  exact (

    fun _ => rfl
  )
theorem r2 : t4 := by
  unfold t4
  exact (

    by decide
  )
theorem r3 : t3 := by
  unfold t3
  exact (

    Nat.mul_assoc
  )
def target : Prop := t3
theorem qNS : ∀ m n p : Nat, m * n * p = m * (n*p) := (r3 )
theorem qNR : ∀ m n p : Nat, m * n * p = m * (n*p) := (r3 )
theorem qNT : ∀ m n p : Nat, m * n * p = m * (n*p) := (r3 )
theorem qNE : ∀ m n p : Nat, m * n * p = m * (n*p) := (r3 )
end P82
namespace P83
def t1 : Prop := ∀ (P : Nat → Prop), (P 224 ∧ P 377) → P 224
def t2 : Prop := ∀ (P : Nat → Prop), (P 224 ∧ P 377) → P 377 ∧ (P 224 ∨ P 728)
def t3 : Prop := ∀ (P : Nat → Prop), (P 224 ∧ P 377) → P 377
def t4 : Prop := ∀ n : Nat, n = n
theorem r0 : t3 := by
  unfold t3
  exact (

    fun _ h => h.2
  )
theorem r1 : t3 → t1 → t2 := by
  unfold t3 t1 t2
  exact (

    fun g f P h => ⟨g P h,Or.inl (f P h)⟩
  )
theorem r2 : t4 := by
  unfold t4
  exact (

    fun _ => rfl
  )
theorem r3 : t1 := by
  unfold t1
  exact (

    fun _ h => h.1
  )
def target : Prop := t2
end P83
namespace P84
def t1 : Prop := 403 ≤ 403+449
def t2 : Prop := 403 = 403
def t3 : Prop := False
def t4 : Prop := ∀ n : Nat, n = n
def t5 : Prop := ∀ n : Nat, n + 403 = n
theorem r0 : t3 → t5 := by
  unfold t3 t5
  exact (

    fun h => False.elim h
  )
theorem r1 : t2 := by
  unfold t2
  exact (

    rfl
  )
theorem r2 : t4 := by
  unfold t4
  exact (

    fun _ => rfl
  )
theorem r3 : t1 := by
  unfold t1
  exact (

    Nat.le_add_right _ _
  )
def target : Prop := t5
theorem refuted : ¬ (∀ n : Nat, n + 403 = n) := fun f => (by decide : ¬ (0 + 403 = 0)) (f 0)
end P84
namespace P85
def t1 : Prop := stride 24 57 0 = 57 + 24*0
def t2 : Prop := ∀ n : Nat, stride 24 57 n = 57 + 24*n
def t3 : Prop := ∀ n : Nat, stride 24 57 n = 57 + 24*n → stride 24 57 (n+1) = 57 + 24*(n+1)
def t4 : Prop := ∀ n : Nat, n = n
theorem r0 : t1 := by
  unfold t1
  exact (

    rfl
  )
theorem r1 : t4 := by
  unfold t4
  exact (

    fun _ => rfl
  )
theorem r2 : t3 := by
  unfold t3
  exact (

    by
      intro n ih
      rw [stride, ih, Nat.mul_succ 24 n, Nat.add_assoc]
  )
theorem r3 : t1 → t3 → t2 := by
  unfold t1 t3 t2
  exact (

    fun b s n => Nat.rec (motive := fun n => stride 24 57 n = 57 + 24*n) b s n
  )
def target : Prop := t2
end P85
namespace P86
def t1 : Prop := 1 ≤ (3 : Nat)
def t2 : Prop := ∀ m n : Nat, m * n = n * m
def t3 : Prop := ∀ n : Nat, n = n
def t4 : Prop := True
theorem r0 : t1 := by
  unfold t1
  exact (

    by decide
  )
theorem r1 : t4 := by
  unfold t4
  exact (

    True.intro
  )
theorem r2 : t2 := by
  unfold t2
  exact (

    Nat.mul_comm
  )
theorem r3 : t3 := by
  unfold t3
  exact (

    fun _ => rfl
  )
def target : Prop := t2
end P86
namespace P87
def t1 : Prop := 434 = 434
def t2 : Prop := False
def t3 : Prop := 434 ≤ 434+477
def t4 : Prop := stride 477 434 0 = 477
def t5 : Prop := ∀ n : Nat, n = n
theorem r0 : t2 → t4 := by
  unfold t2 t4
  exact (

    fun h => False.elim h
  )
theorem r1 : t3 := by
  unfold t3
  exact (

    Nat.le_add_right _ _
  )
theorem r2 : t1 := by
  unfold t1
  exact (

    rfl
  )
theorem r3 : t5 := by
  unfold t5
  exact (

    fun _ => rfl
  )
def target : Prop := t4
theorem refuted : ¬ (stride 477 434 0 = 477) := by decide
end P87

open Backwards
namespace P40
theorem path_qXR : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
theorem blocked_qXR : ¬ Walk [target] [] := noFalse refuted
end P40
namespace P40
theorem path_qXT : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
theorem blocked_qXT : ¬ Walk [target] [] := noFalse refuted
end P40
namespace P18
theorem path_qNR : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
end P18
namespace P18
theorem path_qNT : Walk [target] [] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := []) (.leaf r1) ?_
  exact .done _
theorem replay_qNT : target := closed path_qNT
end P18
namespace P16
theorem path_qNR : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P16
namespace P16
theorem path_qNT : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P16
namespace P06
theorem path_qNR : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
end P06
namespace P06
theorem path_qNT : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
end P06
namespace P62
theorem path_qXR : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
theorem blocked_qXR : ¬ Walk [target] [] := noFalse refuted
end P62
namespace P62
theorem path_qXT : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
theorem blocked_qXT : ¬ Walk [target] [] := noFalse refuted
end P62
namespace P83
theorem path_qNR : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P83
namespace P83
theorem path_qNT : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P83
namespace P09
theorem path_qNR : Walk [target] [] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t4, t3]) (.binary r1) ?_
  refine Walk.step (b := [t3]) (.leaf r2) ?_
  refine Walk.step (b := []) (.leaf r3) ?_
  exact .done _
theorem replay_qNR : target := closed path_qNR
end P09
namespace P09
theorem path_qNT : Walk [target] [t4, t3] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t4, t3]) (.binary r1) ?_
  refine Walk.step (b := [t4, t3]) (.reject _) ?_
  refine Walk.step (b := [t4, t3]) (.reject _) ?_
  exact .done _
end P09
namespace P30
theorem path_qNR : Walk [target] [t4, t3] := by
  refine Walk.step (b := [t4, t3]) (.binary r2) ?_
  refine Walk.step (b := [t4, t3]) (.reject _) ?_
  refine Walk.step (b := [t4, t3]) (.reject _) ?_
  refine Walk.step (b := [t4, t3]) (.reject _) ?_
  refine Walk.step (b := [t4, t3]) (.reject _) ?_
  exact .done _
end P30
namespace P30
theorem path_qNT : Walk [target] [t4, t3] := by
  refine Walk.step (b := [t4, t3]) (.binary r2) ?_
  refine Walk.step (b := [t4, t3]) (.reject _) ?_
  refine Walk.step (b := [t4, t3]) (.reject _) ?_
  refine Walk.step (b := [t4, t3]) (.reject _) ?_
  refine Walk.step (b := [t4, t3]) (.reject _) ?_
  exact .done _
end P30
namespace P40
theorem path_qNR : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
theorem blocked_qNR : ¬ Walk [target] [] := noFalse refuted
end P40
namespace P40
theorem path_qNT : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
theorem blocked_qNT : ¬ Walk [target] [] := noFalse refuted
end P40
namespace P49
theorem path_qNR : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P49
namespace P49
theorem path_qNT : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P49
namespace P56
theorem path_qNR : Walk [target] [] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t3, t2]) (.binary r1) ?_
  refine Walk.step (b := [t2]) (.leaf r2) ?_
  refine Walk.step (b := []) (.leaf r3) ?_
  exact .done _
theorem replay_qNR : target := closed path_qNR
end P56
namespace P56
theorem path_qNT : Walk [target] [t3, t2] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t3, t2]) (.binary r1) ?_
  refine Walk.step (b := [t3, t2]) (.reject _) ?_
  refine Walk.step (b := [t3, t2]) (.reject _) ?_
  exact .done _
end P56
namespace P73
theorem path_qXR : Walk [target] [t3] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.unary r2) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
theorem blocked_qXR : ¬ Walk [target] [] := noFalse refuted
end P73
namespace P73
theorem path_qXT : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
theorem blocked_qXT : ¬ Walk [target] [] := noFalse refuted
end P73
namespace P25
theorem path_qXR : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
theorem blocked_qXR : ¬ Walk [target] [] := noFalse refuted
end P25
namespace P25
theorem path_qXT : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
theorem blocked_qXT : ¬ Walk [target] [] := noFalse refuted
end P25
namespace P63
theorem path_qNR : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.unary r0) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
theorem blocked_qNR : ¬ Walk [target] [] := noFalse refuted
end P63
namespace P63
theorem path_qNT : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.unary r0) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
theorem blocked_qNT : ¬ Walk [target] [] := noFalse refuted
end P63
namespace P33
theorem path_qNR : Walk [target] [t4] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t2, t4]) (.binary r1) ?_
  refine Walk.step (b := [t4]) (.leaf r2) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P33
namespace P33
theorem path_qNT : Walk [target] [t4] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t2, t4]) (.binary r1) ?_
  refine Walk.step (b := [t4]) (.leaf r2) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P33
namespace P44
theorem path_qNR : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P44
namespace P44
theorem path_qNT : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P44
namespace P22
theorem path_qNR : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P22
namespace P22
theorem path_qNT : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P22
namespace P61
theorem path_qNR : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
theorem blocked_qNR : ¬ Walk [target] [] := noFalse refuted
end P61
namespace P61
theorem path_qNT : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
theorem blocked_qNT : ¬ Walk [target] [] := noFalse refuted
end P61
namespace P62
theorem path_qNR : Walk [target] [t5] := by
  refine Walk.step (b := [t5]) (.unary r3) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  exact .done _
theorem blocked_qNR : ¬ Walk [target] [] := noFalse refuted
end P62
namespace P62
theorem path_qNT : Walk [target] [t5] := by
  refine Walk.step (b := [t5]) (.unary r3) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  exact .done _
theorem blocked_qNT : ¬ Walk [target] [] := noFalse refuted
end P62
namespace P84
theorem path_qNR : Walk [target] [t5] := by
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  exact .done _
theorem blocked_qNR : ¬ Walk [target] [] := noFalse refuted
end P84
namespace P84
theorem path_qNT : Walk [target] [t3] := by
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.unary r0) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
theorem blocked_qNT : ¬ Walk [target] [] := noFalse refuted
end P84
namespace P81
theorem path_qNR : Walk [target] [t1, t2] := by
  refine Walk.step (b := [t1, t2]) (.binary r2) ?_
  refine Walk.step (b := [t1, t2]) (.reject _) ?_
  refine Walk.step (b := [t1, t2]) (.reject _) ?_
  refine Walk.step (b := [t1, t2]) (.reject _) ?_
  refine Walk.step (b := [t1, t2]) (.reject _) ?_
  exact .done _
end P81
namespace P81
theorem path_qNT : Walk [target] [t2] := by
  refine Walk.step (b := [t1, t2]) (.binary r2) ?_
  refine Walk.step (b := [t1, t2]) (.reject _) ?_
  refine Walk.step (b := [t1, t2]) (.reject _) ?_
  refine Walk.step (b := [t1, t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.leaf r1) ?_
  exact .done _
end P81
namespace P10
theorem path_qNR : Walk [target] [t4, t1] := by
  refine Walk.step (b := [t4, t1]) (.binary r3) ?_
  refine Walk.step (b := [t4, t1]) (.reject _) ?_
  refine Walk.step (b := [t4, t1]) (.reject _) ?_
  refine Walk.step (b := [t4, t1]) (.reject _) ?_
  refine Walk.step (b := [t4, t1]) (.reject _) ?_
  exact .done _
end P10
namespace P10
theorem path_qNT : Walk [target] [t4, t1] := by
  refine Walk.step (b := [t4, t1]) (.binary r3) ?_
  refine Walk.step (b := [t4, t1]) (.reject _) ?_
  refine Walk.step (b := [t4, t1]) (.reject _) ?_
  refine Walk.step (b := [t4, t1]) (.reject _) ?_
  refine Walk.step (b := [t4, t1]) (.reject _) ?_
  exact .done _
end P10
namespace P20
theorem path_qNR : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P20
namespace P20
theorem path_qNT : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P20
namespace P53
theorem path_qXR : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
theorem blocked_qXR : ¬ Walk [target] [] := noFalse refuted
end P53
namespace P53
theorem path_qXT : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
theorem blocked_qXT : ¬ Walk [target] [] := noFalse refuted
end P53
namespace P26
theorem path_qNR : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P26
namespace P26
theorem path_qNT : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P26
namespace P79
theorem path_qNR : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P79
namespace P79
theorem path_qNT : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P79
namespace P86
theorem path_qNR : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P86
namespace P86
theorem path_qNT : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P86
namespace P64
theorem path_qNR : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P64
namespace P64
theorem path_qNT : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P64
namespace P72
theorem path_qNR : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P72
namespace P72
theorem path_qNT : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P72
namespace P02
theorem path_qNR : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P02
namespace P02
theorem path_qNT : Walk [target] [t3] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.unary r1) ?_
  refine Walk.step (b := [t3]) (.unary r2) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P02
namespace P80
theorem path_qXR : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
theorem blocked_qXR : ¬ Walk [target] [] := noFalse refuted
end P80
namespace P80
theorem path_qXT : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
theorem blocked_qXT : ¬ Walk [target] [] := noFalse refuted
end P80
namespace P69
theorem path_qNR : Walk [target] [t5] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.unary r3) ?_
  exact .done _
theorem blocked_qNR : ¬ Walk [target] [] := noFalse refuted
end P69
namespace P69
theorem path_qNT : Walk [target] [t5] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.unary r3) ?_
  exact .done _
theorem blocked_qNT : ¬ Walk [target] [] := noFalse refuted
end P69
namespace P70
theorem path_qNR : Walk [target] [t2, t1] := by
  refine Walk.step (b := [t2, t1]) (.binary r2) ?_
  refine Walk.step (b := [t2, t1]) (.reject _) ?_
  refine Walk.step (b := [t2, t1]) (.reject _) ?_
  refine Walk.step (b := [t2, t1]) (.reject _) ?_
  refine Walk.step (b := [t2, t1]) (.reject _) ?_
  exact .done _
end P70
namespace P70
theorem path_qNT : Walk [target] [t1] := by
  refine Walk.step (b := [t2, t1]) (.binary r2) ?_
  refine Walk.step (b := [t2, t1]) (.reject _) ?_
  refine Walk.step (b := [t2, t1]) (.reject _) ?_
  refine Walk.step (b := [t2, t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.leaf r3) ?_
  exact .done _
end P70
namespace P85
theorem path_qNR : Walk [target] [t1, t3] := by
  refine Walk.step (b := [t1, t3]) (.binary r3) ?_
  refine Walk.step (b := [t1, t3]) (.reject _) ?_
  refine Walk.step (b := [t1, t3]) (.reject _) ?_
  refine Walk.step (b := [t1, t3]) (.reject _) ?_
  refine Walk.step (b := [t1, t3]) (.reject _) ?_
  exact .done _
end P85
namespace P85
theorem path_qNT : Walk [target] [t1, t3] := by
  refine Walk.step (b := [t1, t3]) (.binary r3) ?_
  refine Walk.step (b := [t1, t3]) (.reject _) ?_
  refine Walk.step (b := [t1, t3]) (.reject _) ?_
  refine Walk.step (b := [t1, t3]) (.reject _) ?_
  refine Walk.step (b := [t1, t3]) (.reject _) ?_
  exact .done _
end P85
namespace P01
theorem path_qNR : Walk [target] [t2, t3] := by
  refine Walk.step (b := [t2, t3]) (.binary r0) ?_
  refine Walk.step (b := [t2, t3]) (.reject _) ?_
  refine Walk.step (b := [t2, t3]) (.reject _) ?_
  refine Walk.step (b := [t2, t3]) (.reject _) ?_
  refine Walk.step (b := [t2, t3]) (.reject _) ?_
  exact .done _
end P01
namespace P01
theorem path_qNT : Walk [target] [t2, t3] := by
  refine Walk.step (b := [t2, t3]) (.binary r0) ?_
  refine Walk.step (b := [t2, t3]) (.reject _) ?_
  refine Walk.step (b := [t2, t3]) (.reject _) ?_
  refine Walk.step (b := [t2, t3]) (.reject _) ?_
  refine Walk.step (b := [t2, t3]) (.reject _) ?_
  exact .done _
end P01
namespace P37
theorem path_qNR : Walk [target] [t4, t1] := by
  refine Walk.step (b := [t4, t1]) (.binary r3) ?_
  refine Walk.step (b := [t4, t1]) (.reject _) ?_
  refine Walk.step (b := [t4, t1]) (.reject _) ?_
  refine Walk.step (b := [t4, t1]) (.reject _) ?_
  refine Walk.step (b := [t4, t1]) (.reject _) ?_
  exact .done _
end P37
namespace P37
theorem path_qNT : Walk [target] [t4, t1] := by
  refine Walk.step (b := [t4, t1]) (.binary r3) ?_
  refine Walk.step (b := [t4, t1]) (.reject _) ?_
  refine Walk.step (b := [t4, t1]) (.reject _) ?_
  refine Walk.step (b := [t4, t1]) (.reject _) ?_
  refine Walk.step (b := [t4, t1]) (.reject _) ?_
  exact .done _
end P37
namespace P29
theorem path_qNR : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P29
namespace P29
theorem path_qNT : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P29
namespace P43
theorem path_qNR : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.unary r3) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
end P43
namespace P43
theorem path_qNT : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.unary r3) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
end P43
namespace P51
theorem path_qNR : Walk [target] [t1, t2] := by
  refine Walk.step (b := [t1, t2]) (.binary r2) ?_
  refine Walk.step (b := [t1, t2]) (.reject _) ?_
  refine Walk.step (b := [t1, t2]) (.reject _) ?_
  refine Walk.step (b := [t1, t2]) (.reject _) ?_
  refine Walk.step (b := [t1, t2]) (.reject _) ?_
  exact .done _
end P51
namespace P51
theorem path_qNT : Walk [target] [t1, t2] := by
  refine Walk.step (b := [t1, t2]) (.binary r2) ?_
  refine Walk.step (b := [t1, t2]) (.reject _) ?_
  refine Walk.step (b := [t1, t2]) (.reject _) ?_
  refine Walk.step (b := [t1, t2]) (.reject _) ?_
  refine Walk.step (b := [t1, t2]) (.reject _) ?_
  exact .done _
end P51
namespace P19
theorem path_qNR : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P19
namespace P19
theorem path_qNT : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P19
namespace P28
theorem path_qNR : Walk [target] [t4] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.unary r1) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P28
namespace P28
theorem path_qNT : Walk [target] [t4] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.unary r1) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P28
namespace P78
theorem path_qNR : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
end P78
namespace P78
theorem path_qNT : Walk [target] [t2] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.unary r1) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P78
namespace P21
theorem path_qNR : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.unary r3) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P21
namespace P21
theorem path_qNT : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.unary r3) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P21
namespace P15
theorem path_qXR : Walk [target] [t3] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.unary r1) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
theorem blocked_qXR : ¬ Walk [target] [] := noFalse refuted
end P15
namespace P15
theorem path_qXT : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
theorem blocked_qXT : ¬ Walk [target] [] := noFalse refuted
end P15
namespace P23
theorem path_qNR : Walk [target] [t4, t1] := by
  refine Walk.step (b := [t4, t1]) (.binary r3) ?_
  refine Walk.step (b := [t4, t1]) (.reject _) ?_
  refine Walk.step (b := [t4, t1]) (.reject _) ?_
  refine Walk.step (b := [t4, t1]) (.reject _) ?_
  refine Walk.step (b := [t4, t1]) (.reject _) ?_
  exact .done _
end P23
namespace P23
theorem path_qNT : Walk [target] [t4, t1] := by
  refine Walk.step (b := [t4, t1]) (.binary r3) ?_
  refine Walk.step (b := [t4, t1]) (.reject _) ?_
  refine Walk.step (b := [t4, t1]) (.reject _) ?_
  refine Walk.step (b := [t4, t1]) (.reject _) ?_
  refine Walk.step (b := [t4, t1]) (.reject _) ?_
  exact .done _
end P23
namespace P45
theorem path_qNR : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.unary r3) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P45
namespace P45
theorem path_qNT : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.unary r3) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P45
namespace P36
theorem path_qNR : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
end P36
namespace P36
theorem path_qNT : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
end P36
namespace P42
theorem path_qNR : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P42
namespace P42
theorem path_qNT : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P42
namespace P74
theorem path_qNR : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
theorem blocked_qNR : ¬ Walk [target] [] := noFalse refuted
end P74
namespace P74
theorem path_qNT : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
theorem blocked_qNT : ¬ Walk [target] [] := noFalse refuted
end P74
namespace P63
theorem path_qXR : Walk [target] [t5] := by
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  exact .done _
theorem blocked_qXR : ¬ Walk [target] [] := noFalse refuted
end P63
namespace P63
theorem path_qXT : Walk [target] [t5] := by
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  exact .done _
theorem blocked_qXT : ¬ Walk [target] [] := noFalse refuted
end P63
namespace P00
theorem path_qNR : Walk [target] [t4, t2] := by
  refine Walk.step (b := [t4, t2]) (.binary r3) ?_
  refine Walk.step (b := [t4, t2]) (.reject _) ?_
  refine Walk.step (b := [t4, t2]) (.reject _) ?_
  refine Walk.step (b := [t4, t2]) (.reject _) ?_
  refine Walk.step (b := [t4, t2]) (.reject _) ?_
  exact .done _
end P00
namespace P00
theorem path_qNT : Walk [target] [t2] := by
  refine Walk.step (b := [t4, t2]) (.binary r3) ?_
  refine Walk.step (b := [t4, t2]) (.reject _) ?_
  refine Walk.step (b := [t4, t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.leaf r2) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P00
namespace P15
theorem path_qNR : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
theorem blocked_qNR : ¬ Walk [target] [] := noFalse refuted
end P15
namespace P15
theorem path_qNT : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
theorem blocked_qNT : ¬ Walk [target] [] := noFalse refuted
end P15
namespace P35
theorem path_qNR : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P35
namespace P35
theorem path_qNT : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P35
namespace P17
theorem path_qXR : Walk [target] [t5] := by
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  exact .done _
theorem blocked_qXR : ¬ Walk [target] [] := noFalse refuted
end P17
namespace P17
theorem path_qXT : Walk [target] [t5] := by
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  exact .done _
theorem blocked_qXT : ¬ Walk [target] [] := noFalse refuted
end P17
namespace P32
theorem path_qNR : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
theorem blocked_qNR : ¬ Walk [target] [] := noFalse refuted
end P32
namespace P32
theorem path_qNT : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
theorem blocked_qNT : ¬ Walk [target] [] := noFalse refuted
end P32
namespace P66
theorem path_qXR : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
theorem blocked_qXR : ¬ Walk [target] [] := noFalse refuted
end P66
namespace P66
theorem path_qXT : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
theorem blocked_qXT : ¬ Walk [target] [] := noFalse refuted
end P66
namespace P65
theorem path_qXR : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
theorem blocked_qXR : ¬ Walk [target] [] := noFalse refuted
end P65
namespace P65
theorem path_qXT : Walk [target] [t2] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.unary r0) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
theorem blocked_qXT : ¬ Walk [target] [] := noFalse refuted
end P65
namespace P32
theorem path_qXR : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
theorem blocked_qXR : ¬ Walk [target] [] := noFalse refuted
end P32
namespace P32
theorem path_qXT : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
theorem blocked_qXT : ¬ Walk [target] [] := noFalse refuted
end P32
namespace P17
theorem path_qNR : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.unary r3) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
theorem blocked_qNR : ¬ Walk [target] [] := noFalse refuted
end P17
namespace P17
theorem path_qNT : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.unary r3) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
theorem blocked_qNT : ¬ Walk [target] [] := noFalse refuted
end P17
namespace P41
theorem path_qXR : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
theorem blocked_qXR : ¬ Walk [target] [] := noFalse refuted
end P41
namespace P41
theorem path_qXT : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
theorem blocked_qXT : ¬ Walk [target] [] := noFalse refuted
end P41
namespace P67
theorem path_qNR : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P67
namespace P67
theorem path_qNT : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P67
namespace P55
theorem path_qNR : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P55
namespace P55
theorem path_qNT : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P55
namespace P13
theorem path_qNR : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P13
namespace P13
theorem path_qNT : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P13
namespace P05
theorem path_qNR : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P05
namespace P05
theorem path_qNT : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P05
namespace P74
theorem path_qXR : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
theorem blocked_qXR : ¬ Walk [target] [] := noFalse refuted
end P74
namespace P74
theorem path_qXT : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
theorem blocked_qXT : ¬ Walk [target] [] := noFalse refuted
end P74
namespace P48
theorem path_qNR : Walk [target] [t4] := by
  refine Walk.step (b := [t2]) (.unary r3) ?_
  refine Walk.step (b := [t4]) (.unary r2) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P48
namespace P48
theorem path_qNT : Walk [target] [t4] := by
  refine Walk.step (b := [t2]) (.unary r3) ?_
  refine Walk.step (b := [t4]) (.unary r2) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P48
namespace P57
theorem path_qXR : Walk [target] [t5] := by
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  exact .done _
theorem blocked_qXR : ¬ Walk [target] [] := noFalse refuted
end P57
namespace P57
theorem path_qXT : Walk [target] [t5] := by
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  exact .done _
theorem blocked_qXT : ¬ Walk [target] [] := noFalse refuted
end P57
namespace P38
theorem path_qNR : Walk [target] [t4, t1] := by
  refine Walk.step (b := [t4, t1]) (.binary r2) ?_
  refine Walk.step (b := [t4, t1]) (.reject _) ?_
  refine Walk.step (b := [t4, t1]) (.reject _) ?_
  refine Walk.step (b := [t4, t1]) (.reject _) ?_
  refine Walk.step (b := [t4, t1]) (.reject _) ?_
  exact .done _
end P38
namespace P38
theorem path_qNT : Walk [target] [t4, t1] := by
  refine Walk.step (b := [t4, t1]) (.binary r2) ?_
  refine Walk.step (b := [t4, t1]) (.reject _) ?_
  refine Walk.step (b := [t4, t1]) (.reject _) ?_
  refine Walk.step (b := [t4, t1]) (.reject _) ?_
  refine Walk.step (b := [t4, t1]) (.reject _) ?_
  exact .done _
end P38
namespace P04
theorem path_qNR : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P04
namespace P04
theorem path_qNT : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P04
namespace P59
theorem path_qNR : Walk [target] [t2, t1] := by
  refine Walk.step (b := [t2, t1]) (.binary r2) ?_
  refine Walk.step (b := [t2, t1]) (.reject _) ?_
  refine Walk.step (b := [t2, t1]) (.reject _) ?_
  refine Walk.step (b := [t2, t1]) (.reject _) ?_
  refine Walk.step (b := [t2, t1]) (.reject _) ?_
  exact .done _
end P59
namespace P59
theorem path_qNT : Walk [target] [t1] := by
  refine Walk.step (b := [t2, t1]) (.binary r2) ?_
  refine Walk.step (b := [t2, t1]) (.reject _) ?_
  refine Walk.step (b := [t2, t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.leaf r3) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
end P59
namespace P54
theorem path_qNR : Walk [target] [t3] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.unary r1) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P54
namespace P54
theorem path_qNT : Walk [target] [t3] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.unary r1) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P54
namespace P03
theorem path_qNR : Walk [target] [t1] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.unary r2) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
end P03
namespace P03
theorem path_qNT : Walk [target] [t1] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.unary r2) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
end P03
namespace P68
theorem path_qNR : Walk [target] [t3] := by
  refine Walk.step (b := [t2]) (.unary r2) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.unary r3) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P68
namespace P68
theorem path_qNT : Walk [target] [t3] := by
  refine Walk.step (b := [t2]) (.unary r2) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.unary r3) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P68
namespace P41
theorem path_qNR : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
theorem blocked_qNR : ¬ Walk [target] [] := noFalse refuted
end P41
namespace P41
theorem path_qNT : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
theorem blocked_qNT : ¬ Walk [target] [] := noFalse refuted
end P41
namespace P12
theorem path_qNR : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.unary r3) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P12
namespace P12
theorem path_qNT : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.unary r3) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P12
namespace P60
theorem path_qNR : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P60
namespace P60
theorem path_qNT : Walk [target] [t2] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.unary r1) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P60
namespace P84
theorem path_qXR : Walk [target] [t5] := by
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  exact .done _
theorem blocked_qXR : ¬ Walk [target] [] := noFalse refuted
end P84
namespace P84
theorem path_qXT : Walk [target] [t5] := by
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  exact .done _
theorem blocked_qXT : ¬ Walk [target] [] := noFalse refuted
end P84
namespace P77
theorem path_qNR : Walk [target] [t4] := by
  refine Walk.step (b := [t1, t4]) (.binary r0) ?_
  refine Walk.step (b := [t1, t4]) (.reject _) ?_
  refine Walk.step (b := [t1, t4]) (.reject _) ?_
  refine Walk.step (b := [t1, t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.leaf r2) ?_
  exact .done _
end P77
namespace P77
theorem path_qNT : Walk [target] [t1, t4] := by
  refine Walk.step (b := [t1, t4]) (.binary r0) ?_
  refine Walk.step (b := [t1, t4]) (.reject _) ?_
  refine Walk.step (b := [t1, t4]) (.reject _) ?_
  refine Walk.step (b := [t1, t4]) (.reject _) ?_
  refine Walk.step (b := [t1, t4]) (.reject _) ?_
  exact .done _
end P77
namespace P58
theorem path_qNR : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
end P58
namespace P58
theorem path_qNT : Walk [target] [t2] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.unary r2) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P58
namespace P57
theorem path_qNR : Walk [target] [t5] := by
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  exact .done _
theorem blocked_qNR : ¬ Walk [target] [] := noFalse refuted
end P57
namespace P57
theorem path_qNT : Walk [target] [t5] := by
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  exact .done _
theorem blocked_qNT : ¬ Walk [target] [] := noFalse refuted
end P57
namespace P46
theorem path_qNR : Walk [target] [t3, t4] := by
  refine Walk.step (b := [t3, t4]) (.binary r3) ?_
  refine Walk.step (b := [t3, t4]) (.reject _) ?_
  refine Walk.step (b := [t3, t4]) (.reject _) ?_
  refine Walk.step (b := [t3, t4]) (.reject _) ?_
  refine Walk.step (b := [t3, t4]) (.reject _) ?_
  exact .done _
end P46
namespace P46
theorem path_qNT : Walk [target] [t3, t4] := by
  refine Walk.step (b := [t3, t4]) (.binary r3) ?_
  refine Walk.step (b := [t3, t4]) (.reject _) ?_
  refine Walk.step (b := [t3, t4]) (.reject _) ?_
  refine Walk.step (b := [t3, t4]) (.reject _) ?_
  refine Walk.step (b := [t3, t4]) (.reject _) ?_
  exact .done _
end P46
namespace P11
theorem path_qNR : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P11
namespace P11
theorem path_qNT : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P11
namespace P25
theorem path_qNR : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
theorem blocked_qNR : ¬ Walk [target] [] := noFalse refuted
end P25
namespace P25
theorem path_qNT : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
theorem blocked_qNT : ¬ Walk [target] [] := noFalse refuted
end P25
namespace P87
theorem path_qXR : Walk [target] [t2] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.unary r0) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
theorem blocked_qXR : ¬ Walk [target] [] := noFalse refuted
end P87
namespace P87
theorem path_qXT : Walk [target] [t2] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.unary r0) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
theorem blocked_qXT : ¬ Walk [target] [] := noFalse refuted
end P87
namespace P50
theorem path_qNR : Walk [target] [t5] := by
  refine Walk.step (b := [t5]) (.unary r0) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  exact .done _
theorem blocked_qNR : ¬ Walk [target] [] := noFalse refuted
end P50
namespace P50
theorem path_qNT : Walk [target] [t5] := by
  refine Walk.step (b := [t5]) (.unary r0) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  exact .done _
theorem blocked_qNT : ¬ Walk [target] [] := noFalse refuted
end P50
namespace P75
theorem path_qNR : Walk [target] [t4, t2] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t4, t2]) (.binary r1) ?_
  refine Walk.step (b := [t4, t2]) (.reject _) ?_
  refine Walk.step (b := [t4, t2]) (.reject _) ?_
  exact .done _
end P75
namespace P75
theorem path_qNT : Walk [target] [t4, t2] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t4, t2]) (.binary r1) ?_
  refine Walk.step (b := [t4, t2]) (.reject _) ?_
  refine Walk.step (b := [t4, t2]) (.reject _) ?_
  exact .done _
end P75
namespace P27
theorem path_qNR : Walk [target] [t3] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.unary r1) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P27
namespace P27
theorem path_qNT : Walk [target] [t3] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.unary r1) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P27
namespace P61
theorem path_qXR : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
theorem blocked_qXR : ¬ Walk [target] [] := noFalse refuted
end P61
namespace P61
theorem path_qXT : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
theorem blocked_qXT : ¬ Walk [target] [] := noFalse refuted
end P61
namespace P87
theorem path_qNR : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.unary r0) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
theorem blocked_qNR : ¬ Walk [target] [] := noFalse refuted
end P87
namespace P87
theorem path_qNT : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.unary r0) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
theorem blocked_qNT : ¬ Walk [target] [] := noFalse refuted
end P87
namespace P31
theorem path_qNR : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P31
namespace P31
theorem path_qNT : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P31
namespace P39
theorem path_qNR : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P39
namespace P39
theorem path_qNT : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P39
namespace P50
theorem path_qXR : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
theorem blocked_qXR : ¬ Walk [target] [] := noFalse refuted
end P50
namespace P50
theorem path_qXT : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
theorem blocked_qXT : ¬ Walk [target] [] := noFalse refuted
end P50
namespace P08
theorem path_qNR : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P08
namespace P08
theorem path_qNT : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P08
namespace P53
theorem path_qNR : Walk [target] [t5] := by
  refine Walk.step (b := [t5]) (.unary r3) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  exact .done _
theorem blocked_qNR : ¬ Walk [target] [] := noFalse refuted
end P53
namespace P53
theorem path_qNT : Walk [target] [t5] := by
  refine Walk.step (b := [t5]) (.unary r3) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  exact .done _
theorem blocked_qNT : ¬ Walk [target] [] := noFalse refuted
end P53
namespace P24
theorem path_qNR : Walk [target] [t2, t1] := by
  refine Walk.step (b := [t2, t1]) (.binary r3) ?_
  refine Walk.step (b := [t2, t1]) (.reject _) ?_
  refine Walk.step (b := [t2, t1]) (.reject _) ?_
  refine Walk.step (b := [t2, t1]) (.reject _) ?_
  refine Walk.step (b := [t2, t1]) (.reject _) ?_
  exact .done _
end P24
namespace P24
theorem path_qNT : Walk [target] [t2, t1] := by
  refine Walk.step (b := [t2, t1]) (.binary r3) ?_
  refine Walk.step (b := [t2, t1]) (.reject _) ?_
  refine Walk.step (b := [t2, t1]) (.reject _) ?_
  refine Walk.step (b := [t2, t1]) (.reject _) ?_
  refine Walk.step (b := [t2, t1]) (.reject _) ?_
  exact .done _
end P24
namespace P80
theorem path_qNR : Walk [target] [t5] := by
  refine Walk.step (b := [t5]) (.unary r0) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  exact .done _
theorem blocked_qNR : ¬ Walk [target] [] := noFalse refuted
end P80
namespace P80
theorem path_qNT : Walk [target] [t5] := by
  refine Walk.step (b := [t5]) (.unary r0) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  exact .done _
theorem blocked_qNT : ¬ Walk [target] [] := noFalse refuted
end P80
namespace P66
theorem path_qNR : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
theorem blocked_qNR : ¬ Walk [target] [] := noFalse refuted
end P66
namespace P66
theorem path_qNT : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
theorem blocked_qNT : ¬ Walk [target] [] := noFalse refuted
end P66
namespace P76
theorem path_qNR : Walk [target] [t2] := by
  refine Walk.step (b := [t4, t2]) (.binary r0) ?_
  refine Walk.step (b := [t4, t2]) (.reject _) ?_
  refine Walk.step (b := [t4, t2]) (.reject _) ?_
  refine Walk.step (b := [t4, t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.leaf r2) ?_
  exact .done _
end P76
namespace P76
theorem path_qNT : Walk [target] [t2] := by
  refine Walk.step (b := [t4, t2]) (.binary r0) ?_
  refine Walk.step (b := [t4, t2]) (.reject _) ?_
  refine Walk.step (b := [t4, t2]) (.reject _) ?_
  refine Walk.step (b := [t4, t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.leaf r2) ?_
  exact .done _
end P76
namespace P65
theorem path_qNR : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
theorem blocked_qNR : ¬ Walk [target] [] := noFalse refuted
end P65
namespace P65
theorem path_qNT : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
theorem blocked_qNT : ¬ Walk [target] [] := noFalse refuted
end P65
namespace P47
theorem path_qNR : Walk [target] [] := by
  refine Walk.step (b := [t2, t4]) (.binary r0) ?_
  refine Walk.step (b := [t2, t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.leaf r1) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := []) (.leaf r2) ?_
  exact .done _
theorem replay_qNR : target := closed path_qNR
end P47
namespace P47
theorem path_qNT : Walk [target] [t4] := by
  refine Walk.step (b := [t2, t4]) (.binary r0) ?_
  refine Walk.step (b := [t2, t4]) (.reject _) ?_
  refine Walk.step (b := [t2, t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.leaf r1) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P47
namespace P69
theorem path_qXR : Walk [target] [t5] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.unary r3) ?_
  exact .done _
theorem blocked_qXR : ¬ Walk [target] [] := noFalse refuted
end P69
namespace P69
theorem path_qXT : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
theorem blocked_qXT : ¬ Walk [target] [] := noFalse refuted
end P69
namespace P52
theorem path_qNR : Walk [target] [t2] := by
  refine Walk.step (b := [t3]) (.unary r0) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.unary r2) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P52
namespace P52
theorem path_qNT : Walk [target] [t2] := by
  refine Walk.step (b := [t3]) (.unary r0) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.unary r2) ?_
  exact .done _
end P52
namespace P71
theorem path_qNR : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
end P71
namespace P71
theorem path_qNT : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
end P71
namespace P73
theorem path_qNR : Walk [target] [t3] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.unary r2) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
theorem blocked_qNR : ¬ Walk [target] [] := noFalse refuted
end P73
namespace P73
theorem path_qNT : Walk [target] [t3] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.unary r2) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
theorem blocked_qNT : ¬ Walk [target] [] := noFalse refuted
end P73
namespace P14
theorem path_qNR : Walk [target] [t2, t1] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t2, t1]) (.binary r1) ?_
  refine Walk.step (b := [t2, t1]) (.reject _) ?_
  refine Walk.step (b := [t2, t1]) (.reject _) ?_
  exact .done _
end P14
namespace P14
theorem path_qNT : Walk [target] [t2, t1] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t2, t1]) (.binary r1) ?_
  refine Walk.step (b := [t2, t1]) (.reject _) ?_
  exact .done _
end P14
namespace P82
theorem path_qNR : Walk [target] [] := by
  refine Walk.step (b := []) (.leaf r3) ?_
  exact .done _
theorem replay_qNR : target := closed path_qNR
end P82
namespace P82
theorem path_qNT : Walk [target] [] := by
  refine Walk.step (b := []) (.leaf r3) ?_
  exact .done _
theorem replay_qNT : target := closed path_qNT
end P82
namespace P34
theorem path_qNR : Walk [target] [t1] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.unary r2) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
end P34
namespace P34
theorem path_qNT : Walk [target] [t1] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.unary r2) ?_
  exact .done _
end P34
namespace P07
theorem path_qNR : Walk [target] [] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := []) (.leaf r3) ?_
  exact .done _
theorem replay_qNR : target := closed path_qNR
end P07
namespace P07
theorem path_qNT : Walk [target] [] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := []) (.leaf r3) ?_
  exact .done _
theorem replay_qNT : target := closed path_qNT
end P07
namespace P40
theorem path_qXE : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
theorem blocked_qXE : ¬ Walk [target] [] := noFalse refuted
end P40
namespace P18
theorem path_qNE : Walk [target] [] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := []) (.leaf r1) ?_
  exact .done _
theorem replay_qNE : target := closed path_qNE
end P18
namespace P16
theorem path_qNE : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P16
namespace P06
theorem path_qNE : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
end P06
namespace P62
theorem path_qXE : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
theorem blocked_qXE : ¬ Walk [target] [] := noFalse refuted
end P62
namespace P83
theorem path_qNE : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P83
namespace P09
theorem path_qNE : Walk [target] [t4, t3] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t4, t3]) (.binary r1) ?_
  refine Walk.step (b := [t4, t3]) (.reject _) ?_
  refine Walk.step (b := [t4, t3]) (.reject _) ?_
  exact .done _
end P09
namespace P30
theorem path_qNE : Walk [target] [t4, t3] := by
  refine Walk.step (b := [t4, t3]) (.binary r2) ?_
  refine Walk.step (b := [t4, t3]) (.reject _) ?_
  refine Walk.step (b := [t4, t3]) (.reject _) ?_
  refine Walk.step (b := [t4, t3]) (.reject _) ?_
  refine Walk.step (b := [t4, t3]) (.reject _) ?_
  exact .done _
end P30
namespace P40
theorem path_qNE : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
theorem blocked_qNE : ¬ Walk [target] [] := noFalse refuted
end P40
namespace P49
theorem path_qNE : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P49
namespace P56
theorem path_qNE : Walk [target] [t3, t2] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t3, t2]) (.binary r1) ?_
  refine Walk.step (b := [t3, t2]) (.reject _) ?_
  refine Walk.step (b := [t3, t2]) (.reject _) ?_
  exact .done _
end P56
namespace P73
theorem path_qXE : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
theorem blocked_qXE : ¬ Walk [target] [] := noFalse refuted
end P73
namespace P25
theorem path_qXE : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
theorem blocked_qXE : ¬ Walk [target] [] := noFalse refuted
end P25
namespace P63
theorem path_qNE : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.unary r0) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
theorem blocked_qNE : ¬ Walk [target] [] := noFalse refuted
end P63
namespace P33
theorem path_qNE : Walk [target] [t4] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t2, t4]) (.binary r1) ?_
  refine Walk.step (b := [t4]) (.leaf r2) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P33
namespace P44
theorem path_qNE : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P44
namespace P22
theorem path_qNE : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P22
namespace P61
theorem path_qNE : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
theorem blocked_qNE : ¬ Walk [target] [] := noFalse refuted
end P61
namespace P62
theorem path_qNE : Walk [target] [t5] := by
  refine Walk.step (b := [t5]) (.unary r3) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  exact .done _
theorem blocked_qNE : ¬ Walk [target] [] := noFalse refuted
end P62
namespace P84
theorem path_qNE : Walk [target] [t3] := by
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.unary r0) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
theorem blocked_qNE : ¬ Walk [target] [] := noFalse refuted
end P84
namespace P81
theorem path_qNE : Walk [target] [t2] := by
  refine Walk.step (b := [t1, t2]) (.binary r2) ?_
  refine Walk.step (b := [t1, t2]) (.reject _) ?_
  refine Walk.step (b := [t1, t2]) (.reject _) ?_
  refine Walk.step (b := [t1, t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.leaf r1) ?_
  exact .done _
end P81
namespace P10
theorem path_qNE : Walk [target] [t4, t1] := by
  refine Walk.step (b := [t4, t1]) (.binary r3) ?_
  refine Walk.step (b := [t4, t1]) (.reject _) ?_
  refine Walk.step (b := [t4, t1]) (.reject _) ?_
  refine Walk.step (b := [t4, t1]) (.reject _) ?_
  refine Walk.step (b := [t4, t1]) (.reject _) ?_
  exact .done _
end P10
namespace P20
theorem path_qNE : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P20
namespace P53
theorem path_qXE : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
theorem blocked_qXE : ¬ Walk [target] [] := noFalse refuted
end P53
namespace P26
theorem path_qNE : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P26
namespace P79
theorem path_qNE : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P79
namespace P86
theorem path_qNE : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P86
namespace P64
theorem path_qNE : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P64
namespace P72
theorem path_qNE : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P72
namespace P02
theorem path_qNE : Walk [target] [t3] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.unary r1) ?_
  refine Walk.step (b := [t3]) (.unary r2) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P02
namespace P80
theorem path_qXE : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
theorem blocked_qXE : ¬ Walk [target] [] := noFalse refuted
end P80
namespace P69
theorem path_qNE : Walk [target] [t5] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.unary r3) ?_
  exact .done _
theorem blocked_qNE : ¬ Walk [target] [] := noFalse refuted
end P69
namespace P70
theorem path_qNE : Walk [target] [t1] := by
  refine Walk.step (b := [t2, t1]) (.binary r2) ?_
  refine Walk.step (b := [t2, t1]) (.reject _) ?_
  refine Walk.step (b := [t2, t1]) (.reject _) ?_
  refine Walk.step (b := [t2, t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.leaf r3) ?_
  exact .done _
end P70
namespace P85
theorem path_qNE : Walk [target] [t1, t3] := by
  refine Walk.step (b := [t1, t3]) (.binary r3) ?_
  refine Walk.step (b := [t1, t3]) (.reject _) ?_
  refine Walk.step (b := [t1, t3]) (.reject _) ?_
  refine Walk.step (b := [t1, t3]) (.reject _) ?_
  refine Walk.step (b := [t1, t3]) (.reject _) ?_
  exact .done _
end P85
namespace P01
theorem path_qNE : Walk [target] [t2, t3] := by
  refine Walk.step (b := [t2, t3]) (.binary r0) ?_
  refine Walk.step (b := [t2, t3]) (.reject _) ?_
  refine Walk.step (b := [t2, t3]) (.reject _) ?_
  refine Walk.step (b := [t2, t3]) (.reject _) ?_
  refine Walk.step (b := [t2, t3]) (.reject _) ?_
  exact .done _
end P01
namespace P37
theorem path_qNE : Walk [target] [t4, t1] := by
  refine Walk.step (b := [t4, t1]) (.binary r3) ?_
  refine Walk.step (b := [t4, t1]) (.reject _) ?_
  refine Walk.step (b := [t4, t1]) (.reject _) ?_
  refine Walk.step (b := [t4, t1]) (.reject _) ?_
  refine Walk.step (b := [t4, t1]) (.reject _) ?_
  exact .done _
end P37
namespace P29
theorem path_qNE : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P29
namespace P43
theorem path_qNE : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.unary r3) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
end P43
namespace P51
theorem path_qNE : Walk [target] [t1, t2] := by
  refine Walk.step (b := [t1, t2]) (.binary r2) ?_
  refine Walk.step (b := [t1, t2]) (.reject _) ?_
  refine Walk.step (b := [t1, t2]) (.reject _) ?_
  refine Walk.step (b := [t1, t2]) (.reject _) ?_
  refine Walk.step (b := [t1, t2]) (.reject _) ?_
  exact .done _
end P51
namespace P19
theorem path_qNE : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P19
namespace P28
theorem path_qNE : Walk [target] [t4] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.unary r1) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P28
namespace P78
theorem path_qNE : Walk [target] [t2] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.unary r1) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P78
namespace P21
theorem path_qNE : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.unary r3) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P21
namespace P15
theorem path_qXE : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
theorem blocked_qXE : ¬ Walk [target] [] := noFalse refuted
end P15
namespace P23
theorem path_qNE : Walk [target] [t4, t1] := by
  refine Walk.step (b := [t4, t1]) (.binary r3) ?_
  refine Walk.step (b := [t4, t1]) (.reject _) ?_
  refine Walk.step (b := [t4, t1]) (.reject _) ?_
  refine Walk.step (b := [t4, t1]) (.reject _) ?_
  refine Walk.step (b := [t4, t1]) (.reject _) ?_
  exact .done _
end P23
namespace P45
theorem path_qNE : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.unary r3) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P45
namespace P36
theorem path_qNE : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
end P36
namespace P42
theorem path_qNE : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P42
namespace P74
theorem path_qNE : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
theorem blocked_qNE : ¬ Walk [target] [] := noFalse refuted
end P74
namespace P63
theorem path_qXE : Walk [target] [t5] := by
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  exact .done _
theorem blocked_qXE : ¬ Walk [target] [] := noFalse refuted
end P63
namespace P00
theorem path_qNE : Walk [target] [t2] := by
  refine Walk.step (b := [t4, t2]) (.binary r3) ?_
  refine Walk.step (b := [t4, t2]) (.reject _) ?_
  refine Walk.step (b := [t4, t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.leaf r2) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P00
namespace P15
theorem path_qNE : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
theorem blocked_qNE : ¬ Walk [target] [] := noFalse refuted
end P15
namespace P35
theorem path_qNE : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P35
namespace P17
theorem path_qXE : Walk [target] [t5] := by
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  exact .done _
theorem blocked_qXE : ¬ Walk [target] [] := noFalse refuted
end P17
namespace P32
theorem path_qNE : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
theorem blocked_qNE : ¬ Walk [target] [] := noFalse refuted
end P32
namespace P66
theorem path_qXE : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
theorem blocked_qXE : ¬ Walk [target] [] := noFalse refuted
end P66
namespace P65
theorem path_qXE : Walk [target] [t2] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.unary r0) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
theorem blocked_qXE : ¬ Walk [target] [] := noFalse refuted
end P65
namespace P32
theorem path_qXE : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
theorem blocked_qXE : ¬ Walk [target] [] := noFalse refuted
end P32
namespace P17
theorem path_qNE : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.unary r3) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
theorem blocked_qNE : ¬ Walk [target] [] := noFalse refuted
end P17
namespace P41
theorem path_qXE : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
theorem blocked_qXE : ¬ Walk [target] [] := noFalse refuted
end P41
namespace P67
theorem path_qNE : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P67
namespace P55
theorem path_qNE : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P55
namespace P13
theorem path_qNE : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P13
namespace P05
theorem path_qNE : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P05
namespace P74
theorem path_qXE : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
theorem blocked_qXE : ¬ Walk [target] [] := noFalse refuted
end P74
namespace P48
theorem path_qNE : Walk [target] [t4] := by
  refine Walk.step (b := [t2]) (.unary r3) ?_
  refine Walk.step (b := [t4]) (.unary r2) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P48
namespace P57
theorem path_qXE : Walk [target] [t5] := by
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  exact .done _
theorem blocked_qXE : ¬ Walk [target] [] := noFalse refuted
end P57
namespace P38
theorem path_qNE : Walk [target] [t4, t1] := by
  refine Walk.step (b := [t4, t1]) (.binary r2) ?_
  refine Walk.step (b := [t4, t1]) (.reject _) ?_
  refine Walk.step (b := [t4, t1]) (.reject _) ?_
  refine Walk.step (b := [t4, t1]) (.reject _) ?_
  refine Walk.step (b := [t4, t1]) (.reject _) ?_
  exact .done _
end P38
namespace P04
theorem path_qNE : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P04
namespace P59
theorem path_qNE : Walk [target] [t1] := by
  refine Walk.step (b := [t2, t1]) (.binary r2) ?_
  refine Walk.step (b := [t2, t1]) (.reject _) ?_
  refine Walk.step (b := [t2, t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.leaf r3) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
end P59
namespace P54
theorem path_qNE : Walk [target] [t3] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.unary r1) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P54
namespace P03
theorem path_qNE : Walk [target] [t1] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.unary r2) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
end P03
namespace P68
theorem path_qNE : Walk [target] [t3] := by
  refine Walk.step (b := [t2]) (.unary r2) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.unary r3) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P68
namespace P41
theorem path_qNE : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
theorem blocked_qNE : ¬ Walk [target] [] := noFalse refuted
end P41
namespace P12
theorem path_qNE : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.unary r3) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P12
namespace P60
theorem path_qNE : Walk [target] [t2] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.unary r1) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P60
namespace P84
theorem path_qXE : Walk [target] [t5] := by
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  exact .done _
theorem blocked_qXE : ¬ Walk [target] [] := noFalse refuted
end P84
namespace P77
theorem path_qNE : Walk [target] [t1, t4] := by
  refine Walk.step (b := [t1, t4]) (.binary r0) ?_
  refine Walk.step (b := [t1, t4]) (.reject _) ?_
  refine Walk.step (b := [t1, t4]) (.reject _) ?_
  refine Walk.step (b := [t1, t4]) (.reject _) ?_
  refine Walk.step (b := [t1, t4]) (.reject _) ?_
  exact .done _
end P77
namespace P58
theorem path_qNE : Walk [target] [t2] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.unary r2) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P58
namespace P57
theorem path_qNE : Walk [target] [t5] := by
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  exact .done _
theorem blocked_qNE : ¬ Walk [target] [] := noFalse refuted
end P57
namespace P46
theorem path_qNE : Walk [target] [t3, t4] := by
  refine Walk.step (b := [t3, t4]) (.binary r3) ?_
  refine Walk.step (b := [t3, t4]) (.reject _) ?_
  refine Walk.step (b := [t3, t4]) (.reject _) ?_
  refine Walk.step (b := [t3, t4]) (.reject _) ?_
  refine Walk.step (b := [t3, t4]) (.reject _) ?_
  exact .done _
end P46
namespace P11
theorem path_qNE : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P11
namespace P25
theorem path_qNE : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
theorem blocked_qNE : ¬ Walk [target] [] := noFalse refuted
end P25
namespace P87
theorem path_qXE : Walk [target] [t2] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.unary r0) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
theorem blocked_qXE : ¬ Walk [target] [] := noFalse refuted
end P87
namespace P50
theorem path_qNE : Walk [target] [t5] := by
  refine Walk.step (b := [t5]) (.unary r0) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  exact .done _
theorem blocked_qNE : ¬ Walk [target] [] := noFalse refuted
end P50
namespace P75
theorem path_qNE : Walk [target] [t4, t2] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t4, t2]) (.binary r1) ?_
  refine Walk.step (b := [t4, t2]) (.reject _) ?_
  refine Walk.step (b := [t4, t2]) (.reject _) ?_
  exact .done _
end P75
namespace P27
theorem path_qNE : Walk [target] [t3] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.unary r1) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P27
namespace P61
theorem path_qXE : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
theorem blocked_qXE : ¬ Walk [target] [] := noFalse refuted
end P61
namespace P87
theorem path_qNE : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.unary r0) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
theorem blocked_qNE : ¬ Walk [target] [] := noFalse refuted
end P87
namespace P31
theorem path_qNE : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P31
namespace P39
theorem path_qNE : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P39
namespace P50
theorem path_qXE : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
theorem blocked_qXE : ¬ Walk [target] [] := noFalse refuted
end P50
namespace P08
theorem path_qNE : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P08
namespace P53
theorem path_qNE : Walk [target] [t5] := by
  refine Walk.step (b := [t5]) (.unary r3) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  exact .done _
theorem blocked_qNE : ¬ Walk [target] [] := noFalse refuted
end P53
namespace P24
theorem path_qNE : Walk [target] [t2, t1] := by
  refine Walk.step (b := [t2, t1]) (.binary r3) ?_
  refine Walk.step (b := [t2, t1]) (.reject _) ?_
  refine Walk.step (b := [t2, t1]) (.reject _) ?_
  refine Walk.step (b := [t2, t1]) (.reject _) ?_
  refine Walk.step (b := [t2, t1]) (.reject _) ?_
  exact .done _
end P24
namespace P80
theorem path_qNE : Walk [target] [t5] := by
  refine Walk.step (b := [t5]) (.unary r0) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  exact .done _
theorem blocked_qNE : ¬ Walk [target] [] := noFalse refuted
end P80
namespace P66
theorem path_qNE : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
theorem blocked_qNE : ¬ Walk [target] [] := noFalse refuted
end P66
namespace P76
theorem path_qNE : Walk [target] [t2] := by
  refine Walk.step (b := [t4, t2]) (.binary r0) ?_
  refine Walk.step (b := [t4, t2]) (.reject _) ?_
  refine Walk.step (b := [t4, t2]) (.reject _) ?_
  refine Walk.step (b := [t4, t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.leaf r2) ?_
  exact .done _
end P76
namespace P65
theorem path_qNE : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
theorem blocked_qNE : ¬ Walk [target] [] := noFalse refuted
end P65
namespace P47
theorem path_qNE : Walk [target] [t4] := by
  refine Walk.step (b := [t2, t4]) (.binary r0) ?_
  refine Walk.step (b := [t2, t4]) (.reject _) ?_
  refine Walk.step (b := [t2, t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.leaf r1) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P47
namespace P69
theorem path_qXE : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
theorem blocked_qXE : ¬ Walk [target] [] := noFalse refuted
end P69
namespace P52
theorem path_qNE : Walk [target] [t2] := by
  refine Walk.step (b := [t3]) (.unary r0) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.unary r2) ?_
  exact .done _
end P52
namespace P71
theorem path_qNE : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
end P71
namespace P73
theorem path_qNE : Walk [target] [t3] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.unary r2) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
theorem blocked_qNE : ¬ Walk [target] [] := noFalse refuted
end P73
namespace P14
theorem path_qNE : Walk [target] [t2, t1] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t2, t1]) (.binary r1) ?_
  refine Walk.step (b := [t2, t1]) (.reject _) ?_
  exact .done _
end P14
namespace P82
theorem path_qNE : Walk [target] [] := by
  refine Walk.step (b := []) (.leaf r3) ?_
  exact .done _
theorem replay_qNE : target := closed path_qNE
end P82
namespace P34
theorem path_qNE : Walk [target] [t1] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.unary r2) ?_
  exact .done _
end P34
namespace P07
theorem path_qNE : Walk [target] [] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := []) (.leaf r3) ?_
  exact .done _
theorem replay_qNE : target := closed path_qNE
end P07
namespace P40
theorem path_mXR : Walk [target] [t2] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.unary r1) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
theorem blocked_mXR : ¬ Walk [target] [] := noFalse refuted
end P40
namespace P40
theorem path_mXT : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
theorem blocked_mXT : ¬ Walk [target] [] := noFalse refuted
end P40
namespace P18
theorem path_mNR : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
end P18
namespace P18
theorem path_mNT : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
end P18
namespace P16
theorem path_mNR : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.unary r0) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P16
namespace P16
theorem path_mNT : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.unary r0) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P16
namespace P06
theorem path_mNR : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.unary r0) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P06
namespace P06
theorem path_mNT : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.unary r0) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P06
namespace P62
theorem path_mXR : Walk [target] [t5] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.unary r3) ?_
  exact .done _
theorem blocked_mXR : ¬ Walk [target] [] := noFalse refuted
end P62
namespace P62
theorem path_mXT : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
theorem blocked_mXT : ¬ Walk [target] [] := noFalse refuted
end P62
namespace P83
theorem path_mNR : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P83
namespace P83
theorem path_mNT : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P83
namespace P09
theorem path_mNR : Walk [target] [t4, t3] := by
  refine Walk.step (b := [t4, t3]) (.binary r1) ?_
  refine Walk.step (b := [t4, t3]) (.reject _) ?_
  refine Walk.step (b := [t4, t3]) (.reject _) ?_
  refine Walk.step (b := [t4, t3]) (.reject _) ?_
  refine Walk.step (b := [t4, t3]) (.reject _) ?_
  exact .done _
end P09
namespace P09
theorem path_mNT : Walk [target] [t4, t3] := by
  refine Walk.step (b := [t4, t3]) (.binary r1) ?_
  refine Walk.step (b := [t4, t3]) (.reject _) ?_
  refine Walk.step (b := [t4, t3]) (.reject _) ?_
  refine Walk.step (b := [t4, t3]) (.reject _) ?_
  refine Walk.step (b := [t4, t3]) (.reject _) ?_
  exact .done _
end P09
namespace P30
theorem path_mNR : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
end P30
namespace P30
theorem path_mNT : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
end P30
namespace P40
theorem path_mNR : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
theorem blocked_mNR : ¬ Walk [target] [] := noFalse refuted
end P40
namespace P40
theorem path_mNT : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
theorem blocked_mNT : ¬ Walk [target] [] := noFalse refuted
end P40
namespace P49
theorem path_mNR : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P49
namespace P49
theorem path_mNT : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P49
namespace P56
theorem path_mNR : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
end P56
namespace P56
theorem path_mNT : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
end P56
namespace P73
theorem path_mXR : Walk [target] [t3] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.unary r2) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
theorem blocked_mXR : ¬ Walk [target] [] := noFalse refuted
end P73
namespace P73
theorem path_mXT : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
theorem blocked_mXT : ¬ Walk [target] [] := noFalse refuted
end P73
namespace P25
theorem path_mXR : Walk [target] [t4] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.unary r0) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
theorem blocked_mXR : ¬ Walk [target] [] := noFalse refuted
end P25
namespace P25
theorem path_mXT : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
theorem blocked_mXT : ¬ Walk [target] [] := noFalse refuted
end P25
namespace P63
theorem path_mNR : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.unary r0) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
theorem blocked_mNR : ¬ Walk [target] [] := noFalse refuted
end P63
namespace P63
theorem path_mNT : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.unary r0) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
theorem blocked_mNT : ¬ Walk [target] [] := noFalse refuted
end P63
namespace P33
theorem path_mNR : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
end P33
namespace P33
theorem path_mNT : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
end P33
namespace P44
theorem path_mNR : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.unary r0) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P44
namespace P44
theorem path_mNT : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.unary r0) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P44
namespace P22
theorem path_mNR : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P22
namespace P22
theorem path_mNT : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P22
namespace P61
theorem path_mNR : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
theorem blocked_mNR : ¬ Walk [target] [] := noFalse refuted
end P61
namespace P61
theorem path_mNT : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
theorem blocked_mNT : ¬ Walk [target] [] := noFalse refuted
end P61
namespace P62
theorem path_mNR : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
theorem blocked_mNR : ¬ Walk [target] [] := noFalse refuted
end P62
namespace P62
theorem path_mNT : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
theorem blocked_mNT : ¬ Walk [target] [] := noFalse refuted
end P62
namespace P84
theorem path_mNR : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.unary r0) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
theorem blocked_mNR : ¬ Walk [target] [] := noFalse refuted
end P84
namespace P84
theorem path_mNT : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.unary r0) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
theorem blocked_mNT : ¬ Walk [target] [] := noFalse refuted
end P84
namespace P81
theorem path_mNR : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P81
namespace P81
theorem path_mNT : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P81
namespace P10
theorem path_mNR : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P10
namespace P10
theorem path_mNT : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P10
namespace P20
theorem path_mNR : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P20
namespace P20
theorem path_mNT : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P20
namespace P53
theorem path_mXR : Walk [target] [t5] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.unary r3) ?_
  exact .done _
theorem blocked_mXR : ¬ Walk [target] [] := noFalse refuted
end P53
namespace P53
theorem path_mXT : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
theorem blocked_mXT : ¬ Walk [target] [] := noFalse refuted
end P53
namespace P26
theorem path_mNR : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P26
namespace P26
theorem path_mNT : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P26
namespace P79
theorem path_mNR : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P79
namespace P79
theorem path_mNT : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P79
namespace P86
theorem path_mNR : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P86
namespace P86
theorem path_mNT : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P86
namespace P64
theorem path_mNR : Walk [target] [t3] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.unary r1) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P64
namespace P64
theorem path_mNT : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P64
namespace P72
theorem path_mNR : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P72
namespace P72
theorem path_mNT : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P72
namespace P02
theorem path_mNR : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P02
namespace P02
theorem path_mNT : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P02
namespace P80
theorem path_mXR : Walk [target] [t5] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.unary r0) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  exact .done _
theorem blocked_mXR : ¬ Walk [target] [] := noFalse refuted
end P80
namespace P80
theorem path_mXT : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
theorem blocked_mXT : ¬ Walk [target] [] := noFalse refuted
end P80
namespace P69
theorem path_mNR : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
theorem blocked_mNR : ¬ Walk [target] [] := noFalse refuted
end P69
namespace P69
theorem path_mNT : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
theorem blocked_mNT : ¬ Walk [target] [] := noFalse refuted
end P69
namespace P70
theorem path_mNR : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P70
namespace P70
theorem path_mNT : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P70
namespace P85
theorem path_mNR : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P85
namespace P85
theorem path_mNT : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P85
namespace P01
theorem path_mNR : Walk [target] [t2, t3] := by
  refine Walk.step (b := [t2, t3]) (.binary r0) ?_
  refine Walk.step (b := [t2, t3]) (.reject _) ?_
  refine Walk.step (b := [t2, t3]) (.reject _) ?_
  refine Walk.step (b := [t2, t3]) (.reject _) ?_
  refine Walk.step (b := [t2, t3]) (.reject _) ?_
  exact .done _
end P01
namespace P01
theorem path_mNT : Walk [target] [t2, t3] := by
  refine Walk.step (b := [t2, t3]) (.binary r0) ?_
  refine Walk.step (b := [t2, t3]) (.reject _) ?_
  refine Walk.step (b := [t2, t3]) (.reject _) ?_
  refine Walk.step (b := [t2, t3]) (.reject _) ?_
  refine Walk.step (b := [t2, t3]) (.reject _) ?_
  exact .done _
end P01
namespace P37
theorem path_mNR : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P37
namespace P37
theorem path_mNT : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P37
namespace P29
theorem path_mNR : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P29
namespace P29
theorem path_mNT : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P29
namespace P43
theorem path_mNR : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P43
namespace P43
theorem path_mNT : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P43
namespace P51
theorem path_mNR : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P51
namespace P51
theorem path_mNT : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P51
namespace P19
theorem path_mNR : Walk [target] [] := by
  refine Walk.step (b := []) (.leaf r0) ?_
  exact .done _
theorem replay_mNR : target := closed path_mNR
end P19
namespace P19
theorem path_mNT : Walk [target] [] := by
  refine Walk.step (b := []) (.leaf r0) ?_
  exact .done _
theorem replay_mNT : target := closed path_mNT
end P19
namespace P28
theorem path_mNR : Walk [target] [t3] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.unary r1) ?_
  refine Walk.step (b := [t3]) (.unary r0) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P28
namespace P28
theorem path_mNT : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
end P28
namespace P78
theorem path_mNR : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
end P78
namespace P78
theorem path_mNT : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
end P78
namespace P21
theorem path_mNR : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P21
namespace P21
theorem path_mNT : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P21
namespace P15
theorem path_mXR : Walk [target] [t3] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.unary r1) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
theorem blocked_mXR : ¬ Walk [target] [] := noFalse refuted
end P15
namespace P15
theorem path_mXT : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
theorem blocked_mXT : ¬ Walk [target] [] := noFalse refuted
end P15
namespace P23
theorem path_mNR : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P23
namespace P23
theorem path_mNT : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P23
namespace P45
theorem path_mNR : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
end P45
namespace P45
theorem path_mNT : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
end P45
namespace P36
theorem path_mNR : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.unary r0) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P36
namespace P36
theorem path_mNT : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.unary r0) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P36
namespace P42
theorem path_mNR : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P42
namespace P42
theorem path_mNT : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P42
namespace P74
theorem path_mNR : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
theorem blocked_mNR : ¬ Walk [target] [] := noFalse refuted
end P74
namespace P74
theorem path_mNT : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
theorem blocked_mNT : ¬ Walk [target] [] := noFalse refuted
end P74
namespace P63
theorem path_mXR : Walk [target] [t3] := by
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.unary r0) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
theorem blocked_mXR : ¬ Walk [target] [] := noFalse refuted
end P63
namespace P63
theorem path_mXT : Walk [target] [t5] := by
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  exact .done _
theorem blocked_mXT : ¬ Walk [target] [] := noFalse refuted
end P63
namespace P00
theorem path_mNR : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
end P00
namespace P00
theorem path_mNT : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
end P00
namespace P15
theorem path_mNR : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
theorem blocked_mNR : ¬ Walk [target] [] := noFalse refuted
end P15
namespace P15
theorem path_mNT : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
theorem blocked_mNT : ¬ Walk [target] [] := noFalse refuted
end P15
namespace P35
theorem path_mNR : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P35
namespace P35
theorem path_mNT : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P35
namespace P17
theorem path_mXR : Walk [target] [t3] := by
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.unary r3) ?_
  exact .done _
theorem blocked_mXR : ¬ Walk [target] [] := noFalse refuted
end P17
namespace P17
theorem path_mXT : Walk [target] [t5] := by
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  exact .done _
theorem blocked_mXT : ¬ Walk [target] [] := noFalse refuted
end P17
namespace P32
theorem path_mNR : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
theorem blocked_mNR : ¬ Walk [target] [] := noFalse refuted
end P32
namespace P32
theorem path_mNT : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
theorem blocked_mNT : ¬ Walk [target] [] := noFalse refuted
end P32
namespace P66
theorem path_mXR : Walk [target] [t4] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.unary r2) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
theorem blocked_mXR : ¬ Walk [target] [] := noFalse refuted
end P66
namespace P66
theorem path_mXT : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
theorem blocked_mXT : ¬ Walk [target] [] := noFalse refuted
end P66
namespace P65
theorem path_mXR : Walk [target] [t2] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.unary r0) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
theorem blocked_mXR : ¬ Walk [target] [] := noFalse refuted
end P65
namespace P65
theorem path_mXT : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
theorem blocked_mXT : ¬ Walk [target] [] := noFalse refuted
end P65
namespace P32
theorem path_mXR : Walk [target] [t5] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.unary r2) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  exact .done _
theorem blocked_mXR : ¬ Walk [target] [] := noFalse refuted
end P32
namespace P32
theorem path_mXT : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
theorem blocked_mXT : ¬ Walk [target] [] := noFalse refuted
end P32
namespace P17
theorem path_mNR : Walk [target] [t5] := by
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  exact .done _
theorem blocked_mNR : ¬ Walk [target] [] := noFalse refuted
end P17
namespace P17
theorem path_mNT : Walk [target] [t5] := by
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  exact .done _
theorem blocked_mNT : ¬ Walk [target] [] := noFalse refuted
end P17
namespace P41
theorem path_mXR : Walk [target] [t5] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.unary r2) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  exact .done _
theorem blocked_mXR : ¬ Walk [target] [] := noFalse refuted
end P41
namespace P41
theorem path_mXT : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
theorem blocked_mXT : ¬ Walk [target] [] := noFalse refuted
end P41
namespace P67
theorem path_mNR : Walk [target] [t1, t4] := by
  refine Walk.step (b := [t1, t4]) (.binary r0) ?_
  refine Walk.step (b := [t1, t4]) (.reject _) ?_
  refine Walk.step (b := [t1, t4]) (.reject _) ?_
  refine Walk.step (b := [t1, t4]) (.reject _) ?_
  refine Walk.step (b := [t1, t4]) (.reject _) ?_
  exact .done _
end P67
namespace P67
theorem path_mNT : Walk [target] [t1, t4] := by
  refine Walk.step (b := [t1, t4]) (.binary r0) ?_
  refine Walk.step (b := [t1, t4]) (.reject _) ?_
  refine Walk.step (b := [t1, t4]) (.reject _) ?_
  refine Walk.step (b := [t1, t4]) (.reject _) ?_
  refine Walk.step (b := [t1, t4]) (.reject _) ?_
  exact .done _
end P67
namespace P55
theorem path_mNR : Walk [target] [t2] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.unary r2) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P55
namespace P55
theorem path_mNT : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P55
namespace P13
theorem path_mNR : Walk [target] [] := by
  refine Walk.step (b := []) (.leaf r0) ?_
  exact .done _
theorem replay_mNR : target := closed path_mNR
end P13
namespace P13
theorem path_mNT : Walk [target] [] := by
  refine Walk.step (b := []) (.leaf r0) ?_
  exact .done _
theorem replay_mNT : target := closed path_mNT
end P13
namespace P05
theorem path_mNR : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P05
namespace P05
theorem path_mNT : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P05
namespace P74
theorem path_mXR : Walk [target] [t1] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.unary r2) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
theorem blocked_mXR : ¬ Walk [target] [] := noFalse refuted
end P74
namespace P74
theorem path_mXT : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
theorem blocked_mXT : ¬ Walk [target] [] := noFalse refuted
end P74
namespace P48
theorem path_mNR : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P48
namespace P48
theorem path_mNT : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P48
namespace P57
theorem path_mXR : Walk [target] [t4] := by
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.unary r3) ?_
  exact .done _
theorem blocked_mXR : ¬ Walk [target] [] := noFalse refuted
end P57
namespace P57
theorem path_mXT : Walk [target] [t5] := by
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  exact .done _
theorem blocked_mXT : ¬ Walk [target] [] := noFalse refuted
end P57
namespace P38
theorem path_mNR : Walk [target] [t4, t1] := by
  refine Walk.step (b := [t4, t1]) (.binary r2) ?_
  refine Walk.step (b := [t4, t1]) (.reject _) ?_
  refine Walk.step (b := [t4, t1]) (.reject _) ?_
  refine Walk.step (b := [t4, t1]) (.reject _) ?_
  refine Walk.step (b := [t4, t1]) (.reject _) ?_
  exact .done _
end P38
namespace P38
theorem path_mNT : Walk [target] [t4, t1] := by
  refine Walk.step (b := [t4, t1]) (.binary r2) ?_
  refine Walk.step (b := [t4, t1]) (.reject _) ?_
  refine Walk.step (b := [t4, t1]) (.reject _) ?_
  refine Walk.step (b := [t4, t1]) (.reject _) ?_
  refine Walk.step (b := [t4, t1]) (.reject _) ?_
  exact .done _
end P38
namespace P04
theorem path_mNR : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P04
namespace P04
theorem path_mNT : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P04
namespace P59
theorem path_mNR : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P59
namespace P59
theorem path_mNT : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P59
namespace P54
theorem path_mNR : Walk [target] [t4] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.unary r1) ?_
  refine Walk.step (b := [t4]) (.unary r0) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P54
namespace P54
theorem path_mNT : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
end P54
namespace P03
theorem path_mNR : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P03
namespace P03
theorem path_mNT : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P03
namespace P68
theorem path_mNR : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P68
namespace P68
theorem path_mNT : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P68
namespace P41
theorem path_mNR : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
theorem blocked_mNR : ¬ Walk [target] [] := noFalse refuted
end P41
namespace P41
theorem path_mNT : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
theorem blocked_mNT : ¬ Walk [target] [] := noFalse refuted
end P41
namespace P12
theorem path_mNR : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P12
namespace P12
theorem path_mNT : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P12
namespace P60
theorem path_mNR : Walk [target] [t4] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.unary r1) ?_
  refine Walk.step (b := [t4]) (.unary r0) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P60
namespace P60
theorem path_mNT : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P60
namespace P84
theorem path_mXR : Walk [target] [t5] := by
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  exact .done _
theorem blocked_mXR : ¬ Walk [target] [] := noFalse refuted
end P84
namespace P84
theorem path_mXT : Walk [target] [t5] := by
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  exact .done _
theorem blocked_mXT : ¬ Walk [target] [] := noFalse refuted
end P84
namespace P77
theorem path_mNR : Walk [target] [t1, t4] := by
  refine Walk.step (b := [t1, t4]) (.binary r0) ?_
  refine Walk.step (b := [t1, t4]) (.reject _) ?_
  refine Walk.step (b := [t1, t4]) (.reject _) ?_
  refine Walk.step (b := [t1, t4]) (.reject _) ?_
  refine Walk.step (b := [t1, t4]) (.reject _) ?_
  exact .done _
end P77
namespace P77
theorem path_mNT : Walk [target] [t1, t4] := by
  refine Walk.step (b := [t1, t4]) (.binary r0) ?_
  refine Walk.step (b := [t1, t4]) (.reject _) ?_
  refine Walk.step (b := [t1, t4]) (.reject _) ?_
  refine Walk.step (b := [t1, t4]) (.reject _) ?_
  refine Walk.step (b := [t1, t4]) (.reject _) ?_
  exact .done _
end P77
namespace P58
theorem path_mNR : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
end P58
namespace P58
theorem path_mNT : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
end P58
namespace P57
theorem path_mNR : Walk [target] [t5] := by
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  exact .done _
theorem blocked_mNR : ¬ Walk [target] [] := noFalse refuted
end P57
namespace P57
theorem path_mNT : Walk [target] [t5] := by
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  exact .done _
theorem blocked_mNT : ¬ Walk [target] [] := noFalse refuted
end P57
namespace P46
theorem path_mNR : Walk [target] [t3, t4] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t3, t4]) (.binary r3) ?_
  exact .done _
end P46
namespace P46
theorem path_mNT : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
end P46
namespace P11
theorem path_mNR : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P11
namespace P11
theorem path_mNT : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P11
namespace P25
theorem path_mNR : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.unary r0) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
theorem blocked_mNR : ¬ Walk [target] [] := noFalse refuted
end P25
namespace P25
theorem path_mNT : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.unary r0) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
theorem blocked_mNT : ¬ Walk [target] [] := noFalse refuted
end P25
namespace P87
theorem path_mXR : Walk [target] [t2] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.unary r0) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
theorem blocked_mXR : ¬ Walk [target] [] := noFalse refuted
end P87
namespace P87
theorem path_mXT : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
theorem blocked_mXT : ¬ Walk [target] [] := noFalse refuted
end P87
namespace P50
theorem path_mNR : Walk [target] [t5] := by
  refine Walk.step (b := [t5]) (.unary r0) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  exact .done _
theorem blocked_mNR : ¬ Walk [target] [] := noFalse refuted
end P50
namespace P50
theorem path_mNT : Walk [target] [t5] := by
  refine Walk.step (b := [t5]) (.unary r0) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  exact .done _
theorem blocked_mNT : ¬ Walk [target] [] := noFalse refuted
end P50
namespace P75
theorem path_mNR : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
end P75
namespace P75
theorem path_mNT : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
end P75
namespace P27
theorem path_mNR : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P27
namespace P27
theorem path_mNT : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P27
namespace P61
theorem path_mXR : Walk [target] [t3] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.unary r2) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
theorem blocked_mXR : ¬ Walk [target] [] := noFalse refuted
end P61
namespace P61
theorem path_mXT : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
theorem blocked_mXT : ¬ Walk [target] [] := noFalse refuted
end P61
namespace P87
theorem path_mNR : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.unary r0) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
theorem blocked_mNR : ¬ Walk [target] [] := noFalse refuted
end P87
namespace P87
theorem path_mNT : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.unary r0) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
theorem blocked_mNT : ¬ Walk [target] [] := noFalse refuted
end P87
namespace P31
theorem path_mNR : Walk [target] [t2] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.unary r3) ?_
  exact .done _
end P31
namespace P31
theorem path_mNT : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P31
namespace P39
theorem path_mNR : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P39
namespace P39
theorem path_mNT : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P39
namespace P50
theorem path_mXR : Walk [target] [t5] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.unary r0) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  exact .done _
theorem blocked_mXR : ¬ Walk [target] [] := noFalse refuted
end P50
namespace P50
theorem path_mXT : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
theorem blocked_mXT : ¬ Walk [target] [] := noFalse refuted
end P50
namespace P08
theorem path_mNR : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P08
namespace P08
theorem path_mNT : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P08
namespace P53
theorem path_mNR : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
theorem blocked_mNR : ¬ Walk [target] [] := noFalse refuted
end P53
namespace P53
theorem path_mNT : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
theorem blocked_mNT : ¬ Walk [target] [] := noFalse refuted
end P53
namespace P24
theorem path_mNR : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P24
namespace P24
theorem path_mNT : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P24
namespace P80
theorem path_mNR : Walk [target] [t5] := by
  refine Walk.step (b := [t5]) (.unary r0) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  exact .done _
theorem blocked_mNR : ¬ Walk [target] [] := noFalse refuted
end P80
namespace P80
theorem path_mNT : Walk [target] [t5] := by
  refine Walk.step (b := [t5]) (.unary r0) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  exact .done _
theorem blocked_mNT : ¬ Walk [target] [] := noFalse refuted
end P80
namespace P66
theorem path_mNR : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
theorem blocked_mNR : ¬ Walk [target] [] := noFalse refuted
end P66
namespace P66
theorem path_mNT : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
theorem blocked_mNT : ¬ Walk [target] [] := noFalse refuted
end P66
namespace P76
theorem path_mNR : Walk [target] [t4, t2] := by
  refine Walk.step (b := [t4, t2]) (.binary r0) ?_
  refine Walk.step (b := [t4, t2]) (.reject _) ?_
  refine Walk.step (b := [t4, t2]) (.reject _) ?_
  refine Walk.step (b := [t4, t2]) (.reject _) ?_
  refine Walk.step (b := [t4, t2]) (.reject _) ?_
  exact .done _
end P76
namespace P76
theorem path_mNT : Walk [target] [t4, t2] := by
  refine Walk.step (b := [t4, t2]) (.binary r0) ?_
  refine Walk.step (b := [t4, t2]) (.reject _) ?_
  refine Walk.step (b := [t4, t2]) (.reject _) ?_
  refine Walk.step (b := [t4, t2]) (.reject _) ?_
  refine Walk.step (b := [t4, t2]) (.reject _) ?_
  exact .done _
end P76
namespace P65
theorem path_mNR : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.unary r0) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
theorem blocked_mNR : ¬ Walk [target] [] := noFalse refuted
end P65
namespace P65
theorem path_mNT : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.unary r0) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
theorem blocked_mNT : ¬ Walk [target] [] := noFalse refuted
end P65
namespace P47
theorem path_mNR : Walk [target] [t2, t4] := by
  refine Walk.step (b := [t2, t4]) (.binary r0) ?_
  refine Walk.step (b := [t2, t4]) (.reject _) ?_
  refine Walk.step (b := [t2, t4]) (.reject _) ?_
  refine Walk.step (b := [t2, t4]) (.reject _) ?_
  refine Walk.step (b := [t2, t4]) (.reject _) ?_
  exact .done _
end P47
namespace P47
theorem path_mNT : Walk [target] [t2, t4] := by
  refine Walk.step (b := [t2, t4]) (.binary r0) ?_
  refine Walk.step (b := [t2, t4]) (.reject _) ?_
  refine Walk.step (b := [t2, t4]) (.reject _) ?_
  refine Walk.step (b := [t2, t4]) (.reject _) ?_
  refine Walk.step (b := [t2, t4]) (.reject _) ?_
  exact .done _
end P47
namespace P69
theorem path_mXR : Walk [target] [t5] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.unary r3) ?_
  exact .done _
theorem blocked_mXR : ¬ Walk [target] [] := noFalse refuted
end P69
namespace P69
theorem path_mXT : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
theorem blocked_mXT : ¬ Walk [target] [] := noFalse refuted
end P69
namespace P52
theorem path_mNR : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.unary r0) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P52
namespace P52
theorem path_mNT : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.unary r0) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P52
namespace P71
theorem path_mNR : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.unary r0) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P71
namespace P71
theorem path_mNT : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.unary r0) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P71
namespace P73
theorem path_mNR : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
theorem blocked_mNR : ¬ Walk [target] [] := noFalse refuted
end P73
namespace P73
theorem path_mNT : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
theorem blocked_mNT : ¬ Walk [target] [] := noFalse refuted
end P73
namespace P14
theorem path_mNR : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P14
namespace P14
theorem path_mNT : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P14
namespace P82
theorem path_mNR : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P82
namespace P82
theorem path_mNT : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P82
namespace P34
theorem path_mNR : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P34
namespace P34
theorem path_mNT : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P34
namespace P07
theorem path_mNR : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P07
namespace P07
theorem path_mNT : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P07
namespace P40
theorem path_mXE : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
theorem blocked_mXE : ¬ Walk [target] [] := noFalse refuted
end P40
namespace P18
theorem path_mNE : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
end P18
namespace P16
theorem path_mNE : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.unary r0) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P16
namespace P06
theorem path_mNE : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.unary r0) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P06
namespace P62
theorem path_mXE : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
theorem blocked_mXE : ¬ Walk [target] [] := noFalse refuted
end P62
namespace P83
theorem path_mNE : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P83
namespace P09
theorem path_mNE : Walk [target] [t4, t3] := by
  refine Walk.step (b := [t4, t3]) (.binary r1) ?_
  refine Walk.step (b := [t4, t3]) (.reject _) ?_
  refine Walk.step (b := [t4, t3]) (.reject _) ?_
  refine Walk.step (b := [t4, t3]) (.reject _) ?_
  refine Walk.step (b := [t4, t3]) (.reject _) ?_
  exact .done _
end P09
namespace P30
theorem path_mNE : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
end P30
namespace P40
theorem path_mNE : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
theorem blocked_mNE : ¬ Walk [target] [] := noFalse refuted
end P40
namespace P49
theorem path_mNE : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P49
namespace P56
theorem path_mNE : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
end P56
namespace P73
theorem path_mXE : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
theorem blocked_mXE : ¬ Walk [target] [] := noFalse refuted
end P73
namespace P25
theorem path_mXE : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
theorem blocked_mXE : ¬ Walk [target] [] := noFalse refuted
end P25
namespace P63
theorem path_mNE : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.unary r0) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
theorem blocked_mNE : ¬ Walk [target] [] := noFalse refuted
end P63
namespace P33
theorem path_mNE : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
end P33
namespace P44
theorem path_mNE : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.unary r0) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P44
namespace P22
theorem path_mNE : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P22
namespace P61
theorem path_mNE : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
theorem blocked_mNE : ¬ Walk [target] [] := noFalse refuted
end P61
namespace P62
theorem path_mNE : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
theorem blocked_mNE : ¬ Walk [target] [] := noFalse refuted
end P62
namespace P84
theorem path_mNE : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.unary r0) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
theorem blocked_mNE : ¬ Walk [target] [] := noFalse refuted
end P84
namespace P81
theorem path_mNE : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P81
namespace P10
theorem path_mNE : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P10
namespace P20
theorem path_mNE : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P20
namespace P53
theorem path_mXE : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
theorem blocked_mXE : ¬ Walk [target] [] := noFalse refuted
end P53
namespace P26
theorem path_mNE : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P26
namespace P79
theorem path_mNE : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P79
namespace P86
theorem path_mNE : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P86
namespace P64
theorem path_mNE : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P64
namespace P72
theorem path_mNE : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P72
namespace P02
theorem path_mNE : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P02
namespace P80
theorem path_mXE : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
theorem blocked_mXE : ¬ Walk [target] [] := noFalse refuted
end P80
namespace P69
theorem path_mNE : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
theorem blocked_mNE : ¬ Walk [target] [] := noFalse refuted
end P69
namespace P70
theorem path_mNE : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P70
namespace P85
theorem path_mNE : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P85
namespace P01
theorem path_mNE : Walk [target] [t2, t3] := by
  refine Walk.step (b := [t2, t3]) (.binary r0) ?_
  refine Walk.step (b := [t2, t3]) (.reject _) ?_
  refine Walk.step (b := [t2, t3]) (.reject _) ?_
  refine Walk.step (b := [t2, t3]) (.reject _) ?_
  refine Walk.step (b := [t2, t3]) (.reject _) ?_
  exact .done _
end P01
namespace P37
theorem path_mNE : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P37
namespace P29
theorem path_mNE : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P29
namespace P43
theorem path_mNE : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P43
namespace P51
theorem path_mNE : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P51
namespace P19
theorem path_mNE : Walk [target] [] := by
  refine Walk.step (b := []) (.leaf r0) ?_
  exact .done _
theorem replay_mNE : target := closed path_mNE
end P19
namespace P28
theorem path_mNE : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
end P28
namespace P78
theorem path_mNE : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
end P78
namespace P21
theorem path_mNE : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P21
namespace P15
theorem path_mXE : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
theorem blocked_mXE : ¬ Walk [target] [] := noFalse refuted
end P15
namespace P23
theorem path_mNE : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P23
namespace P45
theorem path_mNE : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
end P45
namespace P36
theorem path_mNE : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.unary r0) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P36
namespace P42
theorem path_mNE : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P42
namespace P74
theorem path_mNE : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
theorem blocked_mNE : ¬ Walk [target] [] := noFalse refuted
end P74
namespace P63
theorem path_mXE : Walk [target] [t5] := by
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  exact .done _
theorem blocked_mXE : ¬ Walk [target] [] := noFalse refuted
end P63
namespace P00
theorem path_mNE : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
end P00
namespace P15
theorem path_mNE : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
theorem blocked_mNE : ¬ Walk [target] [] := noFalse refuted
end P15
namespace P35
theorem path_mNE : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P35
namespace P17
theorem path_mXE : Walk [target] [t5] := by
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  exact .done _
theorem blocked_mXE : ¬ Walk [target] [] := noFalse refuted
end P17
namespace P32
theorem path_mNE : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
theorem blocked_mNE : ¬ Walk [target] [] := noFalse refuted
end P32
namespace P66
theorem path_mXE : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
theorem blocked_mXE : ¬ Walk [target] [] := noFalse refuted
end P66
namespace P65
theorem path_mXE : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
theorem blocked_mXE : ¬ Walk [target] [] := noFalse refuted
end P65
namespace P32
theorem path_mXE : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
theorem blocked_mXE : ¬ Walk [target] [] := noFalse refuted
end P32
namespace P17
theorem path_mNE : Walk [target] [t5] := by
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  exact .done _
theorem blocked_mNE : ¬ Walk [target] [] := noFalse refuted
end P17
namespace P41
theorem path_mXE : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
theorem blocked_mXE : ¬ Walk [target] [] := noFalse refuted
end P41
namespace P67
theorem path_mNE : Walk [target] [t1, t4] := by
  refine Walk.step (b := [t1, t4]) (.binary r0) ?_
  refine Walk.step (b := [t1, t4]) (.reject _) ?_
  refine Walk.step (b := [t1, t4]) (.reject _) ?_
  refine Walk.step (b := [t1, t4]) (.reject _) ?_
  refine Walk.step (b := [t1, t4]) (.reject _) ?_
  exact .done _
end P67
namespace P55
theorem path_mNE : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P55
namespace P13
theorem path_mNE : Walk [target] [] := by
  refine Walk.step (b := []) (.leaf r0) ?_
  exact .done _
theorem replay_mNE : target := closed path_mNE
end P13
namespace P05
theorem path_mNE : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P05
namespace P74
theorem path_mXE : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
theorem blocked_mXE : ¬ Walk [target] [] := noFalse refuted
end P74
namespace P48
theorem path_mNE : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P48
namespace P57
theorem path_mXE : Walk [target] [t5] := by
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  exact .done _
theorem blocked_mXE : ¬ Walk [target] [] := noFalse refuted
end P57
namespace P38
theorem path_mNE : Walk [target] [t4, t1] := by
  refine Walk.step (b := [t4, t1]) (.binary r2) ?_
  refine Walk.step (b := [t4, t1]) (.reject _) ?_
  refine Walk.step (b := [t4, t1]) (.reject _) ?_
  refine Walk.step (b := [t4, t1]) (.reject _) ?_
  refine Walk.step (b := [t4, t1]) (.reject _) ?_
  exact .done _
end P38
namespace P04
theorem path_mNE : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P04
namespace P59
theorem path_mNE : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P59
namespace P54
theorem path_mNE : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
end P54
namespace P03
theorem path_mNE : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P03
namespace P68
theorem path_mNE : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P68
namespace P41
theorem path_mNE : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
theorem blocked_mNE : ¬ Walk [target] [] := noFalse refuted
end P41
namespace P12
theorem path_mNE : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P12
namespace P60
theorem path_mNE : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P60
namespace P84
theorem path_mXE : Walk [target] [t5] := by
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  exact .done _
theorem blocked_mXE : ¬ Walk [target] [] := noFalse refuted
end P84
namespace P77
theorem path_mNE : Walk [target] [t1, t4] := by
  refine Walk.step (b := [t1, t4]) (.binary r0) ?_
  refine Walk.step (b := [t1, t4]) (.reject _) ?_
  refine Walk.step (b := [t1, t4]) (.reject _) ?_
  refine Walk.step (b := [t1, t4]) (.reject _) ?_
  refine Walk.step (b := [t1, t4]) (.reject _) ?_
  exact .done _
end P77
namespace P58
theorem path_mNE : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
end P58
namespace P57
theorem path_mNE : Walk [target] [t5] := by
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  exact .done _
theorem blocked_mNE : ¬ Walk [target] [] := noFalse refuted
end P57
namespace P46
theorem path_mNE : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
end P46
namespace P11
theorem path_mNE : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P11
namespace P25
theorem path_mNE : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.unary r0) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
theorem blocked_mNE : ¬ Walk [target] [] := noFalse refuted
end P25
namespace P87
theorem path_mXE : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
theorem blocked_mXE : ¬ Walk [target] [] := noFalse refuted
end P87
namespace P50
theorem path_mNE : Walk [target] [t5] := by
  refine Walk.step (b := [t5]) (.unary r0) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  exact .done _
theorem blocked_mNE : ¬ Walk [target] [] := noFalse refuted
end P50
namespace P75
theorem path_mNE : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
end P75
namespace P27
theorem path_mNE : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P27
namespace P61
theorem path_mXE : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
theorem blocked_mXE : ¬ Walk [target] [] := noFalse refuted
end P61
namespace P87
theorem path_mNE : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.unary r0) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
theorem blocked_mNE : ¬ Walk [target] [] := noFalse refuted
end P87
namespace P31
theorem path_mNE : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P31
namespace P39
theorem path_mNE : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P39
namespace P50
theorem path_mXE : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
theorem blocked_mXE : ¬ Walk [target] [] := noFalse refuted
end P50
namespace P08
theorem path_mNE : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P08
namespace P53
theorem path_mNE : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
theorem blocked_mNE : ¬ Walk [target] [] := noFalse refuted
end P53
namespace P24
theorem path_mNE : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P24
namespace P80
theorem path_mNE : Walk [target] [t5] := by
  refine Walk.step (b := [t5]) (.unary r0) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  refine Walk.step (b := [t5]) (.reject _) ?_
  exact .done _
theorem blocked_mNE : ¬ Walk [target] [] := noFalse refuted
end P80
namespace P66
theorem path_mNE : Walk [target] [t1] := by
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  refine Walk.step (b := [t1]) (.reject _) ?_
  exact .done _
theorem blocked_mNE : ¬ Walk [target] [] := noFalse refuted
end P66
namespace P76
theorem path_mNE : Walk [target] [t4, t2] := by
  refine Walk.step (b := [t4, t2]) (.binary r0) ?_
  refine Walk.step (b := [t4, t2]) (.reject _) ?_
  refine Walk.step (b := [t4, t2]) (.reject _) ?_
  refine Walk.step (b := [t4, t2]) (.reject _) ?_
  refine Walk.step (b := [t4, t2]) (.reject _) ?_
  exact .done _
end P76
namespace P65
theorem path_mNE : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.unary r0) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
theorem blocked_mNE : ¬ Walk [target] [] := noFalse refuted
end P65
namespace P47
theorem path_mNE : Walk [target] [t2, t4] := by
  refine Walk.step (b := [t2, t4]) (.binary r0) ?_
  refine Walk.step (b := [t2, t4]) (.reject _) ?_
  refine Walk.step (b := [t2, t4]) (.reject _) ?_
  refine Walk.step (b := [t2, t4]) (.reject _) ?_
  refine Walk.step (b := [t2, t4]) (.reject _) ?_
  exact .done _
end P47
namespace P69
theorem path_mXE : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
theorem blocked_mXE : ¬ Walk [target] [] := noFalse refuted
end P69
namespace P52
theorem path_mNE : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.unary r0) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P52
namespace P71
theorem path_mNE : Walk [target] [t2] := by
  refine Walk.step (b := [t2]) (.unary r0) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  refine Walk.step (b := [t2]) (.reject _) ?_
  exact .done _
end P71
namespace P73
theorem path_mNE : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
theorem blocked_mNE : ¬ Walk [target] [] := noFalse refuted
end P73
namespace P14
theorem path_mNE : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P14
namespace P82
theorem path_mNE : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P82
namespace P34
theorem path_mNE : Walk [target] [t4] := by
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  refine Walk.step (b := [t4]) (.reject _) ?_
  exact .done _
end P34
namespace P07
theorem path_mNE : Walk [target] [t3] := by
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  refine Walk.step (b := [t3]) (.reject _) ?_
  exact .done _
end P07
namespace P02
theorem blindABCDA : target := (r1  (r2  (r0 )))
end P02
namespace P04
theorem blindABCDA : target := (r1  (r3 ) (r0 ))
end P04
namespace P09
theorem blindABCDA : target := (r1  (r2 ) (r3 ))
end P09
namespace P11
theorem blindABCDA : target := (r2  (r3  (r0 )))
end P11
namespace P20
theorem blindABCDA : target := (r2  (r3  (r0 )))
end P20
namespace P33
theorem blindABCDA : target := (r1  (r2 ) (r0 ))
end P33
namespace P35
theorem blindABCDA : target := (r2  (r3  (r0 )))
end P35
namespace P47
theorem blindABCDA : target := (r0  (r1 ) (r2 ))
end P47
namespace P52
theorem blindABCDA : target := (r0  (r2  (r3 )))
end P52
namespace P56
theorem blindABCDA : target := (r1  (r2 ) (r3 ))
end P56
namespace P59
theorem blindABCDA : target := (r2  (r3 ) (r0 ))
end P59
namespace P67
theorem blindABCDA : target := (r0  (r1 ) (r3 ))
end P67
namespace P71
theorem blindABCDA : target := (r0  (r1  (r2 )))
end P71
namespace P78
theorem blindABCDA : target := (r1  (r3  (r0 )))
end P78
