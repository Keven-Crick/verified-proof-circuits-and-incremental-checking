import Init
set_option linter.unusedVariables false
def Even (m : Nat) : Prop := ∃ k : Nat, m = k+k
def stride (a b : Nat) : Nat → Nat
  | 0 => b
  | n+1 => stride a b n + a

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
theorem q1 : ∀ n : Nat, stride 22 50 n = 50 + 22*n := (r0  (r3 ) (r2 ))
theorem q3 : ∀ n : Nat, stride 22 50 n = 50 + 22*n := (r0  (r3 ) (r2 ))
theorem q4 : ∀ n : Nat, stride 22 50 n = 50 + 22*n := (r0  (r3 ) (r2 ))
theorem q6 : ∀ n : Nat, stride 22 50 n = 50 + 22*n := (r0  (r3 ) (r2 ))
theorem q7 : ∀ n : Nat, stride 22 50 n = 50 + 22*n := (r0  (r3 ) (r2 ))
theorem q8 : ∀ n : Nat, stride 22 50 n = 50 + 22*n := (r0  (r3 ) (r2 ))
theorem m2 : ∀ n : Nat, stride 22 50 n = 50 + 22*n := (r0  (r3 ) (r2 ))
theorem m3 : ∀ n : Nat, stride 22 50 n = 50 + 22*n := (r0  (r3 ) (r2 ))
theorem m7 : ∀ n : Nat, stride 22 50 n = 50 + 22*n := (r0  (r3 ) (r2 ))
theorem m8 : ∀ n : Nat, stride 22 50 n = 50 + 22*n := (r0  (r3 ) (r2 ))
end P01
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
theorem q8 : ∀ (B : Nat → Type) (f : ∀ i, B i), (∃ y : B 897, f 897 = y) ∧ (∃ x : B 901, x = f 901) := (r1  (r2 ) (r3 ))
theorem q3 : ∀ (B : Nat → Type) (f : ∀ i, B i), (∃ y : B 897, f 897 = y) ∧ (∃ x : B 901, x = f 901) := (r1  (r2 ) (r3 ))
theorem m6 : ∀ (B : Nat → Type) (f : ∀ i, B i), (∃ y : B 897, f 897 = y) ∧ (∃ x : B 901, x = f 901) := (r1  (r2 ) (r3 ))
theorem m8 : ∀ (B : Nat → Type) (f : ∀ i, B i), (∃ y : B 897, f 897 = y) ∧ (∃ x : B 901, x = f 901) := (r1  (r2 ) (r3 ))
theorem m3 : ∀ (B : Nat → Type) (f : ∀ i, B i), (∃ y : B 897, f 897 = y) ∧ (∃ x : B 901, x = f 901) := (r1  (r2 ) (r3 ))
end P09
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
theorem q2 : ∀ (B : Nat → Type) (f : ∀ i, B i), (∃ y : B 811, f 811 = y) ∧ (∃ x : B 702, x = f 702) := (r0  (r1 ) (r2 ))
theorem q3 : ∀ (B : Nat → Type) (f : ∀ i, B i), (∃ y : B 811, f 811 = y) ∧ (∃ x : B 702, x = f 702) := (r0  (r1 ) (r2 ))
theorem q6 : ∀ (B : Nat → Type) (f : ∀ i, B i), (∃ y : B 811, f 811 = y) ∧ (∃ x : B 702, x = f 702) := (r0  (r1 ) (r2 ))
theorem q7 : ∀ (B : Nat → Type) (f : ∀ i, B i), (∃ y : B 811, f 811 = y) ∧ (∃ x : B 702, x = f 702) := (r0  (r1 ) (r2 ))
theorem q8 : ∀ (B : Nat → Type) (f : ∀ i, B i), (∃ y : B 811, f 811 = y) ∧ (∃ x : B 702, x = f 702) := (r0  (r1 ) (r2 ))
theorem m1 : ∀ (B : Nat → Type) (f : ∀ i, B i), (∃ y : B 811, f 811 = y) ∧ (∃ x : B 702, x = f 702) := (r0  (r1 ) (r2 ))
theorem m2 : ∀ (B : Nat → Type) (f : ∀ i, B i), (∃ y : B 811, f 811 = y) ∧ (∃ x : B 702, x = f 702) := (r0  (r1 ) (r2 ))
theorem m3 : ∀ (B : Nat → Type) (f : ∀ i, B i), (∃ y : B 811, f 811 = y) ∧ (∃ x : B 702, x = f 702) := (r0  (r1 ) (r2 ))
theorem m6 : ∀ (B : Nat → Type) (f : ∀ i, B i), (∃ y : B 811, f 811 = y) ∧ (∃ x : B 702, x = f 702) := (r0  (r1 ) (r2 ))
theorem m7 : ∀ (B : Nat → Type) (f : ∀ i, B i), (∃ y : B 811, f 811 = y) ∧ (∃ x : B 702, x = f 702) := (r0  (r1 ) (r2 ))
theorem m8 : ∀ (B : Nat → Type) (f : ∀ i, B i), (∃ y : B 811, f 811 = y) ∧ (∃ x : B 702, x = f 702) := (r0  (r1 ) (r2 ))
end P47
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
theorem q6 : ∀ n : Nat, stride 122 94 n = 94 + 122*n := (r1  (r2 ) (r3 ))
theorem q7 : ∀ n : Nat, stride 122 94 n = 94 + 122*n := (r1  (r2 ) (r3 ))
theorem q8 : ∀ n : Nat, stride 122 94 n = 94 + 122*n := (r1  (r2 ) (r3 ))
theorem q1 : ∀ n : Nat, stride 122 94 n = 94 + 122*n := (r1  (r2 ) (r3 ))
theorem q2 : ∀ n : Nat, stride 122 94 n = 94 + 122*n := (r1  (r2 ) (r3 ))
theorem q3 : ∀ n : Nat, stride 122 94 n = 94 + 122*n := (r1  (r2 ) (r3 ))
theorem m6 : ∀ n : Nat, stride 122 94 n = 94 + 122*n := (r1  (r2 ) (r3 ))
theorem m7 : ∀ n : Nat, stride 122 94 n = 94 + 122*n := (r1  (r2 ) (r3 ))
theorem m8 : ∀ n : Nat, stride 122 94 n = 94 + 122*n := (r1  (r2 ) (r3 ))
theorem m1 : ∀ n : Nat, stride 122 94 n = 94 + 122*n := (r1  (r2 ) (r3 ))
theorem m2 : ∀ n : Nat, stride 122 94 n = 94 + 122*n := (r1  (r2 ) (r3 ))
theorem m3 : ∀ n : Nat, stride 122 94 n = 94 + 122*n := (r1  (r2 ) (r3 ))
end P56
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
theorem q8 : ∀ (P : Nat → Prop), (P 224 ∧ P 377) → P 377 ∧ (P 224 ∨ P 728) := (r1  (r0 ) (r3 ))
theorem q3 : ∀ (P : Nat → Prop), (P 224 ∧ P 377) → P 377 ∧ (P 224 ∨ P 728) := (r1  (r0 ) (r3 ))
theorem m8 : ∀ (P : Nat → Prop), (P 224 ∧ P 377) → P 377 ∧ (P 224 ∨ P 728) := (r1  (r0 ) (r3 ))
theorem m3 : ∀ (P : Nat → Prop), (P 224 ∧ P 377) → P 377 ∧ (P 224 ∨ P 728) := (r1  (r0 ) (r3 ))
theorem m6 : ∀ (P : Nat → Prop), (P 224 ∧ P 377) → P 377 ∧ (P 224 ∨ P 728) := (r1  (r0 ) (r3 ))
end P83
#print axioms P01.q1
#print axioms P01.q3
#print axioms P01.q4
#print axioms P01.q6
#print axioms P01.q7
#print axioms P01.q8
#print axioms P01.m2
#print axioms P01.m3
#print axioms P01.m7
#print axioms P01.m8
#print axioms P09.q8
#print axioms P09.q3
#print axioms P09.m6
#print axioms P09.m8
#print axioms P09.m3
#print axioms P47.q2
#print axioms P47.q3
#print axioms P47.q6
#print axioms P47.q7
#print axioms P47.q8
#print axioms P47.m1
#print axioms P47.m2
#print axioms P47.m3
#print axioms P47.m6
#print axioms P47.m7
#print axioms P47.m8
#print axioms P56.q6
#print axioms P56.q7
#print axioms P56.q8
#print axioms P56.q1
#print axioms P56.q2
#print axioms P56.q3
#print axioms P56.m6
#print axioms P56.m7
#print axioms P56.m8
#print axioms P56.m1
#print axioms P56.m2
#print axioms P56.m3
#print axioms P83.q8
#print axioms P83.q3
#print axioms P83.m8
#print axioms P83.m3
#print axioms P83.m6
