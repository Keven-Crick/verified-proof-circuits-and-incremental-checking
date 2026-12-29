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
