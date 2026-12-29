import Init
namespace PW
structure Rule where
  goal : Nat
  pre : List Nat
structure State where
  stack : List Nat
  rules : List Rule
  history : List Nat

def applyRule (s : State) (r : Rule) (g : Nat) (gs : List Nat) (a : Nat) : Option State :=
  if g == r.goal && (r.pre ++ gs).length ≤ 4 then
    some {s with stack := r.pre ++ gs, history := a :: s.history}
  else none
def step (s : State) (a : Nat) : Option State :=
  match s.stack, s.rules[a]? with
  | g::gs, some r => applyRule s r g gs a
  | _, _ => none
def ValidStep (s : State) (a : Nat) := ∃ t, step s a = some t
def ok (s : State) (a : Nat) := (step s a).isSome
def transact (s : State) (a : Nat) := (step s a).getD s

def pick : List (Nat × Bool) → Option Nat
  | [] => none
  | (a,b)::xs => if b then some a else pick xs
def batchSelect (s : State) (xs : List Nat) := pick (xs.map fun a => (a,ok s a))
def masked (s : State) (xs : List Nat) := xs.filter (ok s)
def serial (s : State) : List Nat → Option Nat
  | [] => none
  | a::xs => if ok s a then some a else serial s xs
def execute (s : State) (xs : List Nat) :=
  match batchSelect s xs with
  | none => s
  | some a => transact s a

theorem equivalent (s : State) (xs : List Nat) :
    batchSelect s xs = serial s xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    unfold batchSelect at *
    simp only [List.map_cons,pick,serial,ih]

theorem masking (s : State) (xs : List Nat) :
    batchSelect s xs = (masked s xs).head? := by
  rw [equivalent]
  unfold masked
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases h : ok s a <;> simp [serial,List.filter,h,ih]

theorem sound (s : State) (xs : List Nat) (a : Nat)
    (h : batchSelect s xs = some a) : ValidStep s a := by
  rw [equivalent] at h
  induction xs with
  | nil => cases h
  | cons b xs ih =>
    cases e : ok s b with
    | false =>
      simp [serial,e] at h
      exact ih h
    | true =>
      simp [serial,e] at h
      subst a
      unfold ok at e
      cases z : step s b with
      | none => simp [z] at e
      | some t => exact ⟨t,z⟩

theorem rollback (s : State) (a : Nat) (h : step s a = none) :
    transact s a = s := by simp [transact,h]
theorem emptyRollback (s : State) (xs : List Nat) (h : batchSelect s xs = none) :
    execute s xs = s := by simp [execute,h]
theorem commit (s : State) (xs : List Nat) (a : Nat) (h : batchSelect s xs = some a) :
    step s a = some (execute s xs) := by
  obtain ⟨t,ht⟩ := sound s xs a h
  simp [execute,h,transact,ht]

theorem skip (s : State) (a : Nat) (xs : List Nat) (h : step s a = none) :
    batchSelect s (a::xs) = batchSelect s xs := by
  simp [equivalent,serial,ok,h]
theorem priority (s : State) (a : Nat) (xs : List Nat) (h : ValidStep s a) :
    batchSelect s (a::xs) = some a := by
  obtain ⟨t,ht⟩ := h
  simp [equivalent,serial,ok,ht]

def invariant (s : State) := s.stack.length ≤ 4
theorem bounded (s : State) (a : Nat) (t : State) (h : step s a = some t) :
    invariant t := by
  unfold step at h
  split at h
  · unfold applyRule at h
    split at h
    · rename_i e
      simp at e
      cases h
      simpa [invariant] using e.2
    · cases h
  · cases h
end PW
#print axioms PW.equivalent
#print axioms PW.masking
#print axioms PW.sound
#print axioms PW.rollback
#print axioms PW.emptyRollback
#print axioms PW.commit
#print axioms PW.skip
#print axioms PW.priority
#print axioms PW.bounded

namespace PW
def Holds (P : Nat → Prop) (gs : List Nat) := ∀ i ∈ gs, P i
def Safe (P : Nat → Prop) (rs : List Rule) :=
  ∀ r ∈ rs, Holds P r.pre → P r.goal

theorem transfer (s t : State) (a : Nat) (P : Nat → Prop)
    (safe : Safe P s.rules) (h : step s a = some t) :
    Safe P t.rules ∧ (Holds P t.stack → Holds P s.stack) := by
  unfold step at h
  split at h
  · rename_i g gs r hs hr
    unfold applyRule at h
    split at h
    · rename_i guard
      cases h
      refine ⟨safe, ?_⟩
      intro ht
      rw [hs]
      intro i hi
      cases List.mem_cons.mp hi with
      | inl e =>
        have he : g = r.goal := by simpa using (Bool.and_eq_true _ _).mp guard |>.1
        rw [e,he]
        apply safe r (List.mem_of_getElem? hr)
        intro j hj
        exact ht j (List.mem_append_left _ hj)
      | inr e => exact ht i (List.mem_append_right _ e)
    · cases h
  · cases h

def play (s : State) : List (List Nat) → State
  | [] => s
  | xs::rest => play (execute s xs) rest
theorem certified (P : Nat → Prop) (s : State) (batches : List (List Nat))
    (safe : Safe P s.rules) (done : (play s batches).stack = []) : Holds P s.stack := by
  induction batches generalizing s with
  | nil =>
    change s.stack = [] at done
    simp [Holds,done]
  | cons xs rest ih =>
    change (play (execute s xs) rest).stack = [] at done
    cases h : batchSelect s xs with
    | none =>
      rw [emptyRollback s xs h] at done
      exact ih s safe done
    | some a =>
      obtain ⟨hs,ht⟩ := transfer s _ a P safe (commit s xs a h)
      exact ht (ih _ hs done)
end PW
#print axioms PW.transfer
#print axioms PW.certified
