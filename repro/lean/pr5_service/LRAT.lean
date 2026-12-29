import Compare
namespace Direct.L
abbrev Lit := Idx × Bool
abbrev Clause := List Lit
abbrev DB := Nat → Option Clause
abbrev Env := Idx → Bool
def Holds (e : Env) (x : Lit) := e x.1 = x.2
def Sat (e : Env) (c : Clause) := ∃ x ∈ c, Holds e x
def models (e : Env) (d : DB) := ∀ i c, d i = some c → Sat e c
def db (cs : List Clause) : DB := fun i => cs[i]?
def Unsat (cs : List Clause) := ∀ e, ¬ models e (db cs)
def flip (x : Lit) : Lit := (x.1,!x.2)
def eqL (x y : Lit) := both (same x.1 y.1) (.gate .same (.raw x.2) (.raw y.2))
def hit (x : Lit) : Clause → W
 | [] => no
 | y::ys => .gate .anyHint (eqL x y) (hit x ys)
def sub (a : Clause) : Clause → W
 | [] => yes
 | x::xs => .gate .allHint (hit x a) (sub a xs)
@[simp] theorem eqLS (x y : Lit) : spec (eqL x y) = true ↔ x=y := by
  rcases x with ⟨i,a⟩;rcases y with ⟨j,b⟩
  simp [eqL,show ∀ u v, spec (.gate .same (.raw u) (.raw v)) = true ↔ u=v from
    fun u v => by cases u <;> cases v <;> decide]
theorem hitS (x : Lit) (a : Clause) : spec (hit x a) = true ↔ x ∈ a := by
  induction a with
  | nil => simp [hit,no,spec]
  | cons y l ih =>
    change (spec (eqL x y) || spec (hit x l)) = true ↔ _
    simp [ih]
theorem subS (a c : Clause) : spec (sub a c) = true ↔ ∀ x ∈ c, x ∈ a := by
  induction c with
  | nil => simp [sub,yes,spec]
  | cons x l ih =>
    change (spec (hit x a) && spec (sub a l)) = true ↔ _
    simp [hitS,ih]
inductive Hints where
 | clash (i : Nat)
 | unit (i : Nat) (x : Lit) (rest : Hints)
def rup (d : DB) (a : Clause) : Hints → W
 | .clash i => match d i with
   | none => no
   | some c => .gate .clash (sub a c) yes
 | .unit i x h => match d i with
   | none => no
   | some c => .gate .unit (both (hit x c) (sub (x::a) c)) (rup d (flip x::a) h)
theorem propagate (e : Env) (d : DB) (m : models e d) (a : Clause) (h : Hints)
    (ok : spec (rup d a h) = true) : Sat e a := by
  induction h generalizing a with
  | clash i =>
    simp only [rup] at ok
    split at ok
    · contradiction
    · rename_i c hc
      obtain ⟨x,hx,hv⟩ := m i c hc
      change (spec (sub a c) && true) = true at ok
      exact ⟨x,(subS a c).mp (Bool.and_eq_true_iff.mp ok).1 x hx,hv⟩
  | unit i x rest ih =>
    simp only [rup] at ok
    split at ok
    · contradiction
    · rename_i c hc
      change ((spec (hit x c) && spec (sub (x::a) c)) && spec (rup d (flip x::a) rest)) = true at ok
      simp only [Bool.and_eq_true_iff,subS] at ok
      obtain ⟨y,hy,hv⟩ := m i c hc
      rcases List.mem_cons.mp (ok.1.2 y hy) with eq | mem
      · subst y
        obtain ⟨z,hz,he⟩ := ih _ ok.2
        rcases List.mem_cons.mp hz with eq | mem
        · subst z
          simp [Holds,flip] at he hv
          simp [hv] at he
        · exact ⟨z,mem,he⟩
      · exact ⟨y,mem,hv⟩

inductive Proof where
 | finish (h : Hints)
 | add (i : Nat) (a : Clause) (h : Hints) (rest : Proof)
 | del (i : Nat) (rest : Proof)
def put (d : DB) (i : Nat) (x : Option Clause) : DB := fun j => if j=i then x else d j
def check (d : DB) : Proof → W
 | .finish h => .gate .finish (rup d [] h) yes
 | .add i a h p => .gate .add (rup d a h) (check (put d i (some a)) p)
 | .del i p => match d i with
    | none => no
    | some _ => .gate .del yes (check (put d i none) p)
theorem noModel (d : DB) (p : Proof) (ok : spec (check d p) = true) (e : Env) (m : models e d) :
    False := by
  induction p generalizing d with
  | finish h =>
    change (spec (rup d [] h) && true) = true at ok
    obtain ⟨x,hx,_⟩ := propagate e d m [] h (Bool.and_eq_true_iff.mp ok).1
    simp at hx
  | add i a h p ih =>
    change (spec (rup d a h) && spec (check (put d i (some a)) p)) = true at ok
    obtain ⟨ha,hp⟩ := Bool.and_eq_true_iff.mp ok
    apply ih _ hp
    intro j c hc
    unfold put at hc
    split at hc
    · cases hc;exact propagate e d m a h ha
    · exact m _ _ hc
  | del i p ih =>
    simp only [check] at ok
    split at ok
    · contradiction
    · change (true && spec (check (put d i none) p)) = true at ok
      apply ih _ (Bool.and_eq_true_iff.mp ok).2
      intro j c hc
      unfold put at hc
      split at hc
      · contradiction
      · exact m _ _ hc
theorem sound (cs : List Clause) (p : Proof) (h : spec (check (db cs) p) = true) :
    Unsat cs := fun e m => noModel _ p h e m
theorem compiled (cs : List Clause) (p : Proof) (h : accept (check (db cs) p) = true) : Unsat cs :=
  sound cs p (by rwa [equivalent] at h)
end Direct.L
