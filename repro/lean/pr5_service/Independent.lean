import Parser
namespace Direct.D
-- No W, wire, block, or compiler in either reference checker.
def infer (g : Ctx) : Term → Ty → Bool
 | .var i,t => decide (g[i]? = some t)
 | .lam p,.arr a b => infer (a::g) p b
 | .lam _,_ => false
 | .app a p q,t => infer g p (.arr a t) && infer g q a
 | .sort,t | .nat,t => decide (t = .univ)
 | .pi _ _,t => decide (t = .prop)
 | .zero,t => decide (t = .nat)
 | .succ p,t => decide (t = .nat) && infer g p .nat
 | .recN i p,t => decide (t = .eqn i i) && infer g p (.eqn 0 0)
 | .refl i,t | .cnst i,t => decide (t = .eqn i i)
 | .subst i j k e p,t => decide (t = .eqn k j) && (infer g e (.eqn i j) && infer g p (.eqn k i))
 | .conv i p,t => decide (t = .beta i) && infer g p (.eqn i i)
theorem direct (g : Ctx) (p : Term) (t : Ty) :
    spec (check g p t) = true ↔ infer g p t = true := by
  induction p generalizing g t with
  | var i =>
    cases h : g[i]? <;> simp [check,infer,h]
  | lam p ih => cases t <;> simp [check,infer,ih]
  | app a p q ip iq => simp [check,infer,ip,iq]
  | sort | pi | nat | zero | refl | cnst => simp [check,infer] <;> grind
  | succ p ip | recN _ p ip | conv _ p ip =>
    simp [check,infer,ip];grind
  | subst i j k e p ie ip =>
    simp [check,infer,ie,ip];grind

-- Truth of the object-level proposition fragment for arbitrary proposition parameters.
def meaning (v : Idx → Prop) : Ty → Prop
 | .p i => v i
 | .arr a b => meaning v a → meaning v b
 | .eqn i j => i.val = j.val
 | .beta i => (fun n : Nat => n) i.val = i.val
 | _ => True
def env (v : Idx → Prop) (g : Ctx) := ∀ t ∈ g, meaning v t
theorem propSound {g p t} (h : HasType g p t) (v : Idx → Prop) (e : env v g) : meaning v t := by
  induction h with
  | var h => exact e _ (List.mem_of_getElem? h)
  | lam _ ih =>
    intro ha
    apply ih
    intro x hx
    rcases List.mem_cons.mp hx with eq|mem
    · subst x;exact ha
    · exact e _ mem
  | app _ _ f a => exact (f e) (a e)
  | sort | pi | nat | zero | succ => exact True.intro
  | subst _ _ he hp => exact Eq.trans (hp e) (he e)
  | recN | refl | cnst | conv => rfl
end Direct.D
namespace Direct.L
def subset (c a : Clause) := c.all (fun x => decide (x ∈ a))
def unitCheck (d : DB) (a : Clause) : Hints → Bool
 | .clash i => match d i with
   | none => false
   | some c => subset c a
 | .unit i x h => match d i with
   | none => false
   | some c => decide (x ∈ c) && subset c (x::a) && unitCheck d (flip x::a) h
def validate (d : DB) : Proof → Bool
 | .finish h => unitCheck d [] h
 | .add i a h p => unitCheck d a h && validate (put d i (some a)) p
 | .del i p => (d i).isSome && validate (put d i none) p
theorem byHints (d : DB) (a : Clause) (h : Hints) :
    spec (rup d a h) = true ↔ unitCheck d a h = true := by
  induction h generalizing a with
  | clash i =>
    cases h : d i with
    | none => simp [rup,unitCheck,h,no,spec]
    | some c =>
      simp only [rup,unitCheck,h]
      change (spec (sub a c) && true) = true ↔ _
      simp [subset,List.all_eq_true,subS]
  | unit i x h ih =>
    cases g : d i with
    | none => simp [rup,unitCheck,g,no,spec]
    | some c =>
      simp only [rup,unitCheck,g]
      change ((spec (hit x c) && spec (sub (x::a) c)) && spec (rup d (flip x::a) h)) = true ↔ _
      simp [subset,List.all_eq_true,hitS,subS,ih]
theorem direct (d : DB) (p : Proof) : spec (check d p) = true ↔ validate d p = true := by
  induction p generalizing d with
  | finish h =>
    change (spec (rup d [] h) && true) = true ↔ _
    simp [validate,byHints]
  | add i a h p ih =>
    change (spec (rup d a h) && spec (check (put d i (some a)) p)) = true ↔ _
    simp [validate,byHints,ih]
  | del i p ih =>
    cases h : d i with
    | none => simp [check,validate,h,no,spec]
    | some c =>
      simp only [check,validate,h]
      change (true && spec (check (put d i none) p)) = true ↔ _
      simp [ih]
end Direct.L
namespace Direct
def independent : Request → Bool
 | .dtt p t => D.infer [] p t
 | .lrat cs p => L.validate (L.db cs) p
 | .malformed => false
theorem finalBridge (r : Request) : checker r = true ↔ independent r = true := by
  rw [exactKernel]
  cases r with
  | dtt p t => exact D.direct [] p t
  | lrat cs p => exact L.direct (L.db cs) p
  | malformed => rfl
theorem arbitraryProps (p : D.Term) (t : D.Ty) (h : checker (.dtt p t) = true)
    (v : Idx → Prop) : D.meaning v t :=
  D.propSound (D.compiled p t h) v (by simp [D.env])
end Direct
#print axioms Direct.D.direct
#print axioms Direct.D.propSound
#print axioms Direct.L.byHints
#print axioms Direct.L.direct
#print axioms Direct.finalBridge
#print axioms Direct.arbitraryProps
