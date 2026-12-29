import Compare
namespace Direct.D
inductive Ty where
 | p (i : Idx)
 | arr (a b : Ty)
 | nat
 | eqn (m n : Idx)
 | beta (n : Idx)
 | prop
 | univ
 deriving DecidableEq
inductive Term where
 | var (i : Nat)
 | lam (body : Term)
 | app (domain : Ty) (fn arg : Term)
 | sort
 | pi (i j : Idx)
 | nat
 | zero
 | succ (a : Term)
 | recN (i : Idx) (base : Term)
 | refl (i : Idx)
 | subst (i j k : Idx) (e p : Term)
 | cnst (i : Idx)
 | conv (i : Idx) (p : Term)
abbrev Ctx := List Ty
-- A fixed outer telescope of proposition parameters, restricted to the names used.
inductive HasType : Ctx → Term → Ty → Prop where
 | var {g : Ctx} {i t} : g[i]? = some t → HasType g (.var i) t
 | lam {g : Ctx} {a b p} : HasType (a::g) p b → HasType g (.lam p) (.arr a b)
 | app {g : Ctx} {a b p q} : HasType g p (.arr a b) → HasType g q a → HasType g (.app a p q) b
 | sort {g : Ctx} : HasType g .sort .univ
 | pi {g : Ctx} (i j) : HasType g (.pi i j) .prop
 | nat {g : Ctx} : HasType g .nat .univ
 | zero {g : Ctx} : HasType g .zero .nat
 | succ {g : Ctx} {p} : HasType g p .nat → HasType g (.succ p) .nat
 | recN {g : Ctx} {p} (i) : HasType g p (.eqn 0 0) → HasType g (.recN i p) (.eqn i i)
 | refl {g : Ctx} (i) : HasType g (.refl i) (.eqn i i)
 | subst {g : Ctx} {p q i j k} : HasType g p (.eqn i j) → HasType g q (.eqn k i) →
     HasType g (.subst i j k p q) (.eqn k j)
 | cnst {g : Ctx} (i) : HasType g (.cnst i) (.eqn i i)
 | conv {g : Ctx} {p i} : HasType g p (.eqn i i) → HasType g (.conv i p) (.beta i)

def eqT : Ty → Ty → W
 | .p i,.p j => .gate .atom (same i j) yes
 | .arr a b,.arr c d => .gate .arrow (eqT a c) (eqT b d)
 | .nat,.nat | .prop,.prop | .univ,.univ => .gate .pass yes yes
 | .eqn i j,.eqn k l => .gate .eq (same i k) (same j l)
 | .beta i,.beta j => same i j
 | _,_ => .gate .fail yes yes

@[simp] theorem atomS (a b : W) : spec (.gate .atom a b) = (spec a && spec b) := rfl
@[simp] theorem arrowS (a b : W) : spec (.gate .arrow a b) = (spec a && spec b) := rfl
@[simp] theorem eqS (a b : W) : spec (.gate .eq a b) = (spec a && spec b) := rfl
@[simp] theorem variableS (a b : W) : spec (.gate .variable a b) = (spec a && spec b) := rfl
@[simp] theorem lambdaS (a b : W) : spec (.gate .lambda a b) = (spec a && spec b) := rfl
@[simp] theorem applyS (a b : W) : spec (.gate .apply a b) = (spec a && spec b) := rfl
@[simp] theorem natTS (a b : W) : spec (.gate .natT a b) = (spec a && spec b) := rfl
@[simp] theorem zeroS (a b : W) : spec (.gate .zero a b) = (spec a && spec b) := rfl
@[simp] theorem succS (a b : W) : spec (.gate .succ a b) = (spec a && spec b) := rfl
@[simp] theorem recNS (a b : W) : spec (.gate .recN a b) = (spec a && spec b) := rfl
@[simp] theorem reflS (a b : W) : spec (.gate .refl a b) = (spec a && spec b) := rfl
@[simp] theorem substS (a b : W) : spec (.gate .subst a b) = (spec a && spec b) := rfl
@[simp] theorem convS (a b : W) : spec (.gate .conv a b) = (spec a && spec b) := rfl
@[simp] theorem constNS (a b : W) : spec (.gate .constN a b) = (spec a && spec b) := rfl
@[simp] theorem sortS (a b : W) : spec (.gate .sort a b) = (spec a && spec b) := rfl
@[simp] theorem piS (a b : W) : spec (.gate .pi a b) = (spec a && spec b) := rfl
@[simp] theorem pos : spec yes = true := rfl
@[simp] theorem negS : spec no = false := rfl
@[simp] theorem passS (a b : W) : spec (.gate .pass a b) = true := rfl
@[simp] theorem failS (a b : W) : spec (.gate .fail a b) = false := rfl
@[simp] theorem tyS (a b : Ty) : spec (eqT a b) = true ↔ a=b := by
  induction a generalizing b <;> cases b <;> simp_all [eqT]

def check (g : Ctx) : Term → Ty → W
 | .var i,t => match g[i]? with
    | none => no
    | some u => .gate .variable (eqT u t) yes
 | .lam p,.arr a b => .gate .lambda (check (a::g) p b) yes
 | .lam _,_ => no
 | .app a p q,t => .gate .apply (check g p (.arr a t)) (check g q a)
 | .sort,t => .gate .sort (eqT .univ t) yes
 | .pi _ _,t => .gate .pi (eqT .prop t) yes
 | .nat,t => .gate .natT (eqT .univ t) yes
 | .zero,t => .gate .zero (eqT .nat t) yes
 | .succ p,t => .gate .succ (eqT .nat t) (check g p .nat)
 | .recN i p,t => .gate .recN (eqT (.eqn i i) t) (check g p (.eqn 0 0))
 | .refl i,t => .gate .refl (eqT (.eqn i i) t) yes
 | .subst i j k e p,t => .gate .subst (eqT (.eqn k j) t) (both (check g e (.eqn i j)) (check g p (.eqn k i)))
 | .cnst i,t => .gate .constN (eqT (.eqn i i) t) yes
 | .conv i p,t => .gate .conv (eqT (.beta i) t) (check g p (.eqn i i))
theorem sound (g : Ctx) (p : Term) (t : Ty) (h : spec (check g p t) = true) :
    HasType g p t := by
  induction p generalizing g t with
  | var i =>
    simp only [check] at h
    split at h
    · contradiction
    · rename_i u hu
      simp at h
      subst t
      exact .var hu
  | lam p ih =>
    cases t <;> simp [check] at h
    exact .lam (ih _ _ h)
  | app a p q ip iq =>
    simp [check] at h
    exact .app (ip _ _ h.1) (iq _ _ h.2)
  | sort => simp [check] at h;subst t;exact .sort
  | pi i j => simp [check] at h;subst t;exact .pi i j
  | nat => simp [check] at h;subst t;exact .nat
  | zero => simp [check] at h;subst t;exact .zero
  | succ a ih =>
    simp [check] at h
    rw [← h.1]
    exact .succ (ih _ _ h.2)
  | recN i a ih =>
    simp [check] at h
    rw [← h.1]
    exact .recN i (ih _ _ h.2)
  | refl i => simp [check] at h;subst t;exact .refl i
  | subst i j k e p ie ip =>
    simp [check] at h
    rw [← h.1]
    exact .subst (ie _ _ h.2.1) (ip _ _ h.2.2)
  | cnst i => simp [check] at h;subst t;exact .cnst i
  | conv i p ih =>
    simp [check] at h
    rw [← h.1]
    exact .conv (ih _ _ h.2)

theorem compiled (p : Term) (t : Ty) (h : accept (check [] p t) = true) :
    HasType [] p t := sound _ p t (by rwa [equivalent] at h)
end Direct.D
