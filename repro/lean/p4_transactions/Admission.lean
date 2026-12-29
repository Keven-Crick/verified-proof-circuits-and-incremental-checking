prelude
import ProofWeight

namespace PWCert
set_option synthInstance.maxSize 4096

-- Peano semantics of the closed NatRec certificate page.
def pwAdd (a : Nat) : Nat → Nat
  | 0 => a
  | n+1 => pwAdd a n + 1

theorem normalize (a b : Nat) : pwAdd a b = a+b := by
  induction b with
  | zero => rfl
  | succ n ih => simp only [pwAdd,ih,Nat.add_succ]

def residual (a b : Nat) : Nat := (a-b)+(b-a)
theorem zeroDiff (a b : Nat) : residual a b = 0 ↔ a=b := by
  unfold residual
  omega

-- Positive activations on the admitted input domain.
abbrev W := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat
def weights (a b : Nat) : W := (1,a,0,b,0,1,1,1,0,0,0,1)
def relu (x : Nat) : Nat := max 0 x
def neural (w : W) (x y : Nat) : Nat × Nat :=
  let (i,j,k,l,m,n,p,q,r,s,t,u) := w
  let z := relu (i*x+j*y)
  let v := relu (k*x+l*y)
  let h := relu (m*x+n*y)
  (p*z+q*v+r*h,s*z+t*v+u*h)

structure Pkg where
  port : Nat
  a : Nat
  b : Nat
  w : W
  -- the three numeral parameters of the decoded PW page
  page : Nat × Nat × Nat

abbrev Checker := Pkg → Bool
inductive Decision | accepted | rejected deriving DecidableEq
open Decision

def admitPackage (checker : Checker) (z : Pkg) :=
  if 1 ≤ z.port ∧ z.port ≤ 50 ∧
     residual z.port (z.a+z.b) = 0 ∧
     z.w = weights z.a z.b ∧ z.page = (z.a,z.b,z.port) ∧ checker z = true
  then accepted else rejected

def SpecHolds (z : Pkg) :=
  1 ≤ z.port ∧ z.port ≤ 50 ∧
  pwAdd z.page.1 z.page.2.1 = z.page.2.2 ∧
  ∀ x y, neural z.w x y = (x+z.port*y,y)

theorem factors (a b x y : Nat) :
    neural (weights a b) x y = (x+(a+b)*y,y) := by
  simp [neural,weights,relu,Nat.add_mul,Nat.add_assoc]

theorem admissionSound (checker : Checker) (pkg : Pkg) :
    admitPackage checker pkg = accepted → SpecHolds pkg := by
  intro h
  unfold admitPackage at h
  split at h
  · rename_i ok
    obtain ⟨lo,hi,s,w,t,_⟩ := ok
    have q := (zeroDiff _ _).mp s
    refine ⟨lo,hi,?_,?_⟩
    · rw [t]
      exact (normalize pkg.a pkg.b).trans q.symm
    · intro x y
      rw [w,q,factors]
  · contradiction

theorem admittedJump (checker : Checker) (z : Pkg) (ok : admitPackage checker z = accepted)
    (x y : Nat) : neural z.w x y = ProofWeight.jump z.port (x,y) := by
  obtain ⟨lo,hi,_,q⟩ := admissionSound checker z ok
  have r : (z.port-1)%50 + 1 = z.port := by
    rw [Nat.mod_eq_of_lt (by omega : z.port - 1 < 50)]
    omega
  have f : ¬ z.port > 50 := by omega
  rw [q]
  simp [ProofWeight.jump,ProofWeight.shift,f,r]

theorem safeCommon (checker : Checker) (z : Pkg) (ok : admitPackage checker z = accepted)
    (x y : Nat) : ProofWeight.Same (x,y) (neural z.w x y) := by
  rw [admittedJump checker z ok]
  exact ProofWeight.shear _ _ _

-- Integer threshold behavior and no write on failure.
def gate (error : Nat) : Nat := 1 - error
theorem exactGate (error : Nat) : gate error = 1 ↔ error = 0 := by unfold gate;omega
theorem suppress (b err : Nat) (bound : b ≤ 255) (bad : err > 0) :
    b - 255*(1-gate err) = 0 := by unfold gate;omega

abbrev Image := Nat → Option (List Nat)
def empty : Image := fun _ => none
def install (m : Image) (i : Nat) (b : List Nat) : Image :=
  fun j => if i = j then some b else m j
def remove (m : Image) (i : Nat) : Image :=
  fun j => if i = j then none else m j

theorem commutation (m : Image) (i j : Nat) (p q : List Nat) (neq : i ≠ j) :
    install (install m i p) j q = install (install m j q) i p := by
  funext k
  by_cases e : i = k
  · subst k
    simp [install, Ne.symm neq]
  · simp [install,e]

theorem removal (m : Image) (i : Nat) (p : List Nat) (clear : m i = none) :
    remove (install m i p) i = m := by
  funext k
  by_cases h : i = k
  · subst k
    simp [remove,clear]
  · simp [remove,install,h]

def serialize (m : Image) : List Nat :=
  (List.range 50).flatMap fun i => (m (i+1)).getD (List.replicate 1536 0)
theorem byteInverse (m : Image) (i : Nat) (p : List Nat) (clear : m i = none) :
    serialize (remove (install m i p) i) = serialize m := congrArg serialize (removal m i p clear)

#print axioms admissionSound
#print axioms safeCommon
#print axioms exactGate
#print axioms commutation
#print axioms byteInverse
end PWCert
