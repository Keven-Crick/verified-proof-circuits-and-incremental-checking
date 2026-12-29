import LRAT
import DTT
namespace Direct
inductive Request where
 | dtt (p : D.Term) (t : D.Ty)
 | lrat (cs : List L.Clause) (p : L.Proof)
 | malformed
def lower : Request → W
 | .dtt p t => D.check [] p t
 | .lrat cs p => L.check (L.db cs) p
 | .malformed => no
def Valid : Request → Prop
 | .dtt p t => D.HasType [] p t
 | .lrat cs _ => L.Unsat cs
 | .malformed => False
def checker (r : Request) := accept (lower r)
def refKernel (r : Request) := spec (lower r)
theorem exactKernel (r : Request) : checker r = refKernel r := equivalent _
theorem refSound (r : Request) (h : refKernel r = true) : Valid r := by
  cases r with
  | dtt p t => exact D.sound [] p t h
  | lrat cs p => exact L.sound cs p h
  | malformed => contradiction
theorem safety (r : Request) (h : checker r = true) : Valid r :=
  refSound r (by rwa [exactKernel] at h)

def joined {G : Type} (id : Nat) (r : Request) (g : G) :=
 (g,if id = 248040 then some (checker r) else none)
theorem clean {G : Type} (id : Nat) (r : Request) (g : G) (h : id ≠ 248040) :
    joined id r g = (g,none) := by simp [joined,h]
theorem isolate {G : Type} (id : Nat) (r : Request) (g : G) (attack : G → G) :
    (joined id r (attack g)).2 = (joined id r g).2 := by rfl
theorem antiSpoof {G : Type} (id : Nat) (r : Request) (g : G) (attack : G → G)
    (h : (joined id r (attack g)).2 = some true) :
    id = 248040 ∧ refKernel r = true ∧ Valid r := by
  by_cases k : id = 248040
  · simp [joined,k,exactKernel] at h
    exact ⟨k,h,refSound r h⟩
  · rw [clean _ _ _ k] at h
    contradiction
end Direct
