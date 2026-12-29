prelude
import Admission

namespace Live
open ProofWeight PWCert

def low (d r : Nat) := max 1 (d-50*(r-1))
def high (d r : Nat) := min 50 (d-(r-1))

theorem feasible (d r : Nat) (pos : 1 ≤ r) (a : r ≤ d) (b : d ≤ 50*r) :
    low d r ≤ high d r := by
  unfold low high
  omega

theorem choice (d r token : Nat) (pos : 1 ≤ r) (a : r ≤ d) (b : d ≤ 50*r) :
    let p := low d r + token % (high d r + 1 - low d r)
    1 ≤ p ∧ p ≤ 50 ∧ p + (r-1) ≤ d ∧ d ≤ p + 50*(r-1) := by
  have f := feasible d r pos a b
  have h := Nat.mod_lt token (by omega : 0 < high d r + 1 - low d r)
  unfold low high at *
  dsimp
  omega

def state (x n g L : Nat) : S := ⟨(x,1),n,(g,1),L⟩
def proposal (x n p t : Nat) : Step := ⟨n,(x,1),p,false,(t,1)⟩

theorem head (checker : Checker) (z : Pkg) (ok : admitPackage checker z = Decision.accepted)
    (x : Nat) : neural z.w x 1 = (x+z.port,1) := by
  simpa using (admissionSound checker z ok).2.2.2 x 1

-- The wire grammar makes the other guard checks redundant on this stream.
theorem online (checker : Checker) (z : Pkg) (ok : admitPackage checker z = Decision.accepted)
    (e : Bank) (onPort : e z.port = true) (x n g L t : Nat)
    (hx : 0 < x) (hg : g < 32768) (hn : n < L) (hl : L ≤ 1000)
    (a : x+z.port+(L-n-1) ≤ g) (b : g ≤ x+z.port+50*(L-n-1)) :
    incr e (state x n g L) (proposal x n z.port t) =
    if t = (neural z.w x 1).1 then some (state t (n+1) g L) else none := by
  have j := (admittedJump checker z ok x 1).symm.trans (head checker z ok x)
  obtain ⟨lo,hi,_⟩ := admissionSound checker z ok
  rw [head checker z ok x]
  by_cases eq : t = x + z.port
  · have gx : good (x,1) = true := by simp only [good,decide_eq_true_eq];omega
    have gt : good (t,1) = true := by simp only [good,decide_eq_true_eq];omega
    have gg : good (g,1) = true := by simp only [good,decide_eq_true_eq];omega
    have hh : guard e (state x n g L) (proposal x n z.port t) = true := by
      simp [ProofWeight.guard,state,proposal,gx,gt,gg,onPort,hn,hl,lo,show z.port ≤ 100 by omega]
      omega
    have lk : link (state x n g L) (proposal x n z.port t) = true := by
      simp [link,state,proposal,j,eq]
    simp only [incr,hh,lk,Bool.and_self,ite_eq_left eq,ite_true]
    rfl
  · have lk : link (state x n g L) (proposal x n z.port t) = false := by
      simp [link,state,proposal,j,Ne.symm eq]
    simp [incr,lk,eq]

#print axioms choice
#print axioms online
end Live
