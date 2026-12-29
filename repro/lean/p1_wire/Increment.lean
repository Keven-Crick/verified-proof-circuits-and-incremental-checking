import Weak
namespace PW

def checkDTT (g : Env) (c : Ctx) (t a : E) (fuel : Nat) := check g c t a fuel
theorem checkDTTSound (h : checkDTT g c t a n = .Accept) : HasType g c t a :=
  sound g c t a n h

def install (g : Env) (p : Page) : Verdict × Env :=
  match runCert g [] p.term p.ty p.fuel with
  | .ok _ => (.Accept, g ++ [(p.ty,p.term)])
  | .error f => (failV p.atStep f, g)

theorem installSound (hg : Valid g) (h : (install g p).1 = .Accept) :
    HasType g [] p.term p.ty ∧ (install g p).2 = g ++ [(p.ty,p.term)] ∧ Valid (install g p).2 := by
  unfold install at *
  split at *
  · rename_i r _
    obtain ⟨⟨ht⟩,_⟩ := r
    exact ⟨ht,rfl,.extend hg ht⟩
  · rename_i f _
    cases f <;> contradiction

theorem installRollback (h : (install g p).1 ≠ .Accept) : (install g p).2 = g := by
  unfold install at *
  split at * <;> simp_all
end PW
#print axioms PW.checkDTTSound
#print axioms PW.installSound
#print axioms PW.installRollback
