import Full

namespace Deep.LRAT
abbrev Lit := Nat × Bool
abbrev Clause := List Lit
abbrev CNF := List Clause
abbrev Model := Nat → Bool
def Holds (v : Model) (c : Clause) := ∃ l ∈ c, v l.1 = l.2
def Models (v : Model) (db : CNF) := ∀ c ∈ db, Holds v c
def Unsat (db : CNF) := ∀ v, ¬ Models v db
def flip (l : Lit) : Lit := (l.1, !l.2)

-- Each entry is a stable slot. None denotes a deleted clause.
abbrev DB := List (Option Clause)
def Live (v : Model) (db : DB) := ∀ c, some c ∈ db → Holds v c
def initial (cs : CNF) : DB := cs.map some
theorem startLive (h : Models v cs) : Live v (initial cs) := by
  intro c hc
  exact h c (by simpa [initial] using hc)

def residual (c trail : Clause) := c.filter (fun x => decide (x ∉ trail))

theorem remaining (hc : Holds v c) (ht : ¬ Holds v t) : Holds v (residual c t) := by
  obtain ⟨l,hl,e⟩ := hc
  have hn : l ∉ t := fun h => ht ⟨l,h,e⟩
  exact ⟨l,List.mem_filter.mpr ⟨hl,decide_eq_true hn⟩,e⟩

theorem noEmpty (h : Holds v []) : False := by
  obtain ⟨_,hm,_⟩ := h
  cases hm

theorem force (hu : Holds v [l]) (ht : ¬ Holds v t) : ¬ Holds v (flip l :: t) := by
  obtain ⟨a,ha,ea⟩ := hu
  obtain rfl := List.mem_singleton.mp ha
  rintro ⟨b,hb,eb⟩
  rcases List.mem_cons.mp hb with h | h
  · subst b
    simp [flip,ea] at eb
  · exact ht ⟨b,h,eb⟩

-- The trail records literals known false. Only a final conflict succeeds.
def rup (db : DB) (trail : Clause) : List Nat → Bool
  | [] => false
  | i::is =>
    match db[i]? with
    | some (some c) =>
      match residual c trail with
      | [] => is.isEmpty
      | [l] => rup db (flip l :: trail) is
      | _ => false
    | _ => false

theorem rupSound (live : Live v db) (ok : rup db t hs = true) : Holds v t := by
  apply Classical.byContradiction
  intro ht
  induction hs generalizing t with
  | nil => contradiction
  | cons i is ih =>
    simp only [rup] at ok
    split at ok
    · rename_i c e
      have hc := remaining (live c (List.mem_of_getElem? e)) ht
      split at ok
      · rename_i he
        rw [he] at hc
        exact noEmpty hc
      · rename_i l he
        rw [he] at hc
        exact ih ok (force hc ht)
      · contradiction
    · contradiction

inductive Step where
  | add (c : Clause) (hs : List Nat)
  | del (i : Nat)

def advance (db : DB) : Step → Except Fault DB
  | .add c hs =>
    if c.length > 32 || hs.length > 256 || db.length ≥ 4096 then .error (.inc 6)
    else if rup db c hs then .ok (db ++ [some c])
    else .error (.bad 30)
  | .del i =>
    match db[i]? with
    | some (some _) => .ok (db.set i none)
    | _ => .error (.bad 31)

theorem deleted (live : Live v db) (i : Nat) : Live v (db.set i none) := by
  intro c h
  apply live
  induction db generalizing i with
  | nil => cases h
  | cons a xs ih =>
    cases i with
    | zero => exact List.mem_cons_of_mem a (by simpa using h)
    | succ j =>
      simp only [List.set, List.mem_cons] at h ⊢
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (ih (fun y hy => live y (List.mem_cons_of_mem a hy)) j h)

theorem stepSound (live : Live v db) (ok : advance db s = .ok next) : Live v next := by
  cases s with
  | del i =>
    simp only [advance] at ok
    split at ok
    · cases ok
      exact deleted live i
    · contradiction
  | add c hs =>
    simp only [advance] at ok
    split at ok
    · contradiction
    split at ok
    · rename_i h
      cases ok
      intro y hy
      rcases List.mem_append.mp hy with m | m
      · exact live y m
      · obtain rfl := Option.some.inj (List.mem_singleton.mp m)
        exact rupSound live h
    · contradiction

def transaction (db : DB) (s : Step) (k : Nat) : Verdict × DB :=
  match advance db s with
  | .ok out => (.Accept,out)
  | .error e => (failV k e,db)

theorem rollback (h : (transaction db s k).1 ≠ .Accept) : (transaction db s k).2 = db := by
  unfold transaction at *
  split at * <;> simp_all

theorem incremental (live : Live v db) : Live v (transaction db s k).2 := by
  unfold transaction
  split
  · exact stepSound live (by assumption)
  · exact live

def run (db : DB) (k : Nat) : List Step → Verdict
  | [] => .Reject 32 k
  | s::ss =>
    match advance db s with
    | .error f => failV k f
    | .ok out =>
      match s with
      | .add [] _ => if ss.isEmpty then .Accept else .Reject 33 k
      | _ => run out (k+1) ss

def checkLRAT (cnf : CNF) (proof : List Step) : Verdict :=
  if cnf.length > 2048 || proof.length > 2048 || cnf.any (fun c => c.length > 32) then
    .Inconclusive 6
  else run (initial cnf) 0 proof

theorem runSound (live : Live v db) (ok : run db k ss = .Accept) : False := by
  induction ss generalizing db k with
  | nil => contradiction
  | cons s ss ih =>
    simp only [run] at ok
    split at ok
    · rename_i f _
      cases f <;> contradiction
    · rename_i out he
      have ho := stepSound live he
      split at ok
      · rename_i hs
        simp only [advance] at he
        split at he
        · contradiction
        split at he
        · rename_i hr
          exact noEmpty (rupSound live hr)
        · contradiction
      · exact ih ho ok

theorem sound : ∀ cnf proof, checkLRAT cnf proof = Verdict.Accept → Unsat cnf := by
  intro cnf proof ok v hv
  unfold checkLRAT at ok
  split at ok
  · contradiction
  · exact runSound (startLive hv) ok
end Deep.LRAT

#print axioms Deep.LRAT.startLive
#print axioms Deep.LRAT.remaining
#print axioms Deep.LRAT.noEmpty
#print axioms Deep.LRAT.force
#print axioms Deep.LRAT.rupSound
#print axioms Deep.LRAT.deleted
#print axioms Deep.LRAT.stepSound
#print axioms Deep.LRAT.rollback
#print axioms Deep.LRAT.incremental
#print axioms Deep.LRAT.runSound
#print axioms Deep.LRAT.sound
