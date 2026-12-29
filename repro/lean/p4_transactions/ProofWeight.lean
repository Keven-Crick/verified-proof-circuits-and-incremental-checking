prelude
import Init.Omega
import Init.Data.Nat.Dvd
import Init.Data.List.Perm
namespace ProofWeight

abbrev Point := Nat × Nat
def Common (d : Nat) (v : Point) := d ∣ v.1 ∧ d ∣ v.2
def Same (v w : Point) := ∀ d, Common d v ↔ Common d w
def shift (k : Nat) (side : Bool) (p : Point) : Point :=
  if side then (p.1,p.2+k*p.1) else (p.1+k*p.2,p.2)

theorem shear (k : Nat) (b : Bool) (p : Point) : Same p (shift k b p) := by
  intro d
  cases b
  · change (d ∣ p.1 ∧ d ∣ p.2) ↔ (d ∣ p.1 + k * p.2 ∧ d ∣ p.2)
    constructor
    · intro ⟨x,y⟩
      exact ⟨Nat.dvd_add x (Nat.dvd_mul_left_of_dvd y k), y⟩
    · intro ⟨x,y⟩
      exact ⟨(Nat.dvd_add_iff_left (Nat.dvd_mul_left_of_dvd y k)).mpr x,y⟩
  · change (d ∣ p.1 ∧ d ∣ p.2) ↔ (d ∣ p.1 ∧ d ∣ p.2 + k * p.1)
    constructor
    · intro ⟨x,y⟩
      exact ⟨x,Nat.dvd_add y (Nat.dvd_mul_left_of_dvd x k)⟩
    · intro ⟨x,y⟩
      exact ⟨x,(Nat.dvd_add_iff_left (Nat.dvd_mul_left_of_dvd x k)).mpr y⟩

def jump (id : Nat) := shift ((id-1)%50+1) (decide (id>50))
structure S where
  p : Point
  n : Nat
  goal : Point
  limit : Nat
  deriving DecidableEq
structure Step where
  parent : Nat
  src : Point
  id : Nat
  rev : Bool
  dst : Point
  deriving DecidableEq
abbrev Bank := Nat → Bool
def good (p : Point) : Bool :=
  decide (0 < p.1 ∧ p.1 < 32768 ∧ 0 < p.2 ∧ p.2 < 32768)
def link (s : S) (a : Step) : Bool :=
  if a.rev then decide (jump a.id a.dst = s.p) else decide (jump a.id s.p = a.dst)
def guard (e : Bank) (s : S) (a : Step) : Bool :=
  good s.p && good s.goal && good a.dst && decide (s.n < s.limit ∧ s.limit ≤ 1000) &&
  decide (a.parent = s.n ∧ a.src = s.p ∧ 1 ≤ a.id ∧ a.id ≤ 100) && e a.id &&
  decide (s.n+1 ≠ s.limit ∨ a.dst = s.goal)
def incr (e : Bank) (s : S) (a : Step) : Option S :=
  if guard e s a && link s a then some {s with p:=a.dst,n:=s.n+1} else none

theorem one (e : Bank) (s t : S) (a : Step) (h : incr e s a = some t) :
    Same s.p t.p := by
  unfold incr at h
  split at h
  · rename_i g
    have l := (Bool.and_eq_true_iff.mp g).2
    simp at h
    subst t
    change Same s.p a.dst
    unfold link at l
    split at l
    · have q := of_decide_eq_true l
      intro d
      exact (q ▸ (show Common d a.dst ↔ Common d (jump a.id a.dst) from shear _ _ _ d)).symm
    · have q := of_decide_eq_true l
      rw [← q]
      exact shear _ _ _
  · contradiction

def full (e : Bank) (s : S) : List Step → Option S
 | [] => some s
 | a::as => (incr e s a).bind (fun t => full e t as)

theorem appendStep (e : Bank) (s : S) (p : List Step) (a : Step) :
    full e s (p ++ [a]) = (full e s p).bind (fun t => incr e t a) := by
  induction p generalizing s with
  | nil => simp [full]
  | cons b p ih =>
    simp only [List.cons_append,full]
    cases incr e s b with
    | none => rfl
    | some u => exact ih u

theorem sound (e : Bank) (s t : S) (p : List Step) (h : full e s p = some t) :
    Same s.p t.p := by
  induction p generalizing s with
  | nil =>
    simp [full] at h
    subst t
    exact fun _ => Iff.rfl
  | cons a p ih =>
    simp only [full] at h
    cases q : incr e s a with
    | none => simp [q] at h
    | some u =>
      rw [q] at h
      exact fun d => (one e s u a q d).trans (ih u h d)

structure Tx where
  saved : S
  pending : Option S

def beginTx (e : Bank) (s : S) (a : Step) : Tx := ⟨s,incr e s a⟩
def rollback (tx : Tx) := tx.saved
def commit (tx : Tx) := tx.pending.getD tx.saved

theorem bisimulation (e : Bank) (root s : S) (p : List Step)
    (ok : full e root p = some s) (bad retry : Step) :
    incr e (rollback (beginTx e s bad)) retry = full e root (p ++ [retry]) := by
  rw [appendStep,ok]; rfl

theorem rejected (e : Bank) (s : S) (a : Step) (h : incr e s a = none) :
    commit (beginTx e s a) = s := by simp [beginTx,commit,h]

theorem nested (e : Bank) (root s : S) (p : List Step)
    (ok : full e root p = some s) (candidate : List Step) (retry : Step) :
    incr e (rollback ⟨s, full e s candidate⟩) retry = full e root (p ++ [retry]) := by
  rw [appendStep,ok]; rfl

theorem library (e f : Bank) (s : S) (p : List Step)
    (agree : ∀ a ∈ p, e a.id = f a.id) : full e s p = full f s p := by
  induction p generalizing s with
  | nil => rfl
  | cons a p ih =>
    have same : incr e s a = incr f s a := by
      have hg : guard e s a = guard f s a := by
        unfold guard
        rw [agree a (by simp)]
      unfold incr
      rw [hg]
    simp only [full,same]
    cases incr f s a with
    | none => rfl
    | some u => exact ih u (fun b hb => agree b (by simp [hb]))

def Closes (s : S) : Prop := s.n = s.limit ∧ s.p = s.goal
theorem exactGoal (e : Bank) (s t : S) (a : Step)
    (h : incr e s a = some t) (done : t.n = t.limit) :
    t.p = s.goal ∧ t.goal = s.goal := by
  unfold incr at h
  split at h
  · rename_i w
    have g := (Bool.and_eq_true_iff.mp w).1
    unfold guard at g
    have last := of_decide_eq_true (Bool.and_eq_true_iff.mp g).2
    simp at h
    subst t
    exact ⟨last.resolve_left (fun k => k done), rfl⟩
  · contradiction

theorem certified (e : Bank) (s t : S) (a : Step) (p : List Step)
    (h : full e s (a :: p) = some t) (done : t.n = t.limit) :
    Closes t ∧ Same s.p s.goal := by
  induction p generalizing s a with
  | nil =>
    have oneStep : incr e s a = some t := by
      cases b : incr e s a <;> simp [full,b] at h ⊢ <;> exact h
    obtain ⟨b,c⟩ := exactGoal e s t a oneStep done
    have w := one e s t a oneStep
    rw [b] at w
    exact ⟨⟨done,b.trans c.symm⟩,w⟩
  | cons b p ih =>
    simp only [full] at h
    cases w : incr e s a with
    | none => simp [w] at h
    | some u =>
      rw [w] at h
      have q : full e u (b::p) = some t := h
      obtain ⟨cl,rel⟩ := ih u b q
      have eq : u.goal = s.goal := by
        unfold incr at w
        split at w
        · simp at w
          subst u
          rfl
        · contradiction
      rw [eq] at rel
      exact ⟨cl,fun d => (one e s u a w d).trans (rel d)⟩

#print axioms certified
#print axioms sound
#print axioms bisimulation
#print axioms nested
#print axioms library
end ProofWeight
