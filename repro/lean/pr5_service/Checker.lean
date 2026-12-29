import Format
namespace PW

inductive Verdict where
 | accept | badRule | uncertain | badFrame
 deriving DecidableEq, Repr

structure Side where
  length : Nat
  depth : Nat
  index : Nat
  gap : Int
  cross : Int
  header : Bool
  structureOK : Bool
  boundOK : Bool
  weightsOK : Bool

def release (s : Side) (consistent : Bool) : Verdict :=
  if !s.header || !s.structureOK then .badFrame
  else if !s.boundOK || s.length>255 || s.depth>254 || s.index>255 ||
          !s.weightsOK || s.cross≠0 || s.gap≤2 then .uncertain
  else if consistent then .accept else .badRule

abbrev Pair := Nat × Nat
def allowed (p : Pair) : Prop := p.1≤255 ∧ p.2≤255
def exact (p : Pair) : Bool := decide (p.1=p.2)
def delta (p : Pair) : Int := (p.1 : Int) - p.2
def rounded (i : Fin 8) (p : Pair) : Int :=
  let a := ((entry i.val (2*i.val)).getD 0) / 1024
  let b := ((entry i.val (2*i.val+1)).getD 0) / 1024
  bf (bf (a*bf p.1) + bf (b*bf p.2))
theorem taps : ∀ i : Fin 8, entry i.val (2*i.val)=some 1024 ∧
    entry i.val (2*i.val+1)=some (-1024) := by decide +kernel
theorem exactPath (i : Fin 8) (p : Pair) (ok : allowed p) :
    rounded i p = delta p := by
  unfold allowed at ok
  have a := integerExact (p.1 : Int) (by omega)
  have b := integerExact (p.2 : Int) (by omega)
  have c := integerExact (-(p.2 : Int)) (by omega)
  have h := taps i
  simp only [rounded,h.1,h.2,Option.getD,a,b]
  change bf (bf (1 * (p.1 : Int)) + bf (-1 * (p.2 : Int))) = _
  rw [Int.one_mul,Int.neg_mul,Int.one_mul,a,c,integerExact _ (by omega)]
  unfold delta
  omega

/-- In units of 1/1024. A total error of 511 is allowed, 512 can cause a tie. -/
def pass (n : Int) : Bool := decide (n.natAbs ≤ 512)
theorem sharpMargin (p : Pair) (e : Int) (h : e.natAbs < 512) :
    pass (1024*delta p + e) = exact p := by
  unfold pass delta exact
  simp only [decide_eq_decide]
  omega
theorem marginCliff : pass (1024*delta (255,254) - 512) = true ∧
    exact (255,254) = false := by decide +kernel

structure Wire where
  slot : Fin 8
  pair : Pair
  noise : Int
def safe (w : Wire) : Prop := allowed w.pair ∧ w.noise.natAbs < 512
def observed (w : Wire) := pass (1024*rounded w.slot w.pair + w.noise)
def valid (w : Wire) := exact w.pair
theorem block (w : Wire) (h : safe w) : observed w = valid w := by
  unfold observed valid
  rw [exactPath _ _ h.1,sharpMargin _ _ h.2]
theorem wireList (xs : List Wire) (h : ∀ w ∈ xs, safe w) :
    xs.all observed = xs.all valid := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.all_cons,List.all_cons,block x (h x (by simp)),
      ih (fun v hv => h v (by simp [hv]))]

theorem deployed (s : Side) (xs : List Wire)
    (h : s.boundOK = true → ∀ w ∈ xs, safe w) :
    release s (xs.all observed) = release s (xs.all valid) := by
  cases t : s.boundOK with
  | false => simp [release,t]
  | true => rw [wireList xs (h t)]

theorem guarded (s : Side) (b : Bool) (h : release s b = .accept) :
    s.header=true ∧ s.structureOK=true ∧ s.boundOK=true ∧ s.weightsOK=true ∧
    s.length≤255 ∧ s.depth≤254 ∧ s.index≤255 ∧ s.gap>2 ∧ s.cross=0 ∧ b=true := by
  simp [release] at h
  split at h <;> simp_all
  split at h <;> simp_all

/-- De Bruijn gathering and Horn constraints. The context is newest first. -/
structure Step where
  u : Nat
  v : Nat
  k : Nat
  claim : Nat
abbrev Rule := Nat × Nat × Nat
abbrev Context := List Nat

def lower (rs : List Rule) (goal : Nat) (c : Context) : List Step → Option (List Pair)
 | [] => none
 | s::ss => do
   let a ← c[s.u]?
   let b ← c[s.v]?
   let r ← rs[s.k]?
   let more ← if ss.isEmpty then some [] else lower rs goal (s.claim::c) ss
   return (a,r.1)::(b,r.2.1)::(s.claim,r.2.2)::(s.claim,if ss.isEmpty then goal else s.claim)::more

def deriv (rs : List Rule) (goal : Nat) (c : Context) : List Step → Prop
 | [] => False
 | s::ss => ∃ a b, c[s.u]? = some a ∧ c[s.v]? = some b ∧
     rs[s.k]? = some (a,b,s.claim) ∧
     (if ss.isEmpty then s.claim=goal else deriv rs goal (s.claim::c) ss)

theorem bridge (rs : List Rule) (goal : Nat) (c : Context) (ss : List Step) :
    ((lower rs goal c ss).map (fun x => x.all exact) = some true) ↔ deriv rs goal c ss := by
  induction ss generalizing c with
  | nil => simp [lower,deriv]
  | cons s ss ih =>
    cases h : c[s.u]? with
    | none => simp [lower,h,deriv]
    | some a =>
     cases j : c[s.v]? with
     | none => simp [lower,h,j,deriv]
     | some b =>
      cases k : rs[s.k]? with
      | none => simp [lower,h,j,k,deriv]
      | some r =>
        rcases r with ⟨x,y,z⟩
        by_cases e : ss.isEmpty = true
        · simp [lower,deriv,h,j,k,e,exact]; omega
        · have hh := ih (s.claim::c)
          cases t : lower rs goal (s.claim::c) ss with
          | none => simp [t] at hh; simp [lower,deriv,h,j,k,e,t,hh]
          | some rest =>
            simp [t] at hh
            simp only [lower,deriv,h,j,k,e,t,← hh]
            simp [exact]
            constructor
            · rintro ⟨h₁,h₂,h₃,h₄⟩
              exact ⟨⟨h₁.symm,h₂.symm,h₃.symm⟩,h₄⟩
            · rintro ⟨⟨h₁,h₂,h₃⟩,h₄⟩
              exact ⟨h₁.symm,h₂.symm,h₃.symm,h₄⟩

theorem hornSound (rs : List Rule) (g : Nat) (c : Context) (ss : List Step)
    (holds : Nat → Prop)
    (axioms : ∀ a ∈ c, holds a)
    (applyRule : ∀ a b z, (a,b,z) ∈ rs → holds a → holds b → holds z)
    (h : deriv rs g c ss) : holds g := by
  induction ss generalizing c with
  | nil => simp [deriv] at h
  | cons s ss ih =>
    rw [deriv] at h
    obtain ⟨a,b,ha,hb,hr,rest⟩ := h
    have z := applyRule a b s.claim (List.mem_of_getElem? hr)
      (axioms a (List.mem_of_getElem? ha)) (axioms b (List.mem_of_getElem? hb))
    split at rest
    · rw [← rest]; exact z
    · apply ih (s.claim :: c) _ rest
      intro v hv
      rcases List.mem_cons.mp hv with h | h
      · rw [h]; exact z
      · exact axioms v h

theorem noSpoof (s : Side) (xs : List Wire)
    (rs : List Rule) (g : Nat) (c : Context) (ss : List Step)
    (holds : Nat → Prop) (axioms : ∀ a ∈ c, holds a)
    (applyRule : ∀ a b z, (a,b,z) ∈ rs → holds a → holds b → holds z)
    (wiring : lower rs g c ss = some (xs.map Wire.pair))
    (cert : s.boundOK = true → ∀ w ∈ xs, safe w)
    (accept : release s (xs.all observed) = .accept) : holds g := by
  rw [deployed s xs cert] at accept
  have hh := guarded s _ accept
  apply hornSound rs g c ss holds axioms applyRule
  apply (bridge rs g c ss).mp
  rw [wiring]
  simp only [Option.map_some,List.all_map]
  have ok : xs.all valid = true := hh.2.2.2.2.2.2.2.2.2
  exact congrArg some ok
end PW
