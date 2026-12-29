import Checker
namespace S5
open PW

-- Bit patterns, rather than real-valued approximations.
abbrev Route := Fin 8 → Fin 256 × Fin 65536

theorem route_iff (a b : Route) :
    (∀ f : Route → Bool, f a = f b) ↔
    (∀ j, (a j).1=(b j).1 ∧ (a j).2=(b j).2) := by
  classical
  constructor
  · intro h
    have k := h (fun r => decide (a=r))
    have e : a=b := by simpa using k
    simp [e]
  · intro h f
    exact congrArg f (funext fun j => Prod.ext (h j).1 (h j).2)

-- The exact condition for a fixed suffix can be weaker than universal interface equality.
def indist {S Y : Type} (tail : S → Y) (x y : S) := tail x = tail y
theorem pullback {S U Y : Type} (tail : U → Y) (step : S → U) (x y : S) :
    indist (tail ∘ step) x y ↔ indist tail (step x) (step y) := Iff.rfl

theorem allSteps {A X : Type} (base edit : A → X → X) (x : X) (ops : List A)
    (ok : ∀ a ∈ ops, ∀ z, base a z = edit a z) :
    ops.foldl (fun z a => base a z) x = ops.foldl (fun z a => edit a z) x := by
  induction ops generalizing x with
  | nil => rfl
  | cons a as ih =>
    simp only [List.foldl_cons,ok a (by simp)]
    exact ih _ (fun j k => ok j (by simp [k]))

theorem reachable {X A : Type} (base edit : A → X → X) (x : X) (ops : List A)
    (ok : ∀ pre a post, ops=pre++a::post →
      let z := pre.foldl (fun y b => base b y) x
      base a z = edit a z) :
    ops.foldl (fun z a => base a z) x = ops.foldl (fun z a => edit a z) x := by
  induction ops generalizing x with
  | nil => rfl
  | cons a as ih =>
    have step : base a x = edit a x := ok [] a as rfl
    simp only [List.foldl_cons,← step]
    apply ih
    intro pre j post h
    exact ok (a::pre) j post (by simp [h])

theorem readOnly {I V Y : Type} (w v : I → V) (ids : List I)
    (same : ∀ i ∈ ids, w i=v i) (f : List V → Y) :
    f (ids.map w) = f (ids.map v) :=
  congrArg f (List.map_congr_left same)

theorem selectedOnly {E Y : Type} (e d : Fin 256 → E) (r s : Route)
    (same : r=s) (clean : ∀ i, e (r i).1=d (r i).1) (tail : Route → (Fin 8 → E) → Y) :
    tail r (fun i => e (r i).1) = tail s (fun i => d (s i).1) := by
  subst s
  exact congrArg (tail r) (funext clean)

-- Given a common tie order, the effective weight test is membership in the
-- very same final cell. z,z' are the actual input words to the last cast.
theorem cells {F : Type} (round : F → Fin 65536) (a b : Fin 8 → F)
    (i j : Fin 8 → Fin 256) :
    (fun k => (i k,round (a k))) = (fun k => (j k,round (b k))) ↔
    (∀ k, i k=j k ∧ round (a k)=round (b k)) := by
  constructor
  · intro h k
    exact Prod.mk.inj (congrFun h k)
  · intro h
    exact funext fun k => Prod.ext (h k).1 (h k).2

theorem denominator (m u v : Nat) (pos : 0<m) :
    m*u=m*v ↔ u=v := ⟨Nat.eq_of_mul_eq_mul_left pos,fun h => congrArg (m * ·) h⟩

-- Renormalization in exact arithmetic cancels the common factor by cross products.
theorem renorm (m s u v : Nat) :
    (m*u)*(s*v)=(m*v)*(s*u) := by
  simp only [Nat.mul_comm,Nat.mul_left_comm]

-- BF16 example in the specified binades. First scale is 1/1024 for the
-- largest mass and 1/2048 for its seven companions. Final scale is 1/1024.
def direct (d : Nat) := rn (3*1024) d
def rest (d : Nat) := rn (2*2048) d
def second (d : Nat) := rn (2*direct d*1024) (2*direct d+7*rest d)
theorem early : direct 20=154 ∧ rest 20=205 ∧ direct 21=146 ∧ rest 21=195 ∧
    second 20=181 ∧ second 21=180 ∧ rn (3*1024) 17=181 := by decide +kernel

-- A deterministic guard must test the old route too, or use a proof that it agrees.
def choose (clean : Bool) (a b : Route) : Route := if clean then a else b
theorem shield (a b : Route) : choose true a b=a := rfl

-- Real rational linear edits after clearing denominators. Each row is tested
-- separately. A functional with a nonzero effect on some vector has a witness.
def combination {V : Type} (plus : V → V → V) (scale : Int → V → V)
    (zero : V) (xs : List (Int × V)) :=
  xs.foldr (fun p v => plus (scale p.1 p.2) v) zero
theorem obstruction {V Y : Type} (plus : V → V → V) (scale : Int → V → V) (zero : V)
    (sites : V → Prop)
    (span : ∀ v, ∃ n : Int, n≠0 ∧ ∃ xs : List (Int × V), (∀ p ∈ xs, sites p.2) ∧
      combination plus scale zero xs=scale n v)
    (edit orig : V → Int)
    (add : ∀ u v, edit (plus u v)=edit u+edit v)
    (mul : ∀ n v, edit (scale n v)=n*edit v)
    (z : edit zero=0) (live : ∃ v, edit v ≠ 0)
    (suffix : V → Int → Y)
    (inj : ∀ x, sites x → ∀ a b, suffix x a = suffix x b → a=b) :
    ∃ x, sites x ∧ suffix x (orig x + edit x) ≠ suffix x (orig x) := by
  classical
  apply Classical.byContradiction
  intro quiet
  have vanish (x : V) (hx : sites x) : edit x=0 := by
    have e : suffix x (orig x + edit x) = suffix x (orig x) :=
      Classical.byContradiction (fun h => quiet ⟨x,hx,h⟩)
    have := inj x hx _ _ e
    omega
  obtain ⟨v,hv⟩ := live
  obtain ⟨n,hn,xs,clean,eq⟩ := span v
  have kill : edit (combination plus scale zero xs)=0 := by
    clear eq
    induction xs with
    | nil => exact z
    | cons p ps ih =>
      unfold combination at *
      simp only [List.foldr_cons,add,mul,vanish p.2 (clean p (by simp)),Int.mul_zero,Int.zero_add]
      exact ih (fun a b => clean a (by simp [b]))
  rw [eq,mul] at kill
  exact hv ((Int.mul_eq_mul_left_iff hn).mp (by simpa using kill))

-- Positive epsilon forbids distinct squared radii with equal normalized norm.
theorem radial (a b k : Nat) (hk : 0<k) (eq : a*(b+k)=b*(a+k)) : a=b := by
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_comm b a] at eq
  exact Nat.eq_of_mul_eq_mul_right hk (Nat.add_left_cancel eq)

theorem eps : (100 : Nat) * 1000000 = 100000000 ∧
    (1000 : Nat) * 100000 = 100000000 ∧ 0 < (1 : Nat) := by decide

-- Fixed E2M1 coefficient +2. UE4M3 steps around 1/2 have spacing 1/16 upward.
theorem scaleMid : rn 17 2=8 ∧ rn 19 2=10 ∧ nv 4 48=some 1024 ∧ nv 4 49=some 1152 :=
  by decide +kernel
end S5
