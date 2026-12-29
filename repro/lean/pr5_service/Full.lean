import Init
namespace Deep

inductive E where
  | sort (u : Nat)
  | v (i : Nat)
  | pi (a b : E)
  | lam (a b : E)
  | ap (f x : E)
  | nat
  | z
  | s (x : E)
  | ind (p w f x : E)
  | eq (a x y : E)
  | refl (a x : E)
  | sub (p x y h w : E)
  | con (i : Nat)
  deriving DecidableEq, Repr

abbrev Env := List (E × E)
abbrev Ctx := List E

def nodes : E → Nat
  | .sort _ => 1
  | .v _ => 1
  | .pi a b => 1 + nodes a  + nodes b
  | .lam a b => 1 + nodes a  + nodes b
  | .ap f x => 1 + nodes f  + nodes x
  | .nat => 1
  | .z => 1
  | .s x => 1 + nodes x
  | .ind p w f x => 1 + nodes p  + nodes w  + nodes f  + nodes x
  | .eq a x y => 1 + nodes a  + nodes x  + nodes y
  | .refl a x => 1 + nodes a  + nodes x
  | .sub p x y h w => 1 + nodes p  + nodes x  + nodes y  + nodes h  + nodes w
  | .con _ => 1

def shift (d : Nat) (c : Nat) : E → E
  | .sort u => .sort u
  | .v i => .v (if c ≤ i then i+d else i)
  | .pi a b => .pi (shift d c a) (shift d (c+1) b)
  | .lam a b => .lam (shift d c a) (shift d (c+1) b)
  | .ap f x => .ap (shift d c f) (shift d c x)
  | .nat => .nat
  | .z => .z
  | .s x => .s (shift d c x)
  | .ind p w f x => .ind (shift d c p) (shift d c w) (shift d c f) (shift d c x)
  | .eq a x y => .eq (shift d c a) (shift d c x) (shift d c y)
  | .refl a x => .refl (shift d c a) (shift d c x)
  | .sub p x y h w => .sub (shift d c p) (shift d c x) (shift d c y) (shift d c h) (shift d c w)
  | .con i => .con i

def inst (r : E) (c : Nat) : E → E
  | .sort u => .sort u
  | .v i => if i = c then shift c 0 r else .v (if c < i then i-1 else i)
  | .pi a b => .pi (inst r c a) (inst r (c+1) b)
  | .lam a b => .lam (inst r c a) (inst r (c+1) b)
  | .ap f x => .ap (inst r c f) (inst r c x)
  | .nat => .nat
  | .z => .z
  | .s x => .s (inst r c x)
  | .ind p w f x => .ind (inst r c p) (inst r c w) (inst r c f) (inst r c x)
  | .eq a x y => .eq (inst r c a) (inst r c x) (inst r c y)
  | .refl a x => .refl (inst r c a) (inst r c x)
  | .sub p x y h w => .sub (inst r c p) (inst r c x) (inst r c y) (inst r c h) (inst r c w)
  | .con i => .con i

def stepTy (p : E) : E :=
  .pi .nat (.pi (.ap (shift 1 0 p) (.v 0)) (.ap (shift 2 0 p) (.s (.v 1))))

def lev (i j : Nat) := if j = 0 then 0 else max i j

inductive Conv (g : Env) : E → E → Prop where
  | id : Conv g x x
  | sym : Conv g x y → Conv g y x
  | tr : Conv g x y → Conv g y z → Conv g x z


  | cpi : Conv g a a' → Conv g b b' → Conv g (.pi a b) (.pi a' b')
  | clam : Conv g a a' → Conv g b b' → Conv g (.lam a b) (.lam a' b')
  | cap : Conv g f f' → Conv g x x' → Conv g (.ap f x) (.ap f' x')


  | cs : Conv g x x' → Conv g (.s x) (.s x')
  | cind : Conv g p p' → Conv g w w' → Conv g f f' → Conv g x x' → Conv g (.ind p w f x) (.ind p' w' f' x')
  | ceq : Conv g a a' → Conv g x x' → Conv g y y' → Conv g (.eq a x y) (.eq a' x' y')
  | crefl : Conv g a a' → Conv g x x' → Conv g (.refl a x) (.refl a' x')
  | csub : Conv g p p' → Conv g x x' → Conv g y y' → Conv g h h' → Conv g w w' → Conv g (.sub p x y h w) (.sub p' x' y' h' w')

  | beta : Conv g (.ap (.lam a b) x) (inst x 0 b)
  | delta : g[i]? = some (a,v) → Conv g (.con i) v
  | iz : Conv g (.ind p w f .z) w
  | isucc : Conv g (.ind p w f (.s x)) (.ap (.ap f x) (.ind p w f x))
  | irefl : Conv g (.sub p x y (.refl a r) w) w

inductive HasType (g : Env) : Ctx → E → E → Prop where
  | sort : u ≤ 2 → HasType g c (.sort u) (.sort (u+1))
  | var : c[i]? = some a → HasType g c (.v i) (shift (i+1) 0 a)
  | con : g[i]? = some (a,v) → HasType g c (.con i) a
  | pi : HasType g c a ta → Conv g ta (.sort i) →
      HasType g (a::c) b tb → Conv g tb (.sort j) →
      HasType g c (.pi a b) (.sort (lev i j))
  | lam : HasType g c a ta → Conv g ta (.sort i) → HasType g (a::c) b tb →
      HasType g c (.lam a b) (.pi a tb)
  | app : HasType g c f tf → Conv g tf (.pi a b) → HasType g c x tx → Conv g tx a →
      HasType g c (.ap f x) (inst x 0 b)
  | nat : HasType g c .nat (.sort 1)
  | zero : HasType g c .z .nat
  | succ : HasType g c x t → Conv g t .nat → HasType g c (.s x) .nat
  | ind : HasType g c p tp → Conv g tp (.pi .nat (.sort i)) →
      HasType g c w tw → Conv g tw (.ap p .z) → HasType g c f tf → Conv g tf (stepTy p) →
      HasType g c x tx → Conv g tx .nat → HasType g c (.ind p w f x) (.ap p x)
  | eq : HasType g c a ta → Conv g ta (.sort i) → HasType g c x tx → Conv g tx a →
      HasType g c y ty → Conv g ty a → HasType g c (.eq a x y) (.sort 0)
  | refl : HasType g c a ta → Conv g ta (.sort i) → HasType g c x tx → Conv g tx a →
      HasType g c (.refl a x) (.eq a x x)
  | sub : HasType g c p tp → Conv g tp (.pi a (.sort i)) →
      HasType g c x tx → Conv g tx a → HasType g c y ty → Conv g ty a →
      HasType g c h th → Conv g th (.eq a x y) → HasType g c w tw → Conv g tw (.ap p x) →
      HasType g c (.sub p x y h w) (.ap p y)
  | cast : HasType g c e t → HasType g c a ta → Conv g ta (.sort i) → Conv g t a →
      HasType g c e a

inductive Valid : Env → Prop where
  | empty : Valid []
  | extend : Valid g → HasType g [] v a → Valid (g ++ [(a,v)])

inductive Fault where
  | bad (code : Nat)
  | inc (code : Nat)

inductive Verdict where
  | Accept
  | Reject (code step : Nat)
  | Inconclusive (code : Nat)
  deriving DecidableEq, Repr

abbrev M := StateT Nat (Except Fault)

def tick (e : E) : M Unit := do
  let left ← get
  if left = 0 then throw (.inc 2)
  if nodes e > 4096 then throw (.inc 3)
  set (left-1)

abbrev Red (g : Env) (x : E) := {y : E // Conv g x y}

def whnf (g : Env) : Nat → (x : E) → M (Red g x)
  | 0, _ => throw (.inc 1)
  | n+1, e => tick e *> (match (motive := ∀ v : E, M (Red g v)) e with
    | .con i => do
      match h : g[i]? with
      | none => throw (.bad 2)
      | some (_,v) =>
        let ⟨r,t⟩ ← whnf g n v
        return ⟨r, .tr (.delta h) t⟩
    | .ap f x => do
      let ⟨f',hf⟩ ← whnf g n f
      match h : f' with
      | .lam a b =>
        let ⟨r,t⟩ ← whnf g n (inst x 0 b)
        return ⟨r, .tr (.cap (h ▸ hf : Conv g f (.lam a b)) .id) (.tr .beta t)⟩
      | _ => return ⟨.ap f' x, .cap hf .id⟩
    | .ind p w f x => do
      let ⟨x',hx⟩ ← whnf g n x
      match h : x' with
      | .z =>
        let ⟨r,t⟩ ← whnf g n w
        return ⟨r, .tr (.cind .id .id .id (h ▸ hx : Conv g x .z)) (.tr .iz t)⟩
      | .s a =>
        let ⟨r,t⟩ ← whnf g n (.ap (.ap f a) (.ind p w f a))
        return ⟨r, .tr (.cind .id .id .id (h ▸ hx : Conv g x (.s a))) (.tr .isucc t)⟩
      | _ => return ⟨.ind p w f x', .cind .id .id .id hx⟩
    | .sub p x y h w => do
      let ⟨h',hh⟩ ← whnf g n h
      match he : h' with
      | .refl a u =>
        let ⟨r,t⟩ ← whnf g n w
        return ⟨r, .tr (.csub .id .id .id (he ▸ hh : Conv g h (.refl a u)) .id) (.tr .irefl t)⟩
      | _ => return ⟨.sub p x y h' w, .csub .id .id .id hh .id⟩
    | x => pure ⟨x,.id⟩)

def descend (g : Env) (go : (x : E) → M (Red g x)) : (e : E) → M (Red g e)


  | .pi a b => do
    let ⟨a',qa⟩ ← go a
    let ⟨b',qb⟩ ← go b
    return ⟨.pi a' b', .cpi qa qb⟩
  | .lam a b => do
    let ⟨a',qa⟩ ← go a
    let ⟨b',qb⟩ ← go b
    return ⟨.lam a' b', .clam qa qb⟩
  | .ap f x => do
    let ⟨f',qf⟩ ← go f
    let ⟨x',qx⟩ ← go x
    return ⟨.ap f' x', .cap qf qx⟩


  | .s x => do
    let ⟨x',qx⟩ ← go x
    return ⟨.s x', .cs qx⟩
  | .ind p w f x => do
    let ⟨p',qp⟩ ← go p
    let ⟨w',qw⟩ ← go w
    let ⟨f',qf⟩ ← go f
    let ⟨x',qx⟩ ← go x
    return ⟨.ind p' w' f' x', .cind qp qw qf qx⟩
  | .eq a x y => do
    let ⟨a',qa⟩ ← go a
    let ⟨x',qx⟩ ← go x
    let ⟨y',qy⟩ ← go y
    return ⟨.eq a' x' y', .ceq qa qx qy⟩
  | .refl a x => do
    let ⟨a',qa⟩ ← go a
    let ⟨x',qx⟩ ← go x
    return ⟨.refl a' x', .crefl qa qx⟩
  | .sub p x y h w => do
    let ⟨p',qp⟩ ← go p
    let ⟨x',qx⟩ ← go x
    let ⟨y',qy⟩ ← go y
    let ⟨h',qh⟩ ← go h
    let ⟨w',qw⟩ ← go w
    return ⟨.sub p' x' y' h' w', .csub qp qx qy qh qw⟩

  | x => pure ⟨x,.id⟩

def nf (g : Env) : Nat → (e : E) → M (Red g e)
  | 0, _ => throw (.inc 1)
  | n+1, e => do
    let ⟨v,h⟩ ← whnf g (n+1) e
    let ⟨r,t⟩ ← descend g (nf g n) v
    if nodes r > 4096 then throw (.inc 3)
    return ⟨r,.tr h t⟩

def defEq (g : Env) (n : Nat) (a b : E) (code : Nat) : M (PLift (Conv g a b)) := do
  if h : a = b then return ⟨h ▸ Conv.id⟩
  let ⟨x,hx⟩ ← nf g n a
  let ⟨y,hy⟩ ← nf g n b
  if h : x = y then return ⟨.tr hx (.sym (h.symm ▸ hy : Conv g b x))⟩
  throw (.bad code)

def asSort (g : Env) (n : Nat) (a : E) : M {i : Nat // Conv g a (.sort i)} := do
  let ⟨r,t⟩ ← whnf g n a
  match h : r with
  | .sort i => return ⟨i,h ▸ t⟩
  | _ => throw (.bad 3)

def asPi (g : Env) (n : Nat) (a : E) : M {p : E × E // Conv g a (.pi p.1 p.2)} := do
  let ⟨r,t⟩ ← whnf g n a
  match h : r with
  | .pi x y => return ⟨(x,y),h ▸ t⟩
  | _ => throw (.bad 4)

def infer (g : Env) : Nat → (c : Ctx) → (e : E) → M {a : E // HasType g c e a}
  | 0, _, _ => throw (.inc 1)
  | n+1, c, e => tick e *> (match (motive := ∀ v : E, M {a : E // HasType g c v a}) e with
    | .sort u =>
      if h : u ≤ 2 then pure ⟨.sort (u+1),.sort h⟩ else throw (.bad 5)
    | .v i =>
      match h : c[i]? with
      | none => throw (.bad 1)
      | some a => pure ⟨shift (i+1) 0 a,.var h⟩
    | .con i =>
      match h : g[i]? with
      | none => throw (.bad 2)
      | some (a,_) => pure ⟨a,.con h⟩
    | .pi a b => do
      let ⟨ta,ha⟩ ← infer g n c a
      let ⟨i,sa⟩ ← asSort g n ta
      let ⟨tb,hb⟩ ← infer g n (a::c) b
      let ⟨j,sb⟩ ← asSort g n tb
      return ⟨.sort (lev i j), .pi ha sa hb sb⟩
    | .lam a b => do
      let ⟨ta,ha⟩ ← infer g n c a
      let ⟨_,sa⟩ ← asSort g n ta
      let ⟨tb,hb⟩ ← infer g n (a::c) b
      return ⟨.pi a tb,.lam ha sa hb⟩
    | .ap f x => do
      let ⟨tf,hf⟩ ← infer g n c f
      let ⟨p,hp⟩ ← asPi g n tf
      let ⟨tx,hx⟩ ← infer g n c x
      let ⟨h⟩ ← defEq g n tx p.1 6
      return ⟨inst x 0 p.2,.app hf hp hx h⟩
    | .nat => pure ⟨.sort 1,.nat⟩
    | .z => pure ⟨.nat,.zero⟩
    | .s x => do
      let ⟨tx,hx⟩ ← infer g n c x
      let ⟨h⟩ ← defEq g n tx .nat 7
      return ⟨.nat,.succ hx h⟩
    | .ind p w f x => do
      let ⟨tp,hp⟩ ← infer g n c p
      let ⟨ab,h⟩ ← asPi g n tp
      let ⟨d⟩ ← defEq g n ab.1 .nat 8
      let ⟨_,b⟩ ← asSort g n ab.2
      let ⟨tw,hw⟩ ← infer g n c w
      let ⟨dw⟩ ← defEq g n tw (.ap p .z) 9
      let ⟨tf,hf⟩ ← infer g n c f
      let ⟨df⟩ ← defEq g n tf (stepTy p) 10
      let ⟨tx,hx⟩ ← infer g n c x
      let ⟨dx⟩ ← defEq g n tx .nat 11
      return ⟨.ap p x,.ind hp (.tr h (.cpi d b)) hw dw hf df hx dx⟩
    | .eq a x y => do
      let ⟨ta,ha⟩ ← infer g n c a
      let ⟨_,sa⟩ ← asSort g n ta
      let ⟨tx,hx⟩ ← infer g n c x
      let ⟨dx⟩ ← defEq g n tx a 12
      let ⟨ty,hy⟩ ← infer g n c y
      let ⟨dy⟩ ← defEq g n ty a 12
      return ⟨.sort 0,.eq ha sa hx dx hy dy⟩
    | .refl a x => do
      let ⟨ta,ha⟩ ← infer g n c a
      let ⟨_,sa⟩ ← asSort g n ta
      let ⟨tx,hx⟩ ← infer g n c x
      let ⟨dx⟩ ← defEq g n tx a 13
      return ⟨.eq a x x,.refl ha sa hx dx⟩
    | .sub p x y h w => do
      let ⟨tp,hp⟩ ← infer g n c p
      let ⟨ab,t⟩ ← asPi g n tp
      let ⟨_,b⟩ ← asSort g n ab.2
      let ⟨tx,hx⟩ ← infer g n c x
      let ⟨dx⟩ ← defEq g n tx ab.1 14
      let ⟨ty,hy⟩ ← infer g n c y
      let ⟨dy⟩ ← defEq g n ty ab.1 14
      let ⟨th,hh⟩ ← infer g n c h
      let ⟨dh⟩ ← defEq g n th (.eq ab.1 x y) 15
      let ⟨tw,hw⟩ ← infer g n c w
      let ⟨dw⟩ ← defEq g n tw (.ap p x) 16
      return ⟨.ap p y,.sub hp (.tr t (.cpi .id b)) hx dx hy dy hh dh hw dw⟩)

def cert (g : Env) (c : Ctx) (v a : E) (fuel : Nat) : M (PLift (HasType g c v a)) := do
  let ⟨ta,ha⟩ ← infer g fuel c a
  let ⟨_,sa⟩ ← asSort g fuel ta
  let ⟨tv,hv⟩ ← infer g fuel c v
  let ⟨d⟩ ← defEq g fuel tv a 17
  return ⟨.cast hv ha sa d⟩

def failV (k : Nat) : Fault → Verdict
  | .bad code => .Reject code k
  | .inc code => .Inconclusive code

def verdictOf {α : Type} (k : Nat) : Except Fault α → Verdict
  | .ok _ => .Accept
  | .error e => failV k e

def runCert (g : Env) (c : Ctx) (v a : E) (n : Nat) :=
  (cert g c v a n).run 100000

def check (g : Env) (c : Ctx) (v a : E) (fuel : Nat := 96) : Verdict :=
  verdictOf 0 (runCert g c v a fuel)

theorem got {α : Type} {k : Nat} {r : Except Fault α} (h : verdictOf k r = .Accept) :
    Nonempty α := by
  cases r with
  | ok a => exact ⟨a⟩
  | error e => cases e <;> cases h

theorem sound (g : Env) (c : Ctx) (v a : E) (n : Nat) :
    check g c v a n = .Accept → HasType g c v a := by
  intro h
  obtain ⟨⟨⟨ht⟩,_⟩⟩ := got (r := runCert g c v a n) (k := 0) h
  exact ht

theorem addLemma (ok : Valid g) (h : check g [] v a n = .Accept) :
    Valid (g ++ [(a,v)]) :=
  .extend ok (sound g [] v a n h)

theorem reuse {g : Env} {i : Nat} (h : g[i]? = some (a,v)) (more : Env) (c : Ctx) :
    HasType (g ++ more) c (.con i) a := by
  apply HasType.con (v := v)
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).choose]
  exact h

end Deep
#print axioms Deep.sound
#print axioms Deep.addLemma
#print axioms Deep.reuse
