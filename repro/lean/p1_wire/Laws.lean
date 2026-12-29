import Codec
namespace PW.Laws
variable {g more : Env} {c : Ctx} {i n : Nat} {a b d p w f v x y : E}
variable {ps : List Page} {pg : Page} {bytes : ByteArray}
theorem combine (h : Conv g a b) (k : Conv g b d) : Conv g a d := .tr h k
theorem reversed (h : Conv g a b) : Conv g b a := .sym h
theorem beta (a b x : E) : Conv g (.ap (.lam a b) x) (inst x 0 b) := .beta
theorem delta (h : g[i]? = some (a,v)) : Conv g (.con i) v := .delta h
theorem base (p w f : E) : Conv g (.ind p w f .z) w := .iz
theorem recursive (p w f x : E) : Conv g (.ind p w f (.s x)) (.ap (.ap f x) (.ind p w f x)) := .isucc
theorem transport (p x y a v w : E) : Conv g (.sub p x y (.refl a v) w) w := .irefl
theorem underBinder (h : Conv g a b) : Conv g (.lam d a) (.lam d b) := .clam .id h
theorem piHead (h : Conv g a b) : Conv g (.pi a d) (.pi b d) := .cpi h .id
theorem bothSides (h : Conv g a b) : Conv g (.eq d a a) (.eq d b b) := .ceq .id h h
theorem liftSucc (h : Conv g a b) : Conv g (.s a) (.s b) := .cs h
theorem liftApp (h : Conv g a b) : Conv g (.ap a d) (.ap b d) := .cap h .id
theorem changeMotive (h : Conv g a b) : Conv g (.ind a w f v) (.ind b w f v) := .cind h .id .id .id
theorem changeProof (h : Conv g a b) : Conv g (.sub p x y a w) (.sub p x y b w) := .csub .id .id .id h .id
theorem varLift (h : c[i]? = some a) : HasType g c (.v i) (shift (i+1) 0 a) := .var h
theorem constant (h : g[i]? = some (a,v)) : HasType g c (.con i) a := .con h
theorem natType : HasType g c .nat (.sort 1) := .nat
theorem natZero : HasType g c .z .nat := .zero
theorem natSucc (h : HasType g c x .nat) : HasType g c (.s x) .nat := .succ h .id
theorem natSelf (h : HasType g c x .nat) : HasType g c (.refl .nat x) (.eq .nat x x) := .refl .nat .id h .id
theorem natEquality (h : HasType g c x .nat) (k : HasType g c y .nat) : HasType g c (.eq .nat x y) (.sort 0) := .eq .nat .id h .id k .id
theorem natArrow (h : HasType g (.nat::c) x a) : HasType g c (.lam .nat x) (.pi .nat a) := .lam .nat .id h
theorem natApp (h : HasType g c f (.pi .nat a)) : HasType g c (.ap f .z) (inst .z 0 a) := .app h .id .zero .id
theorem natPi (h : HasType g (.nat::c) a (.sort 0)) : HasType g c (.pi .nat a) (.sort 0) := .pi .nat .id h .id
theorem natCast (h : HasType g c x a) (k : Conv g a .nat) : HasType g c x .nat := .cast h .nat .id k
theorem firstLemma (h : HasType [] [] v a) : Valid [(a,v)] := .extend .empty h
theorem closedSound (h : check g [] v a n = .Accept) : HasType g [] v a := sound g [] v a n h
theorem extension (h : Valid g) (k : check g [] v a n = .Accept) : Valid (g ++ [(a,v)]) := addLemma h k
theorem prefixStable (h : g[i]? = some (a,v)) : HasType (g ++ more) c (.con i) a := reuse h more c
theorem goodBatch (h : Chain [] ps) : Valid (grow [] ps) := grown h .empty
theorem firstPage (h : Chain g [pg]) : HasType g [] pg.term pg.ty := by cases h with | push ht _ => exact ht
theorem packetValid (h : packet bytes = .Accept) : ∃ p ps, parse bytes = .ok (p::ps) ∧ Chain [] (p::ps) ∧ Valid (grow [] (p::ps)) := packetSound bytes h
theorem liftZero : shift 1 0 (.v 0) = .v 1 := rfl
theorem dropOne : inst .nat 0 (.v 2) = .v 1 := rfl
theorem underLam : inst (.v 0) 0 (.lam .nat (.v 1)) = .lam .nat (.v 1) := rfl
theorem protectBound : inst .z 0 (.pi .nat (.v 0)) = .pi .nat (.v 0) := rfl
theorem propLevel : lev 2 0 = 0 := rfl
theorem stepLevel : lev 1 2 = 2 := rfl
theorem impredicative : HasType g c (.pi (.sort 1) (.eq .nat .z .z)) (.sort 0) := .pi (.sort (by decide)) .id (.eq .nat .id .zero .id .zero .id) .id
theorem sortBound : HasType g c (.sort 2) (.sort 3) := .sort (by decide)
end PW.Laws
#print axioms PW.Laws.combine
#print axioms PW.Laws.reversed
#print axioms PW.Laws.beta
#print axioms PW.Laws.delta
#print axioms PW.Laws.base
#print axioms PW.Laws.recursive
#print axioms PW.Laws.transport
#print axioms PW.Laws.underBinder
#print axioms PW.Laws.piHead
#print axioms PW.Laws.bothSides
#print axioms PW.Laws.liftSucc
#print axioms PW.Laws.liftApp
#print axioms PW.Laws.changeMotive
#print axioms PW.Laws.changeProof
#print axioms PW.Laws.varLift
#print axioms PW.Laws.constant
#print axioms PW.Laws.natType
#print axioms PW.Laws.natZero
#print axioms PW.Laws.natSucc
#print axioms PW.Laws.natSelf
#print axioms PW.Laws.natEquality
#print axioms PW.Laws.natArrow
#print axioms PW.Laws.natApp
#print axioms PW.Laws.natPi
#print axioms PW.Laws.natCast
#print axioms PW.Laws.firstLemma
#print axioms PW.Laws.closedSound
#print axioms PW.Laws.extension
#print axioms PW.Laws.prefixStable
#print axioms PW.Laws.goodBatch
#print axioms PW.Laws.firstPage
#print axioms PW.Laws.packetValid
#print axioms PW.Laws.liftZero
#print axioms PW.Laws.dropOne
#print axioms PW.Laws.underLam
#print axioms PW.Laws.protectBound
#print axioms PW.Laws.propLevel
#print axioms PW.Laws.stepLevel
#print axioms PW.Laws.impredicative
#print axioms PW.Laws.sortBound
