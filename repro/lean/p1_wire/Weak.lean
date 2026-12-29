import Codec
namespace PW
variable {g : Env} {i : Nat} {c : Ctx} {t a v : E}

theorem preserveEntry (h : g[i]? = some (a,v)) (m : Env) :
    (g ++ m)[i]? = some (a,v) := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).choose]
  exact h

theorem Conv.weaken (h : Conv g t a) (m : Env) : Conv (g ++ m) t a := by
  induction h with
  | id => exact .id
  | sym _ ih => exact .sym ih
  | tr _ _ l r => exact .tr l r
  | cpi _ _ a b => exact .cpi a b
  | clam _ _ a b => exact .clam a b
  | cap _ _ f x => exact .cap f x
  | cs _ x => exact .cs x
  | cind _ _ _ _ p w f x => exact .cind p w f x
  | ceq _ _ _ a x y => exact .ceq a x y
  | crefl _ _ a x => exact .crefl a x
  | csub _ _ _ _ _ p x y h w => exact .csub p x y h w
  | beta => exact .beta
  | delta h => exact .delta (preserveEntry h m)
  | iz => exact .iz
  | isucc => exact .isucc
  | irefl => exact .irefl

theorem HasType.weaken (h : HasType g c t a) (m : Env) : HasType (g ++ m) c t a := by
  induction h with
  | sort h => exact .sort h
  | var h => exact .var h
  | con h => exact .con (preserveEntry h m)
  | pi _ s _ t a b => exact .pi a (s.weaken m) b (t.weaken m)
  | lam _ s _ a b => exact .lam a (s.weaken m) b
  | app _ s _ t f x => exact .app f (s.weaken m) x (t.weaken m)
  | nat => exact .nat
  | zero => exact .zero
  | succ _ s x => exact .succ x (s.weaken m)
  | ind _ sp _ sw _ sf _ sx p w f x =>
    exact .ind p (sp.weaken m) w (sw.weaken m) f (sf.weaken m) x (sx.weaken m)
  | eq _ s _ r _ t a x y => exact .eq a (s.weaken m) x (r.weaken m) y (t.weaken m)
  | refl _ s _ r a x => exact .refl a (s.weaken m) x (r.weaken m)
  | sub _ sp _ sx _ sy _ sh _ sw p x y ht w =>
    exact .sub p (sp.weaken m) x (sx.weaken m) y (sy.weaken m) ht (sh.weaken m) w (sw.weaken m)
  | cast _ _ s r v a => exact .cast v a (s.weaken m) (r.weaken m)

theorem storedBody (h : Valid g) (e : g[i]? = some (a,v)) : HasType g [] v a := by
  induction h with
  | empty => simp at e
  | @extend g b u _ ht ih =>
    rw [List.getElem?_append] at e
    split at e
    · exact (ih e).weaken _
    · cases hi : i - g.length with
      | zero =>
        rw [hi] at e
        simp at e
        obtain ⟨rfl,rfl⟩ := e
        exact ht.weaken _
      | succ j => simp [hi] at e

theorem reusableBody (h : Valid g) (e : g[i]? = some (a,v)) (m : Env) :
    HasType (g ++ m) [] v a ∧ HasType (g ++ m) c (.con i) a ∧ Conv (g ++ m) (.con i) v :=
  ⟨(storedBody h e).weaken m, reuse e m c, .delta (preserveEntry e m)⟩

theorem universal (g : Env) (c : Ctx) (t a : E) : check g c t a = .Accept → HasType g c t a :=
  sound g c t a 96
end PW
#print axioms PW.preserveEntry
#print axioms PW.Conv.weaken
#print axioms PW.HasType.weaken
#print axioms PW.storedBody
#print axioms PW.reusableBody
#print axioms PW.universal
