import UndecidableStandalone

/- The frame constructions of §§10–11. The input is an ODStruct as in
   the unchanged RCC5 module. No syntactic translation is assumed here. -/
open POFreeLift
namespace FO2Orders
variable {V : Type}

structure Strict (P : V → V → Prop) : Prop where
  irr : ∀ x, ¬ P x x
  trans : ∀ x y z, P x y → P y z → P x z

def common (P : V → V → Prop) (x y : V) :=
  ∃ z, (z = x ∨ P z x) ∧ (z = y ∨ P z y)

def absent (P : V → V → Prop) (h : Strict P) : ODStruct V where
  lt := P
  disj x y := ¬ common P x y
  ltIrr := h.irr
  ltTr := h.trans
  djSym _ _ no := fun ⟨w, hy, hx⟩ => no ⟨w, hx, hy⟩
  djIrr x no := no ⟨x, Or.inl rfl, Or.inl rfl⟩
  ltNotDj x _ lt no := no ⟨x, Or.inl rfl, Or.inr lt⟩
  djDown := by
    have chain : ∀ {x y z}, (x = y ∨ P x y) → (y = z ∨ P y z) → x = z ∨ P x z := by
      rintro x y z (rfl | xy) yz
      · exact yz
      rcases yz with rfl | yz
      · exact Or.inr xy
      exact Or.inr (h.trans _ _ _ xy yz)
    rintro x y xx yy no hx hy ⟨w, wx, wy⟩
    exact no ⟨w, chain wx hx, chain wy hy⟩

variable (O : ODStruct V)
abbrev Aug := Sum V {p : V × V // ¬ O.disj p.1 p.2}

def adjoin : Aug O → Aug O → Prop
  | .inl x, .inl y => O.lt x y
  | .inr p, .inl y => O.eta y p.val
  | _, .inr _ => False

theorem adjoin_strict : Strict (adjoin O) := by
  constructor
  · rintro (x | p)
    · exact O.ltIrr x
    · exact fun h => h
  · rintro (x | u) (y | v) (z | w) a b <;> simp only [adjoin] at *
    · exact O.ltTr _ _ _ a b
    · exact (O.eta_sub_iff y z).mpr (.inr b) _ a

/-- Evaluate the lower-bound test on the expanded universe. -/
theorem recover_lower (x y : V) :
    (absent (adjoin O) (adjoin_strict O)).disj (.inl x) (.inl y) ↔ O.disj x y := by
  change (¬ common (adjoin O) (.inl x) (.inl y)) ↔ O.disj x y
  constructor
  · intro no
    apply Classical.byContradiction
    intro nd
    exact no ⟨.inr ⟨(x,y), nd⟩, Or.inr ⟨nd, Or.inl (O.le_refl _)⟩,
      Or.inr ⟨nd, Or.inr (O.le_refl _)⟩⟩
  · rintro dj ⟨(z | p), hx, hy⟩
    · simp only [Sum.inl.injEq, adjoin] at hx hy
      exact O.djIrr z (O.djDown _ _ _ _ dj hx hy)
    · simp only [Sum.inr_ne_inl, false_or, adjoin] at hx hy
      exact (O.eta_disj_iff x y).mp dj _ ⟨hx,hy⟩

def mate : Sum V V → Sum V V
  | .inl x => .inr x
  | .inr x => .inl x

def double : Sum V V → Sum V V → Prop
  | .inl x, .inl y => O.lt x y
  | .inr x, .inr y => O.lt y x
  | .inl x, .inr y => O.disj x y
  | .inr _, .inl _ => False

theorem double_strict : Strict (double O) := by
  constructor
  · rintro (x | x) <;> exact O.ltIrr x
  · rintro (x | x) (y | y) (z | z) a b <;> simp only [double] at * <;> try contradiction
    · exact O.ltTr _ _ _ a b
    · exact O.djDown _ _ _ _ b (.inr a) (.inl rfl)
    · exact O.djDown _ _ _ _ a (.inl rfl) (.inr b)
    · exact O.ltTr _ _ _ b a

theorem reversal :
    (∀ x : Sum V V, mate (mate x) = x) ∧
    (∀ x, ¬ double O x (mate x) ∧ ¬ double O (mate x) x) ∧
    (∀ x y, double O x y ↔ double O (mate y) (mate x)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (x | x) <;> rfl
  · rintro (x | x) <;> simp [mate, double, O.djIrr]
  · rintro (x | x) (y | y) <;> try exact Iff.rfl
    exact ⟨O.djSym x y, O.djSym y x⟩

def guarded (P : V → V → Prop) (h : Strict P) (f : V → V)
    (g : ∀ x y, P x (f y) → x ≠ y ∧ P y (f x)) : ODStruct V where
  lt := P
  disj x y := P x (f y)
  ltIrr := h.irr
  ltTr := h.trans
  djSym x y e := (g x y e).2
  djIrr x e := (g x x e).1 rfl
  ltNotDj x y e d := (g x x (h.trans x y _ e (g x y d).2)).1 rfl
  djDown := by
    rintro x y xx yy d hx hy
    have dx : P xx (f y) := by
      rcases hx with rfl | hx
      · exact d
      · exact h.trans _ _ _ hx d
    rcases hy with rfl | hy
    · exact dx
    · exact (g _ _ (h.trans _ _ _ hy (g _ _ dx).2)).2

theorem mate_guard (x y : Sum V V) :
    double O x (mate y) → x ≠ y ∧ double O y (mate x) := by
  obtain ⟨inv, sep, rev⟩ := reversal O
  intro h
  have e := (rev _ _).mp h
  rw [inv] at e
  exact ⟨fun he => (sep y).1 (he ▸ h), e⟩

theorem recover_mate (x y : V) :
    (guarded (double O) (double_strict O) mate (mate_guard O)).disj
      (.inl x) (.inl y) ↔ O.disj x y := Iff.rfl

#print axioms absent
#print axioms adjoin_strict
#print axioms recover_lower
#print axioms double_strict
#print axioms reversal
#print axioms guarded
#print axioms mate_guard
#print axioms recover_mate
end FO2Orders
