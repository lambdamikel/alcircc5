import UndecidableStandalone
/-!
# The definitions of the 2003 report, and why they are the ones used in the proof

M. Wessel, "Qualitative Spatial Reasoning with the ALCI_RCC Family: First Results and Unanswered
Questions", FBI-HH-M-324/03, University of Hamburg, 2002/2003 (`papers/report7.pdf`).

First the report's Definitions 1, 3 and 4 for ALCI_RCC5 with strong EQ, as they are printed: full
negation, five separate relations with frame conditions, a concept is satisfiable if its
extension is not empty.  One slip is corrected: the converse condition is printed as
R = (inv(S))⁻¹ iff R = inv(S), and is meant as R = S⁻¹ for R = inv(S).  Then the proof that they agree with `Satisfiable` and `FinSatisfiable`
of the undecidability proof, and the two theorems in the report's own terms.
-/
namespace Report2003
open POFreeLift POFreeLift.Atom

/-- Definition 1 (p. 11): concept names, ¬C, C ⊓ D, C ⊔ D, ∃R.C, ∀R.C. -/
inductive Conc
  | name (a : Nat)
  | not (c : Conc)
  | and (c d : Conc)
  | or (c d : Conc)
  | ex (r : Atom) (c : Conc)
  | all (r : Atom) (c : Conc)

/-- The function `inv` (p. 12). -/
def inv : Atom → Atom
  | dr => dr | po => po | eq => eq | ppi => pp | pp => ppi

/-- The RCC5 table (p. 14), row by row as printed: the row is T(b,c), the columns are S(a,b) in
    the order DR, PO, EQ, PPI, PP.  `row T` lists the five entries. -/
def row : Atom → List (List Atom)
  | dr  => [[dr, po, eq, ppi, pp], [dr, po, ppi],         [dr],  [dr, po, ppi],     [dr]]
  | po  => [[dr, po, pp],          [dr, po, eq, ppi, pp], [po],  [po, ppi],         [dr, po, pp]]
  | eq  => [[dr],                  [po],                  [eq],  [ppi],             [pp]]
  | pp  => [[dr, po, pp],          [po, pp],              [pp],  [po, eq, pp, ppi], [pp]]
  | ppi => [[dr],                  [dr, po, ppi],         [ppi], [ppi],             [dr, po, eq, ppi, pp]]

def col : Atom → Nat
  | dr => 0 | po => 1 | eq => 2 | ppi => 3 | pp => 4

/-- the entry for S(a,b) and T(b,c) -/
def entry (S T : Atom) : List Atom := (row T).getD (col S) []

/-- Definition 3 (p. 16): a domain, a subset for every concept name, a relation for every role. -/
structure Interpretation where
  Δ : Type
  name : Nat → Δ → Prop
  role : Atom → Δ → Δ → Prop

/-- The extension of a concept (p. 16). -/
def ext (I : Interpretation) : Conc → I.Δ → Prop
  | .name a => I.name a
  | .not c => fun i => ¬ ext I c i
  | .and c d => fun i => ext I c i ∧ ext I d i
  | .or c d => fun i => ext I c i ∨ ext I d i
  | .ex R c => fun i => ∃ j, ext I c j ∧ I.role R i j
  | .all R c => fun i => ∀ j, I.role R i j → ext I c j

/-- The frame conditions (pp. 16–17), with the strong EQ-semantics. -/
structure FrameConditions (I : Interpretation) : Prop where
  oneCluster : ∀ x y, ∃ R, I.role R x y
  converse : ∀ R S, R = inv S → ∀ x y, I.role R x y ↔ I.role S y x
  composition : ∀ S T x y z, I.role S x y → I.role T y z → ∃ R, R ∈ entry S T ∧ I.role R x z
  disjointness : ∀ R S, R ≠ S → ∀ x y, ¬ (I.role R x y ∧ I.role S x y)
  strongEQ : ∀ x y, I.role eq x y ↔ x = y

/-- Definitions 3 and 4 (pp. 17–18): C has a model, that is, its extension is not empty. -/
def Satisfiable (C : Conc) : Prop :=
  ∃ I : Interpretation, FrameConditions I ∧ ∃ i, ext I C i

/-- The same with a finite domain (the question of Section 5.2, p. 48). -/
def FinSatisfiable (C : Conc) : Prop :=
  ∃ I : Interpretation, FrameConditions I ∧ (∃ l : List I.Δ, ∀ i, i ∈ l) ∧ ∃ i, ext I C i

/-! ## The comparison -/

theorem inv_eq (R : Atom) : inv R = conv R := by cases R <;> rfl

/-- The printed table and the table of the proof have the same entries. -/
theorem table_eq (S T R : Atom) : R ∈ entry S T ↔ R ∈ comp S T := by
  cases S <;> cases T <;> cases R <;> decide

/-- Negation normal form (Definition 2, p. 15); `true` keeps the sign, `false` negates. -/
def nnf : Bool → Conc → Concept
  | true, .name a => .atom a
  | false, .name a => .natom a
  | b, .not c => nnf (!b) c
  | true, .and c d => .and (nnf true c) (nnf true d)
  | false, .and c d => .or (nnf false c) (nnf false d)
  | true, .or c d => .or (nnf true c) (nnf true d)
  | false, .or c d => .and (nnf false c) (nnf false d)
  | true, .ex r c => .ex r (nnf true c)
  | false, .ex r c => .all r (nnf false c)
  | true, .all r c => .all r (nnf true c)
  | false, .all r c => .ex r (nnf false c)

/-- The other way: ⊤ and ⊥ are the abbreviations of p. 11. -/
def back : Concept → Conc
  | .top => .or (.name 0) (.not (.name 0))
  | .bot => .and (.name 0) (.not (.name 0))
  | .atom a => .name a
  | .natom a => .not (.name a)
  | .and c d => .and (back c) (back d)
  | .or c d => .or (back c) (back d)
  | .ex r c => .ex r (back c)
  | .all r c => .all r (back c)

/-- one function instead of five relations -/
noncomputable def toInterp {I : Interpretation} (h : FrameConditions I) : Interp I.Δ :=
  ⟨fun _ => True, fun x y => Classical.choose (h.oneCluster x y), I.name⟩

theorem rho_iff {I : Interpretation} (h : FrameConditions I) (x y : I.Δ) (R : Atom) :
    (toInterp h).rho x y = R ↔ I.role R x y := by
  have hc : I.role ((toInterp h).rho x y) x y := Classical.choose_spec (h.oneCluster x y)
  constructor
  · intro e; rw [← e]; exact hc
  · intro hR
    exact Classical.byContradiction fun hne => h.disjointness _ _ hne x y ⟨hc, hR⟩

theorem toInterp_rcc5 {I : Interpretation} (h : FrameConditions I) : RCC5Interp (toInterp h) where
  refl_eq x _ := (rho_iff h x x eq).mpr ((h.strongEQ x x).mpr rfl)
  eq_id x y _ _ e := (h.strongEQ x y).mp ((rho_iff h x y eq).mp e)
  conv_ x y _ _ := by
    refine (rho_iff h y x _).mpr ?_
    exact (h.converse _ ((toInterp h).rho x y) (inv_eq _).symm y x).mpr ((rho_iff h x y _).mp rfl)
  comp_ x y z _ _ _ := by
    obtain ⟨R, hR, hr⟩ := h.composition _ _ x y z ((rho_iff h x y _).mp rfl) ((rho_iff h y z _).mp rfl)
    rw [(rho_iff h x z R).mpr hr]
    exact (table_eq _ _ _).mp hR

theorem sat_nnf {I : Interpretation} (h : FrameConditions I) (C : Conc) : ∀ x,
    (sat (toInterp h) x (nnf true C) ↔ ext I C x) ∧ (sat (toInterp h) x (nnf false C) ↔ ¬ ext I C x) := by
  induction C with
  | name a => intro x; exact ⟨Iff.rfl, Iff.rfl⟩
  | not c ih => intro x; exact ⟨(ih x).2, (ih x).1.trans Classical.not_not.symm⟩
  | and c d ihc ihd =>
      intro x
      exact ⟨and_congr (ihc x).1 (ihd x).1, (or_congr (ihc x).2 (ihd x).2).trans Classical.not_and_iff_not_or_not.symm⟩
  | or c d ihc ihd =>
      intro x
      exact ⟨or_congr (ihc x).1 (ihd x).1, (and_congr (ihc x).2 (ihd x).2).trans not_or.symm⟩
  | ex R c ih =>
      intro x
      constructor
      · constructor
        · rintro ⟨y, _, hr, hs⟩; exact ⟨y, (ih y).1.mp hs, (rho_iff h x y R).mp hr⟩
        · rintro ⟨y, hs, hr⟩; exact ⟨y, trivial, (rho_iff h x y R).mpr hr, (ih y).1.mpr hs⟩
      · constructor
        · rintro ha ⟨y, hs, hr⟩; exact (ih y).2.mp (ha y trivial ((rho_iff h x y R).mpr hr)) hs
        · intro hn y _ hr; exact (ih y).2.mpr fun hs => hn ⟨y, hs, (rho_iff h x y R).mp hr⟩
  | all R c ih =>
      intro x
      constructor
      · constructor
        · intro ha y hr; exact (ih y).1.mp (ha y trivial ((rho_iff h x y R).mpr hr))
        · intro ha y _ hr; exact (ih y).1.mpr (ha y ((rho_iff h x y R).mp hr))
      · constructor
        · rintro ⟨y, _, hr, hs⟩ ha; exact (ih y).2.mp hs (ha y ((rho_iff h x y R).mp hr))
        · intro hn
          refine Classical.byContradiction fun hne => hn fun y hr => ?_
          exact Classical.byContradiction fun hc =>
            hne ⟨y, trivial, (rho_iff h x y R).mpr hr, (ih y).2.mpr hc⟩

/-- five relations instead of one function; the domain is the set of elements in `dom` -/
def ofInterp {α : Type} (J : Interp α) : Interpretation :=
  ⟨{x : α // J.dom x}, fun a x => J.val a x.1, fun R x y => J.rho x.1 y.1 = R⟩

theorem ofInterp_frame {α : Type} {J : Interp α} (h : RCC5Interp J) : FrameConditions (ofInterp J) where
  oneCluster x y := ⟨J.rho x.1 y.1, rfl⟩
  converse R S e x y := by
    show J.rho x.1 y.1 = R ↔ J.rho y.1 x.1 = S
    rw [h.conv_ y.1 x.1 y.2 x.2, e, inv_eq]
    generalize J.rho y.1 x.1 = A
    cases A <;> cases S <;> simp [conv]
  composition S T x y z h1 h2 := by
    refine ⟨J.rho x.1 z.1, (table_eq _ _ _).mpr ?_, rfl⟩
    have := h.comp_ x.1 y.1 z.1 x.2 y.2 z.2
    rwa [show J.rho x.1 y.1 = S from h1, show J.rho y.1 z.1 = T from h2] at this
  disjointness R S hne x y hh := hne (hh.1.symm.trans hh.2)
  strongEQ x y :=
    ⟨fun e => Subtype.ext (h.eq_id _ _ x.2 y.2 e), fun e => by subst e; exact h.refl_eq _ x.2⟩

theorem ext_back {α : Type} (J : Interp α) (C : Concept) : ∀ x : {x : α // J.dom x},
    ext (ofInterp J) (back C) x ↔ sat J x.1 C := by
  induction C with
  | top => intro x; exact ⟨fun _ => trivial, fun _ => Classical.em _⟩
  | bot => intro x; exact ⟨fun h => h.2 h.1, False.elim⟩
  | atom a => intro x; exact Iff.rfl
  | natom a => intro x; exact Iff.rfl
  | and c d ihc ihd => intro x; exact and_congr (ihc x) (ihd x)
  | or c d ihc ihd => intro x; exact or_congr (ihc x) (ihd x)
  | ex R c ih =>
      intro x
      constructor
      · rintro ⟨y, hs, hr⟩; exact ⟨y.1, y.2, hr, (ih y).mp hs⟩
      · rintro ⟨y, hy, hr, hs⟩; exact ⟨⟨y, hy⟩, (ih ⟨y, hy⟩).mpr hs, hr⟩
  | all R c ih =>
      intro x
      constructor
      · intro ha y hy hr; exact (ih ⟨y, hy⟩).mp (ha ⟨y, hy⟩ hr)
      · intro ha y hr; exact (ih y).mpr (ha y.1 y.2 hr)

/-- `back` and then `nnf` changes nothing but the spelling of ⊤ and ⊥ -/
theorem sat_nnf_back {α : Type} (J : Interp α) (C : Concept) : ∀ x,
    sat J x (nnf true (back C)) ↔ sat J x C := by
  induction C with
  | top => intro x; exact ⟨fun _ => trivial, fun _ => Classical.em _⟩
  | bot => intro x; exact ⟨fun h => h.2 h.1, False.elim⟩
  | atom a => intro x; exact Iff.rfl
  | natom a => intro x; exact Iff.rfl
  | and c d ihc ihd => intro x; exact and_congr (ihc x) (ihd x)
  | or c d ihc ihd => intro x; exact or_congr (ihc x) (ihd x)
  | ex R c ih => intro x; exact exists_congr fun y => and_congr Iff.rfl (and_congr Iff.rfl (ih y))
  | all R c ih => intro x; exact forall_congr' fun y => imp_congr Iff.rfl (imp_congr Iff.rfl (ih y))

/-- Every concept of the proof is satisfiable there iff it is satisfiable in the report's sense. -/
theorem satisfiable_iff (C : Concept) : Satisfiable (back C) ↔ POFreeLift.Satisfiable C := by
  constructor
  · rintro ⟨I, h, i, hi⟩
    exact ⟨I.Δ, toInterp h, toInterp_rcc5 h, i, trivial,
      (sat_nnf_back _ C i).mp ((sat_nnf h (back C) i).1.mpr hi)⟩
  · rintro ⟨α, J, h, x, hx, hs⟩
    exact ⟨ofInterp J, ofInterp_frame h, ⟨x, hx⟩, (ext_back J C ⟨x, hx⟩).mpr hs⟩

theorem finSatisfiable_iff (C : Concept) : FinSatisfiable (back C) ↔ PosetBridge.FinSatisfiable C := by
  constructor
  · rintro ⟨I, h, ⟨l, hl⟩, i, hi⟩
    exact ⟨I.Δ, toInterp h, toInterp_rcc5 h, ⟨l, fun x _ => hl x⟩, i, trivial,
      (sat_nnf_back _ C i).mp ((sat_nnf h (back C) i).1.mpr hi)⟩
  · rintro ⟨α, J, h, ⟨l, hl⟩, x, hx, hs⟩
    obtain ⟨l', hl'⟩ := PosetBridge.enum_sub J.dom l
    exact ⟨ofInterp J, ofInterp_frame h, ⟨l', fun i => hl' i.1 i.2 (hl i.1 i.2)⟩, ⟨x, hx⟩,
      (ext_back J C ⟨x, hx⟩).mpr hs⟩

/-- Every concept of the report, with full negation, is satisfiable iff its negation normal form is
    satisfiable in the sense of the proof. -/
theorem satisfiable_nnf (C : Conc) : Satisfiable C ↔ POFreeLift.Satisfiable (nnf true C) := by
  constructor
  · rintro ⟨I, h, i, hi⟩
    exact ⟨I.Δ, toInterp h, toInterp_rcc5 h, i, trivial, (sat_nnf h C i).1.mpr hi⟩
  · rintro ⟨α, J, h, x, hx, hs⟩
    have hF := ofInterp_frame h
    refine ⟨ofInterp J, hF, ⟨x, hx⟩, (sat_nnf hF C _).1.mp ?_⟩
    exact (sat_nnf_back _ _ _).mp ((sat_nnf hF _ _).1.mpr ((ext_back J _ ⟨x, hx⟩).mpr hs))

/-! ## The two theorems in the terms of the report -/

theorem general (M : List RCC5Undec.Instr) :
    Satisfiable (back (RCC5Undec.enc .bot M)) ↔ ¬ RCC5Undec.Halts M :=
  (satisfiable_iff _).trans (RCC5Undec.enc_general M)

theorem finite (M : List RCC5Undec.Instr) :
    FinSatisfiable (back (RCC5Undec.enc .top M)) ↔ RCC5Undec.Halts M :=
  (finSatisfiable_iff _).trans (RCC5Undec.enc_finite M)

end Report2003

#print axioms Report2003.general
#print axioms Report2003.finite
#print axioms Report2003.satisfiable_nnf
