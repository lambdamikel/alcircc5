/-!
# ALCI_RCC5 is undecidable: self-contained version

PART A (first) contains the declarations of the project's base files that the proof depends on,
copied VERBATIM by a script (computed as the transitive closure of the constants used).  It holds
the composition table, the concepts, their semantics, the three notions of satisfiability, the
"ordered-disjoint" structures and the representation by sets.  Comments in Part A may refer to
parts of the base files that are not here.

PART B is the undecidability proof (`namespace RCC5Undec`), unchanged except for the two import lines.

Lean core only, no imports.  Written for Lean 4.33.1.
-/

/-! # PART A : definitions and lemmas taken from the base files -/

namespace POFreeLift

/-- The five RCC5 base relations. -/
inductive Atom | eq | pp | ppi | po | dr
deriving DecidableEq, Repr

open Atom

/-- Converse (verbatim from the certified artifact). -/
def conv : Atom → Atom
  | eq => eq | pp => ppi | ppi => pp | po => po | dr => dr

/-- The RCC5 composition table (verbatim from the certified artifact). -/
def comp : Atom → Atom → List Atom
  | eq, b => [b]
  | a, eq => [a]
  | pp, pp => [pp]
  | pp, ppi => [eq, pp, ppi, po, dr]
  | pp, po => [pp, po, dr]
  | pp, dr => [dr]
  | ppi, pp => [eq, pp, ppi, po]
  | ppi, ppi => [ppi]
  | ppi, po => [ppi, po]
  | ppi, dr => [ppi, po, dr]
  | po, pp => [pp, po]
  | po, ppi => [ppi, po, dr]
  | po, po => [eq, pp, ppi, po, dr]
  | po, dr => [ppi, po, dr]
  | dr, pp => [pp, po, dr]
  | dr, ppi => [dr]
  | dr, po => [pp, po, dr]
  | dr, dr => [eq, pp, ppi, po, dr]

/-- A strong-EQ atomic RCC5 frame: a total labelling that is reflexive-EQ,
    strong-EQ, converse-coherent, and composition-closed. This is exactly the
    frame part of `RCC5Interp` in the normative artifact. -/
structure Frame {V : Type} (N : V → V → Atom) : Prop where
  refl_eq : ∀ x, N x x = eq
  eq_id : ∀ x y, N x y = eq → x = y
  conv_ : ∀ x y, N y x = conv (N x y)
  comp_ : ∀ x y z, N x z ∈ comp (N x y) (N y z)

/-- ALCI_RCC5 concepts in NNF; inverse roles absorbed (roles are the five
    RCC5 atoms). Same constructors as the normative artifact. -/
inductive Concept
  | top | bot
  | atom (a : Nat)
  | natom (a : Nat)
  | and (c d : Concept)
  | or (c d : Concept)
  | ex (r : Atom) (c : Concept)
  | all (r : Atom) (c : Concept)
deriving DecidableEq, Repr

/-- An interpretation: a domain predicate, the atomic RCC5 relation, and
    an atomic-concept extension. Mirrors the normative artifact. -/
structure Interp (α : Type) where
  dom : α → Prop
  rho : α → α → Atom
  val : Nat → α → Prop

/-- Satisfaction, structural on the concept. Mirrors the normative
    artifact clause for clause. -/
def sat {α : Type} (I : Interp α) : α → Concept → Prop
  | _, .top => True
  | _, .bot => False
  | x, .atom a => I.val a x
  | x, .natom a => ¬ I.val a x
  | x, .and c d => sat I x c ∧ sat I x d
  | x, .or c d => sat I x c ∨ sat I x d
  | x, .ex r c => ∃ y, I.dom y ∧ I.rho x y = r ∧ sat I y c
  | x, .all r c => ∀ y, I.dom y → I.rho x y = r → sat I y c

/-- What makes an interpretation a legitimate ALCI_RCC5 model (mirrors
    the normative `RCC5Interp`): reflexive-EQ, strong-EQ = identity,
    converse-coherent, composition-closed — relative to the domain. -/
structure RCC5Interp {α : Type} (I : Interp α) : Prop where
  refl_eq : ∀ x, I.dom x → I.rho x x = eq
  eq_id : ∀ x y, I.dom x → I.dom y → I.rho x y = eq → x = y
  conv_ : ∀ x y, I.dom x → I.dom y → I.rho y x = conv (I.rho x y)
  comp_ : ∀ x y z, I.dom x → I.dom y → I.dom z →
    I.rho x z ∈ comp (I.rho x y) (I.rho y z)

/-- Concept satisfiability over an RCC5 frame (carrier-polymorphic;
    mirrors the normative artifact). -/
def Satisfiable (C0 : Concept) : Prop :=
  ∃ (α : Type), ∃ I : Interp α, RCC5Interp I ∧ ∃ x, I.dom x ∧ sat I x C0

/-- A total `Frame` is an `RCC5Interp` with full domain (bridge from the
    lift layer to the logic layer). -/
theorem frame_rcc5 {V : Type} (N : V → V → Atom) (h : Frame N)
    (val : Nat → V → Prop) :
    RCC5Interp ⟨fun _ => True, N, val⟩ where
  refl_eq := fun x _ => h.refl_eq x
  eq_id := fun x y _ _ hxy => h.eq_id x y hxy
  conv_ := fun x y _ _ => h.conv_ x y
  comp_ := fun x y z _ _ _ => h.comp_ x y z

/-- An ordered-disjoint structure: a strict partial order plus a symmetric,
    irreflexive, DOWNWARD-CLOSED disjointness disjoint from comparability.
    Mirrors `RCC5NormalForm.OrderedDisjoint`. -/
structure ODStruct (N : Type) where
  lt : N → N → Prop
  disj : N → N → Prop
  ltIrr : ∀ x, ¬ lt x x
  ltTr : ∀ x y z, lt x y → lt y z → lt x z
  djSym : ∀ x y, disj x y → disj y x
  djIrr : ∀ x, ¬ disj x x
  ltNotDj : ∀ x y, lt x y → ¬ disj x y
  djDown : ∀ x y x' y', disj x y → (x' = x ∨ lt x' x) → (y' = y ∨ lt y' y) →
    disj x' y'

variable {N : Type}

theorem ODStruct.lt_ne (O : ODStruct N) {x y : N} (h : O.lt x y) : x ≠ y := by
  intro hxy; subst hxy; exact O.ltIrr x h

theorem ODStruct.lt_asymm (O : ODStruct N) {x y : N} (h : O.lt x y) :
    ¬ O.lt y x := fun h2 => O.ltIrr x (O.ltTr x y x h h2)

theorem ODStruct.dj_ne (O : ODStruct N) {x y : N} (h : O.disj x y) : x ≠ y := by
  intro hxy; subst hxy; exact O.djIrr x h

open Classical in
/-- The induced net: `EQ` on the diagonal, `PP`/`PPI` on comparable pairs, `DR`
    on disjoint ones, `PO` on the rest. -/
noncomputable def odNet (O : ODStruct N) : N → N → Atom :=
  fun x y => if x = y then eq else if O.lt x y then pp
    else if O.lt y x then ppi else if O.disj x y then dr else po

open Classical in
theorem odNet_self (O : ODStruct N) (x : N) : odNet O x x = eq := by
  show (if x = x then eq else _) = eq
  rw [if_pos rfl]

open Classical in
theorem odNet_lt (O : ODStruct N) {x y : N} (h : O.lt x y) : odNet O x y = pp := by
  show (if x = y then eq else if O.lt x y then pp else _) = pp
  rw [if_neg (O.lt_ne h), if_pos h]

open Classical in
theorem odNet_gt (O : ODStruct N) {x y : N} (h : O.lt y x) : odNet O x y = ppi := by
  show (if x = y then eq else if O.lt x y then pp
    else if O.lt y x then ppi else _) = ppi
  rw [if_neg (fun hxy => O.lt_ne h hxy.symm), if_neg (O.lt_asymm h), if_pos h]

open Classical in
theorem odNet_dj (O : ODStruct N) {x y : N} (h : O.disj x y) : odNet O x y = dr := by
  show (if x = y then eq else if O.lt x y then pp
    else if O.lt y x then ppi else if O.disj x y then dr else po) = dr
  rw [if_neg (O.dj_ne h), if_neg (fun hl => O.ltNotDj x y hl h),
    if_neg (fun hl => O.ltNotDj y x hl (O.djSym x y h)), if_pos h]

open Classical in
theorem odNet_po (O : ODStruct N) {x y : N} (h1 : x ≠ y) (h2 : ¬ O.lt x y)
    (h3 : ¬ O.lt y x) (h4 : ¬ O.disj x y) : odNet O x y = po := by
  show (if x = y then eq else if O.lt x y then pp
    else if O.lt y x then ppi else if O.disj x y then dr else po) = po
  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]

open Classical in
theorem odNet_cases (O : ODStruct N) (x y : N) :
    odNet O x y = eq ∨ odNet O x y = pp ∨ odNet O x y = ppi ∨
    odNet O x y = dr ∨ odNet O x y = po := by
  by_cases h1 : x = y
  · exact Or.inl (by rw [h1]; exact odNet_self O y)
  · by_cases h2 : O.lt x y
    · exact Or.inr (Or.inl (odNet_lt O h2))
    · by_cases h3 : O.lt y x
      · exact Or.inr (Or.inr (Or.inl (odNet_gt O h3)))
      · by_cases h4 : O.disj x y
        · exact Or.inr (Or.inr (Or.inr (Or.inl (odNet_dj O h4))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (odNet_po O h1 h2 h3 h4))))

open Classical in
theorem odNet_eq_inv (O : ODStruct N) {x y : N} (h : odNet O x y = eq) : x = y := by
  by_cases hxy : x = y
  · exact hxy
  · exfalso
    by_cases h2 : O.lt x y
    · rw [odNet_lt O h2] at h; exact absurd h (by decide)
    · by_cases h3 : O.lt y x
      · rw [odNet_gt O h3] at h; exact absurd h (by decide)
      · by_cases h4 : O.disj x y
        · rw [odNet_dj O h4] at h; exact absurd h (by decide)
        · rw [odNet_po O hxy h2 h3 h4] at h; exact absurd h (by decide)

open Classical in
theorem odNet_pp_inv (O : ODStruct N) {x y : N} (h : odNet O x y = pp) :
    O.lt x y := by
  by_cases h2 : O.lt x y
  · exact h2
  · exfalso
    by_cases hxy : x = y
    · subst hxy; rw [odNet_self] at h; exact absurd h (by decide)
    · by_cases h3 : O.lt y x
      · rw [odNet_gt O h3] at h; exact absurd h (by decide)
      · by_cases h4 : O.disj x y
        · rw [odNet_dj O h4] at h; exact absurd h (by decide)
        · rw [odNet_po O hxy h2 h3 h4] at h; exact absurd h (by decide)

open Classical in
theorem odNet_ppi_inv (O : ODStruct N) {x y : N} (h : odNet O x y = ppi) :
    O.lt y x := by
  by_cases h3 : O.lt y x
  · exact h3
  · exfalso
    by_cases hxy : x = y
    · subst hxy; rw [odNet_self] at h; exact absurd h (by decide)
    · by_cases h2 : O.lt x y
      · rw [odNet_lt O h2] at h; exact absurd h (by decide)
      · by_cases h4 : O.disj x y
        · rw [odNet_dj O h4] at h; exact absurd h (by decide)
        · rw [odNet_po O hxy h2 h3 h4] at h; exact absurd h (by decide)

open Classical in
theorem odNet_dr_inv (O : ODStruct N) {x y : N} (h : odNet O x y = dr) :
    O.disj x y := by
  by_cases h4 : O.disj x y
  · exact h4
  · exfalso
    by_cases hxy : x = y
    · subst hxy; rw [odNet_self] at h; exact absurd h (by decide)
    · by_cases h2 : O.lt x y
      · rw [odNet_lt O h2] at h; exact absurd h (by decide)
      · by_cases h3 : O.lt y x
        · rw [odNet_gt O h3] at h; exact absurd h (by decide)
        · rw [odNet_po O hxy h2 h3 h4] at h; exact absurd h (by decide)

open Classical in
/-- **THE ORDERED-DISJOINT FRAME** (§41.4 step 1) — the missing brick.  Every
    ordered-disjoint structure induces an RCC5 `Frame`.  This is the frame that
    can carry the GENERAL ∀PO-free fragment: it expresses all five relations
    (`posetNet` has no `DR`, the PO-default frame no `PP`/`PPI` among externals),
    and it survives NESTING because the order carries transitivity explicitly
    instead of PO-defaulting the non-adjacent pair.

    Sixteen genuine cases (`wp93` part C): four are FORCED — `PP;PP` and
    `PPI;PPI` by `ltTr`, `PP;DR` and `DR;PPI` by `djDown` — three are absorbed,
    and the rest need one exclusion each, supplied by the inversion lemmas. -/
theorem odNet_frame (O : ODStruct N) : Frame (odNet O) where
  refl_eq := odNet_self O
  eq_id := fun x y h => odNet_eq_inv O h
  conv_ := by
    intro x y
    by_cases hxy : x = y
    · subst hxy; rw [odNet_self]; rfl
    · by_cases h2 : O.lt x y
      · rw [odNet_lt O h2, odNet_gt O h2]; rfl
      · by_cases h3 : O.lt y x
        · rw [odNet_gt O h3, odNet_lt O h3]; rfl
        · by_cases h4 : O.disj x y
          · rw [odNet_dj O h4, odNet_dj O (O.djSym x y h4)]; rfl
          · rw [odNet_po O hxy h2 h3 h4,
              odNet_po O (fun h => hxy h.symm) h3 h2 (fun h => h4 (O.djSym y x h))]
            rfl
  comp_ := by
    intro x y z
    by_cases hxy : x = y
    · subst hxy; rw [odNet_self]; simp [comp]
    by_cases hyz : y = z
    · subst hyz; rw [odNet_self O y]; cases h : odNet O x y <;> simp [comp]
    by_cases h1 : O.lt x y
    · by_cases h2 : O.lt y z
      · -- PP;PP forced by transitivity
        rw [odNet_lt O h1, odNet_lt O h2, odNet_lt O (O.ltTr x y z h1 h2)]; decide
      · by_cases h3 : O.lt z y
        · -- PP;PPI absorbed
          rw [odNet_lt O h1, odNet_gt O h3]
          rcases odNet_cases O x z with h|h|h|h|h <;> rw [h] <;> decide
        · by_cases h4 : O.disj y z
          · -- PP;DR forced by downward closure
            rw [odNet_lt O h1, odNet_dj O h4,
              odNet_dj O (O.djDown y z x z h4 (Or.inr h1) (Or.inl rfl))]; decide
          · -- PP;PO : exclude EQ and PPI
            rw [odNet_lt O h1, odNet_po O hyz h2 h3 h4]
            rcases odNet_cases O x z with h|h|h|h|h
            · exfalso; have e : x = z := odNet_eq_inv O h; subst e; exact h3 h1
            · rw [h]; decide
            · exact absurd (O.ltTr z x y (odNet_ppi_inv O h) h1) h3
            · rw [h]; decide
            · rw [h]; decide
    · by_cases h1' : O.lt y x
      · by_cases h2 : O.lt y z
        · -- PPI;PP : exclude DR (both sides above y)
          rw [odNet_gt O h1', odNet_lt O h2]
          rcases odNet_cases O x z with h|h|h|h|h
          · rw [h]; decide
          · rw [h]; decide
          · rw [h]; decide
          · exact absurd (O.djDown x z y y (odNet_dr_inv O h) (Or.inr h1') (Or.inr h2))
              (O.djIrr y)
          · rw [h]; decide
        · by_cases h3 : O.lt z y
          · -- PPI;PPI forced by transitivity
            rw [odNet_gt O h1', odNet_gt O h3, odNet_gt O (O.ltTr z y x h3 h1')]; decide
          · by_cases h4 : O.disj y z
            · -- PPI;DR : exclude EQ and PP
              rw [odNet_gt O h1', odNet_dj O h4]
              rcases odNet_cases O x z with h|h|h|h|h
              · exfalso; have e : x = z := odNet_eq_inv O h; subst e
                exact O.ltNotDj y x h1' h4
              · exact absurd (O.ltTr y x z h1' (odNet_pp_inv O h))
                  (fun hc => O.ltNotDj y z hc h4)
              · rw [h]; decide
              · rw [h]; decide
              · rw [h]; decide
            · -- PPI;PO : exclude EQ, PP, DR
              rw [odNet_gt O h1', odNet_po O hyz h2 h3 h4]
              rcases odNet_cases O x z with h|h|h|h|h
              · exfalso; have e : x = z := odNet_eq_inv O h; subst e; exact h2 h1'
              · exact absurd (O.ltTr y x z h1' (odNet_pp_inv O h)) h2
              · rw [h]; decide
              · exact absurd (O.djDown x z y z (odNet_dr_inv O h)
                  (Or.inr h1') (Or.inl rfl)) h4
              · rw [h]; decide
      · by_cases hd1 : O.disj x y
        · by_cases h2 : O.lt y z
          · -- DR;PP : exclude EQ and PPI
            rw [odNet_dj O hd1, odNet_lt O h2]
            rcases odNet_cases O x z with h|h|h|h|h
            · exfalso; have e : x = z := odNet_eq_inv O h; subst e
              exact O.ltNotDj y x h2 (O.djSym x y hd1)
            · rw [h]; decide
            · exact absurd (O.ltTr y z x h2 (odNet_ppi_inv O h))
                (fun hc => O.ltNotDj y x hc (O.djSym x y hd1))
            · rw [h]; decide
            · rw [h]; decide
          · by_cases h3 : O.lt z y
            · -- DR;PPI forced by downward closure
              rw [odNet_dj O hd1, odNet_gt O h3,
                odNet_dj O (O.djDown x y x z hd1 (Or.inl rfl) (Or.inr h3))]; decide
            · by_cases h4 : O.disj y z
              · -- DR;DR absorbed
                rw [odNet_dj O hd1, odNet_dj O h4]
                rcases odNet_cases O x z with h|h|h|h|h <;> rw [h] <;> decide
              · -- DR;PO : exclude EQ and PPI
                rw [odNet_dj O hd1, odNet_po O hyz h2 h3 h4]
                rcases odNet_cases O x z with h|h|h|h|h
                · exfalso; have e : x = z := odNet_eq_inv O h; subst e
                  exact h4 (O.djSym x y hd1)
                · rw [h]; decide
                · exact absurd (O.djSym z y (O.djDown x y z y hd1
                    (Or.inr (odNet_ppi_inv O h)) (Or.inl rfl))) h4
                · rw [h]; decide
                · rw [h]; decide
        · by_cases h2 : O.lt y z
          · -- PO;PP : exclude EQ, PPI, DR
            rw [odNet_po O hxy h1 h1' hd1, odNet_lt O h2]
            rcases odNet_cases O x z with h|h|h|h|h
            · exfalso; have e : x = z := odNet_eq_inv O h; subst e; exact h1' h2
            · rw [h]; decide
            · exact absurd (O.ltTr y z x h2 (odNet_ppi_inv O h)) h1'
            · exact absurd (O.djDown x z x y (odNet_dr_inv O h)
                (Or.inl rfl) (Or.inr h2)) hd1
            · rw [h]; decide
          · by_cases h3 : O.lt z y
            · -- PO;PPI : exclude EQ and PP
              rw [odNet_po O hxy h1 h1' hd1, odNet_gt O h3]
              rcases odNet_cases O x z with h|h|h|h|h
              · exfalso; have e : x = z := odNet_eq_inv O h; subst e; exact h1 h3
              · exact absurd (O.ltTr x z y (odNet_pp_inv O h) h3) h1
              · rw [h]; decide
              · rw [h]; decide
              · rw [h]; decide
            · by_cases h4 : O.disj y z
              · -- PO;DR : exclude EQ and PP
                rw [odNet_po O hxy h1 h1' hd1, odNet_dj O h4]
                rcases odNet_cases O x z with h|h|h|h|h
                · exfalso; have e : x = z := odNet_eq_inv O h; subst e
                  exact hd1 (O.djSym y x h4)
                · exact absurd (O.djSym y x (O.djDown y z y x h4 (Or.inl rfl)
                    (Or.inr (odNet_pp_inv O h)))) hd1
                · rw [h]; decide
                · rw [h]; decide
                · rw [h]; decide
              · -- PO;PO absorbed
                rw [odNet_po O hxy h1 h1' hd1, odNet_po O hyz h2 h3 h4]
                rcases odNet_cases O x z with h|h|h|h|h <;> rw [h] <;> decide

section
variable {α : Type} {I : Interp α}

/-- **COMPOSITION FORCING.**  When every value in `comp r₁ r₂` is `v`, a two-step
    path pins the direct relation. -/
theorem rho_forced (hI : RCC5Interp I) {x y z : α} (hx : I.dom x) (hy : I.dom y)
    (hz : I.dom z) {r1 r2 v : Atom} (h1 : I.rho x z = r1) (h2 : I.rho z y = r2)
    (hc : ∀ w ∈ comp r1 r2, w = v) : I.rho x y = v := by
  have hm := hI.comp_ x z y hx hz hy
  rw [h1, h2] at hm
  exact hc _ hm

/-- **THE MODEL'S OWN ORDER, AS AN `ODStruct`.**  Carrier is the in-domain
    elements; `lt` and `disj` are read directly off `I.rho`. -/
noncomputable def odOfModel (hI : RCC5Interp I) : ODStruct {x : α // I.dom x} where
  lt := fun x y => I.rho x.val y.val = pp
  disj := fun x y => I.rho x.val y.val = dr
  ltIrr := by
    intro x h
    rw [hI.refl_eq x.val x.2] at h
    exact absurd h (by decide)
  ltTr := by
    intro x y z h1 h2
    exact rho_forced hI x.2 z.2 y.2 h1 h2 (by decide)
  djSym := by
    intro x y h
    rw [hI.conv_ x.val y.val x.2 y.2, h]; rfl
  djIrr := by
    intro x h
    rw [hI.refl_eq x.val x.2] at h
    exact absurd h (by decide)
  ltNotDj := by
    intro x y h1 h2
    rw [h1] at h2
    exact absurd h2 (by decide)
  djDown := by
    intro x y x' y' hxy hx' hy'
    -- first push the LEFT endpoint down: comp(PP,DR) = {DR}
    have hx'y : I.rho x'.val y.val = dr := by
      rcases hx' with rfl | hlt
      · exact hxy
      · exact rho_forced hI x'.2 y.2 x.2 hlt hxy (by decide)
    -- then the RIGHT one: comp(DR,PPI) = {DR}
    rcases hy' with rfl | hlt
    · exact hx'y
    · have hyy' : I.rho y.val y'.val = ppi := by
        rw [hI.conv_ y'.val y.val y'.2 y.2, hlt]; rfl
      exact rho_forced hI x'.2 y'.2 y.2 hx'y hyy' (by decide)

end

def ODStruct.le (O : ODStruct N) (x y : N) : Prop := x = y ∨ O.lt x y

theorem ODStruct.le_refl (O : ODStruct N) (x : N) : O.le x x := Or.inl rfl

theorem ODStruct.le_trans (O : ODStruct N) {x y z : N}
    (h1 : O.le x y) (h2 : O.le y z) : O.le x z := by
  rcases h1 with rfl | h1
  · exact h2
  · rcases h2 with rfl | h2
    · exact Or.inr h1
    · exact Or.inr (O.ltTr _ _ _ h1 h2)

theorem ODStruct.le_antisymm (O : ODStruct N) {x y : N}
    (h1 : O.le x y) (h2 : O.le y x) : x = y := by
  rcases h1 with rfl | h1
  · rfl
  · rcases h2 with rfl | h2
    · rfl
    · exact absurd (O.ltTr _ _ _ h1 h2) (O.ltIrr x)

/-- **THE REGION OF `x`**: the non-disjoint pairs with a coordinate `≤ x`.
    Ported from `RCC5NormalForm.OrderedDisjoint.eta`.  Naive down-sets are NOT
    adequate — they lose `PO`. -/
def ODStruct.eta (O : ODStruct N) (x : N) : N × N → Prop :=
  fun p => ¬ O.disj p.1 p.2 ∧ (O.le p.1 x ∨ O.le p.2 x)

theorem ODStruct.eta_self (O : ODStruct N) (x : N) : O.eta x (x, x) :=
  ⟨O.djIrr x, Or.inl (O.le_refl x)⟩

theorem ODStruct.eta_sub_iff (O : ODStruct N) (x y : N) :
    (∀ p, O.eta x p → O.eta y p) ↔ O.le x y := by
  constructor
  · intro hsub
    rcases (hsub (x, x) (O.eta_self x)).2 with h | h <;> exact h
  · intro hle p hp
    exact ⟨hp.1, hp.2.imp (fun h => O.le_trans h hle) (fun h => O.le_trans h hle)⟩

theorem ODStruct.eta_inj (O : ODStruct N) {x y : N}
    (h : ∀ p, O.eta x p ↔ O.eta y p) : x = y :=
  O.le_antisymm ((O.eta_sub_iff x y).mp (fun p hp => (h p).mp hp))
    ((O.eta_sub_iff y x).mp (fun p hp => (h p).mpr hp))

theorem ODStruct.eta_disj_iff (O : ODStruct N) (x y : N) :
    O.disj x y ↔ ∀ p, ¬ (O.eta x p ∧ O.eta y p) := by
  constructor
  · rintro hxy p ⟨⟨hnd, hx⟩, ⟨-, hy⟩⟩
    rcases hx with hux | hvx
    · rcases hy with huy | hvy
      · exact O.djIrr p.1 (O.djDown x y p.1 p.1 hxy hux huy)
      · exact hnd (O.djDown x y p.1 p.2 hxy hux hvy)
    · rcases hy with huy | hvy
      · exact hnd (O.djSym _ _ (O.djDown x y p.2 p.1 hxy hvx huy))
      · exact O.djIrr p.2 (O.djDown x y p.2 p.2 hxy hvx hvy)
  · intro h
    exact Classical.byContradiction (fun hnd =>
      h (x, y) ⟨⟨hnd, Or.inl (O.le_refl x)⟩, ⟨hnd, Or.inr (O.le_refl y)⟩⟩)

open Classical in
/-- **THE NAIVE SET RELATION.**  Written with no reference to the composition
    table: equal, proper subset, proper superset, disjoint, otherwise overlap. -/
noncomputable def setRel {α P : Type} (reg : α → P → Prop) : α → α → Atom :=
  fun x y =>
    if (∀ p, reg x p ↔ reg y p) then eq
    else if (∀ p, reg x p → reg y p) then pp
    else if (∀ p, reg y p → reg x p) then ppi
    else if (∀ p, ¬ (reg x p ∧ reg y p)) then dr
    else po

/-- The ordered-disjoint structure carried by a family of nonempty sets. -/
def setOD {α P : Type} (reg : α → P → Prop) (hne : ∀ x, ∃ p, reg x p) :
    ODStruct α where
  lt := fun x y => (∀ p, reg x p → reg y p) ∧ ¬ (∀ p, reg y p → reg x p)
  disj := fun x y => ∀ p, ¬ (reg x p ∧ reg y p)
  ltIrr := fun _ h => h.2 (fun _ hp => hp)
  ltTr := fun _ _ _ h1 h2 =>
    ⟨fun p hp => h2.1 p (h1.1 p hp),
     fun hzx => h1.2 (fun p hp => hzx p (h2.1 p hp))⟩
  djSym := fun _ _ h p hp => h p ⟨hp.2, hp.1⟩
  djIrr := fun x h => by
    obtain ⟨p, hp⟩ := hne x
    exact h p ⟨hp, hp⟩
  ltNotDj := fun x y h hd => by
    obtain ⟨p, hp⟩ := hne x
    exact hd p ⟨hp, h.1 p hp⟩
  djDown := by
    rintro x y x' y' hxy hx' hy' p ⟨hp1, hp2⟩
    refine hxy p ⟨?_, ?_⟩
    · rcases hx' with rfl | h; · exact hp1
      exact h.1 p hp1
    · rcases hy' with rfl | h; · exact hp2
      exact h.1 p hp2

/-- **§295.1 — THE NAIVE RELATION IS AN `odNet`.**  So its frame conditions are
    the ones already proved, and nothing about the composition table is assumed
    of a family of sets — it is derived. -/
theorem setRel_odNet {α P : Type} (reg : α → P → Prop) (hne : ∀ x, ∃ p, reg x p)
    (hinj : ∀ x y, (∀ p, reg x p ↔ reg y p) → x = y) (x y : α) :
    setRel reg x y = odNet (setOD reg hne) x y := by
  classical
  by_cases hxy : ∀ p, reg x p ↔ reg y p
  · have hxy' : x = y := hinj x y hxy
    subst hxy'
    rw [odNet_self]
    show (if (∀ p, reg x p ↔ reg x p) then eq else _) = eq
    rw [if_pos (fun _ => Iff.rfl)]
  · have hne' : x ≠ y := fun h => hxy (by rw [h]; exact fun _ => Iff.rfl)
    show (if (∀ p, reg x p ↔ reg y p) then eq else _) = _
    rw [if_neg hxy]
    by_cases hs : ∀ p, reg x p → reg y p
    · have hlt : (setOD reg hne).lt x y :=
        ⟨hs, fun hr => hxy (fun p => ⟨hs p, hr p⟩)⟩
      rw [if_pos hs, odNet_lt _ hlt]
    · rw [if_neg hs]
      by_cases hr : ∀ p, reg y p → reg x p
      · have hlt : (setOD reg hne).lt y x :=
          ⟨hr, fun hs' => hxy (fun p => ⟨hs' p, hr p⟩)⟩
        rw [if_pos hr, odNet_gt _ hlt]
      · rw [if_neg hr]
        by_cases hd : ∀ p, ¬ (reg x p ∧ reg y p)
        · rw [if_pos hd, odNet_dj _ hd]
        · rw [if_neg hd]
          exact (odNet_po (setOD reg hne) hne'
            (fun h => hs h.1) (fun h => hr h.1) hd).symm

/-- **CONCRETE SATISFIABILITY.**  A family of nonempty, pairwise-distinct SETS,
    whose relation is the naive set relation, satisfying `C₀`.  No composition
    table appears in this statement. -/
def SetSatisfiable (C0 : Concept) : Prop :=
  ∃ (α P : Type) (reg : α → P → Prop) (val : Nat → α → Prop) (x : α),
    (∀ y, ∃ p, reg y p) ∧
    (∀ y z, (∀ p, reg y p ↔ reg z p) → y = z) ∧
    sat ⟨fun _ => True, setRel reg, val⟩ x C0

/-- **§295.2 — CONCRETE ⟹ ABSTRACT.**  Free: a family of sets IS an RCC5 frame,
    by `setRel_odNet` and `odNet_frame`.  The composition table is a THEOREM
    about sets here, not an assumption. -/
theorem setSat_sound {C0 : Concept} (h : SetSatisfiable C0) : Satisfiable C0 := by
  obtain ⟨α, P, reg, val, x, hne, hinj, hsat⟩ := h
  have hEq : setRel reg = odNet (setOD reg hne) :=
    funext (fun a => funext (fun b => setRel_odNet reg hne hinj a b))
  refine ⟨α, ⟨fun _ => True, setRel reg, val⟩, ?_, x, trivial, hsat⟩
  rw [show (⟨fun _ => True, setRel reg, val⟩ : Interp α)
        = ⟨fun _ => True, odNet (setOD reg hne), val⟩ by rw [hEq]]
  exact frame_rcc5 _ (odNet_frame _) val

/-- **§295.3 — EVERY `odNet` MODEL IS ALREADY CONCRETE.**  `eta` realizes the
    structure by actual sets and `setRel` of those sets is the same relation, so
    the interpretation is unchanged — no transport, no induction. -/
theorem odNet_setSat {C0 : Concept} (O : ODStruct N) (val : Nat → N → Prop)
    (x : N) (hsat : sat ⟨fun _ => True, odNet O, val⟩ x C0) :
    SetSatisfiable C0 := by
  refine ⟨N, N × N, O.eta, val, x, fun y => ⟨(y, y), O.eta_self y⟩,
    fun y z h => O.eta_inj h, ?_⟩
  have hEq : setRel O.eta = odNet O := by
    refine funext (fun a => funext (fun b => ?_))
    rw [setRel_odNet O.eta (fun y => ⟨(y, y), O.eta_self y⟩)
      (fun y z h => O.eta_inj h) a b]
    have hlt : ∀ u v : N, (setOD O.eta (fun y => ⟨(y, y), O.eta_self y⟩)).lt u v
        ↔ O.lt u v := by
      intro u v
      constructor
      · rintro ⟨h1, h2⟩
        rcases (O.eta_sub_iff u v).mp h1 with rfl | h
        · exact absurd (fun p hp => hp) h2
        · exact h
      · intro h
        exact ⟨(O.eta_sub_iff u v).mpr (Or.inr h),
          fun hr => absurd ((O.eta_sub_iff v u).mp hr) (fun hle =>
            (O.ltIrr u) (by rcases hle with rfl | h2; · exact h
                            exact O.ltTr _ _ _ h h2))⟩
    have hdj : ∀ u v : N, (setOD O.eta (fun y => ⟨(y, y), O.eta_self y⟩)).disj u v
        ↔ O.disj u v := fun u v => (O.eta_disj_iff u v).symm
    classical
    show odNet (setOD O.eta _) a b = odNet O a b
    unfold odNet
    by_cases h1 : a = b
    · rw [if_pos h1, if_pos h1]
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : O.lt a b
      · rw [if_pos ((hlt a b).mpr h2), if_pos h2]
      · rw [if_neg (fun h => h2 ((hlt a b).mp h)), if_neg h2]
        by_cases h3 : O.lt b a
        · rw [if_pos ((hlt b a).mpr h3), if_pos h3]
        · rw [if_neg (fun h => h3 ((hlt b a).mp h)), if_neg h3]
          by_cases h4 : O.disj a b
          · rw [if_pos ((hdj a b).mpr h4), if_pos h4]
          · rw [if_neg (fun h => h4 ((hdj a b).mp h)), if_neg h4]
  rw [show (⟨fun _ => True, setRel O.eta, val⟩ : Interp N)
        = ⟨fun _ => True, odNet O, val⟩ by rw [hEq]]
  exact hsat

/-- The read-off frame IS the model's relation — on every pair, not only the
    ones `odOfModel_pp` covers. -/
theorem odNet_odOfModel {α : Type} {I : Interp α} (hI : RCC5Interp I)
    (x y : {v : α // I.dom v}) :
    odNet (odOfModel hI) x y = I.rho x.val y.val := by
  classical
  cases hr : I.rho x.val y.val with
  | eq =>
      have hv : x.val = y.val := hI.eq_id _ _ x.2 y.2 hr
      have hxy : x = y := Subtype.ext hv
      rw [hxy, odNet_self]
  | pp => exact odNet_lt (odOfModel hI) hr
  | ppi =>
      refine odNet_gt (odOfModel hI) ?_
      show I.rho y.val x.val = pp
      rw [hI.conv_ x.val y.val x.2 y.2, hr]; rfl
  | dr => exact odNet_dj (odOfModel hI) hr
  | po =>
      refine odNet_po (odOfModel hI) ?_ ?_ ?_ ?_
      · intro hxy
        rw [hxy, hI.refl_eq y.val y.2] at hr
        exact Atom.noConfusion hr
      · intro h
        have h' : I.rho x.val y.val = pp := h
        rw [hr] at h'; exact Atom.noConfusion h'
      · intro h
        have h' : I.rho y.val x.val = pp := h
        have : I.rho x.val y.val = ppi := by
          rw [hI.conv_ y.val x.val y.2 x.2, h']; rfl
        rw [hr] at this; exact Atom.noConfusion this
      · intro h
        have h' : I.rho x.val y.val = dr := h
        rw [hr] at h'; exact Atom.noConfusion h'

/-- Relativisation: satisfaction over the domain equals satisfaction over the
    subtype carrier, where every element is in the domain by construction. -/
theorem sat_subtype {α : Type} (I : Interp α) (c : Concept) :
    ∀ (x : α) (hx : I.dom x),
      sat I x c ↔
      sat (⟨fun _ => True, fun a b => I.rho a.val b.val,
            fun n a => I.val n a.val⟩ : Interp {v : α // I.dom v}) ⟨x, hx⟩ c := by
  induction c with
  | top => intro x hx; exact Iff.rfl
  | bot => intro x hx; exact Iff.rfl
  | atom a => intro x hx; exact Iff.rfl
  | natom a => intro x hx; exact Iff.rfl
  | and c d ihc ihd =>
      intro x hx
      exact ⟨fun h => ⟨(ihc x hx).mp h.1, (ihd x hx).mp h.2⟩,
             fun h => ⟨(ihc x hx).mpr h.1, (ihd x hx).mpr h.2⟩⟩
  | or c d ihc ihd =>
      intro x hx
      exact ⟨fun h => h.imp (ihc x hx).mp (ihd x hx).mp,
             fun h => h.imp (ihc x hx).mpr (ihd x hx).mpr⟩
  | ex r c ih =>
      intro x hx
      constructor
      · rintro ⟨y, hy, hr, hs⟩
        exact ⟨⟨y, hy⟩, trivial, hr, (ih y hy).mp hs⟩
      · rintro ⟨v, -, hr, hs⟩
        exact ⟨v.val, v.2, hr, (ih v.val v.2).mpr hs⟩
  | all r c ih =>
      intro x hx
      constructor
      · intro h v _ hr
        exact (ih v.val v.2).mp (h v.val v.2 hr)
      · intro h y hy hr
        exact (ih y hy).mpr (h ⟨y, hy⟩ trivial hr)

/-- **§295.5 — ABSTRACT ⟹ CONCRETE, FOR ARBITRARY MODELS.**  No fragment
    hypothesis: `odOfModel` reads any `RCC5Interp` as an `ODStruct` on its
    domain, `odNet_odOfModel` says the read-off IS the model's own relation, and
    §295.3 realizes it by sets.  The only labour is relativizing `sat` to the
    subtype carrier (`sat_subtype`). -/
theorem satisfiable_setSat {C0 : Concept} (h : Satisfiable C0) :
    SetSatisfiable C0 := by
  obtain ⟨α, I, hI, x, hx, hsat⟩ := h
  have hEq : (fun (a b : {v : α // I.dom v}) => I.rho a.val b.val)
      = odNet (odOfModel hI) :=
    funext (fun a => funext (fun b => (odNet_odOfModel hI a b).symm))
  refine odNet_setSat (odOfModel hI) (fun n a => I.val n a.val) ⟨x, hx⟩ ?_
  have hI2 : (⟨fun _ => True, odNet (odOfModel hI), fun n a => I.val n a.val⟩ :
        Interp {v : α // I.dom v})
      = ⟨fun _ => True, fun a b => I.rho a.val b.val, fun n a => I.val n a.val⟩ := by
    rw [hEq]
  rw [hI2]
  exact (sat_subtype I C0 x hx).mp hsat

/-- **§295.5′ — THE CAVEAT, DISCHARGED FOR THE WHOLE LOGIC.**  Abstract
    composition-table satisfiability and concrete satisfiability over families of
    nonempty sets are THE SAME PROPERTY — for arbitrary `ALCI_RCC5` concepts, not
    merely the fragment.  So every `Satisfiable`/`FSatisfiable` statement in this
    artifact can be read concretely, including `coneScheme_unsat_full`. -/
theorem satisfiable_iff_set (C0 : Concept) : Satisfiable C0 ↔ SetSatisfiable C0 :=
  ⟨satisfiable_setSat, setSat_sound⟩

namespace PosetBridge

open Atom

/-- Satisfiability in an RCC5 model with a FINITE domain. -/
def FinSatisfiable (C0 : Concept) : Prop :=
  ∃ (α : Type) (I : Interp α), RCC5Interp I ∧
    (∃ l : List α, ∀ x, I.dom x → x ∈ l) ∧ ∃ x, I.dom x ∧ sat I x C0

theorem enum_sub {α : Type} (p : α → Prop) :
    ∀ l : List α, ∃ l' : List {x : α // p x},
      ∀ (x : α) (hx : p x), x ∈ l → (⟨x, hx⟩ : {x : α // p x}) ∈ l'
  | [] => ⟨[], fun _ _ h => nomatch h⟩
  | a :: as => by
    obtain ⟨l', hl'⟩ := enum_sub p as
    rcases Classical.em (p a) with ha | ha
    · refine ⟨⟨a, ha⟩ :: l', ?_⟩
      intro x hx hmem
      cases hmem with
      | head => exact .head _
      | tail _ h => exact .tail _ (hl' x hx h)
    · refine ⟨l', ?_⟩
      intro x hx hmem
      cases hmem with
      | head => exact absurd hx ha
      | tail _ h => exact hl' x hx h

end PosetBridge
end POFreeLift

/-! # PART B : the proof -/

/-!
# Counter machines inside ALCI_RCC5

For every two-counter machine `M` a concept `enc M` with

* `enc_general` : `Satisfiable (enc bot M) ↔ ¬ M halts`
* `enc_finite`  : `FinSatisfiable (enc top M) ↔ M halts`

`Satisfiable`, `FinSatisfiable`, `sat`, `comp` are the ones of `formal/POFreeLift.lean` and
`formal/PosetBridge.lean`.  Core Lean 4.33.1, no libraries.

The idea.  A chain of regions `c 0, c 1, c 2, …` (colours mod 5) with neighbours overlapping and
everything further apart nested.  A "configuration" region `z` may be, towards a chain region,
DISJOINT or INSIDE, and overlapping only if the colours agree ("never overlapping, but nested or
disjoint": a bare `∀PO`).  So `z` is disjoint from the lower part of the chain and inside the upper
part: it has an exact position.  Two chains give two independent positions.  Two overlapping
configuration regions are close in every chain, because far apart they are disjoint; so with the
colours an overlap witness moves a counter by exactly +1, 0 or -1.
-/

namespace RCC5Undec

open POFreeLift POFreeLift.Atom PosetBridge

/-! ## 1. The machines -/

/-- Two counters (`false`, `true`); a program is a list of instructions, a state is a position
    in the list, and the machine halts when it leaves the list. -/
inductive Instr
  | inc (r : Bool) (q : Nat)
  | dec (r : Bool) (qz qn : Nat)      -- zero: go to `qz`; otherwise subtract one and go to `qn`

structure Cfg where
  pc : Nat
  a : Nat
  b : Nat

def step (M : List Instr) (s : Cfg) : Cfg :=
  match M[s.pc]? with
  | none => s
  | some (.inc false q) => ⟨q, s.a + 1, s.b⟩
  | some (.inc true q) => ⟨q, s.a, s.b + 1⟩
  | some (.dec false qz qn) => if s.a = 0 then ⟨qz, s.a, s.b⟩ else ⟨qn, s.a - 1, s.b⟩
  | some (.dec true qz qn) => if s.b = 0 then ⟨qz, s.a, s.b⟩ else ⟨qn, s.a, s.b - 1⟩

/-- The configuration after `k` steps, started in state 0 with empty counters. -/
def conf (M : List Instr) : Nat → Cfg
  | 0 => ⟨0, 0, 0⟩
  | k + 1 => step M (conf M k)

def Halts (M : List Instr) : Prop := ∃ k, M.length ≤ (conf M k).pc

/-! ## 2. The concept -/

/-- names: chain region of chain `a`, colour `i`; bottom; top; position colour; state -/
def aC (a i : Nat) : Nat := 40 * a + i
def aU (a i : Nat) : Nat := 40 * a + 10 + i
def aB (a : Nat) : Nat := 40 * a + 20
def aT (a : Nat) : Nat := 40 * a + 30
def aQ (q : Nat) : Nat := 200 + q

/-- conjunction of `f 0, …, f (n-1)` -/
def allB : Nat → (Nat → Concept) → Concept
  | 0, _ => .top
  | n + 1, f => .and (allB n f) (f n)

def imp (p : Nat) (c : Concept) : Concept := .or (.natom p) c

/-- everywhere: the five relations are jointly exhaustive, so this is a universal modality -/
def ev (c : Concept) : Concept :=
  .and c (.and (.all dr c) (.and (.all po c) (.and (.all pp c) (.all ppi c))))

def adj (i j : Nat) : Bool := j == (i + 1) % 5 || i == (j + 1) % 5

def chainAx (a i : Nat) : Concept :=
  imp (aC a i) (.and (allB 5 fun j => .all dr (.natom (aC a j)))
    (.and (allB 5 fun j => if j = i then .top else .natom (aC a j))
    (.and (allB 5 fun j => if adj i j then .top else .all po (.natom (aC a j)))
      (.or (.atom (aT a)) (.ex po (.atom (aC a ((i + 1) % 5))))))))

def botAx (a : Nat) : Concept :=
  imp (aB a) (.and (.atom (aC a 0))
    (.and (allB 5 fun j => .all ppi (.natom (aC a j))) (.all po (.natom (aC a 4)))))

def topAx (a : Nat) : Concept :=
  imp (aT a) (.and (.atom (aC a 0))
    (.and (allB 5 fun j => .all pp (.natom (aC a j))) (.all po (.natom (aC a 1)))))

def posAx (a i : Nat) : Concept :=
  imp (aU a i) (.and (.ex po (.atom (aC a i)))
    (.and (allB 5 fun j => if j = i then .top else .all po (.natom (aC a j)))
    (.and (allB 5 fun j => .all ppi (.natom (aC a j))) (.all po (.natom (aT a))))))

/-- the state name, or `h` if the state is outside the program (= halted) -/
def stC (h : Concept) (M : List Instr) (q : Nat) : Concept :=
  if q < M.length then .atom (aQ q) else h

/-- an overlapping region with state `q` and position colours `i j k` -/
def next (h : Concept) (M : List Instr) (q i j k : Nat) : Concept :=
  .ex po (.and (stC h M q)
    (.and (.atom (aU 0 (i % 5))) (.and (.atom (aU 1 (j % 5))) (.atom (aU 2 (k % 5))))))

def trans (h : Concept) (M : List Instr) (q i j k : Nat) : Concept :=
  match M[q]? with
  | none => .top
  | some (.inc false q') => next h M q' (i + 1) j (k + 1)
  | some (.inc true q') => next h M q' i (j + 1) (k + 1)
  | some (.dec false qz qn) =>
      .or (.and (.ex po (.atom (aB 0))) (next h M qz i j (k + 1))) (next h M qn (i + 4) j (k + 1))
  | some (.dec true qz qn) =>
      .or (.and (.ex po (.atom (aB 1))) (next h M qz i j (k + 1))) (next h M qn i (j + 4) (k + 1))

def stateAx (h : Concept) (M : List Instr) (q : Nat) : Concept :=
  allB 5 fun i => allB 5 fun j => allB 5 fun k =>
    imp (aQ q) (imp (aU 0 i) (imp (aU 1 j) (imp (aU 2 k) (trans h M q i j k))))

/-- Chains 0 and 1 are the two counters.  Chain 2 is a clock (needed for finite models only). -/
def axioms (h : Concept) (M : List Instr) : Concept :=
  .and (allB 3 fun a => .and (.and (botAx a) (topAx a))
      (allB 5 fun i => .and (chainAx a i) (posAx a i)))
    (allB M.length fun q => stateAx h M q)

def start (h : Concept) (M : List Instr) : Concept :=
  .and (stC h M 0) (allB 3 fun a => .and (.atom (aU a 0)) (.ex po (.atom (aB a))))

/-- THE ENCODING.  `h` says what a halted configuration satisfies: `bot` forbids halting,
    `top` lets the run end there. -/
def enc (h : Concept) (M : List Instr) : Concept := .and (start h M) (ev (axioms h M))

/-! ## 3. Reading the concept -/

section reading
variable {α : Type} {I : Interp α}

theorem sat_allB (x : α) : ∀ (n : Nat) (f : Nat → Concept),
    sat I x (allB n f) ↔ ∀ i, i < n → sat I x (f i)
  | 0, f => ⟨fun _ i hi => absurd hi (Nat.not_lt_zero i), fun _ => trivial⟩
  | n + 1, f => by
      constructor
      · rintro ⟨h1, h2⟩ i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
        · exact (sat_allB x n f).mp h1 i h
        · subst h; exact h2
      · intro h
        exact ⟨(sat_allB x n f).mpr (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)⟩

theorem sat_imp (x : α) (p : Nat) (c : Concept) :
    sat I x (imp p c) ↔ (I.val p x → sat I x c) := by
  constructor
  · rintro (h | h) hp
    · exact absurd hp h
    · exact h
  · intro h
    rcases Classical.em (I.val p x) with hp | hp
    · exact Or.inr (h hp)
    · exact Or.inl hp

theorem sat_ev (hI : RCC5Interp I) (x : α) (hx : I.dom x) (c : Concept) :
    sat I x (ev c) ↔ ∀ y, I.dom y → sat I y c := by
  constructor
  · rintro ⟨h0, h1, h2, h3, h4⟩ y hy
    cases hr : I.rho x y with
    | eq => exact (hI.eq_id x y hx hy hr) ▸ h0
    | pp => exact h3 y hy hr
    | ppi => exact h4 y hy hr
    | po => exact h2 y hy hr
    | dr => exact h1 y hy hr
  · intro h
    exact ⟨h x hx, fun y hy _ => h y hy, fun y hy _ => h y hy, fun y hy _ => h y hy,
      fun y hy _ => h y hy⟩

end reading

/-! ## 4. One chain -/

section chain
variable {α : Type} {I : Interp α}

/-- What the chain axioms say about chain `a` (colour predicate `Ch`, bottom `B`, top `T`).
    All elements are in the domain (`hd`). -/
structure Chain (I : Interp α) (Ch : α → Nat → Prop) (B T : α → Prop) : Prop where
  ndr : ∀ x y i j, i < 5 → j < 5 → Ch x i → Ch y j → I.rho x y ≠ dr
  col : ∀ x i j, i < 5 → j < 5 → Ch x i → Ch x j → i = j
  nbr : ∀ x y i j, i < 5 → j < 5 → Ch x i → Ch y j → I.rho x y = po →
          j = (i + 1) % 5 ∨ i = (j + 1) % 5
  suc : ∀ x i, i < 5 → Ch x i → T x ∨ ∃ y, I.rho x y = po ∧ Ch y ((i + 1) % 5)
  bot0 : ∀ x, B x → Ch x 0
  bot1 : ∀ x y j, j < 5 → B x → Ch y j → I.rho x y ≠ ppi
  bot2 : ∀ x y, B x → Ch y 4 → I.rho x y ≠ po
  top0 : ∀ x, T x → Ch x 0
  top1 : ∀ x y j, j < 5 → T x → Ch y j → I.rho x y ≠ pp
  top2 : ∀ x y, T x → Ch y 1 → I.rho x y ≠ po

variable (hI : RCC5Interp I) (hd : ∀ x, I.dom x)
include hI hd

theorem ppi_of {x y : α} (h : I.rho x y = pp) : I.rho y x = ppi := by
  rw [hI.conv_ x y (hd x) (hd y), h]; rfl
theorem pp_of {x y : α} (h : I.rho x y = ppi) : I.rho y x = pp := by
  rw [hI.conv_ x y (hd x) (hd y), h]; rfl
theorem po_symm {x y : α} (h : I.rho x y = po) : I.rho y x = po := by
  rw [hI.conv_ x y (hd x) (hd y), h]; rfl
theorem dr_symm {x y : α} (h : I.rho x y = dr) : I.rho y x = dr := by
  rw [hI.conv_ x y (hd x) (hd y), h]; rfl

/-- transitivity of the part-of order -/
theorem pp_trans {x y z : α} (h1 : I.rho x y = pp) (h2 : I.rho y z = pp) : I.rho x z = pp := by
  have h := hI.comp_ x y z (hd x) (hd y) (hd z)
  rw [h1, h2] at h
  simpa [comp] using h

/-- a part of something disjoint is disjoint -/
theorem dr_down {x y z : α} (h1 : I.rho x y = pp) (h2 : I.rho y z = dr) : I.rho x z = dr := by
  have h := hI.comp_ x y z (hd x) (hd y) (hd z)
  rw [h1, h2] at h
  simpa [comp] using h

/-- what overlaps a part overlaps the whole, or lies inside it -/
theorem po_up {x y z : α} (h1 : I.rho x y = po) (h2 : I.rho y z = pp) :
    I.rho x z = pp ∨ I.rho x z = po := by
  have h := hI.comp_ x y z (hd x) (hd y) (hd z)
  rw [h1, h2] at h
  simpa [comp] using h

theorem pp_irr {x y : α} (h1 : I.rho x y = pp) (h2 : I.rho y x = pp) : False := by
  have h := ppi_of hI hd h1
  rw [h2] at h; exact Atom.noConfusion h

omit hI hd in
theorem pp_po {x y : α} (h1 : I.rho x y = pp) (h2 : I.rho x y = po) : False := by
  rw [h1] at h2; exact Atom.noConfusion h2

variable {Ch : α → Nat → Prop} {B T : α → Prop} (hC : Chain I Ch B T)
include hC

/-- different, non-neighbouring colours: nested -/
theorem cmp {x y : α} {i j : Nat} (hi : i < 5) (hj : j < 5) (hx : Ch x i) (hy : Ch y j)
    (hij : i ≠ j) (h1 : j ≠ (i + 1) % 5) (h2 : i ≠ (j + 1) % 5) :
    I.rho x y = pp ∨ I.rho y x = pp := by
  cases hr : I.rho x y with
  | eq =>
      have := hI.eq_id x y (hd x) (hd y) hr
      subst this
      exact absurd (hC.col x i j hi hj hx hy) hij
  | pp => exact Or.inl rfl
  | ppi => exact Or.inr (pp_of hI hd hr)
  | po => rcases hC.nbr x y i j hi hj hx hy hr with h | h
          · exact absurd h h1
          · exact absurd h h2
  | dr => exact absurd hr (hC.ndr x y i j hi hj hx hy)

/-- same colour: nested or equal -/
theorem cmp_same {x y : α} {i : Nat} (hi : i < 5) (hx : Ch x i) (hy : Ch y i) :
    x = y ∨ I.rho x y = pp ∨ I.rho y x = pp := by
  cases hr : I.rho x y with
  | eq => exact Or.inl (hI.eq_id x y (hd x) (hd y) hr)
  | pp => exact Or.inr (Or.inl rfl)
  | ppi => exact Or.inr (Or.inr (pp_of hI hd hr))
  | po => rcases hC.nbr x y i i hi hi hx hy hr with h | h <;> omega
  | dr => exact absurd hr (hC.ndr x y i i hi hi hx hy)

/-- there is only one bottom -/
theorem bot_unique {x y : α} (hx : B x) (hy : B y) : x = y := by
  rcases cmp_same hI hd hC (by omega : (0:Nat) < 5) (hC.bot0 x hx) (hC.bot0 y hy) with h | h | h
  · exact h
  · exact absurd (ppi_of hI hd h) (hC.bot1 y x 0 (by omega) hy (hC.bot0 x hx))
  · exact absurd (ppi_of hI hd h) (hC.bot1 x y 0 (by omega) hx (hC.bot0 y hy))

omit hI hd hC in
/-- A walk up the chain: `V k` says that step `k` still exists. -/
structure Walk (I : Interp α) (Ch : α → Nat → Prop) (B T : α → Prop) (c : Nat → α)
    (V : Nat → Prop) : Prop where
  v0 : V 0
  vS : ∀ k, V (k + 1) → V k
  b0 : B (c 0)
  col : ∀ k, V k → Ch (c k) (k % 5)
  nxt : ∀ k, V (k + 1) → I.rho (c k) (c (k + 1)) = po
  fin : ∀ k, V k → ¬ V (k + 1) → T (c k)
  tfin : ∀ k, V k → T (c k) → ¬ V (k + 1)

omit hI hd in
open Classical in
theorem exists_walk {b : α} (hb : B b) : ∃ c V, c 0 = b ∧ Walk I Ch B T c V := by
  let nx : Nat → α → α := fun k x =>
    if h : ∃ y, I.rho x y = po ∧ Ch y ((k + 1) % 5) then h.choose else x
  let c : Nat → α := fun n => Nat.rec b (fun k x => nx k x) n
  let V : Nat → Prop := fun n => Nat.rec True (fun k v => v ∧ ¬ T (c k)) n
  have hc0 : c 0 = b := rfl
  have hcS : ∀ k, c (k + 1) = nx k (c k) := fun _ => rfl
  have hV0 : V 0 := trivial
  have hVS : ∀ k, V (k + 1) ↔ (V k ∧ ¬ T (c k)) := fun _ => Iff.rfl
  have key : ∀ k, V k → Ch (c k) (k % 5) := by
    intro k
    induction k with
    | zero => intro _; exact hC.bot0 b hb
    | succ k ih =>
        intro h
        obtain ⟨h1, h2⟩ := (hVS k).mp h
        have hc := ih h1
        have hex : ∃ y, I.rho (c k) y = po ∧ Ch y ((k + 1) % 5) := by
          rcases hC.suc (c k) (k % 5) (Nat.mod_lt _ (by omega)) hc with ht | ⟨y, hy1, hy2⟩
          · exact absurd ht h2
          · exact ⟨y, hy1, by have : (k % 5 + 1) % 5 = (k + 1) % 5 := by omega
                              rw [← this]; exact hy2⟩
        have he : c (k + 1) = hex.choose := by
          rw [hcS]; show (if h : _ then _ else _) = _; rw [dif_pos hex]
        rw [he]; exact hex.choose_spec.2
  refine ⟨c, V, hc0, hV0, fun k h => ((hVS k).mp h).1, hb, key, ?_, ?_, ?_⟩
  · intro k h
    obtain ⟨h1, h2⟩ := (hVS k).mp h
    have hc := key k h1
    have hex : ∃ y, I.rho (c k) y = po ∧ Ch y ((k + 1) % 5) := by
      rcases hC.suc (c k) (k % 5) (Nat.mod_lt _ (by omega)) hc with ht | ⟨y, hy1, hy2⟩
      · exact absurd ht h2
      · exact ⟨y, hy1, by have : (k % 5 + 1) % 5 = (k + 1) % 5 := by omega
                          rw [← this]; exact hy2⟩
    have he : c (k + 1) = hex.choose := by
      rw [hcS]; show (if h : _ then _ else _) = _; rw [dif_pos hex]
    rw [he]; exact hex.choose_spec.1
  · intro k h1 h2
    exact Classical.byContradiction (fun h => h2 ((hVS k).mpr ⟨h1, h⟩))
  · intro k _ ht h
    exact ((hVS k).mp h).2 ht

variable {c : Nat → α} {V : Nat → Prop} (hW : Walk I Ch B T c V)

omit hI hd hC in
theorem Walk.le (hW : Walk I Ch B T c V) {k l : Nat} (h : V l) (hkl : k ≤ l) : V k := by
  induction l with
  | zero => have : k = 0 := by omega
            subst this; exact h
  | succ l ih =>
      rcases Nat.lt_or_ge k (l + 1) with h1 | h1
      · exact ih (hW.vS l h) (by omega)
      · have : k = l + 1 := by omega
        subst this; exact h

include hW

theorem walk2 : ∀ k, V (k + 2) → I.rho (c k) (c (k + 2)) = pp := by
  intro k
  induction k with
  | zero =>
      intro h
      rcases cmp hI hd hC (by omega : (0:Nat) < 5) (by omega : (2:Nat) < 5)
        (hC.bot0 _ hW.b0) (hW.col 2 h) (by omega) (by omega) (by omega) with h1 | h1
      · exact h1
      · exact absurd (ppi_of hI hd h1) (hC.bot1 _ _ 2 (by omega) hW.b0 (hW.col 2 h))
  | succ k ih =>
      intro h
      have h2 := ih (hW.vS _ h)
      have hk := hW.le h (by omega : k ≤ k + 1 + 2)
      have hk1 := hW.le h (by omega : k + 1 ≤ k + 1 + 2)
      rcases cmp hI hd hC (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
        (hW.col _ hk1) (hW.col _ h) (by omega) (by omega) (by omega) with h1 | h1
      · exact h1
      · exfalso
        rcases cmp hI hd hC (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
          (hW.col _ hk) (hW.col _ h) (by omega) (by omega) (by omega) with h3 | h3
        · exact pp_po (pp_trans hI hd h3 h1) (hW.nxt k hk1)
        · exact pp_po (pp_trans hI hd h3 h2) (po_symm hI hd (hW.nxt (k + 2) h))

theorem walk3 (k : Nat) (h : V (k + 3)) : I.rho (c k) (c (k + 3)) = pp := by
  have hk := hW.le h (by omega : k ≤ k + 3)
  rcases cmp hI hd hC (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
    (hW.col _ hk) (hW.col _ h) (by omega) (by omega) (by omega) with h3 | h3
  · exact h3
  · exact (pp_po (pp_trans hI hd h3 (walk2 hI hd hC hW k (hW.vS _ h)))
      (po_symm hI hd (hW.nxt (k + 2) h))).elim

/-- further apart than one step: strictly increasing -/
theorem walk_lt : ∀ (d k : Nat), V (k + 2 + d) → I.rho (c k) (c (k + 2 + d)) = pp
  | 0, k, h => walk2 hI hd hC hW k h
  | 1, k, h => walk3 hI hd hC hW k h
  | d + 2, k, h => by
      have h1 := walk_lt d k (hW.le h (by omega))
      have h2 := walk2 hI hd hC hW (k + 2 + d) h
      exact pp_trans hI hd h1 h2

theorem walk_lt' {k l : Nat} (hkl : k + 2 ≤ l) (h : V l) : I.rho (c k) (c l) = pp := by
  obtain ⟨d, rfl⟩ : ∃ d, l = k + 2 + d := ⟨l - (k + 2), by omega⟩
  exact walk_lt hI hd hC hW d k h

/-! ### The index of an arbitrary chain region -/

omit hI hd hC hW in
/-- `x` sits at index `p`: right colour, and equal or overlapping to a neighbour in the walk. -/
def Idx (I : Interp α) (Ch : α → Nat → Prop) (c : Nat → α) (V : Nat → Prop) (x : α) (p : Nat) :
    Prop :=
  V p ∧ Ch x (p % 5) ∧
    (x = c p ∨ (V (p + 1) ∧ I.rho x (c (p + 1)) = po) ∨ (∃ q, p = q + 1 ∧ I.rho x (c q) = po))

theorem idx_near {x : α} {i l : Nat} (hi : i < 5) (hx : Ch x i) (hl : V l)
    (h : x = c l ∨ I.rho x (c l) = po) : ∃ p, Idx I Ch c V x p := by
  rcases h with h | h
  · subst h; exact ⟨l, hl, hW.col l hl, Or.inl rfl⟩
  · rcases hC.nbr x (c l) i (l % 5) hi (Nat.mod_lt _ (by omega)) hx (hW.col l hl) h with h1 | h1
    · -- colour one less
      cases l with
      | zero =>
          have : i = 4 := by omega
          subst this
          exact absurd (po_symm hI hd h) (hC.bot2 _ _ hW.b0 hx)
      | succ q =>
          refine ⟨q, hW.vS _ hl, ?_, Or.inr (Or.inl ⟨hl, h⟩)⟩
          have : q % 5 = i := by omega
          rw [this]; exact hx
    · -- colour one more
      rcases Classical.em (V (l + 1)) with hv | hv
      · refine ⟨l + 1, hv, ?_, Or.inr (Or.inr ⟨l, rfl, h⟩)⟩
        have : (l + 1) % 5 = i := by omega
        rw [this]; exact hx
      · have ht := hW.fin l hl hv
        have h0 := hC.col _ _ _ (Nat.mod_lt _ (by omega)) (by omega) (hW.col l hl) (hC.top0 _ ht)
        have : i = 1 := by omega
        subst this
        exact absurd (po_symm hI hd h) (hC.top2 _ _ ht hx)

theorem idx_below {x : α} {i : Nat} (hi : i < 5) (hx : Ch x i) :
    ∀ l, V l → I.rho x (c l) = pp → ∃ p, Idx I Ch c V x p := by
  intro l
  induction l with
  | zero =>
      intro _ h
      exact absurd (ppi_of hI hd h) (hC.bot1 _ _ i hi hW.b0 hx)
  | succ l ih =>
      intro hl h
      have hl' := hW.vS _ hl
      cases hr : I.rho x (c l) with
      | eq => exact idx_near hI hd hC hW hi hx hl' (Or.inl (hI.eq_id _ _ (hd _) (hd _) hr))
      | pp => exact ih hl' hr
      | ppi => exact (pp_po (pp_trans hI hd (pp_of hI hd hr) h) (hW.nxt l hl)).elim
      | po => exact idx_near hI hd hC hW hi hx hl' (Or.inr hr)
      | dr => exact absurd hr (hC.ndr _ _ _ _ hi (Nat.mod_lt _ (by omega)) hx (hW.col l hl'))

theorem idx_up2 {x : α} {p : Nat} (h : Idx I Ch c V x p) (hv : V (p + 2)) :
    I.rho x (c (p + 2)) = pp := by
  obtain ⟨_, hx, h⟩ := h
  rcases h with h | ⟨h1, h⟩ | ⟨q, rfl, h⟩
  · subst h; exact walk2 hI hd hC hW p hv
  · rcases cmp hI hd hC (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hx (hW.col _ hv)
      (by omega) (by omega) (by omega) with h2 | h2
    · exact h2
    · exfalso
      rcases Classical.em (V (p + 3)) with h3 | h3
      · rcases cmp hI hd hC (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hx (hW.col _ h3)
          (by omega) (by omega) (by omega) with h4 | h4
        · exact pp_po (pp_trans hI hd h2 h4) (hW.nxt (p + 2) h3)
        · exact pp_po (pp_trans hI hd (walk2 hI hd hC hW (p + 1) h3) h4) (po_symm hI hd h)
      · exact hC.top1 _ _ _ (Nat.mod_lt _ (by omega)) (hW.fin _ hv h3) hx h2
  · rcases cmp hI hd hC (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hx (hW.col _ hv)
      (by omega) (by omega) (by omega) with h2 | h2
    · exact h2
    · exact (pp_po (pp_trans hI hd (walk3 hI hd hC hW q hv) h2) (po_symm hI hd h)).elim

theorem idx_up3 {x : α} {p : Nat} (h : Idx I Ch c V x p) (hv : V (p + 3)) :
    I.rho x (c (p + 3)) = pp := by
  have h2 := idx_up2 hI hd hC hW h (hW.vS _ hv)
  rcases cmp hI hd hC (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) h.2.1 (hW.col _ hv)
    (by omega) (by omega) (by omega) with h3 | h3
  · exact h3
  · exact (pp_po (pp_trans hI hd h3 h2) (po_symm hI hd (hW.nxt (p + 2) hv))).elim

theorem idx_dn2 {x : α} {p : Nat} (h : Idx I Ch c V x (p + 2)) : I.rho (c p) x = pp := by
  obtain ⟨hv, hx, h⟩ := h
  have hp := hW.le hv (by omega : p ≤ p + 2)
  rcases cmp hI hd hC (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hx (hW.col _ hp)
    (by omega) (by omega) (by omega) with h2 | h2
  · exfalso
    rcases h with h | ⟨h1, h⟩ | ⟨q, hq, h⟩
    · subst h; exact pp_irr hI hd h2 (walk2 hI hd hC hW p hv)
    · exact pp_po (pp_trans hI hd h2 (walk3 hI hd hC hW p h1)) h
    · have : q = p + 1 := by omega
      subst this
      cases p with
      | zero => exact hC.bot1 _ _ _ (Nat.mod_lt _ (by omega)) hW.b0 hx (ppi_of hI hd h2)
      | succ r =>
          have hr := hW.le hv (by omega : r ≤ r + 1 + 2)
          rcases cmp hI hd hC (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hx (hW.col _ hr)
            (by omega) (by omega) (by omega) with h4 | h4
          · exact pp_po (pp_trans hI hd h4 (walk2 hI hd hC hW r (hW.vS _ hv))) h
          · exact pp_po (pp_trans hI hd h4 h2) (hW.nxt r hp)
  · exact h2

theorem idx_dn3 {x : α} {p : Nat} (h : Idx I Ch c V x (p + 3)) : I.rho (c p) x = pp := by
  have h2 := idx_dn2 hI hd hC hW (p := p + 1) h
  have hp := hW.le h.1 (by omega : p ≤ p + 3)
  have hp1 := hW.le h.1 (by omega : p + 1 ≤ p + 3)
  rcases cmp hI hd hC (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) h.2.1 (hW.col _ hp)
    (by omega) (by omega) (by omega) with h3 | h3
  · exact (pp_po (pp_trans hI hd h2 h3) (po_symm hI hd (hW.nxt p hp1))).elim
  · exact h3

/-! ## 5. The position of a configuration region -/

omit hI hd hC hW in
/-- What the position axioms say (colour predicate `U`). -/
structure Pos (I : Interp α) (Ch : α → Nat → Prop) (T : α → Prop) (U : α → Nat → Prop) : Prop where
  wit : ∀ z i, i < 5 → U z i → ∃ x, I.rho z x = po ∧ Ch x i
  only : ∀ z x i j, i < 5 → j < 5 → U z i → Ch x j → I.rho z x = po → j = i
  nab : ∀ z x i j, i < 5 → j < 5 → U z i → Ch x j → I.rho z x ≠ ppi
  ntop : ∀ z x i, i < 5 → U z i → T x → I.rho z x ≠ po

omit hI hd hC hW in
/-- `z` is at position `p`: disjoint from everything below, inside everything above. -/
structure At (I : Interp α) (T : α → Prop) (U : α → Nat → Prop) (c : Nat → α) (V : Nat → Prop)
    (z : α) (p : Nat) : Prop where
  v : V p
  u : U z (p % 5)
  up : ∀ l, V l → p + 2 ≤ l → I.rho z (c l) = pp
  dn : ∀ l, l + 2 ≤ p → I.rho z (c l) = dr
  tp : ∀ l, V l → T (c l) → I.rho z (c l) = pp

variable {U : α → Nat → Prop} (hP : Pos I Ch T U)
include hP

theorem at_of {z x : α} {i p : Nat} (hi : i < 5) (hz : U z i) (hzx : I.rho z x = po) (hx : Ch x i)
    (h : Idx I Ch c V x p) (htp : ∀ l, V l → T (c l) → I.rho z (c l) = pp) :
    At I T U c V z p := by
  have hpi : p % 5 = i := hC.col x _ _ (Nat.mod_lt _ (by omega)) hi h.2.1 hx
  have up' : ∀ l, V l → l % 5 ≠ i → I.rho x (c l) = pp → I.rho z (c l) = pp := by
    intro l hl hne hxl
    rcases po_up hI hd hzx hxl with h1 | h1
    · exact h1
    · exact absurd (hP.only z _ i _ hi (Nat.mod_lt _ (by omega)) hz (hW.col l hl) h1) hne
  have dn' : ∀ l, V l → l % 5 ≠ i → I.rho (c l) x = pp → I.rho z (c l) = dr := by
    intro l hl hne hlx
    cases hr : I.rho z (c l) with
    | eq =>
        have := hI.eq_id _ _ (hd _) (hd _) hr
        subst this
        exact (pp_po hlx hzx).elim
    | pp => exact (pp_po (pp_trans hI hd hr hlx) hzx).elim
    | ppi => exact absurd hr (hP.nab z _ i _ hi (Nat.mod_lt _ (by omega)) hz (hW.col l hl))
    | po => exact absurd (hP.only z _ i _ hi (Nat.mod_lt _ (by omega)) hz (hW.col l hl) hr) hne
    | dr => rfl
  refine ⟨h.1, hpi ▸ hz, ?_, ?_, htp⟩
  · intro l hl hpl
    rcases Nat.lt_or_ge l (p + 4) with h4 | h4
    · rcases Nat.lt_or_ge l (p + 3) with h3 | h3
      · have : l = p + 2 := by omega
        subst this
        exact up' _ hl (by omega) (idx_up2 hI hd hC hW h hl)
      · have : l = p + 3 := by omega
        subst this
        exact up' _ hl (by omega) (idx_up3 hI hd hC hW h hl)
    · have h2 := hW.le hl (by omega : p + 2 ≤ l)
      exact pp_trans hI hd (up' _ h2 (by omega) (idx_up2 hI hd hC hW h h2))
        (walk_lt' hI hd hC hW (by omega) hl)
  · intro l hpl
    have hl := hW.le h.1 (by omega : l ≤ p)
    rcases Nat.lt_or_ge p (l + 4) with h4 | h4
    · rcases Nat.lt_or_ge p (l + 3) with h3 | h3
      · have : p = l + 2 := by omega
        subst this
        exact dn' _ hl (by omega) (idx_dn2 hI hd hC hW h)
      · have : p = l + 3 := by omega
        subst this
        exact dn' _ hl (by omega) (idx_dn3 hI hd hC hW h)
    · obtain ⟨r, rfl⟩ : ∃ r, p = r + 2 := ⟨p - 2, by omega⟩
      have hr := hW.le h.1 (by omega : r ≤ r + 2)
      have h2 := dn' r hr (by omega) (idx_dn2 hI hd hC hW h)
      exact dr_symm hI hd (dr_down hI hd (walk_lt' hI hd hC hW (by omega : l + 2 ≤ r) hr)
        (dr_symm hI hd h2))

/-- the start: overlapping the bottom means position 0 -/
theorem at_start {z b : α} (hz : U z 0) (hb : B b) (hzb : I.rho z b = po) : At I T U c V z 0 := by
  have hbc : b = c 0 := bot_unique hI hd hC hb hW.b0
  subst hbc
  refine at_of hI hd hC hW hP (by omega) hz hzb (hC.bot0 _ hb)
    ⟨hW.v0, hC.bot0 _ hb, Or.inl rfl⟩ ?_
  intro l hl ht
  have h0 := hC.col _ _ _ (Nat.mod_lt _ (by omega)) (by omega) (hW.col l hl) (hC.top0 _ ht)
  cases l with
  | zero => exact absurd hzb (hP.ntop z _ 0 (by omega) hz ht)
  | succ l =>
      rcases po_up hI hd hzb (walk_lt' hI hd hC hW (by omega : 0 + 2 ≤ l + 1) hl) with h1 | h1
      · exact h1
      · exact absurd h1 (hP.ntop z _ 0 (by omega) hz ht)

/-- overlapping the bottom at position `p` means `p = 0`: THE ZERO TEST -/
theorem at_zero {z b : α} {p : Nat} (hz : At I T U c V z p) (hb : B b) (hzb : I.rho z b = po) :
    p = 0 := by
  have hbc : b = c 0 := bot_unique hI hd hC hb hW.b0
  subst hbc
  have h0 := hP.only z _ (p % 5) 0 (Nat.mod_lt _ (by omega)) (by omega) hz.u (hC.bot0 _ hb) hzb
  rcases Nat.lt_or_ge p 2 with h | h
  · omega
  · have := hz.dn 0 (by omega)
    rw [hzb] at this; exact Atom.noConfusion this

/-- overlapping configuration regions are at most three positions apart -/
theorem at_step {z z' : α} {p j : Nat} (hz : At I T U c V z p) (hzz : I.rho z z' = po)
    (hj : j < 5) (hz' : U z' j) :
    ∃ p', At I T U c V z' p' ∧ p' ≤ p + 3 ∧ p ≤ p' + 3 ∧ p' % 5 = j := by
  obtain ⟨x, hx1, hx2⟩ := hP.wit z' j hj hz'
  -- `z'` lies inside a walk region as soon as `z` does and the colour is wrong for overlap
  have lift : ∀ l, V l → I.rho z (c l) = pp → I.rho z' (c l) ≠ po → I.rho z' (c l) = pp := by
    intro l _ h1 h2
    rcases po_up hI hd (po_symm hI hd hzz) h1 with h | h
    · exact h
    · exact absurd h h2
  have htp : ∀ l, V l → T (c l) → I.rho z' (c l) = pp := fun l hl ht =>
    lift l hl (hz.tp l hl ht) (hP.ntop z' _ j hj hz' ht)
  have hex : ∃ l, V l ∧ I.rho z' (c l) = pp := by
    rcases Classical.em (V (p + 3)) with h3 | h3
    · have h2 := hW.vS _ h3
      rcases Nat.lt_or_ge 0 (if (p + 2) % 5 = j then 1 else 0) with hh | hh
      · have he : (p + 2) % 5 = j := by
          rcases Classical.em ((p + 2) % 5 = j) with h | h
          · exact h
          · rw [if_neg h] at hh; omega
        exact ⟨p + 3, h3, lift _ h3 (hz.up _ h3 (by omega)) (fun h => by
          have := hP.only z' _ j _ hj (Nat.mod_lt _ (by omega)) hz' (hW.col _ h3) h
          omega)⟩
      · have he : (p + 2) % 5 ≠ j := by
          intro h; rw [if_pos h] at hh; omega
        exact ⟨p + 2, h2, lift _ h2 (hz.up _ h2 (by omega)) (fun h =>
          he (hP.only z' _ j _ hj (Nat.mod_lt _ (by omega)) hz' (hW.col _ h2) h))⟩
    · rcases Classical.em (V (p + 2)) with h2 | h2
      · exact ⟨p + 2, h2, htp _ h2 (hW.fin _ h2 h3)⟩
      · rcases Classical.em (V (p + 1)) with h1 | h1
        · exact ⟨p + 1, h1, htp _ h1 (hW.fin _ h1 h2)⟩
        · exact ⟨p, hz.v, htp _ hz.v (hW.fin _ hz.v h1)⟩
  obtain ⟨l, hl, hzl⟩ := hex
  have hidx : ∃ p', Idx I Ch c V x p' := by
    cases hr : I.rho x (c l) with
    | eq => exact idx_near hI hd hC hW hj hx2 hl (Or.inl (hI.eq_id _ _ (hd _) (hd _) hr))
    | pp => exact idx_below hI hd hC hW hj hx2 l hl hr
    | ppi => exact (pp_po (pp_trans hI hd hzl (pp_of hI hd hr)) hx1).elim
    | po => exact idx_near hI hd hC hW hj hx2 hl (Or.inr hr)
    | dr => exact absurd hr (hC.ndr _ _ _ _ hj (Nat.mod_lt _ (by omega)) hx2 (hW.col l hl))
  obtain ⟨p', hp'⟩ := hidx
  have hA := at_of hI hd hC hW hP hj hz' hx1 hx2 hp' htp
  have far : ∀ {u v : α} {s t : Nat}, At I T U c V u s → At I T U c V v t → I.rho u v = po →
      t ≤ s + 3 := by
    intro u v s t hu hv huv
    rcases Nat.lt_or_ge (s + 3) t with h | h
    · exfalso
      have h1 := hu.up (s + 2) (hW.le hv.v (by omega)) (by omega)
      have h2 := hv.dn (s + 2) (by omega)
      have := dr_down hI hd h1 (dr_symm hI hd h2)
      rw [huv] at this; exact Atom.noConfusion this
    · exact h
  exact ⟨p', hA, far hz hA hzz, far hA hz (po_symm hI hd hzz),
    hC.col x _ _ (Nat.mod_lt _ (by omega)) hj hp'.2.1 hx2⟩

end chain

/-! ## 6. From a model of the concept to an infinite run -/

section sound
variable {α : Type} {I : Interp α}

/-- the axioms, read as statements about the model -/
structure Good (I : Interp α) (h : Concept) (M : List Instr) : Prop where
  chain : ∀ a, a < 3 → Chain I (fun x i => I.val (aC a i) x) (I.val (aB a)) (I.val (aT a))
  pos : ∀ a, a < 3 →
    Pos I (fun x i => I.val (aC a i) x) (I.val (aT a)) (fun x i => I.val (aU a i) x)
  state : ∀ z q i j k, q < M.length → i < 5 → j < 5 → k < 5 → I.val (aQ q) z → I.val (aU 0 i) z →
    I.val (aU 1 j) z → I.val (aU 2 k) z → sat I z (trans h M q i j k)

theorem good_of (_ : RCC5Interp I) (hd : ∀ x, I.dom x) (h : Concept) (M : List Instr)
    (hs : ∀ x, sat I x (axioms h M)) : Good I h M := by
  have hA : ∀ x a, a < 3 → sat I x (botAx a) ∧ sat I x (topAx a) ∧
      ∀ i, i < 5 → sat I x (chainAx a i) ∧ sat I x (posAx a i) := by
    intro x a ha
    obtain ⟨⟨h1, h2⟩, h3⟩ := (sat_allB x 3 _).mp (hs x).1 a ha
    exact ⟨h1, h2, fun i hi => (sat_allB x 5 _).mp h3 i hi⟩
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    have hc : ∀ x i, i < 5 → I.val (aC a i) x → _ := fun x i hi hx =>
      (sat_imp x _ _).mp (((hA x a ha).2.2 i hi).1) hx
    have hb : ∀ x, I.val (aB a) x → _ := fun x hx => (sat_imp x _ _).mp ((hA x a ha).1) hx
    have ht : ∀ x, I.val (aT a) x → _ := fun x hx => (sat_imp x _ _).mp ((hA x a ha).2.1) hx
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y i j hi hj hx hy hr
      exact (sat_allB x 5 _).mp (hc x i hi hx).1 j hj y (hd y) hr hy
    · intro x i j hi hj hx hy
      have := (sat_allB x 5 _).mp (hc x i hi hx).2.1 j hj
      rcases Classical.em (j = i) with h | h
      · exact h.symm
      · rw [if_neg h] at this; exact absurd hy this
    · intro x y i j hi hj hx hy hr
      have := (sat_allB x 5 _).mp (hc x i hi hx).2.2.1 j hj
      cases hb : adj i j with
      | true =>
          simp only [adj, Bool.or_eq_true, beq_iff_eq] at hb
          exact hb
      | false =>
          rw [hb] at this
          exact absurd hy (this y (hd y) hr)
    · intro x i hi hx
      rcases (hc x i hi hx).2.2.2 with h | ⟨y, _, h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨y, h1, h2⟩
    · intro x hx; exact (hb x hx).1
    · intro x y j hj hx hy hr
      exact (sat_allB x 5 _).mp (hb x hx).2.1 j hj y (hd y) hr hy
    · intro x y hx hy hr
      exact (hb x hx).2.2 y (hd y) hr hy
    · intro x hx; exact (ht x hx).1
    · intro x y j hj hx hy hr
      exact (sat_allB x 5 _).mp (ht x hx).2.1 j hj y (hd y) hr hy
    · intro x y hx hy hr
      exact (ht x hx).2.2 y (hd y) hr hy
  · intro a ha
    have hu : ∀ x i, i < 5 → I.val (aU a i) x → _ := fun x i hi hx =>
      (sat_imp x _ _).mp (((hA x a ha).2.2 i hi).2) hx
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro z i hi hz
      obtain ⟨y, _, h1, h2⟩ := (hu z i hi hz).1
      exact ⟨y, h1, h2⟩
    · intro z x i j hi hj hz hx hr
      have := (sat_allB z 5 _).mp (hu z i hi hz).2.1 j hj
      rcases Classical.em (j = i) with h | h
      · exact h
      · rw [if_neg h] at this; exact absurd hx (this x (hd x) hr)
    · intro z x i j hi hj hz hx hr
      exact (sat_allB z 5 _).mp (hu z i hi hz).2.2.1 j hj x (hd x) hr hx
    · intro z x i hi hz hx hr
      exact (hu z i hi hz).2.2.2 x (hd x) hr hx
  · intro z q i j k hq hi hj hk h0 h1 h2 h3
    have := (sat_allB z 5 _).mp ((sat_allB z 5 _).mp ((sat_allB z 5 _).mp
      ((sat_allB z _ _).mp (hs z).2 q hq) i hi) j hj) k hk
    exact (sat_imp _ _ _).mp ((sat_imp _ _ _).mp ((sat_imp _ _ _).mp ((sat_imp _ _ _).mp this h0) h1) h2) h3

/-- One walk per chain. -/
structure Setup (I : Interp α) (c : Nat → Nat → α) (V : Nat → Nat → Prop) : Prop where
  walk : ∀ a, a < 3 → Walk I (fun x i => I.val (aC a i) x) (I.val (aB a)) (I.val (aT a)) (c a) (V a)

/-- `z` is at the positions `m n t` on the three chains -/
structure Here (I : Interp α) (c : Nat → Nat → α) (V : Nat → Nat → Prop) (z : α) (m n t : Nat) :
    Prop where
  h0 : At I (I.val (aT 0)) (fun x i => I.val (aU 0 i) x) (c 0) (V 0) z m
  h1 : At I (I.val (aT 1)) (fun x i => I.val (aU 1 i) x) (c 1) (V 1) z n
  h2 : At I (I.val (aT 2)) (fun x i => I.val (aU 2 i) x) (c 2) (V 2) z t

variable {h : Concept} {M : List Instr} (hI : RCC5Interp I) (hd : ∀ x, I.dom x) (hG : Good I h M)
  {c : Nat → Nat → α} {V : Nat → Nat → Prop} (hS : Setup I c V)
include hI hd hG hS

/-- the three counters move together, each by what its colour says -/
theorem next_here {z : α} {m n t q i j k : Nat} (hz : Here I c V z m n t)
    (hn : sat I z (next h M q i j k)) :
    ∃ z' m' n' t', sat I z' (stC h M q) ∧ Here I c V z' m' n' t' ∧
      (m' ≤ m + 3 ∧ m ≤ m' + 3 ∧ m' % 5 = i % 5) ∧ (n' ≤ n + 3 ∧ n ≤ n' + 3 ∧ n' % 5 = j % 5) ∧
      (t' ≤ t + 3 ∧ t ≤ t' + 3 ∧ t' % 5 = k % 5) := by
  obtain ⟨z', _, hr, h1, h2, h3, h4⟩ := hn
  obtain ⟨m', a1, a2, a3, a4⟩ := at_step hI hd (hG.chain 0 (by omega)) (hS.walk 0 (by omega))
    (hG.pos 0 (by omega)) hz.h0 hr (Nat.mod_lt i (by omega)) h2
  obtain ⟨n', b1, b2, b3, b4⟩ := at_step hI hd (hG.chain 1 (by omega)) (hS.walk 1 (by omega))
    (hG.pos 1 (by omega)) hz.h1 hr (Nat.mod_lt j (by omega)) h3
  obtain ⟨t', c1, c2, c3, c4⟩ := at_step hI hd (hG.chain 2 (by omega)) (hS.walk 2 (by omega))
    (hG.pos 2 (by omega)) hz.h2 hr (Nat.mod_lt k (by omega)) h4
  exact ⟨z', m', n', t', h1, ⟨a1, b1, c1⟩, ⟨a2, a3, a4⟩, ⟨b2, b3, b4⟩, ⟨c2, c3, c4⟩⟩

/-- **ONE STEP.**  A region at the positions of a configuration has an overlapping region at the
    positions of the NEXT configuration of the machine. -/
theorem one_step {z : α} {s : Cfg} {t : Nat} (hq : s.pc < M.length) (hzq : I.val (aQ s.pc) z)
    (hz : Here I c V z s.a s.b t) :
    ∃ z', sat I z' (stC h M (step M s).pc) ∧
      Here I c V z' (step M s).a (step M s).b (t + 1) := by
  have ht := hG.state z s.pc (s.a % 5) (s.b % 5) (t % 5) hq (Nat.mod_lt _ (by omega))
    (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hzq hz.h0.u hz.h1.u hz.h2.u
  have hget : M[s.pc]? = some M[s.pc] := List.getElem?_eq_getElem hq
  unfold trans at ht
  unfold step
  rw [hget] at ht ⊢
  cases hins : M[s.pc] with
  | inc r q =>
      rw [hins] at ht
      cases r with
      | false =>
          obtain ⟨z', m', n', t', e1, e2, e3, e4, e5⟩ := next_here hI hd hG hS hz ht
          have : m' = s.a + 1 := by omega
          have : n' = s.b := by omega
          have : t' = t + 1 := by omega
          subst_vars
          exact ⟨z', e1, e2⟩
      | true =>
          obtain ⟨z', m', n', t', e1, e2, e3, e4, e5⟩ := next_here hI hd hG hS hz ht
          have : m' = s.a := by omega
          have : n' = s.b + 1 := by omega
          have : t' = t + 1 := by omega
          subst_vars
          exact ⟨z', e1, e2⟩
  | dec r qz qn =>
      rw [hins] at ht
      cases r with
      | false =>
          rcases ht with ⟨⟨b, _, hzb, hb⟩, ht⟩ | ht
          · have h0 := at_zero hI hd (hG.chain 0 (by omega)) (hS.walk 0 (by omega))
              (hG.pos 0 (by omega)) hz.h0 hb hzb
            obtain ⟨z', m', n', t', e1, e2, e3, e4, e5⟩ := next_here hI hd hG hS hz ht
            have : m' = s.a := by omega
            have : n' = s.b := by omega
            have : t' = t + 1 := by omega
            subst_vars
            simp only [h0, if_true]
            exact ⟨z', e1, by rw [← h0]; exact e2⟩
          · obtain ⟨z', m', n', t', e1, e2, e3, e4, e5⟩ := next_here hI hd hG hS hz ht
            have hne : s.a ≠ 0 := by omega
            have : m' = s.a - 1 := by omega
            have : n' = s.b := by omega
            have : t' = t + 1 := by omega
            subst_vars
            simp only [hne, if_false]
            exact ⟨z', e1, e2⟩
      | true =>
          rcases ht with ⟨⟨b, _, hzb, hb⟩, ht⟩ | ht
          · have h0 := at_zero hI hd (hG.chain 1 (by omega)) (hS.walk 1 (by omega))
              (hG.pos 1 (by omega)) hz.h1 hb hzb
            obtain ⟨z', m', n', t', e1, e2, e3, e4, e5⟩ := next_here hI hd hG hS hz ht
            have : m' = s.a := by omega
            have : n' = s.b := by omega
            have : t' = t + 1 := by omega
            subst_vars
            simp only [h0, if_true]
            exact ⟨z', e1, by rw [← h0]; exact e2⟩
          · obtain ⟨z', m', n', t', e1, e2, e3, e4, e5⟩ := next_here hI hd hG hS hz ht
            have hne : s.b ≠ 0 := by omega
            have : m' = s.a := by omega
            have : n' = s.b - 1 := by omega
            have : t' = t + 1 := by omega
            subst_vars
            simp only [hne, if_false]
            exact ⟨z', e1, e2⟩

/-- The run, for as long as it does not halt. -/
theorem run_sim {z0 : α} (hs : sat I z0 (stC h M 0)) (h0 : Here I c V z0 0 0 0) :
    ∀ k, (∀ k', k' < k → (conf M k').pc < M.length) →
      ∃ z, sat I z (stC h M (conf M k).pc) ∧ Here I c V z (conf M k).a (conf M k).b k := by
  intro k
  induction k with
  | zero => intro _; exact ⟨z0, hs, h0⟩
  | succ k ih =>
      intro hk
      obtain ⟨z, h1, h2⟩ := ih (fun k' hk' => hk k' (by omega))
      have hq := hk k (by omega)
      unfold stC at h1
      rw [if_pos hq] at h1
      exact one_step hI hd hG hS hq h1 h2

end sound

/-- Everything a model of `enc h M` provides. -/
theorem enc_unpack {α : Type} {I : Interp α} (hI : RCC5Interp I) (hd : ∀ x, I.dom x) {h : Concept}
    {M : List Instr} {z0 : α} (hs : sat I z0 (enc h M)) :
    Good I h M ∧ ∃ c V, Setup I c V ∧ Here I c V z0 0 0 0 ∧ sat I z0 (stC h M 0) := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := hs
  have hG := good_of hI hd h M (fun x => (sat_ev hI z0 (hd z0) _).mp h3 x (hd x))
  refine ⟨hG, ?_⟩
  have hst : ∀ a, a < 3 → ∃ c V, Walk I (fun x i => I.val (aC a i) x) (I.val (aB a)) (I.val (aT a)) c V ∧
      At I (I.val (aT a)) (fun x i => I.val (aU a i) x) c V z0 0 := by
    intro a ha
    obtain ⟨hu, b, _, hzb, hb⟩ := (sat_allB z0 3 _).mp h2 a ha
    obtain ⟨c, V, _, hW⟩ := exists_walk (hG.chain a ha) hb
    exact ⟨c, V, hW, at_start hI hd (hG.chain a ha) hW (hG.pos a ha) hu hb hzb⟩
  obtain ⟨c0, V0, w0, a0⟩ := hst 0 (by omega)
  obtain ⟨c1, V1, w1, a1⟩ := hst 1 (by omega)
  obtain ⟨c2, V2, w2, a2⟩ := hst 2 (by omega)
  refine ⟨fun a => match a with | 0 => c0 | 1 => c1 | _ => c2,
    fun a => match a with | 0 => V0 | 1 => V1 | _ => V2, ⟨?_⟩, ⟨a0, a1, a2⟩, h1⟩
  intro a ha
  match a, ha with
  | 0, _ => exact w0
  | 1, _ => exact w1
  | 2, _ => exact w2

/-- every element may be assumed to be in the domain -/
theorem total_of_satisfiable {C0 : Concept} (h : Satisfiable C0) :
    ∃ (α : Type) (I : Interp α), RCC5Interp I ∧ (∀ x, I.dom x) ∧ ∃ x, sat I x C0 := by
  obtain ⟨α, I, hI, x, hx, hs⟩ := h
  refine ⟨{v : α // I.dom v}, ⟨fun _ => True, fun a b => I.rho a.val b.val, fun n a => I.val n a.val⟩,
    ⟨?_, ?_, ?_, ?_⟩, fun _ => trivial, ⟨x, hx⟩, (sat_subtype I C0 x hx).mp hs⟩
  · intro a _; exact hI.refl_eq _ a.2
  · intro a b _ _ h; exact Subtype.ext (hI.eq_id _ _ a.2 b.2 h)
  · intro a b _ _; exact hI.conv_ _ _ a.2 b.2
  · intro a b d _ _ _; exact hI.comp_ _ _ _ a.2 b.2 d.2

/-- **SOUNDNESS.**  If the concept that forbids halting has a model, the machine does not halt. -/
theorem not_halts_of_sat {M : List Instr} (h : Satisfiable (enc .bot M)) : ¬ Halts M := by
  obtain ⟨α, I, hI, hd, z0, hs⟩ := total_of_satisfiable h
  obtain ⟨hG, c, V, hS, h0, hst⟩ := enc_unpack hI hd hs
  have hall : ∀ k, (conf M k).pc < M.length := by
    intro k
    induction k using Nat.strongRecOn with
    | _ k ih =>
        obtain ⟨z, h1, _⟩ := run_sim hI hd hG hS hst h0 k ih
        rcases Nat.lt_or_ge (conf M k).pc M.length with h | h
        · exact h
        · unfold stC at h1
          rw [if_neg (by omega)] at h1
          exact h1.elim
  rintro ⟨k, hk⟩
  have := hall k
  omega


/-! ## 7. The same for finite models -/

theorem no_inj {α : Type} : ∀ (l : List α) (f : Nat → α), (∀ i j, f i = f j → i = j) →
    (∀ i, f i ∈ l) → False
  | [], f, _, hl => nomatch hl 0
  | a :: as, f, hf, hl => by
      rcases Classical.em (∃ n, f n = a) with ⟨n, hn⟩ | hne
      · refine no_inj as (fun i => f (i + n + 1)) (fun i j h => ?_) (fun i => ?_)
        · have := hf _ _ h; omega
        · have h1 := hl (i + n + 1)
          cases h1 with
          | head => have := hf _ _ hn; omega
          | tail _ h => exact h
      · refine no_inj as f hf (fun i => ?_)
        have h1 := hl i
        cases h2 : h1 with
        | head => exact absurd ⟨i, rfl⟩ hne
        | tail _ h => exact h

/-- **SOUNDNESS, FINITE MODELS.**  If the concept that allows the run to end in a halted state has
    a FINITE model, the machine halts. -/
theorem halts_of_finSat {M : List Instr} (h : FinSatisfiable (enc .top M)) : Halts M := by
  obtain ⟨α, I0, hI0, ⟨l0, hl0⟩, x0, hx0, hs0⟩ := h
  -- pass to the domain
  let I : Interp {v : α // I0.dom v} :=
    ⟨fun _ => True, fun a b => I0.rho a.val b.val, fun n a => I0.val n a.val⟩
  have hI : RCC5Interp I := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a _; exact hI0.refl_eq _ a.2
    · intro a b _ _ h; exact Subtype.ext (hI0.eq_id _ _ a.2 b.2 h)
    · intro a b _ _; exact hI0.conv_ _ _ a.2 b.2
    · intro a b d _ _ _; exact hI0.comp_ _ _ _ a.2 b.2 d.2
  have hd : ∀ x, I.dom x := fun _ => trivial
  obtain ⟨l, hl⟩ := enum_sub I0.dom l0
  have hs : sat I ⟨x0, hx0⟩ (enc .top M) := (sat_subtype I0 _ x0 hx0).mp hs0
  obtain ⟨hG, c, V, hS, h0, hst⟩ := enc_unpack hI hd hs
  apply Classical.byContradiction
  intro hn
  have hall : ∀ k, (conf M k).pc < M.length := fun k => by
    rcases Nat.lt_or_ge (conf M k).pc M.length with h | h
    · exact h
    · exact absurd ⟨k, h⟩ hn
  -- the clock never stops, so the clock chain is infinite
  have hV : ∀ k, V 2 k := fun k => by
    obtain ⟨z, _, h2⟩ := run_sim hI hd hG hS hst h0 k (fun k' _ => hall k')
    exact h2.h2.v
  have hW := hS.walk 2 (by omega)
  have hC := hG.chain 2 (by omega)
  have hlt : ∀ i j, i < j → c 2 i ≠ c 2 j := by
    intro i j hij he
    rcases Nat.lt_or_ge (i + 1) j with h | h
    · have h1 := walk_lt' hI hd hC hW h (hV j)
      rw [he, hI.refl_eq _ (hd _)] at h1; exact Atom.noConfusion h1
    · have : j = i + 1 := by omega
      subst this
      have h1 := hW.nxt i (hV _)
      rw [he, hI.refl_eq _ (hd _)] at h1; exact Atom.noConfusion h1
  refine no_inj l (c 2) (fun i j h => ?_) (fun i => hl _ (c 2 i).2 (hl0 _ (c 2 i).2))
  rcases Nat.lt_trichotomy i j with h1 | h1 | h1
  · exact absurd h (hlt i j h1)
  · exact h1
  · exact absurd h.symm (hlt j i h1)

/-! ## 8. From a run to a model -/

/-- position on chain `a` after `k` steps: the two counters and the clock -/
def pos (M : List Instr) (a k : Nat) : Nat :=
  match a with
  | 0 => (conf M k).a
  | 1 => (conf M k).b
  | _ => k

theorem step_near (M : List Instr) (s : Cfg) :
    ((step M s).a ≤ s.a + 1 ∧ s.a ≤ (step M s).a + 1) ∧
    ((step M s).b ≤ s.b + 1 ∧ s.b ≤ (step M s).b + 1) := by
  unfold step
  split
  · omega
  · simp only []; omega
  · simp only []; omega
  · split <;> (simp only []; omega)
  · split <;> (simp only []; omega)

theorem pos_near (M : List Instr) (a k : Nat) :
    pos M a (k + 1) ≤ pos M a k + 1 ∧ pos M a k ≤ pos M a (k + 1) + 1 := by
  match a with
  | 0 => exact (step_near M (conf M k)).1
  | 1 => exact (step_near M (conf M k)).2
  | a + 2 => simp only [pos]; omega

theorem pos_le (M : List Instr) (a : Nat) : ∀ k, pos M a k ≤ k
  | 0 => by match a with
            | 0 => exact Nat.le_refl 0
            | 1 => exact Nat.le_refl 0
            | a + 2 => exact Nat.le_refl 0
  | k + 1 => by have := pos_le M a k; have := pos_near M a k; omega

theorem pos_near' (M : List Instr) (a : Nat) {k k' : Nat} (h1 : ¬ k + 2 ≤ k') (h2 : ¬ k' + 2 ≤ k) :
    pos M a k ≤ pos M a k' + 1 := by
  rcases Nat.lt_trichotomy k k' with h | h | h
  · have : k' = k + 1 := by omega
    subst this; exact (pos_near M a k).2
  · subst h; omega
  · have : k = k' + 1 := by omega
    subst this; exact (pos_near M a k').1

/-- the regions of the intended model: chain regions and one configuration region per step -/
inductive Node
  | c (a l : Nat)
  | z (k : Nat)

def nlt (M : List Instr) : Node → Node → Prop
  | .c a l, .c a' l' => a = a' ∧ l + 2 ≤ l'
  | .z k, .c a l => pos M a k + 1 ≤ l
  | _, .z _ => False

def ndj (M : List Instr) : Node → Node → Prop
  | .c _ _, .c _ _ => False
  | .z k, .c a l => l < pos M a k
  | .c a l, .z k => l < pos M a k
  | .z k, .z k' => k + 2 ≤ k' ∨ k' + 2 ≤ k

/-- **THE MODEL** as an ordered-disjoint structure. -/
def OD (M : List Instr) : ODStruct Node where
  lt := nlt M
  disj := ndj M
  ltIrr := by
    rintro (⟨a, l⟩ | k) h
    · exact absurd h.2 (by omega)
    · exact h
  ltTr := by
    rintro (⟨a, l⟩ | k) (⟨a', l'⟩ | k') (⟨a'', l''⟩ | k'') h1 h2
    · exact ⟨h1.1.trans h2.1, by have := h1.2; have := h2.2; omega⟩
    · exact h2.elim
    · exact h1.elim
    · exact h1.elim
    · obtain ⟨rfl, h2⟩ := h2
      exact Nat.le_trans h1 (by omega)
    · exact h2.elim
    · exact h1.elim
    · exact h1.elim
  djSym := by
    rintro (⟨a, l⟩ | k) (⟨a', l'⟩ | k') h
    · exact h
    · exact h
    · exact h
    · exact h.symm
  djIrr := by
    rintro (⟨a, l⟩ | k) h
    · exact h
    · rcases h with h | h <;> omega
  ltNotDj := by
    rintro (⟨a, l⟩ | k) (⟨a', l'⟩ | k') h1 h2
    · exact h2
    · exact h1
    · have h1 : pos M a' k + 1 ≤ l' := h1
      have h2 : l' < pos M a' k := h2
      omega
    · exact h1
  djDown := by
    have key : ∀ k a l y, l < pos M a k → (y = .c a l ∨ nlt M y (.c a l)) → ndj M (.z k) y := by
      intro k a l y h hy
      rcases hy with rfl | hy
      · exact h
      · rcases y with ⟨a', l'⟩ | k'
        · obtain ⟨rfl, hy⟩ := hy
          show l' < pos M a' k
          omega
        · have hy : pos M a k' + 1 ≤ l := hy
          show k + 2 ≤ k' ∨ k' + 2 ≤ k
          rcases Classical.em (k + 2 ≤ k') with h1 | h1
          · exact Or.inl h1
          · rcases Classical.em (k' + 2 ≤ k) with h2 | h2
            · exact Or.inr h2
            · have := pos_near' M a h1 h2; omega
    have sym : ∀ x y, ndj M x y → ndj M y x := by
      rintro (⟨a, l⟩ | k) (⟨a', l'⟩ | k') h
      · exact h
      · exact h
      · exact h
      · exact h.symm
    rintro (⟨a, l⟩ | k) (⟨a', l'⟩ | k') x' y' h hx hy
    · exact h.elim
    · have : y' = .z k' := by
        rcases hy with hy | hy
        · exact hy
        · rcases y' with ⟨_, _⟩ | _ <;> exact hy.elim
      subst this
      exact sym _ _ (key k' a l x' h hx)
    · have : x' = .z k := by
        rcases hx with hx | hx
        · exact hx
        · rcases x' with ⟨_, _⟩ | _ <;> exact hx.elim
      subst this
      exact key k a' l' y' h hy
    · have h1 : x' = .z k := by
        rcases hx with hx | hx
        · exact hx
        · rcases x' with ⟨_, _⟩ | _ <;> exact hx.elim
      have h2 : y' = .z k' := by
        rcases hy with hy | hy
        · exact hy
        · rcases y' with ⟨_, _⟩ | _ <;> exact hy.elim
      subst h1; subst h2; exact h

theorem odNet_po_inv {N : Type} (O : ODStruct N) {x y : N} (h : odNet O x y = po) :
    x ≠ y ∧ ¬ O.lt x y ∧ ¬ O.lt y x ∧ ¬ O.disj x y := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e; subst e; rw [odNet_self] at h; exact Atom.noConfusion h
  · intro e; rw [odNet_lt O e] at h; exact Atom.noConfusion h
  · intro e; rw [odNet_gt O e] at h; exact Atom.noConfusion h
  · intro e; rw [odNet_dj O e] at h; exact Atom.noConfusion h

section complete
variable (M : List Instr) (DC DZ : Nat → Prop)

/-- names in the model; `DC` = existing chain indices, `DZ` = existing time steps -/
def nval (n : Nat) : Node → Prop
  | .c a l => a < 3 ∧ (n = aC a (l % 5) ∨ (n = aB a ∧ l = 0) ∨ (n = aT a ∧ ¬ DC (l + 1)))
  | .z k => (∃ a, a < 3 ∧ n = aU a (pos M a k % 5)) ∨ (n = aQ (conf M k).pc ∧ (conf M k).pc < M.length)

/-- the interpretation -/
noncomputable def J : Interp Node where
  dom := fun x => match x with
    | .c a l => a < 3 ∧ DC l
    | .z k => DZ k
  rho := odNet (OD M)
  val := nval M DC

theorem J_rcc5 : RCC5Interp (J M DC DZ) where
  refl_eq := fun x _ => (odNet_frame (OD M)).refl_eq x
  eq_id := fun x y _ _ h => (odNet_frame (OD M)).eq_id x y h
  conv_ := fun x y _ _ => (odNet_frame (OD M)).conv_ x y
  comp_ := fun x y z _ _ _ => (odNet_frame (OD M)).comp_ x y z

variable {M DC DZ}

theorem val_C {a i : Nat} (ha : a < 3) (hi : i < 5) (y : Node) :
    nval M DC (aC a i) y ↔ ∃ l, y = .c a l ∧ l % 5 = i := by
  rcases y with ⟨a', l⟩ | k
  · constructor
    · rintro ⟨h3, h | ⟨h, _⟩ | ⟨h, _⟩⟩
      · have : a' = a := by unfold aC at h; omega
        subst this
        exact ⟨l, rfl, by unfold aC at h; omega⟩
      · unfold aC aB at h; omega
      · unfold aC aT at h; omega
    · rintro ⟨l', h, h2⟩
      cases h; subst h2
      exact ⟨ha, Or.inl rfl⟩
  · constructor
    · rintro (⟨a', _, h⟩ | ⟨h, _⟩)
      · unfold aC aU at h; omega
      · unfold aC aQ at h; omega
    · rintro ⟨l', h, _⟩; cases h

theorem val_B {a : Nat} (ha : a < 3) (y : Node) :
    nval M DC (aB a) y ↔ y = .c a 0 := by
  rcases y with ⟨a', l⟩ | k
  · constructor
    · rintro ⟨h3, h | ⟨h, h2⟩ | ⟨h, _⟩⟩
      · unfold aC aB at h; omega
      · have : a' = a := by unfold aB at h; omega
        subst this; subst h2; rfl
      · unfold aB aT at h; omega
    · intro h; cases h
      exact ⟨ha, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  · constructor
    · rintro (⟨a', _, h⟩ | ⟨h, _⟩)
      · unfold aB aU at h; omega
      · unfold aB aQ at h; omega
    · intro h; cases h

theorem val_T {a : Nat} (ha : a < 3) (y : Node) :
    nval M DC (aT a) y ↔ ∃ l, y = .c a l ∧ ¬ DC (l + 1) := by
  rcases y with ⟨a', l⟩ | k
  · constructor
    · rintro ⟨h3, h | ⟨h, h2⟩ | ⟨h, h2⟩⟩
      · unfold aC aT at h; omega
      · unfold aB aT at h; omega
      · have : a' = a := by unfold aT at h; omega
        subst this; exact ⟨l, rfl, h2⟩
    · rintro ⟨l', h, h2⟩; cases h
      exact ⟨ha, Or.inr (Or.inr ⟨rfl, h2⟩)⟩
  · constructor
    · rintro (⟨a', _, h⟩ | ⟨h, _⟩)
      · unfold aT aU at h; omega
      · unfold aT aQ at h; omega
    · rintro ⟨l', h, _⟩; cases h

theorem val_U {a i : Nat} (ha : a < 3) (hi : i < 5) (y : Node) :
    nval M DC (aU a i) y ↔ ∃ k, y = .z k ∧ pos M a k % 5 = i := by
  rcases y with ⟨a', l⟩ | k
  · constructor
    · rintro ⟨h3, h | ⟨h, _⟩ | ⟨h, _⟩⟩
      · unfold aC aU at h; omega
      · unfold aU aB at h; omega
      · unfold aU aT at h; omega
    · rintro ⟨k, h, _⟩; cases h
  · constructor
    · rintro (⟨a', h3, h⟩ | ⟨h, _⟩)
      · have : a' = a := by unfold aU at h; omega
        subst this
        exact ⟨k, rfl, by unfold aU at h; omega⟩
      · unfold aU aQ at h; omega
    · rintro ⟨k', h, h2⟩; cases h; subst h2
      exact Or.inl ⟨a, ha, rfl⟩

theorem val_Q {q : Nat} (y : Node) :
    nval M DC (aQ q) y ↔ ∃ k, y = .z k ∧ (conf M k).pc = q ∧ q < M.length := by
  rcases y with ⟨a', l⟩ | k
  · constructor
    · rintro ⟨h3, h | ⟨h, _⟩ | ⟨h, _⟩⟩
      · unfold aC aQ at h; omega
      · unfold aQ aB at h; omega
      · unfold aQ aT at h; omega
    · rintro ⟨k, h, _⟩; cases h
  · constructor
    · rintro (⟨a', h3, h⟩ | ⟨h, h2⟩)
      · unfold aU aQ at h; omega
      · have : (conf M k).pc = q := by unfold aQ at h; omega
        subst this; exact ⟨k, rfl, rfl, h2⟩
    · rintro ⟨k', h, h2, h3⟩; cases h; subst h2
      exact Or.inr ⟨rfl, h3⟩

/-- what the bounds have to satisfy -/
structure Bounds (M : List Instr) (DC DZ : Nat → Prop) (h : Concept) : Prop where
  c0 : DC 0
  cS : ∀ l, DC (l + 1) → DC l
  ct : ∀ l, DC l → ¬ DC (l + 1) → l % 5 = 0
  room : ∀ k, DZ k → ∀ a, DC (pos M a k + 1)
  z0 : DZ 0
  zS : ∀ k, DZ k → (conf M k).pc < M.length → DZ (k + 1)
  hh : ∀ k, DZ k → M.length ≤ (conf M k).pc → h = .top

variable {h : Concept} (hB : Bounds M DC DZ h)
include hB

theorem DC_le {k l : Nat} (hl : DC l) (hkl : k ≤ l) : DC k := by
  induction l with
  | zero => have : k = 0 := by omega
            subst this; exact hl
  | succ l ih =>
      rcases Nat.lt_or_ge k (l + 1) with h1 | h1
      · exact ih (hB.cS l hl) (by omega)
      · have : k = l + 1 := by omega
        subst this; exact hl

omit hB in
theorem zc_po (a k : Nat) : odNet (OD M) (.z k) (.c a (pos M a k)) = po := by
  refine odNet_po (OD M) (fun h => by cases h) ?_ (fun h => h) ?_
  · intro h; have h : pos M a k + 1 ≤ pos M a k := h; omega
  · intro h; have h : pos M a k < pos M a k := h; omega

omit hB in
theorem zz_po (k : Nat) : odNet (OD M) (.z k) (.z (k + 1)) = po := by
  refine odNet_po (OD M) (fun h => by cases h) (fun h => h) (fun h => h) ?_
  rintro (h | h) <;> omega

omit hB in
theorem cc_po (a l : Nat) : odNet (OD M) (.c a l) (.c a (l + 1)) = po := by
  refine odNet_po (OD M) (fun h => by cases h) ?_ ?_ (fun h => h)
  · rintro ⟨_, h⟩; omega
  · rintro ⟨_, h⟩; omega

theorem stC_ok {k : Nat} (hk : DZ k) : sat (J M DC DZ) (.z k) (stC h M (conf M k).pc) := by
  unfold stC
  split
  · next hq => exact (val_Q (M := M) (DC := DC) _).mpr ⟨k, rfl, rfl, hq⟩
  · next hq => rw [hB.hh k hk (by omega)]; trivial

theorem next_ok {k q i j t : Nat} (hk : DZ k) (hq : (conf M k).pc < M.length)
    (h1 : (conf M (k + 1)).pc = q) (h2 : pos M 0 (k + 1) % 5 = i % 5)
    (h3 : pos M 1 (k + 1) % 5 = j % 5) (h4 : pos M 2 (k + 1) % 5 = t % 5) :
    sat (J M DC DZ) (.z k) (next h M q i j t) := by
  have hk1 := hB.zS k hk hq
  refine ⟨.z (k + 1), hk1, zz_po k, ?_, ?_, ?_, ?_⟩
  · subst h1; exact stC_ok hB hk1
  · exact (val_U (M := M) (DC := DC) (by omega) (Nat.mod_lt _ (by omega)) _).mpr ⟨k + 1, rfl, h2⟩
  · exact (val_U (M := M) (DC := DC) (by omega) (Nat.mod_lt _ (by omega)) _).mpr ⟨k + 1, rfl, h3⟩
  · exact (val_U (M := M) (DC := DC) (by omega) (Nat.mod_lt _ (by omega)) _).mpr ⟨k + 1, rfl, h4⟩

theorem bot_ok {k a : Nat} (ha : a < 3) (h0 : pos M a k = 0) :
    sat (J M DC DZ) (.z k) (.ex po (.atom (aB a))) :=
  ⟨.c a 0, ⟨ha, hB.c0⟩, by have := zc_po (M := M) a k; rw [h0] at this; exact this,
    (val_B (M := M) (DC := DC) ha _).mpr rfl⟩

theorem trans_ok {k : Nat} (hk : DZ k) (hq : (conf M k).pc < M.length) :
    sat (J M DC DZ) (.z k)
      (trans h M (conf M k).pc (pos M 0 k % 5) (pos M 1 k % 5) (pos M 2 k % 5)) := by
  have hget : M[(conf M k).pc]? = some M[(conf M k).pc] := List.getElem?_eq_getElem hq
  have hs : conf M (k + 1) = step M (conf M k) := rfl
  have hc : (k + 1) % 5 = (k % 5 + 1) % 5 := by omega
  unfold trans
  unfold step at hs
  rw [hget] at hs ⊢
  cases hins : M[(conf M k).pc] with
  | inc r q =>
      rw [hins] at hs
      cases r with
      | false =>
          simp only [] at hs ⊢
          refine next_ok hB hk hq (by rw [hs]) ?_ ?_ hc
          · simp only [pos]; rw [hs]; simp only []; omega
          · simp only [pos]; rw [hs]; simp only []; omega
      | true =>
          simp only [] at hs ⊢
          refine next_ok hB hk hq (by rw [hs]) ?_ ?_ hc
          · simp only [pos]; rw [hs]; simp only []; omega
          · simp only [pos]; rw [hs]; simp only []; omega
  | dec r qz qn =>
      rw [hins] at hs
      cases r with
      | false =>
          simp only [] at hs ⊢
          rcases Classical.em ((conf M k).a = 0) with h0 | h0
          · rw [if_pos h0] at hs
            refine Or.inl ⟨bot_ok hB (by omega) h0, next_ok hB hk hq (by rw [hs]) ?_ ?_ hc⟩
            · simp only [pos]; rw [hs]; simp only []; omega
            · simp only [pos]; rw [hs]; simp only []; omega
          · rw [if_neg h0] at hs
            refine Or.inr (next_ok hB hk hq (by rw [hs]) ?_ ?_ hc)
            · simp only [pos]; rw [hs]; simp only []; omega
            · simp only [pos]; rw [hs]; simp only []; omega
      | true =>
          simp only [] at hs ⊢
          rcases Classical.em ((conf M k).b = 0) with h0 | h0
          · rw [if_pos h0] at hs
            refine Or.inl ⟨bot_ok hB (by omega) h0, next_ok hB hk hq (by rw [hs]) ?_ ?_ hc⟩
            · simp only [pos]; rw [hs]; simp only []; omega
            · simp only [pos]; rw [hs]; simp only []; omega
          · rw [if_neg h0] at hs
            refine Or.inr (next_ok hB hk hq (by rw [hs]) ?_ ?_ hc)
            · simp only [pos]; rw [hs]; simp only []; omega
            · simp only [pos]; rw [hs]; simp only []; omega

theorem axioms_ok (x : Node) (hx : (J M DC DZ).dom x) : sat (J M DC DZ) x (axioms h M) := by
  refine ⟨(sat_allB x 3 _).mpr (fun a ha => ⟨⟨?_, ?_⟩, (sat_allB x 5 _).mpr (fun i hi => ⟨?_, ?_⟩)⟩),
    (sat_allB x _ _).mpr (fun q hq => (sat_allB x 5 _).mpr (fun i hi => (sat_allB x 5 _).mpr
      (fun j hj => (sat_allB x 5 _).mpr (fun t ht => ?_))))⟩
  · -- bottom
    refine (sat_imp x _ _).mpr (fun hb => ?_)
    have hb := (val_B (M := M) (DC := DC) ha x).mp hb
    subst hb
    refine ⟨(val_C (M := M) (DC := DC) ha (by omega) _).mpr ⟨0, rfl, rfl⟩, (sat_allB _ 5 _).mpr
      (fun j hj y hy hr hv => ?_), fun y hy hr hv => ?_⟩
    · obtain ⟨l, rfl, _⟩ := (val_C (M := M) (DC := DC) ha hj y).mp hv
      have h : nlt M (.c a l) (.c a 0) := odNet_ppi_inv (OD M) hr
      have := h.2; omega
    · obtain ⟨l, rfl, hl⟩ := (val_C (M := M) (DC := DC) ha (by omega) y).mp hv
      have h := (odNet_po_inv (OD M) hr).2.1
      exact h ⟨rfl, by omega⟩
  · -- top
    refine (sat_imp x _ _).mpr (fun hb => ?_)
    obtain ⟨l, rfl, hl⟩ := (val_T (M := M) (DC := DC) ha x).mp hb
    have hl0 := hB.ct l hx.2 hl
    refine ⟨(val_C (M := M) (DC := DC) ha (by omega) _).mpr ⟨l, rfl, hl0⟩, (sat_allB _ 5 _).mpr
      (fun j hj y hy hr hv => ?_), fun y hy hr hv => ?_⟩
    · obtain ⟨l', rfl, _⟩ := (val_C (M := M) (DC := DC) ha hj y).mp hv
      have h : nlt M (.c a l) (.c a l') := odNet_pp_inv (OD M) hr
      exact hl (DC_le hB hy.2 (by have := h.2; omega))
    · obtain ⟨l', rfl, hl'⟩ := (val_C (M := M) (DC := DC) ha (by omega) y).mp hv
      have h := odNet_po_inv (OD M) hr
      have h3 : ¬ (l' + 2 ≤ l) := fun e => h.2.2.1 ⟨rfl, e⟩
      exact hl (DC_le hB hy.2 (by omega))
  · -- chain
    refine (sat_imp x _ _).mpr (fun hb => ?_)
    obtain ⟨l, rfl, hl⟩ := (val_C (M := M) (DC := DC) ha hi x).mp hb
    refine ⟨(sat_allB _ 5 _).mpr (fun j hj y hy hr hv => ?_), (sat_allB _ 5 _).mpr (fun j hj => ?_),
      (sat_allB _ 5 _).mpr (fun j hj => ?_), ?_⟩
    · obtain ⟨l', rfl, _⟩ := (val_C (M := M) (DC := DC) ha hj y).mp hv
      exact odNet_dr_inv (OD M) hr
    · split
      · trivial
      · next hne =>
          intro hv
          obtain ⟨l', h1, h2⟩ := (val_C (M := M) (DC := DC) ha hj (.c a l)).mp hv
          cases h1; omega
    · cases hadj : adj i j with
      | true => trivial
      | false =>
          intro y hy hr hv
          obtain ⟨l', rfl, hl'⟩ := (val_C (M := M) (DC := DC) ha hj y).mp hv
          have h := odNet_po_inv (OD M) hr
          have h1 : l ≠ l' := fun e => h.1 (by rw [e])
          have h2 : ¬ (l + 2 ≤ l') := fun e => h.2.1 ⟨rfl, e⟩
          have h3 : ¬ (l' + 2 ≤ l) := fun e => h.2.2.1 ⟨rfl, e⟩
          have : adj i j = true := by
            simp only [adj, Bool.or_eq_true, beq_iff_eq]; omega
          rw [hadj] at this; exact Bool.noConfusion this
    · rcases Classical.em (DC (l + 1)) with h1 | h1
      · exact Or.inr ⟨.c a (l + 1), ⟨ha, h1⟩, cc_po a l,
          (val_C (M := M) (DC := DC) ha (Nat.mod_lt _ (by omega)) _).mpr ⟨l + 1, rfl, by omega⟩⟩
      · exact Or.inl ((val_T (M := M) (DC := DC) ha _).mpr ⟨l, rfl, h1⟩)
  · -- position
    refine (sat_imp x _ _).mpr (fun hb => ?_)
    obtain ⟨k, rfl, hk⟩ := (val_U (M := M) (DC := DC) ha hi x).mp hb
    have hroom := hB.room k hx a
    refine ⟨⟨.c a (pos M a k), ⟨ha, hB.cS _ hroom⟩, zc_po a k,
        (val_C (M := M) (DC := DC) ha hi _).mpr ⟨_, rfl, hk⟩⟩,
      (sat_allB _ 5 _).mpr (fun j hj => ?_), (sat_allB _ 5 _).mpr (fun j hj y hy hr hv => ?_),
      fun y hy hr hv => ?_⟩
    · split
      · trivial
      · next hne =>
          intro y hy hr hv
          obtain ⟨l, rfl, hl⟩ := (val_C (M := M) (DC := DC) ha hj y).mp hv
          have h := odNet_po_inv (OD M) hr
          have h1 : ¬ (pos M a k + 1 ≤ l) := h.2.1
          have h2 : ¬ (l < pos M a k) := h.2.2.2
          have : l = pos M a k := by omega
          subst this; omega
    · obtain ⟨l, rfl, _⟩ := (val_C (M := M) (DC := DC) ha hj y).mp hv
      exact odNet_ppi_inv (OD M) hr
    · obtain ⟨l, rfl, hl⟩ := (val_T (M := M) (DC := DC) ha y).mp hv
      have h := odNet_po_inv (OD M) hr
      have h1 : ¬ (pos M a k + 1 ≤ l) := h.2.1
      exact hl (DC_le hB hroom (by omega))
  · -- transitions
    refine (sat_imp x _ _).mpr (fun h0 => (sat_imp x _ _).mpr (fun h1 => (sat_imp x _ _).mpr
      (fun h2 => (sat_imp x _ _).mpr (fun h3 => ?_))))
    obtain ⟨k, rfl, hk, hq'⟩ := (val_Q (M := M) (DC := DC) x).mp h0
    obtain ⟨k1, e1, hk1⟩ := (val_U (M := M) (DC := DC) (a := 0) (by omega) hi (.z k)).mp h1
    obtain ⟨k2, e2, hk2⟩ := (val_U (M := M) (DC := DC) (a := 1) (by omega) hj (.z k)).mp h2
    obtain ⟨k3, e3, hk3⟩ := (val_U (M := M) (DC := DC) (a := 2) (by omega) ht (.z k)).mp h3
    cases e1; cases e2; cases e3
    subst hk; subst hk1; subst hk2; subst hk3
    exact trans_ok hB hx hq'

theorem enc_ok : sat (J M DC DZ) (.z 0) (enc h M) := by
  refine ⟨⟨stC_ok hB hB.z0, (sat_allB _ 3 _).mpr (fun a ha => ⟨?_, bot_ok hB ha ?_⟩)⟩,
    (sat_ev (J_rcc5 M DC DZ) (.z 0) hB.z0 _).mpr (fun y hy => axioms_ok hB y hy)⟩
  · have := pos_le M a 0
    exact (val_U (M := M) (DC := DC) ha (by omega) _).mpr ⟨0, rfl, by omega⟩
  · have := pos_le M a 0; omega

end complete

/-! ## 9. The theorems -/

/-- **THEOREM 1.**  A two-counter machine runs forever iff its concept is satisfiable in
    ALCI_RCC5.  Hence concept satisfiability in ALCI_RCC5 is undecidable (Minsky 1967). -/
theorem enc_general (M : List Instr) : Satisfiable (enc .bot M) ↔ ¬ Halts M := by
  refine ⟨not_halts_of_sat, fun hn => ?_⟩
  have hB : Bounds M (fun _ => True) (fun _ => True) .bot :=
    ⟨trivial, fun _ _ => trivial, fun _ _ h => absurd trivial h, fun _ _ _ => trivial, trivial,
      fun _ _ _ => trivial, fun k _ h => absurd ⟨k, h⟩ hn⟩
  exact ⟨Node, J M (fun _ => True) (fun _ => True), J_rcc5 M _ _, .z 0, trivial, enc_ok hB⟩

/-- the same over families of non-empty sets with the naive set relations -/
theorem enc_sets (M : List Instr) : SetSatisfiable (enc .bot M) ↔ ¬ Halts M :=
  (satisfiable_iff_set _).symm.trans (enc_general M)

theorem fin_nodes (n : Nat) : ∃ l : List Node, ∀ x : Node,
    (match x with | .c a l => a < 3 ∧ l < n | .z k => k < n) → x ∈ l := by
  refine ⟨(List.range n).map .z ++ (List.range 3).flatMap (fun a => (List.range n).map (.c a)), ?_⟩
  rintro (⟨a, l⟩ | k) h
  · refine List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨a, List.mem_range.mpr h.1,
      List.mem_map.mpr ⟨l, List.mem_range.mpr h.2, rfl⟩⟩))
  · exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨k, List.mem_range.mpr h, rfl⟩))

/-- **THEOREM 2.**  A two-counter machine halts iff its concept (with the halted state allowed) has
    a FINITE model.  Hence finite satisfiability in ALCI_RCC5 is undecidable as well. -/
theorem enc_finite (M : List Instr) : FinSatisfiable (enc .top M) ↔ Halts M := by
  refine ⟨halts_of_finSat, fun ⟨K, hK⟩ => ?_⟩
  have hB : Bounds M (fun l => l ≤ 5 * (K + 1)) (fun k => k ≤ K) .top := by
    refine ⟨by omega, fun l h => by omega, fun l h1 h2 => by omega, fun k hk a => ?_, by omega,
      fun k hk hq => ?_, fun _ _ _ => rfl⟩
    · have := pos_le M a k; omega
    · rcases Nat.lt_or_ge k K with h | h
      · exact h
      · have : k = K := by omega
        subst this; omega
  obtain ⟨l, hl⟩ := fin_nodes (5 * (K + 1) + 1)
  refine ⟨Node, J M (fun l => l ≤ 5 * (K + 1)) (fun k => k ≤ K), J_rcc5 M _ _,
    ⟨l, fun x hx => hl x ?_⟩, .z 0, Nat.zero_le K, enc_ok hB⟩
  rcases x with ⟨a, l⟩ | k
  · have hx : a < 3 ∧ l ≤ 5 * (K + 1) := hx
    exact ⟨hx.1, by omega⟩
  · have hx : k ≤ K := hx
    show k < 5 * (K + 1) + 1
    omega

/-- The reduction as a program: a decision procedure for the logic would decide the halting problem
    of two-counter machines. -/
def halts_of_sat_procedure (d : ∀ C, Decidable (Satisfiable C)) (M : List Instr) :
    Decidable (Halts M) :=
  match d (enc .bot M) with
  | isTrue h => isFalse ((enc_general M).mp h)
  | isFalse h => isTrue (Classical.byContradiction (fun hn => h ((enc_general M).mpr hn)))

def halts_of_finSat_procedure (d : ∀ C, Decidable (FinSatisfiable C)) (M : List Instr) :
    Decidable (Halts M) :=
  match d (enc .top M) with
  | isTrue h => isTrue ((enc_finite M).mp h)
  | isFalse h => isFalse (fun hh => h ((enc_finite M).mpr hh))

end RCC5Undec

/-! ## 10. Which part of the logic is used

Only `∃PO` among the existentials; the universals are used with literals only, apart from the
outermost "everywhere". -/

namespace RCC5Undec
open POFreeLift POFreeLift.Atom PosetBridge

/-- every existential restriction in the concept is an `∃PO` -/
def onlyExPO : Concept → Prop
  | .and c d => onlyExPO c ∧ onlyExPO d
  | .or c d => onlyExPO c ∧ onlyExPO d
  | .ex r c => r = po ∧ onlyExPO c
  | .all _ c => onlyExPO c
  | _ => True

theorem onlyExPO_allB : ∀ (n : Nat) (f : Nat → Concept), (∀ i, onlyExPO (f i)) → onlyExPO (allB n f)
  | 0, _, _ => trivial
  | n + 1, f, h => ⟨onlyExPO_allB n f h, h n⟩

theorem onlyExPO_ite (p : Prop) [Decidable p] (c d : Concept) (hc : onlyExPO c) (hd : onlyExPO d) :
    onlyExPO (if p then c else d) := by split <;> assumption

theorem onlyExPO_next (h : Concept) (hh : onlyExPO h) (M : List Instr) (q i j k : Nat) :
    onlyExPO (next h M q i j k) :=
  ⟨rfl, onlyExPO_ite _ _ _ trivial hh, trivial, trivial, trivial⟩

theorem enc_onlyExPO (h : Concept) (hh : onlyExPO h) (M : List Instr) : onlyExPO (enc h M) := by
  have hax : onlyExPO (axioms h M) := by
    refine ⟨onlyExPO_allB _ _ fun a => ⟨⟨?_, ?_⟩, onlyExPO_allB _ _ fun i => ⟨?_, ?_⟩⟩,
      onlyExPO_allB _ _ fun q => onlyExPO_allB _ _ fun i => onlyExPO_allB _ _ fun j =>
        onlyExPO_allB _ _ fun k => ⟨trivial, trivial, trivial, trivial, ?_⟩⟩
    · exact ⟨trivial, trivial, onlyExPO_allB _ _ fun _ => trivial, trivial⟩
    · exact ⟨trivial, trivial, onlyExPO_allB _ _ fun _ => trivial, trivial⟩
    · exact ⟨trivial, onlyExPO_allB _ _ fun _ => trivial,
        onlyExPO_allB _ _ fun _ => onlyExPO_ite _ _ _ trivial trivial,
        onlyExPO_allB _ _ fun _ => onlyExPO_ite _ _ _ trivial trivial, trivial, rfl, trivial⟩
    · exact ⟨trivial, ⟨rfl, trivial⟩, onlyExPO_allB _ _ fun _ => onlyExPO_ite _ _ _ trivial trivial,
        onlyExPO_allB _ _ fun _ => trivial, trivial⟩
    · unfold trans
      split
      · trivial
      · exact onlyExPO_next h hh M _ _ _ _
      · exact onlyExPO_next h hh M _ _ _ _
      · exact ⟨⟨⟨rfl, trivial⟩, onlyExPO_next h hh M _ _ _ _⟩, onlyExPO_next h hh M _ _ _ _⟩
      · exact ⟨⟨⟨rfl, trivial⟩, onlyExPO_next h hh M _ _ _ _⟩, onlyExPO_next h hh M _ _ _ _⟩
  exact ⟨⟨onlyExPO_ite _ _ _ trivial hh, onlyExPO_allB _ _ fun _ => ⟨trivial, rfl, trivial⟩⟩,
    hax, hax, hax, hax, hax⟩

/-! ## 11. Both answers occur (sanity) -/

/-- the machine that only increments never halts, so its concept is satisfiable -/
theorem loop_sat : Satisfiable (enc .bot [.inc false 0]) := by
  refine (enc_general _).mpr ?_
  have h : ∀ k, (conf [.inc false 0] k).pc = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => show (step _ _).pc = 0; unfold step; rw [ih]; rfl
  rintro ⟨k, hk⟩
  rw [h k] at hk; exact absurd hk (by decide)

/-- increment, decrement, test for zero, halt: its concept is unsatisfiable -/
theorem halting_unsat : ¬ Satisfiable (enc .bot [.inc false 1, .dec false 0 2, .dec false 3 0]) :=
  fun h => (enc_general _).mp h ⟨3, by decide⟩

/-- ... and with halting allowed it has a finite model -/
theorem halting_finSat : FinSatisfiable (enc .top [.inc false 1, .dec false 0 2, .dec false 3 0]) :=
  (enc_finite _).mpr ⟨3, by decide⟩

end RCC5Undec

#print axioms RCC5Undec.enc_onlyExPO
#print axioms RCC5Undec.loop_sat
#print axioms RCC5Undec.halting_unsat
#print axioms RCC5Undec.halting_finSat
#print axioms RCC5Undec.enc_general
#print axioms RCC5Undec.enc_sets
#print axioms RCC5Undec.enc_finite
#print axioms RCC5Undec.halts_of_sat_procedure
