import UndecidableStandalone

/- Two checks on the interpretation of the literature. -/
open POFreeLift POFreeLift.Atom POFreeLift.PosetBridge RCC5Undec
namespace Scope

/-- A disjoint neighbour exists, but no region strictly contains the root. -/
def separator : Concept := .and (.ex dr .top) (.all pp .bot)

def pair : Interp Bool :=
  ⟨fun _ => True, fun x y => if x = y then eq else dr, fun _ _ => False⟩

theorem pairFrame : RCC5Interp pair where
  refl_eq := by intro x _; cases x <;> rfl
  eq_id := by intro x y _ _; cases x <;> cases y <;> decide
  conv_ := by intro x y _ _; cases x <;> cases y <;> rfl
  comp_ := by
    intro x y z _ _ _
    cases x <;> cases y <;> cases z <;> decide

theorem separator_finite : FinSatisfiable separator := by
  refine ⟨Bool, pair, pairFrame, ⟨[false,true], ?_⟩, false, trivial,
    ⟨true,trivial,rfl,trivial⟩, ?_⟩
  · intro x _
    cases x <;> decide
  · intro y _ edge
    cases y <;> cases edge

/-- A consequence of pair suprema alone. A common upper bound for two
    disjoint nonempty regions must properly contain the first. -/
def DisjointExtension {α : Type} (I : Interp α) : Prop :=
  ∀ x y, I.dom x → I.dom y → I.rho x y = dr → ∃ t, I.dom t ∧ I.rho x t = pp

theorem separator_excluded {α : Type} {I : Interp α} (rich : DisjointExtension I)
    {x : α} (hx : I.dom x) : ¬ sat I x separator := by
  rintro ⟨⟨y,hy,hxy,_⟩,h⟩
  obtain ⟨t,ht,edge⟩ := rich x y hx hy hxy
  exact h t ht edge

/-- In a full-domain interpretation satisfying either encoding, some
    PPI ; PO composition has outcome PPI. This contradicts the printed
    entry in Lutz & Wolter, Fig. 6, irrespective of the program. -/
theorem requires_ppi {α : Type} {I : Interp α} (hI : RCC5Interp I)
    (hd : ∀ x, I.dom x) {h : Concept} {M : List Instr} {z : α}
    (hs : sat I z (enc h M)) :
    ∃ x y w, I.rho x y = ppi ∧ I.rho y w = po ∧ I.rho x w = ppi := by
  obtain ⟨g,c,V,s,here,_⟩ := enc_unpack hI hd hs
  have walk := s.walk 0 (by decide)
  have chain := g.chain 0 (by decide)
  have v1 : V 0 1 := by
    apply Classical.byContradiction
    intro no
    have top := walk.fin 0 walk.v0 no
    obtain ⟨_,b,_,edge,hb⟩ := (sat_allB z 3 _).mp hs.1.2 0 (by decide)
    have he : b = c 0 0 := bot_unique hI hd chain hb walk.b0
    rw [he] at edge
    exact (g.pos 0 (by decide)).ntop _ _ 0 (by decide) here.h0.u top edge
  have more : ∀ i, V 0 i → i % 5 ≠ 0 → V 0 (i+1) := by
    intro i vi nz
    apply Classical.byContradiction
    intro no
    exact nz (chain.col _ _ _ (Nat.mod_lt i (by decide)) (by decide) (walk.col i vi)
      (chain.top0 _ (walk.fin i vi no)))
  have v3 : V 0 3 := more 2 (more 1 v1 (by decide)) (by decide)
  exact ⟨c 0 3, c 0 0, c 0 1, ppi_of hI hd (walk3 hI hd chain walk 0 v3),
    walk.nxt 0 v1, ppi_of hI hd (walk2 hI hd chain walk 1 v3)⟩

#check @separator_finite
#check @separator_excluded
#check @requires_ppi
#print axioms separator_finite
#print axioms separator_excluded
#print axioms requires_ppi
end Scope
