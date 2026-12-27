import Round19Transport

/-
# Accepted certificates describe finite models

December 2026. The certificate checker `finAcceptB` of `Round19Transport.lean`
reads a finite plan and looks for the witnesses of an existential only among the
elements which that plan creates. So an accepted code describes a finite model.
ALCI_RCC5 has satisfiable concepts without finite models, for example
`∃PP.⊤ ⊓ ∀PP.∃PP.⊤`. Therefore

* no code is accepted for that concept (`cinf_never_accepted`),
* the completeness premise of `decidableSat_of_finScheme` is false for every list of
  candidates, computable or not (`finScheme_finScheme_premise_false`), and
* `CompletenessObligation` is false (`completenessObligation_false`).

This does not use the undecidability of the logic (`Undecidable.lean`). It shows that the
conditional theorem, correct as it is, could never have led to a decision
procedure, and that its premise was not the same as the width property F6 with
uniformization, as comments and papers of July to December 2026 say. See
`ERRATA.md`, E7.

Found by a reviewing session of Claude Opus 5.6. Build:

  L="elan run leanprover/lean4:v4.33.1 lean"
  $L -o Round19Transport.olean Round19Transport.lean
  LEAN_PATH=. $L FiniteCertificates.lean
-/

namespace Round19
open Atom

/-- an accepted code yields a model whose domain is a finite list -/
theorem finAccept_finite_model (FK : FinCatalog) (plan : List (Nat × Nat))
    (tab : List (Occ × List Concept)) (root : Occ) (C0 : Concept)
    (h : finAcceptB FK plan tab root C0 = true) :
    ∃ (I : Interp Occ) (L : List Occ), RCC5Interp I ∧ (∀ x, I.dom x ↔ x ∈ L) ∧
      ∃ x, I.dom x ∧ sat I x C0 := by
  unfold finAcceptB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hcore, htmpl⟩, hcat⟩, hpl⟩, hcr⟩, hsc⟩, hchk⟩, hrt⟩, hc0⟩ := h
  have hcatfin := of_decide_eq_true hcat
  have hplan := of_decide_eq_true hpl
  have hcr0 := of_decide_eq_true hcr
  have hscatfin := of_decide_eq_true hsc
  have hconv : ∀ c c', FK.decodeB.coreNet c' c = conv (FK.decodeB.coreNet c c') :=
    convTableOk_sound FK.coreNetTable hcore
  have hok : CatOk FK.decodeB :=
    catOk_of_fin FK.decodeB hcatfin (decodeB_net_conv FK htmpl) (decodeB_F_reads FK)
  have hscat : SCat (buildCert FK.decodeB plan) := scat_of_fin _ hconv hscatfin
  have hs : SCond (buildCert FK.decodeB plan) :=
    catalogue_soundness FK.decodeB hok hconv
      (fun t ht c c' hc hc' hne => hcr0 t ht c hc c' hc' hne) plan hplan hscat
  have hwf : Wellformed (buildCert FK.decodeB plan) :=
    build_wellformed FK.decodeB hok plan hplan
  have hrt' := of_decide_eq_true hrt
  have hc0' := of_decide_eq_true hc0
  refine ⟨certInterp (buildCert FK.decodeB plan) (decodeTau tab),
    existingBefore (buildCert FK.decodeB plan) (buildCert FK.decodeB plan).steps.length,
    certInterp_rcc5 _ hwf hs _, fun x => Iff.rfl, root, hrt', ?_⟩
  exact truth_lemma _ _ _ (hintikkaB_sound _ _ _ hchk) C0 root hrt' hc0'

/-- a transitive irreflexive relation cannot climb for ever inside a finite list -/
theorem no_finite_climb {α : Type} (r : α → α → Prop) (hirr : ∀ x, ¬ r x x)
    (htr : ∀ x y z, r x y → r y z → r x z) :
    ∀ (L : List α) (P : α → Prop), (∃ x, x ∈ L ∧ P x) →
      (∀ x, x ∈ L → P x → ∃ y, y ∈ L ∧ P y ∧ r x y) → False := by
  intro L
  induction L with
  | nil => intro P ⟨x, hx, _⟩ _; cases hx
  | cons a L ih =>
    intro P hne hstep
    by_cases ha : P a
    · obtain ⟨y, hy, hPy, hay⟩ := hstep a (List.mem_cons_self ..) ha
      have hyL : y ∈ L := by
        rcases List.mem_cons.mp hy with h | h
        · subst h; exact absurd hay (hirr _)
        · exact h
      refine ih (fun x => P x ∧ r a x) ⟨y, hyL, hPy, hay⟩ ?_
      intro x hx ⟨hPx, hax⟩
      obtain ⟨z, hz, hPz, hxz⟩ := hstep x (List.mem_cons_of_mem _ hx) hPx
      have haz := htr _ _ _ hax hxz
      rcases List.mem_cons.mp hz with h | h
      · subst h; exact absurd haz (hirr _)
      · exact ⟨z, h, ⟨hPz, haz⟩, hxz⟩
    · refine ih P ?_ ?_
      · obtain ⟨x, hx, hPx⟩ := hne
        rcases List.mem_cons.mp hx with h | h
        · subst h; exact absurd hPx ha
        · exact ⟨x, h, hPx⟩
      · intro x hx hPx
        obtain ⟨y, hy, hPy, hxy⟩ := hstep x (List.mem_cons_of_mem _ hx) hPx
        rcases List.mem_cons.mp hy with h | h
        · subst h; exact absurd hPy ha
        · exact ⟨y, h, hPy, hxy⟩

/-- "there is a larger region, and every larger region has a larger one" -/
def Cinf : Concept := .and (.ex pp .top) (.all pp (.ex pp .top))

/-- the concept has no finite model -/
theorem cinf_no_finite_model {α : Type} (I : Interp α) (L : List α)
    (hI : RCC5Interp I) (hL : ∀ x, I.dom x ↔ x ∈ L)
    (h : ∃ x, I.dom x ∧ sat I x Cinf) : False := by
  obtain ⟨x0, hx0, ⟨y, hy, hxy, _⟩, hall⟩ := h
  have tr : ∀ a b c, I.dom a → I.dom b → I.dom c →
      I.rho a b = pp → I.rho b c = pp → I.rho a c = pp := by
    intro a b c ha hb hc h1 h2
    have := hI.comp_ a b c ha hb hc
    rw [h1, h2] at this
    exact List.mem_singleton.mp this
  refine no_finite_climb (fun a b => I.dom a ∧ I.dom b ∧ I.rho a b = pp) ?_ ?_ L
    (fun a => I.rho x0 a = pp) ⟨y, (hL y).mp hy, hxy⟩ ?_
  · intro a ⟨ha, _, h1⟩
    rw [hI.refl_eq a ha] at h1; cases h1
  · intro a b c ⟨ha, hb, h1⟩ ⟨_, hc, h2⟩
    exact ⟨ha, hc, tr a b c ha hb hc h1 h2⟩
  · intro a ha h1
    have hda := (hL a).mpr ha
    obtain ⟨z, hz, haz, _⟩ := hall a hda h1
    exact ⟨z, (hL z).mp hz, tr x0 a z hx0 hda hz h1 haz, hda, hz, haz⟩

/-- so the checker rejects every code for it -/
theorem cinf_never_accepted (FK plan tab root) :
    finAcceptB FK plan tab root Cinf = false := by
  cases h : finAcceptB FK plan tab root Cinf with
  | false => rfl
  | true =>
    obtain ⟨I, L, hI, hL, hs⟩ := finAccept_finite_model _ _ _ _ _ h
    exact (cinf_no_finite_model I L hI hL hs).elim

/-- an infinite model of Cinf: the natural numbers under PP = < -/
theorem cinf_sat : Satisfiable Cinf := by
  let I : Interp Nat := ⟨fun _ => True,
    fun a b => if a = b then eq else if a < b then pp else ppi, fun _ _ => True⟩
  have hr : ∀ a b : Nat, a < b → I.rho a b = pp := by
    intro a b h; show (if a = b then eq else if a < b then pp else ppi) = pp
    rw [if_neg (by omega), if_pos h]
  refine ⟨Nat, I, ⟨?_, ?_, ?_, ?_⟩, 0, trivial, ⟨1, trivial, hr 0 1 (by omega), trivial⟩, ?_⟩
  · intro x _; show (if x = x then eq else _) = eq; rw [if_pos rfl]
  · intro x y _ _ h
    by_cases hxy : x = y
    · exact hxy
    · exfalso
      have h' : (if x = y then eq else if x < y then pp else ppi) = eq := h
      rw [if_neg hxy] at h'
      by_cases hl : x < y
      · rw [if_pos hl] at h'; cases h'
      · rw [if_neg hl] at h'; cases h'
  · intro x y _ _
    show (if y = x then eq else if y < x then pp else ppi) = conv (if x = y then eq else if x < y then pp else ppi)
    rcases Nat.lt_trichotomy x y with h | h | h
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h]; rfl
    · subst h; simp [conv]
    · rw [if_neg (by omega), if_pos h, if_neg (by omega), if_neg (by omega)]; rfl
  · intro x y z _ _ _
    show (if x = z then eq else if x < z then pp else ppi) ∈
      comp (if x = y then eq else if x < y then pp else ppi) (if y = z then eq else if y < z then pp else ppi)
    split <;> split <;> split <;> (try split) <;> (try split) <;> (try split) <;>
      first | (exfalso; omega) | decide
  · intro y _ _; exact ⟨y+1, trivial, hr y (y+1) (by omega), trivial⟩

/-- so the premise of `decidableSat_of_finScheme` is refutable, for EVERY `enum`,
    computable or not, by one concept without a finite model -/
theorem finScheme_premise_false
    (enum : Concept →
      List (FinCatalog × List (Nat × Nat) × List (Occ × List Concept) × Occ)) :
    ¬ (∀ C0, Satisfiable C0 →
      ∃ e ∈ enum C0, finAcceptB e.1 e.2.1 e.2.2.1 e.2.2.2 C0 = true) := by
  intro h
  obtain ⟨e, _, he⟩ := h Cinf cinf_sat
  rw [cinf_never_accepted] at he; cases he

/-- The older formulation, with a labelling that need not be a finite table,
    is false for the same reason. -/
theorem completenessObligation_false : ¬ CompletenessObligation := by
  intro h
  obtain ⟨K, plan, τ, root, hok, hcc, hcr, hplan, hscat, H, hroot, hC0⟩ := h Cinf cinf_sat
  have hs := catalogue_soundness K hok hcc hcr plan hplan hscat
  have hwf := build_wellformed K hok plan hplan
  exact cinf_no_finite_model (certInterp (buildCert K plan) τ)
    (existingBefore (buildCert K plan) (buildCert K plan).steps.length)
    (certInterp_rcc5 _ hwf hs _) (fun _ => Iff.rfl)
    ⟨root, hroot, truth_lemma _ _ _ H Cinf root hroot hC0⟩

#print axioms finScheme_premise_false
#print axioms completenessObligation_false
end Round19
