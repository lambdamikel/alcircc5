# The Lean formalization

This file records the concrete Lean 4 formalization effort for
$\mathcal{ALCI}_{\mathrm{RCC5}}$: the undecidability proof for the full logic, the decision procedure for the
fragment without `∀PO`, and the earlier work towards a decision procedure for the full logic, which cannot exist. It is the detailed
counterpart to the high-level summaries in `README.md` and the overview
paper; those abstract the Lean work and point here.

> ### 26 December 2026: the full logic is undecidable
>
> [`formal/Undecidable.lean`](formal/Undecidable.lean) (1,582 lines, imports `POFreeLift` and `PosetBridge`; 0 sorries; axioms `propext`, `Classical.choice`,
> `Quot.sound`) proves, for every two-counter machine `M`: `enc_general : Satisfiable (enc .bot M) ↔ ¬ Halts M`, `enc_sets` (the same over families of
> non-empty sets) and `enc_finite : FinSatisfiable (enc .top M) ↔ Halts M`. [`formal/FragmentCheck.lean`](formal/FragmentCheck.lean) shows that these
> concepts lie outside both certified fragments. A version without imports, and the reviewer's additional files, are in
> [`papers/undecidability/lean/`](papers/undecidability/README.md). Statements below that call the full logic open are superseded. `decidableSat_of_finScheme` stands as a theorem, but its
> premise is false. It fails for a simple reason that was noticed only on this day: accepted certificates describe *finite* models, and there are
> satisfiable concepts without any ([`formal/FiniteCertificates.lean`](formal/FiniteCertificates.lean), `finScheme_premise_false`; `ERRATA.md`, E7).
>
> Build, in `formal/`, with Lean 4.33.1: `lean -o POFreeLift.olean POFreeLift.lean`, then with `LEAN_PATH=.` the same for `PosetBridge` and `Undecidable`, then `lean FragmentCheck.lean`.

> ### ⚠ About the rest of this file
>
> **The narrative below is a chronological log. Its main run ends 2026-07-24,
> with two later sections (E4--E6, 2026-08-02 … 08-06; `PosetBridge.lean`,
> 2026-11-11) appended.** It is kept as
> the record of how the artifact was built; it is *not* a description of the
> current state, and several of its figures are stale (it reports
> `POFreeLift.lean` at ~9,290 lines; it is now 46,032, with 2,404 declarations,
> 0 sorries / 0 warnings / 0 `sorryAx`).
>
> **The fragment and the other earlier results.**
> 1. The ∀PO-free fragment is **certified decidable across all four quadrants**,
>    including the mixed one. Capstones: `decidableFSat` (raw input),
>    `decidableSat_cone` (NNF), `decidableSetSat` (concrete sets) — fragment
>    membership the only hypothesis in each.
> 2. That was reached by a **third route**, the *cone scheme* (design:
>    GPT-5.6 Sol): a finite control graph of signatures, a monotone elimination
>    to a greatest fixed point, and a fresh-occurrence unfolding in which no node
>    is ever reused — a split forest, in the sense of the project's split-forest
>    representation, built directly rather than extracted. Plan in `papers/cone_scheme_plan/`; provenance in
>    `ASSEMBLY_DESIGN.md` §§267–298.
> 3. The extraction architecture the log below builds toward — a finite node set
>    reused by **blocking and borrowing witnesses** — was **refuted** by exact
>    finite countermodels across two rounds of cold attack. §§248–265 of
>    `ASSEMBLY_DESIGN.md` are retired: the theorems are true, the architecture
>    is not viable. The per-quadrant instances (`decidableSat_hfrag`,
>    `decidableSat_vtower`, …) and `rr_covers` are likewise still proved, but are
>    **not** what certifies the theorem.
> 4. `kq_all` is **discharged** (`fused_kq_all`), and the same result repairs a
>    genuine gap in the two-tier paper's proof (`ASSEMBLY_DESIGN.md` §269).
> 5. **Three independent cold reviews** (2026-08-29) attacked the trusted base,
>    completeness and soundness; none found a counterexample or a defect in the
>    fragment result. The remaining caveat is complexity, not correctness:
>    decidable, **not runnable**.
> 6. **2026-09-14.** A fourth, source-level review (GPT-5.6 Sol) found no Lean
>    defect. Prior art now credited: Lutz & Wolter (2006) Thm 23 (RCC5 structures
>    are representable by regions — `satisfiable_iff_set` is a machine-checked
>    special case), Thm 24 (so the fragment result also holds for substructures
>    of regular closed regions of ℝⁿ), and Thm 28 (r.e. — the "Π⁰₁ observation"
>    below is theirs). The fragment has its own paper,
>    `papers/pofree_fragment_arxiv.pdf`. `Round19Transport`'s decision theorem is
>    a *conditional*; since December 2026 it is known that its premise is false for every list of
>    candidates (`FiniteCertificates.lean`).
> 7. **2026-10-08.** A 22nd review (Astra 6) audited the fragment argument and
>    found **no gap**; its PO-erasure theorem is now formalized here as §299:
>    `decidableSat_dfrag` / `decidableSetSat_dfrag` decide the fragment 𝒟
>    (no `∃PP`/`∃PO`/`∀DR`, **`∀PO` permitted**) by erasing `∀PO` and running
>    `decidableSat_cone` — the first *certified* slice whose syntax contains `∀PO`
>    (its `∀PO` constraints are erasable; a slice in which a `∀PO` constraint
>    can change the answer is decided only by import through the poset bridge,
>    item 8), via a PO-empty witness forest whose disjointness is incomparability
>    (`erase_equisat`, `forest_truth`). §300 adds the order-level
>    maximal-disjointness lemmas (`odMax`, `odMax_largest`, `pdown_*`).
>    Verified against the review by `wp136`; archive in
>    `papers/astra-6-latest-review-and-extension/`.
> 8. **2026-11-11 (unreviewed).** A sixth file, `formal/PosetBridge.lean`
>    (1,354 lines, imports `POFreeLift`): the syntactic fragment L∥ (`∃DR` only
>    inside `∃PO.C ⊔ ∃DR.C`, `∀PO` only inside `∀PO.C ⊓ ∀DR.C`) is
>    equisatisfiable with the tense logic of strict partial orders with
>    incomparability (`poset_bridge`, `poset_bridge_fin`), hence — by a textbook
>    normal-form step that is not formalized — with two-variable logic over
>    strict partial orders with unary predicates (`patsys_to_rcc5`). General
>    satisfiability there is open. (The full logic, which contains it, is undecidable; that does
>    not settle this question.) Also Lean-checked: an
>    infinity axiom with no `∃PP`/`∃PPI` (`spiralConcept_*`), `k2_sat` (the
>    concept the cover-tree tableau wrongly rejects), `ccyc_unsat` /
>    `ccycErased_sat`. Not Lean-checked: the two slices decided by import
>    through the bridge. See the last section and
>    `papers/poset_bridge/README.md`; corrections in `ERRATA.md`.
>
> **For the design of the fragment's proof, read [`outdated/ASSEMBLY_DESIGN.md`](outdated/ASSEMBLY_DESIGN.md) §§267–298**
> or the fragment paper, `papers/pofree_fragment_arxiv.pdf`.

**Status in one paragraph.** Full logic: **undecidable**, in general and in finite models. Lean checks the reductions from two-counter
machines (`Undecidable.lean`); that halting is undecidable for these machines is a textbook theorem and is cited. ∀PO-free fragment: **decidable**,
with a kernel-checked decision procedure (`POFreeLift.lean`). `Round19Transport.lean`: finite certificates for the full logic are sound, and the Hintikka
abstraction is faithful; both remain true. The certificates describe finite models, so they can show that a concept with a finite model *is* satisfiable, and nothing for the others
(`FiniteCertificates.lean`). Because the logic is undecidable, no other certificate format can be complete either. No human expert has reviewed any of this.

## The artifacts

| File | Lines | Axioms | What it is |
|---|---|---|---|
| `formal/Undecidable.lean` | 1,582 | `propext`, `Classical.choice`, `Quot.sound` | **The undecidability proof** (2026-12-26). Two-counter machines, the concept `enc g M`, and for every machine `enc_general : Satisfiable (enc .bot M) ↔ ¬ Halts M`, `enc_sets` (over families of non-empty sets), `enc_finite : FinSatisfiable (enc .top M) ↔ Halts M`. Imports `POFreeLift` and `PosetBridge`, so its `Satisfiable` is the one that `decidableSat_cone` decides on the fragment. Zero `sorry`. |
| `formal/FragmentCheck.lean` | 14 | same | `not_pofree`, `not_dfrag`: the concepts `enc g M` lie outside both certified fragments, so the two results do not collide. |
| `formal/Round19Transport.lean` | ~5,300 | `propext`, `Quot.sound` (+ `ofReduceBool` in `native_decide` witnesses only) | The normative development: certificate transport → S-layer closure → catalogue → logic layer → abstraction-completeness → non-oracular conditional reduction (premise false, see the next row). Zero `sorry`. |
| `formal/FiniteCertificates.lean` | 187 | `propext`, `Classical.choice`, `Quot.sound` | (2026-12-26) Imports `Round19Transport`. `finAccept_finite_model`: a code that `finAcceptB` accepts gives a model with a finite domain. Hence `cinf_never_accepted` (no code for `∃PP.⊤ ⊓ ∀PP.∃PP.⊤`, which is satisfiable), `finScheme_premise_false` (the premise of `decidableSat_of_finScheme` fails for every list, computable or not) and `completenessObligation_false`. Zero `sorry`. |
| `formal/RCC5NormalForm.lean` | 231 | `propext` (forward); `+ Classical.choice` (one converse direction) | The RCC5 normal form, **both directions**, arbitrary domains. Forward (`toOrderedDisjoint`): every strong-EQ RCC5 network is an ordered-disjoint structure (PP = strict partial order, DR = downward-closed disjointness) — `propext` only. Converse (GPT-5.6 Pro's canonical set representation, `papers/final_paper_gpt_5.6_review/`; verified in wp88): `eta` maps each x to the non-disjoint pairs with a coordinate ≤ x; `sub_iff_le` (order reproduced) and `eta_injective` are **fully constructive (zero axioms)**, `disj_iff_eta_disjoint` needs `Classical.choice` only for the "sets-disjoint ⟹ D" direction. So the biconditional holds on arbitrary domains. |
| `formal/ForcingReduction.lean` | ~145 | `propext`, `Quot.sound`, `Classical.choice` | The forcing reduction (Obs. 7.5 formalized): `F6_fin` holds iff no satisfiable concept forces an unbounded rigid horizontal crowd — modulo the width-crowd adequacy lemma, carried as a hypothesis field (not an axiom). |
| `formal/SemiDecidability.lean` | ~262 | `propext`, `Quot.sound`, `Classical.choice` (+ `ofReduceBool` in the toy witness only) | The semi-decidability schema: since SAT is Π⁰₁ (see below), decidability follows from a dovetailed certificate/refutation search — `decidableSat` — needing only *qualitative* F6 (some finite certificate), **no computable width bound**; `quantitative_free` recovers the bound a posteriori. Four inputs are hypothesis fields, not axioms; the Markov search core is classical-free. Zero `sorry`. |
| `formal/POFreeLift.lean` | 46,032 (2,404 declarations) | `propext`, `Quot.sound`, `Classical.choice` | **The certified fragment.** Cone scheme: `decidableSat_cone` (NNF), `decidableFSat` (raw input), `decidableSetSat` (sets), `satisfiable_iff_set`, `coneScheme_unsat_full` (one-sided test for the full logic); PO-erasure §299 (`erase_equisat`, `decidableSat_dfrag`), §300 (`odMax`, `pdown_*`). It also contains the earlier two-tier and per-quadrant development (the log below): still proved, not what certifies the theorem. *Earlier content, as recorded when the file had ~9,290 lines:* The two-tier **chain-unfolding lift** + (2026-07-22, fragment-certification **round A**) the **logic layer over the unfolding**. Lift: `lift_cc` — if the augmented one-point network (`aug` on `Option β`) is composition-consistent and the kernel is distinct from every external (`K e ≠ EQ`, strong-EQ), then replacing the kernel by an infinite PP-chain under the constant interface (`unf` on `β ⊕ ℕ`) stays composition-consistent. CC = every ordered triple closed, so this **subsumes multi-path PO forcing** — the argument does NOT assume "PO is free" (the 16th review's concern). Eight-case ordered-triple proof. **`unf_is_frame`** strengthens this to a full RCC5 `Frame` (reflexive-EQ + strong-EQ + converse + CC): a finite valid atomic quotient unfolds to an infinite genuine ALCI_RCC5 frame — **no patchwork/compactness needed for the abstract-semantics core**. Round A (see below): `Concept`/`Interp`/`sat`/`Hintikka`/`truth_lemma`/`RCC5Interp`/`Satisfiable` mirroring the normative artifact + the **two-tier single-kernel certificate** (`TwoTier`: external part `E`/`K`/`tauE` + one kernel with `p` cyclic phase types; validity `TwoTierOk` = the lift's frame hypotheses + the Hintikka obligations per **edge class** of the unfolding) + **`twoTier_hintikka`** (a valid certificate's labelling is a Hintikka labelling of the unfolding; chain arithmetic: every rung has a phase, every phase recurs above every rung) + capstone **`twoTier_sound`** (valid certificate + concept at a node ⟹ `Satisfiable` — certificate-to-model soundness THROUGH THE LOGIC, end to end) + `POFree` (the fragment predicate; soundness is fragment-agnostic, `POFree` is completeness-side vocabulary) + witness **`cinf_satisfiable`** (`∃PP.⊤ ⊓ ∀PP.∃PP.⊤` — a concept with NO finite model — proved `Satisfiable` through the full pipeline). Round B (2026-07-22, same day): the **multi-kernel lift** — `desc_cc`/`cchain` (directed chains, ascending or descending), the finite quotient `qnet` on `β ⊕ κ`, the unfolding `munf` on `β ⊕ κ×ℕ`, **`munf_is_frame`** (`Frame qnet ⟹ Frame munf`, all properness derived from the quotient's own strong-EQ — no extra hypotheses), the **`MultiTier`** certificate (any kernel family, per-kernel direction, constant cross-kernel interfaces; validity = Hintikka obligations per edge class incl. cross-kernel `kq_all` and cross-kernel fulfilment), **`multiTier_hintikka`** + capstone **`multiTier_sound`**, and witness **`cboth_satisfiable`** (`Cinf ⊓ ∃DR.(∃PPI.⊤ ⊓ ∀PPI.∃PPI.⊤)` — an ascending AND a descending infinite tower, DR-linked: two kernels of opposite direction, beyond any single-kernel certificate with finite external part). Round C (2026-07-22/23): the **executable first-order checker** — `FinMT` (certificates as pure list data: atom tables, concept lists, direction flags; Gödel-numerable), total decoder `decodeMT`, computable oracle-free Boolean checker **`mtOkB`/`mtAcceptB`** (folds over index ranges and type lists; the frame conditions checked uniformly on a raw `Nat`-encoded quotient `qraw`), soundness **`mtOkB_sound`** (checker ⟹ `MultiTierOk (decodeMT F)`) and capstone **`mtAcceptB_sound`** (acceptance ⟹ `Satisfiable` — first-order data to model, end to end); witness `cboth_satisfiable_exec` re-derives the two-tower result through the checker with the certificate as plain lists, and the acceptance is proved **by kernel `decide`** — no `native_decide`, so the axiom profile stays `propext`/`Quot.sound` even for the executable witness. Round D1 (2026-07-23): checker **completeness** — **`mtOkB_iff`** (the Boolean checker accepts EXACTLY the valid decoded certificates), acceptance-completeness **`mtAcceptB_complete`** (a valid certificate carrying `C0` at any node yields an accepted root index), and the fragment's decision-grade reduction **`decidableSat_of_codes`** (a fixed candidate-code list + the completeness premise — every satisfiable concept has an accepted code in the list, i.e. exactly the round-D2 extraction — yields `Decidable (Satisfiable C0)`; soundness side premise-free). **The EXTRACTION (completeness) side + fragment lifts (2026-07-23/24):** the **horizontal recursion** `rnodes` with the coverage theorem **`rnodes_covers`** (every demand of a reachable node's requirement type is fulfilled by a reachable node — the project's historically-designated risk, now kernel-checked); the **∀-free fragment** closed end to end (**`satisfiable_iff_allfree_cert`**, honestly a certificate characterization not an FMP); and the **∀DR-propagation lift** — the **first fragment with genuine ∀-firing certified both directions** (**`satisfiable_iff_podr_cert`**): fragment `DRFrag` (every ∃ is ∃DR, every ∀ is ∀DR hence ∀PO-free, each ∀DR DR-guard-free), certificate via the **saturated-label recursion** `slabel` (expand-closed reverse ∀DR-firing batch) + coverage `snodes_covers` + the **tree-structural frame** `symDrPo_frame` (DR on ∃DR-demand edges, PO elsewhere, EQ diagonal — a valid RCC5 frame for any symmetric {DR,PO} labelling) lifted through the empty-kernel quotient (`qnet_empty_frame`); `ee_all` on DR = the ∀DR reverse-firing (`slabel_dr_forward/reverse`), on PO/EQ vacuous. **THE HORIZONTAL ∀PO-FREE FRAGMENT (2026-07-24, clean pivot):** `satisfiable_iff_hfrag_cert` — the full ∀PO-free fragment MINUS vertical existentials `∃PP`/`∃PPI`, certified BOTH directions, strictly generalising the ∀-free and ∀DR-propagation results. Fragment `HFrag`: every `∃` is DR/PO/EQ, every `∀` is non-PO (∀PO-free), NO guard-freeness. Handles nested `∀DR.(∀DR.A)`/`∀DR.(∃DR.B)`, `∀PP`/`∀PPI` (vacuous on the DR/PO/EQ frame), `∀EQ`/`∃EQ` (reflexive), `∃PO`. The pivot that dissolved the `∀DR`-fixpoint AND the `∃EQ`/`∀EQ` fold at once: the label is the **model type truncated by modal depth** (`mtk C₀ I x k` = model-true formulas of depth ≤ k). The model is already `∀`-closed both ways (`mty_all` forward, `dr_reverse_sat` reverse via `conv DR = DR`), and depth-truncation gives termination — so NO syntactic reverse-firing recursion. `mtkNodes` recurses on the budget `k` directly (each demand's witness at `k-1`); coverage `mtkNodes_covers`; `mtHF_ok` (`ee_all` three-way — EQ diagonal `mtk_all_eq`, DR `mtk_all_fwd`/`mtk_all_dr_rev`, PO excluded; `e_ex` three-way — DR/PO children, `∃EQ` = same node). Valid for a characterization (the extraction has the model); `reqType`/`slabel` stay for the decidability layer. Only `∃PP`/`∃PPI` (vertical kernels) now remain toward full ∀PO-free. Still a certificate characterization (β an arbitrary Type); Fintype β + K(C₀) ⟹ Decidability is next. Zero `sorry`. |
| `formal/PosetBridge.lean` | 1,354 | `propext`, `Classical.choice`, `Quot.sound` | (2026-11-11, **unreviewed**.) Imports `POFreeLift`. `poset_bridge` / `poset_bridge_fin`, `patsys_to_rcc5`, `decidablePSat_of_full`, `spiralConcept_*`, `k2_sat`, `ccyc_unsat`. Not formalized: Scott normal form; the imported decidability theorems. Zero `sorry`. |

**Toolchain.** Lean 4.33.1, pinned by convention: there is no mathlib, no
lakefile and no `lean-toolchain` file in `formal/`, so a bare `lean` uses elan's default,
which has moved past 4.33.1 and deprecates idioms `POFreeLift.lean` uses. All
nine files were last built on 4.33.1 on 2026-12-26 (0 errors, 0 warnings).
Build each file directly:

```
cd formal
L="elan run leanprover/lean4:v4.33.1 lean"
$L -o Round19Transport.olean Round19Transport.lean
LEAN_PATH=. $L FiniteCertificates.lean
$L RCC5NormalForm.lean
$L ForcingReduction.lean
$L SemiDecidability.lean
$L -o POFreeLift.olean POFreeLift.lean     # ~1 min; writes the .olean the next files import
LEAN_PATH=. $L -o PosetBridge.olean PosetBridge.lean
LEAN_PATH=. $L -o Undecidable.olean Undecidable.lean
LEAN_PATH=. $L FragmentCheck.lean
```

The mirror harness `verification/python/wp34_round19_lean_mirror.py`
subprocess-builds `Round19Transport.lean`, asserts return code 0 and zero
`sorry`, and cross-checks a Python transcription of the transport layer.

## Why Lean, and what "certified" means here

The project ran an adversarial-review methodology: every prose proof was
handed to a fresh, skeptical reviewer, and a defect or an overclaim was found in
all but three of the first twenty-two reviews. Prose proofs of this kind repeatedly *assumed*
the hard step. Moving the load-bearing soundness argument into a proof
assistant removes that failure mode for the parts it covers: the kernel
refuses to accept a gap.

What is kernel-checked is the **soundness** direction (a valid finite
certificate unfolds to a genuine RCC5 model of the concept) and the
**faithfulness** of the Hintikka abstraction (the type-level certificate
loses nothing relative to models). What is *not* proved — deliberately —
is the **completeness / finite-realizability** direction: that every
satisfiable concept admits a *bounded* finite certificate. While the project was looking for a
decision procedure this was the missing step (F6, bounded width; and the uniformization W2′, which
folds into F6). It cannot be supplied: since the logic is undecidable, for every computable
bound some satisfiable concepts have no certificate within it. This section and the next describe that development as it was carried out.

## The progression (rounds 19–30)

The Lean development grew round by round; each round was written to be
attacked by the next review. The line below "R*n*" names the object
added.

- **R19 — the transport layer, in Lean.** The certificate transport layer
  (the map from certificate syntax to the operational frame) was defined
  in Lean 4 core with exactly one intentional `sorry`
  (`uSource_eq_frame`). Prior prose renditions of this exact step had
  produced review defects #11 and #12; in Lean the totality/order issues
  that caused them are compiler-enforced or definitional.
- **R20 — the `sorry` is proved.** `uSource_eq_frame` becomes a
  kernel-checked theorem via `frame_char` + `uSourceFuel_irrel` (fuel
  adequacy at the exact threshold). The proof *forced* four `Wellformed`
  clauses (`targets_exist`, `targets_length`, `net_conv`, `f_reads_rows`)
  that had been intended-but-unstated since round 15 — in prose each would
  have been the next defect; in Lean they were unprovable-goal errors.
- **R21 — the S-layer soundness kernel.** `SCond` (the manuscripts' S4
  condition as certificate-computable checks) ⟹ `frame_closed`,
  `frame_conv`, `frame_proper`: a wellformed, S-conditioned certificate
  unfolds to a proper atomic RCC5 network. The `certD` witness reproduces
  the WP32-C adversarial negative control in the kernel.
- **R22 — the catalogue level.** `scat_scond`: the S-condition stated on
  the catalogue data alone (`SCat`, step-count-independent) plus
  parent-pattern agreement (`Faithful`) yields the full per-unfolding
  `SCond`. One finite check certifies unboundedly many step lists.
- **R23 — the catalogue generator.** `buildCert` folds a plan into a
  certificate; `build_wellformed` and `build_faithful` prove
  wellformedness and faithfulness *by construction*, so
  `catalogue_soundness` gives closed frames for every valid plan with no
  per-certificate proof.
- **R24 — the logic layer.** `Concept` (NNF, inverse roles absorbed),
  `sat` (satisfaction over an atomic frame), `Hintikka` (locally coherent
  type labelling, one-step ∃-fulfilment — no parity/eventuality
  condition), `truth_lemma`, and the capstone `sat_from_hintikka`
  (wellformed + S-conditioned + a root-anchored Hintikka labelling ⟹ an
  actual RCC5 model). The soundness pipeline now runs certificate syntax →
  RCC5 model of the logic, every step kernel-checked.
- **R25 — completeness of the abstraction.** `satisfiable_iff_hintikkaP`:
  a concept is RCC5-satisfiable iff there is an RCC5 frame with a Hintikka
  labelling carrying it (`←` soundness, `→` `model_hintikkaP` — every
  model's own satisfaction relation is a Hintikka labelling). So the
  type-system certificate loses nothing relative to models.
  `CompletenessObligation` *states* — but does not prove — the one remaining
  target: every satisfiable concept admits a *finite* catalogue + plan +
  Hintikka labelling. Its hard sub-parts are F6 and W2′.
- **R26 — a decision-grade reduction (later corrected).** `BoundedDecider`
  + `BoundedDecider.decidable`: a bounded decidable certificate
  characterization derives `Decidable (Satisfiable C0)` by finite search.
  *The 15th review correctly found this premise oracle-inhabitable* (a
  classical oracle `check C _ := decide (Satisfiable C)` inhabits it
  vacuously). Superseded by R29.
- **R27 — carrier-polymorphic satisfiability (F2 closed).** `Interp`,
  `sat`, `RCC5Interp`, `Satisfiable` made carrier-polymorphic:
  `Satisfiable C0 = ∃ α, ∃ I : Interp α, …` is genuine arbitrary-domain
  (reference) satisfiability; the occurrence-based pipeline is the
  `α = Occ` instance. Confirmed genuine by the 15th review.
- **R28 — finite-coding of certificates (F1, partial).** `fn_finitely_coded`
  (a function is finite data on a finite domain) + finite code types
  `FinTemplate`/`FinCatalog` with total decoders + `f_factors_through_rows`.
  *The 15th review correctly found the non-vacuity witness degenerate*
  (empty domain); repaired and completed in R29.
- **R29 — the honest non-oracular bridge (F1 wired, F3 oracle-vacuity
  closed).** The full finite-code bridge: `hintikkaB` (a decidable Boolean
  Hintikka-checker — the structural `Hintikka` quantifies over infinite
  types and is not directly decidable) + `convTableOk` (a finite converse
  check forcing the infinite-domain `net_conv`/`core_conv`) + `decodeB` (a
  bridge decoder with `F_reads` by construction) + `CatOkFin`/`SCatFin` +
  `decodeTau` (a finite labelling table) → `finAcceptB`, a **fixed,
  non-oracular** Boolean checker of first-order finite code; `finAccept_sound`
  proves passing ⟹ `Satisfiable`; `decidableSat_of_finScheme` derives
  `Decidable` from a fixed enumeration + a completeness premise *about the
  fixed checker*. Because the checker forces exhibiting a real certificate,
  the premise is not oracle-inhabitable; the route to it that the project
  pursued is F6 ∧ W2′, argued but not formalized.
  `finAccept_nonvacuous` witnesses that the checker genuinely accepts.
- **R30 — F4 fixed.** `SCat.net_r3` was over-checking degenerate
  fresh-port triples (reading junk diagonal values), a completeness-side
  over-restriction. Now guarded; the sole consumer `fresh_tri` supplies
  the guards from its own hypotheses, so soundness is unaffected.

Alongside the normative file: `RCC5NormalForm.lean` (the certified RCC5
normal form, harvested from the regular-cover pivot) and
`ForcingReduction.lean` (the forcing reduction of Observation 7.5,
formalized modulo a single adequacy hypothesis).

## The Π⁰₁ observation (2026-07-17)

A late observation, separate from the normative development and new to the
project record — though **not new**: Lutz & Wolter proved it in 2006 (LMCS
2(2:5), Theorem 28, for L_RCC5(RS), which is ALCI_RCC5), which the project
missed until 2026-09-14. **SAT(ALCI_RCC5) is Π⁰₁.** The abstract composition-table
semantics is finitely first-order axiomatizable (exactly-one-atom per pair,
EQ = identity, converse coherence, composition closure — all universal FO
sentences over the finite table), and ALCI embeds by the standard translation
over arbitrary carriers (exactly the round-27 carrier-polymorphic
`Satisfiable`). By Gödel completeness, UNSAT is r.e.; so SAT sits at Π⁰₁ — the
domino problem's level.

*(Since December 2026: SAT is Π⁰₁-complete, so it is not r.e., and no complete format of
finite certificates exists. What follows is the reasoning of July.)*

Consequence: decidability ⟺ SAT is *also* r.e. ⟺ every satisfiable concept has
*some* finite certificate, **with no computable bound demanded.**
`formal/SemiDecidability.lean` formalizes the dovetailing schema. Its four
inputs are hypothesis fields (never axiomatized): checker soundness (the
project's `finAccept_sound`), refutation soundness, *qualitative*
certificate-completeness (= F6 ∧ W2′ minus the width budgets), and Gödel
completeness. From them it derives `decideB_correct`, `decidableSat`, and
`quantitative_free` (the computable bound returns for free a posteriori). The
Markov search core (`firstHit`) is classical-free (propext + Quot.sound);
`Classical.choice` enters only through the termination certificate, an erased
`Prop`, so the compiled program is a plain loop and `#eval` runs it. The FO
transcription the observation rests on — that the axioms carve out exactly the
Lean frame conditions, and that the standard translation matches the certified
`sat` — is cross-checked in `verification/python/wp84_fo_pi01_transcription.py`
(exhaustive for domains ≤ 3 points, 0 mismatches).

**What it does and does not do.** It weakens the keystone from *quantitative*
F6 (a width bound computable from C₀ — the target behind most review defects)
to its *qualitative* core (some finite-width model exists). It does **not**
settle the problem: qualitative F6 is untouched, and the Π⁰₁ placement adds one
standard external theorem (Gödel completeness) to the RCC5 patchwork property
and parity-automaton emptiness. The Proposition itself is prose + probe, not
Lean (formalizing Gödel completeness is out of scope for the core-Lean,
no-mathlib artifact); `SemiDecidability.lean` formalizes the *reduction* that
consumes it. The natural next stone (recorded, not laid): a Gödel-numbering
of `FinCatalog` codes to instantiate `certB` concretely, plus a bridge lemma
finScheme ⟹ DovetailScheme, which would make the "strictly weaker premise"
ordering itself kernel-checked. (All of this is the state of July. Qualitative F6, in the sense of a finite certificate for every
satisfiable concept in some checkable format, is now known to fail.)

## The fragment certification campaign (2026-07-22, round A)

A new campaign, distinct from the full-logic development: certify the
**∀PO-free fragment decidability theorem end-to-end** — the project's
strongest unconditional result, currently theorem-level
(`papers/two_tier_quotient_ALCIRCC5.tex`,
`papers/po_free_fragment_ALCIRCC5.tex`; explainer
`papers/WHY_PO_FREE_IS_DECIDABLE.md`). Unlike the full logic, there is
**no open mathematics** here — the remaining risk is transcription risk
(the round-19/20 lesson: prose proofs shed unstated clauses when
Lean-transcribed). Route decision (Michael, 2026-07-22): follow the
**established two-tier quotient route**, not a new ordered-disjoint
tableau calculus — the tableau sketch has two classic danger seams
(upward-travelling ∀DR obligations vs. blocking; the #-flood on unfolded
chain copies) that would themselves need adversarial review first.

**Round A (landed, in `POFreeLift.lean`): the logic layer over the
unfolding.** `Concept`/`Interp`/`sat`/`Hintikka`/`truth_lemma`/
`RCC5Interp`/`Satisfiable` mirror the normative artifact clause for
clause (a future bridge is transcription); the **two-tier single-kernel
certificate** (`TwoTier`/`TwoTierOk`) states validity as the Hintikka
obligations quotiented by the unfolding's finitely many **edge classes**
(ext–ext = `E`; ext–chain = the constant interface against every phase;
chain–chain = `PP` upward / `PPI` downward between every phase pair,
`EQ` on the diagonal); `twoTier_hintikka` proves a valid certificate's
labelling is a genuine Hintikka labelling of the infinite unfolding
(chain arithmetic: `Nat.mod_lt` + `exists_later_phase`); capstone
**`twoTier_sound`** = valid certificate ⟹ `Satisfiable`, via
`unf_is_frame` + truth lemma. Soundness is fragment-agnostic (all
universals are checked on all edge classes); `POFree` is defined as the
completeness-side vocabulary. Non-vacuity: **`cinf_satisfiable`** —
`∃PP.⊤ ⊓ ∀PP.∃PP.⊤`, which has *no finite model*, is proved
`Satisfiable` through the full pipeline. Round-A design restriction
(documented in-file): single ascending kernel; no chain-internal `PPI`
fulfilment (rung 0 has no predecessor) — the extraction uses stabilized
external `PPI` witnesses instead, per the paper's forward-absorption
discipline. Zero `sorry`; axioms `propext`, `Quot.sound`.

**Round B (landed, same day): the multi-kernel lift.** Rather than
iterating the one-kernel lift through a dependent chain of carriers,
round B defines the multi-kernel unfolding *directly*: the certificate's
finite quotient is `qnet` on `β ⊕ κ` (externals + one node per kernel,
kernel–kernel values `Q`), the generated structure `munf` on
`β ⊕ κ×ℕ` (one *directed* ℕ-chain per kernel — `up : κ → Bool`,
ascending or descending via the mirrored-chain fact `desc_cc`), all
interfaces constant. **`munf_is_frame`**: `Frame qnet ⟹ Frame munf`,
with every properness condition *derived* from the quotient's own
strong-EQ clause (no extra hypotheses); the new triple configurations
are same-kernel pairs (self-absorption/`conv_super` with the chain value
in `{PP,EQ,PPI}`) and all-distinct triples (which project onto quotient
triples). The `MultiTier` certificate generalizes `TwoTier` (validity
adds the cross-kernel edge classes `kq_all` and a cross-kernel
fulfilment branch in `k_ex`; chain-internal fulfilment runs in each
kernel's own direction `cdir`); `multiTier_hintikka` + capstone
**`multiTier_sound`**. Witness **`cboth_satisfiable`**:
`(∃PP.⊤ ⊓ ∀PP.∃PP.⊤) ⊓ ∃DR.(∃PPI.⊤ ⊓ ∀PPI.∃PPI.⊤)` — a model needs an
ascending and a descending infinite tower, DR-linked; the certificate
has two kernels of opposite direction and no externals. Zero `sorry`;
axioms unchanged.

**Round C (landed, 2026-07-22/23): the executable first-order
checker.** `FinMT` makes certificates pure list data — `tauE` (external
type lists), `E`/`K`/`Q` (atom tables), `up` (direction flags), `phases`
(per-kernel phase-type lists) — with out-of-range reads defaulted, so
the decoder `decodeMT : FinMT → MultiTier (Fin nE) (Fin nK)` is total
and reads exactly the same raw accessors the checker uses (defaults are
never a soundness concern). The checker `mtOkB`/`mtAcceptB` is a
computable, oracle-free Boolean program: the quotient-frame conditions
are checked uniformly on a raw `Nat`-encoded network (`qraw`, externals
then kernels), everything else by folds over index ranges (`ballB`/
`bexB`) and over the type lists with constructor matching. Soundness is
the round's theorem chain: `frameB_sound` (raw checks transfer to the
decoded quotient frame through an index correspondence `qraw_corr`),
`mtOkB_sound` (checker ⟹ `MultiTierOk (decodeMT F)`), capstone
**`mtAcceptB_sound`** (acceptance ⟹ `Satisfiable C0`). The two-tower
witness re-runs through this route as plain data (`cbothFin`), and its
acceptance `cbothFin_accept` is proved by kernel **`decide`** — the
checker literally executes inside the kernel, and no `native_decide` is
needed, keeping even the witness on `propext`/`Quot.sound`. What round C
does *not* include (deferred to round D, where it is needed): the
checker's *completeness* (`MultiTierOk (decodeMT F) → mtOkB F = true`),
and an enumerator of `FinMT` codes.

**Round D1 (landed, 2026-07-23): checker completeness + the decision
reduction.** The converse of round C: `mtOkB_complete` proves the
Boolean checker accepts every valid decoded certificate (per-check
intro lemmas mirroring the soundness eliminations; the frame direction
runs through the inverse index correspondence
`decIdx`/`encIdx_decIdx`/`qraw_eq`), giving **`mtOkB_iff`** — the
checker accepts EXACTLY the valid decoded certificates.
**`mtAcceptB_complete`**: a valid certificate carrying `C0` at any
node of its unfolding yields an accepted root index (the `rootB`
generalization from round C is what makes this true). Capstone:
**`decidableSat_of_codes`** — for any fixed candidate list
`codes : List (FinMT × Nat)`, the premise "`Satisfiable C0 → some code
in `codes` is accepted`" yields `Decidable (Satisfiable C0)` by
running the checker down the list; the accepting branch needs no
premise at all (`mtAcceptB_sound`). This is the fragment's exact
analogue of the normative artifact's `decidableSat_of_finScheme`, with
one decisive difference: for the full logic the premise is the OPEN
mathematics (F6 ∧ W2′); for the ∀PO-free fragment the premise is a
THEOREM-LEVEL statement (the two-tier extraction) awaiting
transcription. Zero `sorry`; axioms unchanged.

**Round D2a (landed, 2026-07-23): model-side chain analysis.** The
first stone of the extraction: the two-tier paper's
**external-relation stabilization lemma**, kernel-checked as a theorem
about arbitrary models. In any `RCC5Interp`, along an ascending
`PP`-chain (`chain_model_pp`/`chain_model_ppi`/`chain_model_distinct` —
model-side chain transitivity and strong-EQ distinctness), the relation
of a fixed external element follows the monotone rank order
`{DR,PP} → {PO,EQ} → {PPI}` (`stabRank_mono`/`stabRank_fix`, both
`decide`-checked against the table; `EQ` cannot even self-loop), hence
**`external_stabilizes`**: it is eventually constant. Corollaries
**`backward_forcing_dr`**/**`backward_forcing_pp`** (a `DR`/`PP`
external is `DR`/`PP` at ALL earlier positions) and
**`forward_absorption_ppi`** (a `PPI` external stays `PPI` at all later
ones) — exactly what makes one constant certificate edge an honest
summary of infinitely many model edges, now proved on the model side.
`external_stabilizes` is the file's first classical theorem
(`Classical.choice`, via `by_cases` on undecidable ∃ over ℕ —
inevitable: the stabilization index is not computable from an abstract
model); the forcing corollaries and everything before it remain
`propext`/`Quot.sound`. Zero `sorry`.

**Rounds D2b + D2c (landed, 2026-07-23): the extraction's model-side
toolkit is complete.** D2b: subformula closure `cl` (transitively
closed) + classical model types `mty` (with the semantic Hintikka facts
`mty_clash`/`mty_and`/`mty_or`/`mty_all`/`mty_ex`); the **infinite
pigeonhole** (`recurrent_tail`: past some index every occurring value
recurs infinitely often; `segment_exists`: equal-typed pairs past any
bound); **segment coherence** (`seg_pp`/`seg_ppi`/`seg_eq`: with
type-equal endpoints `mty(c i) = mty(c j)`, a segment's phase types
satisfy the kernel `kk`-conditions — `∀PP` climbs to the top endpoint
and re-enters through the type equality, `∀PPI` dually down). D2c:
**syntactic vacuity** (`pofree_cl_all`, axioms `propext` ONLY: a
∀PO-free concept's closure contains no `∀PO` subformula;
`mty_no_all_po`: no model type ever carries a `∀PO` obligation — the
kernel-checked escape-valve fact making every constant-`PO` interface
logically unchallengeable) + **witness selection**
(`dr_witness_all_below`/`pp_witness_all_below`: a recurring `DR`/`PP`
demand has, past any bound, a witness with the CONSTANT demanded
relation to all chain positions below — late occurrence + backward
forcing; `ppi_witness_all_above`: dual via forward absorption) — the
constant-interface rows a segment-kernel's designated witnesses need.

**Rounds E0 + E1 (landed, 2026-07-23): the glue layer.** The
compositional backbone of the assembly, both `propext`-ONLY: `glueMT`/
`glue_ok` (binary all-cross-`PO` amalgamation of valid certificates is
valid — wp48's free amalgamation at the certificate level; cross
triangles close by the `PO` row/column facts, cross edges never fire an
obligation given `MTNoPo`, discharged in context by `pofree_cl_all`)
and `glueFam`/`glueFam_ok` (the n-ary FLAT family glue over common
index types, with **`MTOkPool`**: blocks may leave `∃PO`-demands
PENDING against a tagged pool; pool realization makes the glued family
STRICTLY valid — the pending demand's realizer sits in a different
block, and the cross edge is `PO`, exactly the demanded relation).
Intended instantiation: one block per vertical/DR demand component +
one "library" block per `∃PO`-subformula; libraries only demand
strictly smaller libraries, so the pool closes.

**Round E2a (landed, 2026-07-23): assembly site preparation.** The
first stone of the block construction — the moves every block builder
makes, certified once: (1) **the finite type universe**
(`sublists`/`filter_mem_sublists`/`mty_mem_sublists`: every model type
is a sublist of `cl C0`, instantiating D2b's pigeonhole for the type
sequence of any model chain); (2) **read-off frames** (`frame_ext`,
`readoff_frame`, `readoff_qnet_frame` — the last AXIOM-FREE): the
restriction of a model's atomic relation to any family of pairwise
distinct domain elements is a `Frame`, and a quotient network whose
external values, kernel rows, and kernel–kernel values are read off
the model at distinct representatives satisfies `frame_q` FOR FREE —
the assembly never re-proves composition closure; (3) **the chain
builder** (`buildChain` + `_zero`/`_prop`/`_step`/`_dom`): dependent
choice turns any productive predicate (`S x` guarantees a
`PP`-successor satisfying `S`) into an infinite ascending model chain
— the only place the vertical recursion needs choice; (4) **segment
selection** (`segment_select`, the capstone): past any bound, a model
chain has a segment with type-equal endpoints chosen past BOTH the
recurrent tail (every phase type recurs cofinally — exactly the
recurrence hypothesis of D2c's witness selection) and the joint
stabilization horizon of any finite external list
(`externals_stabilize`; relations constant from the segment base on —
the kernel's constant interface rows), plus `segment_kk_pp`/
`segment_kk_ppi` re-indexing D2b's segment coherence to the
phase-offset `MultiTierOk.kk_*` shape. Ascending chains only,
mirroring D2a–D2c; the descending duals are a mirrored round. Zero
`sorry`.

**Round E2a′ (landed, 2026-07-23): the descending mirror.** The full
D2a–D2c + E2a toolkit for DESCENDING chains (`rho (d i) (d (i+1)) =
ppi`) — the model-side counterpart of the `up = false` kernels that
round B's `munf` already unfolds soundly. Mirrored DIRECTLY (as round
B mirrored round A): a transpose-duality functor exists in principle
(flip `rho`, swap `PP ↔ PPI` in concepts), but the assembly mixes
ascending and descending kernels over the SAME interpretation and
concept, so every statement is proved in the exact shape the block
construction consumes — no transposition layer to thread through. The
mirrored algebra: stepping down is `comp(PP,·)`, rank order reversed
`{PPI} → {PO,EQ} → {DR,PP}` (`dstabRank`); `comp(PP,DR)`/`comp(PP,PP)`
are now the absorbing cells (FORWARD forcing `dforward_forcing_dr/pp`),
`comp(PPI,PPI)` the backward one (`dbackward_absorption_ppi`);
`dexternal_stabilizes`; segment coherence swaps roles (`dseg_ppi` =
the mirror of `seg_pp`: `∀PPI` descends to the far endpoint and
re-enters through the type equality; `dseg_pp` = the mirror of
`seg_ppi`); witness selection duals (`dppi_witness_all_below`,
`ddr/dpp_witness_all_above`); `dbuildChain`; `dexternals_stabilize` +
`dsegment_select` + `dsegment_kk_*`. `seg_eq`/`seg_ex_eq` are
direction-agnostic and needed no duals. Zero `sorry`; file now ~4,643
lines; the forcing duals are choice-free like their ascending
counterparts.

**Round E2b (landed, 2026-07-23): witness banks + the kernel site.**
The second stone of the block construction: segment selection (E2a/
E2a′) composed with witness selection (D2c/E2a′) so that EVERY
`DR`/`PP`/`PPI` demand of every phase type gets a designated witness
whose relation to the WHOLE segment is the constant demanded atom —
the external row `K k w` the certificate kernel will declare. The
round resolves the SINGLE-KERNEL selection-order subtlety (the first
piece of item 3's circularity below): witnesses whose constancy comes
from BACKWARD forcing (`DR`/`PP` ascending, `PPI` descending) are
picked AFTER the segment — constancy below a late pick covers any
fixed segment; witnesses whose constancy comes from FORWARD absorption
(`PPI` ascending, `DR`/`PP` descending) are collected BEFORE it into
an anchored BANK — one witness per recurring type and demand, uniform
anchor by `anchored_all` (generic finite anchor-uniformization,
propext-only), classical case split on recurrence, nested fold over
the `sublists (cl C₀)` universe — and the segment is then selected
past the bank's anchor (`ppi_witness_bank`, `ddrpp_witness_bank`).
Capstones **`kernel_site`**/**`dkernel_site`**: past any bound, a
model chain has a segment with type-equal endpoints, constant context
rows, cofinally recurring phase types, AND a constant-row witness for
every `DR`/`PP`/`PPI` demand of every phase type. `∃EQ` demands are
in-phase (`seg_ex_eq`); `∃PO` demands pend against the pool (E1) —
neither needs a witness row. Zero `sorry`; file now ~4,919 lines;
axioms unchanged (choice only in the model-side layer).

**Round E3a (landed, 2026-07-23): the one-kernel block.** The
kernel-attachment move certified end-to-end at the CERTIFICATE level —
the inner loop of item 2's assembly recursion. **`BlockOk`** =
`MTOkPool` minus exactly ONE field: the externals' own fulfilment
`e_ex`, the residual the recursion discharges by growing the block (an
external's non-`PO` demands are demands of a MODEL type, so `mty_ex`
re-applies; its `PO` demands pend against the pool);
**`mtOkPool_of_block`** (axiom-FREE) restores full pooled validity
once the residual is discharged. **`one_kernel_block`**: from a kernel
site, an actual `MultiTier β Unit` — externals indexed by the SUBTYPE
of carrier elements that are context elements or designated witnesses
(`Classical.choose` of the serving clause), so the representative map
is injective BY CONSTRUCTION (no deduplication machinery) and
`readoff_qnet_frame` gives `frame_q` for free; kernel representative =
the segment base `c i`, provably distinct from every external (an `EQ`
row would identify it with two distinct chain elements); phases = the
segment's model types; propositional/universal fields = `mty` facts +
row constancy; `k_ex` routes `DR`/`PP`/`PPI` demands to their
designated witnesses (row at offset 0 = the demanded atom), `EQ`
in-phase, `PO` to the pool; `MTNoPo` free from `mty_no_all_po`.
**`kernel_block_of_chain`** composes site + block: EVERY ascending
model chain carries, past any bound, a valid one-kernel block whose
phases are the model types of a type-equal segment, with the pool
premise reduced to `PO`-demand coverage over `cl C₀`. The β index is
finitely generated (context list + one witness per demand triple
`(a ≤ p, r, D ∈ cl C₀)`) — its finite ENUMERATION is D2d's business.
NOT yet: the multi-kernel block (declared `Q` values — the rectangle
problem) and the recursion that discharges `e_ex`. Zero `sorry`; file
now ~5,228 lines; axioms unchanged.

**Round E3a′ (landed, 2026-07-23): the descending one-kernel block.**
The mirror of E3a (as E2a′ was to E2a): **`done_kernel_block`** — a
descending kernel site yields a `MultiTier β Unit` certificate with
one DESCENDING kernel (`up = false`), same external-subtype
construction, same read-off discipline, `kk_pp`/`kk_ppi` from the
descending segment-coherence duals (`dsegment_kk_pp`/`dsegment_kk_ppi`);
`seg_eq`/`seg_ex_eq` are direction-agnostic and reused as-is.
**`dkernel_block_of_chain`**: every descending model chain carries,
past any bound, a valid descending one-kernel block. Zero `sorry`;
file now ~5,427 lines; axioms unchanged. Both chain directions of the
kernel-attachment inner loop are now certified; the assembly's block
builders can consume either.

**Round E3b (landed, 2026-07-23): the ordered-disjoint frame — the
rectangle problem RESTRUCTURED.** **`ordered_disjoint_frame`**
(axioms: `propext` ONLY): a labelling with reflexive strong `EQ` and
coherent converses whose `PP` is TRANSITIVE and whose `DR` is
DOWNWARD-CLOSED along `PP` is composition-closed — a `Frame`. This is
wp47's CONVERSE direction certified at the artifact's composition
table (the forward direction is `formal/RCC5NormalForm.lean`; the
follow-up recorded there is now closed at this table). Proof anatomy:
of the 16 non-`EQ` composition cells, 4 are forced (`pp;pp`, `pp;dr`,
`ppi;ppi`, `dr;ppi` — exactly the two laws and their converses), 3
unconstrained, and all 9 remaining cells' exclusions derive from the
same two laws + converse coherence + strong `EQ`. `PO` imposes NO
condition — it is the normal form's residual value. CONSEQUENCE for
the multi-kernel block (item 3 below, revised): declare TIGHT values
(model-backed) on a skeleton transitively closed in `PP` and downward
closed in `DR` — both closures are model-FORCED through singleton
cells (`comp(pp,pp)={pp}`, `comp(pp,dr)={dr}`), hence automatically
RECTANGLE-CONSTANT — and declare LOOSE `PO` everywhere else with NO
model rectangle at all; frame closure is this theorem, and on the
Hintikka side every loose edge is inert for the fragment
(`mty_no_all_po`: no `∀PO` obligation fires across it, no demand is
routed through it). The rectangle problem thus survives ONLY for
tight values, where forcing gives constancy for free. Zero `sorry`;
file now ~5,684 lines.

**Round E3c (landed, 2026-07-23): the two-sorted block labelling.**
E3b packaged as the exact tool the multi-kernel builder calls:
**`twoSorted`** (`EQ` diagonal / read-off model value on TIGHT pairs /
loose `PO` elsewhere; classical `if`) with `twoSorted_elim`/`_tight`/
`_loose`, and **`twoSorted_frame`**: a SYMMETRIC tight skeleton closed
under the two ordered-disjoint forcings (`PP`-transitivity, `DR`
downward closure), values read off the model at INJECTIVE
representatives ⟹ the two-sorted labelling is a `Frame` — the loose
`PO` pairs never consult the model. The closure laws' VALUE side is
free (the model's own composition runs through the singleton cells);
only the skeleton's closure under the two forcings is the builder's
obligation. Zero `sorry`; file now ~5,821 lines; axioms as usual
(choice only via the classical `if`).

**Round E3d (landed, 2026-07-23): the multi-kernel block.** The
kernel-attachment layer generalized to ANY family of kernels over the
two-sorted discipline — the standing next obstacle since E3a, now
certified. **`mkBlock`** declares EVERY certificate value (`E`, `K`,
`Q`) through `twoSorted` on `β ⊕ κ` (externals ⊕ kernels, kernel
representative = its segment base `ck k (ik k)`); phases are the
segments' model types. **`multi_kernel_block`** proves `BlockOk` from
exactly the builder's obligations: (i) `frame_q` via E3c's
`twoSorted_frame` through the `qnet` bridge (`frame_ext` + a
four-case `rcases`, the kernel-diagonal `EQ` handled explicitly);
(ii) `ee_/ek_/ke_/kq_all` by `twoSorted_cases` (a full three-way split
of a declared value) — the tight branch fires `mty_all` after
RECTANGLE CONSTANCY (`hrectK` kernel-row / `hrectQ` kernel-pair
constancy across the segment) transports the row to the current phase,
the loose `PO` branch is killed by `mty_no_all_po` (this is where
`POFree C0` enters as a block-layer hypothesis, unlike the
all-read-off one-kernel case); (iii) `kk_pp`/`kk_ppi` dispatch
per-direction (`upf k`) to the E2a/E2a′ segment-coherence duals;
(iv) `k_ex` routes `DR`/`PP`/`PPI` to tight designated witnesses
(`hserve`, giving both `Tight` and the read-off row), `EQ` in-phase,
`PO` to the pool. `mkBlock_nopo` gives `MTNoPo` for free. Zero
`sorry`; file now ~6,121 lines; axioms unchanged. What this leaves:
INSTANTIATING the hypotheses (build the tight skeleton + prove its two
closure laws + rectangle constancy + `hserve` from an actual model +
the `e_ex` recursion), then finite enumeration.

**Round E3e (landed, 2026-07-23): the maximal read-off tight
predicate.** The two CLOSURE hypotheses of `multi_kernel_block`
(`htpp`/`htdr`) are dischargeable: for the maximal `tightNePo v w :=
ρ(elt v, elt w) ≠ PO` they follow PURELY from the two singleton
composition cells (`tightNePo_htpp` via `comp(pp,pp)={pp}`,
`tightNePo_htdr` via `comp(pp,dr)={dr}` — both `propext`-only, no
demand structure); `tightNePo_symm` is converse coherence + `conv PO =
PO` (`conv_ne_po`), AXIOM-FREE. `twoSorted_eq_readoff`: under this
predicate the two-sorted labelling COLLAPSES to the plain read-off
(`= ρ` pointwise — off-diagonal `PO` loose, non-`PO` reads the model,
diagonal `EQ` by reflexivity). This isolates the reusable algebraic
core: the closure obligation is SATISFIABLE, so the residual
instantiation work is entirely RECTANGLE CONSTANCY (`hrectK`/`hrectQ`).
A concrete assembly uses a SUB-predicate of `≠PO` (making varying
cross-kernel pairs loose so their rectangle obligation goes vacuous)
and re-verifies closure — but the comp facts are identical, so this is
the reusable half. Zero `sorry`; file now ~6,203 lines.

**Round E3f (landed, 2026-07-23): the general block fires from a real
chain.** The integration checkpoint — `multi_kernel_block` (E3d)
instantiated at `κ = Unit` with the maximal read-off predicate (E3e),
fed from an ascending `kernel_site` (E2b): **`multiBlock_of_site`**
discharges EVERY hypothesis of the general multi-kernel theorem from an
actual model chain (`hrectQ` vacuous — no distinct `Unit` kernels;
`htpp`/`htdr`/`hsymm` from E3e; `hrectK`/`hserve` from the site's
constant witness/context rows; the external subtype `W` = context ∪
designated witnesses, injective by `hWne`), and **`multiBlock_of_chain`**
runs the full pipeline `chain ⟹ kernel_site ⟹ multi_kernel_block ⟹
BlockOk`. This PROVES the general theorem's hypothesis bundle is
JOINTLY SATISFIABLE (not vacuously — the recurring defect class this
project's reviews kept finding), de-risking `multi_kernel_block` before
the multi-cluster assembly leans on it, and gives the
`kernel_site ⟹ mkBlock` bridge that assembly generalizes. Zero
`sorry`; file now ~6,359 lines.

**Round E3g (landed, 2026-07-23): kernels from persistent vertical
demand — the first stone of the assembly RECURSION.** WHERE the
kernels come from (LEAN.md item 1): a model element carrying a
PERSISTENT `∃PP` demand — `persistPP I C0 G x` := `∃PP.G` plus its
self-reproducing guard `∀PP.(∃PP.G)` — is a PRODUCTIVE predicate for
`buildChain` (**`persistPP_productive`**): the `∃PP.G` yields a
`PP`-successor `y` that again carries `∃PP.G` (from the guard,
`mty_all`) AND re-establishes the guard (because `∀PP` CLIMBS —
`sat_all_pp_up`, `comp(pp,pp)={pp}`). **`persistPP_chain`** turns any
such element into an infinite ascending model chain, every rung
carrying `∃PP.G` — a genuine kernel. Composed with
`multiBlock_of_chain` (E3f): **`block_of_persistent`** — a
persistent-`∃PP` element yields an ACTUAL certificate block, the
demand → kernel → certificate link the assembly instantiates once per
vertical demand component. Ascending only; the descending dual
(persistent `∃PPI` on a `PPI`-chain) is E3g′. Zero `sorry`; file now
~6,433 lines.

**Round E3g′ (landed, 2026-07-23): the descending persistent kernel.**
The mirror of E3g: `persistPPI I C0 G x` (`∃PPI.G` + guard
`∀PPI.(∃PPI.G)`) is productive for `dbuildChain` (`persistPPI_productive`:
the guard DESCENDS via `sat_all_ppi_down`, the `PP`-below step from
converse coherence `conv PPI = PP`); `persistPPI_chain` builds the
infinite descending kernel chain — the `up = false` kernel a mixed
assembly consumes alongside ascending ones. Zero `sorry`; file now ~6,485 lines.

**Round E3h (landed, 2026-07-23): the descending block mirror
(design plan round 1).** `dmultiBlock_of_site`/`dmultiBlock_of_chain` —
the descending mirror of E3f (`dkernel_site` + `multi_kernel_block` at
`κ = Unit`, `up = false`); `block_of_persistent_desc` — the descending
demand → kernel → certificate link (`persistPPI_chain` +
`dmultiBlock_of_chain`). Both chain directions now run the full
pipeline end-to-end. Mechanical mirror; zero `sorry`; file now ~6,632
lines. Design plan (ASSEMBLY_DESIGN.md §8) round 1 of 5 DONE; next =
requirement types as a Lean object.

**Round E3i (landed, 2026-07-23): the modal-depth termination measure
(design plan round 2).** The horizontal recursion's well-founded
measure: `mdepth C` = the `∃`/`∀` nesting depth. Every demand step
strictly decreases it — `mdepth_ex_lt`/`mdepth_all_lt` — and the
subformula closure never increases it (`cl_mdepth_le`, `propext`-only),
so a demand in `cl C₀` has argument depth `< mdepth C₀`
(`cl_ex_mdepth_lt`/`cl_all_mdepth_lt`): the horizontal unravelling has
depth bounded by `mdepth C₀`. The vertical half (`∃PP`/`∃PPI`) does not
terminate by this measure (the guard reproduces the SAME formula) — it
is kernel-absorbed (E3g/E3g′), design §4. Zero `sorry`; file now
~6,736 lines. Design plan round 2 of 5 DONE; next = the loose-`PO`
frame instance (reuse E3e).

**Round E3j (landed, 2026-07-23): rectangle constancy of forced edges
(design plan round 3).** The loose-`PO` frame instance rests on FORCED
tight edges being auto-rectangle-constant (pinned through a singleton
composition cell). The two shapes the assembly declares tight, both
now certified (`propext`/`Quot.sound`, no choice): `ext_pp_asc_const`
(an external `PP`-below an ascending kernel's base is `PP` to the WHOLE
chain — `comp(pp,pp)={pp}`; the `∃DR`-witness's ascending demand row)
and `ext_dr_desc_const` (an external `DR` to a descending kernel's top
is `DR` to the WHOLE chain — `comp(dr,ppi)={dr}`; the descending
`∃DR`-witness row). These are the `hrectK`/`hrectQ` inputs for forced
edges; every non-forced cross edge is loose `PO` (harmless via
`mty_no_all_po`), so NO joint/mutual chain stabilization is needed —
the rectangle problem is carried entirely by these singleton-cell
forcings. Zero `sorry`; file now ~6,797 lines. Design plan round 3 of
5 DONE; next = THE RECURSION (round 4, the big one, `e_ex` coverage).

**Round E3k (landed, 2026-07-24): the requirement-type generator
(round 4, component 1).** THE RECURSION begins — its node label first.
`expand I x F` = the model-GUIDED propositional expansion of a required
formula (its demanded propositional consequences, each `∨` resolved by
the guide `x`). A REQUIREMENT type, not a model type: `expand_sub_cl`
(subformulas of the seed ONLY — the well-foundedness of the `∃PO` pool,
design §3.1: a library for `D` demands only strict subformulas of `D`),
`expand_sub_mty` (guided by a model element, stays inside its type —
clash-free + demand-witnessed for free), `mem_expand_self` (seed
included), `expand_and`/`expand_or` (propositional Hintikka saturation
— the block-node propositional conditions). Component 1 of round 4 is
a clean, closed foundation; the coupled hard core REMAINS — the
∀-firing closure across the edge structure and the ∃-demand COVERAGE
(the designated risk, ASSEMBLY_DESIGN.md §8). Zero `sorry`; file now
~7,090 lines.

**Round E3k cont'd (component 2, 2026-07-24): the node label.** A node
requires a LIST of formulas (root `C₀` + `∀`-consequences fired in),
so its label is `reqType I x s = s.flatMap (expand I x)`. The
per-formula saturation lifts to the list: `reqType_sub_mty`
(model-realizable), `reqType_clash`/`reqType_nobot` (clash-/bot-free
from `⊆ mty`), `reqType_and`/`reqType_or` (propositional saturation),
`mem_reqType_of_mem` (seeds included) — exactly the propositional
block-node conditions `e_clash`/`e_nobot`/`e_and`/`e_or` for a
requirement-typed node. Zero `sorry`; file now ~7,159 lines. Still
REMAINING: ∀-firing closure across edges + ∃-demand coverage + block
assembly.

**Round E3k cont'd (component 3, 2026-07-24): the `∀`-firing
operation.** The primitive coupling node labels across edges: when the
recursion declares `u →r v`, every `∀r.c` in `u`'s label must land in
`v`'s SEED. `fire label r = label.flatMap (fireOne r)` is that seed.
`mem_fire` (`c ∈ fire label r ↔ ∀r.c ∈ label`, choice-free), `fire_sat`
(model-sound: a label in `x`'s type fires into any `r`-successor's
type, via `mty_all`), `fire_sub_cl` (fired seed stays in `cl`, finite,
choice-free). These close `ee_all`/`ek_all`/`ke_all`/`kk_*` once the
recursion threads them along its declared edges. Round 4 now has its
three primitives (`expand`/`reqType`/`fire`); REMAINING = the recursion
proper (the finite fixpoint closed under demand-witnessing + ∀-firing,
the ∃-demand COVERAGE) + K(C₀) counting. Zero `sorry`; file now ~7,226
lines.

**Round E3k cont'd (component 4, 2026-07-24): per-demand coverage
primitives.** What the recursion invokes at each `∃`-demand of a
requirement node: `reqType_ex_witness` (every demand a node carries has
a genuine MODEL witness — `mty_ex` through the label), `reqType_sub_cl`
(the node label is finite, within `cl C₀`), `reqType_ex_mdepth` (a
demand's argument is strictly shallower than `C₀` — the recursion's
decreasing measure, via `cl_ex_mdepth_lt`), + `expand_sub_cl_of`. These
are the model-side coverage STEP; REMAINING = threading them into a
finite closed node set (the fixpoint) + block assembly + K(C₀). Zero
`sorry`; file now ~7,275 lines. Round-4 primitives + per-demand steps
all certified; the recursion's global fixpoint/coverage is the coupled
core still open.

**Round E3k cont'd (components 5–6, 2026-07-24): the recursion measure
+ THE WELL-FOUNDEDNESS CRUX.** The horizontal recursion's termination
is now certified. `lmd s` = max modal depth over a seed list
(`mem_mdepth_le_lmd`, `lmd_lt`, both `propext`-only). `childSeed I x s
r c = c :: fire (reqType I x s) r` = the seed a demand `∃r.c` spawns
(argument + `∀r`-consequences across the new edge); `childSeed_sub_mty`
(realized at the demand's witness), `childSeed_sub_cl` (finite).
**`child_lmd_lt`**: the child label is STRICTLY shallower than the
parent — `lmd (reqType I w (childSeed …)) < lmd (reqType I x s)`. This
is where REQUIREMENT types earn their keep: every child-seed formula is
a strict-subformula consequence of a formula the parent carried, so the
measure genuinely descends (with full model types it would NOT — a
witness can satisfy fresh deep formulas). This is the decreasing
measure for the well-founded horizontal recursion. Zero `sorry`; file
now ~7,398 lines. REMAINING = the well-founded recursion itself (the
node set) + coverage + block assembly + K(C₀).

**Round E3k cont'd (component 7, 2026-07-24): THE HORIZONTAL RECURSION
— defined and terminating.** The global fixpoint's core now exists in
the kernel. `RNode` bundles a model guide with its label invariants
(`hdom`/`hmty`/`hcl`); `childNode` spawns the child node at a demand's
model witness (all invariants discharged by components 4–6);
**`rnodes`** is the well-founded recursion collecting the finite tree
of requirement nodes reachable by demand-witnessing — it type-checks
with `termination_by lmd (reqType I node.x node.s)` and `decreasing_by
exact child_lmd_lt hF` (compiled first try). `self_mem_rnodes` (root in
its own set). This is the vertical-free skeleton (no kernels yet — the
recursion descends only through the finite requirement structure). Zero
`sorry`; file now ~7,456 lines. REMAINING = COVERAGE (every demand
routed to a node of `rnodes` — the risk) + block assembly (`rnodes` →
`MultiTierOk`) + K(C₀)/FinMT.

**Round E3k cont'd (component 8, 2026-07-24): COVERAGE PROVEN — the
designated risk cleared.** For the horizontal recursion:
`sub_rnodes_childNode` (a demand's whole child-subtree ⊆ the parent's
set), `childNode_mem` (the child is reachable), `rnodes_trans`
(TRANSITIVITY — the whole reachable subtree of any reachable node is
reachable, by `rnodes.induct` well-founded induction), and the
capstone **`rnodes_covers`**: EVERY demand `∃r.c` carried at ANY
reachable node is fulfilled by a reachable node — its model witness,
which is `r`-related to the demanding node and carries `c` in its own
requirement label. This is the exact Coverage-Lemma the no-automata
thread kept re-opening and the design note (ASSEMBLY_DESIGN.md §8)
flagged as THE RISK — now a kernel-checked theorem for the horizontal
skeleton. Zero `sorry`; file now ~7,510 lines.

**Round E3k FINISHED (components 9–12, 2026-07-24): THE ∀-FREE FRAGMENT
IS CERTIFIED SATISFIABILITY-COMPLETE — the project's FIRST end-to-end
extraction.** Assembling the recursion into an actual certificate:
`AllFree` + `allfree_cl_no_all`/`allfree_reqType_no_all` (a ∀-free
concept carries no universal anywhere — so the `MultiTierOk` universal
conditions are VACUOUS); `mlabel` (merged label — same-guide nodes
collapsed so the read-off frame's strong-EQ holds) + its block-node
facts; `mtVF` (the certificate: externals = distinct guides, `κ =
Empty`, read-off relations, merged labels) + `mtVF_frame`
(`readoff_qnet_frame` at distinct guides) + **`mtVF_ok`** (`MultiTierOk
(mtVF root)` — universals vacuous, propositional from the merged label,
`e_ex` EXACTLY `rnodes_covers`); **`extract_allfree`** (every
satisfiable ∀-free concept has a valid finite multi-tier certificate
carrying it); and the capstone **`satisfiable_iff_allfree_cert`**: for
the ∀-free fragment, `Satisfiable C₀ ↔ ∃ valid MultiTier certificate
carrying C₀` — BOTH directions kernel-checked (`←` = the certified
soundness pipeline `multiTier_sound`; `→` = `extract_allfree`). This is
the first time the project has closed BOTH the soundness AND the
extraction side of a real satisfiability characterization. **Honest
label (calibrated after Michael's catch): this is a CERTIFICATE
CHARACTERIZATION, NOT a certified finite-model property.** The
certificate is built from a finite node set (and with `κ = Empty` the
unfolded model is in fact finite), but the theorem quantifies `β` as an
ARBITRARY `Type` — no `Fintype`/cardinality is stated or proved. So
"FMP" would overclaim; what is certified is "satisfiable ⟺ a valid
certificate exists". Axioms: `propext`/`Quot.sound`/`Classical.choice`
(model-side layer). Zero `sorry`; file now ~7,799 lines. REMAINING for
Decidability (and for a genuine certified FMP): a `Fintype β` + K(C₀)
bound + FinMT-encode `mtVF` → `decidableSat_of_codes`. REMAINING for the FULL
∀PO-free fragment: ∀DR-firing (bidirectional along DR-edges — needs the
tree-structural frame, not merged read-off) + vertical (`∃PP`/`∃PPI`)
kernel integration (splice E3a–E3h).

**Round E3l (2026-07-24, THE LIFT begun — Michael chose "lift to
∀PO-free" over grinding ∀-free Decidability): the tree-structural frame,
Step 1 foundation.** `symDrPo_frame`: ANY symmetric `{DR,PO}`
off-diagonal labelling (`EQ` diagonal, `DR` where a symmetric `d` holds,
`PO` elsewhere) is a genuine RCC5 Frame — because `comp` of `{DR,PO}`
always contains `{DR,PO}` (`drpo_closed`), `EQ` only on the diagonal,
irreflexivity not even needed. This is the frame the ∀PO-free assembly
needs: with the merged read-off frame, a real `DR` edge fires `∀DR`
BOTH ways (converse symmetry), so an ACCIDENTAL `DR` pair imposes an
unmet obligation; the tree-structural frame puts `DR` only on demand
edges and `PO` (which fires NOTHING in the ∀PO-free fragment) elsewhere.
`allfree_imp_pofree` records `AllFree ⊊ POFree`. Zero `sorry`; file now
~7,905 lines. STILL REMAINING (the hard part of the lift): wiring the
tree-adjacency `d` + the `∀DR` bidirectional fire-threading (the child
of a `∃DR` demand and its parent must SHARE their `∀DR`-closure) — this
needs augmenting the recursion; then `∀PP`/`∀PPI` via the vertical
kernels. The frame side is now discharged.

**The remaining assembly (recorded, not laid — the honest boundary).**
A full DESIGN SKETCH of this construction now exists:
`ASSEMBLY_DESIGN.md` (2026-07-23) — the two-layer picture (horizontal =
finite requirement-typed recursion, vertical = kernels), the
`glueFam` + `∃PO`-pool forest, the rank-recursion discharging the
`e_ex` residual, the termination measure, and — the key move — the
**loose-`PO` default** that dissolves the rectangle problem and AVOIDS
mutual chain stabilization (declare only composition-FORCED edges
tight, auto-rectangle-constant; everything else loose `PO`, sound
because `PO` fires no obligation in the fragment and the certificate
need only unfold to SOME model). It maps every need to a certified
round, lists the 5 remaining rounds (descending block mirror →
requirement types → the loose-PO frame instance → the recursion → K(C₀)
counting), and flags the `e_ex` coverage argument as the designated
risk (the Coverage-Lemma analogue). Read it before resuming.

What separates the current state from end-to-end decidability is ONE
construction: from `Satisfiable C₀` (∀PO-free), assemble an accepted
`FinMT` code within `K(C₀)`. Every ingredient lemma is now certified;
the assembly itself is genuinely large, and parts of it are only
SKETCHED in the two-tier paper, so it needs careful proof engineering,
not a rushed transcription (the round-19/20 lesson). Recorded design
(from the 2026-07-23 analysis; items 1 and 3 revised after round E2a's
design work):
  1. **Chain construction** — LAID by E2a (`buildChain` +
     `segment_select` + the D2b/c toolkit). What remains of this item
     is only instantiating the productive predicate `S` from the
     actual vertical demand structure of a type.
  2. **The finite part**: requirement-typed unraveling — certificate
     types are the REQUIRED formulas (root `C₀`, ∧/∨ decomposition,
     ∀-firing along declared edges), not full model types; model
     elements guide ∨-choices and guarantee clash-freeness. Horizontal
     (`PO`/`DR`) demand steps strictly decrease formula size (nothing
     propagates across `PO` — the wp49 vocabulary closure; `∀DR` flips
     once to `∀PPI` and then feeds only vertical structure), so the
     horizontal unraveling terminates; vertical demand paths either
     terminate (finite external ladders) or pigeonhole into
     segment-kernels. Requirement-typing is essential TWICE: for the
     `K(C₀)` bound, and for the pool's tag-inequality (a full-`mty`
     library block for `D` could demand `∃PO.D` itself; a
     requirement-typed library only demands strict subformulas of `D`,
     so the pool closes without self-reference).
  3. **Declared values and defaults** (REVISED AGAIN after E3b — the
     mixed frame argument is now CERTIFIED): the block's declaration
     discipline is TWO-SORTED. TIGHT values (model-backed, read off at
     representatives) live on a skeleton that must be transitively
     closed in `PP` and downward closed in `DR` — both closures are
     model-forced through singleton composition cells, hence
     automatically rectangle-constant; LOOSE `PO` is declared
     everywhere else with NO model backing needed. Frame closure =
     `ordered_disjoint_frame` (E3b, propext-only); Hintikka inertness
     of loose edges = `mty_no_all_po` + never routing a demand through
     them. What REMAINS of this item: define the tight skeleton for a
     concrete multi-kernel block (kernel-witness rows + in-cluster
     read-offs + forced closure), prove its two closure laws from the
     model, and prove rectangle-constancy for the tight cross-kernel
     values (transitivity-forced, e.g. a kernel ascending from a
     `PP`-witness of another kernel). The old "rectangle problem for
     DR-branch kernels" is DISSOLVED: their cross value is loose `PO`.
     The cross-kernel witness circularity (a witness of one kernel
     needing a declared value to ANOTHER kernel's segment) likewise
     collapses to: tight where forced (constant for free), loose `PO`
     otherwise. The SINGLE-kernel selection order was settled by E2b.
     Cross-BLOCK edges stay
     uniformly `PO` (E0/E1, unchanged). Also recorded: `∃PP` demands
     never need chain-internal fulfilment — off-chain `PP`-witnesses
     via `pp_witness_all_below` always serve (the paper's V6); the
     chain-internal `k_ex` branch is needed only for `r = eq`
     (`seg_ex_eq`) and opportunistic reuse.
  4. **D2d**: the `K(C₀)` counting (certificate dimensions bounded by
     computable functions of `|cl C₀|`) + a `FinMT` enumerator with a
     membership-completeness lemma, instantiating `codes` in
     `decidableSat_of_codes` — then `Decidable (Satisfiable C₀)` for
     ∀PO-free `C₀`, the project's first end-to-end kernel-checked
     decidability theorem.
  5. **The descending mirror** — LAID by E2a′ (the full dual toolkit:
     `dstabRank`/`dexternal_stabilizes`, forward-forcing/backward-
     absorption duals, `dseg_*`, descending witness selection,
     `dbuildChain`, `dsegment_select`).

## The first two cold reviews of the Lean (14th and 15th)

- **14th review (adequacy).** The first cold review of the Lean asked: do
  the statements *mean* $\mathcal{ALCI}_{\mathrm{RCC5}}$, and are they
  non-vacuous? Verdict: the soundness pipeline's adequacy is **confirmed**
  — no polarity error in `sat`, no missing constructor, correct
  composition/converse tables, correct strong-EQ frame. The gaps found
  were formalization-level on the completeness interface (F1 higher-order
  fields; F2 carrier fixed to `Occ`; F3 unbounded obligation; F4 diagonal
  over-check) — none a soundness defect, none a second conjecture beyond
  F6/W2′. It also contributed a machine-verified path-automaton lemma.
- **15th review (the 26–28 fixes).** A cold review of the R26–R28 "fixes"
  returned *gap, repairable*: it correctly caught that R26 was
  oracle-inhabitable and R28's non-vacuity witness degenerate. Both
  witnesses were reproduced locally. F2 (R27) was confirmed genuinely
  closed. The corrections drove R29–R30.

The pattern across both: the kernel confirmed there is no *soundness*
defect, and the cold reviews found real *interface* gaps — which R27–R30
then closed, leaving the reduction honest and pinned to exactly the premise that was missing.

## What these rounds amount to

*(Rewritten on 26 December 2026.)* Rounds 19–30 kernel-check the soundness of finite certificates for the
full logic, the faithfulness of the abstraction, and a conditional: a computable, complete list of candidate certificates would give a decision
procedure. The project spent the summer on that premise. It is now known that no such list exists. For this
checker the reason is simple: what it accepts describes a finite model, and some satisfiable concepts have none (`FiniteCertificates.lean`). For every other sound and checkable
format the reason is that the logic is undecidable. The theorems are correct as stated; the conditional has no use for the full logic. For the fragment without `∀PO` the corresponding premise holds, and the next section records how it was proved. Rounds 26–28
were the subject of the 15th review; rounds 29 and 30, which answer it, have had no review of their own.

*The section above is about the **full** logic. The section below records
a genuine theorem-level result on a **fragment** — the ∀PO-free fragment
is now certified decidable — which is not affected by the undecidability of the full logic.*

## THE ∀PO-FREE FRAGMENT IS DECIDABLE (E4–E6, 2026-08-02 … 08-06)

`formal/POFreeLift.lean` (Lean 4 core, no mathlib; ~13,600 lines, **0
sorries**, axioms `propext` / `Classical.choice` / `Quot.sound`) now
certifies **`Decidable (Satisfiable C₀)`** for the ∀PO-free fragment
across three of its four quadrants, with the fourth's decision pipeline
proven end-to-end on a witness. These are the project's first
machine-checked decidability theorems, and they are genuine **computable**
`def`s — the decision is a finite search `codes.any (mtAcceptB …)`;
`Classical.choice` appears only in the *erased* correctness proofs, so
these are real decision procedures, not vacuous `Classical.dec`.

### The four quadrants

| Quadrant | Existentials | Theorem | Scope |
|---|---|---|---|
| Horizontal | `∃DR/PO/EQ` | `decidableSat_hfrag` | **general** |
| Ascending vertical | `∃PP` | `decidableSat_vtower` / `…G` / `…RR` | **general** |
| Descending vertical | `∃PPI` | `decidableSat_vtowerRRI` | **general** |
| Mixing | `∃PO` + `∃PP` | `decidableSat_Cmix` | first witness; pipeline proven |

Each general theorem takes a decidable fragment-membership hypothesis
(`hfragB` / `pofreeB`, both `by decide`) and produces a computable
`Decidable`. Each fragment is non-vacuously witnessed by a concept proven
`Satisfiable` via a real model (`Cvert`, `Ccar`, `Calt`, `Clin`, `Cdesc`,
`Cmix`), most with `[propext, Quot.sound]` only (no choice).

### The keystone: constructive uniformization (W2′ is a *theorem* here)

The vertical fragments' termination rests on a result that dissolves the
project's standing "uniformization" worry (W2′) **for the ∀PO-free
vertical case**: `rr_covers`. The observation is that the kernel
certificate `vkernel1G_ok` serves each `∃PP.D` demand from *whatever phase
carries `D`*, so one does not need co-carrying at a point — one needs the
recurrent *period* to carry every demand-arg at *some* phase. And that is
**constructible** by round-robin serving (cycle through the guarded
demands; a `(type, cycle-phase)` pigeonhole gives a period covering a
whole cycle). So `rr_covers` is a kernel-checked theorem, not the open
oracle. It handles genuinely non-co-carrying concepts (`∃PP.A₀ ⊓ ∃PP.¬A₀`)
that no single-demand certificate could.

### The pipeline (shared across all quadrants)

`MultiTier`/`MultiTierOk` (a Hintikka certificate: externals + kernels
with an RCC5 frame + one-step demand fulfilment) → `FinMT` (its Gödel
code) → `mtOkB`/`mtAcceptB` (a total Boolean checker, `mtAcceptB_sound`
generic over `nE`/`nK`) → `codes…` (a fixed finite enumeration bounded by
`K(C₀)`) → `decidableSat_of_codes`. The horizontal fragment uses
model-type-depth truncation (`mtk`); the vertical fragments use the
round-robin chain + a period-bounded kernel (`mty_segment_bounded`).

### The mixing quadrant, in detail

The fourth quadrant combines the two machineries in ONE certificate.
`mixCert_ok` is the first `MultiTierOk` with **both** non-trivial
externals (a root and a `PO`-node) **and** a kernel (a `∃PP`-tower): the
`∃PO` demand is served by the direct external, the `∃PP` by the kernel,
and — the crux — every `PO`-edge cross-obligation is *vacuous* by
`mty_no_all_po` (this is exactly *why* `∀PO`-freeness makes the merge
tractable). `mix_cert_satisfiable` closes it to `Satisfiable Cmix`, with
`mty_segment_bounded` supplying the tower recurrence so no homogeneity
bisimulation is needed. `mixTower_accepted` encodes it (`Bool ↔ Fin 2`
bijection by `decide`), and `decidableSat_Cmix` runs the full
`decidableSat_of_codes` pipeline — proving the decision machinery works
with mixed externals and kernels. The **general** mixing decidability
(arbitrary-shape `POFree` concepts) is the one remaining formalization: an
`mtk`-with-kernels extraction that interleaves the horizontal modal-depth
bound with the vertical pigeonhole bound (design `ASSEMBLY_DESIGN.md`
§25.6 resolves the interleaving via a combined measure — finite,
computable, **not F6**).

### Why this does NOT close the full logic

The full logic's F6 is forced by `∀PO` — the composition
`comp(_, PO)` is what lets a concept pin an unbounded rigid horizontal
crowd. The fragment **removes `∀PO`**, and the vertical uniformization
(`rr_covers`) is constructive *precisely because* `∀PO` is absent (all the
cross-relations that would need coordinating are `PO`, which is never
forced and never propagates a `∀`). So the fragment result is honest and
self-contained, and it says nothing about the full logic. (As written in August 2026. The full logic has since been shown undecidable, and `∀PO` is indeed what the proof uses.)

### Honest labels

- **Horizontal / ascending vertical / descending vertical**: certified
  **general** decidability, non-vacuously witnessed. Kernel-checked.
- **Mixing**: certificate machinery + encoding + a complete decision
  certified on the concrete witness `Cmix`; the general extraction is a
  scoped (not open) formalization.
- **Full logic `ALCI_RCC5`**: decidability **open** (F6) at that time; undecidable, as is now known.

These fragment theorems are **unreviewed**; the project ledger's
presumption (a future cold review finds something) applies to them in
full. The design and per-step provenance live in `ASSEMBLY_DESIGN.md`
§§17–25.

*(As written 2026-08-06. Superseded: the fragment was certified by the cone
scheme on 2026-08-29 and has been reviewed five times; see the box at the
top.)*

## `PosetBridge.lean` (2026-11-11) — two-variable logic over partial orders, inside the logic

*Unreviewed. Note: `papers/poset_bridge/README.md`.*

The first file in `formal/` that **imports** the certified artifact instead of
copying its definitions, so that its theorems are about the same `Concept`,
`sat`, `RCC5Interp` and `Satisfiable` as `decidableSat_cone`. Two-step build
(Lean 4.33.1):

```
cd formal
L="elan run leanprover/lean4:v4.33.1 lean"
$L -o POFreeLift.olean POFreeLift.lean       # ~1 min; *.olean is git-ignored
LEAN_PATH=. $L PosetBridge.lean              # ~2 s
```

General satisfiability on the two-variable side was open (`ERRATA.md`, E1) until a
preprint of 16 December 2026 announced a decision procedure
([arXiv 2612.26503](https://arxiv.org/abs/2612.26503), not checked by us; E10). These
theorems show that the full logic contains that problem; by themselves they decide nothing. The undecidability of the full logic does not answer it, since the proof
tells overlap and disjointness apart, which L∥ cannot do.

1,354 lines, exit 0, 0 errors / 0 warnings / 0 sorries, no `axiom`, no
`native_decide`.

| declaration | statement | axioms |
|---|---|---|
| `poset_bridge` | `PSatisfiable c ↔ Satisfiable (emb c)` — the tense logic of strict partial orders with incomparability, embedded by `∃∥ ↦ ∃PO ⊔ ∃DR`, `∀∥ ↦ ∀PO ⊓ ∀DR` | propext, Classical.choice, Quot.sound |
| `poset_bridge_fin` | the same for finite models | same |
| `patsys_to_rcc5` | a two-variable pattern system over a strict partial order is satisfiable iff its concept is | same |
| `decidablePSat_of_full`, `decidablePatSat_of_full` | a decision procedure for the full logic decides the poset logic | same |
| `decidablePSat_noAllInc` | the certified `∀PO`-free procedure decides the `∀∥`-free poset logic | same |
| `walk_inj` | consecutive members incomparable, members two and three apart comparable ⟹ the sequence is injective | propext, Quot.sound |
| `spiral_sat`, `spiral_infinite` | the spiral (axiom: Szwast & Tendera 2019; name: Marzec & Tendera): satisfiable, every model infinite | propext, Classical.choice, Quot.sound |
| `spiralConcept_sat`, `spiralConcept_infinite`, `spiralConcept_noExVert` | the same in ALCI_RCC5, with no `∃PP` and no `∃PPI` | same / none for the last |
| `k2_sat`, `k2_witnesses_nested` | `K2` is satisfiable; its two witnesses are never `PO` or `DR` | same / none |
| `ccyc_unsat`, `ccycErased_sat` | `C_cyc` (three proper superparts forced into a cycle) is unsatisfiable, and satisfiable once its `∀PO` conjuncts are erased | same |

How the two directions go. *Up*: a strict partial order is an `ODStruct` with
empty disjointness (`odOf`), so `odNet_frame` gives the RCC5 frame and every
incomparable pair reads `PO` (`truth_up`). *Down*: on the domain of any RCC5
model, `PP` is a strict partial order (`spoOf` — irreflexive by reflexive-EQ,
transitive by `comp pp pp = [pp]`) whose incomparable pairs are exactly the
`PO`-or-`DR` pairs (`inc_of_po_or_dr`, `po_or_dr_of_inc`), and truth transfers
(`truth_down`). Both are one-directional truth lemmas; NNF makes that enough.

What is **not** formalized: Scott normal form and the expansion over 1-types
(the step from an arbitrary two-variable sentence to a `PatSys`), and the
published decidability theorems that the note imports through the bridge.
