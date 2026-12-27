# Why the ∀PO-Free Fragment Is Decidable — A Guide for the Tableau-Minded

> **📄 The full explainer is the typeset PDF:
> [`why_po_free_decidable.pdf`](why_po_free_decidable.pdf)** (20 pp) ·
> [LaTeX source](why_po_free_decidable.tex). The certified result itself is
> written up as a focused paper:
> [`pofree_fragment_arxiv.pdf`](pofree_fragment_arxiv.pdf).
>
> To keep the project's prose in **one** place (the no-redundancy principle),
> this Markdown file is a high-level pointer, not a second copy. Everything
> below is orientation only; the arguments, the composition-table facts, the
> two proof routes, and the per-claim status table live in the PDF.

## What it is

A companion to the ALCI_RCC5 decidability project, pitched one level more
technical than the non-technical
[`WHY_ITS_HARD.md`](../WHY_ITS_HARD.md): written for a
reader who knows description logics, tableaux, and blocking, but not automata
theory or model theory. It does not walk you through the proofs — it puts
enough intuition, and enough hard checkable facts, in front of you that you
can honestly say "yes, I believe that."

## The gist

Concept satisfiability in ALCI_RCC5 is undecidable (December 2026; explained in
[`why_full_logic_undecidable.pdf`](why_full_logic_undecidable.pdf)). Remove one
constructor, the universal restriction `∀PO.D`, and it becomes decidable.

Models are complete graphs with a composition law, and they may have to be
infinite, so a decision procedure needs a finite certificate for a possibly
infinite model. The composition table transports DR, PP and PPI deterministically
along the part-of order (four singleton cells), so universal obligations over
them can be tracked in a finite vocabulary. No single composition forces PO
(several constraints together can), and wherever the table leaves a choice, PO is
one of the options. So one can always let two regions overlap, **unless a
formula objects to overlap, and only `∀PO` can**. With `∀PO` one can say "nested
or disjoint", which gives a region an exact position on a chain, and positions can
count.

The explainer goes through two arguments in prose, the two-tier quotient
(chain-and-phase) and the ordered-disjoint normal form, and describes the third
route, the one that is checked in Lean.

## Current status (2026-12-26)

**Certified decidable across all four quadrants**, including the mixing one
(∃PO + ∃PP) that was open when this note was first written. Three capstones in
Lean 4 ([`formal/POFreeLift.lean`](../formal/POFreeLift.lean), 46,032 lines,
**zero sorries**, axioms `propext`/`Classical.choice`/`Quot.sound`), with
fragment membership the **only** hypothesis in each:

- `decidableFSat` — **raw** input, with negation;
- `decidableSat_cone` — NNF concepts;
- `decidableSetSat` — under **concrete set** semantics.

Two things the earlier status listed as gaps are closed. Input no longer has to
be pre-normalized (`nnfP_correct` proves the translation preserves meaning in
both polarities) — and the polarity flag exposed that the fragment condition on
*raw* input is **no ∀PO positively and no ∃PO negatively**, since an ∃PO under a
negation *becomes* a ∀PO. And satisfiability over the abstract composition-table
semantics is proved **equivalent** to satisfiability over families of non-empty
sets (`satisfiable_iff_set`), with no fragment hypothesis, so that equivalence
covers the whole logic.

This was reached by a **third** route, distinct from the two this note argues:
a finite control graph of signatures, a monotone elimination to a greatest fixed
point, and a fresh-occurrence unfolding in which no node is ever reused — a
split forest, built directly rather than extracted from a model. It does
not use the `K(C₀)` bound, so the two arguments here remain independent — and
remain *unformalized*. The earlier per-quadrant route (`rr_covers`,
`decidableSat_hfrag` and friends) is still in the artifact and still true, but it
is **not** what certifies the theorem; its general mixed extraction was never
completed, and cold attack refuted the architecture it needed.

**Three independent cold reviews** (2026-08-29) attacked the trusted base, the
completeness direction and the soundness direction. None found a counterexample
or a defect in the fragment result, a fourth, source-level review
(2026-09-09) found no defect in the Lean, and a fifth (Astra 6, 2026-10-07)
found no gap. The one remaining caveat is
complexity, not correctness: the procedure is **decidable but not runnable** —
the signature space is doubly exponential.

**The conjecture (2003).** Wessel's report of 2003 (report7, §4.4.1) conjectures that
the concepts without `PO` are in PSpace. The idea was that `PO` is then always
available as a "wild card" for a pair of regions, and this is what the proof
uses. The theorem confirms the decidability, and allows `∃PO` as well. The PSpace
bound is still open.

**Prior art, credited (2026-09-14).** Lutz & Wolter (2006) already prove that
every RCC5 structure is representable by regions (Theorem 23) — so the certified
abstract-versus-sets equivalence is a machine-checked special case — and that
the logic coincides with its substructure logic over regular closed regions of
ℝⁿ (Theorem 24), so the fragment result holds verbatim there too.

**Extension (2026-10-08).** An external review by Astra 6 proved — and the
artifact now certifies (`erase_equisat`, `decidableSat_dfrag`, §299) — that
the boundary moves past `∀PO`-freeness itself: concepts *containing* `∀PO`
are also decided, provided `∃PP`, `∃PO` and `∀DR` are absent, by erasing each
`∀PO.D` to `⊤` and running the certified procedure. Inside that fragment the
`∀PO` restrictions are provably vacuous (the witness forest has *no* PO pair
at all); each exclusion is necessary for the erasure argument (`wp136`). In a
second slice, decided by import (below), `∀PO` is not vacuous.

**Just outside the fragment (2026-11-11; unreviewed).** One further session
left the certified results untouched and changed what is known next to them.
The concepts that use `∃DR` only inside `∃PO.C ⊔ ∃DR.C` and `∀PO` only inside
`∀PO.C ⊓ ∀DR.C` have the same satisfiability problem as two-variable logic
over strict partial orders with unary predicates (`poset_bridge`,
`patsys_to_rcc5` in [`formal/PosetBridge.lean`](../formal/PosetBridge.lean);
one textbook normal-form step is not formalized). General satisfiability of
that logic was open until a preprint of 16 December 2026 announced that it is
decidable ([arXiv 2612.26503](https://arxiv.org/abs/2612.26503), not checked by us).
The undecidability of the full logic does not settle it. Through that bridge two slices
containing `∀PO` are decided by published theorems, not by this project and
not in Lean, and in one of them a `∀PO` conjunct can change the answer. (So
it can in the oldest decided slice of all: ALCI_RCC3 of the 2003 report, read
inside RCC5 with `PO`, `PP`, `PPI` glued together; `wp140`.) A
Lean-checked concept with no `∃PP` and no `∃PPI` has only infinite models. The
cover-tree tableau is incomplete (it answers UNSAT on a satisfiable concept
that contains `∀PO`), and a cited theorem on two-variable logic had been
withdrawn. See [`ERRATA.md`](../ERRATA.md) and
[`poset_bridge/README.md`](poset_bridge/README.md).

The full logic is **undecidable** (26 December 2026;
[`undecidability/`](undecidability/README.md), checked in Lean, reviewed by a
second AI system, not yet by a human expert). The encoding uses `∀PO` and lies
outside this fragment and outside the erasure fragment
([`formal/FragmentCheck.lean`](../formal/FragmentCheck.lean)).

The precise, per-claim breakdown (Lean-certified vs. machine-checked vs. argued)
is the PDF's "What is certified…" section; the step-by-step provenance is
[`ASSEMBLY_DESIGN.md`](../outdated/ASSEMBLY_DESIGN.md) §§267–298.

## What the PDF covers

1. The claim, and the setting — why complete-graph models block naive tableaux
2. The certificate architecture — finite blueprints for infinite models
3. The algebraic heart — four forced composition cells, and the PO that no
   single cell forces
4. **Route 1** — the two-tier quotient (chain-and-phase), and exactly where
   PO breaks it
5. **Route 2** — the ordered-disjoint normal form (structural), and why its
   tableau terminates
6. The boundary: why `∀PO` and not another constructor, what happens with it,
   and what is known in between
7. The proof ledger, the per-claim status table, and a one-paragraph summary

---

*Companions:* [`why_full_logic_undecidable.pdf`](why_full_logic_undecidable.pdf)
(why the full logic is undecidable) · [`WHY_ITS_HARD.md`](../WHY_ITS_HARD.md) (the
whole story, non-technical) ·
[`two_tier_quotient_ALCIRCC5.tex`](two_tier_quotient_ALCIRCC5.tex) (Route 1 in
full) · [`overview_arxiv.pdf`](overview_arxiv.pdf) (the overview paper) ·
[`ERRATA.md`](../ERRATA.md) (corrections) ·
[`poset_bridge/README.md`](poset_bridge/README.md) (what lies just outside the
fragment). Where
this pointer and the formal artifacts disagree, the formal artifacts win.
