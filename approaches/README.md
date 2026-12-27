# Approaches — organized by technique

This directory indexes the project's work **by approach/technique** (not by
round or date). The full narrative lives in one place — the
[overview paper](../papers/overview_arxiv.pdf) — and these folders are just
signposts into it.

Each folder holds a short **`Overview.md`**: a summary plus links to that
route's manuscripts, probes, and the relevant section of the paper. Nothing
is duplicated or moved — the hubs **link** to canonical locations
(`../papers/`, `../src/`, `../formal/`, `../verification/python/`), so the
paper stays the single source of the narrative and the build, imports, and
WP ledger stay intact.

The question itself was settled on 26 December 2026: the full logic is **undecidable**. That proof belongs to none of the routes
below, all of which were looking for a decision procedure. It has its own folder,
[`../papers/undecidability/`](../papers/undecidability/README.md), and an explainer,
[`../papers/why_full_logic_undecidable.pdf`](../papers/why_full_logic_undecidable.pdf). Two of the routes ended with decided
fragments (2 and 8); for the full logic none of them could have succeeded.

Approaches, in rough order tried:

1. [**`Tableaux/`**](Tableaux/Overview.md) — naive tableau + blocking
   (triangle/quadruple types, profile/anywhere blocking); the cover-tree
   tableau.
2. [**`FiniteModel_TwoTier/`**](FiniteModel_TwoTier/Overview.md) —
   finite-bound / enumerate-and-check; the two-tier quotient; the
   **∀PO-free decidable fragment** (a genuine win).
3. [**`SplitForest/`**](SplitForest/Overview.md) — the split-forest normal
   form (Theorem A), the sound semantic foundation consumed by every route
   before the cone scheme, which builds its shape instead.
4. [**`NoAutomataCertificate/`**](NoAutomataCertificate/Overview.md) — the
   rounds-2–10 hand certificate that converged onto an automaton.
5. [**`Automata_Parity/`**](Automata_Parity/Overview.md) — the two-way
   parity tree-automaton route that "consumed" the split forests
   (Theorems A/B/C).
6. [**`Lean_F6/`**](Lean_F6/Overview.md) — the Lean formalization line:
   finite certificates for the full logic, proved sound; a complete format cannot
   exist, as is now known (see also [`../LEAN.md`](../LEAN.md)).
7. [**`RegularCovers/`**](RegularCovers/Overview.md) — the regular-cover
   pivot; the certified RCC5 normal form; the same ∀PO-free result.
8. [**`ConeScheme/`**](ConeScheme/Overview.md) — the route that
   **certified** the ∀PO-free fragment: a finite control graph, a monotone
   elimination, and a fresh-occurrence unfolding (2026-08-28/29). Written up
   on its own in [`../papers/pofree_fragment_arxiv.pdf`](../papers/pofree_fragment_arxiv.pdf).

Full state before this reorganization is preserved in the git tag
`pre-restructure-2026-07-16` and (locally) in `_backup_2026-07-16/`.
