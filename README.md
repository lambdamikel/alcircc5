# ALCI_RCC5 is undecidable — an AI-assisted answer to a 25-year-old question

Is concept satisfiability in **ALCI_RCC5** decidable? This is the description logic *ALCI* with the RCC5 spatial relations as roles, under
abstract composition-table semantics. Michael Wessel asked the question in 2002/2003 ([report7.pdf](papers/report7.pdf), with
[report4](papers/report4.pdf)–[report6](papers/report6.pdf) before it); the idea of using the spatial relations as modalities is Cohn's, from 1993. This repository contains the answer and the record of how it was found,
by AI assistants working under human direction.

> ## The answer (26 December 2026): no
>
> Concept satisfiability in ALCI_RCC5 is **undecidable**, in general and in finite models. If one constructor is dropped, the universal restriction
> `∀PO` over partial overlap, it is **decidable**.
>
> | | Paper | Explained | Lean |
> |---|---|---|---|
> | **Undecidability** of the full logic | [7 pages](papers/undecidability/undecidability.pdf) · [folder](papers/undecidability/README.md) | [with a ruler, 8 pages](papers/why_full_logic_undecidable.pdf) | [`Undecidable.lean`](formal/Undecidable.lean) |
> | **Decidability** without `∀PO` | [24 pages](papers/pofree_fragment_arxiv.pdf) | [20 pages](papers/why_po_free_decidable.pdf) | [`POFreeLift.lean`](formal/POFreeLift.lean) |
> | **The whole story** | [overview, 77 pages](papers/overview_arxiv.pdf) | [in plain language](WHY_ITS_HARD.md) · [slides](papers/talk_ALCIRCC5.pdf) | [`LEAN.md`](LEAN.md) |
>
> Both results are checked in Lean 4 and were reviewed by other AI systems and sessions, which found no gap in the proofs. **No human expert has reviewed them yet.**
> Such a review is what this project needs most.

<p align="center">
  <img src="papers/report7_figure10_grid.png" width="760" alt="An RCC8 network isomorphic to a 3x3 grid (Wessel 2002/2003, report7 Figure 10)">
</p>

<p align="center"><em>Wessel's 2002/2003 construction of an RCC8 network isomorphic to an n×n grid (<a href="papers/report7.pdf">report7</a>, Fig. 10) — found by a Lisp enumerator program and rendered with CLIM (MCL), not drawn by hand. Such grid models <strong>exist</strong>, but no concept is known that <strong>forces</strong> one. For nearly 25 years this gap (the "coincidence obstruction") stood between the logic and an undecidability proof, because all reductions we know of in this area encode a grid or a product of several dimensions. The proof of December 2026 does not close the gap. It encodes the run of a counter machine, which is a path and needs no grid.</em></p>

> **Disclaimer.** The papers and code here were produced by AI assistants
> (Claude Opus 4.6/4.7/4.8, Claude Fable 5, Claude Opus 5, for the
> 2026-11-11 work Claude Fable 5.2, and for the undecidability proof Claude Opus 5.6 / Anthropic;
> GPT-5.4, GPT-5.4 Pro, GPT-5.5, GPT-5.6 Pro, GPT-5.6 Sol, Astra 6 and Astra 6.3 / OpenAI),
> prompted and directed by Michael Wessel. They have **not** been peer-reviewed or verified by
> human domain experts, and are offered as a **discussion piece**. Checked in
> Lean: the two reductions behind the undecidability of the full logic, the
> decision procedure for the **∀PO-free fragment**, the RCC5 normal form, the
> soundness pipeline, and the abstraction's faithfulness.

## Read this first

- **Why it is undecidable, explained:** [`why_full_logic_undecidable.pdf`](papers/why_full_logic_undecidable.pdf)
  ([TeX](papers/why_full_logic_undecidable.tex)). For readers who know what a description logic is. A chain of regions serves as a ruler, a
  counter is a position on it, and one overlap moves the position by exactly one. With two pictures, a small program to try it, and answers to
  the obvious objections.
- **The proof itself:** [`undecidability.pdf`](papers/undecidability/undecidability.pdf). Everything around it, that is Lean files, checks, the review, and a
  companion manuscript on two-variable logic, is in [`papers/undecidability/`](papers/undecidability/README.md).
- **The overview paper:** [`overview_arxiv.pdf`](papers/overview_arxiv.pdf) ([TeX](papers/overview_arxiv.tex)). The history (Cohn 1993, Wessel
  2002/2003, Lutz & Wolter 2006); the reductions that fail and the one that works (Section 6), with an account of why it was missed for so long and
  what is new about the technique; all approaches to a decision procedure and where they broke; the decidable fragment; the reasoners; and what
  the project teaches about working with AI systems.
- **The decidable fragment:** the paper [`pofree_fragment_arxiv.pdf`](papers/pofree_fragment_arxiv.pdf) ([TeX](papers/pofree_fragment_arxiv.tex)) with the
  normal form, the cone scheme, the split-forest shape of the models it builds, and the formalization; and the explainer
  [`why_po_free_decidable.pdf`](papers/why_po_free_decidable.pdf) ([pointer page](papers/WHY_PO_FREE_IS_DECIDABLE.md)) for readers who know tableaux and
  blocking.
- **In plain language:** [`WHY_ITS_HARD.md`](WHY_ITS_HARD.md) ([PDF](papers/why_its_hard.pdf)). What the question is, why it was hard, and what the answer means.
- **Slides:** [`talk_ALCIRCC5.pdf`](papers/talk_ALCIRCC5.pdf) ([TeX](papers/talk_ALCIRCC5.tex)), about 45 minutes.

The full dated record is in [CONVERSATION.md](CONVERSATION.md), the Lean history in [LEAN.md](LEAN.md), the earlier status entries in
[STATUS_HISTORY.md](STATUS_HISTORY.md), corrections in [ERRATA.md](ERRATA.md), and superseded threads in [OUTDATED.md](OUTDATED.md). Older papers and
archived reviews in this repository are left as they were written; where they call the full logic open, they are out of date.

## Status

### 2026-12-26 — The full logic is undecidable

*Claude Opus 5.6, at Michael's request; reviewed the same day by Astra 6.3. No human expert has reviewed it.
Everything is in [`papers/undecidability/`](papers/undecidability/README.md).*

- **The result.** For every two-counter machine there is a concept that is satisfiable iff the machine runs forever, and one that has a
  finite model iff it halts (`enc_general`, `enc_finite` in [`formal/Undecidable.lean`](formal/Undecidable.lean)). So satisfiability is
  Π⁰₁-complete and finite satisfiability is Σ⁰₁-complete. That halting is undecidable is cited, not checked in Lean.
- **How.** A counter is the position of a region along a chain, fixed by "nested or disjoint, never overlapping" — the bare `∀PO` on which
  the decidability attempts had been stuck. One overlap between consecutive configurations moves the positions on two chains by exactly the required amount.
- **Earlier work.** Nicoletta Gabrielli's thesis (Verona, 2009, Theorem 4.11) already states that ALCI_RCC5 and ALCI_RCC8 are undecidable. For RCC5 we have
  not found in its proof an argument for the step from the model of all regular closed sets to arbitrary models. Details are in Section 6 of the paper; corrections are welcome.
- **ALCI_RCC8 was already known to be undecidable** (Lutz & Wolter 2006, Corollary 6). This repository said the opposite: [`ERRATA.md`](ERRATA.md), E6.
- **What it means for the earlier work here.** The certified decidable fragments stand; the encoding lies outside both
  ([`formal/FragmentCheck.lean`](formal/FragmentCheck.lean)). The conditional reduction for the full logic (`decidableSat_of_finScheme`) is still a
  theorem, but no computable list of candidates can satisfy its premise, so the route through F6 to a decision procedure is closed.
- **Two-variable logic.** Over strict partial orders with a disjointness relation inherited by smaller elements it is undecidable, in general and in the finite
  (`FO2Rank.general`, `FO2Rank.finite`, by Astra 6.3). Over a partial order **alone** general satisfiability is still open, and so is the fragment L∥ ([`papers/poset_bridge/`](papers/poset_bridge/README.md)).

The dated entries before this one, from March to November 2026, are in [`STATUS_HISTORY.md`](STATUS_HISTORY.md).

## Complexity landscape

RCC*k* relation sets coarsen as *k* decreases; RCC1–3 are decidable
(Wessel), RCC5 and RCC8 are undecidable.

| Logic | Base relations | Concept satisfiability |
|---|---|---|
| ALCI (no RCC) | arbitrary roles | PSpace-complete (no TBox); ExpTime-complete with TBoxes |
| ALCI_RCC1 | {SR} | decidable; NP-complete (≡ S5) |
| ALCI_RCC2 | {DR, O} | decidable; NP-hard, in PSpace |
| ALCI_RCC3 | {DR, ONE, EQ} | decidable; NP-hard. Read with ONE = PO ∪ PP ∪ PPI it is a decided slice of ALCI_RCC5 (`wp140`), the oldest, and one in which `∀PO` matters |
| ALCI_RCC5, ∀PO-free | RCC5 without ∀PO | **decidable** (this project; Lean-certified) |
| ALCI_RCC5, fragment 𝒟 | no ∃PP/∃PO/∀DR; ∀PO allowed | **decidable** (Lean-certified) |
| ALCI_RCC5, L∥ with vertical witnesses only | see [`papers/poset_bridge/`](papers/poset_bridge/README.md) | decidable, in 2-NExpTime (by import through the poset bridge; unreviewed) |
| ALCI_RCC5, L∥, finite satisfiability | as above | decidable, in 2-NExpTime (by import; unreviewed) |
| ALCI_RCC5, L∥ | as above | **open** — the same problem as two-variable logic over strict partial orders with unary predicates |
| ALCI_RCC5 (full) | {DR, PO, EQ, PP, PPI} | **undecidable**, also in finite models ([`papers/undecidability/`](papers/undecidability/README.md), December 2026; Lean-checked reductions) |
| ALCI_RCC8 | eight RCC8 relations | **undecidable** (Lutz & Wolter 2006, Corollary 6); also in finite models |

The uncertified routes rely on the **patchwork property** of RCC5/RCC8 (Renz &
Nebel 1999): path-consistent atomic networks are globally consistent. The
certified fragment does not.

## The reasoner, and a GIS example spanning 23 years

Alongside the theory, the project ships a working **cover-tree tableau
reasoner** ([`src/cover_tree_tableau.py`](src/cover_tree_tableau.py)) —
agreeing with an independent oracle across a **911-case** suite (99 labelled
cases, 812 comparison runs) with **zero mismatches**. It is incomplete: it
rejects the satisfiable concept `K2`, whose two overlap-witnesses must be nested
(found 2026-11-11; [`ERRATA.md`](ERRATA.md), E2). It has also been shown wrong in the other direction: in April 2026 a review found it accepting twelve unsatisfiable concepts, repaired the same day; since then no wrong SAT answer is known ([`ERRATA.md`](ERRATA.md), E3). Its most
satisfying test spans 23 years: it recomputes, in 2026, the exact GIS
concept taxonomy that a **prototype reasoner** computed in Wessel's 2003
report (report7, end of §3: "actually computed by a working prototype system")
— all **21/21** subsumptions, multiple inheritance and all. Two reasoners,
23 years apart, agreeing edge for edge. Subsumption is tested as
unsatisfiability, the direction in which the tableau is incomplete; the 21
subsumptions count as evidence because the 2003 result agrees, not on the
tableau's authority.

Since 2026-11-11 there is also a **reference reasoner**
([`src/midelora_tableau.py`](src/midelora_tableau.py)): a Python
re-implementation of the complete-graph tableau of Wessel's MiDeLoRa
(dissertation 2008, §6.2.7.2 and §6.4.4), with EQ fixed to identity. It is the
one reasoner here whose UNSAT answers rest on a completeness proof
([`papers/midelora_calculus/`](papers/midelora_calculus/README.md); a paper
proof, unreviewed, typeset with an account of MiDeLoRa itself in the overview
paper, §8.1). It has no blocking and so does not terminate on concepts
all of whose models are infinite; it returns `UNKNOWN` at a node bound instead. Since the logic is
undecidable, no reasoner for it can be sound, complete and terminating.
It accepts `K2`, and agrees with the tableau and the oracle on all 911 suite
concepts (`wp139`).

The 2003 original ([report7](papers/report7.pdf), Figure 6):

<p align="center">
  <img src="papers/report7_figure6_taxonomy.png" width="600" alt="GIS taxonomy, 2003 original (report7 Figure 6)">
</p>

The same taxonomy recomputed in 2026 by the reasoner (the shaded boxes at the ends, such as *Hamburg* and *Alster*, are individuals;
note that *Hamburg* and *Alster* each have **two** parents — the taxonomy is
a DAG, not a tree, which is exactly the multiple-inheritance the reasoner has
to get right):

<p align="center">
  <img src="papers/gis_taxonomy_reasoner_2026.png" width="760" alt="GIS taxonomy recomputed by the cover-tree tableau reasoner, 2026">
</p>

## Approaches, by technique

The routes tried are organized under [`approaches/`](approaches/), each with
a short hub (`Overview.md`) linking to that route's manuscripts, probes, and
the relevant section of the paper (no files are moved — the hubs link to
canonical locations):

- [`Tableaux/`](approaches/Tableaux/Overview.md) — naive tableau + blocking; the cover-tree tableau; the MiDeLoRa reference tableau.
- [`FiniteModel_TwoTier/`](approaches/FiniteModel_TwoTier/Overview.md) — finite-model attempts; the two-tier quotient; the **∀PO-free decidable fragment**.
- [`SplitForest/`](approaches/SplitForest/Overview.md) — the split-forest normal form (the sound semantic foundation).
- [`NoAutomataCertificate/`](approaches/NoAutomataCertificate/Overview.md) — the rounds-2–10 hand certificate.
- [`Automata_Parity/`](approaches/Automata_Parity/Overview.md) — the two-way parity tree-automaton route.
- [`Lean_F6/`](approaches/Lean_F6/Overview.md) — the Lean formalization of finite certificates, and why they cannot be complete.
- [`ConeScheme/`](approaches/ConeScheme/Overview.md) — the cone scheme: the route that certified the ∀PO-free fragment, and its PO-erasure extension.
- [`RegularCovers/`](approaches/RegularCovers/Overview.md) — the regular-cover pivot and the certified RCC5 normal form.

## Build & run

Compile the paper (three passes resolve refs; the bibliography is inline):

```
cd papers
pdflatex overview_arxiv.tex && pdflatex overview_arxiv.tex && pdflatex overview_arxiv.tex
```

Run the reasoners (Python 3, no dependencies):

```
cd src
python3 cover_tree_tableau.py        # cover-tree tableau (built-in tests)
python3 stress_test_cover_tree.py    # cross-validation vs the quasimodel oracle (911 concepts)
python3 gis_taxonomy.py              # reproduces the 2003 GIS taxonomy (21/21)
python3 midelora_tableau.py          # reference reasoner (complete-graph tableau; a few examples)
```

Check the Lean development (Lean 4.33.1, pinned; no mathlib; a bare `lean`
uses elan's default, which has moved on):

```
cd formal
L="elan run leanprover/lean4:v4.33.1 lean"
$L Round19Transport.lean                        # see LEAN.md for all artifacts
$L -o POFreeLift.olean POFreeLift.lean          # the certified fragment, ~1 min
LEAN_PATH=. $L -o PosetBridge.olean PosetBridge.lean   # imports it
LEAN_PATH=. $L -o Undecidable.olean Undecidable.lean   # the undecidability proof; imports both
LEAN_PATH=. $L FragmentCheck.lean               # its concepts lie outside the decided fragments
```

The undecidability proof also exists as one file without imports, which is checked in seconds:
[`papers/undecidability/lean/`](papers/undecidability/README.md).

The verification probes are in
[`verification/python/`](verification/python/) (WP1–WP139; the latest —
wp136 audit of the Astra 6 review, wp137 the poset bridge, wp138 the tableau's
nested-witness flag, wp139 the reference reasoner, wp140 ALCI_RCC3 as a
fragment of ALCI_RCC5).

## Repository map

- [`papers/`](papers/) — LaTeX sources and PDFs: `undecidability/`, `overview_arxiv.*`, `pofree_fragment_arxiv.*`
  and the explainers listed at the top;
  other papers are per-approach manuscripts (linked from the hubs).
  `papers/poset_bridge/` and `papers/midelora_calculus/` are the notes of
  2026-11-11, and `papers/fable-5.2/` that session's handoff record.
- [`src/`](src/) — the reasoners (cover-tree tableau, quasimodel oracle,
  the MiDeLoRa-style reference reasoner, model verifier).
- [`formal/`](formal/) — the Lean 4 development (`Undecidable.lean`, the undecidability proof; `POFreeLift.lean`, the
  certified fragment; `FragmentCheck.lean`; `PosetBridge.lean`;
  `Round19Transport.lean`, `RCC5NormalForm.lean`, `ForcingReduction.lean`,
  `SemiDecidability.lean`); history in [LEAN.md](LEAN.md).
- [ERRATA.md](ERRATA.md) — corrections to statements this repository has
  published.
- [`verification/python/`](verification/python/) — the WP probe ledger.
- [`approaches/`](approaches/) — per-technique hubs.
- [STATUS_HISTORY.md](STATUS_HISTORY.md) — the README's status entries from March to November 2026.
- [CONVERSATION.md](CONVERSATION.md) — the dated audit trail (who contributed
  what). Contemporaneous through 2026-08-06; Part 52 is a short, labelled
  reconstruction of the three weeks after that, for which
  [ASSEMBLY_DESIGN.md](ASSEMBLY_DESIGN.md) is the contemporaneous record;
  [CERTIFIED_INVENTORY.md](CERTIFIED_INVENTORY.md) indexes the Lean results by
  role (generated 2026-08-20 and marked stale at its head — its entries hold,
  but it predates the cone scheme). [OUTDATED.md](OUTDATED.md) — superseded manuscripts and
  the historical no-automata thread.

## Author

Michael Wessel (miacwess@gmail.com), who introduced the ALCI_RCC family in
the first phase of his doctoral work, at the University of Hamburg (DFG project
"Description Logics and Spatial Reasoning", grant NE 279/8-1), where the
decidability question studied here was left open. He completed his doctorate
in 2008 at Hamburg University of Technology (TUHH), on the practical side:
ontology-based information systems and the MiDeLoRa reasoner, whose tableau
calculus is the reference reasoner of this repository. The mathematical
development was carried out by the AI assistants named above under his
direction; the division of labour is auditable in
[CONVERSATION.md](CONVERSATION.md).
