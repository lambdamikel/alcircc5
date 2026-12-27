# ALCI_RCC5 is undecidable

**Paper:** [`undecidability.pdf`](undecidability.pdf) (8 pages) · [source](undecidability.tex)

**Explained, with pictures:** [`why_full_logic_undecidable.pdf`](../why_full_logic_undecidable.pdf) (19 pages; start with its Section 3). Why it was missed for so long, and what is new about the
technique: Sections 6.5 and 6.6 of the [overview paper](../overview_arxiv.pdf).

Concept satisfiability in ALCI_RCC5, the description logic *ALCI* with the five RCC5 relations as roles, composition-table
semantics and equality as identity, is **undecidable**, and so is satisfiability in **finite** models. The question was
posed by Michael Wessel in 2002/2003 and is listed as open by Lutz & Wolter (2006).

For every two-counter machine *M* there are computable concepts such that

| concept | has | exactly when |
|---|---|---|
| `enc .bot M` | a model (equivalently: a model made of non-empty sets) | *M* runs forever |
| `enc .top M` | a finite model | *M* halts |

So satisfiability is Π⁰₁-complete and finite satisfiability is Σ⁰₁-complete. No TBox is used, and `∃PO` is the only
existential restriction.

**The idea.** A counter is the position of a region along a chain of regions, like a place on a ruler. The number is not a label. The concept has names only for the
five colours of the chain and for the instructions, `36 + n` for a program with `n` instructions. "Nested or disjoint, but never overlapping"
fixes that position exactly. One overlap between two consecutive configurations moves each position by at most three, so
with colours modulo five by exactly +1, 0 or −1, on both counters at once. A run is a path. No grid has to be forced, so the "coincidence obstruction" that stopped the earlier attempts does not arise.

## Status

| what | status |
|---|---|
| the two equivalences | checked in Lean 4 (core only, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`) |
| undecidability of halting for two-counter machines | cited (Minsky 1967; Dudenhefner 2022, Theorem 6). The translation from Dudenhefner's machines is checked in Lean |
| second reader | Astra 6.3 (OpenAI), 26 December 2026: no gap found in either theorem. It rebuilt the Lean files and added its own |
| human expert review | **none yet** |
| priority | see "Earlier work" in the paper. Gabrielli's thesis (Verona, 2009) already *states* the theorem; we have not found in its proof an argument for the step to arbitrary models. We know of no earlier complete proof, after a limited search |
| ALCI_RCC8 | **not new**: Lutz & Wolter 2006, Corollary 6. This repository said otherwise until now; see [`ERRATA.md`](../../ERRATA.md), E6 |
| the decidable fragments of this project | not affected: the encoding lies outside both (`formal/FragmentCheck.lean`) |
| two-variable logic over a partial order **alone** | not touched. A preprint of 16 December 2026 ([Michaliszyn, arXiv 2612.26503](https://arxiv.org/abs/2612.26503)) announces that it is decidable; we have not checked its proof |
| the technique | its central idea, two exact positions at once with colours modulo 5, is also in that preprint, for a tiling and another logic: found independently, ten days earlier. See "Earlier work" in the paper |

## Two-variable logic

An RCC5 model is a strict partial order with a symmetric, irreflexive relation `D` ("disjoint") that is inherited by
smaller elements. So the result is also one about two-variable first-order logic with unary predicates over such
structures: undecidable, in general and in the finite, for sentences of quantifier rank two. Astra 6.3 proved this form in Lean
([`lean/FO2Rank.lean`](lean/FO2Rank.lean)) and wrote a companion manuscript with stronger versions,
[`fo2/FO2_Hereditary_Disjointness.pdf`](fo2/FO2_Hereditary_Disjointness.pdf): three ∀∃-clauses suffice; a variant for a "common lower bound" test on plain
orders; one for a unary function in comparisons `x < f(y)`; one for labelled event structures. Those stronger versions are paper
proofs. Claude Opus 5.6 read them and reran the finite checks, and found no gap; nobody else has read them. The manuscript is included as it was written, so its remark
that the Lean files cover only the version with a clock is still accurate.

Nothing here says anything about a partial order without `D`.

## Check it yourself

```sh
sh lean/build.sh      # about 20 seconds; Lean 4.33.1, no libraries
sh checks/run.sh      # our own experiments, under a minute; Lean and Python 3
```

`lean/UndecidableStandalone.lean` (2,345 lines, no imports) contains everything: definitions, both reductions and the main
theorems `enc_general`, `enc_sets`, `enc_finite`. The definitions to read are `comp`, `RCC5Interp`, `sat`, `Satisfiable`,
`SetSatisfiable`, `FinSatisfiable`, `step`, `Halts` and `enc`. [`definitions.pdf`](definitions.pdf) (3 pages) shows all of them
next to the definitions of Wessel's report of 2003. The same proof on top of the project's own files is
[`formal/Undecidable.lean`](../../formal/Undecidable.lean).

| file in `lean/` | by | content |
|---|---|---|
| `UndecidableStandalone.lean` | Claude Opus 5.6 | the theorems |
| `Report2003.lean` | Claude Opus 5.6 | the definitions of the 2003 report typed in as printed, a proof that they agree with those of the theorems, and both theorems in the terms of the report. New on 27 December, not seen by the reviewer |
| `Machine.lean` | Astra 6.3 | translation from Dudenhefner's two-counter machines |
| `Additional.lean` | Astra 6.3 | finite families of sets; a region has only one position on a walk |
| `Scope.lean` | Astra 6.3 | the encoding needs `PPI ∘ PO ∋ PPI`, an entry misprinted in Lutz & Wolter's Figure 6 |
| `Transfer.lean` | Astra 6.3 | why the Lutz–Wolter translation does not carry over to arbitrary models |
| `FO2Rank.lean`, `FO2Clock.lean`, `FO2Orders.lean` | Astra 6.3 | the two-variable form, and lemmas for the companion manuscript |

## The review

[`review/RCC5_Referee_Report.pdf`](review/RCC5_Referee_Report.pdf) is the referee report (Astra 6.3 on the web, which had no Lean). [`review/CERTIFICATION.md`](review/CERTIFICATION.md),
[`review/audit.md`](review/audit.md), [`review/priority.md`](review/priority.md) and [`review/FO2_REVIEW.md`](review/FO2_REVIEW.md) were written afterwards by Astra 6.3 in Codex, with Lean. They are unmodified: they call
themselves private because the work was private then, and some of their links point to logs and to copies of
other people's papers that are not included here. `review/scripts/independent.py` expects the Lean file under `original/lean/`.

The review asked for corrections, and all of them are in the paper: the composition table is printed and the misprint in Lutz & Wolter is
named; Lemma 16 says "non-empty"; one bound in Section 4 is exact; the machine model is stated precisely; the RCC8 citation
is qualified; and Gabrielli's thesis is discussed.

## Who did what

The logic and the question are Michael Wessel's, who directed the work and in the first weeks of the project proposed to
encode a counter in each of two chains. The reductions, proofs and Lean files are by Claude Opus 5.6 (Anthropic). The review and the files
marked above are by Astra 6.3 (OpenAI).
