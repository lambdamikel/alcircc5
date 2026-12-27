# Papers

**Read these.** They describe the state of 27 December 2026.

| paper | pages | |
|---|---|---|
| [ALCI_RCC5 is undecidable](undecidability/README.md) | 8 | the proof, with its Lean files, the tests and the AI review |
| [Why ALCI_RCC5 is undecidable](why_full_logic_undecidable.pdf) | 19 | the same proof, explained; the idea in pictures comes first |
| [Why this problem was hard, and what the answer is](why_its_hard.pdf) | 7 | for readers without a background in logic (text: [`WHY_ITS_HARD.md`](../WHY_ITS_HARD.md)) |
| [Deciding the ∀PO-free fragment](pofree_fragment_arxiv.pdf) | 24 | the main positive result, checked in Lean |
| [Why the ∀PO-free fragment is decidable](why_po_free_decidable.pdf) | 20 | the same result, explained; [short version](WHY_PO_FREE_IS_DECIDABLE.md) |
| [Overview](overview_arxiv.pdf) | 80 | everything: history, both results, what failed and why, the reasoners, the method |
| [Slides](talk_ALCIRCC5.pdf) | 67 | the proof in pictures: slides 14–35 |

No human expert has reviewed the new results yet.

**Notes to single results that the overview relies on:** [the bridge to two-variable logic](poset_bridge/README.md), [the reference tableau](midelora_calculus/README.md),
[local amalgamation of RCC5 networks](rcc5_local_amalgamation_theory.pdf), and, for the fragment, the older [argument with a width bound](po_free_fragment_ALCIRCC5.pdf).

**Sources by others and by Wessel:** the technical reports of 2000 to 2003 that started this ([report4](report4.pdf), [report5](report5.pdf), [report6](report6.pdf), and [report7](report7.pdf), which
introduces ALCI_RCC5) and [Lutz and Wolter 2006](lutz_wolter_2006_modal_logics_topological_relations.pdf).

## Everything else is history

The other files are kept as they were written, between March and November 2026. Many of them argue that ALCI_RCC5 is decidable, or expect it. **That is false**, whatever a title or an abstract says. Only
some carry a notice of their own. The [overview](overview_arxiv.pdf) (Sections 7 and 9) tells what became of each line.

| files | what they are |
|---|---|
| `decidability_ALCIRCC5`, `decidability-of-ALCIRCC5.pdf`, `decidability_proof_ALCIRCC5.md`, `decidability_via_quadruples_ALCIRCC5`, `closing_extension_gap_ALCIRCC5`, `triangle_blocking_ALCIRCC5`, `direct_soundness_ALCIRCC5`, `MSO_encoding_ALCIRCC5`, `copilot.pdf` | early attempts at a decidability proof, all withdrawn or abandoned |
| `tableau_ALCIRCC5`, `ALCI_RCC5_contextual_tableau_draft`, `FW_proof_ALCIRCC5`, `ALCI_RCC5_status_after_FW`, `response_to_*`, `ALCIRCC_review_report` | tableau calculi of April with blocking, and the exchange about them |
| `cover_tree_tableau_ALCIRCC5` | the paper on the cover-tree tableau. The program is incomplete; the erratum is on page 1 |
| `completeness_extraction_ALCIRCC5` (two versions), `trees/`, `gpt5.5*/`, `automata_route_repairs/`, `fable5_round*/`, `fable5_width_barrier/`, `regular_cover_route_pivot/` | the split-forest line: certificates, automata, cluster quasimodels, regular covers |
| `inter_witness_counterexample_ALCIRCC5`, `patchwork_augmentation_ALCIRCC5`, `typed_patchwork_counterexample_ALCIRCC5` | counterexamples of April to methods, not to decidability |
| `two_tier_quotient_ALCIRCC5` | an argument for a fragment that contains the ∀PO-free one. A gap in its proof was found and closed in August; the certified proof goes another way |
| `LRCC8_vs_ALCIRCC8` | compares Wessel's report with Lutz and Wolter. Its main claim is wrong; the erratum is on page 1 |
| `dl2026_abstract_ALCIRCC5` | the DL 2026 submission, frozen. Its central claim is false |
| `review*/`, `cold_review_*/`, `*_review*/`, `attack_*/`, `cold_attack_cutleaf/`, `cone_scheme_*/`, `astra-6-*/`, `fable-5.2/`, `gpt/` and the `.zip` files | reviews, review packets and answers, unmodified |
