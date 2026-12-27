# RCC5 certification follow-up

**Both reductions check in Lean 4.33.1. I found no mathematical gap affecting either theorem under standard RCC5 with identity.**  
The remaining external ingredient is the undecidability of two-counter halting, together with the ordinary effectiveness argument.  
Gabrielli claimed the general result in 2009. The argument I checked leaves a gap. Priority remains unresolved.

Private review, 26 December 2026. This supersedes the pending verification status in the handover. The submitted files and Astra's report are unchanged.

## Findings in order of significance

1. **Prior claim and proof gap.** Gabrielli's [2009 thesis](https://iris.univr.it/bitstream/11562/337448/1/tesi%20gabrielli.pdf), Theorem 4.11, p. 60, relies on Proposition 4.21, p. 65, about the full plane, and Lemma 4.47, p. 81, about translation between languages. No step justifies dropping the full-domain requirement. The [four-region counterexample](certification/priority.md) shows why the cited Lutz–Wolter reduction fails when applied unchanged to arbitrary subfamilies. The source p ∧ ¬◇₁p is impossible. Its translation holds on three disjoint singletons and their union. The translation can no longer move through a separate region representing the second and third coordinates. [Lean checked this instance](certification/Transfer.lean). This changes the attribution. Both submitted reductions stand.
2. **The composition table matters.** Manuscript §5(2), Lutz–Wolter Figure 6, p. 27. PPI followed by PO allows PPI and PO. The printed cell substitutes PP for PPI. For example, [0,3] strictly contains [0,2], which overlaps [1,3], and [0,3] strictly contains [1,3]. [Scope.requires_ppi](certification/Scope.lean#L43) proves that every model of either encoding restricted to its active domain needs the disputed outcome. The submitted table, line 39, is correct. Both results concern standard semantics.
3. **Scope of certification.** At lines 2209, 2217 and 2230, the only input is a finite program. General satisfiability, including by set families, is equivalent to nonhalting. Finite satisfiability of the other encoding is equivalent to halting. [Machine.lean](certification/Machine.lean) now proves the conversion from [Dudenhefner's CM2 problem](https://doi.org/10.4230/LIPIcs.FSCD.2022.16), including arbitrary initial counters and program counter. The external Theorem 6 supplies undecidability. The two Lean procedure transformers alone do not express algorithmic impossibility.
4. **RCC8 citation.** Manuscript §5(5). The cited results are stated for the relevant class. In the finite proof, p. 25 retains (5.13), forcing infinite ascent and contradicting Lemma 21(ii). The [audit](certification/audit.md#rcc8-and-the-finite-proof) gives a separate same-domain RCC8 proof. Neither RCC5 theorem depends on that citation.
5. **Local corrections.** Lemma 16, p. 4, needs a nonempty carrier. The construction has a root. On p. 5 the exact lower-chain condition is ℓ′+2 ≤ ℓ. The weaker inequality used in the argument suffices. Overlap permits displacement three and position zero need not imply bottom overlap. Both eight-region examples check. Neither stronger claim is needed.

## Evidence and additions since Astra's review

The [audit table and proof review](certification/audit.md) give exact types, dependencies and line references. All 14 [submitted files match both archives](certification/logs/input-verification.log). The two referee PDFs have identical extracted text. The original, the unmodified review harness and all new modules compiled successfully. The extra [fresh kernel replay](certification/logs/fresh-kernel.log) used Lean's own kernel. No independent kernel implementation was used. The only reported dependencies were propext, Classical.choice and Quot.sound.

[Additional.lean](certification/Additional.lean) proves uniqueness of position on a fixed walk, keeps one explicit overlap edge through the whole machine step, and proves the equivalence for finite families over a finite point space. The original proof uses that same edge three times. The distance bound and residue force the requested change on each counter and the clock simultaneously.

| Check | Result and limits |
|---|---|
| [Exported concept](runs/20261227T050124Z-4ra92zwh/04-eval.log) | 129,451 tokens, 99 regions. True, False, False, False, False for the genuine run with halting allowed, genuine run with halting forbidden, altered counter, false zero test and premature cut. One program. |
| [Independent enumeration](certification/logs/independent.log) | All 25 cells, 54 triples from 109 nonempty-set supports. Seven concrete run models, 184,159 ordered pairs. The finite examples test those constructions. |
| [Z3](certification/logs/local_step.log) | All 99 violation queries unsatisfiable at last indices 5, 10 and 15. Of 99 controls, 93 feasible. Six moves beyond the endpoints infeasible. These are bounded local checks. |
| [Author probes](certification/logs/author-replay.log) | 63 constructions, 120 one-counter and 258 + 150 two-counter claims. Zero mismatches. Partial networks and finite prefixes. |
| [Transfer control](certification/logs/transfer-control.log) | Adding only the missing pair union restores the modal move. The translated contradiction then fails, as it does with all seven nonempty subsets. |

## Reproduction

See [instructions and run index](certification/README.md) and [complete final transcript](runs/certification-BURghVoC/transcript.log). The [literature note](certification/priority.md) distinguishes checked sources from unavailable texts. No first-solution claim is certified.

## Presentation suggestions

Put the one-witness quantifier and the bound |Δ−δ| ≤ 4 before the walk proof. Use ℓ+2 ≤ p for the lower tail to avoid truncated subtraction. Print the corrected table, name the source machine precisely, and distinguish the historical claim from the first proof question.
