# FO² companion review

**26 December 2026 · Private review for the requesting session**

[Submitted PDF](FO2_Hereditary_Disjointness.pdf) · [Submitted TeX](FO2_Hereditary_Disjointness.tex) · [RCC5 certification](../RCC5_Lean_Codex/CERTIFICATION.md) · [Lean log](lean.log) · [Finite controls](models.log)

**Verdict.** I found no gap in the two rank-two lower bounds or in the paper's three-witness argument. I also proved the two rank-two reductions in Lean by an alternative route using the original explicit clock. The three-witness restriction and the compiler in Lemma 5 remain paper proofs. The new manuscript is a companion to the submitted RCC5 result. It supplies no independent evidence about historical priority.

## What changed

The decisive restriction is on how **disjointness behaves under taking smaller elements**. If x is below y and y is disjoint from z, then x must be disjoint from z. Each input sentence can refer to only two variables. The background law (H) relates three points. This distinction is essential to reading Theorem 1.

Take nonempty strict partial orders with equality and a symmetric, irreflexive relation D satisfying (H). Symmetry gives downward closure in either argument. Disjointness of comparable points would force a self-conflict. This is precisely the nonempty version of the submitted Lean structure [ODStruct](../RCC5_Lean_Codex/original/lean/UndecidableStandalone.lean#L118). Overlap means a distinct incomparable pair outside D. The number of unary predicates may grow with the program.

| Problem over this class | Paper conclusion | Lean result for the clocked route |
|---|---|---|
| General satisfiability | Π⁰₁-complete | A closed FO² sentence of rank at most two has a model iff M never halts. |
| Finite satisfiability | Σ⁰₁-complete | A second such sentence has a finite model iff M halts. |

The negative general instances can be enumerated by first-order refutations after adjoining the finite frame theory. Finite positive instances can be enumerated by trying finite structures and unary valuations. The computability and completeness arguments, including the source machine problem, are external to the Lean reductions.

### A direct Lean route to rank two

[FO2Rank.lean](FO2Rank.lean) defines a two-name syntax, free occurrences, quantifier rank and satisfaction from equality, order, D and unary predicates. It translates the five relation tests explicitly. At each modal step it rebinds the other variable. The key is to split the root assertion from the global obligations **before** translating.

    (∃x Start(x)) ∧ (∀x Axioms(x))

Both bodies have modal depth at most one. Naively quantifying the root over a translation of the entire depth-two concept would introduce an extra nesting level. The split uses the submitted sat_ev lemma. The proof passes from active RCC5 domains to the order structure on the domain subtype, and back through odNet. A list covering the carrier witnesses finiteness. A variable assignment witnesses nonemptiness.

The final theorems [FO2Rank.general and FO2Rank.finite](FO2Rank.lean#L192) prove closure, the rank bound and the two equivalences for **every** zero-start program. This establishes the central rank-two reductions even if one sets aside the two-chain optimization. The formulas produced here can have more than three witness obligations.

## Checks specific to the paper

**§§2–3, Lemma 3 and Proposition 4.** The compatible ordered-pair construction preserves inclusion and disjointness, including on finite inputs. The Figure 6 correction agrees with the original audit. For each of the two eight-point frames I checked all 16 source-point/target-level rows for the five atomic types. The rows agree exactly. There are zero violations of (H) in the first frame and four ordered violations in the second. Counting a union of these types proves the induction under rebinding, including converse types. This proves nondefinability on those frames. The undecidability argument is separate.

**§4, Lemma 5.** The scratch register, stack base and fixed prime multipliers can all be fixed effectively. The product is positive at simulated instruction boundaries. Divisibility by the selected prime implements a positive register test, and a failed test restores the saved remainder as well as the quotient contribution. Each transfer terminates. At simulated time t the product is at least the time prime raised to t. Only this subsequence must grow. Each actual instruction still changes a coordinate by at most one. The [earlier CM2 conversion](../RCC5_Lean_Codex/certification/Machine.lean) handles arbitrary initial configurations. It gives no such growth property.

**§§5–7, Propositions 12–13 and Corollary 14.** The proof needs an index only for the selected overlap witness. A strict container bounds it from above, so the possibility of unrelated elements above an infinite walk causes no gap. The lower-tail condition uses ℓ+2 ≤ p, which also works at positions 0 and 1. Both coordinates constrain the same successor. A change within three, congruent modulo five to a prescribed change in {−1,0,1}, is exact. At zero the negative update is impossible. Only the implication from a bottom witness to position zero is needed to read a branch. In the constructed model, a predecessor on a different time node gives p(j) < ℓ < p(k), forcing a time gap of at least two. This is where unit speed proves heredity. An overlap clique has size at most four, as does an antichain of nonminimal points. The whole order can have arbitrarily large antichains.

### Why one must keep the compiler proviso

Consider the following **uncompiled** program.

    0   increment counter 0 and go to 1
    1   if counter 0 is zero go to 2, else decrement it and go to 0

It alternates forever between (pc, a, b) = (0,0,0) and (1,1,0). Take chain indices 0 through 5 on each of two chains and just two configuration points. Use equation (6) on those points. The second point can take the very same symmetric overlap edge back to the first. Set R to the first point and Z to the empty set.

This **14-point model** satisfies even the grouped clauses, with either choice of halt marker. The [executable control](check_models.py) checks all pairs, the frame laws and every active obligation in this labelled structure. Restoring the explicit clock makes the attempted return fail because the next residue must be 2, while the starting point has residue 0. The general exclusion of every finite clocked model of this loop follows from the Lean theorem. The example explains the hypothesis of Corollary 14 and is consistent with its statement.

**§8, three witness clauses and Corollary 16.** From a nonempty domain, β₀ supplies a point outside W. At that point β₂ forces R. Each guarded demand follows from its group's witness, and Z chooses one complete decrement alternative. In the converse construction a required bottom is exactly the position witness at a zero test or at the start. Chain points use their own forward witnesses. For β₂, every point outside W can use the root and every live configuration uses its actual successor. Grouping is needed only on the constructed models. The proof correctly avoids claiming that every pre-existing model admits the grouping. At rank one, retaining witnesses in negation normal form works because induced substructures preserve the frame laws.

**§9, Theorem 17.** With the clock restored, the halting-allowed sentence always has an infinite model, by stuttering after halt and continuing the clock. Before first halt H the clock forces H+1 distinct elements through index H. The even indices form a strict chain of size ⌊H/2⌋+1. Each machine step raises at most one running maximum by one, so the two peaks sum to at most H even if attained at different times. Each chain ends at the next multiple of five strictly above its peak. Counting H+1 time points and the three chains gives at most 3H+19 points. The original common cutoff 5(H+1) would give 16H+19. These are construction sizes, with no claim that either is minimal. Padding with unlabelled disjoint points preserves heredity and all negative box targets, giving the whole upward spectrum from the minimum.

[FO2Clock.lean](FO2Clock.lean) checks the infinite witness, clock prefix on the active domain, exact cutoff arithmetic, peak sum and size budget. The revised model with separate cutoffs, its computable presentation and the general padding argument still use the paper proof.

**§§10–11, Theorems 18–19.** Compute the common-lower-bound test in the enlarged order before restricting to marked points. Similarly, allow the mate f(y) to lie outside the marked set. [FO2Orders.lean](FO2Orders.lean) verifies both order constructions, recovery of D, the guarded converse and the order-reversing involution with incomparable mates. The syntactic relativization and finite-size bookkeeping remain mathematical arguments. Each result uses its indicated extra operation. Neither settles plain FO² with a partial order alone.

**§12, Theorem 20 and Corollary 21.** After reversal, unbounded walk indices give infinitely many causes of the bottom event, violating finite causal pasts. General satisfiability here is proved **Σ⁰₁-hard**. Finite satisfiability is **Σ⁰₁-complete**. Four pairwise concurrent events and eight simultaneously enabled events are separate restrictions obtained from different constructions. In the latter, at most two chain events per chain are enabled. Enabling zₖ requires the clock event at k+1, which conflicts with zⱼ for j ≥ k+2. I enumerated the conflict-free downsets of four finite clocked examples. The 50-point example has 15,606 such downsets and attains eight enabled events. This shows attainment in that construction. It says nothing about the least possible bound for hardness.

## Recommendations for the requesting session

1. In the abstract, spell out the weaker general result for finite-past event structures. “Corresponding results” can suggest a matching upper bound that §12 expressly leaves open.
2. Retain “for the compiled programs” wherever the two-chain finite equivalence is summarized. The 14-point example would make a short explanatory footnote. State the clocked rank-two result separately from the three-clause strengthening.
3. In provenance, distinguish the independent Lean translation above from the paper's two-chain proof. The manuscript predates these additional checks. Keep the historical-priority caveat in both papers. The [2009 issue](../RCC5_Lean_Codex/certification/priority.md) concerns the transfer from a full space to arbitrary selected families.
4. Keep the distinction between a freely interpreted D and the fixed law (H). I checked the cited [Pratt-Hartmann preprint](Pratt-Hartmann-2017-v1.pdf) against [arXiv v1](https://arxiv.org/abs/1707.05558v1). Theorems 30 and 37 give finite-model bounds for one distinguished partial order and one transitive relation respectively, with ordinary additional predicates allowed. The singleton case can be checked separately. Corollary 15 concerns an effective finite-satisfiability translation. It does not follow from Proposition 4 alone.

## Reproduce from this directory

The [Lean transcript](lean.log) covers 20 dependency reports across three new modules plus kernel replay of those modules and the unchanged original. The reported dependencies are subsets of propext, Classical.choice and Quot.sound. The [finite tests](models.log) cover the supplied explicit examples only. The [source comparison](source.log) records identical layout text after two LaTeX passes. Keep the original PDF and TeX as the inputs of record.

```sh
python3 -B check_models.py | diff -u models.log -
bash check_lean.sh
bash compare_source.sh
```

The first command needs Python 3.9+ and diff. The second uses Lean 4.33.1 with leanchecker, Bash, Python and GNU coreutils. The optional last command uses pdfLaTeX with the packages listed in the TeX preamble and Poppler. Font versions and page layout may differ between installations. There is no need to install TeX for proof replay.
