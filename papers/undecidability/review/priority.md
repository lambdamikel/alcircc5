# Does the 2009 thesis prove the RCC5 claim?

**Gabrielli states it as Theorem 4.11 and supplies an argument. That argument leaves the arbitrary-family case unproved.** The gap can be demonstrated on the actual reduction used by the cited paper. It matters even with genuine identity and only four regions.

## Where the argument changes the model class

1. Nicoletta Gabrielli, [*Investigation of the Tradeoff between Expressiveness and Complexity in Description Logics with Spatial Operators*](https://iris.univr.it/bitstream/11562/337448/1/tesi%20gabrielli.pdf), PhD thesis, University of Verona, 30 June 2009. Definitions 4.1–4.2, printed pp. 54–55, give role conditions and distinguish weak and strong equality. Theorem 4.11, p. 60 (PDF page 72), claims undecidability of concept satisfiability for ALCI with RCC5 and RCC8. Its proof cites Propositions 4.20–4.21 and Lemma 4.47. The theorem does not give a separate finite RCC5 reduction.
2. Proposition 4.21, p. 65 (PDF page 77), uses **all regular closed regions of the plane**. The translation in §4.2.4 and the correspondence in Lemma 4.47, p. 81 (PDF page 93), relate formulas over the intended frames. Even granting the correspondence, it does not show how to recover missing regions when the domain is an arbitrary subfamily. If the modal language in the lemma uses all table frames, the cited proposition does not establish undecidability on that class. If it uses the full plane, the correspondence has to justify the change of class.
3. Carsten Lutz and Frank Wolter, [*Modal Logics of Topological Relations*](https://doi.org/10.2168/LMCS-2%282%3A5%292006), LMCS 2(2:5), 2006, pp. 28–31. Theorem 25 requires a class contained in RS∃, with special suprema for pairs and triples, and containing a full Euclidean structure. Corollary 26 covers full spaces. Lemma 27 uses these suprema to recover the product. Page 31 explicitly leaves the substructure and finite substructure cases open. The supplied PDF is byte-identical to [arXiv v2](https://arxiv.org/pdf/cs/0605064v2).

A small distinction already appears in the concept `∃DR.⊤ ⊓ ∀PP.⊥`. Two disjoint regions alone satisfy it. In any full family their union is a proper superregion of the first. The same obstruction follows from the upper-bound condition on disjoint pairs. [Scope.lean](Scope.lean#L8) proves the finite example and exclusion given that condition. Another separator for the full Euclidean plane is `∀PPI.⊥`. A singleton family satisfies it, while every nonempty regular closed region of the plane contains a smaller closed disk. The direction of inclusion matters. The whole plane itself satisfies `∀PP.⊥`.

## The published translation fails without its hypothesis

Take the source formula **p ∧ ¬◇₁p**. In every S5³ product, the first coordinate can keep its current value. Thus whenever p holds, ◇₁p holds. The source is unsatisfiable.

Use only the following four nonempty sets. They also have a regular closed realization by choosing three separated closed disks and their union.

| Region | True letters | Proper parts present in the family |
|---|---|---|
| A = {1} | a₁ | none |
| B = {2} | a₂ | none |
| C = {3} | a₃ | none |
| U = {1,2,3} | d, d₁₂, d₁₃, d₂₃, p | A, B, C |

* On p. 29, (8.1)–(8.3) hold because each axis has a representative and the three representatives are distinct and pairwise disjoint.
* In (8.4)–(8.5), U is the only region strictly containing all three representatives. It is also the only one strictly containing each requested pair. No proper part of U covers even two representatives. All four minimal-cover labels therefore coincide at U.
* At U, the translation of ◇₁p requires a **proper part** labelled d₂₃ that can step up to a d-region satisfying p. The only d₂₃-region is U itself. The move fails. Hence the translated negation, which also requires d, holds there. With p true there, the entire translated formula (∗) holds.

The missing region is B ∪ C. Although U is an upper bound of B and C, it intersects A, which is disjoint from both. This violates the third supremum condition on p. 28. Adding B ∪ C and recomputing the labels puts d₂₃ strictly below U and restores the missing move. An [independent set calculation](check_transfer.py) confirms the reversal on five regions and again on all seven nonempty subsets. The [output](logs/transfer-control.log) uses bit masks 1, 2, 4 for A, B, C and 6 for B ∪ C.

**What Lean checks.** [Transfer.lean](Transfer.lean) proves the source contradiction for arbitrary coordinate types, checks all frame triples, verifies a finite evaluator against the submitted `sat`, tests (8.1)–(8.5) at every world, and proves `FinSatisfiable translated` and `SetSatisfiable translated`. The transcription on lines 79–113 is a manual specialization of the printed translation, including its negation clause. [Raw dependency report](logs/transfer.log).

This refutes the unchanged extension of that translation. It leaves Lemma 27 intact under its stated hypotheses. Gabrielli does not print a new version of that translation in the proof of Theorem 4.11. A different reduction could establish her conclusion. The submitted machine construction supplies one for the strong-identity setting.

## Priority and comparison with earlier techniques

I found no earlier valid solution to both arbitrary-family problems in the sources checked. **Priority remains open.** I checked the quoted sections of the thesis, the published paper and relevant sections of the following sources. The hosted search service was disabled. I used public bibliographic APIs, publisher and repository copies, with public titles and topic terms only. The [search log](logs/search/index.txt) records the query scope, results and gaps. It includes the OpenAlex works returned for citations of the 2006 article and an arXiv RCC5 search. Index coverage, terminology and unpublished work limit any negative conclusion.

| Reference and extent checked | Comparison |
|---|---|
| [Marx and Reynolds, *Undecidability of compass logic*](https://doi.org/10.1093/logcom/9.6.897), J. Logic Comput. 9(6), 1999, 897–914. Abstract and metadata only. Also checked the attribution on pp. 14 and 18 of Lutz–Wolter. | Enumeration of a tiling plane. I could not check the details of the original coding. The Lutz–Wolter RCC8 argument orders regions and adds separate rightward links. [Reynolds and Zakharyaschev, 2001](https://doi.org/10.1093/logcom/11.6.909) was checked at bibliographic level only. |
| [Hampson and Kurucz, 2015](https://arxiv.org/abs/1407.1386), Fig. 2 and §3, and [Hampson, Kikot and Kurucz, 2016](https://arxiv.org/abs/1509.02060), §§4–5 | The first uses a diagonal sequence of states and counts marked points in grid columns. The second reconstructs a reliable run from lossy and insertion-error computations. |
| [Baader and Rydval, *Description Logics with Concrete Domains and General Concept Inclusions Revisited*](https://pmc.ncbi.nlm.nih.gov/articles/PMC7324241/), IJCAR 2020, Proposition 1 and proof | A closely related single run and two registers. Concrete features with a numerical successor relation and a shared reference value express register contents. Their result uses TBoxes. |
| [Fiuk, Kieroński and Michielini, arXiv:2512.09508v1](https://arxiv.org/abs/2512.09508), §6, Theorem 5 | Two chains of equivalences. Configurations use intersections of coarser classes, and finer classes carry counter units between successive configurations. Both finite and unrestricted problems are treated. |
| [Dudenhefner, *Certified Decision Procedures for Two-Counter Machines*](https://doi.org/10.4230/LIPIcs.FSCD.2022.16), FSCD 2022, Remark 1, Definition 2, Example 3, Problem 5, Theorem 6 | The precise undecidable source machine has zero fall-through and a jump after successful decrement. [Machine.lean](Machine.lean) provides the reduction from this convention with arbitrary initial data. |

The contribution I would emphasize is the bound on displacement of a single overlap in arbitrary models, including witnesses outside the chosen walk. It lets the same edge carry two exact counter updates and a clock using residues. I found no identical argument in the inspected sections. The comparisons do not establish priority for this technique.
