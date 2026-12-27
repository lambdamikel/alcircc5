# ALCI_RCC5 is undecidable — an AI-assisted answer to a 25-year-old question

**ALCI_RCC5** is the description logic *ALCI* with five spatial relations as its roles: two regions are equal (`EQ`), one is a proper part of the
other (`PP`, and `PPI` for the converse), they partially overlap (`PO`), or they are disjoint (`DR`). Its concepts describe regions through their
relations to all other regions. "A city that overlaps a river and is part of Germany" is `City ⊓ ∃PO.River ⊓ ∃PP.Germany`.

Is there an algorithm that decides whether such a concept can be satisfied? Michael Wessel asked this in 2002/2003
([report7](papers/report7.pdf), after [report4](papers/report4.pdf)–[report6](papers/report6.pdf)). The idea of using the spatial relations as modalities is
Cohn's, from 1993. This repository contains the answer, and the record of how AI systems working under human direction found it.

> ## The answer (26 December 2026): no
>
> Concept satisfiability in ALCI_RCC5 is **undecidable**, in general and in finite models. If one constructor is dropped, the universal restriction
> `∀PO` over partial overlap, it is **decidable**.
>
> | | Paper | Explained | Lean |
> |---|---|---|---|
> | [**Part 1.** The full logic is undecidable](#part-1--the-full-logic-is-undecidable) | [8 pages](papers/undecidability/undecidability.pdf) | [with pictures, 18 pages](papers/why_full_logic_undecidable.pdf) | [`Undecidable.lean`](formal/Undecidable.lean) |
> | [**Part 2.** The decided fragments](#part-2--the-decided-fragments) | [24 pages](papers/pofree_fragment_arxiv.pdf) | [20 pages](papers/why_po_free_decidable.pdf) | [`POFreeLift.lean`](formal/POFreeLift.lean) |
> | [**Part 3.** How it was found, by whom, and what we learned](#part-3--how-it-was-found-by-whom-and-what-we-learned) | [overview, 80 pages](papers/overview_arxiv.pdf) | [in plain language](WHY_ITS_HARD.md) · [slides](papers/talk_ALCIRCC5.pdf) | [`LEAN.md`](LEAN.md) |
>
> Both results are checked in Lean 4 and were reviewed by other AI systems and sessions, which found no gap in the proofs. **No human expert has
> reviewed them yet.** Such a review is what this project needs most.

> **Disclaimer.** The papers and the code were produced by AI systems (Claude Opus 4.6, 4.7, 4.8, 5 and 5.6 and Claude Fable 5 and 5.2 / Anthropic;
> GPT-5.4, GPT-5.4 Pro, GPT-5.5, GPT-5.6 Pro, GPT-5.6 Sol, Astra 6 and Astra 6.3 / OpenAI), prompted and directed by Michael Wessel. They have **not** been
> peer-reviewed and are offered as a **discussion piece**. Lean checks proofs. It does not check that the definitions say what was meant, or what the
> texts here say about them. Parts 1 and 2 name the results that are checked in Lean.

---

## Part 1 — The full logic is undecidable

**The theorem.** For every two-counter machine there is a concept that is satisfiable exactly when the machine runs forever, and another one that has a finite model
exactly when it halts (`enc_general` and `enc_finite` in [`formal/Undecidable.lean`](formal/Undecidable.lean)). So satisfiability is Π⁰₁-complete and finite
satisfiability is Σ⁰₁-complete. That halting is undecidable for these machines is a classical theorem; it is cited, not checked here.

### How it works

A two-counter machine has two numbers and a finite program. An instruction adds one to a number (`inc`), or it tests a number for zero and subtracts one if it is not zero (`dec`).
So one concept, which is a finite text with finitely many names, has to say four things about numbers of any size: *this is the number*, *one more*, *one less*, and *it is zero*.

**1. A number is a place.** Take regions `c₀, c₁, c₂, …` that grow like the rings of a tree, and put another region `z` across the border of one of them. The number of that border is the number of `z`. It is not written on `z`. A region for 1,000,000 looks like a region for 2; it only lies further out.

**The rings have five colours in turn** (0, 1, 2, 3, 4, 0, 1, …), and `z` has the colour of its border. The colours have two jobs. The first one is to hold `z` in its place: the concept forbids `z` to overlap a ring of another colour (with `∀PO`) and to contain a ring (with `∀PPI`). So every ring of another colour lies completely around `z` or completely apart from it, and `z` cannot be stretched across a second border. The rule is about rings only: `z` may overlap another region of its own kind, whatever colour that one has, and the next point needs this.

<p align="center">
  <img src="papers/readme_figures/number_place.png" width="520" alt="Five growth rings c0 to c4. The region z lies across the border of c2, outside c0 and c1, and inside c3 and c4. It stands for the number 2.">
</p>

**2. A step is an overlap.** A slice through the rings looks like a ruler, a measuring stick. The next configuration of the machine is a new region that *overlaps* `z`. This does not break the rule. In the picture, a region at 2 and a region at 3 meet in the gap between border 2 and border 3: the first one stays completely inside `c₃`, the second one completely outside `c₂`, and each crosses only its own border. The new region cannot be far away, because then some ring would contain
one of the two regions and be disjoint from the other. It is at most three marks away, inwards or outwards. The second job of the colours is to make this exact: among these seven marks the next colour occurs only once, and so does the previous one. So
"I overlap a region of the next colour" means *exactly one more*, and "of the previous colour" means *exactly one less*. "I overlap `c₀`" means zero.

<p align="center">
  <img src="papers/readme_figures/one_step.png" width="720" alt="Top: the slice as a ruler with the marks 0 to 4, z at mark 2, and arrows to mark 1 (subtract one) and mark 3 (add one). Bottom: the numbers 0 to 14 with their colours modulo 5; within reach of 7 the colour 3 occurs only at 8 and the colour 1 only at 6.">
</p>

**3. Finitely many names.** There is no name for the number, only for its colour. For a program with `n` instructions the concept needs `36 + n` names. What is infinite is the model.

**4. Direct and indirect successors.** To force the rings, the concept has to say "the *next* ring", and "larger" does not say that, because it is transitive. So each ring gets a small tab that sticks out of the next ring and of no other. Then the
direct successor *overlaps* (`PO`), and all indirect ones *contain* (`PP`). In RCC8 this distinction has been known since [Wessel's workshop paper of 2002](https://ceur-ws.org/Vol-53/wessel.pdf) (`TPPI` and `NTPPI`). We had believed that RCC5 does not have it.
Between two configurations no such distinction is needed: whichever overlapping region has the right colours is at the right place.

<p align="center">
  <img src="papers/readme_figures/ruler.png" width="620" alt="The rings drawn as boxes with tabs. The tab of each box sticks out of the next box and ends inside the one after it. The region z is at position 2 and the region z' at position 3, and they overlap.">
</p>
<p align="center"><em>The rings with their tabs, drawn as boxes. The number in a tab is the colour. The region z (solid) is outside c₀ and c₁, crosses the border of c₂, and lies inside c₃ and c₄.
The region z′ (dashed) is one step further, and the two overlap.</em></p>

**5. Two counters, one region.** Two such rulers know nothing of each other, and they do not have to. A configuration is *one* region with a place on both, as a point on a map has a longitude and a latitude.
One overlap with the next configuration moves both numbers correctly.

<p align="center">
  <img src="papers/readme_figures/two_counters.png" width="400" alt="Five configurations of a two-counter machine drawn as overlapping boxes in the plane, connected by arrows labelled inc 0, inc 1, dec 0, inc 1">
</p>
<p align="center"><em>The first five configurations of a small program. The lines are the borders of the two rulers' rings. Each box is a configuration, and the lines that it crosses are its two numbers.
An arrow is one instruction. Consecutive boxes overlap.</em></p>

What makes the place exact is the condition "never overlapping": two regions that must not overlap are *nested or disjoint*, and there is no third possibility.

The operator that does the work is `∀PO`, "never overlapping". It is also the operator at which every attempt at a decision procedure had failed.

### Why it was not found earlier

<p align="center">
  <img src="papers/report7_figure10_grid.png" width="700" alt="An RCC8 network isomorphic to a 3x3 grid (Wessel 2002/2003, report7 Figure 10)">
</p>
<p align="center"><em>From the 2003 report (<a href="papers/report7.pdf">report7</a>, Fig. 10): an RCC8 network in the shape of an n×n grid, found by a Lisp program and drawn with CLIM.
Such models <strong>exist</strong>, but no concept is known that <strong>forces</strong> one.</em></p>

The usual proof of undecidability encodes a tiling of the plane, and for that a concept must force "right, then up" and "up, then right" to end in the same place. No concept is
known that does this at every corner of a grid. This is the *coincidence obstruction* of the 2003 report, and it stood for more than twenty years. The proof does not overcome it. A run of a machine is a path, and a
path has no such corner. The [overview](papers/overview_arxiv.pdf) tells in Section 6.5 why this project missed it from April to December, and in Section 6.6 which parts of the technique are standard and
which are not.

The central idea, two exact positions at once with five colours, is not ours alone. It also appears in [a preprint by Jakub Michaliszyn](https://arxiv.org/abs/2612.26503) of 16 December 2026, for a tiling and
another logic. The two proofs were found independently, and that one is ten days older.

### Earlier work

- Nicoletta Gabrielli's thesis (Verona, 2009, Theorem 4.11) already **states** that ALCI_RCC5 and ALCI_RCC8 are undecidable. For RCC5 we have not found in its proof an argument for the step
  from the model of all regular closed sets to arbitrary models. We know of no earlier complete proof, after a limited search. Corrections are welcome.
- **ALCI_RCC8** was already known to be undecidable (Lutz & Wolter 2006, Corollary 6). This repository said the opposite until December ([`ERRATA.md`](ERRATA.md), E6).

### What follows

- **There is no decision procedure to look for**, and no reasoner for the full logic can be sound, complete and terminating.
- **Two-variable logic.** First-order logic with two variables over a strict partial order, unary predicates, and a disjointness relation that smaller elements inherit is undecidable, in general and in the
  finite (`FO2Rank.general`, `FO2Rank.finite`, by Astra 6.3; [manuscript](papers/undecidability/fo2/FO2_Hereditary_Disjointness.pdf)). Without that relation, a preprint announces that the problem is decidable; see the end of Part 2.
- **The certificate checker of July** (`decidableSat_of_finScheme`: if every satisfiable concept has a certificate on a computable finite list, the logic is decidable) remains a correct theorem.
  Its premise is false, and for a simpler reason than undecidability: an accepted certificate describes a finite model, and some satisfiable concepts have only infinite ones. We noticed this
  only in December ([`formal/FiniteCertificates.lean`](formal/FiniteCertificates.lean); [`ERRATA.md`](ERRATA.md), E7).

Everything about this result is in [`papers/undecidability/`](papers/undecidability/README.md): the paper, the Lean files, a standalone version that is checked in seconds, tests, and the review.
The Lean proof alone, with all definitions and statements in one short file, is in the separate repository [alci-rcc5-undecidable](https://github.com/lambdamikel/alci-rcc5-undecidable).

---

## Part 2 — The decided fragments

The undecidable concepts need `∀PO` on its own. Several parts of the logic without it, or with a restricted use of it, are decidable, and the new result does not affect them
([`FragmentCheck.lean`](formal/FragmentCheck.lean) confirms this for the first two).

| Fragment of ALCI_RCC5 | What is excluded | Status |
|---|---|---|
| **`∀PO`-free** | `∀PO` (and, under a negation, `∃PO`) | **decidable**, checked in Lean: `decidableSat_cone`, for input with negation `decidableFSat` |
| **𝒟** | `∃PP`, `∃PO` and `∀DR`; `∀PO` is allowed | **decidable**, checked in Lean: `decidableSat_dfrag` |
| **ALCI_RCC3** | `PO`, `PP`, `PPI` occur only together, as one relation | **decidable** since the 2003 report. That it is a part of ALCI_RCC5 is an elementary argument (`wp140`), not checked in Lean and not reviewed |
| **L∥ with vertical witnesses** | in L∥, `∃DR` and `∀PO` occur only in the combinations "some / every other region that is neither inside nor around"; here also no `∃PO` | **decidable** in 2-NExpTime by a theorem of Szwast & Tendera, carried over by [the poset bridge](papers/poset_bridge/README.md). The bridge is checked in Lean, the rest is not; not reviewed |
| **L∥** | as above, `∃PO` allowed | satisfiability **announced as decidable** in a preprint, see below. Finite satisfiability **decidable** in 2-NExpTime by a theorem of Pratt-Hartmann, in the same way |

### Without `∀PO`: why it is decidable

Nothing can object to an overlap. When a region needs a new witness, take a fresh one, let it overlap everything it is not forced to be nested in or disjoint from, and no condition is violated.
What remains is a finite bookkeeping of types, and a greatest fixed point decides it. The models that the procedure builds are **split forests**: trees of parts within parts, linked sideways by overlap and
disjointness. This is Wessel's picture of April 2026, now with a proof.

<p align="center">
  <img src="papers/readme_figures/split_forest.png" width="520" alt="A split forest: three trees of parts, linked by overlap and disjointness">
</p>
<p align="center"><em>A small split forest. The shaded boxes are trees of parts (thick lines, larger regions above). Between the trees, disjointness is passed down to all parts (solid and dashed), and every other
pair overlaps (dotted).</em></p>

- **Paper:** [`pofree_fragment_arxiv.pdf`](papers/pofree_fragment_arxiv.pdf), with the normal form of RCC5 models, the cone scheme, the split-forest shape, and a map to the Lean theorems.
- **Explainer:** [`why_po_free_decidable.pdf`](papers/why_po_free_decidable.pdf), for readers who know tableaux and blocking.
- **What the theorem gives in practice:** decidability, with a doubly exponential upper bound (proved on paper). The procedure in Lean can be run only on concepts with a handful of subconcepts.
- **Which semantics?** Satisfiability by an abstract model, by a family of non-empty sets, and by regular closed regions are the same thing here. The first equivalence is checked in Lean (`satisfiable_iff_set`); the
  second is due to Lutz & Wolter (2006, Theorem 23).

### Announced, not yet checked: L∥

L∥ has the same satisfiability problem as two-variable logic with unary predicates over a strict partial order alone. That problem was open for years (a decidability theorem of 2013 was withdrawn by its authors, Szwast & Tendera, in 2018;
Marzec & Tendera conjectured in 2026 that the problem is decidable). On 16 December 2026 [Jakub Michaliszyn](https://arxiv.org/abs/2612.26503) announced a proof that it is decidable, in 2-ExpSpace, even with further binary
relations. We have read this preprint but not checked it. If it holds, L∥ is decidable, and the border is sharp: a partial order alone is decidable, a partial order with an inherited disjointness is not.
Our undecidability proof does not contradict this: it needs to tell overlap from disjointness, and L∥ cannot.

### The whole landscape

| Logic | Relations | Concept satisfiability |
|---|---|---|
| ALCI, without spatial relations | arbitrary roles | PSpace-complete; ExpTime-complete with TBoxes |
| ALCI_RCC1 | one relation | decidable, NP-complete (it is S5) |
| ALCI_RCC2 | {DR, O} | decidable, NP-hard and in PSpace |
| ALCI_RCC3 | {DR, ONE, EQ} | decidable, NP-hard |
| **ALCI_RCC5 without `∀PO`** | the five relations | **decidable** (this project) |
| **ALCI_RCC5** | {DR, PO, EQ, PP, PPI} | **undecidable**, also in finite models (this project) |
| ALCI_RCC8 | eight relations | undecidable, also in finite models (Lutz & Wolter 2006) |

---

## Part 3 — How it was found, by whom, and what we learned

From 28 March to 26 December 2026 fourteen AI models from two companies worked on this question, one after the other and against each other. For most of that time they tried to prove the wrong answer.

### Is this a first?

For its domain we believe so. **To our knowledge, this is the first time that AI systems have settled an open question about the decidability of concept satisfiability in a description logic.** It is not a small one:
it was open in print since 2003, and Lutz and Wolter counted this group of problems among the most intriguing ones that their work left open.

The restriction to description logics and to satisfiability is needed. AI systems had found undecidability proofs in other areas before: for
[trinomials in polynomial ideals](https://arxiv.org/abs/2608.31162) (August 2026), for Medvedev's logic, in two independent papers ([1](https://arxiv.org/abs/2609.11576), [2](https://arxiv.org/abs/2609.13359); September),
for [modal dependence logics](https://arxiv.org/abs/2611.21287) (November), and for [unification in the modal logic K](https://arxiv.org/abs/2612.01898) (December; K is a variant of the description logic ALC, but the problem is a
different one).

**Closest to our work is [the preprint on two-variable logic](https://arxiv.org/abs/2612.26503)** named above, ten days older than our result: its author states that its main results, one of decidability and one of
undecidability, originated with AI systems. An AI system also contributed ideas to a proof that [no algorithm can tell which modal logics of a certain kind are decidable](https://arxiv.org/abs/2611.11199) (November).

The claim has three reservations: our search, of 26 and 27 December 2026, was limited; no human expert has confirmed the proof; and the thesis named in Part 1 states the theorem.

### Who did what

Michael Wessel's own summary: "mostly, the models did the hard and ingenious work". The record agrees, and it also shows where the human side made the difference.

**The human**

| Contribution | Where to see it |
|---|---|
| The logic, the question, the grid models and the coincidence obstruction | [report7](papers/report7.pdf), 2002/2003 |
| The conjecture that the concepts without `PO` are decidable, in PSpace, because `PO` is then always available as a "wild card". The decidability is now a theorem, and the proof uses this idea; the PSpace bound is open | [report7](papers/report7.pdf), §4.4.1; the reason as he gave it in December 2026 |
| The split-forest picture, with the rule that disjointness is passed down to all parts, which is also in the normal form proved later | [whiteboard, 7 April](papers/20260407_062616.jpg) |
| "We can encode a counter in each 'track'", on 1 April. Two counters on two chains, almost nine months before the proof. It came up in a discussion of ALCI_RCC8. A model objected that they would have to be synchronized, and the idea was dropped | [log](CONVERSATION.md), Part 16 |
| The idea to collapse a chain of equal types into one node, from which the first decidable fragment grew | log, Part 24 |
| Stopping a loop. "It seems we are not making enough progress in the right direction", after four failed repairs in a row. He then asked a different model for a different design, and that one worked | log, Part 52 |
| Corrections from his own older work: infinite models without `∃PP`, ALCI_RCC3 as a fragment, the tableau of his dissertation as a reference reasoner | log, 11 November; [`ERRATA.md`](ERRATA.md), E4, E5 |
| The rules: fresh reviewers, often from another company; test before formalizing; no claim beyond the evidence; everything in public | throughout |
| The request to a new model in December to re-examine the whole project, and the question how the two chains are synchronized | log, 26 December |

**The models**

| Model | Main contribution |
|---|---|
| Claude Opus 4.6, 4.7 | March to May: the first attempts and their retractions; the cover-tree and comparison reasoners |
| Claude Opus 4.8 | May to August: a review that broke the main argument; the first stage of the Lean proof for the `∀PO`-free fragment |
| GPT-5.4, GPT-5.4 Pro | the theory of split-forest models and of the cover-tree tableau; the review whose objection led to the "PO gap" |
| GPT-5.5 | most of the repaired decidability manuscripts from May to July, and many of the reviews that broke them |
| Claude Fable 5 | July: reviews and repairs, and certificates in Lean. October: the Lean proof of Astra 6's theorem |
| GPT-5.6 Pro, GPT-5.6 Sol | the set representation of RCC5 models; the **cone scheme**, the design that made the fragment provable |
| Claude Opus 5 | August and September: the completed Lean proof that the `∀PO`-free fragment is decidable, and the paper about it |
| Astra 6 | an audit of the fragment without findings; the fragment 𝒟 |
| Claude Fable 5.2 | the bridge to two-variable logic; the discovery that a cited theorem had been withdrawn; the reference reasoner |
| **Claude Opus 5.6** | **the undecidability proof**, its Lean version, and the December revision of all documents |
| Astra 6.3 | the review of that proof, with its own Lean files; the two-variable version; the pointer to Gabrielli's thesis |

A draft by Microsoft Copilot, from May, is in the repository as well.

### The evidence

Who had which idea is usually impossible to reconstruct afterwards. Here much of it can be looked up, and we invite others to study it.

- **[CONVERSATION.md](CONVERSATION.md)**, about 9,000 lines: prompts, answers, wrong turns and decisions, with dates.
- **The git history**, about 1,200 commits on 82 days. All but 16 commit messages name the model that made the commit:
  `git log --date=short --format='%h %ad %s [%(trailers:key=Co-Authored-By,valueonly,separator=%x2C)]'`
- **The failures**: [`OUTDATED.md`](outdated/OUTDATED.md) for abandoned proofs, [`ERRATA.md`](ERRATA.md) for published statements that were wrong, and more than twenty review reports in [`papers/`](papers/), kept as they were written.

The limits of this record: the log follows the sessions closely up to 6 August; the three weeks after that were reconstructed from the git history, and the later entries are summaries. The models kept it themselves. The OpenAI
models worked outside the repository, so their work appears as manuscripts and reviews and not as commits. And the number of commits does not measure the weight of a contribution. The undecidability proof is one of the
last.

### Lessons learned

1. **Work on the negation too.** For eight months nearly all effort went into proving decidability. When a reduction failed, we counted it as evidence for decidability. When a decidability proof failed, we called it a gap to be repaired.
2. **When you drop an idea, write down what exactly was shown to be impossible.** The counter idea was dismissed twice in April, each time in a sentence or two about one particular encoding. After that we find no mention of it until December.
3. **A gap that keeps coming back in the same place is a message.** Ten reviews in a row found a defect in the decidability proof, and the same kind of gap kept returning. We recorded it as a property of our proofs. It was a property
   of the logic.
4. **If one operator breaks every algorithm, try to compute with it.** `∀PO` stopped every decision procedure. We asked how to cope with it, and not what it can say.
5. **Fresh reviewers find what the author cannot see, but they answer only the question they are asked.** The question was almost always whether the proof is correct. One
   packet in July listed an undecidability construction as the third of four targets. In August GPT-5.6 Sol named an undecidability reduction as the next step if its own plan failed, and in October Astra 6 wrote that the
   evidence favoured neither answer. Nobody followed this up.
6. **If the third repair fails, change the design, or change the model.** An assistant deep in a design does not notice that it is going in circles. The human did.
7. **Trust the machine check and not the tone.** Fluent text was wrong many times. No theorem checked in Lean turned out to be false, but some said less than we claimed, and it was our descriptions that had to be withdrawn.
   The certificate theorem of July had a premise that one test with our oldest example of an infinite model would have refuted. Nobody ran it until December.
8. **Read the old papers again, including your own.** Lutz and Wolter had settled ALCI_RCC8 in 2006, and we had misread it. A theorem we cited had been withdrawn. Several "new" observations were in the 2003 report, and so was the conjecture that the concepts without `PO` are decidable ([`ERRATA.md`](ERRATA.md), E8).
9. **Good infrastructure outlives a wrong goal.** The definitions and the normal form had been built for the opposite answer. They let the final proof be formalized, reviewed and published within a day.

More on this is in Section 9 of the [overview](papers/overview_arxiv.pdf), "On agentic AI usage".

### The approaches that failed, and the two that did not

Each approach has a page in [`approaches/`](approaches/README.md) with links to its manuscripts and tests. All of them aimed at a decision procedure for the full logic, which cannot exist. Two led to the decided fragments.

- [Cone scheme](approaches/ConeScheme/Overview.md): **the one that worked**, for the `∀PO`-free fragment and for 𝒟.
- [Finite models and the two-tier quotient](approaches/FiniteModel_TwoTier/Overview.md): the first argument for the `∀PO`-free fragment.
- [Split forest](approaches/SplitForest/Overview.md): the picture of the models, which survives in the cone scheme.
- [Tableaux](approaches/Tableaux/Overview.md) · [certificates by hand](approaches/NoAutomataCertificate/Overview.md) · [tree automata](approaches/Automata_Parity/Overview.md) ·
  [certificates in Lean](approaches/Lean_F6/Overview.md) · [regular covers](approaches/RegularCovers/Overview.md), which gave the normal form.

---

## Reasoners, and a GIS example spanning 23 years

Three programs in [`src/`](src/) search for models or refutations. None decides the full logic, and none can.

| Program | What its answers are worth |
|---|---|
| [`midelora_tableau.py`](src/midelora_tableau.py), the **reference reasoner**: the tableau of Wessel's dissertation (2008), with `EQ` as identity | sound and complete by a [proof on paper](papers/midelora_calculus/README.md) (not reviewed). It gives up with `UNKNOWN` at a size limit, which must happen for concepts that have only infinite models |
| [`cover_tree_tableau.py`](src/cover_tree_tableau.py) | incomplete: it rejects some satisfiable concepts ([`ERRATA.md`](ERRATA.md), E2). Until 18 April 2026 it also accepted some unsatisfiable ones (E3); none is known since the repair |
| [`alcircc5_reasoner.py`](src/alcircc5_reasoner.py) | for comparison only: it wrongly rejects some satisfiable concepts with cycles |

They agree on a test suite of 911 concepts.

In 2003 a prototype computed the concept hierarchy of a small geographical example ([report7](papers/report7.pdf), Figure 6). In 2026 `cover_tree_tableau.py` computed it again, and all 21 subsumptions are the same.

<p align="center">
  <img src="papers/report7_figure6_taxonomy.png" width="560" alt="GIS concept hierarchy, 2003 original (report7 Figure 6)">
</p>
<p align="center"><em>2003</em></p>
<p align="center">
  <img src="papers/gis_taxonomy_reasoner_2026.png" width="720" alt="The same hierarchy recomputed in 2026">
</p>
<p align="center"><em>2026. Boxes with a thick border are individual places. Hamburg (a German city at a river) and Alster (a German river that flows into a lake) have two parents each.</em></p>

## Check it yourself

**The undecidability proof**, in about 20 seconds. It needs Lean 4.33.1 and no libraries. The second script tests the construction on small machines.

```
cd papers/undecidability
sh lean/build.sh
sh checks/run.sh
```

**The Lean development**, in about a minute ([`LEAN.md`](LEAN.md) describes all nine files):

```
cd formal
L="elan run leanprover/lean4:v4.33.1 lean"
$L -o POFreeLift.olean POFreeLift.lean                 # the decided fragments
LEAN_PATH=. $L -o PosetBridge.olean PosetBridge.lean   # the bridge to two-variable logic
LEAN_PATH=. $L -o Undecidable.olean Undecidable.lean   # the undecidability proof
LEAN_PATH=. $L FragmentCheck.lean                      # it lies outside the decided fragments
$L -o Round19Transport.olean Round19Transport.lean     # the certificate checker of July
LEAN_PATH=. $L FiniteCertificates.lean                 # what that checker cannot do
```

**The reasoners** (Python 3, no dependencies):

```
cd src
python3 midelora_tableau.py          # reference reasoner, a few examples
python3 cover_tree_tableau.py        # cover-tree tableau, built-in tests
python3 stress_test_cover_tree.py    # the 911 concepts
python3 gis_taxonomy.py              # the GIS example
```

**The papers:** `cd papers`, then `pdflatex overview_arxiv.tex` three times.

## Where to find what

| | |
|---|---|
| [`papers/`](papers/README.md) | the papers and explainers named above, all older manuscripts, and the reviews. [Its index](papers/README.md) says which are current. The older ones are left as they were written; where they call the full logic open or decidable, they are out of date |
| [`formal/`](formal/) · [`LEAN.md`](LEAN.md) | the Lean files, and their history |
| [`src/`](src/) | the reasoners |
| [`verification/python/`](verification/python/) | about 100 small programs (`wp7` to `wp143` and a few older ones) that test single claims |
| [`approaches/`](approaches/README.md) | one page per approach |
| [`CONVERSATION.md`](CONVERSATION.md) | the log |
| [`ERRATA.md`](ERRATA.md) | corrections of published statements |
| [`outdated/`](outdated/README.md) | superseded material, kept as a record: the status reports of March to November 2026, abandoned proofs, and the design notes of the fragment's Lean proof |

## Author

Michael Wessel (miacwess@gmail.com) introduced the ALCI_RCC family in the first phase of his doctoral work, at the University of Hamburg (DFG project "Description Logics and Spatial Reasoning", grant NE 279/8-1), where the
question studied here was left open. He completed his doctorate in 2008 at Hamburg University of Technology, on the practical side: ontology-based information systems and the MiDeLoRa reasoner, whose tableau is the reference
reasoner of this repository. The mathematics in this repository was developed by the AI systems named above under his direction.
