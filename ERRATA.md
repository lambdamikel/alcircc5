# Errata

Corrections to statements this repository has published. Newest first.

History is not rewritten: `CONVERSATION.md`, the dated status paragraphs of
`CLAUDE.md`, archived reviews and frozen submissions keep their text and are
corrected by later entries. Live documents (the README, the two papers, the
slides, the explainers, the approach pages) are corrected in place.

---

## 2026-12-27

### E10. "Two-variable logic over a partial order alone is still open" and "the technique is, to our knowledge, new" — both overtaken by a preprint of 16 December 2026 that we had not seen

*Found on 27 December by a literature search, one day after the publication of the undecidability proof.*

**What we said.** That the satisfiability of two-variable logic over a single partial order, and with it of our fragment L∥, is open. And that the way in which the undecidability proof
stores its counters is new as far as we know: one region has a position on two unrelated chains, colours modulo 5 make each step exact, and one overlap carries both positions along.

**What is true.** Jakub Michaliszyn (University of Wrocław), *Satisfiability in Two-Variable Logic with Transitivity and Transitive Closure*, [arXiv:2612.26503](https://arxiv.org/abs/2612.26503), 16 December 2026, announces two theorems.

1. Two-variable logic with one transitive relation is **decidable**, in 2-ExpSpace. If the proof holds, two-variable logic over a partial order is decidable, and by the [poset bridge](papers/poset_bridge/README.md) so is all of L∥.
2. Two-variable logic with a relation and its reflexive transitive closure is **undecidable**. That proof has the central idea of ours: elements with positions on two axes, a window of three neighbouring positions on each, colours modulo 5, and one
   shared element that carries both coordinates. It encodes a tiling of the plane where ours encodes a counter machine, and it uses paths where ours uses the relations of RCC5.

It is ten days older than our proof, and the two were found independently. We have read the preprint and not found an error, but we have **not checked** it, and it has not been peer-reviewed as far as we know. Our texts
therefore say "announced", not "decidable".

**Where it stood.** The README, the overview, the fragment paper, the slides, the paper and the explainer on the undecidability, the explainer on the fragment, `WHY_ITS_HARD.md`, `LEAN.md`, `papers/undecidability/README.md`, `papers/poset_bridge/README.md` and `approaches/RegularCovers/Overview.md`: all
corrected. The open letter of 11 November and the entries of the log are left as they were; they were right when they were written.

**What it changes.** Nothing in the two main results or in the Lean files: the undecidability proof needs the disjointness relation, which a partial order alone does not have. If the preprint is right, the border between the two is sharp. The claim about the
technique is now limited to RCC5. The claim to be the first case of its kind in a description logic stays, with this preprint named beside it, because its author states that its main results originated with AI systems.


### E9. "The even-odd chain first appears in the DL 2001 paper, which Lutz and Wolter cite", and "three to four years before Lutz and Wolter" — false; it is the DL 2002 paper, and it was two years

*Found when Michael Wessel asked how the grid encoding of Lutz and Wolter is related to the one in his report. He remembered the right paper.*

**What we said.** The note `papers/LRCC8_vs_ALCIRCC8.tex` said that the chain of `even` and `odd` regions, which tells direct from indirect successors in RCC8, first
appears in Wessel's paper at the Description Logic workshop of 2001. Lutz and Wolter cite that paper, so the note made it look as if they had passed over something in a paper
they cite. The note and the overview also said that Wessel's work was "three to four years" earlier.

**What is true.** The DL 2001 paper does not contain the chain. The DL 2002 paper ("On Spatial Reasoning with Description Logics", April 2002) contains it, together with the binary counter and
the decidability of ALCI_RCC1, ALCI_RCC2 and ALCI_RCC3. The report of 2003 adds the lower bounds, the grid and the coincidence obstruction. The first version of the Lutz–Wolter paper is from 2004 (AiML 2004), and the
journal version is from 2006. Neither version cites the paper of 2002 or the report of 2003. Their proof takes a different route and does not depend on that work.

**Where it stood.**

| place | state |
|---|---|
| `papers/LRCC8_vs_ALCIRCC8.tex` | corrected (its main claim was already withdrawn, see E6) |
| `papers/overview_arxiv.tex` | corrected; the paragraph on priority now names the paper of 2002 |
| `papers/dl2026_abstract_ALCIRCC5.tex` ("three to four years") | **not corrected** — a frozen submission |
| `CONVERSATION.md` (14 September 2026, addendum 3) | history; corrected by the entry of 27 December 2026 |

---

## 2026-12-26

### E6. "The decidability of ALCI_RCC8 remains open" and "the undecidability of L_RCC8 does not transfer to ALCI_RCC8" — false; ALCI_RCC8 was shown undecidable in 2006

*Found by Claude Opus 5.6 while writing up the undecidability of ALCI_RCC5.*

**What we said.** The note `papers/LRCC8_vs_ALCIRCC8.tex` (April 2026) argues that Lutz and Wolter's undecidability proof needs the geometry
of regular closed sets in the plane and does not carry over to the composition-table semantics. The README, the overview, the slides and `CLAUDE.md` listed ALCI_RCC8 as open.

**What is true.** Lutz and Wolter prove undecidability for a range of classes of models. One of them, `RS`, consists of *all* structures that satisfy the RCC8 composition
table with equality as identity. That is the semantics of ALCI_RCC8, and Corollary 6 of their paper (LMCS 2(2:5), 2006) names it. The direction of
their proof that leads from a model to a tiling (Lemma 8) uses the composition table only. Our note had restricted their theorem to models over ℝⁿ and then argued
against a transfer that was not needed. Corollary 20 is the finite version. The formula printed for it keeps conjuncts that force an
infinite chain, such as their (5.13); this looks like an oversight, and the finite statement also follows from the RCC5 result.

**Where it stood.**

| place | state |
|---|---|
| `papers/LRCC8_vs_ALCIRCC8.tex` | erratum box on page 1; the text is left as it was |
| `README.md` (status; the table of logics) | corrected |
| `papers/overview_arxiv.tex`, `papers/talk_ALCIRCC5.tex` | corrected; both were reworked on 26 December 2026 |
| `CLAUDE.md` | corrected by the status paragraph of 2026-12-26 |
| `CONVERSATION.md` | history; corrected by the entry of 2026-12-26 |
| the PDFs inside the release tags | **not corrected** — the tags predate this |

**What it changes.** The comparison of the two constructions in that note, and its account of what Wessel's report did first, are not affected. Its Proposition 5, the
remark after it and its conclusion on ALCI_RCC8 are wrong. The error is the one of E3 and E4 again: a statement about a paper that is in this repository, made without reading the theorem in full.

### E7. "The premise of the conditional theorem is open", "it is exactly F6 and W2′" — it was false from the start; accepted certificates describe finite models

*Found the same evening by a reader (Claude Opus 5.6) in an audit of the documents, and checked in Lean.*

**What we said.** From July to December 2026, that `decidableSat_of_finScheme` (`formal/Round19Transport.lean`) reduces the decidability of the full logic to one open premise: that
every satisfiable concept has, on some computable list, a certificate that the fixed checker `finAcceptB` accepts. The comments in the file say that this premise is exactly F6 together
with W2′. After the undecidability proof we said that no *computable* list can satisfy it, and that it is not known which step towards it is false.

**What is true.** The checker reads a finite plan and looks for witnesses only among the elements which that plan creates. So an accepted certificate describes a **finite** model. The
logic has satisfiable concepts with infinite models only, for example `∃PP.⊤ ⊓ ∀PP.∃PP.⊤`. For them no certificate is accepted, and the premise is false for **every** list,
computable or not. This needs no undecidability proof. Lean: `finAccept_finite_model`, `cinf_never_accepted`, `finScheme_premise_false` and, for the older formulation of the premise,
`completenessObligation_false`, all in [`formal/FiniteCertificates.lean`](formal/FiniteCertificates.lean). The step to infinite unfoldings had been planned in July and was never built.

**Where it stood.** The overview, the slides, `LEAN.md`, the README, the page on the Lean line and comments in `formal/Round19Transport.lean`: corrected. `CLAUDE.md` before its entry of that day, `CONVERSATION.md`, `outdated/` and the
PDFs inside the release tags: not corrected, except by this entry.

**What it changes.** No theorem: the conditional is correct, and so is the soundness of the checker. But it could never have led to a decision procedure, and what we called its missing
half, F6 and W2′, would not have supplied it. Whether F6 itself is true remains undetermined. The undecidability proof and the decided fragments do not use any of this; the
certificates of the fragment (`formal/POFreeLift.lean`) do describe infinite models. Two cold reviews of the Lean development, in July, had looked at this premise and
did not see it. One test with the project's oldest example of an infinite model would have shown it.

### E8. "Lutz and Wolter are the one place anyone gestured at" a decidable fragment without PO — false; Wessel conjectured it in 2003

*Found the same evening by a reader (Claude Opus 5.6) in an audit of the documents.*

**What we said.** The slides called a sentence of Lutz and Wolter (2006) about dropping `PO` "the one place anyone gestured at this", meaning a decidable fragment without `∀PO`. The overview
and the fragment paper said that the restrictions in §5.3 of the 2003 report ([report7](papers/report7.pdf)) are "strictly stronger than ∀PO-freeness" and work by restoring the finite model property.

**What is true.**

* §4.4.1 of report7 (p. 37), three years before Lutz and Wolter: "However if we consider the 'PO-free fragment' of ALCI_RCC5 it becomes reasonable to conjecture that this logic should be in PSPACE
  and be therefore PSPACE-complete." §4.4.2 has the analogous conjecture for ALCI_RCC8 without `PO` and `EC`, with EXPTIME. The report does not define "PO-free".
  Michael Wessel, asked on 26 December 2026, meant concepts in which `PO` does not occur at all, so that `PO` is always available as a "wild card" for a pair of regions. These concepts are a part of our
  ∀PO-free fragment. So the certified theorem confirms the decidability that he conjectured in 2003. It allows more (`∃PO`), and it does not give the PSPACE bound, which remains open. The conjecture for ALCI_RCC8 is not touched by our results.
* The two restrictions of §5.3 apply to all roles, but they allow `∀PO`. So neither they nor ∀PO-freeness contains the other. The report offers them as ideas, without a proof, and claims the finite model property
  only for a restriction of another logic, ALCRP(D).

**Where it stood.** The slides, the overview (§4.4) and the fragment paper (related work): corrected. The PDFs inside the release tags: not corrected.

**What it changes.** No theorem. The conjecture belongs to the 2003 report, and so does the idea of giving up `PO`; the proof is new as far as we know. This is the third item of this kind after E4 and E5.

### The full logic: superseded, not wrong

Until this day the documents said that the decidability of ALCI_RCC5 was open. It is undecidable ([`papers/undecidability/`](papers/undecidability/README.md)).
Some went further, and those were wrong: the abstract submitted to DL 2026 ([`papers/dl2026_abstract_ALCIRCC5.pdf`](papers/dl2026_abstract_ALCIRCC5.pdf)) and
several manuscripts of spring and summer 2026 claim that the logic is decidable, and for months the project called this claim "strongly supported, not certified". The claim is false. The
manuscripts are kept as they were written. The overview, the fragment paper, the explainers, the slides, the README, `LEAN.md` and the pages in `approaches/` were revised on 26 December.
The documents should also have named Nicoletta Gabrielli's thesis (University of Verona, 2009), whose Theorem 4.11 states the undecidability of both
ALCI_RCC5 and ALCI_RCC8; it was unknown to the project until the review of 26 December 2026. How its proof relates to ours is discussed in Section 6 of the paper.

---

## 2026-11-11

Found in one outside session (Claude Fable 5.2, at Michael Wessel's request).
Details and machine checks: [`papers/poset_bridge/`](papers/poset_bridge/README.md).
**No Lean-certified result is affected by any of these items.**

### E1. "Two-variable logic with one transitive relation is decidable" — a withdrawn theorem, cited as standing

**What we said.** That FO² with one transitive relation is decidable
(Szwast & Tendera, STACS 2013), so that a two-copy encoding of the full logic
"lands near a decidable logic".

**What is true.** The authors withdrew the 2013 claim in 2018
(arXiv:1804.09447). Decided are only the fragment whose existential quantifiers
are guarded by the transitive relation (2-NExpTime) and *finite* satisfiability
(Pratt-Hartmann, Math. Log. Quart. 2018). General satisfiability is open, also
for a single partial order, where it is conjectured decidable (Marzec & Tendera,
J. Logic Comput. 2026).

**Where it stood.**

| place | state |
|---|---|
| `papers/overview_arxiv.tex`, conclusion | corrected |
| `papers/talk_ALCIRCC5.tex`, the first-order-fragments slide ("FO² + 1 transitive rel.: decidable") | corrected in the re-sync of the same day; the first pass had missed it |
| `papers/pofree_fragment_arxiv.tex`, related work and discussion | corrected |
| `CONVERSATION.md`, closing entry of 2026-09-14 | history; corrected by the 2026-11-11 entry |
| `papers/gpt-5.6-latest-overview-paper-review-and-recommendation/` (where the sentence came from) | archived unmodified; erratum in that folder's README |
| the PDFs inside tag `release-2026-09-14` | **not corrected** — the tag predates this |

**What it changes.** No theorem used it. It was offered as a lead for future
work, and as a lead it is withdrawn. The actual relationship runs the other
way: a syntactic fragment of ALCI_RCC5 *is* two-variable logic over strict
partial orders with unary predicates (`poset_bridge`, `patsys_to_rcc5` in
`formal/PosetBridge.lean`), so the full logic contains the unary case of that
open problem.

### E2. "No verdict of the cover-tree tableau has ever been shown wrong" — false; the tableau is incomplete

**What we said.** That no verdict of `src/cover_tree_tableau.py` had been shown
wrong; and, in the tableau paper, that its "key insight" justifies checking only
`DR`/`PO` between two horizontal witnesses of one node.

**What is true.** The concept

```
K2 = ∃PO.(A ⊓ ∀PO.¬B ⊓ ∀DR.¬B) ⊓ ∃PO.(B ⊓ ¬A)
```

is satisfiable (`r = {1,3}`, `a = {1,4}`, `b = {1,4,5}`; `k2_sat`, Lean-checked)
and the tableau answers **UNSAT**. Two `DR`/`PO` witnesses of one node need not
be siblings of each other; they can be nested, and `K2` forces that. The
tableau is **incomplete**. No wrong SAT answer is known for the code as
repaired on 18 April 2026 (see E3 for what was shown before that).

**Where it stood.**

| place | state |
|---|---|
| `README.md` (status entry of 2026-09-14; reasoner section) | corrected / marked superseded |
| `papers/overview_arxiv.tex` (five places) | corrected |
| `papers/talk_ALCIRCC5.tex` (one slide) | corrected |
| `papers/cover_tree_tableau_ALCIRCC5.tex` (abstract's "key insight"; the sibling check) | erratum box on page 1 and a note at the step |
| `papers/why_po_free_decidable.tex` ("two independent decision procedures") | corrected to "reasoners" |
| `approaches/Tableaux/Overview.md` | corrected |
| `approaches/FiniteModel_TwoTier/Overview.md` and `papers/overview_arxiv.tex` §"finite models" ("two independent decision procedures"); the docstring of `wp87` | corrected in the re-sync of the same day; the first pass had missed them |
| `src/cover_tree_tableau.py` | **default not changed**; the defect is documented in its header. An experimental repair is behind `check_satisfiability(C, nested_witnesses=True)` (`wp138`) |
| `CLAUDE.md`, status paragraph of 2026-09-14 | history; superseded by the 2026-11-11 paragraph |
| the PDFs inside tag `release-2026-09-14` | **not corrected** — the tag predates this |

**What it changes.**

* The wrong direction is UNSAT. Subsumption is tested as unsatisfiability, so a
  subsumption verdict of the tableau is evidence only where something
  independent agrees with it.
* Wherever the tableau served as the reference verdict in a probe, agreement on
  UNSAT cases weighs less than it was taken to.
* These statements remain true **as stated**: the 911-case suite has zero
  mismatches with the oracle (the suite does not contain the pattern); the
  tableau reproduces the 2003 GIS taxonomy edge for edge; `wp87`'s 244
  ∀PO-free concepts show zero mismatches. The last is also unaffected in
  substance: this failure needs a `∀PO` between the two witnesses, and without
  one `PO` is always admissible between them.
* Admitting `PP`/`PPI` in the pairwise check would not repair the tableau:
  three witnesses can be forced into a cycle `a ⊂ b ⊂ c ⊂ a` that no pairwise
  test sees (`ccyc_unsat` is the vertical version). The experimental repair
  therefore checks the witnesses of each node jointly. It removes this wrong
  verdict and changes no verdict of the 35 built-in tests or the 911-case
  suite; that is evidence, not a proof. A terminating procedure that is sound
  and complete for the full logic would decide the open problem of E1, so no
  patch makes the tableau a decision procedure. *(Since 26 December 2026 it is
  known that no such procedure exists.)*

### E3. "Until November 2026 no verdict of the tableau had been shown wrong" — false; wrong SAT answers were shown in April 2026

*Found the same day, while the documents were being re-read after E2. It
corrects E2's own correction.*

**What we said.** From 2026-09-14: that no verdict the cover-tree tableau has
returned, "before or after the fix", has ever been shown wrong, and that its
April gap was latent, found by code review, and "changed no verdict". On
2026-11-11, in correcting E2: that "until November 2026 no verdict of the
tableau had been shown wrong", and that its SAT answers "remain unrefuted".

**What is true.** There were two events in April 2026, and those sentences
describe only the first.

* **11 April.** The cross-interaction check was generalized from singleton
  compositions to all compositions. It changed none of the 911 verdicts. This
  is the "latent gap".
* **18 April.** A review by Claude Opus 4.7
  ([`review_paper/`](review_paper/review_cover_tree_tableau.pdf)) showed that
  the tableau as then committed answered **SAT on twelve unsatisfiable
  concepts**: `∃R₁.∃R₂.A ⊓ ⨅ { ∀R.¬A : R ∈ comp(R₁,R₂) }` for every pair with
  `R₂ ≠ inv(R₁)`, the simplest being `∃PP.∃PP.A ⊓ ∀PP.¬A`. It was repaired the
  same day (the role-path check CT5), the reviewer attacked the repair and
  withdrew the claim for the repaired code. The 911-case suite showed zero
  mismatches before and after.

So the tableau has been shown wrong in **both** directions: wrong SAT answers in
April (repaired), a wrong UNSAT answer in November (`K2`; not repaired by
default). The accurate sentence is: *since the repair of 18 April 2026 no wrong
SAT answer is known.*

The April review was recorded when it happened — in `CONVERSATION.md`
(18 April), in `OUTDATED.md`, and in the tableau paper itself (§3.6). The
September sentence was written from the 11 April entry alone, and the November
correction repeated it.

**Where it stood.**

| place | state |
|---|---|
| `papers/overview_arxiv.tex` (§ reasoners; status section; conclusion; the record of errors in § agentic) | corrected |
| `papers/talk_ALCIRCC5.tex` ("fixed without changing a verdict") | corrected |
| `papers/why_po_free_decidable.tex` (the cross-validation paragraph) | corrected |
| `README.md` (reasoner section; status entry of 2026-11-11) | corrected |
| `ERRATA.md`, E2 ("No wrong SAT answer is known") | qualified in place |
| `papers/cover_tree_tableau_ALCIRCC5.tex`, erratum box | qualified |
| `approaches/Tableaux/Overview.md`; `papers/poset_bridge/README.md` §6 | corrected |
| `README.md` (status entry of 2026-09-14); `CLAUDE.md` (paragraph of 2026-09-14); `CONVERSATION.md` | history; superseded by this entry |
| the PDFs inside tag `release-2026-09-14` | **not corrected** — the tag predates this |

**What it changes.** No theorem. It changes how much the tableau's agreement
with anything is worth: twice now a suite with zero mismatches has missed a
defect of the tableau, once an unsoundness and once an incompleteness. For a
verdict that has to be trusted, use the reference reasoner
(`src/midelora_tableau.py`), whose SAT answers come with a checkable model and
whose UNSAT answers rest on a completeness proof — a paper proof, unreviewed.

### E4. "The known infinity axioms all ask for a proper part or a proper superpart" — false since 2003

*Pointed out by Michael Wessel on the evening of the same day, on reading the
re-synced documents.*

**What we said.** In the note on the poset bridge, and from there in the
overview, the slides, the explainer, `WHY_ITS_HARD.md`, the README and the open
letter: that the spiral is the first infinity axiom for this logic that asks
for no proper part and no proper superpart, or that the possibility was new in
November 2026.

**What is true.** Wessel's 2003 report (report7, §5.2 and Figure 12) gives

```
∃DR.⊤ ⊓ ∀DR.( ∃PO.∃DR.C ⊓ ∀PO.¬C ⊓ ∀DR.¬C )
```

which mentions neither `PP` nor `PPI`, in existentials or universals, and has
only infinite models; the report says so in as many words, against its own
earlier conjecture. The mechanism is the one the spiral uses: where
composition leaves a choice, here `comp(PO,DR) = {DR,PO,PPI}`, universals
exclude all but the nested option, and `comp(DR,PPI) = {DR}` makes the pattern
repeat. The reference reasoner finds no model of this concept on up to seven
nodes.

What is new about the spiral is narrower: it lies inside the fragment L∥, so it
never separates `PO` from `DR` and does not use the downward closure of `DR`;
the direction of the nesting it forces is not fixed by the table; and its
infiniteness is checked in Lean.

**Where it stood.**

| place | state |
|---|---|
| `papers/overview_arxiv.tex` (§7.8 and four other places) | corrected; the 2003 concept is now stated and credited, and the spiral has a figure |
| `papers/pofree_fragment_arxiv.tex` §7.5; `papers/talk_ALCIRCC5.tex` (the November slide); `papers/why_po_free_decidable.tex` | corrected |
| `WHY_ITS_HARD.md`, `README.md` | corrected |
| `outreach/open_letter_two_variable_logic_2026-11-11.md` ("Until now every infinity axiom I knew …") | corrected |
| `papers/poset_bridge/README.md` §5 | marked in place |

**What it changes.** No theorem. It removes a novelty claim, and it is the
second time in one day that a statement about this project's own record was
written without reading the record: the report is in the repository.

**A credit corrected at the same time.** The documents credited the spiral to
Marzec & Tendera alone. The five-predicate infinity axiom at its core is
already in Szwast & Tendera (J. Log. Comput. 2019, Section 5, Corollary 5.2);
Marzec & Tendera name it and build on it. Neither the spiral nor that axiom is
a concept of this project: the project's own contribution is the reading in
RCC5 and the Lean proof.

### E5. "The first decided slice in which a `∀PO` constraint can change the answer" — not the first; ALCI_RCC3 (2003) is one

*Found the same evening, when Michael Wessel asked how his coarser logic
ALCI_RCC3 relates to all this.*

**What we said.** On 2026-10-08, of the PO-erasure fragment 𝒟: "the first
decidable slice containing `∀PO`". On 2026-11-11, of the slice imported through
the poset bridge: "the first decided slice in which a `∀PO` constraint can
change the answer".

**What is true.** ALCI_RCC3 merges `PO`, `PP` and `PPI` into one relation,
`ONE`. Read `ONE` as a defined role of RCC5; then an ALCI_RCC3 concept is
satisfiable iff its translation is satisfiable in ALCI_RCC5. One direction
merges the three relations of a model. The other uses that the RCC3 table
constrains no triple of distinct regions, so an RCC3 model is an arbitrary
graph of `ONE` and `DR` edges, and that every `{PO,DR}`-labelled graph is an
RCC5 structure. So ALCI_RCC3 — decided in report7, §4.3, through two-variable
logic with equality — is a decided slice of ALCI_RCC5, the oldest, and in it
`∃ONE.A ⊓ ∀ONE.¬A` is unsatisfiable while erasing its `∀PO` conjunct makes it
satisfiable. The argument is elementary and is supported by `wp140`; it is not
formalized and not reviewed.

So 𝒟 is the first *certified* slice containing `∀PO`, and its `∀PO`
constraints are vacuous; the imported slice is a second decided slice in which
`∀PO` matters, and the first that keeps the part-of order visible.

**Where it stood.** The fragment paper §7.5, the slides, `WHY_ITS_HARD.md`, the
README (the entry of 2026-11-11, corrected; the entry of 2026-10-08, marked),
`LEAN.md`, the cone-scheme page, the bridge note (marked), and the open letter:
corrected. The overview said "first certified", which stands, and now has a
paragraph on ALCI_RCC3.

### Checked and found not to need correction

* **The certified results.** The ∀PO-free fragment, the PO-erasure fragment 𝒟,
  the RCC5 normal form, the set-semantics equivalence, the soundness pipeline
  and the conditional reduction are Lean theorems. `formal/PosetBridge.lean`
  imports the certified artifact and builds against it.
* **F6 and the conditional reduction for the full logic.** Untouched. Not
  tested: whether the certificate format of `formal/Round19Transport.lean`
  admits a certificate for the new infinity axiom (`spiralConcept`), whose
  models are infinite without any `∃PP`/`∃PPI`. That is a natural next test, and
  it is open. *(26 December 2026: settled. It does not, since accepted
  certificates describe finite models; see E7.)*
* **The claims about infinity.** "No finite model property" is stated with a
  `PP`-tower as its example, never as the only source. *(This entry called the
  spiral "a second source". The 2003 report already had one without `PP` or
  `PPI`; see E4.)*
* **The design record's own retractions** (`ASSEMBLY_DESIGN.md` §67–§68, from the
  cold review of the mixed quadrant) were already made. One in-place marker was
  missing, at §51.1, and has been added.

### Not in the repository's hands

* Nothing here has been posted to arXiv, and the DL 2026 abstract was rejected;
  it is archived as submitted.
* Tag `release-2026-09-14` still points at the uncorrected papers, and is left
  there. The corrected documents carry the new tag `release-2026-11-11`
  (Michael's decision, 2026-11-11).
