# Approach: The cone scheme — the route that certified the ∀PO-free fragment

**Idea (GPT-5.6 Sol, 2026-08-28).** Stop reusing nodes. Keep the finite scheme
only as a *control graph* of **signatures** — a support type together with the
set of types allowed strictly below it — eliminate unsupported signatures by a
**monotone, reductive** operator down to a greatest fixed point, and unfold every
non-EQ existential demand to a **fresh occurrence**. Part-of births generate a
strict order, disjointness births a downward-closed disjointness relation, and
every other pair is partial overlap: an ordered-disjoint structure, hence an
RCC5 frame, by construction. The unfolding is a **split forest** — the
representation of [`../SplitForest/`](../SplitForest/Overview.md), part-of
trees with the horizontal relations read off — built directly rather than
extracted from a given model; the fragment paper's §6.1 explains the
relationship, with a figure.

**Why it works where reuse failed.** Four local disciplines for reusing nodes
(blocking, witness borrowing) were refuted by exact finite countermodels,
because reuse imposes *global* conditions — acyclicity of the order, joint
realizability of the forced relations — that no per-edge, per-node or per-type
test can see. Freshness removes those obligations instead of testing them.
Completeness needs no fragment hypothesis at all: the signatures realized by any
model survive their own elimination. Soundness uses ∀PO-freeness exactly once —
residual overlap edges are unconstrained when no formula can object to overlap.

**Status.** Machine-checked in Lean 4: `decidableSat_cone` (NNF),
`decidableFSat` (raw input), `decidableSetSat` (set semantics), fragment
membership the only hypothesis; three cold reviews of the formalization and
two later audits (GPT-5.6 Sol, Astra 6) found no counterexample. By Lutz & Wolter's Thm 24 the result also holds for
substructures of regular closed regions of ℝⁿ. For the full logic the same
scheme gives only a sound refutation test: obligations from non-singleton
compositions (e.g. `C_bad`, `C_joint`) are out of its reach. More than a one-sided test cannot be had there: the full
logic is undecidable ([`papers/undecidability/`](../../papers/undecidability/README.md)).

**Since 2026-11-11 (unreviewed).** The fresh-occurrence unfolding never makes
one horizontal witness a part of another, so it cannot produce a model of `K2`
or of the spiral concept (both Lean-checked satisfiable in
`formal/PosetBridge.lean`). A slice in which a `∀PO` constraint can change the
answer — L∥ with vertical witnesses only, witness `C_cyc` — is decided by
import through the poset bridge: not by this scheme, and not Lean-checked
beyond the bridge. In the other direction the certified procedure decides the
`∀∥`-free poset logic (`decidablePSat_noAllInc`). Note:
[`papers/poset_bridge/`](../../papers/poset_bridge/README.md).

**Manuscripts & artifacts**
- [**The fragment paper**](../../papers/pofree_fragment_arxiv.pdf) — the focused, self-contained write-up
- [`formal/POFreeLift.lean`](../../formal/POFreeLift.lean) — §§267–298 of [`ASSEMBLY_DESIGN.md`](../../outdated/ASSEMBLY_DESIGN.md)
- [The certification plan](../../papers/cone_scheme_plan/) and the three cold reviews (`papers/cone_scheme_cold_review*`)
- Overview paper, §"The ∀PO-free fragment, certified: the cone scheme"

**Probes:** WP133–WP135 in [`verification/python/`](../../verification/python/).

**Result.** The ∀PO-free fragment is **decidable, with a kernel-checked decision
procedure** — and, since 2026-10-08, extended by a certified corollary
(`erase_equisat`, `decidableSat_dfrag`, §299) to the PO-erasure fragment 𝒟,
which *contains* `∀PO` (no `∃PP`/`∃PO`/`∀DR`): the first *certified* slice whose
syntax contains `∀PO` (there the `∀PO` constraints are provably erasable), via a PO-empty witness forest whose disjointness is incomparability.
Contributed by the Astra 6 review
([archive](../../papers/astra-6-latest-review-and-extension/)), verified by
`wp136`. Decidable is not runnable: the signature space is doubly
exponential.
