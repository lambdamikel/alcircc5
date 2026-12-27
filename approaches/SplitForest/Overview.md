# Approach: The split-forest normal form

**Idea (the human author's, on a whiteboard).** A complete-graph RCC5 model
can be *presented* as a forest of trees by splitting join nodes into
EQ-mates and completing the missing horizontal edges by **patchwork**. This
is the sound semantic normal form (**Theorem A**) that every route before the
cone scheme consumed — the cone scheme builds its shape instead — and the one
component no cold review ever broke.

Full treatment: overview paper, §"The split-forest idea" (and the whiteboard
photograph).

**Manuscripts**
- [Sibling-interface descriptors (v2)](../../papers/trees/sibling_interface_descriptors_ALCIRCC5_v2.pdf)
- [Split-forest + patchwork automata, self-contained edition (Theorem A spine)](../../papers/automata_route_repairs/split_forest_automata_with_appendices.pdf)

**Result.** Sound and repeatedly re-verified. It is a *normal form*, not by
itself a decision procedure: it does not bound the width of the presentation.
The certificate route needed such a bound (F6, see
[`../Lean_F6/`](../Lean_F6/Overview.md)); since the full logic is undecidable
([`papers/undecidability/`](../../papers/undecidability/README.md)), no bound of a kind that yields a decision procedure exists.
For the ∀PO-free fragment a finite control structure is enough, and the models that the certified proof builds from it are split forests. The certified fragment route keeps
this idea's *shape* — vertical skeleton, horizontal completion — but not its
machinery ([`../ConeScheme/`](../ConeScheme/Overview.md)).
