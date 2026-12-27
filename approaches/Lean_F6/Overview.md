# Approach: The Lean formalization line and F6

> **The outcome (26 December 2026).** The full logic is undecidable: [`papers/undecidability/`](../../papers/undecidability/README.md). This page describes an attempt to
> decide it. The Lean theorems it reports stand, but the last step of the plan cannot be carried out: the premise of the conditional reduction is false. It
> fails for a simple reason that was noticed only in December: an accepted certificate describes a *finite* model, since its plan is finite and witnesses are looked for only inside it. So no certificate is
> accepted for `∃PP.⊤ ⊓ ∀PP.∃PP.⊤`, which is satisfiable but has only infinite models ([`formal/FiniteCertificates.lean`](../../formal/FiniteCertificates.lean); [`ERRATA.md`](../../ERRATA.md), E7).
> Undecidability says more: no other sound and checkable format can be complete either. Whether F6 itself is true is not known.

**Idea.** Move the load-bearing soundness argument into the Lean 4 kernel,
which refuses to accept a gap — removing the "prose proof assumed the hard
step" failure mode that every cold review had exploited.

**Method, and where it came from.** The decision method is **not** an
automaton. The earlier route
([`../Automata_Parity/`](../Automata_Parity/Overview.md)) tried a two-way
parity **tree automaton**; a cold review found *acceptance without validity*
(the automaton's independent alternating run copies cannot be forced to guess
the missing horizontal relations consistently), so the project **pivoted off
the automaton** and back onto the semantic objects the split forest supplies.
What resulted is a **cluster-quasimodel** construction in the
**mosaic / type-elimination** tradition of modal and description logic: a
finite catalogue of interface **clusters** (mosaics), a consistency relation
for gluing them (controlled by the RCC5 **patchwork property**), and a
**Hintikka truth lemma** for correctness — the tableau-family argument, but
run on a *finite abstraction* instead of an unbounded tableau. The automaton
became *unnecessary* (not merely replaced) because of **one-step demand
fulfilment**: every `∃R.D` is fulfilled by a witness already present in the
catalogue, so there are no eventualities and hence no parity/acceptance
condition to decide — the one job only an automaton did well. Decidability
then reduces to enumerating finite catalogues and checking each by a finite
composition test. That was the plan. This is the construction formalized in Lean (rounds 19–30);
it rests on the **split-forest normal form**, the shared semantic foundation
([`../SplitForest/`](../SplitForest/Overview.md)) that the automata route also
consumed. (Unlike the retracted early quasimodel in
[`../FiniteModel_TwoTier/`](../FiniteModel_TwoTier/Overview.md), it enumerates
and checks rather than running an elimination fixpoint, so it does not inherit
that route's anti-monotone incompleteness.)

**Foundation.** The development is **Lean 4 core** — no `mathlib`, no
`lakefile`, no external libraries — so the trusted base stays small and the
axiom footprint is auditable (for `Round19Transport.lean`: `propext` + `Quot.sound`, plus `native_decide`
in isolated witness lemmas only). Everything is built from first principles,
and the encoding is kept deliberately direct so the Lean statements read as
the mathematics they formalize:

- the five RCC5 atoms are an **inductive type**, with the composition table
  and converse as **total functions** (copied verbatim between the files that define it —
  `PosetBridge.lean` imports `POFreeLift`'s — so there is no table-input risk);
- **concepts** are an inductive type in negation normal form (inverse roles
  absorbed via the RCC5 converse);
- an **interpretation** is a domain predicate + a *total* relation function
  `rho : α → α → Atom` + an atomic valuation; **satisfaction** is defined by
  structural recursion (a role `R` is read directly as `rho x y = R`), and
  the **RCC5 frame conditions** (reflexive-EQ, strong-EQ, converse,
  composition closure) are a `structure` over `rho`;
- on top sit **Hintikka labellings** and the **certificate** objects: a
  *catalogue* (core network + attachment templates + a template-indexed
  steering function) plus a *plan* whose unfolding is the split-forest
  presentation. Live width is the count of live (non-shadow) occurrences at
  an interface — the quantity F6 must bound.

Toolchain: Lean 4.33.1, pinned (`elan run leanprover/lean4:v4.33.1 lean <file>`;
`PosetBridge.lean` needs `POFreeLift.olean` first — see `LEAN.md`); build each file
directly with `lean <file>` (no build system). See [`../../LEAN.md`](../../LEAN.md)
for the per-file table and axiom list.

**What is certified** (zero `sorry`): the **soundness** pipeline (a valid
finite certificate unfolds to a genuine RCC5 model of the concept); the
**faithfulness** of the Hintikka abstraction (satisfiability ⇔
Hintikka-realizability); and a **non-oracular conditional reduction**
whose premise is a computable, complete enumeration of finite certificates. That premise is
false, as the note above says.

**What was thought to be missing.** That premise. The route to it that this line pursued ran
through **F6** (bounded live width) and a refined uniformization W2′, and both
steps were argued, not proved: F6 ⇒? refined W2′ ⇒? complete enumeration
⇒(Lean) decision. The third link could not hold for this checker, whatever is true of the first two: bounded width does not make a model finite. A checker for infinite
unfoldings had been planned and was not built, and by the undecidability theorem it could not have been complete either. The picture behind F6 was that no
concept can force an unbounded crowd of regions whose mutual relations all matter at one place. In the undecidability proof `∀PO` compares each
configuration with every region of two infinite chains, which is the kind of unbounded comparison that F6 was meant to exclude. Whether F6 in its exact formulation is
what fails has not been worked out.

The two test concepts of 11 November (`K2` and the spiral concept, both satisfiable) remain useful as tests for any partial method, as does
`C_cyc`, which is unsatisfiable.

**The problem is Π⁰₁** — Lutz & Wolter's Theorem 28 (2006), which the project
rederived and at first presented as new. The composition-table semantics
is finitely first-order axiomatizable and ALCI embeds by the standard
translation over arbitrary carriers, so by Gödel completeness UNSAT is r.e.
and SAT is in **Π⁰₁**. Since December 2026 it is known to be Π⁰₁-*complete*, by the reduction from two-counter machines. In July the
project concluded from membership alone that decidability needs
only *qualitative* F6 (every satisfiable concept has *some* finite certificate,
with no computable bound): dovetail a certificate enumeration against an
FO-refutation enumeration. The conclusion is correct, and by the completeness result it now reads the other way round: no sound and mechanically
checkable format gives every satisfiable concept a finite certificate. `formal/SemiDecidability.lean` formalizes the
generic dovetailing combinator (`decidableSat`), with its four premises as
hypothesis fields. See
[`../../LEAN.md`](../../LEAN.md) § "The Π⁰₁ observation."

Full treatment: overview paper, §"The Lean line and F6"; the
artifact-by-artifact history (rounds 19–30 + the first two cold reviews of
the Lean) is in [`../../LEAN.md`](../../LEAN.md).

**Artifacts**
- [`formal/Round19Transport.lean`](../../formal/Round19Transport.lean) — the normative development
- [`formal/FiniteCertificates.lean`](../../formal/FiniteCertificates.lean) — accepted certificates describe finite models, so the premise is false
- [`formal/SemiDecidability.lean`](../../formal/SemiDecidability.lean) — the generic dovetailing combinator (premises as hypotheses)
- [`formal/POFreeLift.lean`](../../formal/POFreeLift.lean) — the certified fragment (see [`../ConeScheme/`](../ConeScheme/Overview.md))
- [`formal/PosetBridge.lean`](../../formal/PosetBridge.lean) — the poset bridge (2026-11-11, unreviewed); note in [`papers/poset_bridge/`](../../papers/poset_bridge/README.md)
- [width-barrier status report and F6/W2′ analysis](../../papers/fable5_width_barrier/)

**Probes:** WP34 (Lean mirror), WP39–WP44 (F6/W2′ cold attacks), WP84 (Π⁰₁ FO
transcription) in [`verification/python/`](../../verification/python/).

**Result.** Sound finite certificates for the full logic, checked in Lean, and no
decision procedure, because there is none. The methods learned here (one normative Lean file, a fixed checker, a premise about data and not about
truth) carried over to the certified fragment and to the undecidability proof.
