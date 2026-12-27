# ALCI_RCC5 is undecidable — an AI-assisted answer to a 25-year-old question

**ALCI_RCC5** is the description logic *ALCI* with five spatial relations as its roles: two regions are equal (`EQ`), one is a proper part of the
other (`PP`, and `PPI` for the converse), they partially overlap (`PO`), or they are disjoint (`DR`). Its concepts describe regions through their
relations to all other regions. "A city that overlaps a river and is part of Germany" is `City ⊓ ∃PO.River ⊓ ∃PP.Germany`.

Is there an algorithm that decides whether such a concept can be satisfied? Michael Wessel asked this in 2002, almost 25 years ago
([report7](papers/report7.pdf), May 2002, extended in October 2003; it followed [report4](papers/report4.pdf)–[report6](papers/report6.pdf)). The idea of using the spatial relations as modalities is
Cohn's, from 1993. This repository contains the answer, and the record of how AI systems working under human direction found it.

> ## The answer (26 December 2026): no
>
> Concept satisfiability in ALCI_RCC5 is **undecidable**, in general and in finite models. If one constructor is dropped, the universal restriction
> `∀PO` over partial overlap, it is **decidable**.
>
> | | Paper | Explained | Lean |
> |---|---|---|---|
> | [**Part 1.** The full logic is undecidable](#part-1--the-full-logic-is-undecidable) | [8 pages](papers/undecidability/undecidability.pdf) | [with pictures, 19 pages](papers/why_full_logic_undecidable.pdf) | [`Undecidable.lean`](formal/Undecidable.lean) |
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
exactly when it halts (`enc_general` and `enc_finite` in [`formal/Undecidable.lean`](formal/Undecidable.lean)). These are two different concepts, one for each kind of model. So satisfiability is Π⁰₁-hard and finite
satisfiability is Σ⁰₁-hard. Both are also complete for these classes: unsatisfiability can be confirmed by a search for a proof (Lutz & Wolter 2006, Theorem 28), and finite models can be enumerated. That halting is undecidable for these machines is a classical theorem. It is cited, and so is the theorem of Lutz and Wolter; neither is checked in Lean.

### How it works

This section explains the whole idea in words and pictures, without proofs. The [explainer](papers/why_full_logic_undecidable.pdf) tells the same story in more detail and then gives the exact argument.

**What has to be said.** A *two-counter machine* has two counters, which hold natural numbers of any size, and a finite program with two kinds of instructions:

| Instruction | What it does |
|---|---|
| `inc r q` | add 1 to counter `r` and go to instruction `q` |
| `dec r p q` | if counter `r` is zero, go to instruction `p`; otherwise subtract 1 and go to instruction `q` |

The machine starts at instruction 0 with both counters at zero. It halts when it reaches an instruction that is not in the program. No algorithm can tell for every program whether it halts. So if we can write, for every program, a concept that is satisfiable exactly when the program runs *forever*, then no algorithm can decide satisfiability.

Here is a small program and its run. A triple `(q; m, n)` says: the machine is at instruction `q`, and the counters are `m` and `n`.

```
0: inc 0 1          (0; 0,0) → (1; 1,0) → (2; 1,1) → (1; 0,1) → (2; 0,2) → (3; 0,2)
1: inc 1 2
2: dec 0 3 1        instruction 3 does not exist, so the machine halts here
```

A concept is a finite text with finitely many names. It has to say, about numbers of *any* size: this is the number, one more, one less, it is zero, and this instruction comes next.

> **The idea in six points**
> 1. **A number is a place.** Regions grow like the rings of a tree. A small region, a *sticker*, that lies across the border of ring 7 stands for 7.
> 2. **The borders have five colours in turn**, and a sticker has the colour of the border that it crosses. Only the border lines are coloured, not the areas inside the rings.
> 3. **First job of the colours: they keep the sticker at one border.** It may cross only a border of its own colour, so it cannot be stretched across a second one. (It may lie *inside* any number of rings.)
> 4. **A step is an overlap.** The next sticker must overlap the present one. The two meet between two borders. So the next one is near.
> 5. **Second job of the colours: they make the step exact.** Within reach, the next colour occurs only once. So "I overlap a sticker of the next colour" means *exactly one more*.
> 6. **Two counters are two sets of rings and one sticker.** Each set has its own names for the colours. The sticker has a place on both, as a point on a map has a longitude and a latitude.

#### 1. A number is a place

Take regions `c₀, c₁, c₂, …` that grow like the rings of a tree. "The ring `c₃`" always means the whole disc, everything inside border 3, and not only the strip between two borders. In this picture the smaller rings lie inside the larger ones. Now put another region `z` on the picture, like a small sticker, across the border of one of them.

<p align="center">
  <img src="papers/readme_figures/number_place.png" width="520" alt="Five growth rings c0 to c4. Each border line has its own colour, with the number of the colour on it. The areas of the rings are not coloured. The region z lies across the border of c2, outside c0 and c1, and inside c3 and c4. It stands for the number 2.">
</p>

The number of `z` is the number of the border on which it lies. It is *not written* on `z`. A sticker for 1,000,000 looks like a sticker for 2; it only lies further out. What makes it the number 1,000,000 is its relation to the rings: in a picture like this one it is disjoint from the small ones (`DR`), it partially overlaps one of them (`PO`), and it lies inside all the larger ones (`PP`).

**The borders have five colours in turn**, 0, 1, 2, 3, 4, 0, 1, 2, … from the inside to the outside. A ring is like a plate with a painted rim: the ring is the whole plate, and the colour is only on the rim. The area has no colour of its own. A spot between border 2 and border 3 lies inside `c₃`, `c₄`, `c₅`, … at the same time, so it lies inside rings with rims of all five colours.

Each sticker has a colour too, the colour of the border that it crosses. A million numbers cannot have a million names, but five colours are only five names.

#### 2. Can't I stretch `z` as far as I want?

Regions can have any size and any shape. If `z` could be stretched across many borders, it would have no number, and any two stickers could overlap. A rule forbids it, and the rule is part of the concept:

> **A sticker may cross only a border of its own colour.** It may lie completely inside a ring or completely outside, whatever the colour of the border.

What does "cross" mean? Here is `z` at number 2, with sets of numbers as regions: `c₁ = {1…10}`, `c₂ = {1…20}`, `c₃ = {1…30}`, `c₄ = {1…40}` and `z = {18…24}`.

| Ring | Where is `z`? | Relation | Is the border crossed? |
|---|---|---|---|
| `c₁` | completely outside | disjoint (`DR`) | no |
| **`c₂`** | **18–20 inside, 21–24 outside** | **overlap (`PO`)** | **yes** |
| `c₃` | completely inside | inside (`PP`) | no |
| `c₄` | completely inside | inside (`PP`) | no |

So `z` has points in common with `c₂`, `c₃` and `c₄`, but it *overlaps* only `c₂`. **In RCC5 "overlap" always means *partial* overlap:** the two regions have a part in common, and each also has a part outside the other. It is like the Spessart, a forest across the border between Bavaria and Hesse. The forest overlaps Bavaria. It does not overlap Germany, because it lies completely inside. Two regions always stand in exactly one of the five relations.

A concept can speak about regions, but not about lines. So the formulas give the name `Cᵢ` to every ring whose *border* has colour `i`, and they say "overlap the ring" for "cross its border". The stickers of colour `i` have the name `Uᵢ`. For colour 2 the concept requires everywhere (`X ⊑ Y` means: every region that is an `X` is also a `Y`):

| | Formula | In words |
|---|---|---|
| (a) | `U₂ ⊑ ∃PO.C₂` | "I cross a border of my own colour" |
| (b) | `U₂ ⊑ ∀PO.(¬C₀ ⊓ ¬C₁ ⊓ ¬C₃ ⊓ ¬C₄)` | "I cross no border of another colour" |
| (c) | `U₂ ⊑ ∀PPI.(¬C₀ ⊓ ¬C₁ ⊓ ¬C₂ ⊓ ¬C₃ ⊓ ¬C₄)` | "no region inside me is a ring" |

So for a ring whose border has another colour only two possibilities are left. The sticker is *completely inside* it or *completely outside* it. (Strictly speaking there is a third one: the sticker could *be* that ring. The concept does not exclude this, and it does no harm.)

How can a concept, which describes *one* region, require something of *all* regions? Every other region stands in one of the four relations `DR`, `PO`, `PP`, `PPI` to the present one. So "for me, and for everything that is disjoint from me, overlaps me, contains me or lies inside me" means *everywhere*.

Cut a thin slice out of the rings, from the centre to the outside. The borders become marks, as on a ruler. In the next picture they are the vertical lines, each in its colour, and a cross marks a border of a wrong colour:

<p align="center">
  <img src="papers/readme_figures/no_stretching.png" width="620" alt="Four stickers of colour 2 on the ruler with the marks 0 to 8. A small one and a large one lie across mark 2 only and are allowed. One that also lies across mark 3, and one that also lies across the marks 3, 4, 5 and 6, are forbidden.">
</p>

As soon as the sticker at 2 sticks out of `c₃`, it is partly inside and partly outside `c₃`. Then it crosses a border of colour 3, and (b) is false. It cannot reach border 7 either, which has colour 2 again. Then it would be partly inside and partly outside `c₃`, `c₄`, `c₅` and `c₆`, even if it consisted of separate pieces. So a sticker lies across *exactly one* border. How large it is does not matter.

Of course nothing stops you from *drawing* a stretched sticker. The rule works like a law: such a picture is not a model of the concept, and we only ask whether the concept has a model.

#### 3. One more, one less: a step is an overlap

The next configuration of the machine is another sticker `z′`, and the concept demands that it overlaps `z`.

**Is this not a contradiction?** To add one, `z′` must have another colour than `z`. But `z` may not cross a border of another colour. So how can it reach `z′`? The two meet *between* two borders, where there is no line to cross:

<p align="center">
  <img src="papers/readme_figures/meeting.png" width="560" alt="The sticker z lies across border 2 and the sticker z' across border 3. They overlap in the gap between the two borders. The ring c2 ends at border 2 and the ring c3 at border 3.">
</p>

In this picture the relations are:

| | ring `c₂` (border of colour 2) | ring `c₃` (border of colour 3) |
|---|---|---|
| `z`, number 2 | **across the border** (`PO`) | completely inside (`PP`) |
| `z′`, number 3 | completely outside (`DR`) | **across the border** (`PO`) |

Each of them crosses only the border of its own colour, and still they overlap each other. There is no contradiction, because the rule speaks about the borders of *rings* and not about other *stickers*: formula (b) mentions the names `Cᵢ` and not the names `Uᵢ`. The rule allows a sticker to overlap another sticker of any colour. Subtracting one is the same in the gap on the other side of border 2.

**Why can `z′` not be far away?** Because then a ring stands between the two like a wall. If `z` is at 2 and `z′` at 6, the ring `c₄` contains all of `z` and nothing of `z′`. So the two have no part in common and cannot overlap. And neither of them can reach through the wall, because that would be stretching.

<p align="center">
  <img src="papers/readme_figures/wall.png" width="560" alt="The sticker z at mark 2 lies completely inside the ring c4, and the sticker z' at mark 6 completely outside. The border of c4 stands between them like a wall.">
</p>

In general an overlapping sticker is *at most three marks away*, inwards or outwards.

**Why three? In these drawings the two cannot even meet at a distance of two.** That is true, but the drawings are simpler than the real rings. The rings have small *tabs* (section 5), and a sticker may lie on a tab. Then two stickers that are three marks apart can really meet, as a picture in section 5 shows. For a sticker at number `p`, only this much is certain:

| Ring | `cₚ₋₂` and smaller | `cₚ₋₁` | `cₚ` | `cₚ₊₁` | `cₚ₊₂` and larger |
|---|---|---|---|---|---|
| The sticker is | outside | outside *or* inside | across the border | outside *or* inside | inside |

A wall is a ring that *certainly* contains one of the two stickers and *certainly* not the other. Between 2 and 6 there is one, `c₄`, because 4 is two more than 2 and two less than 6. Between 2 and 5 there need not be one. So the proof does not *need* the number four. It is just the distance from which a wall is certain. The distances two and three do no harm, because the colours exclude them.

**From "at most three" to "exactly one".** This is the second job of the colours. Among the seven marks within reach, the next colour occurs only once, and so do the previous one and the sticker's own:

<p align="center">
  <img src="papers/readme_figures/one_step.png" width="720" alt="Top: the slice as a ruler with the marks 0 to 4, z at mark 2, and arrows to mark 1 (subtract one) and mark 3 (add one). Bottom: the numbers 0 to 14 with their colours modulo 5; within reach of 7 the colour 3 occurs only at 8 and the colour 1 only at 6.">
</p>
<p align="center"><em>Two different examples. Above, z is at 2. Below, z is at 7, which also has colour 2, and the frame shows the seven marks within its reach.</em></p>

| | A sticker of colour `i` says | In words |
|---|---|---|
| **add one** | `∃PO.Uᵢ₊₁` | "I overlap a sticker of the *next* colour" |
| **subtract one** | `∃PO.Uᵢ₋₁` | "I overlap a sticker of the *previous* colour" |
| **leave it** | `∃PO.Uᵢ` | "I overlap a sticker of *my own* colour" |
| **it is zero** | `∃PO.B` | "I overlap the innermost ring `c₀`", which has the extra name `B` |

(The colours are counted modulo 5, so after 4 comes 0.) This is also why there are *five* colours. With four, "one more" and "three less" would have the same colour, and both are within reach.

**The instruction `dec` has two cases**, and the concept offers both: *either* "I overlap the innermost ring, and the number stays the same", *or* "I overlap a sticker of the previous colour". The model may choose, but the wrong choice is impossible. A sticker above zero does not overlap the innermost ring. And at zero the previous colour would be colour 4, which does not occur within reach: there are only the numbers 0, 1, 2 and 3.

#### 4. Infinitely many numbers, finitely many names

There is no name for the number, only for its colour. For one set of rings the concept uses twelve names: five for the colours of the borders, five for the colours of the stickers, one for the innermost ring and one for a last ring (the concept permits a last ring, and only a finite model needs one). The proof uses three sets of rings (two counters and a clock, see section 7 below) and one name `Q_q` for each instruction `q`. A program with `n` instructions needs `36 + n` names. The concept is finite. What may be infinite is the *model*, and that is allowed.

#### 5. How does the concept force the rings themselves?

It has to say "there is always a *next* ring". "A larger ring" does not say that, because "larger" is transitive: for `c₀`, the ring `c₁` is larger, and so is `c₁₀₀₀`. So we change the picture a little. Each ring gets a small tab that sticks out of the next ring and of no later one. (The pictures above leave the tabs out. The stickers drawn there lie between the tabs, so nothing changes for them.) Then a ring *overlaps* its direct successor (`PO`), and it lies *inside* all indirect ones (`PP`). These are two different relations, and the concept can tell them apart.

<p align="center">
  <img src="papers/readme_figures/ruler.png" width="620" alt="The rings drawn as boxes with tabs. The tab of each box sticks out of the next box and ends inside the one after it. The region z is at position 2 and the region z' at position 3, and they overlap.">
</p>
<p align="center"><em>The rings with their tabs, drawn as boxes. The number in a tab is the colour of the border. The sticker z (solid) is outside c₀ and c₁, crosses the border of c₂, and lies inside c₃ and c₄.
The sticker z′ (dashed) is one step further, and the two overlap.</em></p>

**This is why section 3 says "at most three" and not "at most one".** A sticker may also lie on a tab:

<p align="center">
  <img src="papers/readme_figures/three_apart.png" width="620" alt="The rings c2 to c5 with their tabs. The sticker z lies across the end of the tab of c2, outside c3 and inside c4. The sticker z' lies in the tab of c4 and crosses the border of c5. Their numbers are 2 and 5, and they overlap.">
</p>
<p align="center"><em>z crosses the border of c₂ at the end of its tab, so it is outside c₃. z′ lies in the tab of c₄ and crosses the border of c₅. Their numbers are 2 and 5, and still they overlap. (c₀ and c₁ are not drawn.)</em></p>

The same with sets of numbers: `c₂ = {1…4, 7}`, `c₃ = {1…6, 9}`, `c₄ = {1…8, 11}`, `c₅ = {1…10, 13}`, and `z = {7, 8}`, `z′ = {8, 11}`. This does no harm: `z` has colour 2, so it only ever asks for a sticker of colour 1, 2 or 3, and `z′` has colour 0. At a distance of four it cannot happen. `c₂` lies completely inside `c₄`. So `z`, which has a part in `c₂`, has a part in `c₄`, and since it may not cross that border, it is completely inside. A sticker at 6 is not inside `c₄`, because then it would be completely inside `c₆` and could not cross its border. So it is completely outside `c₄`, and `c₄` is the wall.

The colours help here a third time. The concept requires that two rings are never disjoint, that only rings with borders of neighbouring colours overlap, and that every ring overlaps one of the next colour, unless it is the last one. (The colour of a ring is that of its border, and 4 and 0 are neighbours too.) This is the rule for rings. The stricter rule of section 2 is for stickers only. So two different rings whose colours are not neighbours must be nested. Together with an innermost ring this gives the whole sequence. (This chain is the "spiral" of Szwast, Tendera and Marzec, from two-variable logic.)

In RCC8 the distinction between direct and indirect successors has been known since [Wessel's workshop paper of 2002](https://ceur-ws.org/Vol-53/wessel.pdf) (`TPPI` and `NTPPI`). We had believed that RCC5 does not have it.

#### 6. Two counters, one sticker

This is the point at which our attempt of April 2026 was given up: how can two counters be kept in step? They need not be. Take two sets of rings that know nothing of each other, and let *one* sticker lie on both. Each set has its own names for the colours of its borders and for the sticker's colour on it, and the rule of section 2 holds for each set separately. So a sticker lies across exactly one border *of each set*, and the two borders may have different colours. Its place on the first is counter 0, and its place on the second is counter 1. One overlap with the next sticker moves both numbers correctly.

<p align="center">
  <img src="papers/readme_figures/two_counters.png" width="400" alt="Five configurations of a two-counter machine drawn as overlapping boxes in the plane, connected by arrows labelled inc 0, inc 1, dec 0, inc 1">
</p>
<p align="center"><em>The first five configurations of the small program above. The lines are borders of rings, vertical for counter 0 and horizontal for counter 1 (the upper index is the counter). Each box is a sticker, and the lines that it crosses are its two numbers.
An arrow is one instruction. Consecutive boxes overlap. The sixth configuration, (3; 0,2), is the halting one and is not drawn. For this program the concept for arbitrary models has no model (section 8), so the picture only shows how a run is represented.</em></p>

A sticker also carries the name `Q_q` of the current instruction, and the jump to the next instruction is part of what it asks for. The instruction `1: inc 1 2` says:

> A sticker with the name `Q₁` overlaps a sticker with the name `Q₂` that has the *same* colour on the rings of counter 0 and the *next* colour on the rings of counter 1.

And `2: dec 0 3 1` says:

> A sticker with the name `Q₂` *either* overlaps the innermost ring of counter 0, and then the machine goes to instruction 3, *or* it overlaps a sticker with the name `Q₁` that has the *previous* colour on the rings of counter 0 and the same colour on the rings of counter 1.

In this program instruction 3 does not exist, so there is no name `Q₃`, and going there means to halt. In the place of the missing name the concept for arbitrary models has `⊥` ("false"): no region satisfies it, so halting is forbidden. The concept for finite models has `⊤` ("true") there: halting is allowed.

**The start.** The region that satisfies the concept is the first sticker. It has the name `Q₀`, and it overlaps the innermost ring of each set. So the run starts at instruction 0 with both counters at zero.

#### 7. The same instruction, many times

A run usually comes back to the same instruction, but there is only one name `Q₁`. How does the concept tell the first visit from the second? It does not, and it need not. `Q₁` means "*here* the machine is at instruction 1", and many stickers may say so. They ask for the same thing, but they lie at different places, and so they get different answers. The shortest example is the program `0: inc 0 0`, which adds one forever:

<p align="center">
  <img src="papers/readme_figures/same_instruction.png" width="720" alt="The stickers at 2 and 7 have the same name Q0 and the same colour 2, and both ask for a sticker with the name Q0 and colour 3. Within reach of 2 this is only the sticker at 3, and within reach of 7 only the sticker at 8.">
</p>

What if the machine returns to exactly the same configuration, with the same numbers? With the two counters alone, a model could then use the same sticker again. That would not be wrong, because such a machine does run forever. But it would give a machine that never halts a *finite* model, and the theorem about finite models excludes this. So there is a third set of rings, a clock. Every step moves one mark further on it, and every visit gets a place of its own.

#### 8. Why this proves the theorem

- **If the machine halts, the concept has no model.** Suppose that it had one. Each sticker in it gets what it asks for, and only a sticker at the right place can be the answer. So the model contains the run, from the first sticker on, step by step, up to the point where the machine halts. But the concept forbids halting. So there is no such model. (This is the case for our small program.)
- **If the machine runs forever, the concept has a model.** We can write it down with sets of numbers as regions. So the relations between the regions are real relations between sets, and nothing in the picture can be inconsistent.
- **For finite models** there is the second concept. It is the same, except that it allows halting. (Both concepts permit a last ring.) If the machine halts, the run is finite and fits into a finite model. If it does not, the clock needs a new place for every step, and no finite model is large enough.

Lean has checked this for every program, not only for the example. For the undecidability only one thing is cited and not checked: the classical theorem that no algorithm can tell whether such a machine halts.

**The operator that does the work is `∀PO`**, "every region that I overlap". It stands in formula (b). Two different regions that must not overlap are *nested or disjoint*: this is what makes a place exact. Without `∀PO` nobody can forbid the stretching, and then the logic is decidable ([Part 2](#part-2--the-decided-fragments)). It is also the operator at which every attempt at a decision procedure for the full logic had failed.

### Why it was not found earlier

<p align="center">
  <img src="papers/report7_figure10_grid.png" width="700" alt="An RCC8 network isomorphic to a 3x3 grid (Wessel 2002/2003, report7 Figure 10)">
</p>
<p align="center"><em>From the 2003 report (<a href="papers/report7.pdf">report7</a>, Fig. 10): an RCC8 network in the shape of an n×n grid, found by a Lisp program and drawn with CLIM.
Such models <strong>exist</strong>, but no concept is known that <strong>forces</strong> one.</em></p>

The usual proof of undecidability encodes a tiling of the plane as a grid of regions, and for that a concept must force "right, then up" and "up, then right" to end in the same place. No concept is
known that does this at every corner of a grid. This is the *coincidence obstruction* of the 2003 report, and it stood for more than twenty years. The proof does not overcome it. A run of a machine is a path, and a
path has no such corner. (Lutz and Wolter's proof for ALCI_RCC8 and the preprint named below do encode tilings, but they do not build such a grid either: the first lines up all squares along one chain, and the second gives each square a position on two axes.) The [overview](papers/overview_arxiv.pdf) tells in Section 6.5 why this project missed it from April to December, and in Section 6.6 which parts of the technique are standard and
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
  Its premise is false, and for a simpler reason than undecidability: an accepted certificate describes a finite model, and some satisfiable concepts have only infinite ones. We had known such concepts all along, but noticed
  only in December what they mean for this premise ([`formal/FiniteCertificates.lean`](formal/FiniteCertificates.lean); [`ERRATA.md`](ERRATA.md), E7).

Everything about this result is in [`papers/undecidability/`](papers/undecidability/README.md): the paper, the Lean files, a standalone version that is checked in seconds, tests, and the review.
The Lean proof alone, with all definitions and statements in one short file, is in the separate repository [alci-rcc5-undecidable](https://github.com/lambdamikel/alci-rcc5-undecidable).

**To check that the proof is about the right logic, read [these three pages](papers/undecidability/definitions.pdf):** every definition that the theorems use, next to the one from the 2003 report where the report has one.

---

## Part 2 — The decided fragments

The undecidable concepts use `∀PO` and `∃PO`, each on its own. Several parts of the logic that exclude one of the two, or allow it only in certain combinations, are decidable, and the new result does not affect them
([`FragmentCheck.lean`](formal/FragmentCheck.lean) confirms this for the first two).

| Fragment of ALCI_RCC5 | What is excluded | Status |
|---|---|---|
| **`∀PO`-free** | `∀PO` (and, under a negation, `∃PO`) | **decidable**, checked in Lean: `decidableSat_cone`, for input with negation `decidableFSat` |
| **𝒟** | `∃PP`, `∃PO` and `∀DR`; `∀PO` is allowed | **decidable**, checked in Lean: `decidableSat_dfrag` |
| **ALCI_RCC3** | `PO`, `PP`, `PPI` occur only together, as one relation | **decidable** since the 2003 report. That it is a part of ALCI_RCC5 is an elementary argument (`wp140`), not checked in Lean and not reviewed |
| **L∥ with vertical witnesses** | in L∥, `∃DR` and `∀PO` occur only in the combinations "some / every other region that is neither inside nor around"; here also no `∃PO` at all, so that every witness is inside or around | **decidable** in 2-NExpTime by a theorem of Szwast & Tendera (from 2018, not the withdrawn one of 2013 named below), carried over by [the poset bridge](papers/poset_bridge/README.md). The bridge is checked in Lean, the rest is not; not reviewed |
| **L∥** | as above, `∃PO` allowed | satisfiability **announced as decidable** in a preprint, see below. Finite satisfiability **decidable** in 2-NExpTime by a theorem of Pratt-Hartmann, in the same way |

### Without `∀PO`: why it is decidable

Nothing can object to an overlap. When a region needs a new witness, take a fresh one, let it overlap everything it is not forced to be nested in or disjoint from, and no condition is violated.
What remains is a finite bookkeeping of types, and a greatest fixed point decides it. The models that the procedure builds are **split forests**: trees of parts within parts, linked sideways by overlap and
disjointness. This is Wessel's picture of April 2026, now with a proof.

<p align="center">
  <img src="papers/readme_figures/split_forest.png" width="520" alt="A split forest: three trees of parts, linked by overlap and disjointness">
</p>
<p align="center"><em>A small split forest. The shaded boxes are trees of parts (thick lines, larger regions above). Between the trees, disjointness is passed down to all parts (solid and dashed), and every other
pair overlaps (dotted; only two of these lines are drawn).</em></p>

- **Paper:** [`pofree_fragment_arxiv.pdf`](papers/pofree_fragment_arxiv.pdf), with the normal form of RCC5 models, the cone scheme, the split-forest shape, and a map to the Lean theorems.
- **Explainer:** [`why_po_free_decidable.pdf`](papers/why_po_free_decidable.pdf), for readers who know tableaux and blocking.
- **What the theorem gives in practice:** decidability, with a doubly exponential upper bound (proved on paper). The procedure in Lean can be run only on concepts with a handful of subconcepts.
- **Which semantics?** Satisfiability by an abstract model, by a family of non-empty sets, and by regular closed regions are the same thing here. The first equivalence is checked in Lean (`satisfiable_iff_set`); the
  second is due to Lutz & Wolter (2006, Theorem 23).

### Announced, not yet checked: L∥

L∥ has the same satisfiability problem as two-variable logic with unary predicates over a strict partial order alone. That problem was open for years (a decidability theorem of 2013 was withdrawn by its authors, Szwast & Tendera, in 2018;
Marzec & Tendera conjectured in 2026 that the problem is decidable). On 16 December 2026 [Jakub Michaliszyn](https://arxiv.org/abs/2612.26503) announced a proof that it is decidable, in 2-ExpSpace, even with further binary
relations. We have read this preprint but not checked it. If it holds, L∥ is decidable, and the border is sharp: a partial order alone is decidable, a partial order with an inherited disjointness is not.
Our undecidability proof does not contradict this: it has to forbid overlap and allow disjointness at the same time, and L∥ cannot do that.

### The whole landscape

| Logic | Relations | Concept satisfiability |
|---|---|---|
| ALCI, without spatial relations | arbitrary roles | PSpace-complete; ExpTime-complete with TBoxes |
| ALCI_RCC1 | one relation | decidable, NP-complete (it is S5) |
| ALCI_RCC2 | {DR, O}, with O = not disjoint | decidable, NP-hard and in PSpace |
| ALCI_RCC3 | {DR, ONE, EQ}, with ONE = `PO`, `PP` or `PPI` | decidable, NP-hard |
| **ALCI_RCC5 without `∀PO`** | the five relations | **decidable** (this project) |
| **ALCI_RCC5** | {DR, PO, EQ, PP, PPI} | **undecidable**, also in finite models (this project) |
| ALCI_RCC8 | eight relations | undecidable, also in finite models (Lutz & Wolter 2006) |

---

## Part 3 — How it was found, by whom, and what we learned

From 28 March to 26 December 2026 fourteen AI models from two companies worked on this question, one after the other and against each other. For most of that time they tried to prove the wrong answer.

### Is this a first?

For its domain we believe so. **To our knowledge, this is the first time that AI systems have settled an open question about the decidability of concept satisfiability in a description logic.** It is not a small one:
it had been open in print since 2002/2003, and Lutz and Wolter counted this group of problems among the most intriguing ones that their work left open.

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

A draft by Microsoft Copilot, from May, is in the repository as well. It is not counted among the fourteen models.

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
3. **A gap that keeps coming back in the same place is a message.** Ten reviews in a row found a defect in the attempted decidability proof for the full logic, and the same kind of gap kept returning. We recorded it as a property of our proofs. It was a property
   of the logic.
4. **If one operator breaks every algorithm, try to compute with it.** `∀PO` stopped every decision procedure for the full logic. We asked how to cope with it, and not what it can say.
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

Each approach has a page in [`approaches/`](approaches/README.md) with links to its manuscripts and tests. Nearly all of them aimed at a decision procedure for the full logic, which cannot exist. Two led to the decided fragments.

- [Cone scheme](approaches/ConeScheme/Overview.md): **the one that was carried through in Lean**, for the `∀PO`-free fragment and for 𝒟.
- [Finite models and the two-tier quotient](approaches/FiniteModel_TwoTier/Overview.md): the first argument for the `∀PO`-free fragment.
- [Split forest](approaches/SplitForest/Overview.md): the picture of the models, which survives in the cone scheme.
- [Tableaux](approaches/Tableaux/Overview.md) · [certificates by hand](approaches/NoAutomataCertificate/Overview.md) · [tree automata](approaches/Automata_Parity/Overview.md) ·
  [certificates in Lean](approaches/Lean_F6/Overview.md) · [regular covers](approaches/RegularCovers/Overview.md), which gave the normal form.

---

## Reasoners, and a GIS example spanning 23 years

Three programs in [`src/`](src/) search for models or refutations. None decides the full logic, and none can.

| Program | What its answers are worth |
|---|---|
| [`midelora_tableau.py`](src/midelora_tableau.py), the **reference reasoner**: the tableau of Wessel's dissertation (2008), with `EQ` as identity | sound and complete by a [proof on paper](papers/midelora_calculus/README.md) (not reviewed). These two words hold without a size limit, and then it runs forever on some satisfiable concepts: those that have only infinite models. With a limit it stops and answers `UNKNOWN` |
| [`cover_tree_tableau.py`](src/cover_tree_tableau.py) | incomplete: it rejects some satisfiable concepts ([`ERRATA.md`](ERRATA.md), E2). Until 18 April 2026 it also accepted some unsatisfiable ones (E3); none is known since the repair |
| [`alcircc5_reasoner.py`](src/alcircc5_reasoner.py) | for comparison only: it wrongly rejects some satisfiable concepts with cycles |

They agree on a test suite of 911 concepts. (The wrong answers named in the table are on concepts that are not in this suite.)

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
