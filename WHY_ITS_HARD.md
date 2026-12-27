# Why This Problem Was Hard, and What the Answer Is

*A plain-language companion to the ALCI_RCC5 project. No proofs and almost no
symbols. If you have never seen a description logic, start here.*

*Rewritten on 26 December 2026, the day the question was answered, and given
pictures on 27 December. Earlier
versions of this guide explained why the question was open, and leaned towards
the wrong answer. They are in the repository's history; §8 says what was wrong
with them.*

---

## 1. The question

There is a small language for describing **regions**: blobs, disks, countries,
rooms, and how they fit together. In it one can say things like "every region
that overlaps the kitchen also overlaps the hallway", or "there is a park that
is separate from every building". The question about this language is easy to
state:

> **Is there an automatic procedure that takes any such description, always
> stops, and correctly says whether *some* arrangement of regions fits it?**

A description that fits no arrangement contradicts itself. "This region is
inside that one, and separate from it" is an easy example. Most contradictions
are better hidden.

Michael Wessel asked the question in 2002. **The answer is no.** There is no
such procedure, and there never will be one. It is not that we have not found
it: it cannot exist. This guide explains how one can know such a thing, why
the answer took so long, and what can be done all the same.

*How sure is this?* The proof is checked by a computer, line by line, and a
second AI system from another company went through it and found no gap. **No
human expert has reviewed it yet.** If you are one, you are very welcome.

---

## 2. Five ways two regions can relate

Everything is built from five relationships. Take two blobs.

- **Separate** (DR): they share no point.
- **Overlap** (PO): they share something, and neither is inside the other.
- **Inside** (PP): the first is part of the second, like a coin on a table top.
- **Around** (PPI): the reverse; the table top around the coin.
- **Equal** (EQ): the same region.

Two facts matter.

1. **Exactly one of the five holds** for any two regions. There is no "unknown"
   and no "unrelated".
2. **They force each other.** If the coin is inside the table top, and the
   table top is separate from the moon, then the coin is separate from the
   moon. Nobody has to say so. If the coin overlaps a stain and the stain is
   inside the table cloth, then the coin overlaps the cloth or lies inside it;
   it cannot be separate from it.

From these two facts follows the sentence on which everything below turns:

> **If two regions are forbidden to overlap, they are nested or separate.**
> There is nothing in between.

---

## 3. How can one know that a procedure does not exist?

By an old trick. No procedure can look at an arbitrary computer program and
always tell correctly whether the program will ever stop. This goes back to Alan
Turing in 1936. It is a theorem, not a lack of ideas.

Now suppose that for every program we can write a description such that

> *an arrangement of regions fits the description exactly if the program runs
> forever.*

Then a procedure for descriptions would also be a procedure for programs, and
that one does not exist. So all we have to do is to **make regions imitate a
computer**.

The computer may be a very simple one. It is enough to have two counters,
each holding a whole number, and a short program that can add one, subtract
one, and ask whether a counter is zero. Such machines can compute everything
that a real computer can, only slowly.

So the question becomes: *how do you store a number in a heap of blobs, and how
do you add one or subtract one?*

---

## 4. A ruler made of regions

**A number is a place.** Take regions c0, c1, c2, … that grow like the rings of
a tree. Now put another region z on the picture, across the border of one of
them.

![Growth rings c0 to c4; the region z lies across the border of c2 and stands for the number 2](papers/readme_figures/number_place.png)

The number of that border is the number of z. It can be two or two million.
Nothing is written on z, and this matters: a description is a finite text, so
it cannot have a name for every number. The number is in how z relates to the
rings. The small ones at the beginning are **separate** from z, the big ones
further out go **around** z, and at one place in between z sits.

If you cut a thin slice out of the rings, from the centre outwards, you get a
strip with marks on it: a ruler, in the sense of a measuring stick.

**Why z cannot be stretched.** Regions can have any size, so what stops us from
pulling z across many borders? A law that is part of the description. The
border lines have five colours in rotation. Only the lines are coloured, not the
areas inside, like plates with a painted rim. z has the colour of the border that it crosses, and
the law says: z may cross only a border of its own colour, and it may not swallow
a whole ring. Lying completely *inside* a ring is always allowed, whatever the
colour of its border. So every other ring is either completely around z or
completely apart from it. A stretched z would lie partly inside and partly outside
the next ring. It would cross a border of another colour, and the law forbids that.

The law is about the borders of the rings only. Two regions like z may overlap each
other, whatever colours they have. They do not have to cross a wrong border for this. A region at
2 and a region at 3 meet in the gap between border 2 and border 3: the first one
is still completely inside ring 3, and the second one completely outside ring 2.

**Adding one and subtracting one.** Ask z for a neighbour w that *overlaps* it.
If w sat far further along, some ring between them would go around z and be
separate from w. Then z and w would be separate too, and they are not. So w is
at most three marks away, in one direction or the other. (In the picture below even two
would be too far. But the real rings are less tidy than the picture, and what is certain
is only "at most three".) The five colours make
this exact. Among the places within reach, the next
colour occurs only once, and so does the previous colour. If we ask that w has
the *next* colour, w is exactly one step further out. If we ask for the
*previous* colour, w is exactly one step further in.

![The rings as a ruler, with one step out and one step in; below, the numbers with their five colours](papers/readme_figures/one_step.png)

**Asking for zero.** If z overlaps the first ring, it is at zero.

**The next ring.** One difficulty is left. The description has to force the
rings themselves, and for this it must be able to say "the next ring". "A
larger ring" is not enough, because all the later ones are larger. So each ring
gets a small tab that sticks out of the next ring and of no later one.
Then every ring **overlaps the next one** and is **inside all the ones after
that**, and "next" and "later" are two different relationships.

![The rings with tabs; each tab sticks out of the next ring and of no later one](papers/readme_figures/ruler.png)

The description can enforce this. Between rings it forbids separation, and it allows
overlap only if their borders have neighbouring colours. All other pairs of rings must
then be nested. (This is a law for the rings. The law for z is the stricter one above.)

That is the whole mechanism. A
[separate explainer](papers/why_full_logic_undecidable.pdf) goes through it
step by step.

---

## 5. Two counters

We need two numbers, and they have to change together. This sounds as if two
rulers had to be kept in step, and for months we believed that this cannot be
done. It need not be done. Use **two rulers that have nothing to do with each
other**, each with its own names for the five colours, and let one region z sit on both. The
law of §4 holds for each ruler separately. Its place on the first ruler is the
first number, its place on the second ruler is the second.

It is like a point on a map. It has a longitude and a latitude at the same
time, and nobody has to synchronize the two axes.

![Five steps of a program as overlapping boxes on two rulers](papers/readme_figures/two_counters.png)

One step of the program is another region w that overlaps z and has the right
colour on each ruler: the next one, the previous one, or the same. A program that runs forever becomes an endless string of
overlapping regions, and a program that stops makes the description
contradictory.

---

## 6. What the answer means, and what it does not mean

- **It does not mean that descriptions cannot be analysed.** For very many of
  them the answer is easy, and programs find it. It means that no program can
  be right on *all* of them and always stop.
- **One half can be done.** There is a procedure that discovers every
  contradiction sooner or later. If the description is consistent, that
  procedure may run forever, and while it runs you do not know whether it is
  about to finish.
- **Some consistent descriptions cannot be certified.** One would like a finite
  blueprint for every possible arrangement, something that can be written down
  and checked. Whatever kind of blueprint one invents, as long as checking it is a
  mechanical job, some consistent descriptions have none. Looking for such a
  blueprint was the main occupation of this project.
- **Finite arrangements do not help.** The question whether some *finite*
  arrangement fits is undecidable too.
- **It is about descriptions in general.** The language needs all of its
  "everything that …" statements for this proof, above all "everything I
  overlap is such-and-such". Without that one, the picture changes completely.

---

## 7. What can be decided

**Drop one phrase, and there is a procedure.** Take away the ability to say
"*everything that I overlap* is such-and-such". Then the problem is decidable,
and the procedure is verified by a computer. The reason fits in two sentences.
Whenever the rules leave open how two regions relate, one can let them overlap,
*unless some statement objects to overlap*. Only the dropped phrase can object.

The arrangements that this procedure builds have the shape that Michael Wessel
had in mind from the beginning, the **split forest**: family trees of nested
regions, with overlap and separation as cross-links between the branches. Containment
is the vertical direction, the cross-links are the horizontal one.

The ruler of §4 is made with exactly the dropped phrase. So the border between
"there is a procedure" and "there is none" has been approached from both sides
and has become quite narrow.

Two remarks. The verified procedure is a proof that a procedure exists; it is
far too slow to be used. And there are other corners with an answer: the coarser
logic of the 2003 report, which does not distinguish overlap from containment, and
a few more ([details](papers/pofree_fragment_arxiv.pdf)).

**What we have not settled.** One part of the language never distinguishes "overlaps"
from "is separate from", only "nested" from "not nested". It is the same as a
logic that others have studied for more than ten years, statements with two
variables about a single ordering. Whether there is a procedure for it
was not known for a long time. In December 2026 a
[preprint](https://arxiv.org/abs/2612.26503) announced that there is one; we have
not checked its proof. The proof described here says nothing about it, because the
ruler needs separation.

---

## 8. Why it took so long

The proof is short, and nothing in it is advanced. It could have been found in
2003. It is worth knowing why it was not.

**Undecidable was taken to mean "it can draw a grid".** The usual way to
imitate a computer is to write its memory, row by row, on squared paper. Then
going right and up has to lead to the same square as going up and right. The
2003 report found no way to force this. The language can make two regions the same
in one place, but whoever tries it at every corner makes all the squares fall
together. No way around that is known, and we took it as the end of the matter. But a machine with two counters has no memory to write down. It has
only a history, one step after the other, and a string of regions is enough.

**A good idea was dropped too early.** In the first days of this project, on
1 April 2026, Michael suggested storing counters on two chains. The AI
answered that the chains cannot be synchronized. That was true for one way of
doing it. It was written down as if it were true for all of them. The idea was
dismissed once more on 19 April, and after that nobody came back to it for eight
months. Meanwhile the missing half lay in one of our own papers. On 3 April it
described regions that each have an exact place on a chain, as an example that a
certain procedure cannot handle. We called it a gap and tried to close it.

**The hopeful signs were real, but they were about something else.** A long
nested ladder can be replaced by a loop: "from here on it continues like this".
Many relationships are forced, so they cost nothing to record; the earlier
versions of this guide called them *shadows*. And every attempt to force a big
crowd of independent regions failed. From all this we concluded that the
arrangements stay simple. "Width is probably bounded", this guide said. But
in the ruler nothing looks complicated either. The relationships there are
very regular. What makes them powerful is that a region's place among
infinitely many others is a number, and that no loop can tell place 7 from
place 12, since both have the same colour.

**One wall, seen from two sides?** An earlier version of this guide had a favourite
sentence: the failure to prove the problem decidable and the failure to prove
it undecidable are one and the same wall, because the five relations are too
loose to pin anything down. It was a good story, and it was wrong. The
statement "I overlap no region of this kind" pins down a great deal. It was the
statement that broke each of our procedures. We looked at it as an obstacle and
did not ask what one could build with it.

**Failures were counted on one side only.** When an attempt to prove
undecidability failed, we took it as a sign that the problem is decidable. When
an attempt to prove decidability failed, we repaired it. There were more than
twenty rounds of repair.

If there is a lesson, it is this: when every attempt to tame something breaks at
the same place, find out what that place can *do*.

---

## 9. What this project is

- **A question asked by a human, worked on by AI systems.** Michael Wessel posed
  the problem, supplied the central picture and steered the work. The proofs,
  programs and texts were written by several generations of AI models from two
  companies.
- **An adversarial method.** Every claim was given to a fresh reviewer with the
  task of breaking it. Of the first twenty-two reviews, all but three found
  something. Reviewers who knew nothing about how a proof had come about found
  more than those who did.
- **Machine-checked where it counts.** The undecidability proof, the procedure
  for the smaller language, and the link to the logic of orderings are checked by
  the proof assistant Lean. What a computer cannot check is whether the
  definitions say what we mean. That is what human readers are needed for.
- **A complete record.** The wrong turns are in the repository as well, dated and
  mostly explained. [`ERRATA.md`](ERRATA.md) lists the corrections to published
  statements.

---

## 10. In one paragraph

Regions relate in five ways, and forbidding one of them, overlap, leaves only
"nested" or "separate". With this one can build a ruler out of regions, give any
other region a position on it, and move that position by exactly one. Two rulers
and one string of regions imitate a computer with two counters. So a procedure
that decides all descriptions would decide which programs stop, and that is
impossible. The idea was missed for so long because "imitating a computer" was
taken to mean "drawing a grid". If one gives up the phrase "everything that I overlap", the problem
becomes solvable, and there is a verified procedure for it.

---

**Where to go next**

| If you want … | read |
|---|---|
| the proof, explained with pictures | [`papers/why_full_logic_undecidable.pdf`](papers/why_full_logic_undecidable.pdf) |
| the proof itself (8 pages) and the Lean files | [`papers/undecidability/`](papers/undecidability/README.md) |
| why the smaller language is decidable | [`papers/why_po_free_decidable.pdf`](papers/why_po_free_decidable.pdf) |
| the whole story, with history and references | [`papers/overview_arxiv.pdf`](papers/overview_arxiv.pdf) |

*This guide is informal. Where it and the formal files disagree, the formal files
are right.*
