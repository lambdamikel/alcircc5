# The author's own checks (please read only after forming your own view)

These were written by the same AI model that wrote the proof, so they share its blind spots. None of
them is evidence for a proof step. A check that you write yourself is worth more than a rerun of these.

| file | what it does | result here |
|---|---|---|
| `one_counter_probe.py` | builds the intended set model for 63 machines (40 steps) and tests the axioms; then builds networks of necessary regions for 120 claimed one-counter runs and searches for an RCC5 solution | no axiom violated; a solution exists exactly for the correct claims |
| `two_counter_probe.py` | the same search for two counters: all 258 claims up to length 3, and 150 longer random ones (`python3 two_counter_probe.py 150`) | exactly the correct claims have a solution |
| `Export.lean`, `eval_exported_concept.py` | writes the concept for one small machine out of Lean and evaluates it on 99 actual sets; then on three falsified runs | the true run is accepted, the falsified ones are rejected |

`sh run.sh` runs all of them (under a minute; needs Lean and Python 3, no packages).

The network searches contain only the regions that the axioms force along a run, with a chain a few steps
longer than needed. They do not contain chain regions off the walk, and they do not contain tops. Those two
cases are covered by the proof (Definition 6, Lemmas 7, 8, 11 and 13 of the PDF) and by Lean, not by these scripts.
