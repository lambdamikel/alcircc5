#!/usr/bin/env python3
"""wp143: a region with a number cannot be stretched across several rings.

Checks Sections 3.3 and 3.4 of papers/why_full_logic_undecidable.tex by trying
every region. The rings are the sets c_l = {0..2l} + {2l+3} of the model, l < 10,
with colour l mod 5. A region is any non-empty set of the points 0..15. It is
legal if it overlaps rings of one colour only (and at least one), and contains
no ring.

  A  every legal region overlaps exactly one ring c_p, lies inside c_k for all
     k >= p+2, and is disjoint from c_k for all k <= p-2
  B  two legal regions at positions four or more apart are disjoint
  C  overlaps at distance 1, 2 and 3 do occur
  D  control: without the colour rule there are regions across several rings
"""

def rel(x, y):
    if x == y: return "EQ"
    if x < y: return "PP"
    if x > y: return "PPI"
    return "PO" if x & y else "DR"

K, P = 9, 16
rings = [frozenset(range(2 * l + 1)) | {2 * l + 3} for l in range(K + 1)]
legal, tried, stretched, okA = {}, 0, 0, True
for m in range(1, 1 << P):
    z = frozenset(i for i in range(P) if m >> i & 1)
    tried += 1
    r = [rel(z, c) for c in rings]
    if "PPI" in r or "EQ" in r: continue
    po = [k for k in range(K + 1) if r[k] == "PO"]
    if len(po) > 1: stretched += 1
    if len({k % 5 for k in po}) != 1: continue
    p = po[0]
    okA = okA and len(po) == 1 and all(r[k] == "PP" for k in range(p + 2, K + 1)) \
        and all(r[k] == "DR" for k in range(0, p - 1))
    legal.setdefault(p, []).append(z)
far = {}
for p in legal:
    for q in legal:
        if p <= q:
            far.setdefault(q - p, set()).update(rel(a, b) for a in legal[p] for b in legal[q])
tests = [
    ("A  %d regions tried, %d legal, each across exactly one border" % (tried, sum(map(len, legal.values()))),
     okA and len(legal) > 4),
    ("B  four or more places apart: always disjoint (distances %s)" % [d for d in sorted(far) if d >= 4],
     max(far) >= 4 and all(far[d] == {"DR"} for d in far if d >= 4)),
    ("C  overlaps occur at distance 1, 2 and 3", all("PO" in far[d] for d in (1, 2, 3))),
    ("D  control, no colour rule: %d regions lie across several rings" % stretched, stretched > 0),
]
for name, good in tests: print(("PASS " if good else "FAIL ") + name)
ok = all(g for _, g in tests)
print("ALL PASS" if ok else "FAILED")
raise SystemExit(0 if ok else 1)
