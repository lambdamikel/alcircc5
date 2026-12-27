#!/usr/bin/env python3
"""wp141: do the drawings of the encoding show the relations that they claim?

The explainer, the paper, the overview, the slides and the README share the
drawings in papers/encoding_figures.tex. This program rebuilds the drawn shapes
from the same coordinates as sets of grid points and compares every RCC5
relation with the intended one:

  A  growth rings: a region across the border of c_p stands for p
  B  the slice through the rings (the ruler with marks)
  C  the ruler with tabs: c_k PO c_{k+1}, c_k PP c_l for l >= k+2
  D  numbers and colours: five colours make +1, 0 and -1 exact, four do not
  E  two counters: five boxes in the plane
  F  two neighbouring regions meet between two borders, and neither crosses
     the border of the other
  G  no stretching, the wall, and the same instruction at two places
  H  two stickers three marks apart that overlap, because they lie on tabs,
     as a drawing and as sets of numbers; four marks apart never happens
     among all small stickers over these rings

It is a check of pictures, not of the proof. The proof is in
papers/undecidability/ and in formal/Undecidable.lean.
"""
import itertools

def rel(a, b):
    if a == b: return "EQ"
    if a < b: return "PP"
    if a > b: return "PPI"
    return "PO" if a & b else "DR"

def position(p, l):
    """intended relation of a region at position p to ring l"""
    return "DR" if l < p else "PO" if l == p else "PP"

fails = 0
def check(name, bad, n):
    global fails
    fails += len(bad)
    print(f"{name}: {n} relations, {len(bad)} wrong {bad[:3] if bad else ''}")

# A: discs of radius 0.55+0.5k, and an ellipse across a border
S = 0.02
G = [(i, j) for i in range(-160, 161) for j in range(-160, 161)]
R = [0.55 + 0.5 * k for k in range(5)]
c = [frozenset((i, j) for i, j in G if (i*S)**2 + (j*S)**2 <= r*r) for r in R]
z = {p: frozenset((i, j) for i, j in G if ((i*S - R[p])/0.36)**2 + ((j*S)/0.26)**2 <= 1) for p in (1, 2, 3)}
bad = [(k, l) for k, l in itertools.combinations(range(5), 2) if rel(c[k], c[l]) != "PP"]
bad += [(p, l) for p in z for l in range(5) if rel(z[p], c[l]) != position(p, l)]
check("A rings", bad, 10 + 15)

# B: c_k = everything to the left of mark k
M = [1.2 + 2.2 * k for k in range(5)]
G = [(i, j) for i in range(0, 300) for j in range(-15, 16)]
c = [frozenset((i, j) for i, j in G if i*0.04 <= m) for m in M]
z = {p: frozenset((i, j) for i, j in G if ((i*0.04 - M[p])/1.35)**2 + ((j*0.04)/0.36)**2 <= 1) for p in (1, 2, 3)}
bad = [(p, l) for p in z for l in range(5) if rel(z[p], c[l]) != position(p, l)]
bad += [(p, q) for p, q in ((1, 2), (2, 3)) if rel(z[p], z[q]) != "PO"]
if rel(z[1], z[3]) != "DR": bad.append((1, 3))
check("B slice", bad, 15 + 3)

# C: boxes with rounded corners; the tab of box k lies above or below in turn
T = 0.05
def box(x0, x1, y0, y1, r):
    out = set()
    for i in range(int(-3/T), int(16/T) + 1):
        for j in range(int(-3/T), int(3/T) + 1):
            x, y = i*T, j*T
            if x0 <= x <= x1 and y0 <= y <= y1:
                cx = min(max(x, x0 + r), x1 - r); cy = min(max(y, y0 + r), y1 - r)
                if (x - cx)**2 + (y - cy)**2 <= r*r + 1e-9: out.add((i, j))
    return out
def ring(l):
    h = 0.95 + 0.36*l; s = 1 if l % 2 == 0 else -1
    return frozenset(box(-1.3 - 0.18*l, 2*l, -h, h, 0.2)
                     | box(2*l - 0.5, 2*l + 3, s*0.62 - 0.17, s*0.62 + 0.17, 0.1))
c = [ring(l) for l in range(6)]
z = [frozenset(box(2*p - 0.8, 2*p + 1.8, -0.3, 0.3, 0.15)) for p in range(5)]
def chain(k, l):
    return "EQ" if k == l else "PO" if abs(k - l) == 1 else "PP" if k < l else "PPI"
bad = [(k, l) for k in range(6) for l in range(6) if rel(c[k], c[l]) != chain(k, l)]
bad += [(p, l) for p in range(5) for l in range(6) if rel(z[p], c[l]) != position(p, l)]
bad += [(p, q) for p in range(5) for q in range(5) if (rel(z[p], z[q]) == "PO") != (abs(p - q) == 1)]
check("C ruler with tabs", bad, 36 + 30 + 25)

# D: seven numbers within reach
bad = []
for n in range(200):
    reach = range(max(0, n - 3), n + 4)
    for d in (-1, 0, 1):
        want = [n + d] if n + d >= 0 else []      # at 0 there is no way to subtract
        if [q for q in reach if q % 5 == (n + d) % 5] != want: bad.append((n, d))
check("D five colours", bad, 600)
four = [q for q in range(3, 10) if q % 4 == 7 % 4]
print("D control: with four colours, +1 from 6 would allow", four)
if four != [3, 7]: fails += 1

# E: ring k of ruler 0 is everything left of the line x=k, of ruler 1 everything below y=k
run = [(0, 0), (1, 0), (1, 1), (0, 1), (0, 2)]
G = [(i, j) for i in range(-10, 40) for j in range(-10, 40)]      # step 0.1
P = lambda i, j: (i*0.1 + 0.05, j*0.1 + 0.05)
c0 = [frozenset(g for g in G if P(*g)[0] <= k) for k in range(3)]
c1 = [frozenset(g for g in G if P(*g)[1] <= k) for k in range(3)]
z = [frozenset(g for g in G if abs(P(*g)[0] - x) <= 0.57 and abs(P(*g)[1] - y) <= 0.57) for x, y in run]
bad = [(k, 0, l) for k, (x, y) in enumerate(run) for l in range(3) if rel(z[k], c0[l]) != position(x, l)]
bad += [(k, 1, l) for k, (x, y) in enumerate(run) for l in range(3) if rel(z[k], c1[l]) != position(y, l)]
bad += [(k, k + 1) for k in range(4) if rel(z[k], z[k + 1]) != "PO"]
check("E two counters", bad, 30 + 4)

# F: z at 2 and z' at 3 (drawing encMeet); c_k = everything to the left of mark k
U = 0.02
G = [(i, j) for i in range(20, 220) for j in range(-31, 32)]
c = {k: frozenset(g for g in G if g[0]*U <= k) for k in (1, 2, 3, 4)}
z = {2: frozenset(g for g in G if 1.4 <= g[0]*U <= 2.65 and abs(g[1]*U) <= 0.34),
     3: frozenset(g for g in G if 2.35 <= g[0]*U <= 3.6 and abs(g[1]*U) <= 0.24)}
bad = [(p, k) for p in z for k in c if rel(z[p], c[k]) != position(p, k)]
if rel(z[2], z[3]) != "PO": bad.append("z z'")
if not (z[2] & z[3]) <= c[3] - c[2]: bad.append("common part")
check("F meeting between two borders", bad, 8 + 2)

# G: the drawings encStretch, encWall, encAgain; the height plays no role, so intervals are enough
c = {k: frozenset(range(-100, 100*k + 1)) for k in range(12)}
I = lambda a, b: frozenset(range(round(100*a), round(100*b) + 1))
crosses = lambda s: [k for k in c if rel(s, c[k]) == "PO"]
bad = [(a, b) for a, b, want in ((1.45, 2.55, [2]), (1.08, 2.92, [2]), (1.45, 3.5, [2, 3]), (1.45, 6.6, [2, 3, 4, 5, 6]))
       if crosses(I(a, b)) != want]
w = {2: I(1.2, 2.8), 6: I(5.2, 6.8)}
bad += [p for p in w if crosses(w[p]) != [p]]
if (rel(w[2], c[4]), rel(w[6], c[4]), rel(w[2], w[6])) != ("PP", "DR", "DR"): bad.append("wall")
s = {p: I(p - 0.62, p + 0.62) for p in (2, 3, 7, 8)}
bad += [p for p in s if crosses(s[p]) != [p]]
bad += [(p, q) for p, q in itertools.combinations(s, 2) if (rel(s[p], s[q]) == "PO") != (q == p + 1)]
check("G stretching, wall, same instruction", bad, 4 + 5 + 4 + 6)

# H: drawing encFar (rings with wider tabs), then c_k = {1..2k} + {2k+3}
def wide(l):
    h = 1.25 + 0.36*(l - 2); s = 1 if l % 2 == 0 else -1
    return frozenset(box(2.2 - 0.25*l, 2*l, -h, h, 0.2)
                     | box(2*l - 0.5, 2*l + 3, s*0.62 - 0.32, s*0.62 + 0.32, 0.1))
c = {l: wide(l) for l in (2, 3, 4, 5)}
far = {2: frozenset(box(6.3, 7.7, 0.18, 1.06, 0.12)), 5: frozenset(box(7.3, 10.55, 0.44, 0.80, 0.12))}
want = {2: {2: "PO", 3: "DR", 4: "PP", 5: "PP"}, 5: {2: "DR", 3: "DR", 4: "PP", 5: "PO"}}
bad = [(k, l) for k in c for l in c if rel(c[k], c[l]) != chain(k, l)]
bad += [(p, l) for p in far for l in c if rel(far[p], c[l]) != want[p][l]]
if rel(far[2], far[5]) != "PO": bad.append("z z'")
c = {k: frozenset(range(1, 2*k + 1)) | {2*k + 3} for k in range(1, 11)}
bad += [(k, l) for k in c for l in c if rel(c[k], c[l]) != chain(k, l)]
n = {2: frozenset({7, 8}), 5: frozenset({8, 11})}
bad += [(p, l) for p in n for l in (2, 3, 4, 5) if rel(n[p], c[l]) != want[p][l]]
if rel(n[2], n[5]) != "PO": bad.append("numbers")
def number(s):          # the rule for stickers; None if it is broken
    r = {k: rel(s, c[k]) for k in c}
    po = [k for k in r if r[k] == "PO"]
    return po[0] if len(po) == 1 and "PPI" not in r.values() else None
st = [(number(s), s) for m in (2, 3, 4) for s in map(frozenset, itertools.combinations(range(1, 20), m))]
st = [(p, s) for p, s in st if p and 3 <= p <= 7]
dist = sorted({abs(p - q) for p, s in st for q, t in st if rel(s, t) == "PO"})
near = {d: sorted({rel(s, c[p + d]) for p, s in st}) for d in (-2, -1, 0, 1, 2)}
if dist != [0, 1, 2, 3]: bad.append(dist)
if near != {-2: ["DR"], -1: ["DR", "PP"], 0: ["PO"], 1: ["DR", "PP"], 2: ["PP"]}: bad.append(near)
check("H three marks apart", bad, 16 + 8 + 1 + 100 + 8 + 1 + 2)

print("OVERALL:", "PASS" if fails == 0 else "FAIL")
raise SystemExit(fails != 0)
