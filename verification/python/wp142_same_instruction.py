#!/usr/bin/env python3
"""wp142: when may two visits to the same instruction share one region?

Checks the claims of Section 3.8 of papers/why_full_logic_undecidable.tex with
real sets. The machine  0: inc 0 1;  1: dec 0 0 0  adds one, subtracts one, and
never halts.

  A  WITHOUT the clock (two rulers), two configuration regions that are each
     other's successor satisfy every axiom, with halting allowed and with halting
     forbidden. With two rulers of six regions this is a finite model with 14
     regions, although the machine does not halt. So the clock is needed for the
     theorem about finite models.
  B  Control: with one of the two regions missing, the check fails.
  C  WITH the clock the same two regions are no model any more.
  D  Two visits with the same name and the same colour (numbers 2 and 7) cannot
     exchange their successors, and within reach the colour asked for occurs once.
"""
from itertools import product
def rel(x,y):
    if x==y: return "EQ"
    if x<y: return "PP"
    if x>y: return "PPI"
    return "PO" if x&y else "DR"
def c1(l): return set(range(2*l+1))|{2*l+3}
def z1(p): return {2*p,2*p+2}
def build(M,confs,L,clock):
    """regions: rulers 0..L (last = T, L%5==0), one box per entry of confs=(q,m,n,k)."""
    n=3 if clock else 2; U=range(2*L+4)
    regs=[];lab=[]
    for a in range(n):
        for l in range(L+1):
            regs.append(frozenset(t for t in product(U,repeat=n) if t[a] in c1(l)))
            s={("C",a,l%5)}
            if l==0:s.add(("B",a))
            if l==L:s.add(("T",a))
            lab.append(s)
    for (q,*pos) in confs:
        regs.append(frozenset(product(*[z1(p) for p in pos[:n]])))
        s={("U",a,pos[a]%5) for a in range(n)}
        if q<len(M): s.add(("Q",q))
        lab.append(s)
    return n,regs,lab
def check(M,n,regs,lab,halt_ok):
    N=len(regs);R=[[rel(x,y) for y in regs] for x in regs];bad=[]
    if len(set(regs))<N: bad.append("equal regions")
    ex=lambda x,r,f: any(R[x][y]==r and f(lab[y]) for y in range(N))
    al=lambda x,r,f: all(f(lab[y]) for y in range(N) if R[x][y]==r)
    has=lambda *t: (lambda s: t in s)
    no=lambda *t: (lambda s: t not in s)
    def nxt(x,q,*col):
        want={("U",a,c%5) for a,c in enumerate(col)}
        return ex(x,"PO",lambda s: want<=s and ((("Q",q) in s) if q<len(M) else halt_ok))
    for x in range(N):
        for a in range(n):
            for i in range(5):
                if ("C",a,i) in lab[x]:
                    for j in range(5):
                        if not al(x,"DR",no("C",a,j)): bad.append(("C-DR",x))
                        if j!=i and ("C",a,j) in lab[x]: bad.append(("two colours",x))
                        if not(j==(i+1)%5 or i==(j+1)%5) and not al(x,"PO",no("C",a,j)): bad.append(("C-PO",x,j))
                    if ("T",a) not in lab[x] and not ex(x,"PO",has("C",a,(i+1)%5)): bad.append(("C-next",x))
                if ("U",a,i) in lab[x]:
                    if not ex(x,"PO",has("C",a,i)): bad.append(("U-wit",x))
                    for j in range(5):
                        if j!=i and not al(x,"PO",no("C",a,j)): bad.append(("U-PO",x,j))
                        if not al(x,"PPI",no("C",a,j)): bad.append(("U-PPI",x,j))
                    if not al(x,"PO",no("T",a)): bad.append(("U-T",x))
            if ("B",a) in lab[x]:
                if ("C",a,0) not in lab[x] or not al(x,"PO",no("C",a,4)) or any(not al(x,"PPI",no("C",a,j)) for j in range(5)): bad.append(("B",x))
            if ("T",a) in lab[x]:
                if ("C",a,0) not in lab[x] or not al(x,"PO",no("C",a,1)) or any(not al(x,"PP",no("C",a,j)) for j in range(5)): bad.append(("T",x))
        for q,ins in enumerate(M):
            if ("Q",q) in lab[x]:
                for col in product(range(5),repeat=n):
                    if all(("U",a,col[a]) in lab[x] for a in range(n)):
                        k=[col[2]+1] if n==3 else []
                        i=list(col[:2])
                        if ins[0]=="inc":
                            i[ins[1]]+=1; ok=nxt(x,ins[2],*i,*k)
                        else:
                            r=ins[1]; j=i[:]; j[r]+=4
                            ok=(ex(x,"PO",has("B",r)) and nxt(x,ins[2],*i,*k)) or nxt(x,ins[3],*j,*k)
                        if not ok: bad.append(("step",x,q))
    s=[x for x in range(N) if ("Q",0) in lab[x] and all(("U",a,0) in lab[x] and ex(x,"PO",has("B",a)) for a in range(n))]
    if not s: bad.append("no start")
    return bad
ok = True
def report(name, good):
    global ok
    ok = ok and good
    print(("PASS " if good else "FAIL ") + name)

loop = [("inc", 0, 1), ("dec", 0, 0, 0)]
two, one = [(0, 0, 0, 0), (1, 1, 0, 1)], [(0, 0, 0, 0)]
g = build(loop, two, 5, False)
report("A1 no clock, halting allowed: %d regions, no axiom violated" % len(g[1]), len(g[1]) == 14 and check(loop, *g, True) == [])
report("A2 no clock, halting forbidden: no axiom violated", check(loop, *g, False) == [])
g = build(loop, one, 5, False)
report("B  control, second region missing: the step fails", [b[0] for b in check(loop, *g, True)] == ["step"])
g = build(loop, two, 5, True)
report("C  with the clock: the step back to the first region fails", [b[0] for b in check(loop, *g, True)] == ["step"])
report("D1 region 2 overlaps 3 and is disjoint from 8", rel(z1(2), z1(3)) == "PO" and rel(z1(2), z1(8)) == "DR")
report("D2 c_5 contains region 2 and is disjoint from region 8", rel(z1(2), c1(5)) == "PP" and rel(z1(8), c1(5)) == "DR")
report("D3 within reach the colour asked for occurs once (numbers 0 to 39, three moves)",
       all([w for w in range(80) if abs(w - p) <= 3 and w % 5 == (p + d) % 5] == [p + d]
           for p in range(40) for d in (1, 0, -1) if p + d >= 0))
report("D4 at zero nothing within reach has the previous colour", not [w for w in range(4) if w % 5 == 4])
print("ALL PASS" if ok else "FAILED")
raise SystemExit(0 if ok else 1)
