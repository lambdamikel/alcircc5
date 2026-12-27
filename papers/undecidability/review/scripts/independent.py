#!/usr/bin/env python3
"""Private RCC5 referee checks. Python 3.9+, standard library, no input required."""
from pathlib import Path
from itertools import product
from collections import defaultdict
import re
import hashlib

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / 'original/lean/UndecidableStandalone.lean'
R = ('eq','pp','ppi','po','dr')
CV = dict(zip(R, ('eq','ppi','pp','po','dr')))
I = range(5)

def relation(x,y):
    # Nonempty sets, represented as bit vectors.
    if x == y: return 'eq'
    if not x & y: return 'dr'
    if x & y == x: return 'pp'
    if x & y == y: return 'ppi'
    return 'po'

def derive():
    t = defaultdict(set)
    counts = 0
    witnesses = {}
    # Each of the seven nonempty membership patterns may occur or not.
    for support in range(128):
        x,y,z = [sum(1 << (m-1) for m in range(1,8)
                     if (m & b) and (support & (1 << (m-1)))) for b in (1,2,4)]
        if not x or not y or not z: continue
        counts += 1
        a,b,c = relation(x,y),relation(y,z),relation(x,z)
        t[a,b].add(c)
        witnesses[a,b,c] = min(witnesses.get((a,b,c),8),bin(support).count('1'))
        assert CV[a] == relation(y,x)
    return t, counts, witnesses

def compare(t):
    raw = LEAN.read_bytes()
    s = raw.decode()
    conv = s.split('def conv :',1)[1].split('/--',1)[0]
    assert dict(re.findall(r'\| (\w+) => (\w+)',conv)) == CV
    body = s.split('def comp :',1)[1].split('/--',1)[0]
    lines = [x.strip() for x in body.splitlines() if x.strip().startswith('|')]
    assert lines[:2] == ['| eq, b => [b]', '| a, eq => [a]']
    copied = {(a,b):{b if a=='eq' else a} for a,b in product(R,repeat=2) if 'eq' in (a,b)}
    for line in lines[2:]:
        a,b,c = re.fullmatch(r'\| (\w+), (\w+) => \[(.*)\]',line).groups()
        assert (a,b) not in copied
        copied[a,b] = set(c.split(', '))
    assert copied == dict(t)
    print('Lean source SHA-256',hashlib.sha256(raw).hexdigest())
    print('conv and 25 comp cells match the independent derivation.')
    for a in R:
        print(a.ljust(4),' '.join(','.join(c for c in R if c in t[a,b]).ljust(17) for b in R).rstrip())

def eta(nodes,less,disj):
    # x in S maps to the actual ordered pair points (i,j) with i<=x or j<=x.
    # Use bit i*N+j for point (i,j). Build the row/column unions for each i.
    n = len(nodes)
    assert n and len(set(nodes))==n
    star = dict.fromkeys(nodes,0)
    for i,x in enumerate(nodes):
        assert not less(x,x) and not disj(x,x)
        for j,y in enumerate(nodes):
            assert disj(x,y)==disj(y,x)
            if not disj(x,y):
                bit = 1 << (i*n + j)
                star[x] |= bit
                star[y] |= bit
    sets = star.copy()
    for x,y in product(nodes,repeat=2):
        if less(y,x): sets[x] |= star[y]
    assert all(sets.values()) and len(set(sets.values()))==n
    edges = {x:{r:set() for r in R} for x in nodes}
    for x,y in product(nodes,repeat=2):
        r = relation(sets[x],sets[y])
        assert (r=='eq') == (x==y)
        assert (r=='pp') == less(x,y)
        assert (r=='dr') == disj(x,y)
        edges[x][r].add(y)
    return edges

# Interpret the paper's clauses extensionally over all regions.
def chain_checks(nodes,e,v,a):
    C = [v['c',a,i] for i in I]
    U = [v['u',a,i] for i in I]
    B,T = v['b',a],v['t',a]
    A = set.union(*C)
    assert B <= C[0] and T <= C[0]
    for x in B:
        assert not (e[x]['ppi'] & A or e[x]['po'] & C[4])
    for x in T:
        assert not (e[x]['pp'] & A or e[x]['po'] & C[1])
    for i in I:
        for x in C[i]:
            assert not (e[x]['dr'] & A)
            assert all(x not in C[j] for j in I if j != i)
            assert all(not e[x]['po'] & C[j] for j in I if (j-i)%5 not in (1,4))
            assert x in T or e[x]['po'] & C[(i+1)%5]
        for x in U[i]:
            assert e[x]['po'] & C[i]
            assert all(not e[x]['po'] & C[j] for j in I if j != i)
            assert not (e[x]['ppi'] & A or e[x]['po'] & T)
    assert set(nodes)==set(e)

def evaluate(M,nodes,e,v,h):
    def state(q):
        if q < len(M): return v['q',q]
        return set(nodes) if h else set()
    root = ('z',0)
    if root not in state(0): return False
    for a in range(3):
        if root not in v['u',a,0] or not e[root]['po'] & v['b',a]: return False
    for q,ins in enumerate(M):
        op,r,*targets = ins
        for i,j,k in product(I,repeat=3):
            guards = v['q',q] & v['u',0,i] & v['u',1,j] & v['u',2,k]
            for x in guards:
                def nxt(target,delta):
                    u = [i,j]
                    u[r] = (u[r]+delta)%5
                    return bool(e[x]['po'] & state(target) & v['u',0,u[0]] &
                                v['u',1,u[1]] & v['u',2,(k+1)%5])
                if op=='+':
                    if not nxt(targets[0],1): return False
                else:
                    zero = e[x]['po'] & v['b',r] and nxt(targets[0],0)
                    if not (zero or nxt(targets[1],-1)): return False
    return True

def run(M):
    q,m,n=0,0,0
    out = []
    while True:
        out.append((q,m,n))
        if q>=len(M): return out
        if len(out)>100: raise RuntimeError('test program did not halt within bound')
        op,r,*targets=M[q]
        a=[m,n]
        if op=='+':
            a[r]+=1
            q=targets[0]
        elif a[r]:
            q=targets[1]
            a[r]-=1
        else: q=targets[0]
        m,n=a

def model(M):
    trace=run(M)
    H=len(trace)-1
    last=5*(H+1)
    v=defaultdict(set)
    nodes=[]
    for a,l in product(range(3),range(last+1)):
        x=('c',a,l)
        nodes.append(x)
        v['c',a,l%5].add(x)
        if l==0: v['b',a].add(x)
        if l==last: v['t',a].add(x)
    pos=[]
    for k,(q,m,n) in enumerate(trace):
        z=('z',k)
        nodes.append(z)
        pos.append([m,n,k])
        for a in range(3): v['u',a,pos[k][a]%5].add(z)
        if q<len(M): v['q',q].add(z)
    def lt(x,y):
        if y[0]=='z': return False
        _,a,l=y
        if x[0]=='z': return pos[x[1]][a] < l
        return x[1]==a and x[2]+2<=l
    def dj(x,y):
        if x[0]=='c' and y[0]=='c': return False
        if x[0]=='c': x,y=y,x
        if y[0]=='c': return y[2] < pos[x[1]][y[1]]
        return abs(x[1]-y[1])>=2
    assert len(nodes)==16*H+19
    edges=eta(nodes,lt,dj)
    for a in range(3): chain_checks(nodes,edges,v,a)
    assert evaluate(M,nodes,edges,v,True)
    assert not evaluate(M,nodes,edges,v,False)
    if H:
        v['u',2,H%5].remove(('z',H))
        assert not evaluate(M,nodes,edges,v,True)
    return H,len(nodes),trace

def small_examples():
    for kind in ('sharp','zero'):
        walk=list(range(6))
        nodes=walk+['u','v']
        lt={(i,j) for i in walk for j in walk if i+2<=j}
        lt.update(('u',j) for j in (2,3,4,5))
        dj={('u',1)}
        v=defaultdict(set)
        for l in walk: v['c',0,l%5].add(l)
        v['b',0]={0}
        v['t',0]={5}
        v['u',0,0]={'u'}
        if kind=='sharp':
            lt.update(('v',j) for j in (2,4,5))
            dj.update([('v',0),('v',1)])
            v['u',0,3]={'v'}
        else:
            lt.add((0,'v'))
            lt.update(('v',j) for j in (2,3,4,5))
            dj.add(('u',0))
            v['c',0,0].add('v')
        e=eta(nodes,lambda x,y:(x,y) in lt,lambda x,y:(x,y) in dj or (y,x) in dj)
        chain_checks(nodes,e,v,0)
        def at(x,p):
            return (x in v['u',0,p%5] and set(range(p+2,6)) <= e[x]['pp']
                    and set(range(p-1)) <= e[x]['dr'] and 5 in e[x]['pp'])
        assert at('u',0) and 'v' in e['u']['po']
        if kind=='sharp':
            assert at('v',3) and 0 in e['u']['po'] and 3 in e['v']['po']
        else:
            assert 0 in e['u']['dr'] and 1 in e['v']['po']
        print(kind,'8-region local example verified')

if __name__=='__main__':
    if not __debug__: raise SystemExit('Run without -O so assertions are active.')
    table,count,w=derive()
    print('supports with X,Y,Z nonempty:',count,'triples:',len(w),'largest minimum points:',max(w.values()))
    compare(table)
    small_examples()
    cases={
        'empty':[],
        'far exit':[('+',1,700)],
        'zero0':[('-',0,10,0)],
        'zero1':[('-',1,7,0)],
        'three':[('+',0,1),('-',0,0,2),('-',0,3,0)],
        'interleaved':[('+',0,1),('+',1,2),('-',0,0,3),('-',1,0,4),('-',0,5,0),('-',1,6,0)],
        'wrap': [('+',0,q+1) for q in range(6)]+[('+',1,q+1) for q in range(6,11)]
              + [('-',0,12,11),('-',1,13,12)]}
    total=0
    for name,M in cases.items():
        h,n,trace=model(M)
        total+=n*n
        print(name,'H',h,'N',n,'top accepts, bot rejects', 'clock deletion rejected' if h else '')
        print('  ',trace)
    print(total,'ordered pairs checked in the seven run models.')
