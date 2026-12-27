#!/usr/bin/env python3
"""Independent challenge to Lemma 13. No Python solver bindings required.
Requires the Z3 executable or libz3. Terms can alias. Unnamed elements are unrestricted.
"""
import ctypes as ct
from ctypes.util import find_library
from itertools import product
import shutil,subprocess

def run(s):
    if shutil.which("z3"):
        return subprocess.run(["z3","-in"],input=s,text=True,check=True,capture_output=True).stdout
    so = find_library("z3")
    if not so: raise SystemExit("Install z3 or libz3 for this optional check.")
    z = ct.CDLL(so)
    ptr = ct.c_void_p
    def fn(name,res,*args):
        f=getattr(z,"Z3_"+name)
        f.argtypes=args
        f.restype=res
        return f
    cfg=fn("mk_config",ptr)()
    ctx=fn("mk_context",ptr,ptr)(cfg)
    fn("del_config",None,ptr)(cfg)
    try:
        return fn("eval_smtlib2_string",ct.c_char_p,ptr,ct.c_char_p)(ctx,s.encode()).decode()
    finally: fn("del_context",None,ptr)(ctx)

def test(L):
    # Walk c0,...,cL, a region z at p, successor w with U_j and a witness x in C_j.
    # No ordering at distance >=2 is assumed. No distinctness assumptions.
    c=['c'+str(i) for i in range(L+1)]
    nodes=c+['x','z','w']
    s=['(set-logic QF_UF)','(set-option :timeout 15000)','(declare-sort S 0)',
       '(declare-fun lt (S S) Bool)','(declare-fun d (S S) Bool)',
       '(define-fun po ((a S)(b S)) Bool (not (or (= a b) (lt a b) (lt b a) (d a b))))']
    s += [f'(declare-const {v} S)' for v in nodes]
    def add(x): s.append('(assert '+x+')')
    for a in nodes:
        add(f'(not (lt {a} {a}))')
        add(f'(not (d {a} {a}))')
    for a,b in product(nodes,repeat=2):
        add(f'(= (d {a} {b}) (d {b} {a}))')
        add(f'(=> (lt {a} {b}) (not (d {a} {b})))')
    for a,b,f in product(nodes,repeat=3):
        add(f'(=> (and (lt {a} {b})(lt {b} {f}))(lt {a} {f}))')
        add(f'(=> (and (lt {a} {b})(d {b} {f}))(d {a} {f}))')
    def chain(a,i,b,j):
        add(f'(not (d {a} {b}))')
        if i!=j: add(f'(not (= {a} {b}))')
        if (i-j)%5 not in (1,4): add(f'(not (po {a} {b}))')
    def ends(a,i):
        add(f'(not (lt {a} c0))')
        add(f'(not (lt c{L} {a}))')
        if i==4: add(f'(not (po {a} c0))')
        if i==1: add(f'(not (po {a} c{L}))')
    for i,a in enumerate(c):
        ends(a,i%5)
        for j,b in enumerate(c): chain(a,i%5,b,j%5)
        if i: add(f'(po {c[i-1]} {a})')
    add('(po z w)')
    add('(po w x)')
    add(f'(not (po w c{L}))')
    def at(a,p):
        if not 0<=p<=L: return 'false'
        terms=[f'(lt {a} c{L})']
        terms += [f'(lt {a} c{i})' for i in range(p+2,L+1)]
        terms += [f'(d {a} c{i})' for i in range(p-1)]
        return '(and '+' '.join(terms)+')'
    tests=[]
    for p,delta in product(range(L+1),(-1,0,1)):
        s.append('(push 1)')
        j=(p+delta)%5
        add(at('z',p))
        ends('x',j)
        for i,b in enumerate(c):
            chain('x',j,b,i%5)
            add(f'(not (lt {b} w))')
            if i%5!=j: add(f'(not (po w {b}))')
        # Positive control: is even the antecedent consistent?
        s.append('(check-sat)')
        add('(not '+at('w',p+delta)+')')
        s.extend(['(check-sat)','(pop 1)'])
        tests.append((p,delta))
    answers=run('\n'.join(s)+'\n').split()
    assert len(answers)==2*len(tests),answers
    controls=[]
    for ix,case in enumerate(tests):
        pos,bad=answers[2*ix:2*ix+2]
        assert pos in ('sat','unsat') and bad=='unsat',(case,pos,bad)
        if pos=='sat': controls.append(case)
    assert all((p,d) in controls for p,d in tests if p<L and 0<=p+d<L)
    print('Last index',L,'cases',len(tests),'feasible antecedents',len(controls),
          'violations UNSAT',len(tests),'infeasible antecedents',[t for t in tests if t not in controls])

if __name__=='__main__':
    if not __debug__: raise SystemExit('Run without -O.')
    for length in (5,10,15): test(length)
