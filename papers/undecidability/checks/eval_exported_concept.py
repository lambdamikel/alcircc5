"""Evaluate the concept EXPORTED FROM LEAN on a finite family of actual sets (naive set relation)."""
import sys
sys.setrecursionlimit(10**6)
def parse(path):
    t=open(path).read().split(); pos=0; memo={}
    def mk(*x): return memo.setdefault(x,x)
    def p():
        nonlocal pos
        o=t[pos]; pos+=1
        if o in 'TF': return mk(o)
        if o in 'an': pos+=1; return mk(o,int(t[pos-1]))
        if o in '&|': a=p(); b=p(); return mk(o,a,b)
        pos+=1; r=t[pos-1]; return mk(o,r,p())
    c=p(); assert pos==len(t); return c,len(t)
def rel(a,b): return 'eq' if a==b else 'pp' if a<b else 'ppi' if a>b else 'po' if a&b else 'dr'
def holds(c,reg,val,root):
    n=len(reg); R=[[rel(a,b) for b in reg] for a in reg]
    succ=[{r:[y for y in range(n) if R[x][y]==r] for r in ('eq','pp','ppi','po','dr')} for x in range(n)]
    ext={}
    def e(c):
        k=id(c)
        if k in ext: return ext[k]
        o=c[0]
        if o=='T': v=set(range(n))
        elif o=='F': v=set()
        elif o=='a': v={x for x in range(n) if c[1] in val[x]}
        elif o=='n': v={x for x in range(n) if c[1] not in val[x]}
        elif o=='&': v=e(c[1])&e(c[2])
        elif o=='|': v=e(c[1])|e(c[2])
        elif o=='E': w=e(c[2]); v={x for x in range(n) if any(y in w for y in succ[x][c[1]])}
        else: w=e(c[2]); v={x for x in range(n) if all(y in w for y in succ[x][c[1]])}
        ext[k]=v; return v
    return root in e(c)
def model(tr,nprog,corrupt=None):
    n=len(tr); K=5*n; reg=[];val=[]
    P=[(a,b,k) for k,(q,a,b) in enumerate(tr)]
    for ch in range(3):
        for l in range(K+1):
            s={'base'}|{('e',ch,x) for x in range(l+1) if x!=l-1}
            for k in range(n):
                p=P[k][ch]
                if l>=p: s.add(('s',k))
                if l>=p+1: s.add(('t',k))
                if k+1<n and l>=max(p,P[k+1][ch]): s.add(('h',k))
            reg.append(frozenset(s)); v={40*ch+l%5}
            if l==0: v.add(40*ch+20)
            if l==K: v.add(40*ch+30)
            val.append(v)
    root=len(reg)
    for k,(q,a,b) in enumerate(tr):
        s={('s',k),('t',k)}
        if k+1<n: s.add(('h',k))
        if k: s.add(('h',k-1))
        reg.append(frozenset(s)); v={40*ch+10+P[k][ch]%5 for ch in range(3)}
        if q<nprog: v.add(200+q)
        val.append(v)
    assert len(set(reg))==len(reg)
    if corrupt: corrupt(reg,val,root)
    return reg,val,root
if __name__=='__main__':
    top,nt=parse('enc_top.txt'); bot,_=parse('enc_bot.txt'); print('concept size (tokens)',nt)
    prog=[('i',0,1),('i',1,2),('d',0,0,3),('d',0,4,0),('d',1,0,5)]
    tr=[(0,0,0)]
    while tr[-1][0]<len(prog):
        q,a,b=tr[-1]; I=prog[q]; c=[a,b]
        if I[0]=='i': c[I[1]]+=1; q=I[2]
        elif c[I[1]]==0: q=I[2]
        else: c[I[1]]-=1; q=I[3]
        tr.append((q,*c))
    print('run',tr)
    reg,val,root=model(tr,len(prog)); print('regions',len(reg))
    print('halting allowed, true run   :',holds(top,reg,val,root),'(expect True)')
    print('halting forbidden, true run :',holds(bot,reg,val,root),'(expect False)')
    # negative controls: falsified runs, laid out with their claimed positions
    bad=tr[:]; bad[2]=(bad[2][0],bad[2][1]+1,bad[2][2]); r=model(bad,len(prog)); print('counter off by one          :',holds(top,*r),'(expect False)')
    bad=tr[:3]+[(0,)+tr[2][1:]]+[(5,)+tr[2][1:]]; r=model(bad,len(prog)); print('false zero claim            :',holds(top,*r),'(expect False)')
    r=model(tr[:-1],len(prog)); print('run cut before halting      :',holds(top,*r),'(expect False)')
