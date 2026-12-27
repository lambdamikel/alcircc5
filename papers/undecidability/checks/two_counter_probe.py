"""TWO counters: networks of necessary elements for claimed two-counter runs. Letters: (op,counter)."""
import itertools,random,sys,time
from one_counter_probe import *
import one_counter_probe
def network2(claims,extra=6,witness_all=True):
    typ=[];req=[]
    def new(t): typ.append(t); return len(typ)-1
    W={}
    for a in (0,1):
        K=sum(1 for x in claims if x==('i',a))+extra
        W[a]=[new(('C',a,l%M,l==0)) for l in range(K+1)]
        for l in range(K): req.append((W[a][l],W[a][l+1],PO))
    col=[0,0]; z=new(('Z',(0,0),0))
    for a in (0,1): req.append((z,new(('C',a,0,True)),PO))
    for op,a in claims:
        if op=='z': req.append((z,new(('C',a,0,True)),PO))
        col[a]=(col[a]+{'i':1,'d':-1,'z':0}[op])%M
        z2=new(('Z',tuple(col),0)); req.append((z,z2,PO))
        for b in (0,1): req.append((z2,new(('C',b,col[b],None)),PO))
        z=z2
    n=len(typ)
    D=[[EQ if i==j else allowed2(typ[i],typ[j]) for j in range(n)] for i in range(n)]
    for i,j,r in req: D[i][j]&=r; D[j][i]&=CONV[r]
    if any(0 in row for row in D): return False
    if not closure(D,n,[(i,j) for i in range(n) for j in range(n) if i!=j]): return False
    return bool(solve(D,n))
def truth2(claims):
    p=[0,0]
    for op,a in claims:
        if op=='i': p[a]+=1
        elif op=='d':
            if p[a]==0: return False
            p[a]-=1
        elif p[a]: return False
    return True
A=[(o,a) for o in 'idz' for a in (0,1)]
ok=bad=0; t0=time.time(); cons=0
for n in (1,2,3):
    for cl in itertools.product(A,repeat=n):
        s=network2(cl); t=truth2(cl); cons+=t
        if s!=t: bad+=1; print('MISMATCH',cl,s,t)
        else: ok+=1
print('exhaustive length<=3: agree',ok,'(consistent',cons,') mismatch',bad,round(time.time()-t0,1),'s')
random.seed(7); ok=bad=cons=0
for _ in range(int(sys.argv[1]) if len(sys.argv)>1 else 200):
    # random genuine run of length 5..9, half of them with one wrong claim appended
    p=[0,0]; cl=[]
    for _ in range(random.randint(5,9)):
        a=random.randrange(2); o=random.choice('iid' if p[a] else 'iiz'); cl.append((o,a)); p[a]+={'i':1,'d':-1,'z':0}[o]
    a=random.randrange(2)
    if random.random()<.6: cl.append(('z' if p[a] else 'd',a))
    s=network2(cl); t=truth2(cl); cons+=t
    if s!=t: bad+=1; print('MISMATCH',cl,s,t)
    else: ok+=1
print('random longer runs: agree',ok,'(consistent',cons,') mismatch',bad,round(time.time()-t0,1),'s')
