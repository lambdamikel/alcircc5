"""Two-counter machine inside ALCI_RCC5: attempt to break the encoding.
Part A: intended set model of long runs satisfies every axiom (pairs by naive set relation).
Part B: 'necessary element' networks: claims a wrong counter machine step would need are refuted
        by path consistency + backtracking over the RCC5 table (derived from sets), EQ allowed.
"""
import itertools, random, sys
EQ,PP,PPI,PO,DR=1,2,4,8,16; ALL=31
NAMES={EQ:'EQ',PP:'PP',PPI:'PPI',PO:'PO',DR:'DR'}
def srel(a,b):
    if a==b: return EQ
    if a<b: return PP
    if a>b: return PPI
    return PO if a&b else DR
U=[frozenset(s) for r in range(1,6) for s in itertools.combinations(range(5),r)]
COMP={(r,s):0 for r in (1,2,4,8,16) for s in (1,2,4,8,16)}
for a in U:
    for b in U:
        r=srel(a,b)
        for c in U: COMP[r,srel(b,c)]|=srel(a,c)
CONV={EQ:EQ,PP:PPI,PPI:PP,PO:PO,DR:DR}
def cv(m): return sum(CONV[r] for r in (1,2,4,8,16) if m&r)
CS=[[0]*32 for _ in range(32)]
for m in range(32):
    for n in range(32):
        v=0
        for r in (1,2,4,8,16):
            if m&r:
                for s in (1,2,4,8,16):
                    if n&s: v|=COMP[r,s]
        CS[m][n]=v
CVM=[cv(m) for m in range(32)]
M=5
# ---- element types: ('C',a,i,bot) / ('Z',(i1,i2),state)
def allowed(s,t):
    """set of relations rho(x,y) allowed by the universal axioms, x of type s, y of type t"""
    r=ALL
    if s!=t: r&=~EQ
    def one(s,t):
        r=ALL
        if s[0]=='C' and t[0]=='C' and s[1]==t[1]:
            r&=~DR
            if (t[2]-s[2])%M not in (1,M-1): r&=~PO
            if s[3]:                         # s is a bottom
                r&=~PPI
                if t[2]==M-1: r&=~PO
        if s[0]=='Z' and t[0]=='C':
            r&=~PPI
            if t[2]!=s[1][t[1]]: r&=~PO
        return r
    return r & one(s,t) & CVM[one(t,s)]
# ---------------- Part A
def run(prog,steps):
    q,c=0,[0,0]; out=[(q,tuple(c))]
    for _ in range(steps):
        ins=prog[q]
        if ins[0]=='halt': return out,True
        if ins[0]=='inc': c[ins[1]]+=1; q=ins[2]
        else:
            if c[ins[1]]==0: q=ins[2]
            else: c[ins[1]]-=1; q=ins[3]
        out.append((q,tuple(c)))
    return out,False
def model(prog,steps):
    tr,h=run(prog,steps); K=max(max(c) for _,c in tr)+3
    reg=[];typ=[];idx={}
    n=len(tr)
    for a in (0,1):
        for l in range(K+1):
            s={('b',)}|{('e',a,x) for x in range(l+1) if x!=l-1}
            for k,(q,c) in enumerate(tr):
                p=c[a]
                if l>=p: s.add(('s',k))
                if l>=p+1: s.add(('t',k))
                if k+1<n and l>=max(p,tr[k+1][1][a]): s.add(('h',k))
            idx['C',a,l]=len(reg); reg.append(frozenset(s)); typ.append(('C',a,l%M,l==0))
    for k,(q,c) in enumerate(tr):
        s={('s',k),('t',k)}
        if k+1<n: s.add(('h',k))
        if k: s.add(('h',k-1))
        idx['Z',k]=len(reg); reg.append(frozenset(s)); typ.append(('Z',(c[0]%M,c[1]%M),q))
    return tr,h,K,reg,typ,idx
def checkA(prog,steps):
    tr,h,K,reg,typ,idx=model(prog,steps)
    N=len(reg)
    for x in range(N):
        for y in range(N):
            r=srel(reg[x],reg[y])
            if x!=y and r==EQ: return 'two equal regions'
            if x!=y and not (r & allowed(typ[x],typ[y])): return ('universal',typ[x],typ[y],NAMES[r])
    for a in (0,1):
        for l in range(K):
            if srel(reg[idx['C',a,l]],reg[idx['C',a,l+1]])!=PO: return 'chain succ'
    for k,(q,c) in enumerate(tr):
        for a in (0,1):
            if srel(reg[idx['Z',k]],reg[idx['C',a,c[a]]])!=PO: return 'z-c'
        if k+1<len(tr) and srel(reg[idx['Z',k]],reg[idx['Z',k+1]])!=PO: return 'z-z'
    return None
# ---------------- Part B
def closure(D,n,queue):
    while queue:
        i,j=queue.pop()
        dij=D[i][j]
        for k in range(n):
            v=D[i][k]&CS[dij][D[j][k]]
            if v!=D[i][k]:
                if not v: return False
                D[i][k]=v; D[k][i]=CVM[v]; queue.append((i,k)); queue.append((k,i))
            v=D[k][j]&CS[D[k][i]][dij]
            if v!=D[k][j]:
                if not v: return False
                D[k][j]=v; D[j][k]=CVM[v]; queue.append((k,j)); queue.append((j,k))
    return True
nodes=0
def solve(D,n):
    global nodes; nodes+=1
    best=None
    for i in range(n):
        for j in range(i+1,n):
            c=bin(D[i][j]).count('1')
            if c>1 and (best is None or c<best[0]): best=(c,i,j)
    if best is None: return D
    _,i,j=best
    for r in (PO,DR,PP,PPI,EQ):
        if D[i][j]&r:
            E=[row[:] for row in D]; E[i][j]=r; E[j][i]=CONV[r]
            if closure(E,n,[(i,j),(j,i)]):
                s=solve(E,n)
                if s: return s
    return None
def network(claims,start=0,one_chain=True,extra=8):
    """claims: list over 'i','d','z'  = increment, decrement-branch taken, zero-branch taken; counter 0 only.
    Elements: walk c_0.. ; z_0.. ; each z's own C-witness ; for 'z' its bottom witness."""
    typ=[];req=[]
    def new(t): typ.append(t); return len(typ)-1
    Kmax=claims.count('i')+extra
    W=[new(('C',0,l%M,l==0)) for l in range(Kmax+1)]
    for l in range(Kmax): req.append((W[l],W[l+1],PO))
    col=0; z=new(('Z',(0,0),0)); req.append((z,new(('C',0,0,True)),PO))
    def witness(z,col):
        for b in (False,): 
            c=new(('C',0,col,None)); req.append((z,c,PO))
    for x in claims:
        if x=='z': req.append((z,new(('C',0,0,True)),PO))
        col=(col+{'i':1,'d':-1,'z':0}[x])%M
        z2=new(('Z',(col,0),0)); req.append((z,z2,PO)); witness(z2,col); z=z2
    n=len(typ)
    D=[[EQ if i==j else None for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(n):
            if i!=j:
                s,t=typ[i],typ[j]
                D[i][j]=allowed2(s,t)
    for i,j,r in req:
        D[i][j]&=r; D[j][i]&=CONV[r]
    if any(D[i][j]==0 for i in range(n) for j in range(n)): return None,typ
    q=[(i,j) for i in range(n) for j in range(n) if i!=j]
    if not closure(D,n,q): return None,typ
    return solve(D,n),typ
def allowed2(s,t):
    # a C with unknown bottom flag (None): union over both possibilities
    def opts(s): return [s] if s[0]!='C' or s[3] is not None else [s[:3]+(b,) for b in ((False,True) if s[2]==0 else (False,))]
    v=0
    for a in opts(s):
        for b in opts(t): v|=allowed(a,b)
    return v
def truth(claims):
    p=0
    for x in claims:
        if x=='i': p+=1
        elif x=='d':
            if p==0: return False
            p-=1
        elif p!=0: return False
    return True
if __name__=='__main__':
    print('comp(PP,DR)=',[NAMES[r] for r in NAMES if COMP[PP,DR]&r],' comp(PO,PP)=',[NAMES[r] for r in NAMES if COMP[PO,PP]&r])
    P1=[('inc',0,1),('inc',1,2),('inc',0,3),('dec',1,4,2),('dec',0,5,6),('inc',1,0),('inc',1,4)]
    P2=[('inc',0,0)]
    P3=[('inc',0,1),('inc',0,2),('dec',0,3,3),('dec',1,0,0)]
    random.seed(1)
    bad=0; tot=0
    for P in [P1,P2,P3]+[[random.choice([('inc',random.randrange(2),random.randrange(5)),('dec',random.randrange(2),random.randrange(5),random.randrange(5))]) for _ in range(5)] for _ in range(60)]:
        r=checkA(P,40); tot+=1
        if r: bad+=1; print('A FAIL',P,r)
    print('Part A: machines',tot,'failures',bad)
    ok=wrong=0
    L=int(sys.argv[1]) if len(sys.argv)>1 else 4
    for n in range(1,L+1):
        for cl in itertools.product('idz',repeat=n):
            s,_=network(''.join(cl)); t=truth(cl)
            if (s is not None)!=t: wrong+=1; print('B MISMATCH',''.join(cl),'network',s is not None,'machine',t)
            else: ok+=1
    print('Part B: claim sequences up to length',L,': agree',ok,'mismatch',wrong,'search nodes',nodes)
    for cl in ['iiiiiz','iiiiiddddz','iiiiidddddz','iiiiiiiiiiz','iiddd','iiiiidddddd','iiiiiddddddd']:
        s,_=network(cl); print('  ',cl,'consistent' if s else 'refuted','| machine:',truth(cl))
