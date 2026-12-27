# Hand transcription of Lutz and Wolter (2006), Fig. 2, p. 6. EQ rows neutral.
if not __debug__: raise SystemExit("Run without -O.")
import itertools as I
syms='d e t i o n m'.split()
# d=DC e=EC t=TPP i=TPPi o=PO n=NTPP m=NTPPi q=EQ
data = """
* deotn deotn d deotn deotn d
deoim deotiq eotn de deotn otn d
d de tn deotiq deotn n deoim
deoim eoim oqti im oim otn m
deoim deoim otn deoim * otn deoim
d d n deotn deotn n *
deoim oim oim m oim oitnmq m
"""
letters=set('detionmq')
table={(a,b):set(l) if l!='*' else letters for a,row in zip(syms,data.strip().splitlines()) for b,l in zip(syms,row.split())}
inv=dict(zip('detionmq','deitomnq'))
assert all(table[inv[b],inv[a]]=={inv[t] for t in cell} for (a,b),cell in table.items())
coarse=dict(zip('detionmq','ddtiotiq'))
def rel(a,b):
    if a==b:return 'q'
    if a&b==0:return 'd'
    if a&b==a:return 't'
    if a&b==b:return 'i'
    return 'o'
r5={(a,b):set() for a in 'dtioq' for b in 'dtioq'}
for x,y,z in I.product(range(1,16),repeat=3): r5[rel(x,y),rel(y,z)].add(rel(x,z))
for (a,b),s in table.items():
    assert set(coarse[x] for x in s)<=r5[coarse[a],coarse[b]],(a,b,s)
    if a in 'dtio' and b in 'dtio':
        assert s&set('dtioq')==r5[a,b]
print('49 non-identity RCC8 cells reduce; 16 restricted cells expand')
