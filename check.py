"""Exact check of the bound in Python integers. It shares no code with the search or with gen.py.
python -I check.py code.txt [base|row|free|twin]     a last word plants an error, the check must then fail
File: number of tables, 0, then the tables. A table without children lists blocks as (cell, block), a table with children lists rows
(cell, one cell per child, 59 = free place). A block is a number below 13^4 with digits s0 s1 s2 s3 and stands for the 169 words
(a, s0+2a, c, s1+11c, s2, s3+a) modulo 13.
1  the clash rule for blocks, from all 729 confusable differences of six letters; the 169 words of a block are apart
2  bottom up, which cells are really apart; the last cell must have no clash
3  a word weighs 1/T per fixed block; total weight of the last cell above 1 proves Theta(C13)^6 >= 169 T"""
import sys
L=open(sys.argv[1]).read().split('\n');p=0
def nxt():
    global p;p+=1;return list(map(int,L[p-1].split()))
n=nxt()[0];iso=nxt()[1:];nd=[]
for _ in range(n):
    h=nxt();k=h[0];nd.append((h[1:1+k],[tuple(nxt()) for _ in range(h[1+k])]))
bad=sys.argv[2] if len(sys.argv)>2 else ''
from itertools import product
syn=lambda w:((w[1]-2*w[0])%13,(w[3]-11*w[2])%13,w[4]%13,(w[5]-w[0])%13)
word=lambda s,a,c:(a,(s[0]+2*a)%13,c,(s[1]+11*c)%13,s[2],(s[3]+a)%13)
E=[w for w in product((-1,0,1),repeat=6)];BAD={syn(w) for w in E}
assert len(BAD)==483 and [w for w in E if syn(w)==(0,0,0,0)]==[(0,)*6] and all(syn(word(s,a,c))==s for s in [(1,2,3,4),(12,7,0,5)] for a in range(13) for c in range(13))
dg=[(w//2197,w//169%13,w//13%13,w%13) for w in range(28561)]
def CLASH(x,y):a,b=dg[x],dg[y];return ((a[0]-b[0])%13,(a[1]-b[1])%13,(a[2]-b[2])%13,(a[3]-b[3])%13) in BAD
if iso:sys.exit('isolated words are not used here')
if bad=='base':
    c=nd[0][1];x=max(set(r[0] for r in c),key=[r[0] for r in c].count);u={r[1] for r in c if r[0]==x};c.append((x,next(w for w in range(28561) if w not in u and any(CLASH(w,v) for v in u))))
if bad=='row':r=nd[-1][1];a=list(r[0]);b=r[1];r[0]=(a[0],)+b[1:-1]+(a[-1],);r[1]=(b[0],)+b[1:-1]+(a[-1],)
if bad=='free':r=nd[-1][1];r[0]=r[0][:2]+(59,)*(len(r[0])-2)
if bad=='twin':r=nd[-1][1];r.append(r[5])
def fail(m):print('FAIL',m);sys.exit(1)
FREE=59;AP=[];OK=[];NE=[];pairs=0
for i,(ch,rows) in enumerate(nd):
    ne={};
    for r in rows:
        if ch and any(c>=i for c in ch):fail('order')
        if ch and any(x!=FREE and x not in NE[c] for c,x in zip(ch,r[1:])):continue
        ne.setdefault(r[0],[]).append(r[1:])
    NE.append(set(ne));cells=sorted(ne);ap=set();ok=set()
    if ch:sep=lambda r,s:any(x!=FREE and y!=FREE and (x,y) in AP[c] for c,x,y in zip(ch,r,s))
    else:sep=lambda r,s:not CLASH(r[0],s[0])
    for a in cells:
        l=ne[a];pairs+=len(l)*(len(l)-1)//2
        if all(all(x==FREE or x in OK[c] for c,x in zip(ch,r)) for r in l) and all(sep(l[u],l[v]) for u in range(len(l)) for v in range(u)):ok.add(a)
        for b in cells:
            if b<a:
                pairs+=len(l)*len(ne[b])
                if all(sep(r,s) for r in l for s in ne[b]):ap|={(a,b),(b,a)}
    AP.append(ap);OK.append(ok)
if 0 not in OK[-1]:fail('final set has a clash')
if any(all(x==FREE for x in r[1:]) for r in nd[-1][1] if r[0]==0):fail('empty word')
S=10**60
def weight(num,den):   # T = num/den; every product and sum rounded down
    q=S*den//num;W=[]
    for i,(ch,rows) in enumerate(nd):
        w={FREE:S}
        for r in rows:
            if not ch:w[r[0]]=w.get(r[0],0)+q
            elif all(x==FREE or x in NE[c] for c,x in zip(ch,r[1:])):
                z=S
                for c,x in zip(ch,r[1:]):z=z*W[c][x]//S
                w[r[0]]=w.get(r[0],0)+z
        W.append(w)
    return W[-1][0]
D=10**20;lo,hi=370*D,373*D
while hi-lo>1:
    m=(lo+hi)//2
    if weight(m,D)>S:lo=m
    else:hi=m
a,b=0,10**21
while b-a>1:   # largest rate/1e20 with rate^6 <= 169 T
    m=(a+b)//2
    if m**6<=169*lo*D**5:a=m
    else:b=m
print(f'VALID  {len(nd)} tables, {sum(len(r) for _,r in nd)} rows, {pairs} pairs');print('Theta(C13) >',f'{a//D}.{a%D:020d}')
