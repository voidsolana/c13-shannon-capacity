"""Rebuilds the code from the two public certificates its tables come from and our changes.
python build.py AHMED_C13.json SPARKS_C11.json changes.json code.txt"""
import json,sys,hashlib
SHA=['faa525797266dcb1b0943e5e46547b7dcf1eb1806787c5c8413c73b284aa0229','fd5f79d1a7091ed75ffa046fbf13871e4f02d880528bc4ad7e0c2867490e1f05']
FAM=[0]*8+[1]*2+[2]*8+[3]*8+[4]*16+[5]*8+[6]*8
MASK=[1,3,5,7,9,11,13,15,2,3,4,5,20,21,68,69,84,85,8,9,24,25,40,41,56,57,16,20,24,28,48,52,56,60,80,84,88,92,112,116,120,124,32,40,48,56,96,104,112,120,64,68,80,84,96,100,112,116]
_S=[0,1,3,2,4,6,5];_T={(FAM[a],MASK[a]):a for a in range(58)}
SIG=[_T[(_S[FAM[a]],sum(1<<_S[l] for l in range(7) if MASK[a]>>l&1))] for a in range(58)]+[58,59]   # the mirror on cells
def sources(ahmed,sparks,base):
    """0, 1: the starting blocks and their mirror. Then every table of Ahmed (C13) and of Sparks (C11), each followed by its mirror."""
    leaf=[(o,w) for o,l in base for w in l];out=[leaf,[(SIG[o],w) for o,w in leaf]]
    tab=[[tuple(r) for r in q['rows']] for q in ahmed['rules']]+[[(0,)+tuple(r) for r in ahmed['terminal']['rows']]]
    tab+=[[(o,)+tuple(x) for o,c in enumerate(sparks['tables'][q['table']]) for x in c] for q in sparks['nodes']]
    for r in tab:out+=[r,[tuple(SIG[x] for x in y) for y in r]]
    return out
def build(ahmed,sparks,ch):
    src=sources(ahmed,sparks,ch['base']);L=[str(len(ch['tables'])),'0']
    for kids,s,drop,own in ch['tables']:
        d=set(drop);rows=sorted(({tuple(r) for i,r in enumerate(src[s]) if i not in d} if s>=0 else set())|{tuple(r) for r in own})
        L.append(' '.join(map(str,[len(kids)]+kids+[len(rows)])));L+=[' '.join(map(str,r)) for r in rows]
    return '\n'.join(L)+'\n'
if __name__=='__main__':
    raw=[open(f,'rb').read() for f in sys.argv[1:3]];assert [hashlib.sha256(r).hexdigest() for r in raw]==SHA,'other certificates'
    t=build(*map(json.loads,raw),json.load(open(sys.argv[3])));open(sys.argv[4],'w',newline='\n').write(t);print('code.txt sha256',hashlib.sha256(t.encode()).hexdigest())
