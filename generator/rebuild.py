"""Optional untrusted generator. Recreate hints8.txt using just Python 3.10+.
No output of this file is needed for the logic of the proof."""
from collections import Counter
from pathlib import Path
import hashlib, re, sys

HERE=Path(__file__).resolve().parent
SRC=HERE.parent/'src'
if hasattr(sys,'set_int_max_str_digits'): sys.set_int_max_str_digits(50000)

def counts(ws,k):
    c=[0]*(1<<k)
    for x in ws: c[x]+=1
    return c

def references():
    literals=re.findall(r"\(0x([0-9a-f]+), 0x[0-9a-f]+\)",(SRC/'Table.lean').read_text(encoding='utf8'))
    out={}
    for pos,s in enumerate(literals):
        v=int(s,16)
        key=tuple(counts(((v>>(9*j))&511 for j in range(70)),9))
        if key in out: raise ValueError('repeated nine-bit row')
        out[key]=pos
    if len(out)!=952: raise ValueError('reference size')
    return out

def roots():
    table=set()
    rev=[int(f'{i:07b}'[::-1],2) for i in range(128)]
    for s in (HERE/'support7.txt').read_text(encoding='utf-8-sig').splitlines():
        row=list(map(int,s.split()))
        if len(row)!=70: raise ValueError('edge count')
        for ws in (row,[rev[i] for i in row]):
            for mask in (0,127):
                table.add(tuple(sorted(w^mask for w in ws)))
    return sorted(table)

STATS=Counter()
REF=references()
USED=set()
def hint(k,c):
    n=1<<(k-2)
    d=8-k
    cells=range(n)
    nb=[[i^(1<<b) for b in range(k-2)] for i in cells]
    slack=[(11-k)*a+sum(c[i^(1<<b)] for b in range(k-1))-(1<<(10-k)) for i,a in enumerate(c)]
    base=[max(0,c[2*i]-c[n+i]) for i in cells]
    lo=[0]*n
    hi=[min(c[i],c[2*i])-base[i] for i in cells]
    off=[d*base[i]+c[i]+c[2*i]-(1<<(9-k))+sum(base[j] for j in nb[i]) for i in cells]
    L=[max(0,slack[2*i]-slack[n+i])-off[i] for i in cells]
    U=[min(slack[2*i],slack[i])-off[i] for i in cells]
    def tree(depth):
        if depth>=32: raise ValueError('fuel')
        STATS[k,'nodes']+=1
        STATS[k,'depth']=max(depth,STATS[k,'depth'])
        best,score=-1,10**8
        for i in cells:
            r=d*hi[i]
            t=d*lo[i]
            for j in nb[i]:
                r+=lo[j]
                t+=hi[j]
            if r>U[i] or t<L[i]:
                STATS[k,'blocked']+=1
                return i
            gap=min(U[i]-r,t-L[i])
            if gap<score:
                if d and hi[i]>lo[i]:
                    best,score=i,gap
                for j in nb[i]:
                    if hi[j]>lo[j]:
                        best,score=j,gap
                        break
        if best<0:
            child=[0]*(4*n)
            for i in cells:
                a=base[i]+lo[i]
                child[2*i]=a
                child[2*i+1]=c[i]-a
                child[2*i+2*n]=c[2*i]-a
                child[2*i+2*n+1]=c[n+i]-c[2*i]+a
            STATS[k,'leaves']+=1
            if k==9:
                payload=REF[tuple(child)]
                USED.add(payload)
            else:
                payload=hint(9,child)
            return (payload<<9)+256
        STATS[k,'splits']+=1
        a,b=lo[best],hi[best]
        mid=(a+b)//2
        hi[best]=mid
        l=tree(depth+1)
        hi[best]=b
        lo[best]=mid+1
        r=tree(depth+1)
        lo[best]=a
        size=max(1,l.bit_length())+64
        if size>=1<<20: raise ValueError('subtree size')
        return (((r<<size)+l)<<29)+(size<<9)+128+best
    return tree(0)

def main():
    lines=[]
    for row in roots():
        c=counts(row,7)
        code=hint(8,c)
        for a in reversed(c):
            if not 0<=a<16: raise ValueError('packed count')
            code=(code<<4)+a
        lines.append(str(code))
    print('Roots',len(lines))
    for k in [8,9]:
        print('layer',k,*(f'{what}={STATS[k,what]}' for what in ['nodes','splits','blocked','leaves','depth']))
    print('Distinct matched nine-bit rows',len(USED))
    out='\n'.join(lines)+'\n'
    if out!=(SRC/'hints8.txt').read_text(encoding='ascii'):
        raise ValueError('certificate mismatch')
    print('All certificate integers match. SHA-256 (ASCII, LF)',hashlib.sha256(out.encode('ascii')).hexdigest())

if __name__=='__main__':main()
