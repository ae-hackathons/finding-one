"""Backward capacities for truthful adaptive testing. No hidden sets in this recursion."""
from functools import cache
from itertools import combinations,product

def prune(vectors):
    best=[]
    for v in sorted(set(vectors), key=sum, reverse=True):
        if not any(all(x<=y for x,y in zip(v,w)) for w in best):best.append(v)
    return best

def leaves(j,s,M):
    # An empty clause makes the transcript impossible.
    for r in range(j):
        yield tuple(0 if x>>r&1 else M for x in range(1<<j))
    # t isolated types. If t<s, all other types must be absent.
    for t in range(min(j,s)+1):
        for bits in combinations(range(j),t):
            mask=sum(1<<i for i in bits)
            types=[[x for x in range(1<<j) if x&mask==1<<i] for i in bits]
            for chosen in product(*types):
                yield tuple(1 if x in chosen else M if t==s and x&mask==0 else 0 for x in range(1<<j))

def capacity(s,d,verbose=False):
    M=2**d
    @cache
    def profiles(j,k):
        if k==0:v=prune(leaves(j,s,M))
        else:
            N,Y=profiles(j,k-1),profiles(j+1,k-1)
            l=1<<j
            v=prune(tuple(min(M,y[i+l]+min(y[i],u[i])) for i in range(l)) for u in N for y in Y)
        if verbose:print('rules',j,'steps',k,'profiles',len(v),flush=True)
        return v
    return max(x[0] for x in profiles(0,d))

if __name__=='__main__':
 for d in range(5):
    print('depth',d,[capacity(s,d) for s in range(1,6)],flush=True)
