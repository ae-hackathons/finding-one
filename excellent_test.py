"""Independent finite checks. No third-party libraries. Run with assertions enabled."""
from itertools import combinations, combinations_with_replacement
from math import comb

def flips(m,t):
    return [sum(1 << i for i in mask) for j in range(t+1)
            for mask in combinations(range(m),j)]

def replies(tests,s):
    return sum(1<<i for i,p in enumerate(tests) if s&p)

def decoder(n,t):
    tests=[1<<i for i in range(n) for _ in range(t+1)]+[(1<<n)-1]*t
    changes=flips(len(tests),t)
    count=0
    blocks=[((1<<(t+1))-1)<<(i*(t+1)) for i in range(n)]
    for s in range(1<<n):
        truth=replies(tests,s)
        for f in changes:
            y=truth^f
            count+=1
            if y.bit_count()<=t:
                assert not s
            else:
                scores=[(b&y).bit_count() for b in blocks]
                best=max(scores)
                assert all(s&(1<<i) for i,c in enumerate(scores) if c==best)
    return count

def brute(n,t):
    # Try every multiset of nonempty tests one below the proposed optimum.
    # A transcript allows the intersection of all its possible outputs.
    m=n*(t+1)+t-1
    changes=flips(m,t)
    def works(tests):
        possible={}
        for s in range(1<<n):
            truth=replies(tests,s)
            for f in changes:
                y=truth^f
                valid=s or 1<<n
                possible[y]=possible.get(y,valid)&valid
                if not possible[y]:return False
        return True
    tested=0
    for tests in combinations_with_replacement(range(1,1<<n),m):
        tested+=1
        assert not works(tests),tests
    assert tested==comb((1<<n)-2+m,m)
    print('below optimum',n,t,m,tested,flush=True)
if __name__=='__main__':
    assert __debug__
    total=0
    for t,nmax in enumerate([10,10,9,8,6,5]):
        for n in range(1,nmax+1):total+=decoder(n,t)
    print('hidden set and lie pattern pairs',total,flush=True)
    for n,t in [(1,3),(2,3),(3,1),(3,2),(3,3),(4,0),(4,1)]:brute(n,t)
