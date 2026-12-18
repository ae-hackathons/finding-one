"""Exact one-lie solver. The empty case has separate status z."""
def rows(n,depth):
    out=[[[max(0,2-a-(z>0)) for a in range(n+1)] for z in range(3)]]
    for d in range(depth):
        H=1<<d
        prev=out[-1]
        new=[]
        for z in range(3):
            v=[]
            for a in range(n+1):
                limit=2*H+1-(d+2)*a-[0,1,d+2][z]
                best=0
                if limit>0:
                    for i in range(a+1):
                        x=a-i
                        y=prev[max(z-1,0)][i]
                        if y<=x: continue
                        r=min(prev[z][x],H+1-(d+1)*x-[0,1,d+1][z]-i)
                        if r>0:best=max(best,r+(y-1 if x==0 else 0))
                v.append(max(0,min(best,limit)))
            new.append(v)
        out.append(new)
    return out

def build(n,D):
    tab=rows(n,D)
    if not tab[D][2][n]:return None
    def rec(A,C,B,z,d):
        if not d:
            pool=A+C+B+([0] if z else [])
            assert len(pool)<=1
            return pool[0] if pool else 0
        a,b,c=len(A),len(B),len(C)
        H=1<<(d-1)
        u=max(0,z-1)
        for i in range(a+1):
            x=a-i
            for k in range(1 if x else c+1):
                if tab[d-1][u][i]<=x+k or tab[d-1][z][x]<=c-k: continue
                j=max(0,d*x+c-k+[0,1,d][z]+i+b-H)
                if j>b or d*i+x+k+[0,1,d][u]+j>H: continue
                I,X,K,L,J,R=A[:i],A[i:],C[:k],C[k:],B[:j],B[j:]
                return (sum(1<<(t-1) for t in I+K+J),rec(X,L,I+R,z,d-1),rec(I,X+K,J,u,d-1))
        raise ValueError((a,b,c,z,d))
    return rec(list(range(1,n+1)),[],[],2,D)

def verify(tree,n):
    count=0
    for s in range(1<<n):
        def visit(t,left):
            nonlocal count
            if isinstance(t,int):
                assert (t==0 and s==0) or (t and s&(1<<(t-1))),(s,t)
                count+=1
            else:
                q,no,yes=t
                visit(yes if q&s else no,left)
                if left:visit(no if q&s else yes,False)
        visit(tree,True)
    return count
if __name__=='__main__':
    tab=rows(315,12)
    for d,row in enumerate(tab):
        v=[i for i,x in enumerate(row[2]) if x]
        print(d,max(v))
        assert v==list(range(max(v)+1))
    for n in range(17):
        d=next(i for i,row in enumerate(tab) if row[2][n])
        t=build(n,d)
        count=verify(t,n)
        print('n',n,'depth',d,'paths',count)
