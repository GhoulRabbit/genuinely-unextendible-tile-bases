"""Exact span collision counts and rational bounds on the local resolvent."""
from itertools import combinations, product
from collections import Counter
from fractions import Fraction as F
from math import prod
from arrays import sparse

def rref(rows,p):
    a=[list(v) for v in rows]
    n=len(a[0])
    d=0
    for j in range(n):
        i=next((i for i in range(d,len(a)) if a[i][j]),None)
        if i is None:
            continue
        a[d],a[i]=a[i],a[d]
        a[d]=[z*pow(a[d][j],-1,p)%p for z in a[d]]
        for i in range(len(a)):
            if i!=d:
                a[i]=[(x-a[i][j]*y)%p for x,y in zip(a[i],a[d])]
        d+=1
    return tuple(map(tuple,a[:d]))

def basis(n,p,mode):
    if mode=='sparse':
        _,read=sparse(n,p)
        units=[tuple(int(j==k) for k in range(n)) for j in range(n)]
        return [[tuple(read(t,i,j) for t in units) for j in range(n)] for i in range(n)]
    assert mode=='mds' and p>=n*n
    return [[tuple(pow(i*n+j,h,p) for h in range(n)) for j in range(n)] for i in range(n)]

def collision(forms,p,S):
    n=len(forms)
    spans=Counter(rref(rows,p) for rows in product(*(forms[i] for i in S)))
    assert all(len(L)==len(S) for L in spans)
    rho=F(sum(v*v for v in spans.values()),n**(2*len(S)))
    return rho,sorted(spans.values(),reverse=True)

def proj(n,p):
    for i in range(n):
        for x in product(range(p),repeat=n-1-i):
            yield (0,)*i+(1,)+x

def difference(t,u,b,p):
    return tuple((x-b*y)%p for x,y in zip(t,u))

def term(forms,p,S,it=20):
    # Split nonzero messages into scalar orbits, using homogeneity.
    n=len(forms)
    d=len(S)
    den=n**(n+d)
    m=p**n
    T=sorted(set(range(n))-set(S))
    rho,hist=collision(forms,p,S)
    def zeros(t,A):
        return prod(sum(sum(x*y for x,y in zip(row,t))%p==0 for row in forms[i]) for i in A)
    pts=[(t,z) for t in proj(n,p) if (z:=zeros(t,S))]
    # Number of zero readings of t-bu. Compute it from the nonzero
    # ratios in each row. Simultaneous zeros contribute for all b.
    vals=[[tuple(sum(x*y for x,y in zip(row,t))%p for row in forms[i]) for i in T]
          for t,z in pts]
    def pair(u,v):
        acc=[1]*p
        for a,b in zip(u,v):
            common=sum(x==y==0 for x,y in zip(a,b))
            local=[common]*p
            for x,y in zip(a,b):
                if x and y:
                    local[x*pow(y,-1,p)%p]+=1
            for j in range(1,p):
                acc[j]*=local[j]
        return sum(acc[1:])
    weight=[z for t,z in pts]
    M=[[weight[i]*weight[j]*pair(x,y) for j,y in enumerate(vals)] for i,x in enumerate(vals)]
    for i,(t,z) in enumerate(pts):
        assert sum(M[i])*n**d==den*z
        assert all(M[i][j]==M[j][i] for j in range(len(M)))
        assert sum(M[i][j]*k for j,k in enumerate(weight))>=den*rho*z
        if i<4:
            for j,(u,h) in enumerate(pts[:4]):
                assert M[i][j]==z*h*sum(zeros(difference(t,u,b,p),T) for b in range(1,p))
    excess=(p-1)*sum(F(z*z,n**(2*d))-rho*F(z,n**d) for t,z in pts)
    assert 0<=excess<=F(m,p**(d+1))
    assert (p-1)*sum(weight)==(m//(p**d)-1)*n**d
    # Compute 1^T (K+...+K^it) 1 by integer matrix-vector products.
    rows=[[(j,v) for j,v in enumerate(row) if v] for row in M]
    x=[1]*len(rows)
    r=F()
    for k in range(1,it+1):
        x=[sum(a*x[j] for j,a in row) for row in rows]
        last=F((p-1)*sum(x),den**k)
        r+=last
    ratio=F(max(map(sum,M)),den)
    assert ratio<1
    tail=last*ratio/(1-ratio)
    assert (F(m,p**d)-1)/(1-rho)<=r+tail
    return r,r+tail,rho,hist

def decimal(lo,hi,d=9):
    assert lo<=hi
    floor=(lo*10**d).__floor__()
    ceil=(hi*10**d).__ceil__()
    fmt=lambda x: str(x//10**d)+'.'+str(x%10**d).zfill(d)
    return '['+fmt(floor)+', '+fmt(ceil)+']'

def check(n,p,mode):
    forms=basis(n,p,mode)
    assert all(len(rref(x,p))==n for x in forms)
    assert all(len(rref(x,p))==n for x in product(*forms))
    print(mode,'n',n,'p',p)
    if n==4:
        for S in combinations(range(n),2):
            rho,h=collision(forms,p,S)
            assert h==([4,2,2]+[1]*8 if mode=='sparse' else [1]*16)
        assert all(collision(forms,p,(i,))[0]==F(1,4) for i in range(4))
        print('six 2-sets, multiplicities',h,'rho',rho,'coefficient',2/(1-rho))
    sides=[(0,), (1,2)] if n==3 else [(0,1),(2,3)]
    low=high=F(p**n-1)
    for S in sides:
        r,u,rho,h=term(forms,p,S,36)
        low+=r
        high+=u
    print('R / m in',decimal(low/(p**n),high/(p**n)))

if __name__=='__main__':
    for spec in [(3,5,'sparse'),(4,5,'sparse'),(4,7,'sparse'),(4,17,'mds')]:
        check(*spec)