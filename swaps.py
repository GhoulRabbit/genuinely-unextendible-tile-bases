"""Exhaustive two-copy checks on a prime example and scalar checks for many copies."""
from itertools import product
from math import comb
from fractions import Fraction as F
from arrays import sparse

def check_swaps():
    p=5
    n=3
    I=range(n)
    _,read=sparse(n,p)
    states=list(product(range(p),repeat=n))
    count=0
    for base in [(0,1,2),(1,2,0),(2,1,0)]:
        tosym=lambda x,a: tuple(read(x,i,a[i]) for i in I)
        inv={tosym(x,base):x for x in states}
        assert len(inv)==len(states)
        for z in I:
            for i,j in product(I,I):
                if j==base[i]:
                    continue
                # Put the changed address on the unexchanged side.
                keep={k for k in I if (k==z)==(i==z)}
                a=tuple(j if k==i else base[k] for k in I)
                ai={tosym(x,a):x for x in states}
                assert len(ai)==len(inv)
                norm=[read(inv[tuple(int(k==d) for k in I)],i,j) for d in I]
                b=[(v*pow(norm[i],-1,p))%p for v in norm]
                changed={s:tosym(inv[s],a) for s in states}
                back={s:tosym(ai[s],base) for s in states}
                def mix(x,y):
                    return tuple(u if k in keep else v for k,(u,v) in enumerate(zip(x,y)))
                for x,y in product(states,repeat=2):
                    x1=back[mix(changed[x],y)]
                    y1=mix(y,changed[x])
                    outx,outy=mix(x1,y1),mix(y1,x1)
                    gain=sum(b[k]*(x[k]-y[k]) for k in I if k not in keep)
                    assert outy==y
                    assert outx==tuple((u+gain)%p if k==i else u for k,u in enumerate(x))
                    count+=1
    print('paired input and address tests',count)

def check_sum():
    count=0
    for m in (5,8,27,64,125):
        eps=F(1,m)
        c=F(1,2)
        beta=eps/(1-eps+c*eps)
        w=c*beta
        assert w==F(1,2*m-1)
        for n in sorted(set([1,2,3,7,2*m-2,2*m-1])):
            s=F(0)
            a=F(0)
            b=F(0)
            for k in range(n+1):
                term=comb(n,k)*(-w)**k
                r=k*k+1
                s+=term
                assert s>=0
                a+=r*term
                if k<n:
                    b+=s*(2*k+1)
                count+=1
            assert a+b==(1-w)**n*(n*n+1)
            assert s==(1-w)**n
            assert (1-w)/beta==(1-eps)/eps
        # The first partial sum is negative beyond the proven range.
        assert 1-2*m*w<0
    print('exact partial sum tests',count)
if __name__=='__main__':
    check_swaps()
    check_sum()
