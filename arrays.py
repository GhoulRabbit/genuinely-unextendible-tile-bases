"""Finite examples for local spanning and the product locus. Standard library."""
from itertools import product, combinations
from collections import Counter
from math import prod

def field(q):
    if q in (4,16):
        modulus={4:0b111,16:0b10011}[q]  # x^2+x+1 or x^4+x+1
        def add(x,y):
            return x^y
        def mul(x,y):
            v=0
            while y:
                if y&1:
                    v^=x
                x<<=1
                if x>=q:
                    x^=modulus
                y>>=1
            return v
        sub=add
    else:
        assert q>=2 and all(q%d for d in range(2,q))
        add=lambda x,y:(x+y)%q
        sub=lambda x,y:(x-y)%q
        mul=lambda x,y:x*y%q
    def order(x):
        a=1
        for k in range(1,q):
            a=mul(a,x)
            if a==1:
                return k
        raise ValueError(q)
    nonzero=set(range(1,q))
    assert all({mul(x,y) for y in nonzero}==nonzero for x in nonzero)
    return add,sub,mul,order

def sparse(n,q,order_wanted=None):
    add,sub,mul,order=field(q)
    g=next(i for i in range(1,q) if order(i)==(order_wanted or q-1))
    def read(t,i,j):
        return t[i] if j==i else sub(t[i],mul(g if i<j else 1,t[j]))
    return g,read

def table(n,q,read):
    msgs=list(product(range(q),repeat=n))
    I=range(n)
    words=[tuple(tuple(read(t,i,j) for j in I) for i in I) for t in msgs]
    for i in I:
        assert len({w[i] for w in words})==q**n
    bad=0
    for a in product(I,repeat=n):
        if len({tuple(w[i][a[i]] for i in I) for w in words})<q**n:
            bad+=1
    return msgs,words,bad

def rays(q,gamma):
    """Enumerate additive subgroups and cosets without the Gaussian formula."""
    add,sub,mul,order=field(q)
    groups=[]
    for mask in range(1<<(q-1)):
        h={0}|{j+1 for j in range(q-1) if mask>>j&1}
        if q%len(h):
            continue
        if all(mul(gamma,x) in h for x in h) and all(add(x,y) in h for x in h for y in h):
            groups.append(h)
    return groups

def check_three(q,d):
    n=3
    g,read=sparse(n,q,d)
    msgs,words,bad=table(n,q,read)
    assert bad==0
    groups=rays(q,g)
    add=field(q)[0]
    # Check every centered product support by computing the projections
    # onto actual computational labels and comparing the full cardinality.
    for h in groups:
        ids=[a for a,t in enumerate(msgs) if all(x in h for x in t)]
        for offset in [(0,0,0),(1,2,3)]:
            v=[tuple(tuple(read(tuple(add(z,x) for z,x in zip(msgs[a],offset)),i,j)
                            for j in range(n)) for i in range(n)) for a in ids]
            projs=[{(j,w[i][j]) for w in v for j in range(n)} for i in range(n)]
            assert prod(map(len,projs))==len(v)*n**n
            assert all(len(p)==n*len(h) for p in projs)
    cnt=sum((q//len(h))**n for h in groups)
    return len(msgs),len(groups),cnt

def all_boxes(q):
    """Check every centered base box, including unequal side lengths."""
    g,read=sparse(3,q)
    choices=[tuple([0]+[x for x in range(1,q) if i>>(x-1)&1]) for i in range(1<<(q-1))]
    passed=[]
    for box in product(choices,repeat=3):
        cols=[{(j,read(x,i,j)) for x in product(*box) for j in range(3)} for i in range(3)]
        if prod(map(len,cols))==27*prod(map(len,box)):
            passed.append(box)
    assert len(passed)==2
    return len(choices)**3,len(passed)

def main():
    for q,d,total in [(4,3,65),(16,3,4417),(16,15,4097)]:
        m,s,cnt=check_three(q,d)
        assert cnt==total
        print('q',q,'order',d,'messages',m,'subspaces',s,'rays',cnt)
    print('centered boxes q=4, passing',all_boxes(4))
    _,read=sparse(3,3)
    _,_,bad=table(3,3,read)
    assert bad>0
    print('q=3 failure count among 27 transversals',bad)
    for n,q in [(3,5),(4,5),(4,7)]:
        _,read=sparse(n,q)
        _,_,bad=table(n,q,read)
        assert not bad
        print('n',n,'p',q,'invertible transversals',n**n)
    # Removing the dependence on the other rows destroys local spanning at
    # the first party but keeps every transversal invertible (a subset).
    _,f=sparse(3,5)
    g=lambda x,i,j: x[0] if not i else f(x,i,j)
    msgs=list(product(range(5),repeat=3))
    for a in product(range(3),repeat=3):
        assert len({tuple(g(t,i,a[i]) for i in range(3)) for t in msgs})==125
    u,v=(0,0,0),(0,1,0)
    assert all(g(u,0,i)==g(v,0,i) for i in range(3))
    print('rank-deficient example: all 27 transversals, two equal first-party words')

if __name__=='__main__':
    main()
