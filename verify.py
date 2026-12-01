"""Exact verification of the eight-vertex chordal graph counterexample.
Python 3.10+; standard library only. Run `python3 verify.py`.
"""
from itertools import combinations

N=8
PAIRS=list(combinations(range(N),2))
A,B,Z,W,T=(33964989, 89205824, 282573, 89334848, 122759216)
GRAPHS=(A,B,Z,W,T)
CLIQUE_LINKS=((0, 2, 27), (0, 3, 27), (0, 8, 27), (0, 9, 27), (0, 18, 27), (9, 7, 22), (9, 14, 22), (4, 5, 97), (4, 25, 97), (13, 16, 76), (13, 20, 76), (22, 24, 176), (22, 26, 176))

def bit(x,i):return x>>i&1
def subset_masks():
    for s in range(1<<N):
        yield sum(1<<i for i,(u,v) in enumerate(PAIRS) if bit(s,u) and bit(s,v))
COORDS=list(subset_masks())
def imset(m):
    return tuple(int(bool(s) and m&s==s) for s in COORDS)

def simplicial_order(g):
    A=[set() for _ in range(N)]
    for i,(u,v) in enumerate(PAIRS):
        if bit(g,i):A[u].add(v);A[v].add(u)
    S=set(range(N)); order=[]
    while S:
        vs=[v for v in S if all(x in A[y] for x,y in combinations(A[v]&S,2))]
        if not vs:return None
        v=min(vs);S.remove(v);order.append(v)
    return order

def main():
    assert not A&B
    print("Endpoint and witness perfect elimination orders:")
    for name,g in zip("ABZWT",GRAPHS):
        order=simplicial_order(g)
        assert order is not None
        print(name, order)
    a,b,z,w,t=map(imset,GRAPHS)
    assert all(x+y+v==i+2*j for x,y,v,i,j in zip(z,w,t,a,b))
    assert (a[3],a[33],b[3],b[33],z[3],z[33])==(1,1,0,0,1,0)
    assert a!=b
    # Derive a partition of potential edges from concrete clique ties.
    p={i:i for i in range(len(PAIRS)) if bit(A|B,i)}
    def root(i):
        while p[i]!=i:i=p[i]
        return i
    for i,j,s in CLIQUE_LINKS:
        assert bit(COORDS[s],i) and bit(COORDS[s],j)
        assert a[s]+b[s]==1 and i in p and j in p
        p[root(j)]=root(i)
    exact={}
    for i in p:exact[root(i)]=exact.get(root(i),0)|(1<<i)
    groups=list(exact.values())
    assert len(groups)==8 and sum(groups)==A|B
    wanted=tuple(x+y for x,y in zip(a,b))
    candidates=[]
    for k in range(1<<len(groups)):
        g=sum(s for j,s in enumerate(groups) if bit(k,j))
        h=(A|B)^g
        if any(x+y!=v for x,y,v in zip(imset(g),imset(h),wanted)):continue
        if simplicial_order(g) is None or simplicial_order(h) is None:continue
        candidates.append((g,h))
    assert sorted(candidates)==sorted([(A,B),(B,A)])
    print("Exact incidence identity verified on",len(COORDS),"coordinates.")
    print("All 256 pairs tested; the only solutions are (A,B) and (B,A).")
    print("The off-segment vertex Z and the identity certify a nonedge.")

if __name__=='__main__':main()
