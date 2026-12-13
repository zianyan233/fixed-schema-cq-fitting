"""Independent bit-parallel verification of the fixed pointed obstruction.

One truth-table position per interpretation of all oriented edges, including
self-loops. U labels have only one effect, E labels only their direction. The
two factors of the target have independent constraints on every non-root value.
An assignment to both factors has a homomorphism iff each projection problem
has one: combine the assignments pointwise. No production code is imported.
"""
from itertools import product
from operator import or_
from functools import reduce
import json

def columns(m):
    size=1<<m
    allbits=(1<<size)-1
    assert m>=3
    for i in range(m):
        if i<3:
            pattern=bytes(((170,204,240)[i],))
        else:
            ones = b'\xff'*(1<<(i-3))
            pattern=bytes(len(ones))+ones
        mask=int.from_bytes(pattern*(size//(8*len(pattern))), 'little')
        assert mask.bit_count()==size//2
        assert (mask>>(1<<i))&1
        yield mask

def join(seq):
    return reduce(or_,seq,0)

def machine(n):
    V=range(n)
    facts=[(p,l,q) for p,l,q in product(V,(-1,0,1),V) if l==-1 or p!=0]
    m=len(facts)
    e=dict(zip(facts,columns(m)))
    universe=(1<<(1<<m))-1
    bad_cases=0
    steps=[]
    for stop in product((0,1),repeat=n):
        # Generate all possibilities for a pointed assignment to first coordinates.
        hom=0
        for tail in product((0,1,2),repeat=n-1):
            image=(0,)+tail
            if any(s and z!=2 for s,z in zip(stop,image)):
                continue
            blocked=join(column for (p,l,q),column in e.items()
                         if image[p]!=2 and image[q]==2 and l in (-1,image[p]))
            hom |= universe^blocked
        # Independently iterate least closure in the Boolean algebra of sets of instances.
        b=[universe*s for s in stop]
        for k in range(n+1):
            def move(p,l):
                return join(e.get((p,l,q),0)&b[q] for q in V)
            c=[b[p] | move(p,-1) | (move(p,0)&move(p,1)) for p in V]
            if b==c:
                steps.append(k)
                break
            b=c
        else:
            raise AssertionError('closure did not stabilize')
        assert b[0]==universe^hom
        bad_cases+=b[0].bit_count()
    return dict(total=1<<(m+n),bad=bad_cases,steps=max(steps))

def walk(n):
    V=range(n)
    pairs=list(product(V,repeat=2))
    edge=dict(zip(pairs,columns(n*n)))
    universe=(1<<(1<<(n*n)))-1
    hit_cases=0
    for mark in product((0,1),repeat=n):
        hom=0
        for tail in product((0,1),repeat=n-1):
            image=(0,)+tail
            if any(m and not z for m,z in zip(mark,image)):
                continue
            forbidden=join(col for (p,q),col in edge.items() if image[p]!=image[q])
            hom |= universe^forbidden
        reach=[universe]+[0]*(n-1)
        for _ in range(n-1):
            reach=[reach[p]|join((edge[q,p]|edge[p,q])&reach[q] for q in V) for p in V]
        hits=join(reach[p] for p in V if mark[p])
        assert hits==universe^hom
        hit_cases+=hits.bit_count()
    return dict(total=1<<(n*n+n),hit=hit_cases)

if __name__=='__main__':
    assert __debug__
    a=machine(3)
    b=walk(3)
    c=walk(4)
    total=a['total']*b['total']
    out=dict(machine3=a,walk3=b,walk4=c,full3=total,
             full3_nonhom=total-(a['total']-a['bad'])*(b['total']-b['hit']))
    assert total==(1<<36)
    print(json.dumps(out,sort_keys=True,indent=2))
