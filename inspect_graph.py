"""Search for the three obstructions. No output is a premise of any Lean proof."""
from itertools import combinations, product
import argparse
import json
from pathlib import Path

def graph(n, edges):
    adj = [set() for _ in range(n)]
    for x, y in edges:
        if not (0 <= x < n and 0 <= y < n and x != y):
            raise ValueError("Use distinct labels from 0 through order-1")
        adj[x].add(y)
        adj[y].add(x)
    return adj

def forest(g, vertices):
    s = set(vertices)
    while s:
        v = next((x for x in s if len(s & g[x]) < 2), None)
        if v is None:
            return False
        s.remove(v)
    return True

def paths(g, a, z, long):
    for x in sorted(g[z] & g[a]):
        for u,v in combinations(sorted(g[x] & g[a]), 2):
            if long:
                for p,q in product(sorted(g[u] & g[a]),sorted(g[v] & g[a])):
                    if len({p,u,x,v,q}) == 5:
                        yield (p,u,x,v,q)
            else:
                yield (u,x,v)

def pack(seq, count):
    for w in combinations(seq, count):
        if len(set().union(*w)) == count * len(w[0]):
            return w

def certificates(g):
    for a in range(len(g)):
        heavy = {}
        for z in sorted(set(range(len(g))) - {a} - g[a]):
            short = list(paths(g,a,z,False))
            pair = pack(short,2)
            if not pair:
                continue
            heavy[z] = pair
            triple = pack(short,3)
            if triple:
                yield dict(test="three P3",a=a,z=z,paths=triple)
            two = pack(paths(g,a,z,True),2)
            if two:
                yield dict(test="two P5",a=a,z=z,paths=two)
        for z in sorted(heavy):
            links = sorted(g[z] & heavy.keys())
            if len(links) >= 2:
                vertices = [z] + links[:2]
                yield dict(test="heavy adjacency",a=a,connectors=vertices,
                           witnesses=[heavy[i] for i in vertices])

def report(g):
    m = sum(map(len,g))//2
    b = next((v for v in range(len(g)) if forest(g,set(range(len(g)))-{v})), None)
    w = next(certificates(g),None)
    return dict(order=len(g), edges=m, feedback=b, obstruction=w,
                bound=("Theta(k^(5/4))" if b is not None else "O(k^(5/4))")
                       if w else "undecided by this test")

def cone_without(n,base,missing):
    return graph(n,list(base)+[(0,i) for i in range(1,n) if i not in missing])

def examples():
    books = [(1,2),(1,3),(1,4),(2,5),(2,6),(3,7),(3,8),(4,9),(4,10)]
    fans = [(1,2),(1,3),(2,4),(2,5),(3,6),(3,7),(4,8),(5,9),(6,10),(7,11)]
    chain = [(1,2),(2,3)]
    for j in range(6):
        v=4+3*j
        chain.extend([(1+j//2,v),(v,v+1),(v,v+2)])
    return [cone_without(11,books,{1}),cone_without(12,fans,{1}),
            cone_without(22,chain,{1,2,3}),cone_without(11,books,set()),
            cone_without(8,[(1,2),(1,3),(2,4),(2,5),(3,6),(3,7)],{1})]

def selftest():
    out=[report(g) for g in examples()]
    assert [r['obstruction'] and r['obstruction']['test'] for r in out] == [
        'three P3','two P5','heavy adjacency',None,None]
    assert [r['edges'] for r in out[:3]] == [18,20,38]
    for r in out[:3]:
        assert r['feedback']==0
    counts=[]
    for n in range(4,9):
        # Initial segment labelling of the old tree. Vertex n+1 is z.
        total=0
        for parents in product(*(range(1,v) for v in range(2,n+1))):
            base=[(p,i) for i,p in enumerate(parents,2)]
            tree=graph(n+1,base)
            b=next(i for i in range(1,n+1) if len(tree[i])>=2)
            z=n+1
            extra=[(b,z),(z,z+1),(z+1,z+2),(z+1,z+3),
                   (z,z+4),(z+4,z+5),(z+4,z+6)]
            g=cone_without(n+8,base+extra,{z})
            assert forest(g,range(1,n+8))
            assert pack(paths(g,0,z,False),3)
            assert sum(map(len,g))==4*len(g)-8
            total+=1
        counts.append((n,total))
    return dict(examples=out,extension_counts_by_base_size=counts)

if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    group=parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--input",type=Path)
    group.add_argument("--self-test",action="store_true")
    args=parser.parse_args()
    if args.input:
        data=json.loads(args.input.read_text(encoding="utf-8"))
        result=report(graph(data["order"],data["edges"]))
    else:
        result=selftest()
    print(json.dumps(result,indent=2))
