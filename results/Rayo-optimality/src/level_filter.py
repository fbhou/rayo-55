"""Symbolic preservation checks on the incidence graph."""
from inspect_cases import decode
from collections import Counter


def keep(code):
    terms,kids=decode(code)
    signs=[1]*len(terms)
    for i,row in enumerate(kids):
        for j in row:
            signs[j]=-signs[i]
    edges=[(u,r,v,signs[i]) for i,(_,atoms) in enumerate(terms) for u,r,v in atoms]
    degree=Counter(t for u,r,v,_ in edges for t in (u,v))
    # A leaf at x has a single, independent occurrence. Its optimal signed
    # value after quantification is constant on nonempty inputs.
    active=[(u,r,v,s) for u,r,v,s in edges
            if not ((u==0 and degree[v]==1) or (v==0 and degree[u]==1))]
    touch=[(u,r,v,s) for u,r,v,s in active if u==0 or v==0]
    if not touch:return 'constant'
    if all(r=='@' and v==0 and s==touch[0][3] for u,r,v,s in touch):
        return 'monotone'

    if len(touch)==1:
        u,r,v,s=touch[0]
        around=[(i,t,j,p) for i,t,j,p in active if i and j and v in (i,j)]
        if u==0 and around and all(t=='@' and j==v for i,t,j,p in around):
            if r=='=' and len({p for _,_,_,p in around})==1:
                return 'equality'

    return ''


if __name__=='__main__':
    import sys
    totals=Counter()
    with open(sys.argv[1]) as src,open(sys.argv[2],'w') as out:
        for line in src:
            why=keep(line)
            totals[why]+=1
            if not why:
                out.write(line)
    print(sys.argv[1],totals)
