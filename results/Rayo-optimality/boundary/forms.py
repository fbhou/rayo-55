"""Standardize the final boundary formulas up to adjacent commuting quantifiers."""
from itertools import permutations
from shorten import flatten
from saturation import tree


def notation(t,D):
    if t[0]=='lit':
        _,positive,a,r,b=t
        a,b=D[a],D[b]
        if r=='=' and a>b:a,b=b,a
        return ('' if positive else '-')+'xabcde'[a]+r+'xabcde'[b]
    return ('&' if t[1] else '|')+'('+','.join(sorted(notation(y,D) for y in t[2]))+')'


def canonical(code):
    t,pref=flatten(tree(code))
    w=''.join('E' if q else 'A' for q,_ in pref)
    indices=range(1,5)
    def allowed(p):
        for j in indices:
            if w[j-1]!=w[p[j-1]-1]:return False
            for k in indices:
                if w[j-1]!=w[k-1] and (j<k)!=(p[j-1]<p[k-1]):return False
        return True
    return w+' '+min(notation(t,(0,)+p) for p in permutations(indices) if allowed(p))


def fixed(code):
    t,pref=flatten(tree(code))
    return ''.join('E' if q else 'A' for q,_ in pref)+' '+notation(t,tuple(range(5)))


def header(name,line):
    w,s=line.split()
    def read(i):
        if s[i] not in '&|':
            neg=s[i]=='-'
            i+=int(neg)
            expr=s[i]+(' ∈ᵥ ' if s[i+1]=='@' else ' = ')+s[i+2]
            if neg:expr='¬('+expr+')'
            return expr,i+3
        op=' ∧ ' if s[i]=='&' else ' ∨ '
        assert s[i+1]=='('
        items=[]
        i+=2
        while True:
            e,i=read(i)
            items.append(e)
            if s[i]==')':break
            assert s[i]==','
            i+=1
        return '('+op.join(items)+')',i+1
    formula,n=read(0)
    assert n==len(s) and len(w)==4
    prefix=' '.join(('∃ ' if v=='E' else '∀ ')+u+',' for v,u in zip(w,'abcd'))
    return f'theorem {name} : Larger (fun x : S => {prefix} {formula}) := by'
