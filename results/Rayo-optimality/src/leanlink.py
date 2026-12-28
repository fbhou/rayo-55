"""Deterministic link between the terminal enumeration and Lean statements."""
from inspect_cases import decode


def header(label,code):
    blocks,kids=decode(code)
    def expression(i):
        bound,atoms=blocks[i]
        pieces=['xabcde'[u]+(' ∈ᵥ ' if op=='@' else ' = ')+'xabcde'[v]
                for u,op,v in atoms]
        pieces.extend('¬('+expression(j)+')' for j in kids[i])
        quantifier=('∃ '+' '.join(bound)+', ') if bound else ''
        return quantifier + ' ∧ '.join(pieces)
    return f'theorem {label} : Avoids (fun x : S => {expression(0)}) := by'


def check_lean(root,rows,upper):
    code=(root/'Manual.lean').read_text(encoding='utf8')
    actual=[line for line in code.split('-- Terminal formulas.')[1].splitlines()
            if line.startswith('theorem ')]
    if actual != [header(label,raw) for label,raw in rows]:
        raise RuntimeError('Lean statements do not match the enumerated formulas')
    line=f'theorem literal_upper : UniqueAt (fun x : S => {upper}) (num 2) := upper_unique'
    if line not in code.splitlines():
        raise RuntimeError('Lean upper bound does not match the primitive string')
