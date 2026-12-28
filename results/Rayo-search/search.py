"""Shortest formula search using exact finite truth tables, Python 3.10+."""
from __future__ import annotations

import argparse
import time
from pathlib import Path

NAMES = "xabcdefghi"


def domain(top: int, extras: str):
    # Objects 0..top are the corresponding von Neumann ordinals.
    members = [(1 << i) - 1 for i in range(top + 1)]
    if extras != "none":
        members.append(2)  # {1}
    if extras == "rich":
        # All subsets of 3, then all subsets of V_2 union {{1},2}.
        for subset in range(16):
            bits = (subset & 7) | ((subset >> 3) << (top + 1))
            if bits not in members:
                members.append(bits)
    return members


def atoms(p, members, last_guards_only=False):
    n = len(members)
    positions = []
    for i in range(p):
        width = n**i
        unit = (1 << width) - 1
        copies = n**(p-1-i)
        for digit in bin(copies)[3:]:
            run = (unit.bit_length()-width)//(width*n)+1
            unit |= unit << (run*width*n)
            if digit == '1':
                unit |= ((1 << width)-1) << (2*run*width*n)
        positions.append([unit << (v*width) for v in range(n)])
    for i, u in enumerate(NAMES[:p]):
        if last_guards_only and i != p-1:
            continue
        for j, v in enumerate(NAMES[:p]):
            if i == j:
                continue
            rel = 0
            for a in range(n):
                upper = 0
                for b, elems in enumerate(members):
                    if elems >> a & 1:
                        upper |= positions[j][b]
                rel |= positions[i][a] & upper
            yield rel, u + '∈' + v
            if i < j:
                eq = sum(positions[i][a] & positions[j][a] for a in range(n))
                yield eq, u + '=' + v


def project(val, width, n):
    """Eliminate the last coordinate (the most significant base-n digit)."""
    step = 1
    while step < n:
        val |= val >> (width * step)
        step *= 2
    return val & ((1 << width) - 1)


def search(members, limit, arity, guarded, top, target_only=False, other=(), four=None):
    n = len(members)
    models = [members, *other]
    lanes = len(models)
    assert all(len(model) == n for model in models)
    if guarded:
        assert not other and members[0] == 0 and all(members[1:])
    start = time.perf_counter()
    prev = None
    overflow = {}
    for p in range(arity, 0, -1):
        budget = limit - (10 if guarded else 4)*(p-1)
        width = lanes * n**p
        full = (1 << width) - 1
        pool = [[] for _ in range(budget+1)]
        # Keys are the truth tables themselves. Keep the first shortest
        # representative of each semantic class. Constants cannot help.
        seen = {0: None, full: None}
        next_overflow = {}

        def forward(bits, expr, cost):
            smaller = project(bits, width//n, n)
            if smaller not in next_overflow or len(next_overflow[smaller]) > cost+4:
                next_overflow[smaller] = f'∃{NAMES[p-1]}({expr})'

        def add(bits, expr, cost):
            if bits not in seen:
                assert len(expr) == cost
                if four and p > 1 and cost > budget-6:
                    forward(bits, expr, cost)
                    if cost+3 <= budget and not expr.startswith('(¬'):
                        forward(bits ^ full, f'(¬{expr})', cost+3)
                    return
                seen[bits] = expr
                pool[cost].append((bits, expr))

        if p == arity and four:
            assert not guarded and (n, lanes, limit, arity) == (8, 3, 54, 3)
            trans = str.maketrans('@!&', '∈¬∧')
            with four.open('rb') as fh:
                while True:
                    buf = fh.read(192)
                    if not buf:
                        break
                    assert len(buf) == 192
                    line = fh.readline().decode('ascii').strip().translate(trans)
                    add(int.from_bytes(buf, 'little'), f'∃c({line})', len(line)+4)
            # The import is grouped by truth value, not by size. Reinsert
            # retained records in increasing cost alongside all other terms.
            imported = pool
            pool = [[] for _ in range(budget+1)]
            seen = {0: None, full: None}
        else:
            imported = [[] for _ in range(budget+1)]
        for bits, expr in overflow.items():
            imported[len(expr)].append((bits,expr))
        overflow.clear()
        if budget >= 3:
            if lanes == 1:
                for bits, expr in atoms(p, members):
                    add(bits, expr, 3)
            else:
                for batch in zip(*(atoms(p, model) for model in models)):
                    expr = batch[0][1]
                    bits = sum(1 << (i*lanes + lane)
                               for lane, (rel, _) in enumerate(batch)
                               for i in range(n**p) if rel >> i & 1)
                    add(bits, expr, 3)

        z = NAMES[p]
        if guarded:
            # A bare guard is available even when the largest auxiliary
            # table has been reached. It requires no stored child table.
            guards = list(atoms(p+1, members, True)) if budget >= 13 and prev else []
        for size in range(4, budget+1):
            for bits, expr in imported[size]:
                add(bits, expr, size)
            imported[size].clear()
            if guarded and size == 7:
                for i, u in enumerate(NAMES[:p]):
                    step = n**i
                    nonempty = ((1 << (step*n))-1) ^ ((1 << step)-1)
                    bits = nonempty
                    block = step*n
                    for digit in bin(width//block)[3:]:
                        bits |= bits << bits.bit_length()
                        if digit == '1':
                            bits |= nonempty << bits.bit_length()
                    add(bits, f'∃{z}({z}∈{u})', size)
            if prev is not None:
                if guarded and size >= 13:
                    for child, expr in prev[size-10]:
                        for mask, guard in guards:
                            bits = project(child & mask, width, n)
                            if bits not in seen:
                                add(bits, f'∃{z}(({guard}∧{expr}))', size)
                if not guarded and size >= 7:
                    for child, expr in prev[size-4]:
                        bits = project(child, width, n)
                        if bits not in seen:
                            add(bits, f'∃{z}({expr})', size)
            for child, expr in pool[size-3]:
                bits = full ^ child
                if bits not in seen:
                    add(bits, f'(¬{expr})', size)
            for left in range(3, (size-3)//2 + 1):
                right = size-3-left
                if not pool[right]:
                    continue
                for i, (v, f) in enumerate(pool[left]):
                    for j, (w, g) in enumerate(pool[right]):
                        if left == right and j >= i:
                            break
                        bits = v & w
                        if bits not in seen:
                            add(bits, f'({f}∧{g})', size)
        if not target_only:
            print(f'arity={p} budget={budget} classes={len(seen)-2} '
                  f'seconds={time.perf_counter()-start:.2f}', flush=True)
        prev = pool
        overflow = next_overflow
    return {m: seen.get(((1 << lanes)-1) << (m*lanes)) for m in range(top+1)}


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('--top', type=int, default=7)
    ap.add_argument('--extras', choices=['none','one','rich'], default='one')
    ap.add_argument('--limit', type=int, default=55)
    ap.add_argument('--arity', type=int)
    ap.add_argument('--plain', action='store_true')
    ap.add_argument('--save', type=Path)
    args = ap.parse_args()
    members = domain(args.top, args.extras)
    if not 3 <= args.top or not 10 <= args.limit <= 56:
        ap.error('use --top >= 3 and 10 <= --limit <= 56')
    if args.plain and args.arity is None:
        ap.error('plain mode needs --arity')
    arity = args.arity or 1 + (args.limit-3)//10
    print(f'guarded={not args.plain} domain={members} arity={arity}', flush=True)
    result = search(members, args.limit, arity, not args.plain, args.top)
    for m, expr in result.items():
        print(f'm={m}: ' + (f'{len(expr)} {expr}' if expr else 'no singleton'))
    if args.save and result[2]:
        args.save.write_text(result[2]+'\n', encoding='utf-8')
