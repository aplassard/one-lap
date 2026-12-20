"""Fixed stem pairs (0,1),(2,3),... with restricted arm partners.

Input row i lists j for which the selected arm of R(i) can meet the
unselected arm of j. Handles maximum degree two and, more generally,
components that are complete bipartite or have maximum degree two.
"""
from __future__ import annotations
import argparse
from dataclasses import dataclass, asdict
from itertools import product
from math import factorial, prod
import json
from railway import Result, verify


@dataclass(frozen=True)
class Answer:
    count: int | None
    order: tuple[int, ...] = ()
    witness: Result | None = None


def _det(a):
    """Bareiss elimination over the integers, including the empty minor."""
    sign = denom = 1
    for k in range(len(a) - 1):
        pivot = next((i for i in range(k, len(a)) if a[i][k]), None)
        if pivot is None:
            return 0
        if pivot != k:
            a[k], a[pivot] = a[pivot], a[k]
            sign *= -1
        for i in range(k + 1, len(a)):
            for j in range(k + 1, len(a)):
                a[i][j] = (a[k][k]*a[i][j] - a[i][k]*a[k][j]) // denom
        denom = a[k][k]
    return sign*a[-1][-1] if a else 1


def _blocks(rows):
    # Each item in choices describes one independent component.
    # A choice is a list of complete blocks (left labels, right labels).
    n = len(rows)
    adj = [[] for _ in range(2*n)]
    for i, row in enumerate(rows):
        for j in row:
            adj[i].append(n+j)
            adj[n+j].append(i)
    choices = []
    seen = set()
    for v in range(2*n):
        if v in seen:
            continue
        todo = [v]
        seen.add(v)
        for x in todo:
            for y in adj[x]:
                if y not in seen:
                    todo.append(y)
                    seen.add(y)
        left = [x for x in todo if x < n]
        right = [x-n for x in todo if x >= n]
        if len(left) != len(right):
            return None
        if all(len(adj[x]) == len(right) for x in left):
            choices.append([[(left, right)]])
            continue
        if any(len(adj[x]) > 2 for x in todo):
            raise ValueError("A non-complete component has degree greater than two.")
        leaf = next((x for x in todo if len(adj[x]) == 1), None)
        path = [leaf if leaf is not None else v]
        while len(path) < len(todo):
            path.append(next(x for x in adj[path[-1]] if len(path) == 1 or x != path[-2]))
        options = []
        for offset in range(2 if leaf is None else 1):
            order = path[offset:] + path[:offset]
            options.append([([min(a,b)], [max(a,b)-n])
                            for a,b in zip(order[::2], order[1::2])])
        choices.append(options)
    return choices


def _tour(blocks, n, count):
    # Label i is an arc from the block containing right i to the
    # block containing left i. Every block is already balanced.
    dest = [0]*n
    out = []
    for k,(left,right) in enumerate(blocks):
        for i in left:
            dest[i] = k
        out.append(right.copy())
    stack = [(0,None)]
    order = []
    while stack:
        v, edge = stack[-1]
        if out[v]:
            i = out[v].pop()
            stack.append((dest[i],i))
        else:
            stack.pop()
            if edge is not None:
                order.append(edge)
    if len(order) != n:
        return 0, ()
    if not count:
        return 1, tuple(reversed(order))
    # Out-Laplacian with root 0 deleted. Parallel arcs contribute
    # multiplicity. Loops cancel from the minor but affect factorials.
    minor = [[0]*(len(blocks)-1) for _ in blocks[1:]]
    for k,(_,right) in enumerate(blocks[1:]):
        for j in right:
            minor[k][k] += 1
            if dest[j] != 0:
                minor[k][dest[j]-1] -= 1
    ways = _det(minor)*prod(factorial(len(right)-1) for _,right in blocks)
    return ways, tuple(reversed(order))


def realize(order):
    """Physical port numbers in triples (stem, selected, other)."""
    n = len(order)
    r = lambda i: i ^ 1
    tracks = [(3*i,3*r(i)) for i in range(0,n,2)]
    tracks += [(3*r(i)+1,3*j+2) for i,j in zip(order,order[1:]+order[:1])]
    arrivals = tuple(p for i in order for p in (3*i+2,3*r(i)))
    witness = Result(True,"Cyclic order of unselected arms.",tuple(tracks),arrivals)
    f = [p for s in range(0,3*n,3) for p in (s+1,s,s)]
    if not verify(f,witness):
        raise AssertionError("Invalid physical witness")
    return witness


def solve(rows, count=True):
    rows = [tuple(row) for row in rows]
    n = len(rows)
    if n == 0 or n%2:
        raise ValueError("Supply a positive even number of switches.")
    for row in rows:
        if any(type(j) is not int or not 0 <= j < n for j in row) or len(row) != len(set(row)):
            raise ValueError("Each row must list distinct indices between 0 and n-1.")
    choices = _blocks(rows)
    first = ()
    total = 0
    if choices is not None:
        for branch in product(*choices):
            blocks = [b for group in branch for b in group]
            ways, order = _tour(blocks,n,count)
            total += ways
            if ways and not first:
                first = order
                if not count:
                    break
    if first and not all(j in rows[i] for i,j in zip(first,first[1:]+first[:1])):
        raise AssertionError("Illegal partner in cyclic order")
    return Answer(total if count else None,first,realize(first) if first else None)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("rows",type=json.loads,help="JSON array of allowed successor lists")
    cli.add_argument("--first",action="store_true",help="skip counting")
    args = cli.parse_args()
    try:
        print(json.dumps(asdict(solve(args.rows,not args.first))))
    except ValueError as exc:
        cli.error(str(exc))
