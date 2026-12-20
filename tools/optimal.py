"""Shortest covering lap for a freely wired no-U-turn table. O(n) time and space."""
from __future__ import annotations
from dataclasses import asdict
from typing import Sequence
import argparse
import json

from railway import Result, solve, verify


def _blocks(f: Sequence[int]) -> list[list[int]]:
    """Precondition: feasible, nonempty table without fixed points."""
    n = len(f)
    adj = [[] for _ in f]
    pred = [-1] * n
    for p, q in enumerate(f):
        pred[q] = p
        if f[q] != p or p < q:  # two opposite arcs give one undirected edge
            adj[p].append(q)
            adj[q].append(p)
    degree = list(map(len, adj))
    leaves = [p for p, d in enumerate(degree) if d == 1]
    active = [True] * n
    blocks = []
    head = [-1] * n

    def take(p: int, q: int) -> None:
        assert active[p] and active[q] and p != q
        if f[p] != q:
            p, q = q, p
        assert f[p] == q
        head[q] = len(blocks)
        blocks.append([p, q])
        active[p] = active[q] = False
        for v in (p, q):
            for u in adj[v]:
                if active[u]:
                    degree[u] -= 1
                    if degree[u] == 1:
                        leaves.append(u)

    for p, v in enumerate(pred):
        if v == -1:
            take(p, f[p])
    while leaves:
        p = leaves.pop()
        if active[p] and degree[p] == 1:
            take(p, next(q for q in adj[p] if active[q]))
    # Remaining nontrivial components are cycles. One arbitrary edge
    # breaks each cycle into a path, then leaf removal is optimal.
    for p in range(n):
        if active[p] and degree[p]:
            take(p, next(q for q in adj[p] if active[q]))
            while leaves:
                q = leaves.pop()
                if active[q] and degree[q] == 1:
                    take(q, next(r for r in adj[q] if active[r]))
    for p, free in enumerate(active):
        if free:
            j = head[pred[p]]
            assert j >= 0 and len(blocks[j]) == 2
            blocks[j].append(p)
    return blocks


def shortest(route: Sequence[int]) -> Result:
    f = tuple(route)
    if any(i == j for i, j in enumerate(f)):
        raise ValueError("The shortest-lap theorem excludes U-turns. Use railway.py for feasibility.")
    test = solve(f)
    if not test.possible:
        return test
    blocks = _blocks(f)
    middles = [i for i, b in enumerate(blocks) if len(b) == 3]
    assert len(middles) % 2 == 0
    arrivals = [[b[0]] for b in blocks]
    exits = [b[-1] for b in blocks]
    tracks = []
    for i, j in zip(middles[::2], middles[1::2]):
        a, c = blocks[i][1], blocks[j][1]
        tracks.append((a, c))
        arrivals[i].append(c)
        arrivals[j].append(a)
        exits[i], exits[j] = exits[j], exits[i]
    for i, endpoint in enumerate(exits):
        tracks.append((endpoint, blocks[(i + 1) % len(blocks)][0]))
    answer = Result(True, f"Maximum matching size {len(blocks)}.", tuple(tracks),
                    tuple(x for row in arrivals for x in row))
    if not verify(f, answer) or len(answer.arrivals) != len(f) - len(blocks):
        raise AssertionError("Invalid optimal-lap witness")
    return answer


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("exits", type=int, nargs="+")
    args = cli.parse_args()
    try:
        print(json.dumps(asdict(shortest(args.exits))))
    except ValueError as exc:
        cli.error(str(exc))
