"""Free wiring for a fixed routing table. Python 3.10+, standard library only.

Input f[p] is the departure port for an arrival at port p. The port numbers
are global. The wiring is a perfect matching, including possible tracks
between two ports of the same switch. No U-turn assumption is needed.
"""
from __future__ import annotations

from dataclasses import asdict, dataclass
import argparse
import json
from typing import Sequence


@dataclass(frozen=True)
class Result:
    possible: bool
    reason: str
    # Each pair is one physical track. The arrival word omits the return
    # to its first port. Each step from p ends at the mate of f[p].
    tracks: tuple[tuple[int, int], ...] = ()
    arrivals: tuple[int, ...] = ()


def verify(f: Sequence[int], answer: Result) -> bool:
    """Independent certificate check. No criterion or constructor is used."""
    n = len(f)
    if (not answer.possible or not answer.arrivals or
            any(type(v) is not int or not 0 <= v < n for v in f)):
        return False
    mate = [-1] * n
    for a, b in answer.tracks:
        if not (0 <= a < n and 0 <= b < n and a != b):
            return False
        if mate[a] != -1 or mate[b] != -1:
            return False
        mate[a], mate[b] = b, a
    if -1 in mate:
        return False
    xs = answer.arrivals
    visited = set(xs)
    if len(visited) != len(xs):
        return False
    for i, p in enumerate(xs):
        if not (0 <= p < n and mate[f[p]] == xs[(i + 1) % len(xs)]):
            return False
    return all(a in visited or b in visited for a, b in answer.tracks)


def _tree(cycles: list[list[int]]) -> list[tuple[int, int]]:
    """Realize a tree whose degrees are the cycle lengths. Each track joins
    two still-separate cycles, splicing their permutations into one."""
    leaves = [i for i, c in enumerate(cycles) if len(c) == 1]
    big = [i for i, c in enumerate(cycles) if len(c) > 1]
    pairs = []
    while big:
        i, j = leaves.pop(), big[-1]
        pairs.append((cycles[i].pop(), cycles[j].pop()))
        if len(cycles[j]) == 1:
            leaves.append(big.pop())
    assert len(leaves) == 2
    pairs.append((cycles[leaves[0]].pop(), cycles[leaves[1]].pop()))
    return pairs


def _splice(paths: list[list[int]], slack: int) -> list[tuple[int, int]]:
    """Partition into open walks, then connect their terminals in a ring."""
    # Every split removes two units of slack. Consume all we can while
    # keeping enough internal ports for the one-vertex cycles.
    singles: list[int] = []
    blocks: list[list[int]] = []
    for path in paths:
        if len(path) == 1:
            singles.append(path[0])
            continue
        left = 0
        while slack and len(path) - left >= 4:
            blocks.append(path[left:left+2])
            left += 2
            slack -= 2
        blocks.append(path[left:])

    tracks = []
    free = []
    for i, block in enumerate(blocks):
        for p in block[1:-1]:
            if singles:
                # Route through the singleton and immediately back to p.
                tracks.append((p, singles.pop()))
            else:
                # Slack is positive only when every nonsingleton block
                # has size two or three. At most one free middle per block.
                assert len(block) == 3
                free.append(i)
    assert not singles and len(free) == slack and slack % 2 == 0
    exits = [block[-1] for block in blocks]
    for i, j in zip(free[::2], free[1::2]):
        tracks.append((blocks[i][1], blocks[j][1]))
        # Crossing the middles swaps which exit each starting port reaches.
        exits[i], exits[j] = exits[j], exits[i]
    for i, endpoint in enumerate(exits):
        tracks.append((endpoint, blocks[(i + 1) % len(blocks)][0]))
    return tracks


def solve(route: Sequence[int]) -> Result:
    """Return a complete witness or an obstruction in O(n) time and space."""
    f = tuple(route)
    n = len(f)
    if any(type(v) is not int or not 0 <= v < n for v in f):
        raise ValueError("Each exit must be an integer from 0 through n-1.")
    if n == 0 or n % 2:
        return Result(False, "A nonempty full wiring needs a positive even port count.")
    indeg = [0] * n
    for v in f:
        indeg[v] += 1
    sources = [v for v in range(n) if indeg[v] == 0]
    owner = [-1] * n
    for p in sources:
        q = owner[f[p]]
        if q != -1:
            return Result(False, f"Entry-only ports {q} and {p} both lead to exit {f[p]}.")
        owner[f[p]] = p

    # Reserve every forced first arrow before extending any path. Otherwise
    # an early path could swallow the second port of a later path.
    paths = [[v, f[v]] for v in sources]
    seen = [False] * n
    for a, b in paths:
        seen[a] = seen[b] = True

    def grow(path: list[int]) -> None:
        while not seen[q := f[path[-1]]]:
            seen[q] = True
            path.append(q)

    for path in paths:
        grow(path)
    # The unvisited components are pure cycles, including isolated U-turns.
    for p in range(n):
        if seen[p]:
            continue
        seen[p] = True
        cycle = [p]
        grow(cycle)
        assert f[cycle[-1]] == p
        paths.append(cycle)

    L, C, m = len(sources), len(paths) - len(sources), n // 2
    if L + C > m + int(L == 0):
        return Result(False, f"Insufficient tracks: L={L}, C={C}, m={m}.")
    if L == 0 and C == m+1:
        tracks = _tree(paths)
        reason = "Pure cycles connected by a tree."
    else:
        tracks = _splice(paths, n - 2 * (L + C))
        reason = "Port paths spliced into one lap."

    mate = [-1] * n
    for a, b in tracks:
        mate[a], mate[b] = b, a
    # The final splice lands at the designated first arrival. Other starting
    # directions can enter a different cycle for a general routing function.
    time = [-1] * n
    states: list[int] = []
    p = tracks[-1][1]
    while time[p] == -1:
        time[p] = len(states)
        states.append(p)
        p = mate[f[p]]
    answer = Result(True, reason, tuple(tracks), tuple(states[time[p]:]))
    if not verify(f, answer):
        raise AssertionError("Internal witness check failed")
    return answer


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Build one covering railway from a local routing table.")
    parser.add_argument("exits", type=int, nargs="+", help="f[0] f[1] ... f[n-1], using zero-based ports")
    args = parser.parse_args()
    try:
        result = solve(args.exits)
    except ValueError as exc:
        parser.error(str(exc))
    print(json.dumps(asdict(result)))
