"""Enumerate all winning boards, verify par and generate the Lean witnesses.
From the project root run 'python3 tools/puzzles.py --write' to regenerate.
"""
import itertools
import math
from pathlib import Path
import sys

LEVELS = {
    2: [(1, 6)],
    4: [(1, 12), (3, 7)],
    6: [(1, 18), (3, 11), (6, 8), (9, 16)],
}


def pairings(ports):
    if not ports:
        yield []
        return
    for i in range(1, len(ports)):
        for rest in pairings(ports[1:i] + ports[i + 1:]):
            yield [(ports[0], ports[i])] + rest


def matching(pairs):
    m = [None] * (2 * len(pairs))
    for u, v in pairs:
        assert u != v and m[u] is m[v] is None
        m[u], m[v] = v, u
    return tuple(m)


def replace(m, a, b):
    assert a != b and m[a] != b
    p, q = m[a], m[b]
    r = list(m)
    r[a], r[b], r[p], r[q] = q, p, b, a
    return tuple(r)


def start(n):
    pairs = [(i + j, i + j + 3) for i in range(0, n * 3, 6) for j in range(3)]
    m = matching(pairs)
    return replace(m, 6, 7) if n == 6 else m


def route(p):
    # Each block of three is ordered selected, stem, other.
    return p - p % 3 + int(p % 3 != 1)


def lap(m):
    """Find the cycle using the greatest number of distinct physical tracks."""
    seen, best, word = set(), 0, []
    for p in range(len(m)):
        if p in seen:
            continue
        now = {}
        while p not in seen:
            now[p] = len(now)
            seen.add(p)
            p = m[route(p)]
        if p in now:
            arr = list(now)[now[p]:]
            used = {min(i, m[i]) for i in arr}
            if len(used) > best:
                best, word = len(used), arr
    return best, word


def distance(r, s):
    """Count components of the two-coloured union, keeping double edges."""
    seen = set()
    cycles = 0
    for i in range(len(r)):
        if i in seen:
            continue
        cycles += 1
        while i not in seen:
            seen.update([i, r[i]])
            i = s[r[i]]
    return len(r) // 2 - cycles


def targets(n):
    for stems in pairings(list(range(n))):
        a = matching(stems)
        for rest in itertools.permutations(range(1, n)):
            order = (0,) + rest + (0,)
            yield matching([(3*i+1, 3*j+1) for i, j in stems] +
                           [(3*a[i], 3*j+2) for i, j in zip(order, order[1:])])


def theorem(n, m, moves):
    # Use the original physical Y data type and its turn function.
    def port(p):
        return ['selected', 'stem', 'other'][p % 3] + ' ' + str(p // 3)
    cases = ''.join(f'    | {port(p)} => {port(q)}\n' for p, q in enumerate(m))
    word = ', '.join(port(p) for p in lap(m)[1])
    return f"""
/- Board labels are one-based. Swap {moves} in order. -/
namespace Level{n}

def board : Layout (Fin {n}) where
  mate
{cases}  back := by intro p; cases p <;> revert ‹Fin {n}› <;> decide
  distinct := by intro p; cases p <;> revert ‹Fin {n}› <;> decide

def arrivals : List (Port (Fin {n})) := [{word}]

theorem solved : Circuit board arrivals ∧ Covers board arrivals := by
  constructor
  · constructor <;> decide
  · intro p
    cases p <;> revert ‹Fin {n}› <;> decide

#print axioms solved
end Level{n}
"""


def main():
    source = """import SwitchTracks

/-! Three solved boards. The finite checks prove the final wiring and period.
Move replay and optimality are checked separately in tools/puzzles.py. -/
open SwitchTracks SwitchTracks.Port
namespace OneLap
"""
    for n, moves in LEVELS.items():
        m = start(n)
        wins = set(targets(n))
        assert len(wins) == math.prod(range(1, n, 2)) * math.factorial(n - 1)
        assert all(lap(goal)[0] == n * 3 // 2 for goal in wins)
        if n < 6:
            all_wins = {matching(p) for p in pairings(list(range(3 * n)))
                        if lap(matching(p))[0] == 3 * n // 2}
            assert all_wins == wins
        par = min(distance(m, goal) for goal in wins)
        assert par == len(moves)
        print(f'{n} switches, {len(wins)} winning boards, par {par}, swaps {moves}')
        for a, b in moves:
            m = replace(m, a - 1, b - 1)
        assert m in wins
        source += theorem(n, m, moves)
    source += '\nend OneLap\n'
    dest = Path(__file__).resolve().parents[1] / 'lean' / 'Game.lean'
    if '--write' in sys.argv:
        dest.write_text(source, encoding='utf-8')
    else:
        assert source == dest.read_text(encoding='utf-8'), 'Game.lean is out of date'


if __name__ == '__main__':
    main()
