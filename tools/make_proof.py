"""Produce an independently checkable Lean witness for a successful table.

Also handles impossible no-U-turn tables via the formal criterion.
Example: python make_proof.py 2 3 4 4 5 4 > Example.lean
         lake env lean Example.lean
"""
from __future__ import annotations

import sys
from railway import solve


def proof(f: list[int]) -> str:
    r = solve(f)
    n = len(f)
    if not r.possible and any(i == j for i, j in enumerate(f)):
        raise ValueError("For negative cases with U-turns see Paper III.")
    header = f"""import Criterion
open SwitchTracks.Higher SwitchTracks.Higher.Criterion
set_option maxHeartbeats 4000000
def route (p : Fin {n}) : Fin {n} := {f}[p.val]'(by simp)
"""
    if not r.possible:
        return header + """
theorem impossible : ¬ Solvable route := by
  rw [finite_iff (route := route) (by decide)]
  unfold Separated EntryOnly
  decide
"""
    mates = [-1] * n
    for a, b in r.tracks:
        mates[a], mates[b] = b, a
    return header + f"""
def result : Wiring (Fin {n}) where
  mate p := {mates}[p.val]'(by simp)
  back := by decide
  distinct := by decide

def arrivals : List (Fin {n}) := {list(r.arrivals)}

theorem verified : Period result route arrivals ∧ Covers result arrivals := by
  constructor
  · constructor <;> decide
  · unfold Covers
    decide

theorem possible : Solvable route := ⟨result, arrivals, verified⟩
"""


if __name__ == "__main__":
    if len(sys.argv) < 2:
        sys.exit("Supply a nonempty list of exit port numbers.")
    try:
        print(proof([int(x) for x in sys.argv[1:]]))
    except ValueError as e:
        sys.exit(str(e))
