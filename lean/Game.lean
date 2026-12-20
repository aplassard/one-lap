import SwitchTracks

/-! Three solved boards. The finite checks prove the final wiring and period.
Move replay and optimality are checked separately in tools/puzzles.py. -/
open SwitchTracks SwitchTracks.Port
namespace OneLap

/- Board labels are one-based. Swap [(1, 6)] in order. -/
namespace Level2

def board : Layout (Fin 2) where
  mate
    | selected 0 => other 0
    | stem 0 => stem 1
    | other 0 => selected 0
    | selected 1 => other 1
    | stem 1 => stem 0
    | other 1 => selected 1
  back := by intro p; cases p <;> revert ‹Fin 2› <;> decide
  distinct := by intro p; cases p <;> revert ‹Fin 2› <;> decide

def arrivals : List (Port (Fin 2)) := [stem 1, other 1, stem 0, other 0]

theorem solved : Circuit board arrivals ∧ Covers board arrivals := by
  constructor
  · constructor <;> decide
  · intro p
    cases p <;> revert ‹Fin 2› <;> decide

#print axioms solved
end Level2

/- Board labels are one-based. Swap [(1, 12), (3, 7)] in order. -/
namespace Level4

def board : Layout (Fin 4) where
  mate
    | selected 0 => other 2
    | stem 0 => stem 1
    | other 0 => selected 3
    | selected 1 => other 3
    | stem 1 => stem 0
    | other 1 => selected 2
    | selected 2 => other 1
    | stem 2 => stem 3
    | other 2 => selected 0
    | selected 3 => other 0
    | stem 3 => stem 2
    | other 3 => selected 1
  back := by intro p; cases p <;> revert ‹Fin 4› <;> decide
  distinct := by intro p; cases p <;> revert ‹Fin 4› <;> decide

def arrivals : List (Port (Fin 4)) := [stem 1, other 3, stem 2, other 1, stem 0, other 2, stem 3, other 0]

theorem solved : Circuit board arrivals ∧ Covers board arrivals := by
  constructor
  · constructor <;> decide
  · intro p
    cases p <;> revert ‹Fin 4› <;> decide

#print axioms solved
end Level4

/- Board labels are one-based. Swap [(1, 18), (3, 11), (6, 8), (9, 16)] in order. -/
namespace Level6

def board : Layout (Fin 6) where
  mate
    | selected 0 => other 4
    | stem 0 => stem 1
    | other 0 => selected 2
    | selected 1 => other 5
    | stem 1 => stem 0
    | other 1 => selected 3
    | selected 2 => other 0
    | stem 2 => stem 3
    | other 2 => selected 4
    | selected 3 => other 1
    | stem 3 => stem 2
    | other 3 => selected 5
    | selected 4 => other 2
    | stem 4 => stem 5
    | other 4 => selected 0
    | selected 5 => other 3
    | stem 5 => stem 4
    | other 5 => selected 1
  back := by intro p; cases p <;> revert ‹Fin 6› <;> decide
  distinct := by intro p; cases p <;> revert ‹Fin 6› <;> decide

def arrivals : List (Port (Fin 6)) := [stem 1, other 5, stem 4, other 2, stem 3, other 1, stem 0, other 4, stem 5, other 3, stem 2, other 0]

theorem solved : Circuit board arrivals ∧ Covers board arrivals := by
  constructor
  · constructor <;> decide
  · intro p
    cases p <;> revert ‹Fin 6› <;> decide

#print axioms solved
end Level6

end OneLap
