import Criterion
open SwitchTracks.Higher SwitchTracks.Higher.Criterion
#print axioms necessary
#print axioms sufficient
#print axioms exists_iff
#print axioms finite_iff
#print axioms arbitrary_iff
#print axioms solvable_iff_word

-- Same degree. One target changes, making two entry-only ports collide.
def good (p : Fin 6) : Fin 6 :=
  [2,3,4,4,5,4][p.val]'(by simp)
def bad (p : Fin 6) : Fin 6 :=
  [2,2,4,4,5,4][p.val]'(by simp)

example : Solvable good := by
  rw [finite_iff (route := good) (by decide)]
  unfold Separated EntryOnly
  decide

example : ¬ Solvable bad := by
  rw [finite_iff (route := bad) (by decide)]
  unfold Separated EntryOnly
  decide

-- An example using the unrestricted certificate, including two U-turns.
def returns (p : Fin 4) : Fin 4 :=
  [1,0,2,3][p.val]'(by simp)

example : Solvable returns := by
  apply solvable_iff_word.mpr
  refine ⟨[0,3,1,2], ?_⟩
  constructor
  · decide
  · decide
  · intro p
    refine ⟨([2,3,0,1] : List (Fin 4))[p.val]'(by simp), ?_⟩
    revert p
    unfold Adjacent
    decide
  · unfold Adjacent; decide
  · unfold Adjacent; decide
