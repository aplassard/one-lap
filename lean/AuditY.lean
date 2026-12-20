import SwitchTracks

open SwitchTracks

#print axioms exists_iff
#print axioms Layout.even
#print axioms Family.works
#print axioms Family.two_steps
#print axioms Circuit.length_eq_two_mul
#print axioms Circuit.any_start
#print axioms Circuit.bidirectional_iff
#print axioms Circuit.stem_to_stem
#print axioms Circuit.selected_to_other
#print axioms Circuit.no_bipartite
#print axioms Circuit.blocked_arm_impossible
#print axioms Four.threeLoops_ok
#print axioms Four.tetrahedron_ok
#print axioms Four.both_traces
#print axioms Four.four_switch_period

-- These concrete statements use the general classification.
example : ∃ (w : Layout (Fin 60)) (xs : List (Port (Fin 60))),
    Circuit w xs ∧ Covers w xs := (exists_iff 60).mpr (by decide)

example : ¬ ∃ (w : Layout (Fin 3)) (xs : List (Port (Fin 3))),
    Circuit w xs ∧ Covers w xs := by
  rw [exists_iff]
  decide

example : ∀ p, Four.threeLoops.step p ∈ Four.threeLoopsLap :=
  Four.threeLoops_ok.1.any_start Four.threeLoops_ok.2
