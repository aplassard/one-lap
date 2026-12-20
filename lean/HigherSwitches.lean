import Std

/-!
# Higher-degree railway switches

Self-contained companion to SwitchTracks.lean, using Lean 4.19 and Std.

* A port is an individual opening of a particular switch.
* The local routing function chooses an exit given an arrival.
* The external wiring pairs ports with tracks.
* The train has no memory, and the routing rule never changes.

One fixed fan with four or more ports prevents a covering period, regardless
of the rest of the layout. But for every positive even degree there is a pair
of fixed, reversible switches that covers every connecting track exactly once.
-/

namespace SwitchTracks.Higher

variable {P : Type}

structure Wiring (P : Type) where
  mate : P → P
  back : ∀ p, mate (mate p) = p
  distinct : ∀ p, mate p ≠ p

def step (w : Wiring P) (route : P → P) (p : P) := w.mate (route p)

def rotate {α : Type} : List α → List α
  | [] => []
  | x :: xs => xs ++ [x]

/-- A shortest repeating lap. A port cannot occur twice before the return
to the start, though a track can be used once in each direction. -/
structure Period (w : Wiring P) (route : P → P) (xs : List P) : Prop where
  nonempty : xs ≠ []
  simple : xs.Nodup
  follows : xs.map (step w route) = rotate xs

def Covers (w : Wiring P) (xs : List P) : Prop :=
  ∀ p, p ∈ xs ∨ w.mate p ∈ xs

/-- No track has both of its ends in the arrival list. In a period, this
together with coverage means each track is traversed exactly once. -/
def Once (w : Wiring P) (xs : List P) : Prop :=
  Covers w xs ∧ ∀ p, p ∈ xs → w.mate p ∉ xs

def EntryOnly (route : P → P) (p : P) : Prop := ∀ q, route q ≠ p

namespace Period
variable {w : Wiring P} {route : P → P} {xs : List P}

theorem perm (c : Period w route xs) : (xs.map (step w route)).Perm xs := by
  rw [c.follows]
  cases xs with
  | nil => exact List.Perm.refl _
  | cons a tail => exact List.perm_append_comm (l₁ := tail) (l₂ := [a])

/-- If the train never leaves through p, it must arrive through p on any
covering period. This also handles two ports connected to each other. -/
theorem entry_required (c : Period w route xs) (h : Covers w xs)
    {p : P} (hp : EntryOnly route p) : p ∈ xs := by
  rcases h p with hit | hit
  · exact hit
  obtain ⟨q, _, e⟩ := List.mem_map.mp (c.perm.mem_iff.mpr hit)
  have eq := congrArg w.mate e
  simp only [step, w.back] at eq
  exact False.elim (hp q eq)

/-- On the repeating lap, distinct arrivals must have distinct successors. -/
private theorem unique {f : P → P} {ys : List P} (nd : (ys.map f).Nodup)
    {p q : P} (h₁ : p ∈ ys) (h₂ : q ∈ ys) (e : f p = f q) : p = q := by
  induction ys with
  | nil => simp at h₁
  | cons a tail ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.mp h₁ with rfl | h₁' <;>
      rcases List.mem_cons.mp h₂ with rfl | h₂'
    · rfl
    · exact False.elim (nd.1 (List.mem_map.mpr ⟨_, h₂', e.symm⟩))
    · exact False.elim (nd.1 (List.mem_map.mpr ⟨_, h₁', e⟩))
    · exact ih nd.2 h₁' h₂'

/-- Local obstruction, valid at any degree. Two distinct entry-only
ports that always merge into the same exit forbid full coverage. -/
theorem merge_obstruction (c : Period w route xs) {p q : P}
    (ne : p ≠ q) (hp : EntryOnly route p) (hq : EntryOnly route q)
    (same : route p = route q) : ¬ Covers w xs := by
  intro h
  exact ne (unique (c.perm.symm.nodup c.simple) (c.entry_required h hp)
    (c.entry_required h hq) (congrArg w.mate same))

end Period

/-! ## A single fixed fan, embedded in an arbitrary larger network -/

namespace Fan

/-- There are k+4 local ports and an arbitrary collection of other ports. -/
inductive Port (k : Nat) (Rest : Type) where
  | stem
  | selected
  | spare (i : Fin (k+2))
  | outside (p : Rest)
  deriving DecidableEq, Repr

open Port
variable {k : Nat} {Rest : Type}

def turn (elsewhere : Rest → Rest) : Port k Rest → Port k Rest
  | stem => selected
  | selected | spare _ => stem
  | outside p => outside (elsewhere p)

/-- This quantifies over the entire wiring and every memoryless rule outside
the fan. The first two unselected arms already give a contradiction. -/
theorem impossible (w : Wiring (Port k Rest)) (elsewhere : Rest → Rest)
    (xs : List (Port k Rest)) (c : Period w (turn elsewhere) xs) :
    ¬ Covers w xs := by
  apply c.merge_obstruction (p := spare 0) (q := spare 1)
  · intro e
    have v := congrArg Fin.val (Port.spare.inj e)
    simp at v
  · intro q; cases q <;> simp [turn]
  · intro q; cases q <;> simp [turn]
  · rfl

end Fan

/-! ## Constructive solution with two switches of any even degree

For d = 2(m+1) tracks, make pairs of lanes indexed by i = 0 through m.
The right switch pairs lanes (1,2), (3,4), ... . The left switch pairs
(2,3), (4,5), ... , (d,1). No setting changes as the train runs.
-/

namespace Paired

/-- Out and Back denote the outward and returning lanes in one pair.
The four constructors specify the endpoint of a track at the left or right. -/
inductive Port (m : Nat) where
  | leftOut (i : Fin (m+1))
  | leftBack (i : Fin (m+1))
  | rightOut (i : Fin (m+1))
  | rightBack (i : Fin (m+1))
  deriving Repr, DecidableEq

open Port
variable {m : Nat}

def advance (i : Fin (m+1)) : Fin (m+1) :=
  ⟨if i.val = m then 0 else i.val + 1, by split <;> omega⟩

def retreat (i : Fin (m+1)) : Fin (m+1) :=
  ⟨if i.val = 0 then m else i.val - 1, by split <;> omega⟩

@[simp] theorem advance_retreat (i : Fin (m+1)) : advance (retreat i) = i := by
  apply Fin.ext
  simp only [advance, retreat]
  split <;> split <;> omega

@[simp] theorem retreat_advance (i : Fin (m+1)) : retreat (advance i) = i := by
  apply Fin.ext
  simp only [advance, retreat]
  split <;> split <;> omega

def tracks (m : Nat) : Wiring (Port m) where
  mate
    | leftOut i => rightOut i
    | rightOut i => leftOut i
    | leftBack i => rightBack i
    | rightBack i => leftBack i
  back := by intro p; cases p <;> rfl
  distinct := by intro p; cases p <;> simp

def turn : Port m → Port m
  | rightOut i => rightBack i
  | rightBack i => rightOut i
  | leftBack i => leftOut (advance i)
  | leftOut i => leftBack (retreat i)

theorem reversible (p : Port m) : turn (turn p) = p := by
  cases p <;> simp [turn]

theorem no_reversals (p : Port m) : turn p ≠ p := by
  cases p <;> simp [turn]

theorem two_steps (i : Fin (m+1)) :
    step (tracks m) turn (step (tracks m) turn (rightOut i)) =
      rightOut (advance i) := rfl

private def blocks (vs : List (Fin (m+1))) : List (Port m) :=
  vs.flatMap fun i => [rightOut i, leftBack i]

def lap (m : Nat) : List (Port m) := blocks (List.finRange (m+1))

private theorem in_range (i : Fin (m+1)) : i ∈ List.finRange (m+1) := by
  apply List.mem_iff_getElem.mpr
  refine ⟨i.val, by simp, ?_⟩
  apply Fin.ext
  simp

private theorem order (m : Nat) :
    (List.finRange (m+1)).map advance = rotate (List.finRange (m+1)) := by
  have middle : advance ∘ Fin.castSucc (n := m) = Fin.succ := by
    funext i
    apply Fin.ext
    simp [advance, Nat.ne_of_lt i.isLt]
  have last : advance (Fin.last m) = 0 := by
    apply Fin.ext
    simp [advance]
  conv => lhs; rw [List.finRange_succ_last]
  conv => rhs; rw [List.finRange_succ]
  simp only [List.map_append, List.map_map, middle, List.map_cons, last,
    List.map_nil, rotate]

private theorem blocks_unique {vs : List (Fin (m+1))} (h : vs.Nodup) :
    (blocks vs).Nodup := by
  induction vs with
  | nil => exact List.nodup_nil
  | cons i vs ih =>
    obtain ⟨fresh, nd⟩ := List.nodup_cons.mp h
    change (rightOut i :: leftBack i :: blocks vs).Nodup
    rw [List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ?_, ih nd⟩ <;> simp [blocks, List.mem_flatMap, fresh]

private theorem next {a b : Fin (m+1)} {vs : List (Fin (m+1))}
    (h : (a :: vs).map advance = vs ++ [b]) :
    (blocks (a :: vs)).map (step (tracks m) turn) =
      leftBack a :: (blocks vs ++ [rightOut b]) := by
  induction vs generalizing a with
  | nil =>
    have eq : advance a = b := by simpa using h
    simp [blocks, step, tracks, turn, eq]
  | cons i vs ih =>
    obtain ⟨e, tail⟩ := List.cons.inj h
    change (rightOut a :: leftBack a :: blocks (i :: vs)).map _ = _
    rw [List.map_cons, List.map_cons, ih tail]
    simp [blocks, step, tracks, turn, e]

/-- A covering period with exactly one traversal of every track. -/
theorem works (m : Nat) : Period (tracks m) turn (lap m) ∧ Once (tracks m) (lap m) := by
  constructor
  · constructor
    · simp [lap, List.finRange_succ, blocks]
    · apply blocks_unique
      apply List.pairwise_iff_getElem.mpr
      intro i j hi hj hij e
      have eq := congrArg Fin.val e
      simp only [List.getElem_finRange] at eq
      exact (Nat.ne_of_lt hij) eq
    · have h := order m
      rw [List.finRange_succ, rotate] at h
      unfold lap
      rw [List.finRange_succ]
      exact next (b := 0) h
  · constructor <;> intro p <;> cases p <;>
      simp [tracks, lap, blocks, List.mem_flatMap, in_range]

theorem lap_length (m : Nat) : (lap m).length = 2 * (m+1) := by
  have len (vs : List (Fin (m+1))) : (blocks vs).length = 2 * vs.length := by
    induction vs with
    | nil => rfl
    | cons a vs ih =>
      change (rightOut a :: leftBack a :: blocks vs).length = _
      simp only [List.length_cons]
      omega
  simpa [lap] using len (List.finRange (m+1))

/-- Tracks 1, 2, 3, 4 in order. The next arrival is rightOut 0 again. -/
theorem four_ports :
    let xs : List (Port 1) := [rightOut 0, leftBack 0, rightOut 1, leftBack 1]
    Period (tracks 1) turn xs ∧ Once (tracks 1) xs :=
  works 1

end Paired
end SwitchTracks.Higher
