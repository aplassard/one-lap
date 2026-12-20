import Std

/-!
# A toy railway with fixed Y switches

A track connects two distinct ports. The switches at its ends may be the
same. Even parallel tracks have distinct endpoints, so the model never
conflates them. A state is the port through which the train has just arrived.

The physical assumption is explicit in `turn`. A train entering the stem
takes the selected arm. Either arm can merge into the stem without changing
the setting. The theorem `Circuit.blocked_arm_impossible` handles a rigid
switch that instead forbids entry through its unselected arm.
-/

namespace SwitchTracks

inductive Port (V : Type) where
  | stem (v : V)
  | selected (v : V)
  | other (v : V)
  deriving DecidableEq, Repr

open Port
variable {V : Type}

/-- An involution with no fixed point pairs up all the track ends. -/
structure Layout (V : Type) where
  mate : Port V → Port V
  back : ∀ p, mate (mate p) = p
  distinct : ∀ p, mate p ≠ p

/-- Which port the train leaves through, given its arrival port. -/
def turn : Port V → Port V
  | stem v => selected v
  | selected v | other v => stem v

/-- Turn locally, then traverse one track between switches. -/
def Layout.step (w : Layout V) (p : Port V) : Port V := w.mate (turn p)

/-- Follow the train without preselecting a route. Record each arrival. -/
def trace (w : Layout V) (p : Port V) : Nat → List (Port V)
  | 0 => []
  | n + 1 => p :: trace w (w.step p) n

/-- Move the first state to the end of the list. -/
def shift {α : Type} : List α → List α
  | [] => []
  | x :: xs => xs ++ [x]

/-- A single period, with the return to the first state implicit.
Distinct arrival ports do allow repeated switches and repeated tracks. -/
structure Circuit (w : Layout V) (xs : List (Port V)) : Prop where
  nonempty : xs ≠ []
  simple : xs.Nodup
  follows : xs.map w.step = shift xs

/-- Each undirected track is used if the train arrives at either end of it. -/
def Covers (w : Layout V) (xs : List (Port V)) : Prop :=
  ∀ p, p ∈ xs ∨ w.mate p ∈ xs

/-- A small list lemma. If two elements in a list have the same image
and the mapped list has no duplicates, the elements coincide. -/
private theorem unique_preimage {α β : Type} {f : α → β} {xs : List α}
    (h : (xs.map f).Nodup) {x y : α} (hx : x ∈ xs) (hy : y ∈ xs)
    (e : f x = f y) : x = y := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp hx with rfl | hxt <;>
      rcases List.mem_cons.mp hy with rfl | hyt
    · rfl
    · exact False.elim (h.1 (List.mem_map.mpr ⟨_, hyt, e.symm⟩))
    · exact False.elim (h.1 (List.mem_map.mpr ⟨_, hxt, e⟩))
    · exact ih h.2 hxt hyt

namespace Circuit
variable {w : Layout V} {xs : List (Port V)}

theorem step_perm (c : Circuit w xs) : (xs.map w.step).Perm xs := by
  rw [c.follows]
  cases xs with
  | nil => exact List.Perm.refl _
  | cons a tail => exact List.perm_append_comm (l₁ := tail) (l₂ := [a])

theorem next_mem (c : Circuit w xs) {p : Port V} (hp : p ∈ xs) :
    w.step p ∈ xs :=
  c.step_perm.mem_iff.mp (List.mem_map.mpr ⟨p, hp, rfl⟩)

/-- Arriving at the far end is equivalent to leaving through the near end. -/
theorem crossed (c : Circuit w xs) (p : Port V) :
    w.mate p ∈ xs ↔ ∃ q ∈ xs, turn q = p := by
  rw [← c.step_perm.mem_iff, List.mem_map]
  constructor
  · rintro ⟨q, hq, e⟩
    have h := congrArg w.mate e
    simp only [Layout.step, w.back] at h
    exact ⟨q, hq, h⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q, hq, rfl⟩

/-- The unselected arm is never an exit, so its track must be used inbound. -/
theorem other_mem (c : Circuit w xs) (h : Covers w xs) (v : V) :
    other v ∈ xs := by
  rcases h (other v) with hv | hv
  · exact hv
  · obtain ⟨q, _, e⟩ := (c.crossed _).mp hv
    cases q <;> contradiction

/-- A rigid switch that blocks even one such arrival defeats full coverage. -/
theorem blocked_arm_impossible (c : Circuit w xs) (v : V)
    (blocked : other v ∉ xs) : ¬ Covers w xs :=
  fun h => blocked (c.other_mem h v)

/-- Both arms have the same successor. A simple cycle cannot contain both. -/
theorem selected_absent (c : Circuit w xs) (h : Covers w xs) (v : V) :
    selected v ∉ xs := by
  intro hv
  have eq : selected v = other v :=
    unique_preimage (c.step_perm.symm.nodup c.simple) hv (c.other_mem h v) rfl
  contradiction

/-- The selected arm's track must therefore be used outbound from the stem. -/
theorem stem_mem (c : Circuit w xs) (h : Covers w xs) (v : V) :
    stem v ∈ xs := by
  have hv := (h (selected v)).resolve_left (c.selected_absent h v)
  obtain ⟨q, hq, e⟩ := (c.crossed _).mp hv
  cases q <;> simp [turn] at e
  subst_vars
  exact hq

/-- A local test for global coverage, valid for a single closed period. -/
theorem covers_iff (c : Circuit w xs) :
    Covers w xs ↔ ∀ v, stem v ∈ xs ∧ other v ∈ xs := by
  constructor
  · exact fun h v => ⟨c.stem_mem h v, c.other_mem h v⟩
  · intro h p
    cases p with
    | stem v => exact Or.inl (h v).1
    | other v => exact Or.inl (h v).2
    | selected v => exact Or.inr (c.next_mem (h v).1)

/-- No special starting point is needed. Every possible arrival, including
an arrival from the opposite direction, is on the circuit after one step. -/
theorem any_start (c : Circuit w xs) (h : Covers w xs) (p : Port V) :
    w.step p ∈ xs := by
  cases p with
  | stem v => exact c.next_mem (c.stem_mem h v)
  | other v => exact c.next_mem (c.other_mem h v)
  | selected v => exact c.next_mem (p := other v) (c.other_mem h v)

end Circuit

/-! ## Counting the states of a full circuit -/

/-- Equal membership gives equal lengths when neither list has duplicates. -/
private theorem length_by_membership {α : Type} {xs ys : List α}
    (hx : xs.Nodup) (hy : ys.Nodup) (same : ∀ p, p ∈ xs ↔ p ∈ ys) :
    xs.length = ys.length := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => exact False.elim (by simpa using (same y).mpr (by simp))
  | cons x xs ih =>
    obtain ⟨l, r, rfl⟩ := List.mem_iff_append.mp ((same x).mp (by simp))
    have perm : (l ++ x :: r).Perm (x :: (l ++ r)) := List.perm_middle
    rw [perm.length_eq, List.length_cons, List.length_cons]
    obtain ⟨ax, bx⟩ := List.nodup_cons.mp hx
    obtain ⟨ay, bys⟩ := List.nodup_cons.mp (perm.nodup hy)
    apply congrArg Nat.succ
    apply ih bx bys
    intro y
    by_cases h : y = x
    · subst y
      simp [ax, ay]
    · simpa only [List.mem_cons, h, false_or] using (same y).trans perm.mem_iff

namespace Circuit
variable {w : Layout V} {xs : List (Port V)}

/-- A full period contains exactly two arrivals at every switch.
The list vs enumerates the switches once each. -/
theorem length_eq_twice (c : Circuit w xs) (h : Covers w xs)
    (vs : List V) (unique : vs.Nodup) (all : ∀ v, v ∈ vs) :
    xs.length = 2 * vs.length := by
  let wanted := vs.map stem ++ vs.map other
  have nd : wanted.Nodup := by
    unfold wanted List.Nodup
    rw [List.pairwise_append, List.pairwise_map, List.pairwise_map]
    refine ⟨unique.imp (by simp), unique.imp (by simp), ?_⟩
    intro p hp q hq
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq
    exact fun e => by contradiction
  have eq : ∀ p, p ∈ xs ↔ p ∈ wanted := by
    intro p
    cases p <;> simp [wanted, List.mem_map, all, c.stem_mem h, c.other_mem h,
      c.selected_absent h]
  rw [length_by_membership c.simple nd eq]
  simp [wanted, Nat.two_mul]

private theorem unique_range (n : Nat) : (List.finRange n).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij e
  have eq := congrArg Fin.val e
  simp only [List.getElem_finRange] at eq
  exact (Nat.ne_of_lt hij) eq

private theorem full_range {n : Nat} (v : Fin n) : v ∈ List.finRange n := by
  apply List.mem_iff_getElem.mpr
  refine ⟨v.val, by simp, ?_⟩
  apply Fin.ext
  simp

/-- The numerical statement for any layout on the standard n-element type. -/
theorem length_eq_two_mul {n : Nat} {t : Layout (Fin n)} {ps : List (Port (Fin n))}
    (c : Circuit t ps) (h : Covers t ps) : ps.length = 2 * n := by
  simpa using c.length_eq_twice h (List.finRange n) (unique_range n) full_range

end Circuit

/-! ## Necessary wiring rules -/

namespace Circuit
variable {w : Layout V} {xs : List (Port V)}

/-- A track is used in both directions exactly when its near end is a stem. -/
theorem bidirectional_iff (c : Circuit w xs) (h : Covers w xs) (p : Port V) :
    (p ∈ xs ∧ w.mate p ∈ xs) ↔ ∃ v, p = stem v := by
  constructor
  · rintro ⟨hp, hq⟩
    cases p with
    | stem v => exact ⟨v, rfl⟩
    | selected v => exact False.elim (c.selected_absent h v hp)
    | other v =>
      obtain ⟨q, _, e⟩ := (c.crossed _).mp hq
      cases q <;> contradiction
  · rintro ⟨v, rfl⟩
    exact ⟨c.stem_mem h v, c.next_mem (p := other v) (c.other_mem h v)⟩

/-- A common end must connect directly to another common end. -/
theorem stem_to_stem (c : Circuit w xs) (h : Covers w xs) (v : V) :
    ∃ u, w.mate (stem v) = stem u := by
  obtain ⟨hp, hq⟩ := (c.bidirectional_iff h (stem v)).mpr ⟨v, rfl⟩
  exact (c.bidirectional_iff h _).mp ⟨hq, by rwa [w.back]⟩

/-- The selected arm of each switch must feed an unselected arm. -/
theorem selected_to_other (c : Circuit w xs) (h : Covers w xs) (v : V) :
    ∃ u, w.mate (selected v) = other u := by
  have hv : w.mate (selected v) ∈ xs := c.next_mem (c.stem_mem h v)
  cases e : w.mate (selected v) with
  | other u => exact ⟨u, rfl⟩
  | selected u => exact False.elim (c.selected_absent h u (e ▸ hv))
  | stem u =>
    obtain ⟨z, hz⟩ := c.stem_to_stem h u
    rw [← e, w.back] at hz
    contradiction

end Circuit

/-- The switch at which a port lives. -/
def Port.vertex : Port V → V
  | stem v | selected v | other v => v

/-- If a nonempty list equals its own one-place shift, its entries agree. -/
private theorem constant_of_shift {α : Type} {a b : α} {ys : List α}
    (h : a :: ys = ys ++ [b]) : ∀ z ∈ a :: ys, z = a := by
  induction ys generalizing a with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨rfl, tail⟩ := List.cons.inj h
    intro z hz
    rcases List.mem_cons.mp hz with hz | hz
    · exact hz
    · exact ih tail z hz

/-- An invariant under every step is constant along one circuit. -/
theorem Circuit.invariant {w : Layout V} {xs : List (Port V)}
    (c : Circuit w xs) {α : Type} (f : Port V → α)
    (preserved : ∀ p ∈ xs, f (w.step p) = f p) :
    ∀ p ∈ xs, ∀ q ∈ xs, f p = f q := by
  have mapped : xs.map f = (shift xs).map f := by
    rw [← c.follows, List.map_map]
    exact List.map_congr_left fun p hp => (preserved p hp).symm
  cases xs with
  | nil => simp
  | cons a xs =>
    simp only [shift, List.map_append, List.map_cons, List.map_nil] at mapped
    have fixed : ∀ p ∈ a :: xs, f p = f a := by
      intro p hp
      apply constant_of_shift mapped
      exact List.mem_map.mpr ⟨p, hp, rfl⟩
    exact fun p hp q hq => (fixed p hp).trans (fixed q hq).symm

/-- If every track runs between two color classes, a full circuit is
impossible. This includes two switches with three tracks between them.
The invariant is the color of the switch, inverted on non-stem arrivals. -/
theorem Circuit.no_bipartite {w : Layout V} {xs : List (Port V)}
    (c : Circuit w xs) (color : V → Bool)
    (crosses : ∀ p, color (w.mate p).vertex = !(color p.vertex)) :
    ¬ Covers w xs := by
  intro h
  let tag : Port V → Bool
    | stem v => color v
    | selected v | other v => !(color v)
  have preserved : ∀ p ∈ xs, tag (w.step p) = tag p := by
    intro p hp
    cases p with
    | selected v => exact False.elim (c.selected_absent h v hp)
    | stem v =>
      obtain ⟨u, e⟩ := c.selected_to_other h v
      have hc := crosses (selected v)
      rw [e] at hc
      simp only [Port.vertex] at hc
      simp [Layout.step, turn, tag, e, hc]
    | other v =>
      obtain ⟨u, e⟩ := c.stem_to_stem h v
      have hc := crosses (stem v)
      rw [e] at hc
      simpa only [Layout.step, turn, e, tag, Port.vertex] using hc
  have impossible (v : V) : False := by
    have e := c.invariant tag preserved _ (c.other_mem h v) _ (c.stem_mem h v)
    exact (Bool.not_eq_self (color v)).mp e
  cases xs with
  | nil => exact c.nonempty rfl
  | cons a _ => exact impossible a.vertex


/-! ## Two verified four-switch layouts

The lists describe arrival ports, never just vertex names. The first
entry is the arrival at A. The last traversal returns to that exact port.
Each `by decide` below is reduced by Lean's kernel.
-/

namespace Four

inductive Junction where
  | A | B | C | D
  deriving DecidableEq, Repr

open Junction

/-- The two end loops, two parallel center paths, and two short links. -/
def threeLoops : Layout Junction where
  mate
    | stem A => stem B
    | stem B => stem A
    | stem C => stem D
    | stem D => stem C
    | selected A => other A
    | other A => selected A
    | selected B => other C
    | other C => selected B
    | selected C => other B
    | other B => selected C
    | selected D => other D
    | other D => selected D
  back := by intro p; cases p with | _ v => cases v <;> rfl
  distinct := by intro p; cases p with | _ v => cases v <;> decide

def threeLoopsLap : List (Port Junction) :=
  [other A, stem B, other C, stem D, other D, stem C, other B, stem A]

theorem threeLoops_ok :
    Circuit threeLoops threeLoopsLap ∧ Covers threeLoops threeLoopsLap := by
  constructor
  · constructor <;> decide
  · intro p
    cases p with | _ v => cases v <;> decide

/-- K₄. All four switches have different neighbors on each port. -/
def tetrahedron : Layout Junction where
  mate
    | stem A => stem C
    | stem C => stem A
    | stem B => stem D
    | stem D => stem B
    | selected A => other B
    | other B => selected A
    | selected B => other C
    | other C => selected B
    | selected C => other D
    | other D => selected C
    | selected D => other A
    | other A => selected D
  back := by intro p; cases p with | _ v => cases v <;> rfl
  distinct := by intro p; cases p with | _ v => cases v <;> decide

def tetrahedronLap : List (Port Junction) :=
  [other A, stem C, other D, stem B, other C, stem A, other B, stem D]

theorem tetrahedron_ok :
    Circuit tetrahedron tetrahedronLap ∧ Covers tetrahedron tetrahedronLap := by
  constructor
  · constructor <;> decide
  · intro p
    cases p with | _ v => cases v <;> decide

/-- Regardless of wiring, the least period of a full circuit here is eight. -/
theorem four_switch_period {w : Layout Junction} {xs : List (Port Junction)}
    (c : Circuit w xs) (h : Covers w xs) : xs.length = 8 :=
  c.length_eq_twice h [A, B, C, D] (by decide) (by intro v; cases v <;> decide)

/-- Step nine repeats the initial arrival, including its direction. -/
theorem both_traces :
    trace threeLoops (other A) 9 = threeLoopsLap ++ [other A] ∧
    trace tetrahedron (other A) 9 = tetrahedronLap ++ [other A] := by
  decide

end Four

/-! ## Direct construction for every positive even number of switches

Number the switches 0 through n−1. Let R(i) = n−1−i and S(i) = i+1 mod n.
Pair stem i with stem R(i). Pair selected i with other S(R(i)).
Then two steps take other i to stem R(i) to other S(i), so the orbit
enumerates the switches in order. No search through pairings is needed.
-/

namespace Family

/-- Parameter k gives 2k + 2 switches. -/
abbrev Station (k : Nat) := Fin (2 * k + 1 + 1)

variable {m k : Nat}

def mirror (i : Fin (m+1)) : Fin (m+1) := ⟨m - i.val, by omega⟩

def advance (i : Fin (m+1)) : Fin (m+1) :=
  ⟨if i.val = m then 0 else i.val + 1, by split <;> omega⟩

def retreat (i : Fin (m+1)) : Fin (m+1) :=
  ⟨if i.val = 0 then m else i.val - 1, by split <;> omega⟩

@[simp] theorem mirror_twice (i : Fin (m+1)) : mirror (mirror i) = i := by
  apply Fin.ext
  simp only [mirror]
  omega

@[simp] theorem advance_retreat (i : Fin (m+1)) : advance (retreat i) = i := by
  apply Fin.ext
  simp only [advance, retreat]
  split <;> split <;> omega

@[simp] theorem retreat_advance (i : Fin (m+1)) : retreat (advance i) = i := by
  apply Fin.ext
  simp only [advance, retreat]
  split <;> split <;> omega

theorem mirror_ne (i : Station k) : mirror i ≠ i := by
  intro e
  have eq := congrArg Fin.val e
  simp only [mirror] at eq
  omega

def pair : Port (Station k) → Port (Station k)
  | stem i => stem (mirror i)
  | selected i => other (advance (mirror i))
  | other i => selected (mirror (retreat i))

def railway (k : Nat) : Layout (Station k) where
  mate := pair
  back := by intro p; cases p <;> simp [pair]
  distinct := by intro p; cases p <;> simp [pair, mirror_ne]

theorem two_steps (i : Station k) :
    (railway k).step ((railway k).step (other i)) = other (advance i) := by
  simp [railway, Layout.step, turn, pair]

private theorem order (m : Nat) :
    (List.finRange (m + 1)).map advance = shift (List.finRange (m + 1)) := by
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
    List.map_nil, shift]

private def blocks (vs : List (Fin (m+1))) : List (Port (Fin (m+1))) :=
  vs.flatMap fun i => [other i, stem (mirror i)]

private theorem blocks_unique {vs : List (Fin (m+1))} (h : vs.Nodup) :
    (blocks vs).Nodup := by
  induction vs with
  | nil => exact List.nodup_nil
  | cons i vs ih =>
    obtain ⟨fresh, nd⟩ := List.nodup_cons.mp h
    change (other i :: stem (mirror i) :: blocks vs).Nodup
    rw [List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ?_, ih nd⟩
    · simp [blocks, List.mem_flatMap, fresh]
    · intro hm
      obtain ⟨j, hj, hjm⟩ := List.mem_flatMap.mp hm
      have eq : mirror i = mirror j := by simpa using hjm
      have e : i = j := by simpa using congrArg mirror eq
      exact fresh (e ▸ hj)

private theorem steps {a b : Station k} {vs : List (Station k)}
    (h : (a :: vs).map advance = vs ++ [b]) :
    (blocks (a :: vs)).map (railway k).step =
      stem (mirror a) :: (blocks vs ++ [other b]) := by
  induction vs generalizing a with
  | nil =>
    have eq : advance a = b := by simpa using h
    simp [blocks, Layout.step, railway, pair, turn, eq]
  | cons i vs ih =>
    obtain ⟨e, tail⟩ := List.cons.inj h
    change (other a :: stem (mirror a) :: blocks (i :: vs)).map _ = _
    rw [List.map_cons, List.map_cons, ih tail]
    simp [blocks, Layout.step, railway, pair, turn, e]

/-- One full period in the constructed railway. -/
def circuit (k : Nat) : List (Port (Station k)) :=
  blocks (List.finRange (2 * k + 1 + 1))

/-- A covering circuit for every size 2k + 2. -/
theorem works (k : Nat) :
    Circuit (railway k) (circuit k) ∧ Covers (railway k) (circuit k) := by
  have c : Circuit (railway k) (circuit k) := by
    constructor
    · simp [circuit, List.finRange_succ, blocks]
    · exact blocks_unique (Circuit.unique_range _)
    · have h := order (2*k + 1)
      rw [List.finRange_succ, shift] at h
      unfold circuit
      rw [List.finRange_succ]
      exact steps (k := k) (b := 0) h
  refine ⟨c, c.covers_iff.mpr ?_⟩
  intro v
  constructor
  · exact List.mem_flatMap.mpr ⟨mirror v, Circuit.full_range _, by simp⟩
  · exact List.mem_flatMap.mpr ⟨v, Circuit.full_range _, by simp⟩

end Family
/-! ## Existence exactly for positive even sizes -/

/-- A finite list closed under the pairing can be emptied two ends at a time. -/
private theorem paired_even (w : Layout V) (ps : List (Port V)) (nd : ps.Nodup)
    (closed : ∀ p ∈ ps, w.mate p ∈ ps) : ps.length % 2 = 0 := by
  match ps with
  | [] => rfl
  | p :: rest =>
    have mp : w.mate p ∈ rest :=
      (List.mem_cons.mp (closed p (by simp))).resolve_left (w.distinct p)
    obtain ⟨l, r, e⟩ := List.mem_iff_append.mp mp
    have perm : rest.Perm (w.mate p :: (l ++ r)) := e ▸ List.perm_middle
    obtain ⟨hp, hrs⟩ := List.nodup_cons.mp nd
    obtain ⟨hm, hnd⟩ := List.nodup_cons.mp (perm.nodup hrs)
    have small : ∀ q ∈ l ++ r, w.mate q ∈ l ++ r := by
      intro q hq
      have qr := perm.mem_iff.mpr (List.mem_cons_of_mem _ hq)
      have mq := closed q (List.mem_cons_of_mem _ qr)
      rcases List.mem_cons.mp mq with a | a
      · have h := congrArg w.mate a
        rw [w.back] at h
        exact False.elim (hm (h ▸ hq))
      · rcases List.mem_cons.mp (perm.mem_iff.mp a) with b | b
        · have h := congrArg w.mate b
          rw [w.back, w.back] at h
          exact False.elim (hp (h ▸ qr))
        · exact b
    have len : rest.length = (l ++ r).length + 1 := perm.length_eq
    have recEq := paired_even w (l ++ r) hnd small
    rw [List.length_cons]
    omega
termination_by ps.length
decreasing_by simp only [List.length_cons]; omega

/-- Every finite fully wired layout needs an even number of switches,
whether or not the train covers every track. -/
theorem Layout.even {n : Nat} (w : Layout (Fin n)) : n % 2 = 0 := by
  let vs := List.finRange n
  let ports := vs.map stem ++ vs.map selected ++ vs.map other
  have u : vs.Nodup := Circuit.unique_range _
  have all (v : Fin n) : v ∈ vs := Circuit.full_range v
  have nd : ports.Nodup := by
    simp [ports, List.Nodup, List.pairwise_append, List.pairwise_map,
      List.mem_map, all]
    refine ⟨u, ?_⟩
    rintro a b (⟨_, rfl⟩ | ⟨_, rfl⟩) <;> simp
  have even := paired_even w ports nd (by
    intro p _
    cases w.mate p <;> simp [ports, List.mem_map, all])
  simp only [ports, vs, List.length_append, List.length_map, List.length_finRange] at even
  omega

/-- Classification by switch count. Tracks may be parallel or join two
ports of the same switch. The circuit must be nonempty. -/
theorem exists_iff (n : Nat) :
    (∃ (w : Layout (Fin n)) (xs : List (Port (Fin n))), Circuit w xs ∧ Covers w xs)
      ↔ 0 < n ∧ n % 2 = 0 := by
  constructor
  · rintro ⟨w, xs, c, _⟩
    refine ⟨?_, w.even⟩
    cases xs with
    | nil => exact False.elim (c.nonempty rfl)
    | cons p _ => exact Nat.zero_lt_of_lt p.vertex.isLt
  · rintro ⟨pos, even⟩
    have e : n = 2 * (n / 2 - 1) + 1 + 1 := by omega
    rw [e]
    exact ⟨_, _, Family.works (n / 2 - 1)⟩

end SwitchTracks
