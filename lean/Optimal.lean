import Criterion

/-!
# The optimal length of a freely wired period
An internal matching consists of arrows selected from the routing table.
Each edge is represented by its tail. Either direction of a two-cycle works.
All cardinalities are lengths of lists without duplicates.
-/
namespace SwitchTracks.Higher.Criterion
variable {P : Type} {f : P → P} {ps xs : List P}

def feet (f : P → P) : List P → List P
  | [] => []
  | a :: s => a :: f a :: feet f s

def Matching (f : P → P) (s : List P) := (feet f s).Nodup

def Maximum (f : P → P) (s : List P) :=
  Matching f s ∧ ∀ t, Matching f t → t.length ≤ s.length

private theorem foot {p : P} :
    p ∈ feet f xs ↔ ∃ a ∈ xs, p = a ∨ p = f a := by
  induction xs with
  | nil => simp [feet]
  | cons a s ih =>
    simp only [feet, List.mem_cons, ih]
    constructor
    · rintro (h|h|⟨b,h,e⟩)
      · exact ⟨a,Or.inl rfl,Or.inl h⟩
      · exact ⟨a,Or.inl rfl,Or.inr h⟩
      · exact ⟨b,Or.inr h,e⟩
    · rintro ⟨b,rfl|h,e⟩
      · exact e.imp_right Or.inl
      · exact Or.inr (Or.inr ⟨b,h,e⟩)

private theorem split {as bs : List P} (na : as.Nodup) (nb : bs.Nodup)
    (sub : as ⊆ bs) : ∃ u, bs.Perm (as ++ u) := by
  classical
  induction as generalizing bs with
  | nil => exact ⟨bs, List.Perm.refl _⟩
  | cons a s ih =>
    have e := List.perm_cons_erase (sub (List.mem_cons_self ..))
    obtain ⟨no,ds⟩ := List.nodup_cons.mp na
    obtain ⟨u,g⟩ := ih ds (List.nodup_cons.mp (e.nodup nb)).2 (by
      intro p hp
      exact nb.mem_erase_iff.mpr ⟨by rintro rfl; exact no hp,sub (List.mem_cons_of_mem _ hp)⟩)
    exact ⟨u,e.trans (g.cons a)⟩

theorem maximum_exists (f : P → P) (nd : ps.Nodup) (all : ∀ p, p ∈ ps) :
    ∃ s, Maximum f s := by
  have bounded (k : Nat) (bound : ∀ t, Matching f t → t.length ≤ k) :
      ∃ s, Maximum f s := by
    induction k with
    | zero => exact ⟨[],List.nodup_nil,bound⟩
    | succ k ih =>
      by_cases ex : ∃ t, Matching f t ∧ t.length = k+1
      · obtain ⟨t,d,h⟩ := ex
        exact ⟨t,d,fun a e => by rw [h]; exact bound a e⟩
      · exact ih fun t d => by
          have := bound t d
          have : t.length ≠ k+1 := fun eq => ex ⟨t,d,eq⟩
          omega
  apply bounded ps.length
  intro t d
  obtain ⟨u,h⟩ := split d nd (fun {_} _ => all _)
  have len : (feet f t).length = 2*t.length := by
    clear h d
    induction t <;> simp [feet, *] <;> omega
  have := h.length_eq
  rw [List.length_append] at this
  omega

private theorem bring {a : P} (h : a ∈ xs) :
    ∃ t, (feet f xs).Perm (a :: f a :: feet f t) ∧ xs.length = t.length+1 := by
  induction xs with
  | nil => contradiction
  | cons b s ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨s,List.Perm.refl _,rfl⟩
    obtain ⟨t,e,l⟩ := ih h
    refine ⟨b::t, ((e.cons (f b)).cons b).trans ?_, by simp [l]⟩
    exact (List.perm_middle (l₁ := [b,f b])).trans
      ((List.perm_middle (l₁ := [b,f b])).cons a)

/-- Exchange a single edge to include a missing entry-only port.
No previously matched entry-only port can be lost. -/
private theorem reserve {p : P} (src : EntryOnly f p) (sep : Separated f)
    (mx : Maximum f xs) :
    ∃ t, Maximum f t ∧ p ∈ feet f t ∧
      ∀ q, EntryOnly f q → q ∈ feet f xs → q ∈ feet f t := by
  by_cases h : p ∈ feet f xs
  · exact ⟨xs,mx,h,fun _ _ a => a⟩
  have hit : f p ∈ feet f xs := by
    apply Classical.byContradiction
    intro miss
    have d : Matching f (p :: xs) := by
      simp only [Matching, feet, List.nodup_cons, List.mem_cons, not_or]
      exact ⟨⟨(src p).symm,h⟩,miss,mx.1⟩
    have := mx.2 _ d
    simp at this; omega
  obtain ⟨a,ha,e⟩ := foot.mp hit
  obtain ⟨t,perm,len⟩ := bring (f := f) ha
  have d := perm.nodup mx.1
  have hp : p ∉ a :: f a :: feet f t := fun z => h (perm.mem_iff.mpr z)
  simp only [List.nodup_cons, List.mem_cons, not_or] at d hp
  have fresh : f p ∉ feet f t := by
    rcases e with e|e
    · rw [e]; exact d.1.2
    · rw [e]; exact d.2.1
  have da : ¬EntryOnly f a := by
    intro sa
    rcases e with e|e
    · exact sa p e
    · exact hp.1 (sep p a src sa e)
  refine ⟨p::t,⟨?_,fun s hs => by rw [List.length_cons, ← len]; exact mx.2 s hs⟩,
    List.mem_cons_self .., ?_⟩
  · simp only [Matching,feet,List.nodup_cons,List.mem_cons,not_or]
    exact ⟨⟨(src p).symm,hp.2.2⟩,fresh,d.2.2⟩
  · intro q sq hq
    have z := perm.mem_iff.mp hq
    simp only [List.mem_cons] at z
    rcases z with rfl|rfl|z
    · exact False.elim (da sq)
    · exact False.elim (sq a rfl)
    · simp [feet,z]

private theorem reserve_all (ps : List P) (sep : Separated f) (mx : Maximum f xs) :
    ∃ t, Maximum f t ∧ ∀ p ∈ ps, EntryOnly f p → p ∈ feet f t := by
  induction ps with
  | nil => exact ⟨xs,mx,by simp⟩
  | cons a s ih =>
    obtain ⟨t,m,h⟩ := ih
    by_cases src : EntryOnly f a
    · obtain ⟨u,b,c,d⟩ := reserve src sep m
      refine ⟨u,b,?_⟩
      intro p hp e
      rcases List.mem_cons.mp hp with rfl|hp
      · exact c
      · exact d p e (h p hp e)
    · refine ⟨t,m,?_⟩
      intro p hp e
      rcases List.mem_cons.mp hp with rfl|hp
      · contradiction
      · exact h p hp e


/-- Each uncovered vertex is the third port of a directed triple with
one of the matched edges. -/
private theorem triples (mx : Maximum f xs) (move : ∀ p, f p ≠ p)
    (inc : ∀ p, EntryOnly f p → p ∈ feet f xs) {q : P} (h : q ∉ feet f xs) :
    ∃ a ∈ xs, f (f a) = q := by
  obtain ⟨b,hb⟩ : ∃ b, f b = q := by
    apply Classical.byContradiction
    exact fun no => h (inc q (fun b e => no ⟨b,e⟩))
  have hit : b ∈ feet f xs := by
    apply Classical.byContradiction
    intro miss
    have d : Matching f (b :: xs) := by
      simp only [Matching,feet,List.nodup_cons,List.mem_cons,not_or]
      exact ⟨⟨(move b).symm,miss⟩,hb.symm ▸ h,mx.1⟩
    have := mx.2 _ d
    simp at this; omega
  obtain ⟨a,ha,rfl|e⟩ := foot.mp hit
  · exact False.elim (h (foot.mpr ⟨_,ha,Or.inr hb.symm⟩))
  · exact ⟨a,ha,by rwa [← e]⟩

private theorem packArrows {u : List P} (du : u.Nodup)
    (ex : ∀ q ∈ u, ∃ a ∈ xs, f (f a) = q) :
    Packed f (feet f xs ++ u) xs.length := by
  classical
  induction xs generalizing u with
  | nil =>
    cases u with
    | nil => exact Or.inl ⟨rfl, none, fun _ => ⟨[],[],List.Perm.refl _,rfl,by simp [feet]⟩⟩
    | cons q t => simpa using ex q (List.mem_cons_self ..)
  | cons a t ih =>
    by_cases h : f (f a) ∈ u
    · have r := List.perm_cons_erase h
      have e := (r.append_left (feet f t)).trans List.perm_middle
      apply extend_three a ((e.cons _).cons _)
      apply ih (List.nodup_cons.mp (r.nodup du)).2
      intro q hq
      obtain ⟨ne,hq⟩ := du.mem_erase_iff.mp hq
      obtain ⟨b,hb,hb'⟩ := ex q hq
      rcases List.mem_cons.mp hb with rfl|hb
      · exact False.elim (ne hb'.symm)
      · exact ⟨b,hb,hb'⟩
    · apply extend_two a (List.Perm.refl _)
      apply ih du
      intro q hq
      obtain ⟨b,hb,hb'⟩ := ex q hq
      rcases List.mem_cons.mp hb with rfl|hb
      · exact False.elim (h (hb'.symm ▸ hq))
      · exact ⟨b,hb,hb'⟩

private theorem tailInfo {as us : List P} (d : (as ++ us).Nodup) :
    us.Nodup ∧ ∀ q ∈ us, q ∉ as := by
  induction as with
  | nil => exact ⟨d, by simp⟩
  | cons a s ih =>
    obtain ⟨na,r⟩ := List.nodup_cons.mp d
    obtain ⟨du,fresh⟩ := ih r
    refine ⟨du,?_⟩
    intro q hq e
    rcases List.mem_cons.mp e with rfl|e
    · exact na (List.mem_append.mpr (Or.inr hq))
    · exact fresh q hq e

/-- The matching bound is attained, with the wiring and the lap
quantified together. This is the constructive direction of the theorem. -/
theorem attain (nd : ps.Nodup) (all : ∀ p, p ∈ ps) (pos : ps ≠ [])
    (even : ps.length % 2 = 0) (move : ∀ p, f p ≠ p) (sep : Separated f)
    (mx : Maximum f xs) :
    ∃ w lap, Period w f lap ∧ Covers w lap ∧ lap.length + xs.length = ps.length := by
  obtain ⟨s,m,h⟩ := reserve_all ps sep mx
  have eq : s.length = xs.length := Nat.le_antisymm (mx.2 _ m.1) (m.2 _ mx.1)
  obtain ⟨u,r⟩ := split m.1 nd (fun {_} _ => all _)
  have d := r.nodup nd
  obtain ⟨du,dis⟩ := tailInfo d
  have ex := fun q hq => triples m move (fun p => h p (all p)) (dis q hq)
  rcases packArrows du ex with ready|⟨_,_,_,p,rd,_⟩
  · obtain ⟨w,l,c,g,len⟩ := close d (fun q => r.subset (all q)) (ps.head pos) ready
    exact ⟨w,l,c,g,by rw [← eq, len, r.length_eq]⟩
  · have len := (r.trans p).length_eq
    have ev := rd.1
    simp only [List.length_cons] at len
    omega


-- Ports missing from the arrival list are distinct heads of disjoint
-- arrows whose tails are arrivals. No matching theorem is required.
private theorem collect {u : List P} (du : u.Nodup) (dis : ∀ p ∈ u, p ∉ xs)
    (hit : ∀ p ∈ u, ∃ q ∈ xs, f q = p) :
    ∃ s, Matching f s ∧ s ⊆ xs ∧ s.map f = u := by
  induction u with
  | nil => exact ⟨[],List.nodup_nil,by simp⟩
  | cons p u ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp du
    obtain ⟨q,hq,e⟩ := hit p (List.mem_cons_self ..)
    obtain ⟨s,d,sub,heads⟩ := ih rest (fun x h => dis x (List.mem_cons_of_mem _ h))
      (fun x h => hit x (List.mem_cons_of_mem _ h))
    have no := dis p (List.mem_cons_self ..)
    have qn : q ∉ feet f s := by
      intro h
      obtain ⟨a,ha,rfl|eq⟩ := foot.mp h
      · exact fresh (heads ▸ List.mem_map.mpr ⟨_,ha,e⟩)
      · have mem : q ∈ u := by rw [← heads]; exact List.mem_map.mpr ⟨a,ha,eq.symm⟩
        exact dis q (List.mem_cons_of_mem _ mem) hq
    have pn : p ∉ feet f s := by
      intro h
      obtain ⟨a,ha,rfl|eq⟩ := foot.mp h
      · exact no (sub ha)
      · apply fresh
        rw [← heads]
        exact List.mem_map.mpr ⟨a,ha,eq.symm⟩
    refine ⟨q::s, ?_, ?_, by simp [e,heads]⟩
    · simp only [Matching,feet,List.nodup_cons,List.mem_cons,not_or,e]
      exact ⟨⟨fun eq => no (eq ▸ hq),qn⟩,pn,d⟩
    · intro x h
      rcases List.mem_cons.mp h with rfl|h
      · exact hq
      · exact sub h

/-- Every covering period gives a lower bound, even with U-turns. -/
theorem lower_bound (nd : ps.Nodup) (all : ∀ p, p ∈ ps) (mx : Maximum f xs)
    {w : Wiring P} {lap : List P} (c : Period w f lap) (g : Covers w lap) :
    ps.length ≤ lap.length + xs.length := by
  obtain ⟨u,r⟩ := split c.simple nd (fun {_} _ => all _)
  obtain ⟨du,dis⟩ := tailInfo (r.nodup nd)
  have hit (p : P) (h : p ∈ u) : ∃ q ∈ lap, f q = p := by
    obtain ⟨q,hq,e⟩ := List.mem_map.mp (c.perm.mem_iff.mpr ((g p).resolve_left (dis p h)))
    have eq := congrArg w.mate e
    simp only [step,w.back] at eq
    exact ⟨q,hq,eq⟩
  obtain ⟨s,d,_,e⟩ := collect du dis hit
  rw [r.length_eq,List.length_append,← e,List.length_map]
  exact Nat.add_le_add_left (mx.2 _ d) _

/-- An optimal pair of witnesses for a feasible no-U-turn instance.
The minimum lap length plus the maximum matching size is the port count. -/
theorem shortest_lap (nd : ps.Nodup) (all : ∀ p, p ∈ ps)
    (move : ∀ p, f p ≠ p) (sol : Solvable f) :
    ∃ s w lap, Maximum f s ∧ Period w f lap ∧ Covers w lap ∧
      lap.length + s.length = ps.length ∧
      ∀ (v : Wiring P) (ys : List P), Period v f ys → Covers v ys → lap.length ≤ ys.length := by
  obtain ⟨pos,even,sep⟩ := (exists_iff _ nd all move).mp sol
  obtain ⟨s,m⟩ := maximum_exists f nd all
  obtain ⟨w,l,c,g,len⟩ := attain nd all pos even move sep m
  refine ⟨s,w,l,m,c,g,len,?_⟩
  intro v ys cy gy
  have := lower_bound nd all m cy gy
  omega

end SwitchTracks.Higher.Criterion
