import HigherSwitches

/-!
# The free-wiring problem for deterministic switches

The main theorem, `exists_iff`, applies to ANY finite positive set of ports
and ANY deterministic rule without U-turns. Routing stays local in the
application, but the proof does not need a prescribed grouping of ports.

Choose one incoming arrow for every available exit, prioritizing ports that
are never exits. Partition these arrows into disjoint directed pairs and
triples covering all ports. Splice the pairs and paired triples into one lap.
-/

namespace SwitchTracks.Higher.Criterion

variable {P : Type} {f : P → P}

/-- Two ports through which the train can only enter may not share an exit. -/
def Separated (f : P → P) : Prop :=
  ∀ x y, EntryOnly f x → EntryOnly f y → f x = f y → x = y

def Solvable (f : P → P) : Prop :=
  ∃ (w : Wiring P) (xs : List P), Period w f xs ∧ Covers w xs

theorem necessary (h : Solvable f) : Separated f := by
  obtain ⟨_, _, c, cov⟩ := h
  intro p q hp hq e
  apply Classical.byContradiction
  intro ne
  exact c.merge_obstruction ne hp hq e cov

/-! ## Open chains

A chain has an as-yet unconnected start. Its final exit can be wired to
any destination z. The extra endpoint z cancels when we close the chain.
-/
private def ends : List (P × P) → List P
  | [] => []
  | (a,b) :: es => a :: b :: ends es

private def Fits (m : P → P) (es : List (P × P)) : Prop :=
  ∀ a b, (a,b) ∈ es → m a = b ∧ m b = a

private theorem fits_cons {m : P → P} {a b : P} {es : List (P × P)} :
    Fits m ((a,b)::es) ↔ (m a = b ∧ m b = a) ∧ Fits m es := by
  constructor
  · exact fun h => ⟨h _ _ (by simp), fun x y e => h x y (by simp [e])⟩
  · rintro ⟨h,r⟩ x y e
    rcases List.mem_cons.mp e with eq | t
    · cases eq
      exact h
    · exact r _ _ t

def Ready (f : P → P) (ps : List P) (k : Nat) : Prop :=
  ps.length % 2 = 0 ∧
  ∃ start : Option P, ∀ z : P, ∃ (xs : List P) (es : List (P × P)),
    (start.getD z :: ends es).Perm (z :: ps) ∧
    xs.length + k = ps.length ∧ xs ⊆ ps ∧ (ps.Nodup → xs.Nodup) ∧
    (∀ p ∈ ps, p ∈ xs ∨ p ∈ xs.map f) ∧
    (∀ m : P → P, Fits m es →
      start.getD z :: xs.map (m ∘ f) = xs ++ [z])

private theorem empty_ready : Ready f [] 0 := by
  refine ⟨rfl, none, fun z => ⟨[], [], List.Perm.refl _, rfl, ?_, ?_, ?_, ?_⟩⟩
  all_goals simp

private theorem perm_ready {k : Nat} {ps qs : List P} (h : ps.Perm qs) (r : Ready f qs k) :
    Ready f ps k := by
  obtain ⟨ev, s, r⟩ := r
  refine ⟨by rwa [h.length_eq], s, ?_⟩
  intro z
  obtain ⟨xs, es, e, len, sub, nd, cov, chain⟩ := r z
  exact ⟨xs, es, e.trans (h.symm.cons _), len.trans h.length_eq.symm, fun _ hp => h.symm.subset (sub hp),
    fun d => nd (h.nodup d), fun p hp => cov p (h.subset hp), chain⟩

private theorem add_pair {k : Nat} (a : P) {ps : List P} (r : Ready f ps k) :
    Ready f (a :: f a :: ps) (k+1) := by
  obtain ⟨ev, s, r⟩ := r
  refine ⟨by simp only [List.length_cons]; omega, some a, ?_⟩
  intro z
  obtain ⟨xs, es, e, len, sub, nd, cov, chain⟩ := r z
  refine ⟨a::xs, (f a, s.getD z)::es, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((e.cons (f a)).cons a).trans
      (List.perm_middle (l₁ := [a, f a]) (l₂ := ps))
  · simp only [List.length_cons]; omega
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | h
    · simp
    · simp [sub h]
  · simp only [List.nodup_cons]
    exact fun h => ⟨fun t => h.1 (by simp [sub t]), nd h.2.2⟩
  · intro p hp
    simp only [List.mem_cons, List.map_cons] at hp ⊢
    rcases hp with rfl | rfl | h
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr (Or.inl rfl)
    · exact (cov p h).imp Or.inr Or.inr
  · intro m fit
    obtain ⟨⟨e₁,_⟩, rest⟩ := fits_cons.mp fit
    simp only [Option.getD, List.map_cons, Function.comp_apply, e₁, List.cons_append]
    exact congrArg (List.cons a) (chain m rest)

/-- Two triples x → a → b and y → c → d contribute the arrival word
x,c,y,a. The middle ports a,c are paired, then d connects to y and b
connects to the following chain. -/
private theorem add_triples {k : Nat} (x y : P) {ps : List P} (r : Ready f ps k) :
    Ready f (x :: f x :: f (f x) :: y :: f y :: f (f y) :: ps) (k+2) := by
  obtain ⟨ev, s, r⟩ := r
  refine ⟨by simp only [List.length_cons]; omega, some x, ?_⟩
  intro z
  obtain ⟨xs, es, e, len, sub, nd, cov, chain⟩ := r z
  let a := f x
  let b := f a
  let c := f y
  let d := f c
  refine ⟨x :: c :: y :: a :: xs, (a,c)::(d,y)::(b,s.getD z)::es, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have swap₄ : (c :: d :: y :: b :: z :: ps).Perm (b :: y :: c :: d :: z :: ps) :=
      (List.perm_middle (l₁ := [c,d,y])).trans
        ((List.perm_middle (l₁ := [c,d])).cons b)
    exact (((((((e.cons b).cons y).cons d).cons c).cons a).cons x).trans
      ((swap₄.cons a).cons x)).trans (List.perm_middle (l₁ := [x,a,b,y,c,d]))
  · simp only [List.length_cons]; omega
  · intro p hp
    simp only [List.mem_cons, a, c] at hp ⊢
    rcases hp with rfl | rfl | rfl | rfl | hp
    · simp
    · simp
    · simp
    · simp
    · simp [sub hp]
  · intro h
    simp only [List.nodup_cons, List.mem_cons, not_or, a, c] at h ⊢
    obtain ⟨⟨xa,xb,xy,xc,_,xp⟩,⟨_,ay,ac,_,ap⟩,_,⟨yc,_,yp⟩,⟨_,cp⟩,_,tail⟩ := h
    exact ⟨⟨xc,xy,xa,fun hx => xp (sub hx)⟩, ⟨Ne.symm yc,Ne.symm ac,fun hx => cp (sub hx)⟩,
      ⟨Ne.symm ay,fun hx => yp (sub hx)⟩, (fun hx => ap (sub hx)), nd tail⟩
  · intro p hp
    simp only [List.mem_cons, List.map_cons, a, c] at hp ⊢
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | hp
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · rcases cov p hp with u | u <;> simp [u]
  · intro m fit
    obtain ⟨⟨e₁,e₂⟩,h⟩ := fits_cons.mp fit
    obtain ⟨⟨e₃,_⟩,h⟩ := fits_cons.mp h
    obtain ⟨⟨e₄,_⟩,h⟩ := fits_cons.mp h
    change x :: m a :: m d :: m c :: m b :: xs.map (m ∘ f) =
      x :: c :: y :: a :: (xs ++ [z])
    rw [e₁,e₂,e₃,e₄,chain m h]


/-! ## Extracting pairs and triples -/

/-- The only possible leftover is one unpaired triple. -/
def Packed (f : P → P) (ps : List P) (k : Nat) : Prop :=
  Ready f ps k ∨ ∃ x ts j, ps.Perm (x :: f x :: f (f x) :: ts) ∧ Ready f ts j ∧ k = j + 1

theorem extend_two {k : Nat} {ps ts : List P} (a : P)
    (e : ps.Perm (a :: f a :: ts)) (r : Packed f ts k) : Packed f ps (k+1) := by
  rcases r with r | ⟨x, us, j, hx, rx, rfl⟩
  · exact Or.inl (perm_ready e (add_pair a r))
  · have h := e.trans ((hx.cons (f a)).cons a)
    have swap : (a :: f a :: x :: f x :: f (f x) :: us).Perm
        (x :: f x :: f (f x) :: a :: f a :: us) :=
      (List.perm_middle (l₁ := [a,f a])).trans
        (((List.perm_middle (l₁ := [a,f a])).trans
          ((List.perm_middle (l₁ := [a,f a])).cons (f x))).cons x)
    exact Or.inr ⟨x, _, _, h.trans swap, add_pair a rx, rfl⟩

theorem extend_three {k : Nat} {ps ts : List P} (a : P)
    (e : ps.Perm (a :: f a :: f (f a) :: ts)) (r : Packed f ts k) : Packed f ps (k+1) := by
  rcases r with r | ⟨x, us, j, hx, rx, rfl⟩
  · exact Or.inr ⟨a, ts, _, e, r, rfl⟩
  · exact Or.inl (perm_ready (e.trans (((hx.cons _).cons _).cons _)) (add_triples a x rx))

private def Touch (f : P → P) (use : P → Prop) (p q : P) : Prop :=
  (use p ∧ f p = q) ∨ (use q ∧ f q = p)

private def Live (f : P → P) (use : P → Prop) (xs : List P) (p : P) : Prop :=
  ∃ q ∈ xs, Touch f use p q

private def Source (f : P → P) (use : P → Prop) (ps : List P) (a : P) : Prop :=
  ¬ ∃ b ∈ ps, use b ∧ f b = a

/-- Keep one arrow into every port that has an incoming arrow. A port
without any incoming arrow gets priority as the tail of its own arrow. -/
private theorem choose_arrows (h : Separated f) :
    ∃ use : P → Prop,
      (∀ p q, use p → use q → f p = f q → p = q) ∧
      ∀ p, use p ∨ ∃ q, use q ∧ f q = p := by
  classical
  let good (p q : P) := f q = p ∧
    ((∃ x, EntryOnly f x ∧ f x = p) → EntryOnly f q)
  have ex (p : P) (hp : ∃ x, f x = p) : ∃ q, good p q := by
    by_cases pref : ∃ x, EntryOnly f x ∧ f x = p
    · obtain ⟨x, he, eq⟩ := pref
      exact ⟨x, eq, fun _ => he⟩
    · obtain ⟨x, eq⟩ := hp
      exact ⟨x, eq, fun e => False.elim (pref e)⟩
  let pick (p : P) := if hp : ∃ x, f x = p then Classical.choose (ex p hp) else p
  have spec (p : P) (hp : ∃ x, f x = p) : good p (pick p) := by
    simp only [pick, dif_pos hp]
    exact Classical.choose_spec (ex p hp)
  refine ⟨fun x => pick (f x) = x, ?_, ?_⟩
  · intro p q a b e
    exact a.symm.trans ((congrArg pick e).trans b)
  · intro p
    by_cases t : ∃ x, f x = p
    · have eq := (spec p t).1
      exact Or.inr ⟨pick p, congrArg pick eq, eq⟩
    · have entry : EntryOnly f p := fun x e => t ⟨x,e⟩
      obtain ⟨eq,forced⟩ := spec (f p) ⟨p,rfl⟩
      exact Or.inl (h _ _ (forced ⟨p,entry,rfl⟩) entry eq)

/-- Take a source whenever one exists. If none exists, every remaining
port has a predecessor and any of the surviving arrows will do. -/
private theorem find_start {use : P → Prop} {ps : List P}
    (ne : ps ≠ []) (live : ∀ p ∈ ps, Live f use ps p) :
    ∃ a ∈ ps, use a ∧ f a ∈ ps ∧
      (Source f use ps a ∨ ∀ p ∈ ps, ¬Source f use ps p) := by
  by_cases someSrc : ∃ p ∈ ps, Source f use ps p
  · obtain ⟨a, ha, src⟩ := someSrc
    obtain ⟨q, hq, ⟨ua,e⟩ | ⟨uq,e⟩⟩ := live a ha
    · exact ⟨a, ha, ua, e.symm ▸ hq, Or.inl src⟩
    · exact False.elim (src ⟨q, hq, uq, e⟩)
  · have noneSrc : ∀ p ∈ ps, ¬Source f use ps p := fun p hp e => someSrc ⟨p,hp,e⟩
    obtain ⟨p,hp⟩ : ∃ p, p ∈ ps := by
      cases ps with
      | nil => contradiction
      | cons a _ => exact ⟨a, by simp⟩
    obtain ⟨a, ha, ua, e⟩ := Classical.byContradiction (noneSrc p hp)
    exact ⟨a, ha, ua, e.symm ▸ hp, Or.inr noneSrc⟩

/-- Removing a → f(a) can isolate only the next port f(f(a)). -/
private theorem isolated {use : P → Prop} {a : P} {ps ts : List P}
    (inj : ∀ p q, use p → use q → f p = f q → p = q)
    (live : ∀ p ∈ ps, Live f use ps p) (ua : use a)
    (src : Source f use ps a ∨ ∀ p ∈ ps, ¬Source f use ps p)
    (e : ps.Perm (a :: f a :: ts)) (nd : ps.Nodup)
    {p : P} (hp : p ∈ ts) (dead : ¬ Live f use ts p) : p = f (f a) := by
  have d := e.nodup nd
  simp only [List.nodup_cons, List.mem_cons, not_or] at d
  have pa : p ≠ a := fun eq => d.1.2 (eq ▸ hp)
  have pb : p ≠ f a := fun eq => d.2.1 (eq ▸ hp)
  have pp : p ∈ ps := e.symm.subset (by simp [hp])
  have aux (q : P) (hq : q ∈ ps) (t : Touch f use p q) : q = a ∨ q = f a := by
    have hm := e.subset hq
    simp only [List.mem_cons] at hm
    exact hm.imp_right fun h => h.resolve_right (fun b => dead ⟨q,b,t⟩)
  rcases src with src | all
  · obtain ⟨q,hq,t⟩ := live p pp
    rcases aux q hq t with rfl | eq
    · rcases t with ⟨up,u⟩ | ⟨_,u⟩
      · exact False.elim (src ⟨p,pp,up,u⟩)
      · exact False.elim (pb u.symm)
    · subst q
      rcases t with ⟨up,u⟩ | ⟨_,u⟩
      · exact False.elim (pa (inj p a up ua u))
      · exact u.symm
  · obtain ⟨q, hq, uq, link⟩ := Classical.byContradiction (all p pp)
    rcases aux q hq (Or.inr ⟨uq,link⟩) with e₁ | e₂
    · exact False.elim (pb (link.symm.trans (congrArg f e₁)))
    · exact link.symm.trans (congrArg f e₂)

private theorem pack (ps : List P) (nd : ps.Nodup) (move : ∀ p, f p ≠ p)
    {use : P → Prop} (inj : ∀ p q, use p → use q → f p = f q → p = q)
    (live : ∀ p ∈ ps, Live f use ps p) : ∃ k, Packed f ps k := by
  classical
  by_cases nil : ps = []
  · subst ps; exact ⟨_, Or.inl empty_ready⟩
  obtain ⟨a, ha, ua, hb, src⟩ := find_start nil live
  let ts := (ps.erase a).erase (f a)
  have perm : ps.Perm (a :: f a :: ts) :=
    (List.perm_cons_erase ha).trans ((List.perm_cons_erase
      (nd.mem_erase_iff.mpr ⟨move a,hb⟩)).cons a)
  have tnd := (List.nodup_cons.mp (List.nodup_cons.mp (perm.nodup nd)).2).2
  have len : ps.length = ts.length + 1 + 1 := perm.length_eq
  by_cases ok : ∀ p ∈ ts, Live f use ts p
  · obtain ⟨k,r⟩ := pack ts tnd move inj ok
    exact ⟨_, extend_two a perm r⟩
  · obtain ⟨p, hp, dead⟩ : ∃ p ∈ ts, ¬Live f use ts p := by
      apply Classical.byContradiction
      intro hn
      exact ok fun q hq => Classical.byContradiction fun hh => hn ⟨q,hq,hh⟩
    have pe := isolated inj live ua src perm nd hp dead
    let us := ts.erase p
    have rem : ts.Perm (p :: us) := List.perm_cons_erase hp
    have und := (List.nodup_cons.mp (rem.nodup tnd)).2
    have small : ts.length = us.length + 1 := rem.length_eq
    have ok' : ∀ q ∈ us, Live f use us q := by
      intro q hq
      have ⟨qp,qt⟩ := tnd.mem_erase_iff.mp hq
      have still : Live f use ts q := Classical.byContradiction fun h =>
        qp ((isolated inj live ua src perm nd qt h).trans pe.symm)
      obtain ⟨v,hv,t⟩ := still
      have vp : v ≠ p := by
        intro eq
        subst v
        exact dead ⟨q,qt,Or.symm t⟩
      exact ⟨v,tnd.mem_erase_iff.mpr ⟨vp,hv⟩,t⟩
    have e : ps.Perm (a :: f a :: f (f a) :: us) :=
      perm.trans (((show ts.Perm (f (f a) :: us) from by rw [← pe]; exact rem).cons _).cons _)
    obtain ⟨k,r⟩ := pack us und move inj ok'
    exact ⟨_, extend_three a e r⟩
termination_by ps.length
decreasing_by
  · change ts.length < ps.length; omega
  · change us.length < ps.length; omega

/-! ## Closing a chain into a physical matching -/

private theorem has_mate {es : List (P × P)} (nd : (ends es).Nodup) :
    ∃ m : P → P, Fits m es := by
  classical
  induction es with
  | nil => exact ⟨id, by simp [Fits]⟩
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    simp only [ends, List.nodup_cons, List.mem_cons, not_or] at nd
    obtain ⟨⟨ab,ha⟩, hb, nd⟩ := nd
    obtain ⟨old,ok⟩ := ih nd
    refine ⟨fun x => if x = a then b else if x = b then a else old x, ?_⟩
    apply fits_cons.mpr
    refine ⟨by simp [Ne.symm ab], ?_⟩
    intro p q member
    have both : ∀ (l : List (P × P)), (p,q) ∈ l → p ∈ ends l ∧ q ∈ ends l := by
      intro l
      induction l with
      | nil => simp
      | cons r rs h =>
        obtain ⟨i,j⟩ := r
        intro k
        rcases List.mem_cons.mp k with r | r
        · cases r; simp [ends]
        · obtain ⟨p',q'⟩ := h r
          simp [ends,p',q']
    obtain ⟨p',q'⟩ := both es member
    have pa : p ≠ a := fun e => ha (e ▸ p')
    have pb : p ≠ b := fun e => hb (e ▸ p')
    have qa : q ≠ a := fun e => ha (e ▸ q')
    have qb : q ≠ b := fun e => hb (e ▸ q')
    simpa only [if_neg pa, if_neg pb, if_neg qa, if_neg qb] using ok p q member

private theorem valid_at {m : P → P} {es : List (P × P)} (fit : Fits m es)
    (nd : (ends es).Nodup) {p : P} (hp : p ∈ ends es) :
    m (m p) = p ∧ m p ≠ p := by
  induction es with
  | nil => simp [ends] at hp
  | cons pair es ih =>
    obtain ⟨a,b⟩ := pair
    obtain ⟨⟨e,g⟩,rest⟩ := fits_cons.mp fit
    simp only [ends, List.nodup_cons, List.mem_cons, not_or] at nd hp
    rcases hp with rfl | rfl | hp
    · rw [e, g]
      exact ⟨rfl, Ne.symm nd.1.1⟩
    · rw [g, e]
      exact ⟨rfl, nd.1.1⟩
    · exact ih rest nd.2.2 hp

theorem close {k : Nat} {ps : List P} (nd : ps.Nodup) (all : ∀ p, p ∈ ps)
    (seed : P) (r : Ready f ps k) :
    ∃ w xs, Period w f xs ∧ Covers w xs ∧ xs.length + k = ps.length := by
  obtain ⟨_, s, r⟩ := r
  let z := s.getD seed
  have fixed : s.getD z = z := by cases s <;> rfl
  obtain ⟨xs,es,e,len,_,simple,cov,chain⟩ := r z
  rw [fixed] at e chain
  have perm := e.cons_inv
  have unique := perm.symm.nodup nd
  obtain ⟨m, fit⟩ := has_mate unique
  have valid (p : P) := valid_at fit unique (perm.symm.subset (all p))
  let w : Wiring P := ⟨m,fun p => (valid p).1,fun p => (valid p).2⟩
  have h : z :: xs.map (step w f) = xs ++ [z] := chain m fit
  have ne : xs ≠ [] := by
    intro nil
    have hz := cov z (all z)
    simp [nil] at hz
  have c : Period w f xs := by
    refine ⟨ne, simple nd, ?_⟩
    cases xs with
    | nil => contradiction
    | cons x tail =>
      obtain ⟨head,rest⟩ := List.cons.inj h
      rw [head] at rest
      exact rest
  refine ⟨w,xs,c,?_,len⟩
  intro p
  rcases cov p (all p) with hit | hit
  · exact Or.inl hit
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hit
    exact Or.inr (c.perm.mem_iff.mp (List.mem_map.mpr ⟨q,hq,rfl⟩))

/-- Sufficiency for an arbitrary enumeration of the set of ports. -/
theorem sufficient (ps : List P) (nd : ps.Nodup) (all : ∀ p, p ∈ ps)
    (positive : ps ≠ []) (even : ps.length % 2 = 0)
    (move : ∀ p, f p ≠ p) (sep : Separated f) : Solvable f := by
  obtain ⟨use, inj, cover⟩ := choose_arrows sep
  have live : ∀ p ∈ ps, Live f use ps p := by
    intro p _
    rcases cover p with up | ⟨q,uq,e⟩
    · exact ⟨_, all _, Or.inl ⟨up,rfl⟩⟩
    · exact ⟨q, all _, Or.inr ⟨uq,e⟩⟩
  obtain ⟨k,r⟩ := pack ps nd move inj live
  rcases r with r | ⟨x,ts,j,perm,h,_⟩
  · obtain ⟨w,xs,c,g,_⟩ := close nd all (ps.head positive) r
    exact ⟨w,xs,c,g⟩
  · have l := perm.length_eq
    have ev := h.1
    simp only [List.length_cons] at l
    omega

private theorem paired_even (w : Wiring P) (ps : List P) (nd : ps.Nodup)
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

/-- Exact free-wiring criterion for fixed switches without U-turns, on any
finite type supplied with a list that contains every port exactly once. -/
theorem exists_iff (ps : List P) (nd : ps.Nodup) (all : ∀ p, p ∈ ps)
    (move : ∀ p, f p ≠ p) :
    Solvable f ↔ ps ≠ [] ∧ ps.length % 2 = 0 ∧ Separated f := by
  constructor
  · intro sol
    have sep := necessary sol
    obtain ⟨w,xs,c,_⟩ := sol
    have pos : ps ≠ [] := by
      intro nil
      have h := all (xs.head c.nonempty)
      simp [nil] at h
    exact ⟨pos, paired_even w ps nd (fun _ _ => all _), sep⟩
  · rintro ⟨pos,even,sep⟩
    exact sufficient ps nd all pos even move sep

/-- Numerical version with ports numbered 0 through n-1. -/
theorem finite_iff {n : Nat} {route : Fin n → Fin n} (move : ∀ p, route p ≠ p) :
    Solvable route ↔ 0 < n ∧ n % 2 = 0 ∧ Separated route := by
  have nd : (List.finRange n).Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt e
    have eq := congrArg Fin.val e
    simp only [List.getElem_finRange] at eq
    exact Nat.ne_of_lt lt eq
  have all (p : Fin n) : p ∈ List.finRange n := by
    refine List.mem_iff_getElem.mpr ⟨p.val, by simp, ?_⟩
    apply Fin.ext
    simp
  have pos : List.finRange n ≠ [] ↔ 0 < n := by
    rw [← List.length_pos_iff, List.length_finRange]
  rw [exists_iff _ nd all move, pos, List.length_finRange]

/-! ## A criterion for completely arbitrary tables, including U-turns

A proposed cyclic arrival word determines a list of forced links from
each exit to the next arrival. Check mutual consistency of those links,
with no unknown wiring in the statement of the test.
-/

def links (f : P → P) (xs : List P) := (xs.map f).zip (rotate xs)

def Adjacent (f : P → P) (xs : List P) (a b : P) : Prop :=
  (a,b) ∈ links f xs ∨ (b,a) ∈ links f xs

/-- A finite witness for any deterministic routing function. A track may
be demanded in both directions. All demands must give each port exactly
one distinct partner. -/
structure ValidWord (f : P → P) (xs : List P) : Prop where
  nonempty : xs ≠ []
  simple : xs.Nodup
  total : ∀ p, ∃ q, Adjacent f xs p q
  distinct : ∀ p, ¬ Adjacent f xs p p
  consistent : ∀ p q r, Adjacent f xs p q → Adjacent f xs p r → q = r

private theorem zipped {w : Wiring P} {xs : List P} (c : Period w f xs) :
    links f xs = xs.map (fun p => (f p, w.mate (f p))) := by
  unfold links
  rw [← c.follows]
  clear c
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [ih,step]

private theorem word_of_lap {w : Wiring P} {xs : List P} (c : Period w f xs)
    (cover : Covers w xs) : ValidWord f xs := by
  have via : ∀ p ∈ xs, (w.mate p, p) ∈ links f xs := by
    intro p hp
    obtain ⟨q,hq,e⟩ := List.mem_map.mp (c.perm.mem_iff.mpr hp)
    rw [zipped c]
    exact List.mem_map.mpr ⟨q,hq,by rw [← e]; simp [step,w.back]⟩
  have determined : ∀ p q, Adjacent f xs p q → w.mate p = q := by
    intro p q a
    simp only [Adjacent, zipped c, List.mem_map, Prod.mk.injEq] at a
    rcases a with ⟨v,_,rfl,rfl⟩ | ⟨v,_,rfl,rfl⟩
    · rfl
    · exact w.back _
  refine ⟨c.nonempty,c.simple,?_,?_,?_⟩
  · intro p
    refine ⟨w.mate p, ?_⟩
    rcases cover p with hit | hit
    · exact Or.inr (via _ hit)
    · have a := via _ hit
      rw [w.back] at a
      exact Or.inl a
  · exact fun p e => w.distinct p (determined p p e)
  · exact fun p q r e g => (determined p q e).symm.trans (determined p r g)

private theorem rotate_perm (xs : List P) : (rotate xs).Perm xs := by
  cases xs with
  | nil => exact List.Perm.refl _
  | cons a tl => exact List.perm_append_comm (l₁ := tl) (l₂ := [a])

theorem ValidWord.realize {xs : List P} (ok : ValidWord f xs) :
    ∃ w : Wiring P, Period w f xs ∧ Covers w xs := by
  let m := fun p => Classical.choose (ok.total p)
  have spec (p : P) : Adjacent f xs p (m p) := Classical.choose_spec (ok.total p)
  have inv (p : P) : m (m p) = p :=
    ok.consistent (m p) _ _ (spec _) (Or.symm (spec p))
  have diff (p : P) : m p ≠ p := by
    intro e
    have a := spec p
    rw [e] at a
    exact ok.distinct p a
  let w : Wiring P := ⟨m,inv,diff⟩
  have forced (p q : P) (hp : Adjacent f xs p q) : w.mate p = q :=
    ok.consistent _ _ _ (spec p) hp
  have rp := rotate_perm xs
  refine ⟨w, ⟨ok.nonempty,ok.simple,?_⟩,?_⟩
  · apply List.ext_getElem (by simp [rp.length_eq])
    intro i hi hj
    have h : i < (links f xs).length := by
      simp only [links, List.length_zip, List.length_map, rp.length_eq]
      simpa using hi
    have mem := List.getElem_mem h
    unfold links at mem
    rw [List.getElem_zip, List.getElem_map] at mem
    rw [List.getElem_map]
    exact forced _ _ (Or.inl mem)
  · intro p
    rcases spec p with a | a
    · exact Or.inr (rp.mem_iff.mp (List.of_mem_zip a).2)
    · exact Or.inl (rp.mem_iff.mp (List.of_mem_zip a).2)

/-- Exact order-certificate criterion. No condition on fixed points of f. -/
theorem arbitrary_iff {xs : List P} :
    (∃ w : Wiring P, Period w f xs ∧ Covers w xs) ↔ ValidWord f xs :=
  ⟨fun ⟨_,c,h⟩ => word_of_lap c h, ValidWord.realize⟩

theorem solvable_iff_word : Solvable f ↔ ∃ xs, ValidWord f xs := by
  constructor
  · rintro ⟨_,xs,c,h⟩
    exact ⟨xs, word_of_lap c h⟩
  · rintro ⟨xs,ok⟩
    obtain ⟨w,c,h⟩ := ok.realize
    exact ⟨w,xs,c,h⟩

end SwitchTracks.Higher.Criterion
