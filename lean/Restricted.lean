import SwitchTracks

/-!
# Restricted partners encode a directed Hamiltonian cycle

Fix any pairing of switch stems. An arc i → j permits the selected arm
of the partner of i to meet the unselected arm of j. This file proves
the exact equivalence. Asymptotic resource bounds are in the paper.
-/
namespace SwitchTracks.Restricted
open Port
variable {V : Type}

structure Pairing (V : Type) where
  r : V → V
  back : ∀ i, r (r i) = i
  ne : ∀ i, r i ≠ i

structure Permutation (V : Type) where
  next : V → V
  prev : V → V
  left : ∀ i, prev (next i) = i
  right : ∀ i, next (prev i) = i

variable (R : Pairing V) (E : V → V → Prop)

/-- An allowed permutation, with one spanning cyclic order. -/
def Hamiltonian : Prop :=
  ∃ (q : Permutation V) (vs : List V), (∀ i, E i (q.next i)) ∧
    vs ≠ [] ∧ vs.Nodup ∧ (∀ i, i ∈ vs) ∧ vs.map q.next = shift vs

/-- All allowed undirected edges, in both endpoint orders. -/
def Allowed : Port V → Port V → Prop
  | stem i, stem j => R.r i = j
  | selected i, other j => E (R.r i) j
  | other j, selected i => E (R.r i) j
  | _,_ => False

def Feasible : Prop :=
  ∃ (w : Layout V) (xs : List (Port V)), (∀ p, Allowed R E p (w.mate p)) ∧
    Circuit w xs ∧ Covers w xs

def encode (q : Permutation V) : Layout V where
  mate
    | stem i => stem (R.r i)
    | selected i => other (q.next (R.r i))
    | other i => selected (R.r (q.prev i))
  back p := by cases p <;> simp [R.back,q.left,q.right]
  distinct p := by cases p <;> simp [R.ne]

theorem two_steps (q : Permutation V) (i : V) :
    (encode R q).step ((encode R q).step (other i)) = other (q.next i) := by
  simp [encode,Layout.step,turn,R.back]

private def blocks (vs : List V) :=
  vs.flatMap fun i => [other i, stem (R.r i)]

private theorem unique {vs : List V} (h : vs.Nodup) :
    (blocks R vs).Nodup := by
  induction vs with
  | nil => exact List.nodup_nil
  | cons i vs ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp h
    change (other i :: stem (R.r i) :: blocks R vs).Nodup
    rw [List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ?_, ih nd⟩
    · simp [blocks, List.mem_flatMap, fresh]
    · intro hm
      obtain ⟨j,hj,hjm⟩ := List.mem_flatMap.mp hm
      have eq : R.r i = R.r j := by simpa using hjm
      have e : i = j := by simpa [R.back] using congrArg R.r eq
      exact fresh (e ▸ hj)

private theorem steps (q : Permutation V) {a b : V} {vs : List V}
    (h : (a :: vs).map q.next = vs ++ [b]) :
    (blocks R (a :: vs)).map (encode R q).step =
      stem (R.r a) :: (blocks R vs ++ [other b]) := by
  induction vs generalizing a with
  | nil =>
    have eq : q.next a = b := by simpa using h
    simp [blocks, Layout.step, encode, turn, eq, R.back]
  | cons i vs ih =>
    obtain ⟨e,tail⟩ := List.cons.inj h
    change (other a :: stem (R.r a) :: blocks R (i :: vs)).map _ = _
    rw [List.map_cons,List.map_cons,ih tail]
    simp [blocks,Layout.step,encode,turn,e,R.back]

theorem lift_cycle (h : Hamiltonian E) : Feasible R E := by
  obtain ⟨q,vs,ok,ne,d,all,flow⟩ := h
  have c : Circuit (encode R q) (blocks R vs) := by
    refine ⟨?_,unique R d,?_⟩
    · cases vs with
      | nil => contradiction
      | cons => simp [blocks]
    · cases vs with
      | nil => contradiction
      | cons a t => exact steps R q (b := a) flow
  refine ⟨_,_,?_,c,c.covers_iff.mpr ?_⟩
  · intro p
    cases p with
    | stem i => rfl
    | selected i => exact ok (R.r i)
    | other i => simpa [Allowed,encode,R.back,q.right] using ok (q.prev i)
  · intro i
    exact ⟨List.mem_flatMap.mpr ⟨R.r i,all _,by simp [R.back]⟩,
      List.mem_flatMap.mpr ⟨i,all _,by simp⟩⟩

private theorem decode {w : Layout V} (ok : ∀ p, Allowed R E p (w.mate p)) :
    ∃ q : Permutation V, (∀ i, E i (q.next i)) ∧
      (∀ i, w.step (other i) = stem (R.r i)) ∧
      (∀ i, w.step (stem (R.r i)) = other (q.next i)) := by
  have arm (i : V) : ∃ j, w.mate (selected (R.r i)) = other j ∧ E i j := by
    have h := ok (selected (R.r i))
    cases e : w.mate (selected (R.r i)) <;> simp [e,Allowed,R.back] at h ⊢
    exact h
  have inv (j : V) : ∃ i, w.mate (other j) = selected (R.r i) := by
    have h := ok (other j)
    cases e : w.mate (other j) with
    | selected i => exact ⟨R.r i,by rw [R.back]⟩
    | _ => simp [e,Allowed] at h
  let a i := Classical.choose (arm i)
  let b j := Classical.choose (inv j)
  have fa (i : V) : w.mate (selected (R.r i)) = other (a i) :=
    (Classical.choose_spec (arm i)).1
  have fb (j : V) : w.mate (other j) = selected (R.r (b j)) :=
    Classical.choose_spec (inv j)
  have l (i : V) : b (a i) = i := by
    have g := fb (a i)
    rw [← fa,w.back] at g
    simpa [R.back] using congrArg R.r (Port.selected.inj g.symm)
  have r (i : V) : a (b i) = i := by
    have g := fa (b i)
    rw [← fb,w.back] at g
    exact Port.other.inj g.symm
  refine ⟨⟨a,b,l,r⟩,fun i => (Classical.choose_spec (arm i)).2,?_,fa⟩
  intro i
  have h := ok (stem i)
  change w.mate (stem i) = _
  cases e : w.mate (stem i) <;> simp [e,Allowed] at h ⊢
  exact h.symm


private theorem read_blocks {w : Layout V} {q : Permutation V}
    (h₁ : ∀ i, w.step (other i) = stem (R.r i))
    (h₂ : ∀ i, w.step (stem (R.r i)) = other (q.next i))
    (i j : V) (t : List (Port V)) (nd : (other i :: t).Nodup)
    (flow : (other i :: t).map w.step = t ++ [other j]) :
    ∃ vs, (i :: vs).Nodup ∧ (i :: vs).map q.next = vs ++ [j] ∧
      other i :: t = blocks R (i :: vs) := by
  cases t with
  | nil => simp [h₁] at flow
  | cons x t =>
    have he : stem (R.r i) = x := (h₁ i).symm.trans (List.cons.inj flow).1
    subst x
    have rest := (List.cons.inj flow).2
    simp only [List.map_cons,h₂] at rest
    cases t with
    | nil =>
      have eq : q.next i = j := by simpa using rest
      exact ⟨[],by simp,by simp [eq],rfl⟩
    | cons y u =>
      have hy : other (q.next i) = y := (List.cons.inj rest).1
      subst y
      obtain ⟨no,d⟩ := List.nodup_cons.mp nd
      obtain ⟨vs,fresh,g,e⟩ := read_blocks h₁ h₂ (q.next i) j u
        (List.nodup_cons.mp d).2 (List.cons.inj rest).2
      refine ⟨q.next i :: vs, List.nodup_cons.mpr ⟨?_,fresh⟩,congrArg (List.cons _) g,?_⟩
      · intro mem
        apply no
        apply List.mem_cons_of_mem
        rw [e]
        exact List.mem_flatMap.mpr ⟨i,mem,by simp⟩
      · exact congrArg (fun z => other i :: stem (R.r i) :: z) e
termination_by t.length

private theorem rotate {w : Layout V} {p : Port V} {t : List (Port V)}
    (c : Circuit w (p::t)) (g : Covers w (p::t)) :
    Circuit w (t ++ [p]) ∧ Covers w (t ++ [p]) := by
  have r : (p::t).Perm (t++[p]) := List.perm_append_comm (l₁ := [p])
  refine ⟨⟨by simp,r.nodup c.simple,?_⟩,fun x => (g x).imp (fun h => r.subset h) (fun h => r.subset h)⟩
  have h := c.follows
  cases t with
  | nil => exact h
  | cons a s =>
    obtain ⟨e,rest⟩ := List.cons.inj h
    rw [List.map_append,rest,List.map_singleton,e]
    rfl

theorem project_cycle (h : Feasible R E) : Hamiltonian E := by
  obtain ⟨w,xs,ok,c,g⟩ := h
  obtain ⟨q,arcs,h₁,h₂⟩ := decode R E ok
  have seed : ∃ i t, Circuit w (other i :: t) ∧ Covers w (other i :: t) := by
    cases xs with
    | nil => exact False.elim (c.nonempty rfl)
    | cons p t =>
      cases p with
      | other i => exact ⟨i,t,c,g⟩
      | selected i => exact False.elim (c.selected_absent g i (List.mem_cons_self ..))
      | stem i =>
        have e := h₂ (R.r i)
        rw [R.back] at e
        obtain ⟨u,v⟩ := rotate c g
        have l : t ++ [stem i] = other (q.next (R.r i)) :: t.map w.step := by
          rw [← e]
          exact c.follows.symm
        rw [l] at u v
        exact ⟨_,_,u,v⟩
  obtain ⟨i,t,cc,gg⟩ := seed
  obtain ⟨vs,d,f,e⟩ := read_blocks R h₁ h₂ i i t cc.simple cc.follows
  refine ⟨q,i::vs,arcs,by simp,d,?_,f⟩
  intro j
  have hit := cc.other_mem gg j
  rw [e] at hit
  obtain ⟨a,ha,eq⟩ := List.mem_flatMap.mp hit
  have : j = a := by simpa using eq
  exact this.symm ▸ ha

/-- Correctness of the reduction for any supplied fixed-point-free
involution R, with no geometric assumptions on the track network. -/
theorem reduction : Hamiltonian E ↔ Feasible R E :=
  ⟨lift_cycle R E, project_cycle R E⟩

end SwitchTracks.Restricted
