import Rules

/-! # A finite worklist, with one consumption of every used adjacency list

Each pop removes the outgoing bucket from the store, including when it is empty.
This permits duplicate vertex entries without charging outgoing arcs twice.
The list of edges is used as a logical specification for an indexed store. -/
namespace Fold72.Work
variable {A : Type} [DecidableEq A]

abbrev Arcs (A : Type) := List (A × A)

def targets (D : Arcs A) (u : A) :=
  (D.filter (fun e ↦ decide (e.1 = u))).map Prod.snd

def remain (D : Arcs A) (u : A) := D.filter (fun e ↦ decide (e.1 ≠ u))

theorem mem_targets {D : Arcs A} {u v : A} : v ∈ targets D u ↔ (u,v) ∈ D := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,he,hb⟩ := List.mem_map.mp h
    obtain ⟨hm,ha⟩ := List.mem_filter.mp he
    have eau : a = u := of_decide_eq_true ha
    have ebv : b = v := hb
    subst a; subst b; exact hm
  · intro h
    exact List.mem_map.mpr ⟨(u,v), List.mem_filter.mpr ⟨h, by simp⟩, rfl⟩

theorem mem_remain {D : Arcs A} {u : A} {e : A × A} :
    e ∈ remain D u ↔ e ∈ D ∧ e.1 ≠ u := by simp only [remain,List.mem_filter,decide_eq_true_eq]

theorem split_card (D : Arcs A) (u : A) :
    (targets D u).length + (remain D u).length = D.length := by
  unfold targets remain
  rw [List.length_map]
  induction D with
  | nil => rfl
  | cons e D ih =>
    by_cases h : e.1 = u <;> simp [h] at * <;> omega

def walk : ℕ → Arcs A → List A → List A
  | 0, _, _ => []
  | _+1, _, [] => []
  | s+1, D, u::us => u :: walk s (remain D u) (targets D u ++ us)

/-- Horn closure under the graph. -/
def Closed (D : Arcs A) (l : List A) (S : A → Prop) :=
  (∀ u ∈ l, S u) ∧ (∀ e ∈ D, S e.1 → S e.2)

theorem least {D : Arcs A} {l : List A} {S : A → Prop}
    (hs : Closed D l S) (t : ℕ) : ∀ u ∈ walk t D l, S u := by
  induction t generalizing D l with
  | zero => simp [walk]
  | succ t ih =>
    cases l with
    | nil => simp [walk]
    | cons u us =>
      rw [walk,List.forall_mem_cons]
      have hu := hs.1 u List.mem_cons_self
      refine ⟨hu,ih ?_⟩
      constructor
      · intro v hv
        rcases List.mem_append.mp hv with h | h
        · exact hs.2 (u,v) (mem_targets.mp h) hu
        · exact hs.1 v (List.mem_cons_of_mem u h)
      · exact fun e he ↦ hs.2 e (mem_remain.mp he).1

theorem closed (D : Arcs A) (l : List A) {t : ℕ} (fuel : D.length + l.length ≤ t) :
    Closed D l (fun v ↦ v ∈ walk t D l) := by
  induction t generalizing D l with
  | zero =>
    have hl : l = [] := List.length_eq_zero_iff.mp (by omega)
    simp [Closed,hl,walk]
  | succ t ih =>
    cases l with
    | nil => simp [Closed,walk]
    | cons u us =>
      have c := split_card D u
      have next := ih (remain D u) (targets D u ++ us) (by
        rw [List.length_append]
        rw [List.length_cons] at fuel
        omega)
      rw [walk]
      constructor
      · intro v hv
        rcases List.mem_cons.mp hv with hv | hv
        · exact List.mem_cons.mpr (Or.inl hv)
        · exact List.mem_cons_of_mem _ (next.1 v (List.mem_append.mpr (Or.inr hv)))
      · rintro ⟨a,b⟩ hab ha
        apply List.mem_cons_of_mem
        by_cases eq : a = u
        · subst a
          exact next.1 b (List.mem_append.mpr (Or.inl (mem_targets.mpr hab)))
        · exact next.2 (a,b) (mem_remain.mpr ⟨hab,eq⟩) ((List.mem_cons.mp ha).resolve_left eq)

/-- Adjacency list implementation. The second result counts arc traversals. -/
def visit : ℕ → (A → List A) → List A → List A × ℕ
  | 0, _, _ => ([],0)
  | _+1, _, [] => ([],0)
  | t+1, g, u::us =>
    let l := g u
    let result := visit t (Function.update g u []) (l ++ us)
    (u :: result.1, l.length + result.2)

theorem take_out (D : Arcs A) (u : A) :
    Function.update (targets D) u [] = targets (remain D u) := by
  funext v
  by_cases h : v = u
  · subst v
    rw [Function.update_self]
    symm
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx
    exact (mem_remain.mp (mem_targets.mp hx)).2 rfl
  rw [Function.update_of_ne h]
  unfold targets remain
  rw [List.filter_filter]
  congr 2
  funext e
  by_cases he : e.1 = v
  · simp [he,h]
  · simp [he]

theorem visit_spec (t : ℕ) (D : Arcs A) (l : List A) :
    (visit t (targets D) l).1 = walk t D l ∧
    (visit t (targets D) l).1.length ≤ t ∧ (visit t (targets D) l).2 ≤ D.length := by
  induction t generalizing D l with
  | zero => simp [visit,walk]
  | succ t ih =>
    cases l with
    | nil => simp [visit,walk]
    | cons u us =>
      obtain ⟨eq,le,used⟩ := ih (remain D u) (targets D u ++ us)
      simp only [visit,walk,take_out,List.length_cons]
      exact ⟨congrArg (List.cons u) eq, Nat.succ_le_succ le,
        (Nat.add_le_add_left used _).trans (split_card D u).le⟩

def run (D : Arcs A) (l : List A) := visit (D.length + l.length) (targets D) l

theorem run_closed (D : Arcs A) (l : List A) :
    Closed D l (fun v ↦ v ∈ (run D l).1) := by
  simp only [run,(visit_spec _ _ _).1]
  exact closed _ _ le_rfl

theorem run_least {D : Arcs A} {l : List A} {S : A → Prop}
    (hs : Closed D l S) : ∀ u ∈ (run D l).1, S u := by
  simp only [run,(visit_spec _ _ _).1]
  exact least hs _

theorem run_cost (D : Arcs A) (l : List A) :
    (run D l).1.length ≤ D.length + l.length ∧ (run D l).2 ≤ D.length :=
  (visit_spec _ _ _).2

end Fold72.Work
