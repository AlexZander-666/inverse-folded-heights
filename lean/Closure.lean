import Rules

/-! # Bounded forward saturation of a finite implication graph

A chain's index stores the greatest reached threshold. A pass scans all rules, updating
the destination by a maximum. No enumeration of assignments is used. -/
namespace Fold72
variable {C : Type} [DecidableEq C]

def fire (e : Rule C) (x : C → ℕ) : C → ℕ :=
  if e.level ≤ x e.src ∧ x e.dst < e.need then Function.update x e.dst e.need else x

def sweep : List (Rule C) → (C → ℕ) → (C → ℕ)
  | [], x => x
  | e :: R, x => sweep R (fire e x)

def close (R : List (Rule C)) : ℕ → (C → ℕ) → (C → ℕ)
  | 0, x => x
  | t+1, x => close R t (sweep R x)

theorem le_fire (e : Rule C) (x : C → ℕ) : x ≤ fire e x := by
  intro i
  simp only [fire]
  split
  next he =>
    rw [Function.update_apply]
    split
    · subst i; exact he.2.le
    · exact le_rfl
  · exact le_rfl

theorem fire_safe {e : Rule C} {x y : C → ℕ} (hy : e.ok y) (hxy : x ≤ y) :
    fire e x ≤ y := by
  intro i
  unfold fire
  split
  next he =>
    rw [Function.update_apply]
    split
    · subst i
      exact hy (he.1.trans (hxy _))
    · exact hxy i
  · exact hxy i

theorem fire_fixed {e : Rule C} {x : C → ℕ} (h : fire e x = x) : e.ok x := by
  intro hle
  by_contra hn
  have a := congrFun h e.dst
  have hbad : x e.dst < e.need := Nat.lt_of_not_ge hn
  simp only [fire, if_pos (And.intro hle hbad), Function.update_self] at a
  exact hn a.le

theorem le_sweep (R : List (Rule C)) (x : C → ℕ) : x ≤ sweep R x := by
  induction R generalizing x with
  | nil => exact le_rfl
  | cons e R ih => exact (le_fire e x).trans (ih (fire e x))

theorem sweep_safe {R : List (Rule C)} {x y : C → ℕ} (hy : Sat R y) (hxy : x ≤ y) :
    sweep R x ≤ y := by
  induction R generalizing x with
  | nil => exact hxy
  | cons e R ih =>
    rw [Sat, List.forall_mem_cons] at hy
    exact ih hy.2 (fire_safe hy.1 hxy)

theorem sweep_iff (R : List (Rule C)) (x : C → ℕ) : sweep R x = x ↔ Sat R x := by
  constructor
  · induction R generalizing x with
    | nil => simp [Sat]
    | cons e R ih =>
      intro h
      rw [sweep] at h
      have a := le_antisymm ((le_sweep R (fire e x)).trans h.le) (le_fire e x)
      rw [a] at h
      rw [Sat, List.forall_mem_cons]
      exact ⟨fire_fixed a, ih x h⟩
  · intro h
    exact le_antisymm (sweep_safe h le_rfl) (le_sweep R x)

theorem le_close (R : List (Rule C)) (t : ℕ) (x : C → ℕ) : x ≤ close R t x := by
  induction t generalizing x with
  | zero => exact le_rfl
  | succ t ih => exact (le_sweep R x).trans (ih _)

theorem close_safe {R : List (Rule C)} {x y : C → ℕ} (t : ℕ) (hy : Sat R y) (hxy : x ≤ y) :
    close R t x ≤ y := by
  induction t generalizing x with
  | zero => exact hxy
  | succ t ih => exact ih (sweep_safe hy hxy)

theorem close_fixed {R : List (Rule C)} {x : C → ℕ} (t : ℕ) (h : sweep R x = x) :
    close R t x = x := by
  induction t with
  | zero => rfl
  | succ _ ih => rw [close, h, ih]

variable [Fintype C]

def mass (x : C → ℕ) := ∑ i, x i

omit [DecidableEq C] in
theorem mass_mono {x y : C → ℕ} (h : x ≤ y) : mass x ≤ mass y :=
  Finset.sum_le_sum (fun i _ ↦ h i)

omit [DecidableEq C] in
theorem mass_strict {x y : C → ℕ} (h : x ≤ y) (hne : y ≠ x) : mass x < mass y := by
  have h' : ∃ i, x i < y i := by
    by_contra hbad
    apply hne
    funext i
    exact le_antisymm (le_of_not_gt fun hh ↦ hbad ⟨i,hh⟩) (h i)
  obtain ⟨i, hi⟩ := h'
  exact Finset.sum_lt_sum (fun j _ ↦ h j) ⟨i, Finset.mem_univ i, hi⟩

theorem close_sat {R : List (Rule C)} {x y : C → ℕ} (t : ℕ)
    (hy : Sat R y) (hxy : x ≤ y) (fuel : mass y ≤ mass x + t) :
    Sat R (close R t x) := by
  induction t generalizing x with
  | zero =>
    have eq : y = x := by
      by_contra hne
      have := mass_strict hxy hne
      omega
    exact eq ▸ hy
  | succ t ih =>
    by_cases h : sweep R x = x
    · rw [close_fixed _ h]; exact (sweep_iff _ _).mp h
    · rw [close]
      apply ih (sweep_safe hy hxy)
      have := mass_strict (le_sweep R x) h
      omega

/-- A lower bound x and exclusive upper bound w include singleton prefix pins. -/
def Allowed (R : List (Rule C)) (w x y : C → ℕ) :=
  x ≤ y ∧ InBox w y ∧ Sat R y

def valid (R : List (Rule C)) (w y : C → ℕ) : Bool :=
  decide (∀ i, y i < w i) &&
    R.all fun e ↦ decide (e.level ≤ y e.src → e.need ≤ y e.dst)

omit [DecidableEq C] in
theorem valid_iff (R : List (Rule C)) (w y : C → ℕ) :
    valid R w y = true ↔ InBox w y ∧ Sat R y := by
  simp only [valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Sat, InBox, Rule.ok]

/-- Box the current cut so a lookup does not re-evaluate previous rule tests. -/
structure Cuts (C : Type) where
  atVar : C → ℕ

def runPass : List (Rule C) → Cuts C → Cuts C
  | [], s => s
  | e :: R, s =>
    if e.level ≤ s.atVar e.src ∧ s.atVar e.dst < e.need then
      runPass R ⟨Function.update s.atVar e.dst e.need⟩
    else runPass R s

def runSteps (R : List (Rule C)) : ℕ → Cuts C → Cuts C
  | 0, s => s
  | k+1, s => runSteps R k (runPass R s)

omit [Fintype C] in
theorem runPass_eq (R : List (Rule C)) (s : Cuts C) :
    (runPass R s).atVar = sweep R s.atVar := by
  induction R generalizing s with
  | nil => rfl
  | cons e r ih =>
    rw [runPass, sweep, fire]
    split <;> exact ih _

omit [Fintype C] in
theorem runSteps_eq (R : List (Rule C)) (k : ℕ) (s : Cuts C) :
    (runSteps R k s).atVar = close R k s.atVar := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => rw [runSteps, close, ih, runPass_eq]

def solve (R : List (Rule C)) (w x : C → ℕ) : Option (C → ℕ) :=
  let z := (runSteps R (mass w) ⟨x⟩).atVar
  if valid R w z then some z else none

/-- Soundness, and a common point no greater than any feasible completion. -/
structure Best {α : Type} (P : α → Prop) (le : α → α → Prop) (o : Option α) : Prop where
  sound : ∀ x, o = some x → P x
  least : ∀ y, P y → ∃ x, o = some x ∧ le x y

theorem Best.none_iff {α : Type} {P : α → Prop} {le : α → α → Prop} {o : Option α}
    (h : Best P le o) : o = none ↔ ¬ ∃ x, P x := by
  constructor
  · rintro he ⟨y,hy⟩
    obtain ⟨x,hx,_⟩ := h.least y hy
    rw [he] at hx
    contradiction
  · intro hn
    cases e : o with
    | none => rfl
    | some x => exact False.elim (hn ⟨x, h.sound x e⟩)

theorem solve_best (R : List (Rule C)) (w x : C → ℕ) :
    Best (Allowed R w x) (· ≤ ·) (solve R w x) := by
  constructor
  · intro y h
    simp only [solve, runSteps_eq] at h
    split at h
    next he =>
      cases h
      exact ⟨le_close _ _ _, (valid_iff _ _ _).mp he⟩
    · contradiction
  · rintro y ⟨hxy, hb, hy⟩
    have a : mass y ≤ mass w := mass_mono (fun i ↦ (hb i).le)
    have b := close_sat (mass w) hy hxy (by omega)
    have c := close_safe (mass w) hy hxy
    have e := (valid_iff R w _).mpr ⟨fun i ↦ (c i).trans_lt (hb i), b⟩
    exact ⟨_, by simp only [solve, runSteps_eq, e, if_true], c⟩

end Fold72
