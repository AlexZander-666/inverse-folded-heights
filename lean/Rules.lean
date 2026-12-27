import Window

/-! # Threshold chains and compilation of a monotone forbidden rectangle -/
namespace Fold72

/-- A rule represents the edge [index src ≥ level] → [index dst ≥ need]. -/
structure Rule (C : Type) where
  src : C
  level : ℕ
  dst : C
  need : ℕ

variable {C D : Type}

def Rule.ok (e : Rule C) (z : C → ℕ) : Prop := e.level ≤ z e.src → e.need ≤ z e.dst

def Sat (R : List (Rule C)) (z : C → ℕ) : Prop := ∀ e ∈ R, e.ok z

/-- A Boolean chain with the two sentinels; it is false beyond the upper sentinel. -/
def Chain (w : C → ℕ) (T : C → ℕ → Prop) : Prop :=
  (∀ i, T i 0) ∧ (∀ i, ¬ T i (w i)) ∧ (∀ i, ∀ k, T i (k+1) → T i k)

def bitsOf (z : C → ℕ) (i : C) (k : ℕ) : Prop := k ≤ z i

theorem chain_bits {w z : C → ℕ} (h : InBox w z) : Chain w (bitsOf z) := by
  refine ⟨fun _ ↦ Nat.zero_le _, fun i ↦ Nat.not_le.mpr (h i), ?_⟩
  intro i k hk
  exact Nat.le_of_succ_le hk

theorem chain_cut {w : C → ℕ} {T : C → ℕ → Prop} (h : Chain w T) :
    ∃! z, InBox w z ∧ T = bitsOf z := by
  classical
  have ex : ∀ i, ∃ t, ¬ T i t := fun i ↦ ⟨w i, h.2.1 i⟩
  let a := fun i ↦ Nat.find (ex i)
  have hz (i : C) : 0 < a i := by
    have e : ¬ T i (a i) := Nat.find_spec (ex i)
    by_contra hn
    have e0 : a i = 0 := by omega
    rw [e0] at e
    exact e (h.1 i)
  have he (i : C) (t : ℕ) : T i t ↔ t < a i := by
    constructor
    · intro hi
      by_contra hn
      have e : a i ≤ t := Nat.le_of_not_gt hn
      have back : ∀ k ≤ t, T i k := by
        intro k hk
        induction hk using Nat.decreasingInduction with
        | self => exact hi
        | of_succ k _ ih => exact h.2.2 i k ih
      exact Nat.find_spec (ex i) (back (a i) e)
    · intro ht
      by_contra hn
      exact (Nat.not_le.mpr ht) (Nat.find_min' (ex i) hn)
  let z := fun i ↦ a i - 1
  have hb : InBox w z := by
    intro i
    have hu : a i ≤ w i := Nat.find_min' (ex i) (h.2.1 i)
    have := hz i
    unfold z
    omega
  have eq : T = bitsOf z := by
    funext i k
    apply propext
    rw [he]
    have := hz i
    unfold bitsOf z
    omega
  refine ⟨z, ⟨hb, eq⟩, ?_⟩
  rintro y ⟨_, hy⟩
  funext i
  have h₁ := (he i (y i)).mp (by rw [hy]; exact le_rfl)
  have h₂ : T i (z i) := by rw [eq]; exact le_rfl
  rw [hy] at h₂
  exact le_antisymm (Nat.le_sub_one_of_lt h₁) h₂

/-- Every bad pair (p,q) forbids the full quadrant z[a] ≥ p, z[b] ≤ q. -/
def forbid (w : C → ℕ) (a b : C) (bad : ℕ → ℕ → Prop) [DecidableRel bad] :
    List (Rule C) :=
  (List.range (w a)).flatMap fun p ↦
    ((List.range (w b)).filter fun q ↦ decide (bad p q)).map fun q ↦ ⟨a,p,b,q+1⟩

theorem forbid_iff {w z : C → ℕ} (hz : InBox w z) (a b : C) (bad : ℕ → ℕ → Prop)
    [DecidableRel bad]
    (hm : ∀ p q r s, bad p q → p ≤ r → s ≤ q → bad r s) :
    Sat (forbid w a b bad) z ↔ ¬ bad (z a) (z b) := by
  simp only [Sat, forbid, List.forall_mem_flatMap, List.mem_range, List.forall_mem_map,
    List.forall_mem_filter, decide_eq_true_eq, Rule.ok]
  constructor
  · intro h hv
    exact (Nat.lt_irrefl _) (h (z a) (hz a) (z b) (hz b) hv le_rfl)
  · intro h p _ q _ hv hp
    by_contra hq
    exact h (hm p q (z a) (z b) hv hp (by omega))

theorem sat_append (R S : List (Rule C)) (z : C → ℕ) :
    Sat (R ++ S) z ↔ Sat R z ∧ Sat S z := List.forall_mem_append

theorem sat_flat (l : List D) (r : D → List (Rule C)) (z : C → ℕ) :
    Sat (l.flatMap r) z ↔ ∀ d ∈ l, Sat (r d) z := List.forall_mem_flatMap

theorem flat_bound {l : List D} {g : D → List C} {k : ℕ}
    (h : ∀ i, (g i).length ≤ k) : (l.flatMap g).length ≤ l.length * k := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have := h i
    omega

theorem forbid_bound (w : C → ℕ) (a b : C) (bad : ℕ → ℕ → Prop) [DecidableRel bad] :
    (forbid w a b bad).length ≤ w a * w b := by
  unfold forbid
  apply le_trans (flat_bound (k := w b) ?_)
  · simp
  · intro p
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans (by simp)

end Fold72
