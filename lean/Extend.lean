import Closure
import Mathlib.Order.PiLex
import Mathlib.Order.WellFounded
import Mathlib.Data.Finset.Sort

/-! # Exact partial assignments and minimum common extension -/
namespace Fold72

variable {C : Type} [Fintype C] [LinearOrder C]

def Target (R : List (Rule C)) (w z : C → ℕ) := InBox w z ∧ Sat R z
def Agrees (p : C → Option ℕ) (z : C → ℕ) := ∀ i t, p i = some t → z i = t

def floorPin (p : C → Option ℕ) (i : C) := (p i).getD 0

def capPin (w : C → ℕ) (p : C → Option ℕ) (i : C) :=
  match p i with
  | none => w i
  | some t => min (w i) (t+1)

def extend (R : List (Rule C)) (w : C → ℕ) (p : C → Option ℕ) :=
  solve R (capPin w p) (floorPin p)

omit [Fintype C] [LinearOrder C] in
theorem allowed_pin (R : List (Rule C)) (w : C → ℕ) (p : C → Option ℕ) (z : C → ℕ) :
    Allowed R (capPin w p) (floorPin p) z ↔ Target R w z ∧ Agrees p z := by
  constructor
  · rintro ⟨hl,hu,hs⟩
    refine ⟨⟨fun i ↦ ?_, hs⟩, ?_⟩
    · have h := hu i
      cases e : p i <;> simp only [capPin, e, lt_min_iff] at h <;> tauto
    · intro i t e
      have a := hl i
      have b := hu i
      simp only [floorPin, capPin, e, Option.getD_some, lt_min_iff] at a b
      omega
  · rintro ⟨⟨hb,hs⟩, hp⟩
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, hs⟩
    · cases e : p i with
      | none => simp [floorPin,e]
      | some t => simp [floorPin,e,hp i t e]
    · have b := hb i
      cases e : p i with
      | none => simpa only [capPin,e] using b
      | some t =>
        have := hp i t e
        simp only [capPin, e, lt_min_iff]
        exact ⟨b, by omega⟩

theorem extend_best (R : List (Rule C)) (w : C → ℕ) (p : C → Option ℕ) :
    Best (fun z ↦ Target R w z ∧ Agrees p z) (· ≤ ·) (extend R w p) := by
  have h := solve_best R (capPin w p) (floorPin p)
  exact ⟨fun x hx ↦ (allowed_pin R w p x).mp (h.sound x hx),
    fun y hy ↦ h.least y ((allowed_pin R w p y).mpr hy)⟩

def first (R : List (Rule C)) (w : C → ℕ) := extend R w (fun _ ↦ none)

theorem first_best (R : List (Rule C)) (w : C → ℕ) :
    Best (Target R w) (fun x y ↦ toLex x ≤ toLex y) (first R w) := by
  have h := extend_best R w (fun _ ↦ none)
  constructor
  · intro z hz
    exact (h.sound z hz).1
  · intro y hy
    obtain ⟨x,hx,le⟩ := h.least y ⟨hy, by simp [Agrees]⟩
    exact ⟨x,hx,Pi.toLex_monotone le⟩

def pin (z : C → ℕ) (b : C × ℕ) (i : C) : Option ℕ :=
  if i < b.1 then some (z i) else if i = b.1 then some b.2 else none

omit [Fintype C] in
theorem pin_iff (z : C → ℕ) (b : C × ℕ) (x : C → ℕ) :
    Agrees (pin z b) x ↔ (∀ i, i < b.1 → x i = z i) ∧ x b.1 = b.2 := by
  constructor
  · intro h
    exact ⟨fun i hi ↦ h _ _ (by simp [pin,hi]), h _ _ (by simp [pin])⟩
  · rintro ⟨h,e⟩ i t hp
    unfold pin at hp
    split at hp
    next hi => exact (h i hi).trans (Option.some.inj hp)
    next =>
      split at hp
      next he => subst i; exact e.trans (Option.some.inj hp)
      · contradiction

def branchList (w z : C → ℕ) : List (C × ℕ) :=
  (Finset.univ.sort (· ≥ ·)).flatMap fun i ↦
    ((List.range (w i)).filter fun t ↦ decide (z i < t)).map (fun t ↦ (i,t))

def earlier (a b : C × ℕ) : Prop :=
  b.1 < a.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

theorem mem_branch (w z : C → ℕ) (b : C × ℕ) :
    b ∈ branchList w z ↔ z b.1 < b.2 ∧ b.2 < w b.1 := by
  rcases b with ⟨i,t⟩
  simp [branchList, and_comm]

theorem sorted_branches (w z : C → ℕ) : (branchList w z).Pairwise earlier := by
  rw [branchList, List.pairwise_flatMap]
  constructor
  · intro i _
    rw [List.pairwise_map]
    apply List.Pairwise.imp _ (List.pairwise_lt_range.filter _)
    intro a b h
    exact Or.inr ⟨rfl,h⟩
  · apply List.Pairwise.imp _ (Finset.sortedGT_sort (Finset.univ : Finset C)).pairwise
    intro i j hij a ha b hb
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hb
    exact Or.inl hij

omit [Fintype C] in
theorem branch_lt {z x y : C → ℕ} {a b : C × ℕ} (ha : Agrees (pin z a) x)
    (hb : Agrees (pin z b) y) (h : earlier a b) (inc : z b.1 < b.2) :
    toLex x < toLex y := by
  obtain ⟨xa,ea⟩ := (pin_iff z a x).mp ha
  obtain ⟨yb,eb⟩ := (pin_iff z b y).mp hb
  rcases h with hlt | ⟨eq,lt⟩
  · exact ⟨b.1, fun i hi ↦ (xa i (hi.trans hlt)).trans (yb i hi).symm,
      by change x b.1 < y b.1; rw [xa _ hlt, eb]; exact inc⟩
  · exact ⟨b.1, fun i hi ↦ (xa i (by rw [eq]; exact hi)).trans (yb i hi).symm,
      by change x b.1 < y b.1; rw [eb, ← eq, ea]; exact lt⟩

end Fold72
