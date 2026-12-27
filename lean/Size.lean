import Enumerate
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Lattice.Fold

/-! # Exact graph cardinality and oracle-call bounds from the short domains -/
namespace Fold72

variable {n : ℕ}

def K (n : ℕ) := 2*(n+1)
def L (n : ℕ) := 5*(n+1)
def Q (n : ℕ) := K n * L n
def P (n : ℕ) := (n+1)^2 + 2*n
def V (n : ℕ) := 2 + Q n
def E (n : ℕ) := Q n + P n * L n ^ 2 + 2*K n

theorem coord_card (n : ℕ) : Fintype.card (Coord n) = K n := by
  simp only [Coord, I, Fintype.card_sum, Fintype.card_fin, K]
  omega

theorem mass_width (H : Mat n) : mass (width H) ≤ Q n := by
  have h := Finset.sum_le_card_nsmul Finset.univ (width H) (L n)
    (fun i _ ↦ width_bound H i)
  simpa only [mass, Finset.card_univ, coord_card, nsmul_eq_mul, Nat.cast_id, Q] using h

theorem mass_pin (H : Mat n) (p : Coord n → Option ℕ) : mass (capPin (width H) p) ≤ Q n := by
  apply le_trans _ (mass_width H)
  apply mass_mono
  intro i
  cases e : p i <;> simp [capPin,e]

theorem scan_length (H : Mat n) (z : Index n) :
    (branchList (width H) z).length ≤ Q n := by
  have h := branch_bound (w := width H) (z := z) (L := L n) (width_bound H)
  rw [coord_card] at h
  exact h

theorem filter_count (k : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ((List.range k).filter (fun i ↦ decide (p i))).length =
      ∑ i ∈ Finset.range k, if p i then 1 else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih, Finset.sum_range_succ]
    by_cases h : p k <;> simp [h]

theorem flat_count {D : Type} (k : ℕ) (g : ℕ → List D) :
    ((List.range k).flatMap g).length = ∑ i ∈ Finset.range k, (g i).length := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih, Finset.sum_range_succ]
    simp

theorem bad_count {C : Type} (w : C → ℕ) (a b : C) (bad : ℕ → ℕ → Prop)
    [DecidableRel bad] :
    (forbid w a b bad).length =
      ∑ p ∈ Finset.range (w a), ∑ q ∈ Finset.range (w b), if bad p q then 1 else 0 := by
  rw [forbid, flat_count]
  apply Finset.sum_congr rfl
  intro p _
  rw [List.length_map]
  exact filter_count _ (bad p)

theorem cell_length (H : Mat n) (i j : I n) :
    (upper H i j ++ lower H i j).length ≤ L n ^ 2 := by
  rw [List.length_append, upper, lower, bad_count, bad_count]
  rw [Finset.sum_comm (s := Finset.range (width H (.inr j))), ← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ _p ∈ Finset.range (width H (.inl i)),
          ∑ _q ∈ Finset.range (width H (.inr j)), (1 : ℕ) := by
      apply Finset.sum_le_sum
      intro p _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro q _
      split_ifs <;> omega
    _ = width H (.inl i) * width H (.inr j) := by simp
    _ ≤ L n ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul (width_bound H _) (width_bound H _)

theorem rules_length (H : Mat n) : (rules H).length ≤ P n * L n ^ 2 := by
  have small : ∀ a b bad [DecidableRel bad],
      (forbid (width H) a b bad).length ≤ L n ^ 2 := by
    intro a b bad inst
    rw [pow_two]
    exact (forbid_bound _ a b bad).trans (Nat.mul_le_mul (width_bound H _) (width_bound H _))
  have r₁ : ∀ i : Fin n, (armEdges H i).length ≤ L n ^ 2 := fun i ↦ small _ _ _
  have r₂ : ∀ i : Fin n, (legEdges H i).length ≤ L n ^ 2 := fun i ↦ small _ _ _
  have r₃ : ∀ i, ((List.finRange (n+1)).flatMap
      fun j ↦ upper H i j ++ lower H i j).length ≤ (n+1)*L n^2 := by
    intro i
    simpa only [List.length_finRange] using
      (flat_bound (l := List.finRange (n+1)) (g := fun j ↦ upper H i j ++ lower H i j)
        (cell_length H i))
  rw [rules, List.length_append, List.length_append]
  apply le_trans (Nat.add_le_add (flat_bound r₁) (Nat.add_le_add (flat_bound r₂) (flat_bound r₃)))
  simp only [List.length_finRange, P]
  exact le_of_eq (by ring)

theorem graph_bound (H : Mat n) :
    (2 + mass (width H) ≤ V n) ∧
    mass (width H) + (rules H).length + 2*K n ≤ E n := by
  have h := mass_width H
  have h' := rules_length H
  unfold V E
  omega

end Fold72
