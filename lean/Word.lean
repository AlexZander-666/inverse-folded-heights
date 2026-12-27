import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fin.SuccPred
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Folding a single strip
Dimension is n+1. Cell and step numbers start at zero. The raw word is defined
pointwise before counting. The binary computation does not build a long prefix. -/

namespace Fold72
abbrev I (n : ℕ) := Fin (n+1)
abbrev Vec (n : ℕ) := I n → ℕ
abbrev Pair (n : ℕ) := Vec n × Vec n
abbrev Mat (n : ℕ) := I n → I n → ℕ

/-- The descending block n,...,0 followed by the ascending block 0,...,n. -/
def letter (n t : ℕ) : ℕ :=
  if t / (n+1) % 2 = 0 then n - t % (n+1) else t % (n+1)

/-- Literal prefix count. -/
def count {n : ℕ} (k : I n) (u : ℕ) : ℕ :=
  ∑ t ∈ Finset.range u, if letter n t = k.val then 1 else 0

/-- Block decomposition for binary arithmetic. -/
def f {n : ℕ} (k : I n) (u : ℕ) : ℕ :=
  let q := u / (n+1)
  let r := u % (n+1)
  let pos := if q % 2 = 0 then n - k.val else k.val
  q + if pos < r then 1 else 0

variable {n : ℕ}

theorem f_succ (k : I n) (u : ℕ) :
    f k (u+1) = f k u + if letter n u = k.val then 1 else 0 := by
  have hk := k.isLt
  have hu := Nat.mod_add_div u (n+1)
  have hr : u % (n+1) < n+1 := Nat.mod_lt u (Nat.succ_pos n)
  by_cases h : u % (n+1) = n
  · have e : u+1 = (n+1) * (u/(n+1)+1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    have a : (u+1)/(n+1) = u/(n+1)+1 := by
      rw [e, Nat.mul_div_cancel_left _ (Nat.succ_pos n)]
    have b : (u+1)%(n+1) = 0 := by rw [e, Nat.mul_mod_right]
    unfold f letter
    simp only [a, b, h, Nat.not_lt_zero, if_false]
    split_ifs <;> omega
  · have a : (u+1)/(n+1) = u/(n+1) := by
      apply Nat.div_eq_of_lt_le
      · rw [Nat.mul_comm]; omega
      · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (u/(n+1))]; omega
    have b : (u+1)%(n+1) = u%(n+1)+1 := by
      rw [Nat.mod_eq_sub_mul_div, a]; omega
    unfold f letter
    simp only [a, b]
    split_ifs <;> omega

theorem count_eq (k : I n) (u : ℕ) : count k u = f k u := by
  induction u with
  | zero => simp [count, f]
  | succ t ih =>
    unfold count at *
    rw [Finset.sum_range_succ, ih, f_succ]

theorem mono_f (k : I n) : Monotone (f k) := by
  apply monotone_nat_of_le_succ
  intro t
  rw [f_succ]
  exact Nat.le_add_right _ _

theorem f_bounds (k : I n) (u : ℕ) :
    u/(n+1) ≤ f k u ∧ f k u ≤ u/(n+1)+1 := by
  simp only [f]
  split_ifs <;> omega

def period (n : ℕ) := 2*(n+1)

theorem per_pos (n : ℕ) : 0 < period n := by unfold period; omega

theorem f_cycle (k : I n) (u t : ℕ) :
    f k (u + period n * t) = f k u + 2*t := by
  have eh : period n * t = (n+1) * (2*t) := by unfold period; ring
  have h : (u / (n+1) + 2*t) % 2 = u/(n+1)%2 := by omega
  simp only [f, eh, Nat.add_mul_div_left _ _ (Nat.succ_pos n), Nat.add_mul_mod_self_left, h, Nat.succ_eq_add_one]
  omega

theorem last_small {u : ℕ} (hu : u < period n) : f (Fin.last n) u ≤ 1 := by
  have h : u/(n+1) < 2 := (Nat.div_lt_iff_lt_mul (Nat.succ_pos n)).2 hu
  have h' : u % (n+1) < n+1 := Nat.mod_lt u (Nat.succ_pos n)
  simp only [f]
  simp only [Fin.val_last]
  split_ifs <;> omega

end Fold72
