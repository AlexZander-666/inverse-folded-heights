import Word

/-! # Original matrix, canonical representatives, and the exact shift interval -/
namespace Fold72

variable {n : ℕ}

/-- Matrix with the original, literal folding convention. -/
def Original (H : Mat n) (x : Pair n) : Prop :=
  Antitone x.1 ∧ Antitone x.2 ∧
    ∀ i j, H i j = 1 + count j (x.1 i) + count i (x.2 j)

def Solution (H : Mat n) (x : Pair n) : Prop :=
  Antitone x.1 ∧ Antitone x.2 ∧ ∀ i j, H i j = 1 + f j (x.1 i) + f i (x.2 j)

theorem original_iff (H : Mat n) (x : Pair n) :
    Original H x ↔ Solution H x := by simp only [Original, Solution, count_eq]

def Canon (H : Mat n) (x : Pair n) : Prop :=
  Solution H x ∧ x.2 (Fin.last n) < period n

def shift (x : Pair n) := x.2 (Fin.last n) / period n

def limit (x : Pair n) := x.1 (Fin.last n) / period n

def norm (x : Pair n) : Pair n :=
  (fun i ↦ x.1 i + period n * shift x, fun j ↦ x.2 j - period n * shift x)

def restore (x : Pair n) (t : ℕ) : Pair n :=
  (fun i ↦ x.1 i - period n * t, fun j ↦ x.2 j + period n * t)

theorem limit_iff (x : Pair n) (t : ℕ) :
    t ≤ limit x ↔ period n * t ≤ x.1 (Fin.last n) := by
  rw [limit, Nat.le_div_iff_mul_le (per_pos n), Nat.mul_comm]

theorem f_remove (k : I n) {u t : ℕ} (h : period n * t ≤ u) :
    f k (u - period n * t) + 2*t = f k u := by
  rw [← f_cycle, Nat.sub_add_cancel h]

theorem shift_le {x : Pair n} (hb : Antitone x.2) (j : I n) :
    period n * shift x ≤ x.2 j :=
  (Nat.mul_div_le _ _).trans (hb (Fin.le_last j))

theorem norm_canon {H : Mat n} {x : Pair n} (hx : Solution H x) :
    Canon H (norm x) := by
  rcases hx with ⟨ha, hb, he⟩
  refine ⟨⟨fun _ _ h ↦ Nat.add_le_add_right (ha h) _,
    fun _ _ h ↦ Nat.sub_le_sub_right (hb h) _, ?_⟩, ?_⟩
  · intro i j
    simp only [norm, f_cycle]
    have e := f_remove i (shift_le hb j)
    rw [he i j]
    omega
  · simp only [norm, shift, ← Nat.mod_eq_sub_mul_div]
    exact Nat.mod_lt _ (per_pos n)

theorem norm_limit (x : Pair n) : shift x ≤ limit (norm x) := by
  rw [limit_iff]
  exact Nat.le_add_left _ _

theorem restore_norm {x : Pair n} (hb : Antitone x.2) :
    restore (norm x) (shift x) = x := by
  apply Prod.ext
  · funext i
    exact Nat.add_sub_cancel _ _
  · funext j
    exact Nat.sub_add_cancel (shift_le hb j)

theorem restore_sol {H : Mat n} {x : Pair n} {t : ℕ} (hx : Canon H x) (ht : t ≤ limit x) :
    Solution H (restore x t) := by
  rcases hx with ⟨⟨ha, hb, he⟩, _⟩
  refine ⟨fun _ _ h ↦ Nat.sub_le_sub_right (ha h) _,
    fun _ _ h ↦ Nat.add_le_add_right (hb h) _, ?_⟩
  intro i j
  have sub := ((limit_iff x t).mp ht).trans (ha (Fin.le_last i))
  have e := f_remove j sub
  simp only [restore, f_cycle]
  rw [he i j]
  omega

theorem restore_shift {H : Mat n} {x : Pair n} (hx : Canon H x) (t : ℕ) :
    shift (restore x t) = t := by
  simp only [shift, restore, Nat.add_mul_div_left _ _ (per_pos n),
    Nat.div_eq_of_lt hx.2, Nat.zero_add]

theorem norm_restore {H : Mat n} {x : Pair n} {t : ℕ} (hx : Canon H x) (ht : t ≤ limit x) :
    norm (restore x t) = x := by
  simp only [norm, restore_shift hx]
  apply Prod.ext
  · funext i
    exact Nat.sub_add_cancel (((limit_iff x t).mp ht).trans (hx.1.1 (Fin.le_last i)))
  · funext j
    exact Nat.add_sub_cancel _ _

/-- Lossless and unique shift representation, including the empty fiber. -/
def orbitEquiv (H : Mat n) :
    {x : Pair n // Original H x} ≃
      {c : Pair n × ℕ // Canon H c.1 ∧ c.2 ≤ limit c.1} where
  toFun x := ⟨(norm x.val, shift x.val), norm_canon ((original_iff H _).mp x.property),
    norm_limit _⟩
  invFun c := ⟨restore c.val.1 c.val.2, (original_iff H _).mpr
    (restore_sol c.property.1 c.property.2)⟩
  left_inv x := Subtype.ext (restore_norm x.property.2.1)
  right_inv c := Subtype.ext (Prod.ext (norm_restore c.property.1 c.property.2)
    (restore_shift c.property.1 _))

end Fold72
