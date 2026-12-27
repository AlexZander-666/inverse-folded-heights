import Size

/-! # Bounds in actual binary width, with the whole matrix as input -/
namespace Fold72
variable {n : ℕ}

def digits (x : ℕ) := x.log2 + 1
def top (H : Mat n) := Finset.univ.sup fun i ↦ Finset.univ.sup (H i)
def W (H : Mat n) := 1 + digits (n+1) + digits (top H)
def inputBits (H : Mat n) := digits (n+1) + ∑ i, ∑ j, digits (H i j)
def U (H : Mat n) := (n+1) * (top H + 2)

theorem cell_le (H : Mat n) (i j : I n) : H i j ≤ top H :=
  (Finset.le_sup (f := H i) (Finset.mem_univ j)).trans
    (Finset.le_sup (f := fun i ↦ Finset.univ.sup (H i)) (Finset.mem_univ i))

theorem top_attained (H : Mat n) : ∃ i j, top H = H i j := by
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_mem_eq_sup Finset.univ_nonempty
    (fun i ↦ Finset.univ.sup (H i))
  obtain ⟨j,_,hj⟩ := Finset.univ.exists_mem_eq_sup Finset.univ_nonempty (H i)
  exact ⟨i,j,hi.trans hj⟩

theorem input_bounds (H : Mat n) :
    (n+1)^2 ≤ inputBits H ∧ W H ≤ inputBits H + 1 := by
  constructor
  · have h : (∑ _i : I n, ∑ _j : I n, (1 : ℕ)) ≤ ∑ i, ∑ j, digits (H i j) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ Nat.le_add_left _ _
    simp only [Finset.sum_const, Finset.card_univ, I, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_id, Nat.mul_one] at h
    rw [pow_two]
    exact h.trans (Nat.le_add_left _ _)
  · obtain ⟨i,j,h⟩ := top_attained H
    have a : digits (H i j) ≤ ∑ k, digits (H i k) :=
      Finset.single_le_sum (f := fun k ↦ digits (H i k)) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    have b : (∑ k, digits (H i k)) ≤ ∑ r, ∑ k, digits (H r k) :=
      Finset.single_le_sum (f := fun r ↦ ∑ k, digits (H r k))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    unfold W inputBits
    rw [h]; omega

theorem a_end (H : Mat n) (i : I n) : aLo H i ≤ aHi H i ∧ aHi H i ≤ U H :=
  ⟨Nat.mul_le_mul_left _ (Nat.sub_le _ _),
   Nat.mul_le_mul_left _ ((cell_le H i (Fin.last n)).trans (Nat.le_add_right _ _))⟩

theorem b_end (H : Mat n) (pos : 0 < H (Fin.last n) (Fin.last n)) (j : I n) :
    bLo H j ≤ bHi H j ∧ bHi H j ≤ U H := by
  unfold bLo bHi U
  split
  · unfold period
    refine ⟨Nat.zero_le _,?_⟩
    rw [Nat.mul_comm 2]
    apply Nat.mul_le_mul_left
    omega
  · have h := cell_le H (Fin.last n) j
    constructor <;> apply Nat.mul_le_mul_left <;> omega

theorem double_bound (H : Mat n) : 2*U H < 2^(W H + 2) := by
  have a : n+1 < 2^digits (n+1) := Nat.lt_log2_self
  have b : top H < 2^digits (top H) := Nat.lt_log2_self
  have h : top H + 2 ≤ 4*2^digits (top H) := by omega
  unfold U W
  calc
    _ < 2 * (2 ^ digits (n+1) * (4 * 2 ^ digits (top H))) := by
      exact Nat.mul_lt_mul_of_pos_left
        (Nat.mul_lt_mul_of_lt_of_le a h (by omega)) Nat.zero_lt_two
    _ = _ := by simp only [Nat.pow_add]; ring

theorem bits_small {x : ℕ} (H : Mat n) (hx : x ≤ 2*U H) : digits x ≤ W H + 2 := by
  by_cases h : x = 0
  · subst x; simp [digits]
  exact (Nat.log2_lt h).mpr (hx.trans_lt (double_bound H))

theorem restored_width {H : Mat n} {c : Ticket n} (h : Legal H c) (i : I n) :
    digits ((recover H c).1 i) ≤ W H + 2 ∧ digits ((recover H c).2 i) ≤ W H + 2 ∧
    digits c.2 ≤ W H + 2 := by
  have hc := read_ok h.1
  have pos : 0 < H (Fin.last n) (Fin.last n) := by
    rw [hc.1.2.2]; omega
  have armLt (k : I n) := (a_window hc k).2.trans_le (a_end H k).2
  have legLt := (b_window hc i).2.trans_le (b_end H pos i).2
  have bound := ((limit_iff _ _).mp h.2).trans (armLt (Fin.last n)).le
  have sh := (h.2.trans (Nat.div_le_self _ _)).trans (armLt (Fin.last n)).le
  have a := armLt i
  simp only [recover, restore]
  refine ⟨bits_small H ?_,bits_small H ?_,bits_small H ?_⟩ <;> omega

theorem original_width {H : Mat n} {x : Pair n} (h : Original H x) (i : I n) :
    digits (x.1 i) ≤ W H + 2 ∧ digits (x.2 i) ≤ W H + 2 := by
  have r := restored_width (pack_ok h) i
  rw [recover_pack h] at r
  exact ⟨r.1,r.2.1⟩

end Fold72
