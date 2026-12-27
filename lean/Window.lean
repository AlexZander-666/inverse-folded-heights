import Normalize

/-! # Uniform short windows. The subtraction of two heights is never truncated early. -/
namespace Fold72

abbrev Coord (n : ℕ) := I n ⊕ I n
abbrev Index (n : ℕ) := Coord n → ℕ

variable {n : ℕ}

def aLo (H : Mat n) (i : I n) := (n+1)*(H i (Fin.last n) - 4)
def aHi (H : Mat n) (i : I n) := (n+1)*H i (Fin.last n)
def bLo (H : Mat n) (j : I n) :=
  if j = Fin.last n then 0 else
    (n+1)*(H (Fin.last n) j - (H (Fin.last n) (Fin.last n) + 2))
def bHi (H : Mat n) (j : I n) :=
  if j = Fin.last n then period n else
    (n+1)*(H (Fin.last n) j + 3 - H (Fin.last n) (Fin.last n))

def width (H : Mat n) : Coord n → ℕ :=
  Sum.elim (fun i ↦ aHi H i - aLo H i) (fun j ↦ bHi H j - bLo H j)

theorem mul_window {x a b : ℕ} (ha : a ≤ x/(n+1)) (hb : x/(n+1) < b) :
    (n+1)*a ≤ x ∧ x < (n+1)*b := by
  constructor
  · rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le (Nat.succ_pos n)).mp ha
  · rw [Nat.mul_comm]; exact (Nat.div_lt_iff_lt_mul (Nat.succ_pos n)).mp hb

theorem a_window {H : Mat n} {x : Pair n} (hx : Canon H x) (i : I n) :
    aLo H i ≤ x.1 i ∧ x.1 i < aHi H i := by
  have e := hx.1.2.2 i (Fin.last n)
  have a := f_bounds (Fin.last n) (x.1 i)
  have b := f_bounds i (x.2 (Fin.last n))
  have small : x.2 (Fin.last n) / (n+1) < 2 :=
    (Nat.div_lt_iff_lt_mul (Nat.succ_pos n)).mpr hx.2
  unfold aLo aHi
  have h0 : 0 ≤ x.1 i / (n+1) := Nat.zero_le _
  apply mul_window <;> omega

theorem b_window {H : Mat n} {x : Pair n} (hx : Canon H x) (j : I n) :
    bLo H j ≤ x.2 j ∧ x.2 j < bHi H j := by
  by_cases h : j = Fin.last n
  · subst j
    simpa only [bLo, bHi, if_true] using And.intro (Nat.zero_le _) hx.2
  simp only [bLo, bHi, if_neg h]
  have e := hx.1.2.2 (Fin.last n) j
  have e' := hx.1.2.2 (Fin.last n) (Fin.last n)
  have a := f_bounds j (x.1 (Fin.last n))
  have a' := f_bounds (Fin.last n) (x.1 (Fin.last n))
  have b := f_bounds (Fin.last n) (x.2 j)
  have small := last_small hx.2
  have h0 : 0 ≤ x.2 j / (n+1) := Nat.zero_le _
  apply mul_window <;> omega

theorem width_a (H : Mat n) (i : I n) : width H (.inl i) ≤ 4*(n+1) := by
  simp only [width, Sum.elim_inl, aHi, aLo, ← Nat.mul_sub]
  rw [Nat.mul_comm 4]
  apply Nat.mul_le_mul_left
  omega

theorem width_b (H : Mat n) (j : I n) : width H (.inr j) ≤ 5*(n+1) := by
  by_cases h : j = Fin.last n
  · simp only [width, Sum.elim_inr, bLo, bHi, if_pos h, period]
    omega
  simp only [width, Sum.elim_inr, bLo, bHi, if_neg h, ← Nat.mul_sub]
  rw [Nat.mul_comm 5]
  apply Nat.mul_le_mul_left
  omega

theorem width_bound (H : Mat n) (c : Coord n) : width H c ≤ 5*(n+1) := by
  cases c with
  | inl i => have := width_a H i; omega
  | inr j => exact width_b H j

def InBox {ι : Type} (w z : ι → ℕ) : Prop := ∀ c, z c < w c

def code (H : Mat n) (x : Pair n) : Index n :=
  Sum.elim (fun i ↦ x.1 i - aLo H i) (fun j ↦ bHi H j - 1 - x.2 j)

def arm (H : Mat n) (i : I n) (p : ℕ) := aLo H i + p
def leg (H : Mat n) (j : I n) (q : ℕ) := bHi H j - 1 - q

def readPair (H : Mat n) (z : Index n) : Pair n :=
  (fun i ↦ arm H i (z (.inl i)), fun j ↦ leg H j (z (.inr j)))

theorem code_box {H : Mat n} {x : Pair n} (hx : Canon H x) :
    InBox (width H) (code H x) := by
  rintro (i|j)
  · have h := a_window hx i
    simp only [code, width, Sum.elim_inl]
    omega
  · have h := b_window hx j
    simp only [code, width, Sum.elim_inr]
    omega

theorem read_code {H : Mat n} {x : Pair n} (hx : Canon H x) :
    readPair H (code H x) = x := by
  apply Prod.ext
  · funext i
    have h := a_window hx i
    simp only [readPair, arm, code, Sum.elim_inl]
    omega
  · funext j
    have h := b_window hx j
    simp only [readPair, leg, code, Sum.elim_inr]
    omega

theorem code_read {H : Mat n} {z : Index n} (hz : InBox (width H) z) :
    code H (readPair H z) = z := by
  funext c
  cases c with
  | inl i => simp [readPair, arm, code]
  | inr j =>
    have h := hz (.inr j)
    simp only [width, Sum.elim_inr] at h
    simp only [code, Sum.elim_inr, readPair, leg]
    omega

theorem read_last {H : Mat n} {z : Index n} (hz : InBox (width H) z) :
    (readPair H z).2 (Fin.last n) < period n := by
  have h := hz (.inr (Fin.last n))
  simp only [width, Sum.elim_inr, bHi, bLo, if_true] at h
  simp only [readPair, leg, bHi, if_true]
  omega

theorem empty_window {H : Mat n} (he : ∃ c, width H c = 0) :
    ¬ ∃ x, Original H x := by
  rintro ⟨x, hx⟩
  obtain ⟨c, hc⟩ := he
  have h := code_box (norm_canon ((original_iff H x).mp hx)) c
  rw [hc] at h
  exact (Nat.not_lt_zero _) h

end Fold72
