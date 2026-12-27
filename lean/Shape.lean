import Enumerate
import Mathlib.Order.Interval.Finset.Fin

/-! # Recovering the actual Ferrers diagram from the binary arm and leg output

Rows below are zero-indexed and extended by zeros. The column-length convention is
characterized by membership of each cell below the Durfee square. -/
namespace Fold72
namespace Shape

variable {n : ℕ}

structure Partition (n : ℕ) where
  row : ℕ → ℕ
  mono : Antitone row
  ends : ∃ k, row k = 0
  square : n+1 ≤ row n
  below : row (n+1) ≤ n+1

theorem tail_empty (p : Partition n) (j : I n) : ∃ k, p.row (n+1+k) ≤ j.val := by
  obtain ⟨k,hk⟩ := p.ends
  exact ⟨k,(p.mono (Nat.le_add_left _ _)).trans (by rw [hk]; exact Nat.zero_le _)⟩

def legs (p : Partition n) (j : I n) := Nat.find (tail_empty p j)

theorem leg_cell (p : Partition n) (j : I n) (k : ℕ) :
    k < legs p j ↔ j.val < p.row (n+1+k) := by
  constructor
  · exact fun h ↦ lt_of_not_ge (Nat.find_min (tail_empty p j) h)
  · intro h
    by_contra hn
    have le : legs p j ≤ k := le_of_not_gt hn
    exact h.not_ge ((p.mono (Nat.add_le_add_left le _)).trans (Nat.find_spec (tail_empty p j)))

def extract (p : Partition n) : Pair n := (fun i ↦ p.row i.val - (n+1),legs p)

theorem extract_sorted (p : Partition n) :
    Antitone (extract p).1 ∧ Antitone (extract p).2 := by
  constructor
  · intro a b h
    exact Nat.sub_le_sub_right (p.mono h) _
  · intro a b h
    exact Nat.find_min' (tail_empty p b) ((Nat.find_spec (tail_empty p a)).trans h)

def tailRows (b : Vec n) (k : ℕ) := (Finset.univ.filter (fun j ↦ k < b j)).card

def render (x : Pair n) (i : ℕ) :=
  if h : i < n+1 then n+1 + x.1 ⟨i,h⟩ else tailRows x.2 (i-(n+1))

theorem tail_bound (b : Vec n) (k : ℕ) : tailRows b k ≤ n+1 := by
  simpa only [tailRows,I,Fintype.card_fin] using
    (Finset.card_le_univ (Finset.univ.filter (fun j ↦ k < b j)))

theorem tail_cell {b : Vec n} (hb : Antitone b) (j : I n) (k : ℕ) :
    j.val < tailRows b k ↔ k < b j := by
  constructor
  · intro h
    by_contra hn
    have sub : (Finset.univ.filter fun r ↦ k < b r) ⊆ Finset.Iio j := by
      intro i hi
      rw [Finset.mem_Iio]
      by_contra hji
      exact hn (((Finset.mem_filter.mp hi).2).trans_le (hb (le_of_not_gt hji)))
    exact h.not_ge ((Finset.card_le_card sub).trans (Fin.card_Iio j).le)
  · intro h
    have sub : Finset.Iic j ⊆ Finset.univ.filter (fun r ↦ k < b r) := by
      intro i hi
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ i,h.trans_le (hb (Finset.mem_Iic.mp hi))⟩
    exact (Fin.card_Iic j).symm.le.trans (Finset.card_le_card sub)

theorem render_front (x : Pair n) (i : I n) : render x i.val = n+1 + x.1 i := by
  simp only [render,dif_pos i.isLt]

theorem render_tail (x : Pair n) (k : ℕ) : render x (n+1+k) = tailRows x.2 k := by
  simp only [render,dif_neg (show ¬n+1+k < n+1 by omega),Nat.add_sub_cancel_left]

theorem render_mono {x : Pair n} (ha : Antitone x.1) : Antitone (render x) := by
  intro i j hij
  unfold render
  by_cases hi : i < n+1
  · rw [dif_pos hi]
    split
    next hj => exact Nat.add_le_add_left (ha (show (⟨i,hi⟩ : I n) ≤ ⟨j,hj⟩ from hij)) _
    · exact (tail_bound x.2 _).trans (Nat.le_add_right _ _)
  · rw [dif_neg hi, dif_neg (show ¬ j < n+1 by omega)]
    unfold tailRows
    apply Finset.card_le_card
    intro r hr
    have h := (Finset.mem_filter.mp hr).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ r,(Nat.sub_le_sub_right hij _).trans_lt h⟩

def make (x : Pair n) (ha : Antitone x.1) (hb : Antitone x.2) : Partition n where
  row := render x
  mono := render_mono ha
  ends := by
    refine ⟨n+1+x.2 0,?_⟩
    rw [render_tail,tailRows,Finset.card_eq_zero,Finset.filter_eq_empty_iff]
    exact fun j _ ↦ not_lt.mpr (hb (Fin.zero_le j))
  square := (Nat.le_add_right _ _).trans (render_front x (Fin.last n)).symm.le
  below := by
    simpa only [Nat.add_zero] using (render_tail x 0).le.trans (tail_bound _ _)

theorem extract_make (x : Pair n) (ha : Antitone x.1) (hb : Antitone x.2) :
    extract (make x ha hb) = x := by
  apply Prod.ext
  · funext i
    change render x i.val - (n+1) = x.1 i
    rw [render_front, Nat.add_sub_cancel_left]
  · funext j
    change legs (make x ha hb) j = x.2 j
    have e (k : ℕ) : k < legs (make x ha hb) j ↔ k < x.2 j := by
      rw [leg_cell]
      change j.val < render x (n+1+k) ↔ _
      rw [render_tail,tail_cell hb]
    exact le_antisymm (le_of_not_gt fun h ↦ (lt_irrefl _) ((e _).mp h))
      (le_of_not_gt fun h ↦ (lt_irrefl _) ((e _).mpr h))

theorem same_row {a b : ℕ} (ha : a ≤ n+1) (hb : b ≤ n+1)
    (h : ∀ j : I n, j.val < a ↔ j.val < b) : a = b := by
  rcases lt_trichotomy a b with lt|eq|gt
  · exact False.elim (lt_irrefl a ((h ⟨a,by omega⟩).mpr lt))
  · exact eq
  · exact False.elim (lt_irrefl b ((h ⟨b,by omega⟩).mp gt))

theorem render_extract (p : Partition n) : render (extract p) = p.row := by
  funext i
  by_cases hi : i < n+1
  · have h := p.square.trans (p.mono (show i ≤ n by omega))
    rw [render,dif_pos hi]; exact Nat.add_sub_of_le h
  · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hi)
    rw [hk,render_tail]
    apply same_row (tail_bound _ _) ((p.mono (Nat.le_add_right _ _)).trans p.below)
    intro j
    rw [tail_cell (extract_sorted p).2]
    exact leg_cell p j k

/-- The original folded partition is emitted once, in its requested binary coordinates. -/
theorem all_partitions (H : Mat n) (p : Partition n) :
    (∀ i j, H i j = 1 + count j (p.row i.val - (n+1)) + count i (legs p j)) ↔
      ∃! t, output H t = some (extract p) := by
  rw [← enumerate_iff]
  exact ⟨fun h ↦ ⟨(extract_sorted p).1,(extract_sorted p).2,h⟩, fun h ↦ h.2.2⟩

theorem no_spurious {H : Mat n} {x : Pair n} {t : ℕ} (h : output H t = some x) :
    ∃ p : Partition n, extract p = x ∧ render x = p.row := by
  have hx := output_sound h
  exact ⟨make x hx.1 hx.2.1,extract_make _ _ _,rfl⟩

end Shape
end Fold72
