import Graph
import Binary

/-! # From an indexed list of arcs to a per-extension cost certificate

All counts below are combinatorial. The conversion from a unit of work to bit time
uses the indexed memory and elementary binary arithmetic model spelled out separately. -/
namespace Fold72
namespace Work
variable {A : Type} [DecidableEq A]

/-- Build the adjacency table with one insertion per arc. -/
def buckets : Arcs A → A → List A
  | [] => fun _ ↦ []
  | (u,v)::D =>
    let g := buckets D
    Function.update g u (v :: g u)

theorem buckets_eq (D : Arcs A) : buckets D = targets D := by
  induction D with
  | nil => funext v; rfl
  | cons e D ih =>
    rcases e with ⟨a,b⟩
    funext v
    rw [buckets,ih]
    by_cases h : a = v
    · subst v
      simp [targets]
    · simp [targets,h,Ne.symm h]

theorem indexed_run (D : Arcs A) (l : List A) :
    visit (D.length+l.length) (buckets D) l = run D l := by
  rw [buckets_eq]
  rfl

end Work
namespace Budget
open Graph Work
variable {n : ℕ}

theorem coord_count (n : ℕ) : (coords (Coord n)).length = K n := by
  simp only [coords, Finset.length_sort, Finset.card_univ, coord_card]

theorem down_length (H : Mat n) (p : Coord n → Option ℕ) :
    (down (capPin (width H) p)).length ≤ Q n := by
  unfold down
  apply le_trans (flat_bound (k := L n) ?_)
  · rw [coord_count]; exact le_rfl
  · intro i
    rw [List.length_map, List.length_range]
    apply le_trans _ (width_bound H i)
    cases e : p i <;> simp [capPin,e]

abbrev edges (H : Mat n) (p : Coord n → Option ℕ) :=
  net (rules H) (capPin (width H) p)
abbrev roots (H : Mat n) (p : Coord n → Option ℕ) :=
  seeds (capPin (width H) p) (floorPin p)
abbrev trace (H : Mat n) (p : Coord n → Option ℕ) :=
  path (rules H) (capPin (width H) p) (floorPin p)

theorem edge_budget (H : Mat n) (p : Coord n → Option ℕ) :
    (edges H p).length + (roots H p).length ≤ E n := by
  simp only [edges,net,roots,seeds,List.length_append,List.length_map,coord_count]
  have h := down_length H p
  have h' := rules_length H
  unfold E
  omega

theorem graph_cost {C : Type} [Fintype C] [LinearOrder C]
    (R : List (Rule C)) (w x : C → ℕ) :
    (path R w x).1.length ≤ (net R w).length + (seeds w x).length ∧
      (path R w x).2 ≤ (net R w).length := run_cost _ _

theorem path_budget (H : Mat n) (p : Coord n → Option ℕ) :
    (trace H p).1.length ≤ E n ∧ (trace H p).2 ≤ E n := by
  have h := edge_budget H p
  have k := graph_cost (rules H) (capPin (width H) p) (floorPin p)
  exact ⟨k.1.trans h,k.2.trans ((Nat.le_add_right _ _).trans h)⟩

/-- One block for domain and candidate-pair work, one per net arc or root,
two per pop (dequeue and marking), two per used edge (read and enqueue). -/
def units (H : Mat n) (p : Coord n → Option ℕ) :=
  (1 + K n + Q n + P n * L n ^ 2) +
  ((edges H p).length + (roots H p).length) +
  2*(trace H p).1.length + 2*(trace H p).2

theorem units_bound (H : Mat n) (p : Coord n → Option ℕ) : units H p ≤ 6*E n := by
  have e := edge_budget H p
  obtain ⟨h,b⟩ := path_budget H p
  have hk : 1 ≤ K n := by unfold K; omega
  have a : 1 + K n + Q n + P n * L n ^ 2 ≤ E n := by unfold E; omega
  unfold units
  omega

theorem q_exact (n : ℕ) : Q n = 10*(n+1)^2 := by unfold Q K L; ring

theorem e_bound (n : ℕ) : E n ≤ 89*(n+1)^4 := by
  unfold E P L K
  rw [q_exact]
  nlinarith [Nat.zero_le (n^4), Nat.zero_le (n^3), Nat.zero_le (n^2)]

theorem e_pos (n : ℕ) : 0 < E n := by unfold E K; omega

theorem id_width (H : Mat n) {v : ℕ} (h : v ≤ E n) : digits v ≤ 7+4*W H := by
  have d : n+1 < 2^W H := by
    apply lt_of_lt_of_le (Nat.lt_log2_self (n := n+1))
    exact Nat.pow_le_pow_right (by decide) (by unfold W digits; omega)
  have hl : v < 2^(7+4*W H) := by
    calc
      v ≤ 89*(n+1)^4 := h.trans (e_bound n)
      _ < 128*(2^W H)^4 := Nat.mul_lt_mul_of_le_of_lt (by decide) (Nat.pow_lt_pow_left d (by decide)) (by decide)
      _ = _ := by rw [Nat.pow_add, Nat.mul_comm 4, Nat.pow_mul]
  by_cases hv : v = 0
  · subst v; simp [digits]; omega
  exact (Nat.log2_lt hv).mpr hl

end Budget
end Fold72
