import Delay
import Shape
import SingleOrbit

/-! # Inverse folded heights: integrated specification

The parameter n is d−1. Indices 0 through n and zero-length strips are included.
No monotonicity assumptions on H are made. Even a zero cell is handled as impossible.
The complexity part concerns the graph-event model of Budget, not interpreted Lean time. -/
namespace Fold72
open Budget

theorem main {n : ℕ} (H : Mat n) :
    (∀ x, Original H x ↔ ∃! i, output H i = some x) ∧
    (∀ x, Original H x → ∀ i, digits (x.1 i) ≤ W H + 2 ∧ digits (x.2 i) ≤ W H + 2) ∧
    (∃ k, ∀ i ≥ k, output H i = none) ∧
    (emptyB H = true ↔ ¬ ∃ x, Original H x) ∧
    (uniqueB H = true ↔ ∃! x, Original H x) ∧
    (∀ p : Shape.Partition n,
      (∀ i j, H i j = 1 + count j (p.row i.val - (n+1)) + count i (Shape.legs p j)) ↔
        ∃! t, output H t = some (Shape.extract p)) ∧
    (∀ t x, output H t = some x →
      ∃ p : Shape.Partition n, Shape.extract p = x ∧ Shape.render x = p.row) ∧
    (2 + mass (width H) ≤ V n ∧ mass (width H) + (rules H).length + 2*K n ≤ E n) ∧
    ((timedStart H).1 = start H ∧ (∀ c, (timedNext H c).1 = following H c) ∧
      (timedDecide H).1 = (emptyB H,uniqueB H)) ∧
    ((timedStart H).2 * W H ^ 2 ≤ bitBudget H ∧
      (∀ c, (timedNext H c).2 * W H ^ 2 ≤ bitBudget H) ∧
      (timedDecide H).2 * W H ^ 2 ≤ bitBudget H) :=
  ⟨enumerate_iff H, fun _ h ↦ original_width h, output_stops H,
   empty_correct H, unique_correct H, Shape.all_partitions H, fun _ _ h ↦ Shape.no_spurious h,
   graph_bound H,
   ⟨(timedStart_spec H).1, fun c ↦ (timedNext_spec H c).1, (timedDecide_spec H).1⟩,
   all_delays H⟩

end Fold72
