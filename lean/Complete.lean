import Result
import Example
import Restore

/-! # Public entry point. Only positivity of the original cells is required. -/
namespace Fold72
namespace Storage
open Budget
variable {n : ℕ}

def decisions (a : Archive n) : Bool × Bool :=
  match beginAt a with
  | none => (true,false)
  | some c => (false,(advance a c).isNone)

theorem decisions_eq (H : Mat n) : decisions (save H) = (emptyB H,uniqueB H) := by
  rw [decisions,begin_at,advance_eq,emptyB,uniqueB]
  cases start H <;> rfl

theorem emitted_ok {H : Mat n} {i : ℕ} {y : (I n → List Bool) × (I n → List Bool)}
    (hy : emit (save H) i = some y) :
    ∃ x, Original H x ∧ y = showPair x ∧ readBinary y = x := by
  rw [emit_eq] at hy
  obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp hy
  exact ⟨x,output_sound hx,rfl,binary_roundtrip x⟩

theorem complete (H : Mat n) (pos : ∀ i j, 0 < H i j) :
    restoreData (encode H) = ⟨n,save H⟩ ∧
    (encode H).length ≤ 534 * inputBits H ^ 2 * (11 + 4 * inputBits H) ∧
    (∀ x, Original H x ↔ ∃! i, emit (save H) i = some (showPair x)) ∧
    (∀ i y, emit (save H) i = some y → Original H (readBinary y) ∧ showPair (readBinary y) = y) ∧
    (∃ k, ∀ i ≥ k, emit (save H) i = none) ∧
    ((decisions (save H)).1 = true ↔ ¬ ∃ x, Original H x) ∧
    ((decisions (save H)).2 = true ↔ ∃! x, Original H x) ∧
    ((timedStart H).1 = beginAt (save H) ∧ (∀ c, (timedNext H c).1 = advance (save H) c) ∧
      (timedDecide H).1 = decisions (save H)) ∧
    ((timedStart H).2 * W H ^ 2 ≤ bitBudget H ∧
      (∀ c, (timedNext H c).2 * W H ^ 2 ≤ bitBudget H) ∧
      (timedDecide H).2 * W H ^ 2 ≤ bitBudget H) := by
  refine ⟨restore_data H (pos _ _),storage_poly H,emit_iff H,?_,?_,?_,?_,?_,all_delays H⟩
  · intro i y h
    obtain ⟨x,hx,e,hb⟩ := emitted_ok h
    rw [hb]
    exact ⟨hx,e.symm⟩
  · obtain ⟨k,hk⟩ := output_stops H
    exact ⟨k,fun i hi ↦ by rw [emit_eq,hk i hi]; rfl⟩
  · rw [decisions_eq]; exact empty_correct H
  · rw [decisions_eq]; exact unique_correct H
  · rw [begin_at,advance_eq,decisions_eq]
    exact ⟨(timedStart_spec H).1,fun c ↦ (timedNext_spec H c).1,(timedDecide_spec H).1⟩

end Storage
end Fold72
