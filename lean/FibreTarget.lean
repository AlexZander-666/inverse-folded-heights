import Workspace
import BitCost

/-! Exact statement for the printed theorem. Dimension d = n+1 includes every
positive size. An index of a stream item is a specification variable. -/
namespace Fold72
open Storage Budget Budget.BitCost

def FibreSpecification : Prop :=
  ∀ (n : ℕ) (H : Mat n), (∀ i j, 0 < H i j) →
    restoreData (encode H) = ⟨n,save H⟩ ∧
    (encode H).length ≤ 534 * inputBits H ^ 2 * (11 + 4 * inputBits H) ∧
    Function.Bijective (archiveEquiv H) ∧
    (∀ x : Pair n,
      (Antitone x.1 ∧ Antitone x.2 ∧ ∀ i j, H i j = 1 + count j (x.1 i) + count i (x.2 j)) ↔
      ∃! k, emit (save H) k = some (showPair x)) ∧
    (∀ k y, emit (save H) k = some y → Original H (readBinary y) ∧ showPair (readBinary y) = y) ∧
    (∃ k, ∀ i ≥ k, emit (save H) i = none) ∧
    ((decisions (save H)).1 = true ↔ ¬ ∃ x, Original H x) ∧
    ((decisions (save H)).2 = true ↔ ∃! x, Original H x) ∧
    (∀ p : Shape.Partition n,
      (∀ i j, H i j = 1 + count j (p.row i.val - (n+1)) + count i (Shape.legs p j)) ↔
        ∃! k, output H k = some (Shape.extract p)) ∧
    (∀ k x, output H k = some x →
      ∃ p : Shape.Partition n, Shape.extract p = x ∧ Shape.render x = p.row) ∧
    ((timedStart H).1 = beginAt (save H) ∧ (∀ c, (timedNext H c).1 = advance (save H) c) ∧
      (timedDecide H).1 = decisions (save H)) ∧
    ((timedStart H).2 * W H ^ 2 ≤ bitBudget H ∧
      (∀ c, (timedNext H c).2 * W H ^ 2 ≤ bitBudget H) ∧
      (timedDecide H).2 * W H ^ 2 ≤ bitBudget H) ∧
    (∀ z p, liveBits H (liveWords H z p) ≤ spaceBudget H) ∧
    liveBits H (startWords H) ≤ spaceBudget H ∧
    (∀ c, liveBits H (nextWords H c) ≤ spaceBudget H) ∧
    liveBits H (decideWords H) ≤ spaceBudget H ∧
    (((initial H).1.map (decode (save H))).map showPair = emit (save H) 0 ∧
      (initial H).2 ≤ 40000*bitBudget H) ∧
    (∀ k c, Storage.sequence (save H) k = some c →
      (((step (g H) (save H) c).1.map (decode (save H))).map showPair =
        emit (save H) (k+1) ∧ (step (g H) (save H) c).2 ≤ 40000*bitBudget H)) ∧
    (((joint H).1.1 = true ↔ ¬ ∃ x, Original H x) ∧
      ((joint H).1.2 = true ↔ ∃! x, Original H x) ∧ (joint H).2 ≤ 40000*bitBudget H)

end Fold72
