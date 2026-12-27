import Complete

/-! Diagnostic only. Print the four archives of the existing pinned controls. -/
open Fold72 Fold72.Controls Fold72.Storage

def bits72 {n : ℕ} (H : Mat n) := String.ofList ((encode H).map fun x ↦ if x then '1' else '0')
#eval bits72 (matrix 3)
#eval bits72 (matrix 6)
#eval bits72 (hook 1)
#eval bits72 (hook 5)
