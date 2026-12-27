import Binary
import Mathlib.Tactic.FinCases

/-! # Kernel proofs and direct evaluations for the specified controls -/
namespace Fold72.Controls

def hook (h : ℕ) : Mat 0 := fun _ _ ↦ h

theorem one_strip (i : I 0) (u : ℕ) : f i u = u := by
  simp [f]; omega

theorem hook_iff (h : ℕ) (x : Pair 0) :
    Original (hook h) x ↔ h = 1 + x.1 0 + x.2 0 := by
  rw [original_iff]
  constructor
  · intro hx
    simpa only [hook, one_strip] using hx.2.2 0 0
  · intro e
    refine ⟨fun i j _ ↦ ?_,fun i j _ ↦ ?_,fun i j ↦ ?_⟩
    · rw [Fin.eq_zero i,Fin.eq_zero j]
    · rw [Fin.eq_zero i,Fin.eq_zero j]
    · rw [Fin.eq_zero i,Fin.eq_zero j]
      simpa only [hook,one_strip] using e

/-- All h hooks, by their leg lengths. This even gives the empty type when h = 0. -/
def hookEquiv (h : ℕ) : {x // Original (hook h) x} ≃ Fin h where
  toFun x := ⟨x.val.2 0, by have := (hook_iff _ _).mp x.property; omega⟩
  invFun i := ⟨(fun _ ↦ h-1-i.val,fun _ ↦ i.val),
    (hook_iff h _).mpr (by dsimp; have := i.isLt; omega)⟩
  left_inv x := by
    apply Subtype.ext
    have := (hook_iff _ _).mp x.property
    apply Prod.ext
    · funext i
      rw [Fin.eq_zero i]
      change h - 1 - x.val.2 0 = x.val.1 0
      omega
    · funext i
      rw [Fin.eq_zero i]
  right_inv _ := rfl

def matrix (v : ℕ) : Mat 1 :=
  fun i j ↦ if i = 0 then (if j = 0 then v else 2) else (if j = 0 then 2 else 1)
def strip (a : ℕ) : Vec 1 := fun i ↦ if i = 0 then a else 0
def originalExample : Pair 1 := (strip 1, strip 3)

theorem example_ok : Original (matrix 3) originalExample := by
  rw [original_iff, Solution, Fin.antitone_iff_succ_le, Fin.antitone_iff_succ_le]
  refine ⟨?_,?_,?_⟩
  · intro i; fin_cases i; decide
  · intro i; fin_cases i; decide
  · intro i j; fin_cases i <;> fin_cases j <;> decide

theorem forbidden : ¬ ∃ x, Original (matrix 6) x := by
  rintro ⟨x,hx⟩
  have h := ((original_iff _ _).mp hx).2.2
  have aa : 2 = 1 + f (1 : I 1) (x.1 0) + f (0 : I 1) (x.2 1) := h 0 1
  have bb : 2 = 1 + f (0 : I 1) (x.1 1) + f (1 : I 1) (x.2 0) := h 1 0
  have cc : 6 = 1 + f (0 : I 1) (x.1 0) + f (0 : I 1) (x.2 0) := h 0 0
  have h₄ : f (1 : I 1) 4 = 2 := by decide
  have h₃ : f (0 : I 1) 3 = 2 := by decide
  have bound (a : ℕ) (lo : f (1 : I 1) a ≤ 1) : f (0 : I 1) a ≤ 2 := by
    have b : a ≤ 3 := by
      by_contra h'
      have z := mono_f (1 : I 1) (show 4 ≤ a by omega)
      omega
    exact (mono_f _ b).trans h₃.le
  have a := bound (x.1 0) (by omega)
  have b := bound (x.2 0) (by omega)
  omega

theorem full_reject : emptyB (matrix 6) = true := (empty_correct _).mpr forbidden

theorem bad_corner :
    1 + count (0 : I 1) (originalExample.1 0) + count (0 : I 1) (originalExample.2 0)
      = 3 ∧ matrix 6 0 0 = 6 := by decide

theorem same_windows :
    aLo (matrix 3) = aLo (matrix 6) ∧ aHi (matrix 3) = aHi (matrix 6) ∧
    bLo (matrix 3) = bLo (matrix 6) ∧ bHi (matrix 3) = bHi (matrix 6) := by
  refine ⟨?_,?_,?_,?_⟩ <;> funext i <;> fin_cases i <;> decide

def damaged (H : Mat 1) : List (Rule (Coord 1)) :=
  (List.finRange 1).flatMap (armEdges H) ++
    ((List.finRange 1).flatMap (legEdges H) ++
      (List.finRange 2).flatMap fun i ↦
        (List.finRange 2).flatMap fun j ↦
          upper H i j ++ (if i = 0 ∧ j = 0 then [] else lower H i j))

def witness := code (matrix 3) originalExample

theorem pos_canon : Canon (matrix 3) originalExample :=
  ⟨(original_iff _ _).mp example_ok,by decide⟩

theorem witness_box : InBox (width (matrix 6)) witness := by
  obtain ⟨a,b,c,d⟩ := same_windows
  have h : width (matrix 3) = width (matrix 6) := by simp only [width,a,b,c,d]
  rw [← h]
  exact code_box pos_canon

theorem witness_read : readPair (matrix 6) witness = originalExample := by
  obtain ⟨a,_,_,d⟩ := same_windows
  have h : readPair (matrix 3) witness = readPair (matrix 6) witness := by
    simp only [readPair, arm, leg, a, d]
  rw [← h]; exact read_code pos_canon

theorem reject_same : ¬ Sat (rules (matrix 6)) witness := by
  intro h
  have c := (compile_iff witness_box).mp h
  exact forbidden ⟨_,(original_iff _ _).mpr c.1⟩

theorem accept_after_one_deletion : Sat (damaged (matrix 6)) witness := by
  unfold damaged
  rw [sat_append,sat_append]
  refine ⟨?_,?_,?_⟩
  · rw [sat_flat]
    intro i _
    rw [arm_accept witness_box,witness_read]
    exact example_ok.1 (Fin.castSucc_le_succ i)
  · rw [sat_flat]
    intro i _
    rw [leg_accept witness_box,witness_read]
    exact example_ok.2.1 (Fin.castSucc_le_succ i)
  · rw [sat_flat]
    intro i _
    rw [sat_flat]
    intro j _
    rw [sat_append]
    constructor
    · unfold upper
      rw [forbid_iff witness_box _ _ _
        (fun _ _ _ _ h hp hq ↦ lt_of_lt_of_le h (ht_order _ _ _ hp hq))]
      fin_cases i <;> fin_cases j <;> decide
    · split
      · simp [Sat]
      next hn =>
        unfold lower
        rw [forbid_iff witness_box _ _ _
          (fun _ _ _ _ h hp hq ↦ lt_of_le_of_lt (ht_order _ _ _ hq hp) h)]
        fin_cases i <;> fin_cases j <;> first | decide | exact False.elim (hn (by decide))

end Fold72.Controls
