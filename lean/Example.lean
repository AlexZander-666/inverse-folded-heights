import Shape
import Controls

/-! # Exactly three preimages in Example 3.7 and the one-sided control -/
namespace Fold72
namespace Controls

theorem raw_diagram :
    (List.range 5).map (Shape.render originalExample) = [3,2,1,1,1] ∧
      ∀ i ≥ 5, Shape.render originalExample i = 0 := by
  refine ⟨by decide, fun i hi ↦ ?_⟩
  have z : Shape.render originalExample 5 = 0 := by decide
  exact Nat.eq_zero_of_le_zero ((Shape.render_mono example_ok.1 hi).trans z.le)

def three (i : Fin 3) : Pair 1 := (strip (i.val+1),strip (3-i.val))

theorem three_ok (i : Fin 3) : Original (matrix 3) (three i) := by
  rw [original_iff,Solution,Fin.antitone_iff_succ_le,Fin.antitone_iff_succ_le]
  refine ⟨?_,?_,?_⟩
  · intro j; fin_cases j; fin_cases i <;> decide
  · intro j; fin_cases j; fin_cases i <;> decide
  · intro j l; fin_cases j <;> fin_cases l <;> fin_cases i <;> decide

theorem three_inj : Function.Injective three := by
  intro i j h
  have t : i.val+1 = j.val+1 := congrArg (fun x : Pair 1 ↦ x.1 0) h
  exact Fin.ext (Nat.succ.inj t)

theorem three_cover {x : Pair 1} (h : Original (matrix 3) x) : ∃ i, three i = x := by
  have c := ((original_iff _ _).mp h).2.2
  have ee : 1 = 1 + f (1 : I 1) (x.1 1) + f (1 : I 1) (x.2 1) := c 1 1
  have zero (u : ℕ) (z : f (1 : I 1) u = 0) : u = 0 := by
    by_contra t
    have a : 1 ≤ f (1 : I 1) u := (show 1 ≤ f (1 : I 1) 1 by decide).trans
      (mono_f _ (show 1 ≤ u by omega))
    omega
  have ra := zero (x.1 1) (by omega)
  have rb := zero (x.2 1) (by omega)
  have ab : 2 = 1 + f (1 : I 1) (x.1 0) + f (0 : I 1) (x.2 1) := c 0 1
  have ba : 2 = 1 + f (0 : I 1) (x.1 1) + f (1 : I 1) (x.2 0) := c 1 0
  have zz : f (0 : I 1) 0 = 0 := by decide
  rw [rb,zz] at ab
  rw [ra,zz] at ba
  have short (u : ℕ) (z : f (1 : I 1) u = 1) :
      1 ≤ u ∧ u ≤ 3 ∧ f (0 : I 1) u + 1 = u := by
    have lo : 1 ≤ u := by
      by_contra t
      rw [show u = 0 by omega] at z
      revert z
      decide
    have hi : u ≤ 3 := by
      by_contra t
      have a : 2 ≤ f (1 : I 1) u := (show 2 ≤ f (1 : I 1) 4 by decide).trans
        (mono_f _ (show 4 ≤ u by omega))
      omega
    refine ⟨lo,hi,?_⟩
    rcases (show u = 1 ∨ u = 2 ∨ u = 3 by omega) with rfl|rfl|rfl <;> decide
  have a := short (x.1 0) (by omega)
  have b := short (x.2 0) (by omega)
  have top : 3 = 1 + f (0 : I 1) (x.1 0) + f (0 : I 1) (x.2 0) := c 0 0
  refine ⟨⟨x.1 0-1,by omega⟩,Prod.ext ?_ ?_⟩
  · funext j
    fin_cases j
    · change x.1 0 - 1 + 1 = x.1 0
      omega
    · exact ra.symm
  · funext j
    fin_cases j
    · change 3 - (x.1 0 - 1) = x.2 0
      omega
    · exact rb.symm

def pick (x : Pair 1) : Fin 3 := ⟨(x.1 0 - 1)%3, Nat.mod_lt _ (by decide)⟩

theorem pick_three (i : Fin 3) : pick (three i) = i := by
  fin_cases i <;> decide

def exampleEquiv : Fin 3 ≃ {x // Original (matrix 3) x} where
  toFun i := ⟨three i,three_ok i⟩
  invFun x := pick x.val
  left_inv := pick_three
  right_inv x := by
    apply Subtype.ext
    change three (pick x.val) = x.val
    obtain ⟨i,h⟩ := three_cover x.property
    rw [← h,pick_three]

theorem one_cell :
    let x : Pair 1 := (strip 3,strip 6)
    Antitone x.1 ∧ Antitone x.2 ∧ InBox (width (matrix 6)) (code (matrix 6) x) ∧
      readPair (matrix 6) (code (matrix 6) x) = x ∧
      matrix 6 0 0 = 1 + count (0 : I 1) (x.1 0) + count (0 : I 1) (x.2 0) := by
  dsimp only
  rw [Fin.antitone_iff_succ_le,Fin.antitone_iff_succ_le]
  refine ⟨?_,?_,?_,Prod.ext ?_ ?_,by decide⟩
  · intro i; fin_cases i; decide
  · intro i; fin_cases i; decide
  · rintro (i|i) <;> fin_cases i <;> decide
  · funext i; fin_cases i <;> decide
  · funext i; fin_cases i <;> decide

end Controls
end Fold72
