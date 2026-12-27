import Controls

/-! # Why one normalized representative is not enough
The two rows (2k+1,2k+2) admit exactly one normalized representative and k+1
different original partitions. The computation is entirely symbolical. -/
namespace Fold72.SingleOrbit

def stepMat (k : ℕ) : Mat 1 := fun _ j ↦ if j = 0 then 2*k+1 else 2*k+2
def sole (k : ℕ) : Pair 1 := (fun _ ↦ 4*k+1,fun _ ↦ 0)

theorem two_counts (u : ℕ) :
    f (0 : I 1) u + f (1 : I 1) u = u ∧
    f (1 : I 1) u ≤ f (0 : I 1) u + 1 ∧
    f (0 : I 1) u ≤ f (1 : I 1) u + 1 ∧
    (f (1 : I 1) u = f (0 : I 1) u + 1 →
      u = 4*(u/4)+1 ∧ f (0 : I 1) u = 2*(u/4)) := by
  simp only [f,Fin.val_zero,Fin.val_one]
  split_ifs <;> omega

theorem sole_ok (k : ℕ) : Canon (stepMat k) (sole k) := by
  refine ⟨⟨fun _ _ _ ↦ le_rfl,fun _ _ _ ↦ le_rfl,?_⟩,by change 0 < 4; decide⟩
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [stepMat,sole,f] <;> split_ifs <;> omega

theorem forced {k : ℕ} {x : Pair 1} (h : Canon (stepMat k) x) (i : I 1) :
    x.1 i = 4*(x.1 i/4)+1 ∧ f (0 : I 1) (x.1 i) = 2*(x.1 i/4) ∧
      f i (x.2 0) = f i (x.2 1) := by
  have e : 2*k+1 = 1 + f (0 : I 1) (x.1 i) + f i (x.2 0) := h.1.2.2 i 0
  have e' : 2*k+2 = 1 + f (1 : I 1) (x.1 i) + f i (x.2 1) := h.1.2.2 i 1
  have q := mono_f i (h.1.2.1 (show (0 : I 1) ≤ 1 by decide))
  obtain ⟨_,le,_,t⟩ := two_counts (x.1 i)
  obtain ⟨a,b⟩ := t (by omega)
  exact ⟨a,b,by omega⟩

theorem sole_unique {k : ℕ} {x : Pair 1} (h : Canon (stepMat k) x) : x = sole k := by
  obtain ⟨a,fa,e⟩ := forced h 0
  obtain ⟨b,fb,e'⟩ := forced h 1
  have he : 2*k+1 = 1 + f (0 : I 1) (x.1 0) + f (0 : I 1) (x.2 0) := h.1.2.2 0 0
  have he' : 2*k+1 = 1 + f (0 : I 1) (x.1 1) + f (1 : I 1) (x.2 0) := h.1.2.2 1 0
  obtain ⟨s,c,d,_⟩ := two_counts (x.2 0)
  have s' := (two_counts (x.2 1)).1
  have sm : x.2 1 < 4 := h.2
  have z : x.2 0 = 0 := by omega
  have z' : x.2 1 = 0 := by omega
  have t : x.1 0 = 4*k+1 := by omega
  have t' : x.1 1 = 4*k+1 := by omega
  apply Prod.ext
  · funext i
    fin_cases i
    · exact t
    · exact t'
  · funext j
    fin_cases j
    · exact z
    · exact z'

theorem sole_limit (k : ℕ) : limit (sole k) = k := by
  change (4*k+1)/4 = k
  omega

def ticketEquiv (k : ℕ) :
    {c : Pair 1 × ℕ // Canon (stepMat k) c.1 ∧ c.2 ≤ limit c.1} ≃ Fin (k+1) where
  toFun c := ⟨c.val.2, by
    have h := c.property.2
    rw [sole_unique c.property.1,sole_limit] at h
    exact Nat.lt_succ_of_le h⟩
  invFun i := ⟨(sole k,i.val),sole_ok k,by
    change i.val ≤ limit (sole k)
    rw [sole_limit]
    exact Nat.le_of_lt_succ i.isLt⟩
  left_inv c := Subtype.ext (Prod.ext (sole_unique c.property.1).symm rfl)
  right_inv _ := rfl

def all_shifts (k : ℕ) : {x // Original (stepMat k) x} ≃ Fin (k+1) :=
  (orbitEquiv _).trans (ticketEquiv k)

end Fold72.SingleOrbit
