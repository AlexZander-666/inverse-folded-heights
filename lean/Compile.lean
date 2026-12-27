import Rules

/-! # Concrete shared implications for both orders and both sides of each height -/
namespace Fold72

variable {n : ℕ}

def armEdges (H : Mat n) (i : Fin n) : List (Rule (Coord n)) :=
  forbid (width H) (.inl i.succ) (.inl i.castSucc)
    (fun p q ↦ arm H i.castSucc q < arm H i.succ p)

def legEdges (H : Mat n) (i : Fin n) : List (Rule (Coord n)) :=
  forbid (width H) (.inr i.castSucc) (.inr i.succ)
    (fun p q ↦ leg H i.castSucc p < leg H i.succ q)

def ht (H : Mat n) (i j : I n) (p q : ℕ) :=
  1 + f j (arm H i p) + f i (leg H j q)

def upper (H : Mat n) (i j : I n) : List (Rule (Coord n)) :=
  forbid (width H) (.inl i) (.inr j) (fun p q ↦ H i j < ht H i j p q)

def lower (H : Mat n) (i j : I n) : List (Rule (Coord n)) :=
  forbid (width H) (.inr j) (.inl i) (fun q p ↦ ht H i j p q < H i j)

def rules (H : Mat n) : List (Rule (Coord n)) :=
  (List.finRange n).flatMap (armEdges H) ++
    ((List.finRange n).flatMap (legEdges H) ++
      (List.finRange (n+1)).flatMap fun i ↦
        (List.finRange (n+1)).flatMap fun j ↦ upper H i j ++ lower H i j)

theorem ht_order (H : Mat n) (i j : I n) {p q r s : ℕ} (h : p ≤ r) (k : s ≤ q) :
    ht H i j p q ≤ ht H i j r s :=
  Nat.add_le_add (Nat.add_le_add_left (mono_f j (Nat.add_le_add_left h _)) _)
    (mono_f i (Nat.sub_le_sub_left k _))

variable {H : Mat n} {z : Index n}

theorem arm_accept (hz : InBox (width H) z) (i : Fin n) :
    Sat (armEdges H i) z ↔ (readPair H z).1 i.succ ≤ (readPair H z).1 i.castSucc := by
  unfold armEdges
  rw [forbid_iff hz]
  · exact not_lt
  · intro p q r s h hp hq
    unfold arm at *
    omega

theorem leg_accept (hz : InBox (width H) z) (i : Fin n) :
    Sat (legEdges H i) z ↔ (readPair H z).2 i.succ ≤ (readPair H z).2 i.castSucc := by
  unfold legEdges
  rw [forbid_iff hz]
  · exact not_lt
  · intro p q r s h hp hq
    unfold leg at *
    omega

theorem cell_accept (hz : InBox (width H) z) (i j : I n) :
    Sat (upper H i j ++ lower H i j) z ↔
      H i j = 1 + f j ((readPair H z).1 i) + f i ((readPair H z).2 j) := by
  rw [sat_append]
  unfold upper lower
  rw [forbid_iff hz _ _ _ (fun _ _ _ _ h hp hq ↦ lt_of_lt_of_le h (ht_order H i j hp hq)),
    forbid_iff hz _ _ _ (fun _ _ _ _ h hp hq ↦ lt_of_le_of_lt (ht_order H i j hq hp) h)]
  change (¬ H i j < ht H i j (z (.inl i)) (z (.inr j))) ∧
    (¬ ht H i j (z (.inl i)) (z (.inr j)) < H i j) ↔
      H i j = ht H i j (z (.inl i)) (z (.inr j))
  omega

theorem compile_iff (hz : InBox (width H) z) :
    Sat (rules H) z ↔ Canon H (readPair H z) := by
  have a : Sat ((List.finRange n).flatMap (armEdges H)) z ↔ Antitone (readPair H z).1 := by
    simp only [sat_flat, List.mem_finRange, forall_const, arm_accept hz,
      Fin.antitone_iff_succ_le]
  have b : Sat ((List.finRange n).flatMap (legEdges H)) z ↔ Antitone (readPair H z).2 := by
    simp only [sat_flat, List.mem_finRange, forall_const, leg_accept hz,
      Fin.antitone_iff_succ_le]
  unfold rules
  rw [sat_append, sat_append, a, b, Canon, Solution, and_iff_left (read_last hz)]
  simp only [sat_flat, List.mem_finRange, forall_const, cell_accept hz]

def Feasible (H : Mat n) (z : Index n) := InBox (width H) z ∧ Sat (rules H) z

theorem encode_ok {x : Pair n} (h : Canon H x) : Feasible H (code H x) := by
  exact ⟨code_box h, (compile_iff (code_box h)).mpr (by rw [read_code h]; exact h)⟩

theorem read_ok (h : Feasible H z) : Canon H (readPair H z) :=
  (compile_iff h.1).mp h.2

/-- The same coordinate is used on all incident edges. No auxiliary choices survive. -/
def chainEquiv (H : Mat n) : {x : Pair n // Canon H x} ≃ {z : Index n // Feasible H z} where
  toFun x := ⟨code H x.val, encode_ok x.property⟩
  invFun z := ⟨readPair H z.val, read_ok z.property⟩
  left_inv x := Subtype.ext (read_code x.property)
  right_inv z := Subtype.ext (code_read z.property.1)

end Fold72
