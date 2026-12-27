import Mathlib.Data.Fintype.Prod
import Scan
import Compile
import Mathlib.Data.Prod.Lex

/-! # Streaming records in the original arm/leg order, then by the shift -/
namespace Fold72
variable {n : ℕ}

def serial : Coord n → ℕ := Sum.elim (fun i ↦ i.val) (fun j ↦ n+1+j.val)

theorem serial_inj (n : ℕ) : Function.Injective (@serial n) := by
  rintro (i|i) (j|j) h <;> simp only [serial, Sum.elim_inl, Sum.elim_inr] at h
  · exact congrArg Sum.inl (Fin.ext h)
  · have := i.isLt; omega
  · have := j.isLt; omega
  · exact congrArg Sum.inr (Fin.ext (Nat.add_left_cancel h))

scoped instance coordOrder (n : ℕ) : LinearOrder (Coord n) :=
  LinearOrder.lift' serial (serial_inj n)

abbrev Ticket (n : ℕ) := Index n × ℕ

def Legal (H : Mat n) (c : Ticket n) : Prop :=
  Feasible H c.1 ∧ c.2 ≤ limit (readPair H c.1)

def recover (H : Mat n) (c : Ticket n) : Pair n := restore (readPair H c.1) c.2

def pack (H : Mat n) (x : Pair n) : Ticket n := (code H (norm x), shift x)

theorem recover_ok {H : Mat n} {c : Ticket n} (h : Legal H c) :
    Original H (recover H c) := (original_iff _ _).mpr (restore_sol (read_ok h.1) h.2)

theorem pack_ok {H : Mat n} {x : Pair n} (h : Original H x) : Legal H (pack H x) := by
  have hn := norm_canon ((original_iff _ _).mp h)
  refine ⟨encode_ok hn, ?_⟩
  simp only [pack, read_code hn]
  exact norm_limit x

theorem recover_pack {H : Mat n} {x : Pair n} (h : Original H x) :
    recover H (pack H x) = x := by
  simp only [recover, pack, read_code (norm_canon ((original_iff _ _).mp h))]
  exact restore_norm h.2.1

theorem pack_recover {H : Mat n} {c : Ticket n} (h : Legal H c) :
    pack H (recover H c) = c := by
  have hc := read_ok h.1
  simp only [pack, recover, norm_restore hc h.2, restore_shift hc, code_read h.1.1]

def exactFiber (H : Mat n) : {x : Pair n // Original H x} ≃ {c : Ticket n // Legal H c} where
  toFun x := ⟨pack H x.val, pack_ok x.property⟩
  invFun c := ⟨recover H c.val, recover_ok c.property⟩
  left_inv x := Subtype.ext (recover_pack x.property)
  right_inv c := Subtype.ext (pack_recover c.property)

theorem ticket_finite (H : Mat n) : Finite {c : Ticket n // Legal H c} := by
  let g : {c : Ticket n // Legal H c} →
      (∀ i, Fin (width H i)) × Fin (aHi H (Fin.last n)) := fun c ↦
    (fun i ↦ ⟨c.val.1 i, c.property.1.1 i⟩,
      ⟨c.val.2, lt_of_le_of_lt (c.property.2.trans (Nat.div_le_self _ _))
        (a_window (read_ok c.property.1) (Fin.last n)).2⟩)
  apply Finite.of_injective g
  intro x y h
  apply Subtype.ext
  apply Prod.ext
  · funext i
    exact congrArg (fun p ↦ (p.1 i).val) h
  · exact congrArg (fun p ↦ p.2.val) h

def key (c : Ticket n) : Lex (Lex (Index n) × ℕ) := toLex (toLex c.1, c.2)

theorem key_inj (n : ℕ) : Function.Injective (@key n) := by
  rintro ⟨z,t⟩ ⟨u,v⟩ he
  simpa [key] using he

def start (H : Mat n) : Option (Ticket n) :=
  (first (rules H) (width H)).map fun z ↦ (z,0)

def following (H : Mat n) (c : Ticket n) : Option (Ticket n) :=
  if c.2 < limit (readPair H c.1) then some (c.1, c.2+1) else
    (nextIndex (rules H) (width H) c.1).map fun z ↦ (z,0)

theorem key_lt (x y : Ticket n) : key x < key y ↔
    toLex x.1 < toLex y.1 ∨ x.1 = y.1 ∧ x.2 < y.2 := by
  simp only [key, Prod.Lex.toLex_lt_toLex, toLex_inj]

theorem key_le (x y : Ticket n) : key x ≤ key y ↔
    toLex x.1 < toLex y.1 ∨ x.1 = y.1 ∧ x.2 ≤ y.2 := by
  simp only [key, Prod.Lex.toLex_le_toLex, toLex_inj]

theorem zero_min {z : Index n} {c : Ticket n} (h : toLex z ≤ toLex c.1) :
    key (z,0) ≤ key c := by
  rw [key_le]
  exact h.lt_or_eq.imp id (fun e ↦ ⟨toLex_inj.mp e,Nat.zero_le _⟩)

theorem start_best (H : Mat n) :
    Best (Legal H) (fun x y ↦ key x ≤ key y) (start H) := by
  have h := first_best (rules H) (width H)
  constructor
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp hx
    exact ⟨h.sound _ hz, Nat.zero_le _⟩
  · intro y hy
    obtain ⟨z,hz,hmin⟩ := h.least y.1 hy.1
    exact ⟨(z,0), by rw [start, hz]; rfl, zero_min hmin⟩

theorem following_best (H : Mat n) (c : Ticket n) (hc : Legal H c) :
    Best (fun x ↦ Legal H x ∧ key c < key x)
      (fun x y ↦ key x ≤ key y) (following H c) := by
  unfold following
  split
  next ht =>
    constructor
    · intro x hx
      cases hx
      exact ⟨⟨hc.1,ht⟩,(key_lt _ _).mpr (Or.inr ⟨rfl,Nat.lt_succ_self _⟩)⟩
    · rintro y ⟨_,hgt⟩
      refine ⟨_,rfl,(key_le _ _).mpr ?_⟩
      exact ((key_lt _ _).mp hgt).imp id (fun h ↦ ⟨h.1,h.2⟩)
  next ht =>
    have h := next_best (rules H) (width H) c.1
    constructor
    · intro x hx
      obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp hx
      obtain ⟨ok,gt⟩ := h.sound _ hz
      exact ⟨⟨ok,Nat.zero_le _⟩,(key_lt _ _).mpr (Or.inl gt)⟩
    · rintro y ⟨hy,hgt⟩
      rcases (key_lt _ _).mp hgt with hlt | ⟨eq,lt⟩
      · obtain ⟨z,hz,hmin⟩ := h.least y.1 ⟨hy.1,hlt⟩
        exact ⟨(z,0), by rw [hz]; rfl, zero_min hmin⟩
      · rw [eq] at ht
        exact False.elim (ht (lt.trans_le hy.2))

end Fold72
