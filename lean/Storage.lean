import Delay

/-! # A materialized inverse image. Decoding has no access to the matrix. -/
namespace Fold72
namespace Storage
open Budget
variable {n : ℕ}

structure Archive (n : ℕ) where
  base : Coord n → ℕ
  span : Coord n → ℕ
  arcs : List (Rule (Coord n))

def clip (w : Coord n → ℕ) (e : Rule (Coord n)) : Rule (Coord n) :=
  ⟨e.src,min (w e.src) e.level,e.dst,min (w e.dst) e.need⟩

def save (H : Mat n) : Archive n where
  base := Sum.elim (aLo H) (bHi H)
  span := width H
  arcs := (rules H).map (clip (width H))

def read (a : Archive n) (z : Index n) : Pair n :=
  (fun i ↦ a.base (.inl i) + z (.inl i),
   fun j ↦ a.base (.inr j) - 1 - z (.inr j))

def accepts (a : Archive n) (c : Ticket n) : Prop :=
  InBox a.span c.1 ∧ Sat a.arcs c.1 ∧ c.2 ≤ limit (read a c.1)

def decode (a : Archive n) (c : Ticket n) : Pair n := restore (read a c.1) c.2

theorem clip_ok {w z : Index n} (h : InBox w z) (e : Rule (Coord n)) :
    (clip w e).ok z ↔ e.ok z := by
  simp only [clip,Rule.ok,min_le_iff,not_le.mpr (h e.src),not_le.mpr (h e.dst),false_or]

theorem clip_sat {w z : Index n} (h : InBox w z) (r : List (Rule (Coord n))) :
    Sat (r.map (clip w)) z ↔ Sat r z := by
  simp only [Sat, List.forall_mem_map, clip_ok h]

theorem accepts_iff (H : Mat n) (c : Ticket n) : accepts (save H) c ↔ Legal H c := by
  change (InBox (width H) c.1 ∧ Sat ((rules H).map (clip (width H))) c.1 ∧
     c.2 ≤ limit (readPair H c.1)) ↔ _
  exact ⟨fun h ↦ ⟨⟨h.1,(clip_sat h.1 _).mp h.2.1⟩,h.2.2⟩,
    fun h ↦ ⟨h.1.1,(clip_sat h.1.1 _).mpr h.1.2,h.2⟩⟩

theorem decode_eq (H : Mat n) (c : Ticket n) : decode (save H) c = recover H c := rfl

def archiveEquiv (H : Mat n) :
    {c : Ticket n // accepts (save H) c} ≃ {x : Pair n // Original H x} where
  toFun c := ⟨decode (save H) c.val,recover_ok ((accepts_iff H _).mp c.property)⟩
  invFun x := ⟨pack H x.val,(accepts_iff H _).mpr (pack_ok x.property)⟩
  left_inv c := Subtype.ext (pack_recover ((accepts_iff H _).mp c.property))
  right_inv x := Subtype.ext (recover_pack x.property)

def quadruple (e : Rule (Coord n)) := [serial e.src,e.level,serial e.dst,e.need]

def fields (a : Archive n) :=
  [n+1,a.arcs.length] ++ (Graph.coords (Coord n)).map a.base ++
   (Graph.coords (Coord n)).map a.span ++ a.arcs.flatMap quadruple

theorem serial_lt (i : Coord n) : serial i < K n := by
  cases i <;> simp only [serial,Sum.elim_inl,Sum.elim_inr,K] <;> omega

theorem rules_size (r : List (Rule (Coord n))) :
    (r.flatMap quadruple).length = 4*r.length := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
    have : (quadruple a).length = 4 := rfl
    omega

theorem fields_size (a : Archive n) :
    (fields a).length = 2 + 2*K n + 4*a.arcs.length := by
  simp only [fields, List.length_append, List.length_map, coord_count, rules_size,
    List.length_cons, List.length_nil]
  omega

theorem size_le (H : Mat n) : (fields (save H)).length ≤ 4*E n := by
  rw [fields_size]
  simp only [save,List.length_map]
  have h := rules_length H
  have hk : 1 ≤ K n := by unfold K; omega
  unfold E
  omega

def g (H : Mat n) := 7 + 4*W H

theorem span_le (H : Mat n) (c : Coord n) : width H c ≤ E n := by
  have l := width_bound H c
  have smaller : L n ≤ Q n := Nat.le_mul_of_pos_left (L n) (by unfold K; omega)
  exact l.trans (smaller.trans (by unfold E; omega))

theorem arc_le (H : Mat n) (e : Rule (Coord n)) :
    ∀ x ∈ quadruple (clip (width H) e), x ≤ E n := by
  have hk : K n ≤ E n := by unfold E; omega
  have a := (serial_lt e.src).le.trans hk
  have b := (serial_lt e.dst).le.trans hk
  have c := span_le H e.src
  have d := span_le H e.dst
  simp only [quadruple,clip,List.mem_cons,List.not_mem_nil,or_false]
  rintro x (rfl|rfl|rfl|rfl) <;> omega

theorem base_fit (H : Mat n) (pos : 0 < H (Fin.last n) (Fin.last n)) (i : Coord n) :
    digits ((save H).base i) ≤ g H := by
  have hb : (save H).base i ≤ U H := by
    cases i with
    | inl j => exact (a_end H j).1.trans (a_end H j).2
    | inr j => exact (b_end H pos j).2
  exact (bits_small H (hb.trans (by omega))).trans (by unfold g; omega)

theorem fields_fit (H : Mat n) (pos : 0 < H (Fin.last n) (Fin.last n)) :
    ∀ x ∈ fields (save H), digits x ≤ g H := by
  have hk : n+1 ≤ E n := by unfold E K; omega
  have hr : (save H).arcs.length ≤ E n := by
    simp only [save,List.length_map]
    exact (rules_length H).trans (by unfold E; omega)
  intro x hx
  simp only [fields,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with (((rfl|rfl)|hb)|hw)|he
  · exact id_width H hk
  · exact id_width H hr
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
    exact base_fit H pos i
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hw
    exact id_width H (span_le H i)
  · obtain ⟨e,he,hx⟩ := List.mem_flatMap.mp he
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp he
    exact id_width H (arc_le H a x hx)

end Storage
end Fold72
