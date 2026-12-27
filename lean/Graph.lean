import Walk
import Extend

/-! # Indexed directed reachability equals least shared-chain extension

The ith chain has vertices 0 through w i inclusive. The zero and lower-pin vertices are
sources. Its upper sentinel w i is forbidden. Clipping a literal at that sentinel is
equivalent on legal cuts. Splitting the common true and false nodes into these boundary
conditions yields the same solutions. -/
namespace Fold72.Graph
open Work

variable {C : Type} [Fintype C] [LinearOrder C]

abbrev Node (C : Type) := C × ℕ

def coords (C : Type) [Fintype C] [LinearOrder C] : List C := Finset.univ.sort (· ≤ ·)

def down (w : C → ℕ) : Arcs (Node C) :=
  (coords C).flatMap fun i ↦
    (List.range (w i)).map fun t ↦ ((i,t+1),(i,t))

def arc (w : C → ℕ) (e : Rule C) : Node C × Node C :=
  ((e.src,min (w e.src) e.level),(e.dst,min (w e.dst) e.need))

def net (R : List (Rule C)) (w : C → ℕ) := down w ++ R.map (arc w)

def seeds (w x : C → ℕ) : List (Node C) :=
  (coords C).map (fun i ↦ (i,0)) ++ (coords C).map (fun i ↦ (i,min (w i) (x i)))

def path (R : List (Rule C)) (w x : C → ℕ) := run (net R w) (seeds w x)
def hit (R : List (Rule C)) (w x : C → ℕ) (i : C) (k : ℕ) : Prop :=
  (i,k) ∈ (path R w x).1

theorem mem_coords (i : C) : i ∈ coords C := by simp [coords]

theorem closed_above {R : List (Rule C)} {w x y : C → ℕ} (hy : Allowed R w x y) :
    Closed (net R w) (seeds w x) (fun u ↦ u.2 ≤ y u.1) := by
  constructor
  · intro u hu
    rcases List.mem_append.mp hu with h | h
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact Nat.zero_le _
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact (min_le_right _ _).trans (hy.1 i)
  · intro e he
    rcases List.mem_append.mp he with h | h
    · obtain ⟨i,_,hm⟩ := List.mem_flatMap.mp h
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp hm
      exact fun le ↦ Nat.le_of_succ_le le
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
      simp only [arc]
      intro hmin
      have active := (min_le_iff.mp hmin).resolve_left (not_le.mpr (hy.2.1 _))
      exact (min_le_right _ _).trans (hy.2.2 r hr active)

theorem hit_le {R : List (Rule C)} {w x y : C → ℕ} (hy : Allowed R w x y)
    {i : C} {k : ℕ} (h : hit R w x i k) : k ≤ y i :=
  run_least (closed_above hy) (i,k) h

variable (R : List (Rule C)) (w x : C → ℕ)

theorem hit_zero (i : C) : hit R w x i 0 :=
  (run_closed (net R w) (seeds w x)).1 _ (List.mem_append.mpr (Or.inl
    (List.mem_map.mpr ⟨i,mem_coords i,rfl⟩)))

theorem hit_seed (i : C) : hit R w x i (min (w i) (x i)) :=
  (run_closed (net R w) (seeds w x)).1 _ (List.mem_append.mpr (Or.inr
    (List.mem_map.mpr ⟨i,mem_coords i,rfl⟩)))

theorem hit_rule {e : Rule C} (h : e ∈ R) :
    hit R w x e.src (min (w e.src) e.level) → hit R w x e.dst (min (w e.dst) e.need) :=
  (run_closed (net R w) (seeds w x)).2 (arc w e)
    (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨e,h,rfl⟩)))

theorem hit_down (i : C) {u t : ℕ} (b : u ≤ w i) (le : t ≤ u)
    (a : hit R w x i u) : hit R w x i t := by
  induction le using Nat.decreasingInduction with
  | self => exact a
  | of_succ k h ih =>
    have e : ((i,k+1),(i,k)) ∈ down w :=
      List.mem_flatMap.mpr ⟨i,mem_coords i,List.mem_map.mpr
        ⟨k,List.mem_range.mpr (h.trans_le b),rfl⟩⟩
    exact (run_closed (net R w) (seeds w x)).2 _
      (List.mem_append.mpr (Or.inl e)) ih

/-- Materialized visited flags. Indexed implementations insert one mark per pop. -/
def stamp {A : Type} [DecidableEq A] : List A → A → Bool
  | [] => fun _ ↦ false
  | v::l => Function.update (stamp l) v true

theorem stamp_iff {A : Type} [DecidableEq A] (l : List A) (v : A) :
    stamp l v = true ↔ v ∈ l := by
  induction l with
  | nil => simp [stamp]
  | cons a l ih =>
    by_cases h : v = a <;> simp [stamp,h,ih]

def lastTrue (b : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | t+1 => if b (t+1) then t+1 else lastTrue b t

theorem last_bounds (b : ℕ → Bool) (h : b 0 = true) (m : ℕ) :
    lastTrue b m ≤ m ∧ b (lastTrue b m) = true ∧
      ∀ k ≤ m, b k = true → k ≤ lastTrue b m := by
  induction m with
  | zero => simp [lastTrue,h]
  | succ m ih =>
    rw [lastTrue]
    split
    next e => exact ⟨le_rfl,e,fun _ le _ ↦ le⟩
    next e =>
      refine ⟨ih.1.trans (Nat.le_succ _),ih.2.1,?_⟩
      intro k le hk
      apply ih.2.2 k _ hk
      have hn : k ≠ m+1 := by intro he; exact e (he ▸ hk)
      omega

def readFlags (w : C → ℕ) (flags : Node C → Bool) (i : C) :=
  lastTrue (fun k ↦ flags (i,k)) (w i)

def cuts := readFlags w (stamp (path R w x).1)

theorem cuts_spec (i : C) :
    cuts R w x i ≤ w i ∧ hit R w x i (cuts R w x i) ∧
      ∀ k ≤ w i, hit R w x i k → k ≤ cuts R w x i := by
  have h := last_bounds (fun k ↦ stamp (path R w x).1 (i,k))
    ((stamp_iff _ _).mpr (hit_zero R w x i)) (w i)
  exact ⟨h.1,(stamp_iff _ _).mp h.2.1, fun k le hk ↦ h.2.2 k le ((stamp_iff _ _).mpr hk)⟩

theorem extracted (safe : ∀ i, ¬ hit R w x i (w i)) : Allowed R w x (cuts R w x) := by
  have box : InBox w (cuts R w x) := by
    intro i
    obtain ⟨hle,hh,_⟩ := cuts_spec R w x i
    exact lt_of_le_of_ne hle fun e ↦ safe i (e ▸ hh)
  have push (i : C) (k : ℕ) (h : hit R w x i (min (w i) k)) : k ≤ cuts R w x i :=
    (min_le_iff.mp ((cuts_spec R w x i).2.2 _ (min_le_left _ _) h)).resolve_left
      (not_le.mpr (box i))
  refine ⟨fun i ↦ push i _ (hit_seed R w x i),box,?_⟩
  intro e he ha
  apply push
  apply hit_rule R w x he
  exact hit_down R w x _ (box _).le ((min_le_right _ _).trans ha)
    (cuts_spec R w x _).2.1

def search : Option (C → ℕ) :=
  let flags := stamp (path R w x).1
  if (coords C).any (fun i ↦ flags (i,w i)) then none else some (readFlags w flags)

theorem search_best : Best (Allowed R w x) (· ≤ ·) (search R w x) := by
  have check : ((coords C).any (fun i ↦ stamp (path R w x).1 (i,w i)) = true) ↔
      ∃ i, hit R w x i (w i) := by
    simp only [List.any_eq_true,mem_coords,true_and,stamp_iff,hit]
  constructor
  · intro y h
    simp only [search] at h
    split at h
    · contradiction
    next safe =>
      cases h
      exact extracted R w x (fun i hi ↦ safe (check.mpr ⟨i,hi⟩))
  · intro y hy
    have safe : ¬ ∃ i, hit R w x i (w i) := by
      rintro ⟨i,h⟩
      exact (not_le.mpr (hy.2.1 i)) (hit_le hy h)
    exact ⟨cuts R w x, by simp only [search,if_neg (mt check.mp safe),cuts],
      fun i ↦ hit_le hy (cuts_spec R w x i).2.1⟩

/-- The two implementations agree even when no assignment is available. -/
theorem search_eq_solve : search R w x = solve R w x := by
  have hs := search_best R w x
  have ht := solve_best R w x
  cases e : search R w x with
  | none => exact (ht.none_iff.mpr (hs.none_iff.mp e)).symm
  | some a =>
    obtain ⟨b,eb,le⟩ := ht.least a (hs.sound a e)
    obtain ⟨c,ec,le'⟩ := hs.least b (ht.sound b eb)
    rw [e] at ec
    cases ec
    rw [eb,le_antisymm le' le]

theorem search_eq_extend (p : C → Option ℕ) :
    search R (capPin w p) (floorPin p) = extend R w p := search_eq_solve _ _ _

end Fold72.Graph
