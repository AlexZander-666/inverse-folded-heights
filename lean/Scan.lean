import Extend

/-! # The first viable prefix in right-to-left order is the immediate successor. -/
namespace Fold72

variable {C : Type} [Fintype C] [LinearOrder C]

def scan (R : List (Rule C)) (w z : C → ℕ) (l : List (C × ℕ)) :=
  l.findSome? fun b ↦ extend R w (pin z b)

theorem scan_best (R : List (Rule C)) (w z : C → ℕ) (l : List (C × ℕ))
    (hs : l.Pairwise earlier) (hi : ∀ b ∈ l, z b.1 < b.2) :
    Best (fun x ↦ Target R w x ∧ ∃ b ∈ l, Agrees (pin z b) x)
      (fun x y ↦ toLex x ≤ toLex y) (scan R w z l) := by
  induction l with
  | nil =>
    constructor
    · intro x h
      simp [scan] at h
    · intro y h
      simp at h
  | cons a l ih =>
    rw [List.pairwise_cons] at hs
    have tail := ih hs.2 (fun i h ↦ hi i (List.mem_cons_of_mem _ h))
    have head := extend_best R w (pin z a)
    have eq : scan R w z (a::l) =
        match extend R w (pin z a) with
        | some v => some v
        | none => scan R w z l := by
          unfold scan
          rw [List.findSome?_cons]
          cases extend R w (pin z a) <;> rfl
    rw [eq]
    cases h : extend R w (pin z a) with
    | none =>
      constructor
      · intro x hx
        obtain ⟨t,b,hb,ok⟩ := tail.sound x hx
        exact ⟨t,b,List.mem_cons_of_mem _ hb,ok⟩
      · rintro y ⟨t,b,hb,ok⟩
        rcases List.mem_cons.mp hb with he | hm
        · subst b
          exact False.elim ((head.none_iff.mp h) ⟨y,t,ok⟩)
        · exact tail.least y ⟨t,b,hm,ok⟩
    | some v =>
      obtain ⟨tv,okv⟩ := head.sound v h
      constructor
      · intro x hx
        change some v = some x at hx
        cases hx
        exact ⟨tv,a,List.mem_cons_self,okv⟩
      · rintro y ⟨t,b,hb,ok⟩
        refine ⟨v,rfl,?_⟩
        rcases List.mem_cons.mp hb with he | hm
        · subst b
          obtain ⟨u,e,le⟩ := head.least y ⟨t,ok⟩
          rw [h] at e
          cases e
          exact Pi.toLex_monotone le
        · exact (branch_lt okv ok (hs.1 b hm) (hi b hb)).le

def nextIndex (R : List (Rule C)) (w z : C → ℕ) := scan R w z (branchList w z)

theorem split_lex {R : List (Rule C)} {w y : C → ℕ} (z : C → ℕ) (hy : Target R w y) :
    (∃ b ∈ branchList w z, Agrees (pin z b) y) ↔ toLex z < toLex y := by
  constructor
  · rintro ⟨b,hb,ok⟩
    obtain ⟨hp,eq⟩ := (pin_iff z b y).mp ok
    refine ⟨b.1, fun i hi ↦ (hp i hi).symm, ?_⟩
    change z b.1 < y b.1
    rw [eq]
    exact ((mem_branch _ _ _).mp hb).1
  · rintro ⟨i,hp,lt⟩
    exact ⟨(i,y i), (mem_branch _ _ _).mpr ⟨lt,hy.1 i⟩,
      (pin_iff _ _ _).mpr ⟨fun j hj ↦ (hp j hj).symm,rfl⟩⟩

theorem next_best (R : List (Rule C)) (w z : C → ℕ) :
    Best (fun y ↦ Target R w y ∧ toLex z < toLex y)
      (fun x y ↦ toLex x ≤ toLex y) (nextIndex R w z) := by
  have h := scan_best R w z _ (sorted_branches w z)
    (fun b hb ↦ ((mem_branch w z b).mp hb).1)
  constructor
  · intro x hx
    obtain ⟨t,e⟩ := h.sound x hx
    exact ⟨t,(split_lex z t).mp e⟩
  · rintro y ⟨hy,gt⟩
    exact h.least y ⟨hy,(split_lex z hy).mpr gt⟩

theorem branch_bound {w z : C → ℕ} {L : ℕ} (hw : ∀ i, w i ≤ L) :
    (branchList w z).length ≤ Fintype.card C * L := by
  unfold branchList
  apply le_trans (flat_bound (k := L) ?_)
  · simp
  · intro i
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans ((List.length_range).le.trans (hw i))

end Fold72
