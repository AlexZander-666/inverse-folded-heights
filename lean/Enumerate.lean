import Stream

/-! # No omissions, no duplicates, exact decisions, and finite exhaustion

'stage' specifies the stream by its successive states. A consumer retains the previous
state and calls 'following' once, not 'stage' from scratch. -/
namespace Fold72
variable {n : ℕ} {H : Mat n} {i j : ℕ} {a b : Ticket n}

def stage (H : Mat n) : ℕ → Option (Ticket n)
  | 0 => start H
  | k+1 => (stage H k).bind (following H)

def output (H : Mat n) (i : ℕ) := (stage H i).map (recover H)

theorem stopped (h : stage H i = none) (hij : i ≤ j) : stage H j = none := by
  induction hij with
  | refl => exact h
  | step _ ih => rw [stage, ih]; rfl

theorem stage_ok (h : stage H i = some a) : Legal H a := by
  induction i generalizing a with
  | zero => exact (start_best H).sound _ h
  | succ i ih =>
    rw [stage] at h
    obtain ⟨b,hb,hba⟩ := Option.bind_eq_some_iff.mp h
    exact ((following_best H b (ih hb)).sound _ hba).1

theorem stage_lt (hi : stage H i = some a) (hj : stage H j = some b) (hij : i < j) :
    key a < key b := by
  induction j generalizing b with
  | zero => omega
  | succ j ih =>
    rw [stage] at hj
    obtain ⟨c,hc,hn⟩ := Option.bind_eq_some_iff.mp hj
    have hcb := ((following_best H c (stage_ok hc)).sound b hn).2
    by_cases e : i = j
    · subst j
      rw [hi] at hc
      cases hc
      exact hcb
    · exact (ih hc (by omega)).trans hcb

theorem stage_nodup (hi : stage H i = some a) (hj : stage H j = some a) : i = j := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with lt | gt
  · exact lt_irrefl _ (stage_lt hi hj lt)
  · exact lt_irrefl _ (stage_lt hj hi gt)

theorem terminates (H : Mat n) : ∃ i, stage H i = none := by
  by_contra hn
  have all : ∀ i, ∃ x : {c // Legal H c}, stage H i = some x.val := by
    intro i
    cases h : stage H i with
    | none => exact False.elim (hn ⟨i,h⟩)
    | some a => exact ⟨⟨a,stage_ok h⟩,rfl⟩
  let g := fun i ↦ (all i).choose
  have hg (i : ℕ) : stage H i = some (g i).val := (all i).choose_spec
  have hinj : Function.Injective g := by
    intro i j eq
    exact stage_nodup (hg i) (by rw [eq]; exact hg j)
  let := ticket_finite H
  let := Finite.of_injective g hinj
  exact not_finite ℕ

theorem stage_covers (ha : Legal H a) : ∃ i, stage H i = some a := by
  by_contra hn
  have all : ∀ j, ∃ c, stage H j = some c ∧ key c ≤ key a := by
    intro j
    induction j with
    | zero => exact (start_best H).least a ha
    | succ j ih =>
      obtain ⟨c,hc,le⟩ := ih
      have lt : key c < key a := lt_of_le_of_ne le fun e ↦
        hn ⟨j, by rw [← key_inj n e]; exact hc⟩
      obtain ⟨d,hd,le'⟩ := (following_best H c (stage_ok hc)).least a ⟨ha,lt⟩
      exact ⟨d,by rw [stage,hc]; exact hd,le'⟩
  obtain ⟨i,hi⟩ := terminates H
  obtain ⟨c,hc,_⟩ := all i
  rw [hi] at hc
  contradiction

theorem output_sound {x : Pair n} (h : output H i = some x) : Original H x := by
  obtain ⟨c,hc,rfl⟩ := Option.map_eq_some_iff.mp h
  exact recover_ok (stage_ok hc)

theorem output_nodup {x : Pair n} (hi : output H i = some x) (hj : output H j = some x) :
    i = j := by
  have back : ∀ k, output H k = some x → stage H k = some (pack H x) := by
    intro k hk
    obtain ⟨c,hc,eq⟩ := Option.map_eq_some_iff.mp hk
    rw [← eq, pack_recover (stage_ok hc)]
    exact hc
  exact stage_nodup (back i hi) (back j hj)

/-- Each literal solution has exactly one output position. -/
theorem enumerate_iff (H : Mat n) (x : Pair n) :
    Original H x ↔ ∃! i, output H i = some x := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := stage_covers (pack_ok h)
    have ho : output H i = some x := by rw [output, hi, Option.map_some, recover_pack h]
    exact ⟨i,ho,fun _ h' ↦ output_nodup h' ho⟩
  · rintro ⟨i,hi,_⟩
    exact output_sound hi

def emptyB (H : Mat n) : Bool := (start H).isNone

def uniqueB (H : Mat n) : Bool :=
  match start H with
  | none => false
  | some c => (following H c).isNone

theorem empty_correct (H : Mat n) : emptyB H = true ↔ ¬ ∃ x, Original H x := by
  rw [emptyB, Option.isNone_iff_eq_none, (start_best H).none_iff]
  exact not_congr ⟨fun ⟨c,hc⟩ ↦ ⟨_,recover_ok hc⟩, fun ⟨x,hx⟩ ↦ ⟨_,pack_ok hx⟩⟩

theorem unique_correct (H : Mat n) : uniqueB H = true ↔ ∃! x, Original H x := by
  unfold uniqueB
  cases e : start H with
  | none =>
    have h : ¬ ∃ x, Original H x := (empty_correct H).mp (by rw [emptyB,e]; rfl)
    exact ⟨by intro he; contradiction, fun he ↦ False.elim (h he.exists)⟩
  | some c =>
    have hc := (start_best H).sound _ e
    change (following H c).isNone = true ↔ _
    rw [Option.isNone_iff_eq_none, (following_best H c hc).none_iff]
    constructor
    · intro h
      refine ⟨_,recover_ok hc,?_⟩
      intro x hx
      obtain ⟨d,hd,le⟩ := (start_best H).least _ (pack_ok hx)
      rw [e] at hd
      cases hd
      have he : key c = key (pack H x) :=
        le_antisymm le (le_of_not_gt fun lt ↦ h ⟨_,pack_ok hx,lt⟩)
      rw [key_inj n he, recover_pack hx]
    · rintro h ⟨d,hd,lt⟩
      have eq := congrArg (pack H) (h.unique (recover_ok hc) (recover_ok hd))
      rw [pack_recover hc, pack_recover hd] at eq
      exact lt.ne (congrArg key eq)

theorem output_stops (H : Mat n) : ∃ k, ∀ i ≥ k, output H i = none := by
  obtain ⟨k,hk⟩ := terminates H
  exact ⟨k,fun i hi ↦ by rw [output, stopped hk hi]; rfl⟩

end Fold72
