import Budget

/-! # Compositional cost of the streaming algorithm
Each timed computation refines the untimed function. Units count graph and prefix work,
not physical seconds or Lean virtual-machine instructions. -/
namespace Fold72.Budget
open Graph
variable {n : ℕ}

def probe (H : Mat n) (p : Coord n → Option ℕ) : Option (Index n) × ℕ :=
  (search (rules H) (capPin (width H) p) (floorPin p), units H p)

theorem probe_eq (H : Mat n) (p : Coord n → Option ℕ) :
    (probe H p).1 = extend (rules H) (width H) p :=
  search_eq_extend _ _ _

def timedScan (H : Mat n) (z : Index n) : List (Coord n × ℕ) → Option (Index n) × ℕ
  | [] => (none,0)
  | b::bs =>
    let r := probe H (pin z b)
    match r.1 with
    | some y => (some y,r.2)
    | none =>
      let s := timedScan H z bs
      (s.1,r.2+s.2)

theorem timedScan_spec (H : Mat n) (z : Index n) (l : List (Coord n × ℕ)) :
    (timedScan H z l).1 = scan (rules H) (width H) z l ∧
    (timedScan H z l).2 ≤ l.length * (6*E n) := by
  induction l with
  | nil => simp [timedScan,scan]
  | cons b bs ih =>
    have cost : (probe H (pin z b)).2 ≤ 6*E n := units_bound _ _
    rw [timedScan, List.length_cons, Nat.succ_mul]
    simp only [scan, List.findSome?_cons, ← probe_eq]
    simp only [scan, ← probe_eq] at ih
    cases h : (probe H (pin z b)).1 with
    | none =>
      refine ⟨ih.1,?_⟩
      change (probe H (pin z b)).2 + (timedScan H z bs).2 ≤ _
      omega
    | some y =>
      refine ⟨rfl,?_⟩
      exact cost.trans (Nat.le_add_left _ _)

def charge (n : ℕ) := 7 * (Q n + 1) * E n

/-- Baseline E covers one input/graph setup, branch-list scan and output conversion
up to a constant number of primitive operations per block. -/
def timedStart (H : Mat n) : Option (Ticket n) × ℕ :=
  let r := probe H (fun _ ↦ none)
  (r.1.map (fun z ↦ (z,0)), E n + r.2)

def timedNext (H : Mat n) (c : Ticket n) : Option (Ticket n) × ℕ :=
  if c.2 < limit (readPair H c.1) then (some (c.1,c.2+1), E n) else
    let s := timedScan H c.1 (branchList (width H) c.1)
    (s.1.map (fun z ↦ (z,0)), E n + s.2)

theorem timedStart_spec (H : Mat n) :
    (timedStart H).1 = start H ∧ (timedStart H).2 ≤ charge n := by
  constructor
  · simp only [timedStart,probe_eq,start,first]
  · have h := units_bound H (fun _ ↦ none)
    change E n + units H _ ≤ _
    unfold charge
    nlinarith [Nat.zero_le (Q n * E n)]

theorem timedNext_spec (H : Mat n) (c : Ticket n) :
    (timedNext H c).1 = following H c ∧ (timedNext H c).2 ≤ charge n := by
  have h := timedScan_spec H c.1 (branchList (width H) c.1)
  have h' := h.2.trans (Nat.mul_le_mul_right _ (scan_length H c.1))
  simp only [timedNext,following,charge,nextIndex]
  split
  · exact ⟨rfl, by nlinarith [Nat.zero_le (Q n * E n)]⟩
  · simp only [h.1,true_and]
    nlinarith [Nat.zero_le (Q n * E n)]

/-- Compute emptiness and uniqueness together, inspecting at most one successor. -/
def timedDecide (H : Mat n) : (Bool × Bool) × ℕ :=
  let first := timedStart H
  match first.1 with
  | none => ((true,false),first.2)
  | some c =>
    let next := timedNext H c
    ((false,next.1.isNone), first.2+next.2)

theorem timedDecide_spec (H : Mat n) :
    (timedDecide H).1 = (emptyB H,uniqueB H) ∧ (timedDecide H).2 ≤ 2*charge n := by
  have a := (timedStart_spec H).2
  unfold timedDecide emptyB uniqueB
  simp only [(timedStart_spec H).1]
  cases h : start H with
  | none => exact ⟨rfl, by change (timedStart H).2 ≤ _; omega⟩
  | some c =>
    simp only [(timedNext_spec H c).1]
    exact ⟨rfl, by have := (timedNext_spec H c).2; omega⟩

theorem delay_poly (n : ℕ) : 2*charge n ≤ 13706*(n+1)^6 := by
  have hq : Q n + 1 ≤ 11*(n+1)^2 := by
    rw [q_exact]
    have t : 0 < (n+1)^2 := Nat.pow_pos (Nat.succ_pos n)
    omega
  unfold charge
  calc
    _ ≤ 2*(7*(11*(n+1)^2)*(89*(n+1)^4)) :=
      Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.mul_le_mul_left 7 hq) (e_bound n))
    _ = _ := by ring

def bitBudget (H : Mat n) := 13706 * (inputBits H)^3 * (inputBits H + 1)^2

/-- A block is charged W² units in the bit-cost model. -/
theorem bit_poly (H : Mat n) (c : ℕ) (hc : c ≤ 2*charge n) :
    c * (W H)^2 ≤ bitBudget H := by
  obtain ⟨a,b⟩ := input_bounds H
  have le : c ≤ 13706 * (inputBits H)^3 := by
    apply (hc.trans (delay_poly n)).trans
    have e : (n+1)^6 = ((n+1)^2)^3 := by ring
    rw [e]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left a _)
  exact Nat.mul_le_mul le (Nat.pow_le_pow_left b _)

theorem all_delays (H : Mat n) :
    (timedStart H).2 * W H ^ 2 ≤ bitBudget H ∧
    (∀ c, (timedNext H c).2 * W H ^ 2 ≤ bitBudget H) ∧
    (timedDecide H).2 * W H ^ 2 ≤ bitBudget H := by
  refine ⟨bit_poly H _ ?_,fun c ↦ bit_poly H _ ?_,bit_poly H _ (timedDecide_spec H).2⟩
  · have := (timedStart_spec H).2; omega
  · have := (timedNext_spec H c).2; omega

end Fold72.Budget
