import Complete

/-! Live storage for the indexed implementation of the shared-chain search.
The counters below measure array slots, including duplicate worklist entries.
They do not describe the memory allocator of a particular evaluator. -/
namespace Fold72.Budget
open Graph Work
variable {n : ℕ}

section
variable {A : Type} [DecidableEq A]

/-- Maximum pending length at the entry to any recursive call of Work.visit.
After a pop, the popped bucket is prepended to the residual worklist. -/
def queuePeak : ℕ → (A → List A) → List A → ℕ
  | 0, _, l => l.length
  | _+1, _, [] => 0
  | t+1, g, u::us =>
    max (us.length+1) (queuePeak t (Function.update g u []) (g u ++ us))

theorem queuePeak_le (t : ℕ) (g : A → List A) (l : List A) :
    queuePeak t g l ≤ l.length + (visit t g l).2 := by
  induction t generalizing g l with
  | zero => exact le_rfl
  | succ t ih => cases l with
    | nil => exact le_rfl
    | cons u us =>
      have step := ih (Function.update g u []) (g u ++ us)
      simp only [queuePeak, visit, List.length_cons, List.length_append] at step ⊢
      omega

/-- With the prescribed fuel, every initial or generated work item is popped. -/
theorem visit_balance (t : ℕ) (D : Arcs A) (l : List A) (fuel : D.length + l.length ≤ t) :
    (visit t (targets D) l).1.length = l.length + (visit t (targets D) l).2 := by
  induction t generalizing D l with
  | zero => simp only [visit, List.length_nil, Nat.add_zero]; omega
  | succ t ih => cases l with
    | nil => rfl
    | cons u us =>
      have split := split_card D u
      rw [List.length_cons] at fuel
      have next := ih (remain D u) (targets D u ++ us) (by rw [List.length_append]; omega)
      simp only [visit, take_out, List.length_cons, next, List.length_append]
      omega

end

def bucketPeak {C : Type} [Fintype C] [LinearOrder C]
    (R : List (Rule C)) (w x : C → ℕ) :=
  queuePeak ((net R w).length + (seeds w x).length) (buckets (net R w)) (seeds w x)

theorem path_balance {C : Type} [Fintype C] [LinearOrder C]
    (R : List (Rule C)) (w x : C → ℕ) :
    bucketPeak R w x ≤ (path R w x).1.length ∧
    (path R w x).1.length = (seeds w x).length + (path R w x).2 := by
  have balance : (path R w x).1.length = (seeds w x).length + (path R w x).2 :=
    visit_balance _ (net R w) (seeds w x) le_rfl
  rw [bucketPeak, buckets_eq, balance]
  exact ⟨queuePeak_le _ _ _, rfl⟩

abbrev pending (H : Mat n) (p : Coord n → Option ℕ) :=
  bucketPeak (rules H) (capPin (width H) p) (floorPin p)

theorem worklist_bound (H : Mat n) (p : Coord n → Option ℕ) :
    pending H p ≤ (trace H p).1.length ∧
    (trace H p).1.length = (roots H p).length + (trace H p).2 ∧
    (roots H p).length + (trace H p).2 ≤ (roots H p).length + (edges H p).length ∧
    (roots H p).length + (edges H p).length ≤ E n :=
  let b := path_balance (rules H) (capPin (width H) p) (floorPin p)
  ⟨b.1, b.2, Nat.add_le_add_left
    (graph_cost (rules H) (capPin (width H) p) (floorPin p)).2 _,
    (Nat.add_comm _ _).le.trans (edge_budget H p)⟩

/-- Two words per chain node (bucket head and mark, including both boundaries),
four endpoint fields and three adjacency fields per arc, and two fields per
root, worklist item and recorded pop. The pop log may be retained in full. -/
def probeWords (H : Mat n) (p : Coord n → Option ℕ) :=
  2 * (mass (capPin (width H) p) + K n) +
  7 * (edges H p).length + 2 * (roots H p).length +
  2 * pending H p + 2 * (trace H p).1.length

theorem probeWords_le (H : Mat n) (p : Coord n → Option ℕ) :
    probeWords H p ≤ 13 * E n := by
  have nodes : mass (capPin (width H) p) + K n ≤ E n :=
    (Nat.add_le_add_right (mass_pin H p) _).trans (by unfold E; omega)
  have edges_and_roots := edge_budget H p
  have pops := (path_budget H p).1
  have peak := (worklist_bound H p).1
  unfold probeWords
  omega

/-- The scan reuses one probe buffer on failure and stops on the first success,
with exactly the branch test of timedScan. -/
def scanPeak (H : Mat n) (z : Index n) : List (Coord n × ℕ) → ℕ
  | [] => 0
  | b::bs =>
    let p := pin z b
    match (probe H p).1 with
    | some _ => probeWords H p
    | none => max (probeWords H p) (scanPeak H z bs)

theorem scanPeak_le (H : Mat n) (z : Index n) (l : List (Coord n × ℕ)) :
    scanPeak H z l ≤ 13 * E n := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons b bs ih =>
    rw [scanPeak]
    split
    · exact probeWords_le _ _
    · exact max_le (probeWords_le _ _) ih

/-- Reserve 64 scalar registers, one copied matrix, the unpacked archive,
source rules, twelve coordinate arrays, a full table of short-window values
and the branch list. Even slots not used in a particular phase are charged. -/
def fixedWords (H : Mat n) (z : Index n) :=
  64 + (n+1)^2 + (Storage.fields (Storage.save H)).length +
  4 * (rules H).length + 12 * K n + mass (width H) +
  2 * (branchList (width H) z).length

theorem fixedWords_le (H : Mat n) (z : Index n) : fixedWords H z ≤ 26 * E n := by
  have base : 32 ≤ E n := by
    unfold E P L K
    rw [q_exact]
    nlinarith [Nat.zero_le (n^4), Nat.zero_le (n^3), Nat.zero_le (n^2)]
  have cells : (n+1)^2 ≤ Q n := by rw [q_exact]; omega
  have fields := Storage.size_le H
  have graph := (graph_bound H).2
  have branches := scan_length H z
  have q : Q n ≤ E n := by unfold E; omega
  unfold fixedWords
  omega

/-- The live footprint at any individual probe, including all persistent buffers. -/
def liveWords (H : Mat n) (z : Index n) (p : Coord n → Option ℕ) :=
  fixedWords H z + probeWords H p

theorem liveWords_le (H : Mat n) (z : Index n) (p : Coord n → Option ℕ) :
    liveWords H z p ≤ 39 * E n :=
  (Nat.add_le_add (fixedWords_le H z) (probeWords_le H p)).trans (Nat.add_mul 26 13 (E n)).ge

/-- No branch list is needed for the first probe. A dummy zero index reserves
space for a list nonetheless. A within-orbit step requires no search buffer. -/
def startWords (H : Mat n) := liveWords H (fun _ ↦ 0) (fun _ ↦ none)

def nextWords (H : Mat n) (c : Ticket n) :=
  fixedWords H c.1 +
    if c.2 < limit (readPair H c.1) then 0
    else scanPeak H c.1 (branchList (width H) c.1)

def decideWords (H : Mat n) :=
  match (timedStart H).1 with
  | none => startWords H
  | some c => max (startWords H) (nextWords H c)

theorem nextWords_le (H : Mat n) (c : Ticket n) : nextWords H c ≤ 39 * E n := by
  unfold nextWords
  refine (Nat.add_le_add (fixedWords_le H c.1) ?_).trans (Nat.add_mul 26 13 (E n)).ge
  split
  · exact Nat.zero_le _
  · exact scanPeak_le _ _ _

theorem decideWords_le (H : Mat n) : decideWords H ≤ 39 * E n := by
  unfold decideWords
  split
  · exact liveWords_le _ _ _
  · exact max_le (liveWords_le _ _ _) (nextWords_le _ _)

/-- Include a simultaneous copy of the exact encoded archive alongside the
indexed g-bit arrays, even if it is normally streamed. -/
def liveBits (H : Mat n) (words : ℕ) :=
  words * Storage.g H + (Storage.encode H).length

def spaceBudget (H : Mat n) :=
  4005 * inputBits H ^ 2 * (11 + 4 * inputBits H)

theorem space_bits (H : Mat n) {words : ℕ} (hw : words ≤ 39 * E n) :
    liveBits H words ≤ 45 * E n * (7 + 4 * W H) ∧
    liveBits H words ≤ spaceBudget H := by
  have hg := Nat.mul_le_mul_right (Storage.g H) hw
  have enc := Storage.archive_size H
  have b : liveBits H words ≤ 45 * E n * Storage.g H := by
    unfold liveBits
    rw [Nat.mul_assoc] at hg enc ⊢
    omega
  obtain ⟨cells, width⟩ := input_bounds H
  have bE : E n ≤ 89 * inputBits H ^ 2 := by
    apply (e_bound n).trans
    rw [show (n+1)^4 = ((n+1)^2)^2 by ring]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cells _)
  refine ⟨b, b.trans (Nat.mul_le_mul ?_ ?_)⟩
  · omega
  · unfold Storage.g; omega

theorem all_space (H : Mat n) :
    (∀ z p, liveBits H (liveWords H z p) ≤ spaceBudget H) ∧
    liveBits H (startWords H) ≤ spaceBudget H ∧
    (∀ c, liveBits H (nextWords H c) ≤ spaceBudget H) ∧
    liveBits H (decideWords H) ≤ spaceBudget H :=
  ⟨fun z p ↦ (space_bits H (liveWords_le H z p)).2,
   (space_bits H (liveWords_le H _ _)).2,
   fun c ↦ (space_bits H (nextWords_le H c)).2,
   (space_bits H (decideWords_le H)).2⟩

/-- Every root and both endpoints of every stored edge index existing
slots, including in the zero-width case. -/
theorem net_slots {C : Type} [Fintype C] [LinearOrder C]
    (R : List (Rule C)) (w x : C → ℕ) :
    (∀ v ∈ seeds w x, v.2 ≤ w v.1) ∧
    (∀ e ∈ net R w, e.1.2 ≤ w e.1.1 ∧ e.2.2 ≤ w e.2.1) := by
  constructor
  · intro v hv
    rcases List.mem_append.mp hv with a | a
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp a
      exact Nat.zero_le _
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp a
      exact min_le_left _ _
  · intro e he
    rcases List.mem_append.mp he with a | a
    · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp a
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hi
      exact ⟨List.mem_range.mp ht, (List.mem_range.mp ht).le⟩
    · obtain ⟨r, _, rfl⟩ := List.mem_map.mp a
      exact ⟨min_le_left _ _, min_le_left _ _⟩

theorem path_slots {C : Type} [Fintype C] [LinearOrder C]
    (R : List (Rule C)) (w x : C → ℕ) :
    ∀ v ∈ (path R w x).1, v.2 ≤ w v.1 :=
  let b := net_slots R w x
  run_least (D := net R w) (l := seeds w x) (S := fun v ↦ v.2 ≤ w v.1) ⟨b.1, fun e he _ ↦ (b.2 e he).2⟩

theorem node_fits (H : Mat n) (p : Coord n → Option ℕ)
    (v : Node (Coord n)) (hv : v.2 ≤ capPin (width H) p v.1) :
    digits (serial v.1) ≤ Storage.g H ∧ digits v.2 ≤ Storage.g H := by
  have cap : capPin (width H) p v.1 ≤ width H v.1 := by
    cases h : p v.1 <;> simp [capPin, h]
  exact ⟨id_width H ((Storage.serial_lt _).le.trans (by unfold E; omega)),
    id_width H (hv.trans (cap.trans (Storage.span_le H _)))⟩

theorem trace_fits (H : Mat n) (p : Coord n → Option ℕ) :
    ∀ v ∈ (trace H p).1, digits (serial v.1) ≤ Storage.g H ∧ digits v.2 ≤ Storage.g H :=
  fun v hv ↦ node_fits H p v
    (path_slots (rules H) (capPin (width H) p) (floorPin p) v hv)

theorem table_fits (H : Mat n) (pos : 0 < H (Fin.last n) (Fin.last n)) :
    (∀ i j, digits (H i j) ≤ Storage.g H) ∧
    (∀ i p, p < width H (.inl i) → digits (arm H i p) ≤ Storage.g H) ∧
    (∀ j q, q < width H (.inr j) → digits (leg H j q) ≤ Storage.g H) ∧
    (∀ v ∈ Storage.fields (Storage.save H), digits v ≤ Storage.g H) := by
  have fit {v : ℕ} (h : v ≤ U H) : digits v ≤ Storage.g H :=
    (bits_small H (h.trans (by omega))).trans (by unfold Storage.g; omega)
  refine ⟨fun i j ↦ fit ((cell_le H i j).trans ?_), ?_, ?_, Storage.fields_fit H pos⟩
  · exact (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos n))
  · intro i p hp
    have h := (a_end H i).2
    simp only [width, Sum.elim_inl] at hp
    exact fit (by unfold arm; omega)
  · intro j q _
    exact fit ((Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans (b_end H pos j).2))

/-- Width certificates apply to legal stream states. Arbitrary malformed external
tickets and pins need not fit, even though their slot counts are bounded. -/
theorem ticket_fits (H : Mat n) (c : Ticket n) (hc : Legal H c) :
    (∀ i, digits (c.1 i) ≤ Storage.g H) ∧
    (∀ b ∈ branchList (width H) c.1,
      digits (serial b.1) ≤ Storage.g H ∧ digits b.2 ≤ Storage.g H ∧
      ∀ i, digits (floorPin (pin c.1 b) i) ≤ Storage.g H) ∧
    (∀ i, digits ((recover H c).1 i) ≤ Storage.g H ∧
      digits ((recover H c).2 i) ≤ Storage.g H ∧ digits c.2 ≤ Storage.g H) := by
  have curr (i : Coord n) := (hc.1.1 i).le.trans (Storage.span_le H i)
  refine ⟨fun i ↦ id_width H (curr i), ?_, ?_⟩
  · intro b hb
    have step := ((mem_branch _ _ _).mp hb).2.le.trans (Storage.span_le H b.1)
    refine ⟨id_width H ((Storage.serial_lt _).le.trans (by unfold E; omega)),
      id_width H step, fun i ↦ id_width H ?_⟩
    have hi := curr i
    unfold floorPin pin
    split_ifs <;> simp only [Option.getD_some, Option.getD_none] <;> omega
  · intro i
    obtain ⟨ha, hb, ht⟩ := restored_width hc i
    unfold Storage.g
    omega

end Fold72.Budget
