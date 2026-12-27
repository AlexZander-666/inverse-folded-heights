import Complete

/-! # Indexed arithmetic costs for a stored stream

The accounting model charges indexed transfers, linear word operations, schoolbook
products, and quotient/remainder separately. Serialization and output have explicit
wire charges. The work counters below are mathematical observables, not state kept
by the enumerator. No timing statement about the Lean evaluator is intended. -/
namespace Fold72.Budget.BitCost
open Graph Storage
variable {n : ℕ}

/-- One indexed transfer includes the address and a word. For multiplication
and division we charge one linear row per bit, with room for double-width rows. -/
def tariff (w transfers linear products divisions : ℕ) : ℕ :=
  transfers * (4*w) + linear * (8*w) +
    products * (w*(16*w)) + divisions * (w*(24*w))

theorem tariff_le {w : ℕ} (hw : 0 < w) (i b m d : ℕ) :
    tariff w i b m d ≤ (4*i+8*b+16*m+24*d)*w^2 := by
  have h : w ≤ w^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_left _ hw
  unfold tariff
  nlinarith [Nat.mul_le_mul_left i h, Nat.mul_le_mul_left b h]

theorem word_pos (H : Mat n) : 0 < g H := by unfold g; omega

theorem price {H : Mat n} {i b m d r : ℕ} (h : 4*i+8*b+16*m+24*d ≤ r) :
    tariff (g H) i b m d ≤ r*g H^2 :=
  (tariff_le (word_pos H) i b m d).trans (Nat.mul_le_mul_right _ h)

/-- Binary width of the input, as a sum over its actual numeral lengths. -/
def inputWire (H : Mat n) :=
  (numeral (n+1)).length + ∑ i, ∑ j, (numeral (H i j)).length

theorem input_wire (H : Mat n) : inputWire H = inputBits H := by
  simp only [inputWire,inputBits,numeral,List.length_reverse,word_size]

theorem cells_le (n : ℕ) : 1 + (n+1)^2 ≤ E n := by
  unfold E
  rw [q_exact]
  unfold K
  omega

theorem input_le (H : Mat n) : inputWire H ≤ E n * g H := by
  have hw : digits (n+1) ≤ g H := by unfold g W; omega
  have hs : (∑ i, ∑ j, digits (H i j)) ≤ ∑ _i : I n, ∑ _j : I n, g H := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    have h := (cell_le H i j).trans ((Nat.le_add_right (top H) 2).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos n)))
    exact (bits_small H (h.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)))).trans
      (by unfold g; omega)
  rw [input_wire,inputBits]
  simp only [Finset.sum_const,Finset.card_univ,I,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_id] at hs
  apply (Nat.add_le_add hw hs).trans
  apply le_trans _ (Nat.mul_le_mul_right _ (cells_le n))
  exact le_of_eq (by ring)

/-- Visits to the candidate rectangles. Upper and lower are separate tests. -/
def rectangles (H : Mat n) :=
  (∑ i : Fin n, width H (.inl i.succ) * width H (.inl i.castSucc)) +
  (∑ i : Fin n, width H (.inr i.castSucc) * width H (.inr i.succ)) +
  2 * ∑ i : I n, ∑ j : I n, width H (.inl i) * width H (.inr j)

theorem rectangles_le (H : Mat n) : rectangles H ≤ 2 * E n := by
  have h (a b : Coord n) : width H a * width H b ≤ L n^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (width_bound H a) (width_bound H b)
  have a : rectangles H ≤ (∑ _i : Fin n, L n^2) + (∑ _i : Fin n, L n^2) +
      2 * ∑ _i : I n, ∑ _j : I n, L n^2 :=
    Nat.add_le_add (Nat.add_le_add (Finset.sum_le_sum fun _ _ ↦ h _ _)
      (Finset.sum_le_sum fun _ _ ↦ h _ _))
      (Nat.mul_le_mul_left 2 (Finset.sum_le_sum fun _ _ ↦
        Finset.sum_le_sum fun _ _ ↦ h _ _))
  simp only [Finset.sum_const,Finset.card_univ,I,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at a
  apply a.trans
  unfold E P
  nlinarith [Nat.zero_le (n*L n^2)]

/-- Actual operands of the two quotient/remainder computations and the height comparison. -/
theorem pair_width (H : Mat n) (pos : 0 < H (Fin.last n) (Fin.last n))
    (i j : I n) {p q : ℕ} (hp : p < width H (.inl i)) (hq : q < width H (.inr j)) :
    digits (arm H i p) ≤ g H ∧ digits (leg H j q) ≤ g H ∧
    digits (ht H i j p q) ≤ g H := by
  change p < aHi H i - aLo H i at hp
  change q < bHi H j - bLo H j at hq
  have a : arm H i p < U H := by unfold arm; have := (a_end H i).2; omega
  have b : leg H j q < U H := by unfold leg; have := (b_end H pos j).2; omega
  have f₁ := (f_bounds j (arm H i p)).2
  have f₂ := (f_bounds i (leg H j q)).2
  have d₁ := Nat.div_le_self (arm H i p) (n+1)
  have d₂ := Nat.div_le_self (leg H j q) (n+1)
  have t : ht H i j p q ≤ 2*U H + 1 := by unfold ht; omega
  have bound : ht H i j p q < 2^(W H + 3) := by
    rw [show W H + 3 = W H + 2 + 1 by omega,Nat.pow_succ]
    have := double_bound H
    omega
  have nz : ht H i j p q ≠ 0 := by unfold ht; omega
  exact ⟨(bits_small H (x := arm H i p) (by omega)).trans (by unfold g; omega),
    (bits_small H (x := leg H j q) (by omega)).trans (by unfold g; omega),
    ((Nat.log2_lt nz).mpr bound).trans (by unfold g; omega)⟩

/-- Cost of writing and reading a framed archive, including one field transfer
in each direction. The raw bit count includes the unary header and delimiter. -/
def frameCost (H : Mat n) :=
  2 * (encode H).length +
    (fields (save H)).length * tariff (g H) 1 2 0 0 +
    (unpack (encode H)).length * tariff (g H) 2 4 0 0

theorem frame_spec (H : Mat n) (pos : 0 < H (Fin.last n) (Fin.last n)) :
    restoreData (encode H) = ⟨n,save H⟩ ∧
    (∀ x ∈ unpack (encode H), digits x ≤ g H) ∧
    (encode H).length = g H + 1 + (fields (save H)).length * g H ∧
    frameCost H ≤ 252 * E n * g H^2 := by
  refine ⟨restore_data H pos,by rw [unpack_encode H pos]; exact fields_fit H pos,?_,?_⟩
  · rw [encode,List.length_append,List.length_replicate,List.length_cons,blocks_size]
    omega
  · rw [frameCost,unpack_encode H pos]
    have hw : g H ≤ g H^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_left _ (word_pos H)
    have s := (archive_size H).trans (Nat.mul_le_mul_left _ hw)
    have a := Nat.mul_le_mul (size_le H) (price (H := H) (i := 1) (b := 2)
      (m := 0) (d := 0) (r := 20) (by decide))
    have b := Nat.mul_le_mul (size_le H) (price (H := H) (i := 2) (b := 4)
      (m := 0) (d := 0) (r := 40) (by decide))
    apply (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ s) a) b).trans
    exact le_of_eq (by ring)

theorem piece {H : Mat n} {i b m d r k : ℕ}
    (hk : k ≤ E n) (h : 4*i+8*b+16*m+24*d ≤ r) :
    k * tariff (g H) i b m d ≤ r*(E n*g H^2) :=
  (Nat.mul_le_mul hk (price h)).trans (le_of_eq (by ring))

theorem k_le (n : ℕ) : K n ≤ E n := by unfold E; omega
theorem q_le (n : ℕ) : Q n ≤ E n := by unfold E; omega

/-- Input, cell indexing, window endpoints, outer loops, candidate tests, clipping,
then both directions of the framed codec. Even a zero-width inner loop has setup. -/
def buildCost (H : Mat n) :=
  inputWire H + (1+(n+1)^2) * tariff (g H) 4 6 1 0 +
  K n * tariff (g H) 8 12 2 0 +
  (K n + mass (width H)) * tariff (g H) 4 6 0 0 +
  (2 * P n * (1 + L n)) * tariff (g H) 4 6 0 0 +
  rectangles H * tariff (g H) 16 24 2 2 +
  (save H).arcs.length * tariff (g H) 8 6 0 0 +
  frameCost H

theorem build_le (H : Mat n) (pos : 0 < H (Fin.last n) (Fin.last n)) :
    buildCost H ≤ 1600 * (E n * g H^2) := by
  have h := (input_le H).trans (Nat.mul_le_mul_left _ (show g H ≤ g H^2 by
    rw [pow_two]; exact Nat.le_mul_of_pos_left _ (word_pos H)))
  have a := piece (H := H) (i := 4) (b := 6) (m := 1) (d := 0) (r := 80) (cells_le n) (by decide)
  have b := piece (H := H) (i := 8) (b := 12) (m := 2) (d := 0) (r := 160) (k_le n) (by decide)
  have l : K n + mass (width H) ≤ E n := by have := mass_width H; unfold E; omega
  have c := piece (H := H) (i := 4) (b := 6) (m := 0) (d := 0) (r := 64) l (by decide)
  have row : 2 * P n * (1 + L n) ≤ E n := by
    have h₀ : 2 * (1 + L n) ≤ L n^2 := by unfold L; nlinarith
    rw [show 2 * P n * (1 + L n) = P n * (2 * (1 + L n)) by ring]
    exact (Nat.mul_le_mul_left _ h₀).trans (by unfold E; omega)
  have c₁ := piece (H := H) (i := 4) (b := 6) (m := 0) (d := 0) (r := 64) row (by decide)
  have d := Nat.mul_le_mul (rectangles_le H)
    (price (H := H) (i := 16) (b := 24) (m := 2) (d := 2) (r := 336) (by decide))
  rw [show 2*E n*(336*g H^2) = 672*(E n*g H^2) by ring] at d
  have arcs : (save H).arcs.length ≤ E n := by
    simp only [save,List.length_map]
    exact (rules_length H).trans (by unfold E; omega)
  have e := piece (H := H) (i := 8) (b := 6) (m := 0) (d := 0) (r := 80) arcs (by decide)
  have f := (frame_spec H pos).2.2.2
  rw [Nat.mul_assoc] at f
  unfold buildCost
  omega

/-- A reachable ticket has small indices, shift, limit, and shift product. -/
theorem cursor_width {H : Mat n} {c : Ticket n} (h : Legal H c) :
    (∀ i, digits (c.1 i) ≤ g H) ∧ digits c.2 ≤ g H ∧
    digits (limit (read (save H) c.1)) ≤ g H ∧ digits (period n * c.2) ≤ g H := by
  have a := (a_window (read_ok h.1) (Fin.last n)).2.trans_le (a_end H (Fin.last n)).2
  have b := (limit_iff _ _).mp h.2
  have d : limit (read (save H) c.1) ≤ (readPair H c.1).1 (Fin.last n) :=
    Nat.div_le_self _ _
  refine ⟨fun i ↦ id_width H ((h.1.1 i).le.trans (span_le H i)),
    (restored_width h (Fin.last n)).2.2.trans (by unfold g; omega),?_,?_⟩
  · exact (bits_small H (d.trans (by omega))).trans (by unfold g; omega)
  · exact (bits_small H (b.trans (by omega))).trans (by unfold g; omega)

theorem reachable_width {H : Mat n} {c : Ticket n} {k : ℕ}
    (h : Storage.sequence (save H) k = some c) :
    (∀ i, digits (c.1 i) ≤ g H) ∧ digits c.2 ≤ g H ∧
    digits (limit (read (save H) c.1)) ≤ g H ∧ digits (period n * c.2) ≤ g H := by
  rw [sequence_eq] at h
  exact cursor_width (stage_ok h)

theorem pin_width {H : Mat n} {c : Ticket n} (hc : Legal H c)
    {b : Coord n × ℕ} (hb : b ∈ branchList (width H) c.1)
    (i : Coord n) {x : ℕ} (hx : pin c.1 b i = some x) : digits x ≤ g H := by
  have h := ((mem_branch _ _ _).mp hb).2
  unfold pin at hx
  split_ifs at hx
  · cases hx; exact (cursor_width hc).1 i
  · cases hx; exact id_width H (h.le.trans (span_le H b.1))

/-- A stored query uses the clipped arcs of the materialized archive. -/
def askCost (w : ℕ) (a : Archive n) (p : Coord n → Option ℕ) :=
  let u := capPin a.span p
  let x := floorPin p
  let tr := path a.arcs u x
  K n * tariff w 8 8 0 0 +
  mass u * tariff w 4 4 0 0 +
  ((net a.arcs u).length + (seeds u x).length) * tariff w 12 8 0 0 +
  tr.1.length * tariff w 6 6 0 0 +
  tr.2 * tariff w 6 4 0 0

theorem ask_le (H : Mat n) (p : Coord n → Option ℕ) :
    askCost (g H) (save H) p ≤ 400*(E n*g H^2) := by
  let u := capPin (width H) p
  let x := floorPin p
  have a : (net (save H).arcs u).length + (seeds u x).length ≤ E n := by
    simpa only [save,u,x,net,edges,roots,List.length_append,List.length_map] using edge_budget H p
  have t := graph_cost (save H).arcs u x
  have b := t.1.trans a
  have c := t.2.trans ((Nat.le_add_right _ _).trans a)
  have e₁ := piece (H := H) (i := 8) (b := 8) (m := 0) (d := 0) (r := 96) (k_le n) (by decide)
  have e₂ := piece (H := H) (i := 4) (b := 4) (m := 0) (d := 0) (r := 48)
    ((mass_pin H p).trans (q_le n)) (by decide)
  have e₃ := piece (H := H) (i := 12) (b := 8) (m := 0) (d := 0) (r := 112) a (by decide)
  have e₄ := piece (H := H) (i := 6) (b := 6) (m := 0) (d := 0) (r := 72) b (by decide)
  have e₅ := piece (H := H) (i := 6) (b := 4) (m := 0) (d := 0) (r := 56) c (by decide)
  apply (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add e₁ e₂) e₃) e₄) e₅).trans
  omega

/-- Actual output wire length, including zeros, with no representation of the
possibly exponential number of previous outputs. -/
def outputWire (x : Pair n) :=
  ∑ i, (((showPair x).1 i).length + ((showPair x).2 i).length)

theorem output_le {H : Mat n} {x : Pair n} (h : Original H x) :
    outputWire x ≤ K n * (W H + 2) := by
  have a : outputWire x ≤ ∑ _i : I n, ((W H + 2) + (W H + 2)) :=
    Finset.sum_le_sum fun i _ ↦ Nat.add_le_add (binary_width h i).1 (binary_width h i).2
  apply a.trans
  simp only [Finset.sum_const,Finset.card_univ,I,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,K]
  exact le_of_eq (by ring)

/-- Output or termination tag, one shift product, one conversion per coordinate,
and one charge per written bit. -/
def printCost (w : ℕ) (a : Archive n) : Option (Ticket n) → ℕ
  | none => 1
  | some c => 1 + tariff w 2 1 1 0 + K n * tariff w 4 6 0 0 + outputWire (decode a c)

theorem print_le {H : Mat n} (r : Option (Ticket n)) (hr : ∀ c, r = some c → Legal H c) :
    printCost (g H) (save H) r ≤ 100 * (K n*g H^2) := by
  have hk : 0 < K n := by unfold K; omega
  have w₂ : g H ≤ g H^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_left _ (word_pos H)
  have wk : g H^2 ≤ K n*g H^2 := Nat.le_mul_of_pos_left _ hk
  have h := (word_pos H).trans_le (w₂.trans wk)
  cases r with
  | none => rw [printCost]; omega
  | some c =>
    have a := price (H := H) (i := 2) (b := 1) (m := 1) (d := 0) (r := 32) (by decide)
    have b := Nat.mul_le_mul_left (K n)
      (price (H := H) (i := 4) (b := 6) (m := 0) (d := 0) (r := 64) (by decide))
    rw [show K n*(64*g H^2) = 64*(K n*g H^2) by ring] at b
    have y := (output_le (recover_ok (hr c rfl))).trans
      (Nat.mul_le_mul_left (K n) ((show W H + 2 ≤ g H by unfold g; omega).trans w₂))
    rw [printCost,decode_eq]
    omega

/-- Returns the same search answer as findSome?, charging exactly the probes
through its first success, or every probe when all fail. -/
def tryBranches (w : ℕ) (a : Archive n) (z : Index n) :
    List (Coord n × ℕ) → Option (Index n) × ℕ
  | [] => (none,0)
  | b::bs =>
    let p := pin z b
    let t := askCost w a p
    match ask a p with
    | some y => (some y,t)
    | none =>
      let r := tryBranches w a z bs
      (r.1,t+r.2)

theorem branches_spec (H : Mat n) (z : Index n) (l : List (Coord n × ℕ)) :
    (tryBranches (g H) (save H) z l).1 =
      l.findSome? (fun b ↦ ask (save H) (pin z b)) ∧
    (tryBranches (g H) (save H) z l).2 ≤ l.length * (400*(E n*g H^2)) := by
  induction l with
  | nil => simp [tryBranches]
  | cons b bs ih =>
    have h := ask_le H (pin z b)
    rw [tryBranches,List.findSome?_cons,List.length_cons,Nat.succ_mul]
    cases e : ask (save H) (pin z b) with
    | some y => exact ⟨rfl,h.trans (Nat.le_add_left _ _)⟩
    | none =>
      refine ⟨ih.1,?_⟩
      change askCost (g H) (save H) (pin z b) + (tryBranches (g H) (save H) z bs).2 ≤ _
      omega

/-- The step only needs the stored graph, its field width, and the previous ticket. -/
def step (w : ℕ) (a : Archive n) (c : Ticket n) : Option (Ticket n) × ℕ :=
  let check := tariff w 4 6 0 1
  if c.2 < limit (read a c.1) then
    let r := some (c.1,c.2+1)
    (r,check + printCost w a r)
  else
    let l := branchList a.span c.1
    let t := tryBranches w a c.1 l
    let r := t.1.map (fun z ↦ (z,0))
    (r, check + (K n + mass a.span + l.length) * tariff w 4 4 0 0 +
      t.2 + printCost w a r)

theorem step_eq (H : Mat n) (c : Ticket n) :
    (step (g H) (save H) c).1 = advance (save H) c := by
  simp only [step,advance,(branches_spec H c.1 _).1]
  split <;> rfl

theorem step_valid {H : Mat n} {c : Ticket n} (hc : Legal H c) :
    ∀ y, (step (g H) (save H) c).1 = some y → Legal H y := by
  rw [step_eq,advance_eq]
  exact fun y hy ↦ ((following_best H c hc).sound y hy).1

theorem step_inside {H : Mat n} {c : Ticket n} (hc : Legal H c)
    (h : c.2 < limit (read (save H) c.1)) :
    (step (g H) (save H) c).2 ≤ 188*(K n*g H^2) := by
  have p := print_le _ (step_valid hc)
  rw [step,if_pos h] at p ⊢
  have e := price (H := H) (i := 4) (b := 6) (m := 0) (d := 1) (r := 88) (by decide)
  have hw : g H^2 ≤ K n*g H^2 := Nat.le_mul_of_pos_left _ (by unfold K; omega)
  dsimp only at p ⊢
  omega

/-- Uniform per-call envelope, including startup and termination. -/
def envelope (H : Mat n) := 2200*((Q n+1)*(E n*g H^2))

theorem step_le {H : Mat n} {c : Ticket n} (hc : Legal H c) :
    (step (g H) (save H) c).2 ≤ envelope H := by
  have p := (print_le _ (step_valid hc)).trans (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right _ (k_le n)))
  have k := k_le n
  have u := mass_width H
  have v := scan_length H c.1
  have q := q_le n
  have h := (branches_spec H c.1 _).2.trans (Nat.mul_le_mul_right _ v)
  rw [show Q n*(400*(E n*g H^2)) = 400*(Q n*(E n*g H^2)) by ring] at h
  have l : K n + mass (width H) + (branchList (width H) c.1).length ≤ 3*E n := by omega
  have b := Nat.mul_le_mul l
    (price (H := H) (i := 4) (b := 4) (m := 0) (d := 0) (r := 48) (by decide))
  rw [show 3*E n*(48*g H^2) = 144*(E n*g H^2) by ring] at b
  have e := price (H := H) (i := 4) (b := 6) (m := 0) (d := 1) (r := 88) (by decide)
  have hw : g H^2 ≤ E n*g H^2 := Nat.le_mul_of_pos_left _ (e_pos n)
  rw [envelope,Nat.succ_mul (Q n)]
  by_cases ht : c.2 < limit (read (save H) c.1)
  · have t := (step_inside hc ht).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ k))
    omega
  · rw [step,if_neg ht] at p ⊢
    dsimp only at p ⊢
    change _ + (K n + mass (width H) + (branchList (width H) c.1).length) * _ +
      (tryBranches (g H) (save H) c.1 (branchList (width H) c.1)).2 + _ ≤ _
    omega

/-- Startup explicitly serializes and reads the archive before asking an empty prefix. -/
def initialArchive (H : Mat n) : Archive n × Option (Ticket n) × ℕ :=
  let a := load n (unpack (encode H))
  let r := beginAt a
  (a,r,buildCost H + askCost (g H) a (fun _ ↦ none) + printCost (g H) a r)

def initial (H : Mat n) := (initialArchive H).2

theorem initial_spec (H : Mat n) (pos : 0 < H (Fin.last n) (Fin.last n)) :
    (initial H).1 = beginAt (save H) ∧ (initial H).2 ≤ envelope H := by
  have e : ∀ c, beginAt (save H) = some c → Legal H c := by
    rw [begin_at]; exact (start_best H).sound
  have p := (print_le _ e).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (k_le n)))
  have a := build_le H pos
  have b := ask_le H (fun _ ↦ none)
  simp only [initial,initialArchive,unpack_encode H pos,load_fields,true_and,envelope,Nat.succ_mul (Q n)]
  omega

/-- The decision routine can discard both outputs. We still pay for printing them. -/
def joint (H : Mat n) : (Bool × Bool) × ℕ :=
  let t := initialArchive H
  let r := t.2
  match r.1 with
  | none => ((true,false),r.2)
  | some c =>
    let s := step (g H) t.1 c
    ((false,s.1.isNone),r.2+s.2)

theorem joint_spec (H : Mat n) (pos : 0 < H (Fin.last n) (Fin.last n)) :
    (joint H).1 = (emptyB H,uniqueB H) ∧ (joint H).2 ≤ 2 * envelope H := by
  obtain ⟨h,a⟩ := initial_spec H pos
  rw [← decisions_eq,decisions]
  have u : (initialArchive H).1 = save H := by
    simp only [initialArchive,unpack_encode H pos,load_fields]
  unfold initial at h a
  simp only [joint,h,u]
  cases e : beginAt (save H) with
  | none => exact ⟨rfl, by dsimp only; omega⟩
  | some c =>
    have v := e
    rw [begin_at] at v
    have b := step_le ((start_best H).sound _ v)
    simp only [step_eq,true_and]
    omega

theorem polynomial (H : Mat n) : 2 * envelope H ≤ 40000 * bitBudget H := by
  have hw : g H ≤ 11*W H := by unfold g W; omega
  have h := bit_poly H (2*charge n) le_rfl
  calc
    2 * envelope H ≤ 2 * (2200*((Q n+1)*(E n*(11*W H)^2))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw _))))
    _ = 532400 * ((Q n+1)*E n*W H^2) := by ring
    _ ≤ 560000 * ((Q n+1)*E n*W H^2) := Nat.mul_le_mul_right _ (by decide)
    _ = 40000 * (2*charge n * W H^2) := by unfold charge; ring
    _ ≤ 40000 * bitBudget H := Nat.mul_le_mul_left _ h

/-- Uniform bounds for the first record (also empty), any reachable successor
(also end), and the two decisions together. The equality to the actual emitted
binary record is stated also when that record is absent. -/
theorem all_calls (H : Mat n) (pos : ∀ i j, 0 < H i j) :
    (((initial H).1.map (decode (save H))).map showPair = emit (save H) 0 ∧
      (initial H).2 ≤ 40000*bitBudget H) ∧
    (∀ k c, Storage.sequence (save H) k = some c →
      (((step (g H) (save H) c).1.map (decode (save H))).map showPair =
        emit (save H) (k+1) ∧ (step (g H) (save H) c).2 ≤ 40000*bitBudget H)) ∧
    (((joint H).1.1 = true ↔ ¬ ∃ x, Original H x) ∧
      ((joint H).1.2 = true ↔ ∃! x, Original H x) ∧ (joint H).2 ≤ 40000*bitBudget H) := by
  have t := polynomial H
  have v : envelope H ≤ 40000*bitBudget H := by omega
  obtain ⟨h,a⟩ := initial_spec H (pos _ _)
  obtain ⟨j,b⟩ := joint_spec H (pos _ _)
  refine ⟨⟨by rw [h,emit,Storage.sequence],a.trans v⟩,?_,?_,?_,b.trans t⟩
  · intro k c e
    refine ⟨?_,?_⟩
    · rw [step_eq,emit,Storage.sequence,e]; rfl
    · rw [sequence_eq] at e
      exact (step_le (stage_ok e)).trans v
  · rw [j]; exact empty_correct H
  · rw [j]; exact unique_correct H

/-- A bit offset into a framed array can be wider than an edge number.
An address of three fields plus a payload of one field fits the transfer tariff. -/
theorem address_width (H : Mat n) {x : ℕ} (hx : x ≤ 6*E n*g H) :
    digits x + g H ≤ 4*g H := by
  have he : E n < 2^g H := below (id_width H (v := E n) le_rfl)
  have hg : g H < 2^g H := Nat.lt_two_pow_self
  have h₆ : 6 ≤ 2^g H := by
    have : 7 ≤ g H := by unfold g; omega
    omega
  have h : x < 2^(3*g H) := by
    apply lt_of_le_of_lt hx
    calc
      _ < (2^g H * 2^g H) * 2^g H :=
        Nat.mul_lt_mul_of_le_of_lt (Nat.mul_le_mul h₆ he.le) hg (Nat.mul_pos (by omega) (by omega))
      _ = _ := by rw [Nat.mul_comm 3,Nat.pow_mul]; ring
  by_cases hz : x = 0
  · subst x; have := word_pos H; simp [digits]; omega
  have a : digits x ≤ 3*g H := (Nat.log2_lt hz).mpr h
  omega

theorem archive_address (H : Mat n) {x : ℕ} (hx : x ≤ (encode H).length) :
    digits x + g H ≤ 4*g H := address_width H (hx.trans (archive_size H))

end Fold72.Budget.BitCost
