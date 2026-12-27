import Storage

/-! # Fixed-width binary framing of the archive and binary output of each arm and leg -/
namespace Fold72
namespace Storage
variable {n : ℕ}

theorem arcs_inj {r s : List (Rule (Coord n))} (h : r.flatMap quadruple = s.flatMap quadruple) :
    r = s := by
  induction r generalizing s with
  | nil =>
    cases s with
    | nil => rfl
    | cons e s => simp [quadruple] at h
  | cons e r ih =>
    cases s with
    | nil => simp [quadruple] at h
    | cons f s =>
      rcases e with ⟨i,k,j,l⟩
      rcases f with ⟨u,x,v,y⟩
      simp only [List.flatMap_cons,quadruple,List.cons_append,List.nil_append,List.cons.injEq] at h
      obtain ⟨a,rfl,b,rfl,t⟩ := h
      cases serial_inj n a
      cases serial_inj n b
      rw [ih t]

theorem fields_inj : Function.Injective (@fields n) := by
  intro a b eq
  rcases a with ⟨p,q,r⟩
  rcases b with ⟨x,y,s⟩
  simp only [fields] at eq
  obtain ⟨h,t⟩ := List.append_inj eq (by simp)
  obtain ⟨h,l⟩ := List.append_inj h (by simp)
  have k := List.append_inj_right h (by simp)
  have px : p = x := funext fun i ↦ List.map_inj_left.mp k i (Graph.mem_coords i)
  have qy : q = y := funext fun i ↦ List.map_inj_left.mp l i (Graph.mem_coords i)
  rw [px,qy,arcs_inj t]

def word : ℕ → ℕ → List Bool
  | 0, _ => []
  | w+1, x => decide (x%2 = 1) :: word w (x/2)

def readNat : List Bool → ℕ
  | [] => 0
  | b::bs => (if b then 1 else 0) + 2 * readNat bs

theorem word_size (w x : ℕ) : (word w x).length = w := by
  induction w generalizing x with
  | zero => rfl
  | succ w ih => rw [word,List.length_cons,ih]

theorem read_word {w x : ℕ} (h : x < 2^w) : readNat (word w x) = x := by
  induction w generalizing x with
  | zero => have : x = 0 := by simpa using h
            exact this.symm
  | succ w ih =>
    rw [Nat.pow_succ] at h
    rw [word,readNat,ih (by omega)]
    simp only [decide_eq_true_eq]
    split <;> omega

theorem below {x w : ℕ} (h : digits x ≤ w) : x < 2^w :=
  lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) h)

def parseWords (w : ℕ) : ℕ → List Bool → List ℕ
  | 0, _ => []
  | k+1, s => readNat (s.take w) :: parseWords w k (s.drop w)

theorem blocks_size (w : ℕ) (xs : List ℕ) :
    (xs.flatMap (word w)).length = xs.length*w := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,word_size,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem parse_blocks {w : ℕ} {xs : List ℕ} (h : ∀ x ∈ xs, digits x ≤ w) :
    parseWords w xs.length (xs.flatMap (word w)) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have fit := below (h x (List.mem_cons_self ..))
    have tail := ih (fun y hy ↦ h y (List.mem_cons_of_mem x hy))
    rw [List.length_cons,List.flatMap_cons,parseWords]
    have len := word_size w x
    rw [List.take_left' len,List.drop_left' len,read_word fit,tail]

def unframe : List Bool → ℕ × List Bool
  | [] => (0,[])
  | false::bs => (0,bs)
  | true::bs =>
    let p := unframe bs
    (p.1+1,p.2)

theorem unframe_eq (w : ℕ) (bs : List Bool) :
    unframe (List.replicate w true ++ false::bs) = (w,bs) := by
  induction w with
  | zero => rfl
  | succ w ih => rw [List.replicate_succ,List.cons_append,unframe,ih]

def encode (H : Mat n) :=
  List.replicate (g H) true ++ false :: ((fields (save H)).flatMap (word (g H)))

def unpack (bs : List Bool) :=
  let p := unframe bs
  parseWords p.1 (p.2.length/p.1) p.2

theorem unpack_encode (H : Mat n) (pos : 0 < H (Fin.last n) (Fin.last n)) :
    unpack (encode H) = fields (save H) := by
  have hg : 0 < g H := by unfold g; omega
  simp only [unpack,encode,unframe_eq,blocks_size,Nat.mul_div_cancel _ hg]
  exact parse_blocks (fields_fit H pos)

theorem archive_size (H : Mat n) :
    (encode H).length ≤ 6 * E n * g H := by
  have base := Budget.e_pos n
  have pos : 0 < g H := by unfold g; omega
  rw [encode,List.length_append,List.length_replicate,List.length_cons,blocks_size]
  have upper := Nat.mul_le_mul_right (g H) (size_le H)
  have lower : g H ≤ E n * g H := Nat.le_mul_of_pos_left _ base
  rw [Nat.mul_assoc] at upper
  rw [Nat.mul_assoc]
  omega

theorem storage_poly (H : Mat n) :
    (encode H).length ≤ 534 * inputBits H ^ 2 * (11 + 4 * inputBits H) := by
  obtain ⟨a,b⟩ := input_bounds H
  have d : (n+1)^4 ≤ inputBits H^2 := by
    rw [show (n+1)^4 = ((n+1)^2)^2 by ring]
    exact Nat.pow_le_pow_left a _
  have e := (Budget.e_bound n).trans (Nat.mul_le_mul_left 89 d)
  have g' : g H ≤ 11 + 4*inputBits H := by unfold g; omega
  apply (archive_size H).trans
  exact Nat.mul_le_mul ((Nat.mul_le_mul_left 6 e).trans (by rw [← Nat.mul_assoc])) g'

def numeral (x : ℕ) := (word (digits x) x).reverse
def fromDigits (bs : List Bool) := readNat bs.reverse

theorem numeral_inv (x : ℕ) : fromDigits (numeral x) = x := by
  rw [fromDigits,numeral,List.reverse_reverse]
  exact read_word Nat.lt_log2_self

def showPair (x : Pair n) := (fun i ↦ numeral (x.1 i), fun i ↦ numeral (x.2 i))

def readBinary (x : (I n → List Bool) × (I n → List Bool)) : Pair n :=
  (fun i ↦ fromDigits (x.1 i),fun i ↦ fromDigits (x.2 i))

theorem binary_roundtrip (x : Pair n) : readBinary (showPair x) = x := by
  simp [readBinary,showPair,numeral_inv]

theorem binary_stream (H : Mat n) (x : Pair n) :
    Original H x ↔ ∃! i, (output H i).map showPair = some (showPair x) := by
  have h (i : ℕ) : (output H i).map showPair = some (showPair x) ↔ output H i = some x := by
    constructor
    · intro eq
      cases e : output H i with
      | none => simp [e] at eq
      | some y =>
        have u : showPair y = showPair x := by simpa only [e,Option.map_some,Option.some.injEq] using eq
        have t := congrArg readBinary u
        rw [binary_roundtrip,binary_roundtrip] at t
        exact congrArg some t
    · intro e; rw [e]; rfl
  simp only [h]
  exact enumerate_iff H x

theorem binary_width {H : Mat n} {x : Pair n} (h : Original H x) (i : I n) :
    ((showPair x).1 i).length ≤ W H + 2 ∧ ((showPair x).2 i).length ≤ W H + 2 := by
  simp only [showPair,numeral,List.length_reverse,word_size]
  exact original_width h i

end Storage
end Fold72
