import Codec

/-! # Recover the archive from bits, and use only the recovered graph to stream -/
namespace Fold72
namespace Storage
variable {n : ℕ}

def coordOf (n x : ℕ) : Coord n :=
  if h : x < n+1 then .inl ⟨x,h⟩ else
    if k : x-(n+1) < n+1 then .inr ⟨x-(n+1),k⟩ else .inl 0

theorem coord_of (i : Coord n) : coordOf n (serial i) = i := by
  rcases i with i|j
  · simp [coordOf,serial,i.isLt]
  · simp only [serial,Sum.elim_inr,coordOf,dif_neg (show ¬ n+1+j.val < n+1 by omega),
      Nat.add_sub_cancel_left,dif_pos j.isLt]

def table : List (Coord n) → List ℕ → Coord n → ℕ
  | i::is, x::xs, j => if i = j then x else table is xs j
  | _, _, _ => 0

theorem table_ok (l : List (Coord n)) (x : Coord n → ℕ) (i : Coord n) (h : i ∈ l) :
    table l (l.map x) i = x i := by
  induction l with
  | nil => contradiction
  | cons j l ih =>
    rw [List.map_cons,table]
    by_cases e : j = i
    · simp [e]
    · exact (if_neg e).trans (ih ((List.mem_cons.mp h).resolve_left (Ne.symm e)))

def readArcs (n : ℕ) : List ℕ → List (Rule (Coord n))
  | i::k::j::l::xs => ⟨coordOf n i,k,coordOf n j,l⟩ :: readArcs n xs
  | _ => []

theorem read_arcs (r : List (Rule (Coord n))) :
    readArcs n (r.flatMap quadruple) = r := by
  induction r with
  | nil => rfl
  | cons e r ih =>
    rcases e with ⟨i,k,j,l⟩
    simp only [List.flatMap_cons,quadruple,List.cons_append,List.nil_append,readArcs,coord_of,ih]

def load (n : ℕ) (xs : List ℕ) : Archive n :=
  let l := Graph.coords (Coord n)
  let body := xs.drop 2
  let rest := body.drop l.length
  ⟨table l (body.take l.length),table l (rest.take l.length),readArcs n (rest.drop l.length)⟩

theorem load_fields (a : Archive n) : load n (fields a) = a := by
  have back (p : Coord n → ℕ) :
      table (Graph.coords (Coord n)) ((Graph.coords (Coord n)).map p) = p :=
    funext fun i ↦ table_ok _ _ i (Graph.mem_coords i)
  rcases a with ⟨u,v,r⟩
  let l := Graph.coords (Coord n)
  have lu : (l.map u).length = l.length := List.length_map _
  have lv : (l.map v).length = l.length := List.length_map _
  simp only [load,fields,List.append_assoc,List.cons_append,List.nil_append,List.drop_succ_cons,
    List.drop_zero]
  rw [List.take_left' lu,List.drop_left' lu,List.take_left' lv,List.drop_left' lv,read_arcs,back,back]

def readData (xs : List ℕ) : Σ k, Archive k :=
  let k := xs.headD 0 - 1
  ⟨k,load k xs⟩

def restoreData (bs : List Bool) : Σ k, Archive k := readData (unpack bs)

theorem restore_data (H : Mat n) (pos : 0 < H (Fin.last n) (Fin.last n)) :
    restoreData (encode H) = ⟨n,save H⟩ := by
  rw [restoreData,unpack_encode H pos]
  change (⟨n,load n (fields (save H))⟩ : Σ k, Archive k) = _
  rw [load_fields]

def ask (a : Archive n) (p : Coord n → Option ℕ) :=
  Graph.search a.arcs (capPin a.span p) (floorPin p)

theorem ask_ok (H : Mat n) (p : Coord n → Option ℕ) :
    ask (save H) p = extend (rules H) (width H) p := by
  have pred : Target (save H).arcs (save H).span = Target (rules H) (width H) := by
    funext z
    apply propext
    exact ⟨fun h ↦ ⟨h.1,(clip_sat h.1 _).mp h.2⟩,fun h ↦ ⟨h.1,(clip_sat h.1 _).mpr h.2⟩⟩
  have left := extend_best (save H).arcs (save H).span p
  rw [pred] at left
  have right := extend_best (rules H) (width H) p
  rw [ask,Graph.search_eq_extend]
  cases e : extend (save H).arcs (save H).span p with
  | none => exact (right.none_iff.mpr (left.none_iff.mp e)).symm
  | some z =>
    obtain ⟨y,ey,hy⟩ := right.least z (left.sound z e)
    obtain ⟨x,ex,hx⟩ := left.least y (right.sound y ey)
    rw [e] at ex
    cases ex
    rw [ey,le_antisymm hx hy]

def beginAt (a : Archive n) : Option (Ticket n) := (ask a (fun _ ↦ none)).map fun z ↦ (z,0)

def advance (a : Archive n) (c : Ticket n) : Option (Ticket n) :=
  if c.2 < limit (read a c.1) then some (c.1,c.2+1) else
    ((branchList a.span c.1).findSome? (fun b ↦ ask a (pin c.1 b))).map fun z ↦ (z,0)

theorem begin_at (H : Mat n) : beginAt (save H) = start H := by
  rw [beginAt,ask_ok]
  rfl

theorem advance_eq (H : Mat n) : advance (save H) = following H := by
  funext c
  simp only [advance,ask_ok]
  rfl

def sequence (a : Archive n) : ℕ → Option (Ticket n)
  | 0 => beginAt a
  | i+1 => (sequence a i).bind (advance a)

theorem sequence_eq (H : Mat n) (i : ℕ) : sequence (save H) i = stage H i := by
  induction i with
  | zero => exact begin_at H
  | succ i ih => rw [sequence,ih,advance_eq,stage]

def emit (a : Archive n) (i : ℕ) := ((sequence a i).map (decode a)).map showPair

theorem emit_eq (H : Mat n) (i : ℕ) :
    emit (save H) i = (output H i).map showPair := by
  rw [emit,sequence_eq,output]
  rfl

theorem emit_iff (H : Mat n) (x : Pair n) :
    Original H x ↔ ∃! i, emit (save H) i = some (showPair x) := by
  simp only [emit_eq]
  exact binary_stream H x

end Storage
end Fold72
