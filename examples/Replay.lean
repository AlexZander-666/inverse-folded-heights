import Complete

/-! # Executable regression on exactly the pinned controls. The general proofs are in Complete. -/
namespace Fold72.Replay
open Controls Budget

def readTwo (x : Pair 1) := (x.1 0,x.1 1,x.2 0,x.2 1)
def readOne (x : Pair 0) := (x.1 0,x.2 0)

def ex := (List.range 4).map fun i ↦ (output (matrix 3) i).map readTwo
def hooks (h : ℕ) := (List.range (h+1)).map fun i ↦ (output (hook h) i).map readOne

def maskCheck :=
  let w := width (matrix 6)
  (valid (rules (matrix 6)) w witness, valid (damaged (matrix 6)) w witness)

#eval ex
#eval maskCheck
#eval hooks 1
#eval hooks 5
#eval timedDecide (matrix 3)
#eval timedDecide (matrix 6)
#eval timedDecide (hook 1)
#eval timedDecide (hook 5)

#guard ex == [some (1,0,3,0),some (2,0,2,0),some (3,0,1,0),none]
#guard maskCheck == (false,true)
#guard hooks 1 == [some (0,0),none]
#guard hooks 5 == [some (3,1),some (1,3),some (4,0),some (2,2),some (0,4),none]
#guard (timedDecide (matrix 3)).1 == (false,false)
#guard (timedDecide (matrix 6)).1 == (true,false)
#guard (timedDecide (hook 1)).1 == (false,true)
#guard (timedDecide (hook 5)).1 == (false,false)

open Storage

def roundtrip {n : ℕ} (H : Mat n) : Bool :=
  let wire := encode H
  let fields' := unpack wire
  let a := load n fields'
  fields' == fields (save H) && fields a == fields (save H) &&
    decisions a == (emptyB H,uniqueB H)

def replayed {n : ℕ} (H : Mat n) (i : ℕ) :=
  let a := load n (unpack (encode H))
  (emit a i).map readBinary

#eval [roundtrip (matrix 3),roundtrip (matrix 6),roundtrip (hook 1),roundtrip (hook 5)]
#guard roundtrip (matrix 3)
#guard roundtrip (matrix 6)
#guard roundtrip (hook 1)
#guard roundtrip (hook 5)
#guard (List.range 4).map (fun i ↦ (replayed (matrix 3) i).map readTwo) == ex
#guard (replayed (matrix 6) 0).isNone
#guard (List.range 2).map (fun i ↦ (replayed (hook 1) i).map readOne) == hooks 1
#guard (List.range 6).map (fun i ↦ (replayed (hook 5) i).map readOne) == hooks 5

end Fold72.Replay
