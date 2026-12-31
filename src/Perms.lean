import Std

namespace Speed

/-- The three nonidentity actions on five-bit indices. Their correspondence
with bit complementation and reversal is proved in SpeedSym. -/
def permutations : List (List Nat) :=
  [
    [31,30,29,28,27,26,25,24,23,22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1,0],
    [0,16,8,24,4,20,12,28,2,18,10,26,6,22,14,30,1,17,9,25,5,21,13,29,3,19,11,27,7,23,15,31],
    [31,15,23,7,27,11,19,3,29,13,21,5,25,9,17,1,30,14,22,6,26,10,18,2,28,12,20,4,24,8,16,0]
  ]

def lexLE (c : Array Int) (i : Nat) : List Nat → Bool
  | [] => true
  | j :: js =>
    let x := c[i]?.getD 0
    let y := c[j]?.getD 0
    if x < y then true else if y < x then false else lexLE c (i+1) js

def canonical (c : Array Int) : Bool :=
  permutations.all (lexLE c 0)

end Speed
