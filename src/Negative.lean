import Runners
import Endgame

namespace Control
open Speed

-- This exact projected path is known to survive the middle search.
def root4 : A := #[8,3,3,5,4,4,5,3,3,5,5,3,4,4,3,8]
def omitted : A := #[
  5,1,1,0,0,1,0,0,0,0,0,1,0,1,1,0,
  0,0,0,1,0,0,1,1,1,0,1,1,1,1,0,0,
  0,0,0,1,1,0,1,1,0,1,1,0,1,0,0,1,
  1,1,0,0,1,1,1,0,0,1,1,0,0,0,0,1,
  1,0,0,0,0,0,1,1,0,1,0,1,1,1,1,0,
  0,1,1,1,1,1,0,0,1,0,1,0,0,0,0,1,
  1,0,0,1,0,1,1,0,1,1,1,0,0,1,0,0,
  0,0,1,1,1,0,0,0,0,1,0,0,1,0,1,5]

def complete : Bool := middle listed7 #[root4]
def dropped : Bool := middle (fun c => listed7 c && c != omitted) #[root4]

-- Check each position independently, including slices ending on both
-- sides of a boundary and a second boundary.
def slices : Bool := [0,1,31,32,33,63,64,65,95,96,97].all fun n =>
  let a := (Array.range n).map (fun (i : Nat) => #[Int.ofNat i])
  parallelAll (fun _ => true) a &&
    (List.range n).all (fun i => !parallelAll (fun x => atI x 0 != i) a)

theorem reject_omission :
    listed7 omitted = true ∧ complete = true ∧ dropped = false ∧ slices = true := by
  native_decide

#check reject_omission
#print axioms reject_omission
end Control
