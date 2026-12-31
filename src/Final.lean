import Audit
import Third

namespace Nine
open Projection

/-- Coordinates (a,x,X,Y) are the counts of 0, 00, 000 and 010. -/
def start3 (p : Third.Quad) : Projection.Table :=
  let (a,x,X,Y) := p
  let b : Int := (a : Int) - x
  let c : Int := 70 - 2*(a : Int) + x
  fun w => match w with
    | [false,false,false] => X
    | [false,false,true]  => (x : Int)-X
    | [false,true,false]  => Y
    | [false,true,true]   => b-Y
    | [true,false,false]  => (x : Int)-X
    | [true,false,true]   => b-x+X
    | [true,true,false]   => b-Y
    | [true,true,true]    => c-b+Y
    | _ => 0

theorem start_three {f : Projection.Table} (tr : Trace f) :
    ∃ p ∈ Third.triples, Agrees 3 (start3 p) f := by
  have h := tr.2.2.2.2.1
  have g1 := h 1 (by decide)
  have g2 := h 2 (by decide)
  have g3 := h 3 (by decide)
  obtain ⟨a,x,X,Y,hp,nd⟩ := Third.three_complete tr.2.1 tr.1 g1 g2 g3
  refine ⟨(a,x,X,Y),hp,?_⟩
  have hr := Third.reconstruct tr.2.1 tr.1 nd
  dsimp only at hr
  intro w hw
  match w with
  | [i,j,k] =>
    cases i <;> cases j <;> cases k <;> simp only [start3] <;> omega
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at hw

/-- Six lifts from the 4,146 third-layer seeds. This closed Boolean has
    not been evaluated by the kernel. It is an explicit premise. -/
def checkSixLifts : Bool :=
  Third.triples.all (fun p => walk listed 6 2 (start3 p))

theorem classification_if_six_lifts (run : checkSixLifts = true) : Classification := by
  apply classification_of_traces
  intro f tr
  obtain ⟨p,hp,hg⟩ := start_three tr
  exact walk_sound tr (d:=6) (m:=2) (by decide) hg (List.all_eq_true.mp run p hp)

theorem optimal_if_six_lifts (run : checkSixLifts = true) :
    Nine.Covers 71 rosin ∧ ∀ n s, Nine.Covers n s → 71 ≤ n :=
  optimal_if_complete (classification_if_six_lifts run)

#print checkSixLifts
#check Third.count_three
#check Nine.upper
#check lower52
#check counterexample_forces_omission
#check optimal_if_six_lifts
#print axioms start_three
#print axioms classification_if_six_lifts
#print axioms optimal_if_six_lifts
end Nine
