import Final
namespace Return
open Projection

def Partial (n : Nat) (f : Projection.Table) : Prop :=
  f [] = 70 ∧ (∀ k, k < n → Layer f f k) ∧ ∀ k, k ≤ n → Good f k

end Return
