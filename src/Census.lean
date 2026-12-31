import Input
import Endgame

/- The native proof is deliberately separate from all the search
   correctness lemmas. Compile the pure Lean modules Masks, Perms,
   Sprint and Runners with this toolchain before running this file. -/
namespace Speed
theorem middle_passes : middle listed7 inputs4 = true := by
  native_decide

#print axioms middle_passes
end Speed
