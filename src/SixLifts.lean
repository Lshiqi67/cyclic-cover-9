import SevenReturn
import Census

namespace Nine

theorem six_lifts_verified : checkSixLifts = true :=
  Return.restore Speed.middle_passes

theorem full_classification : Classification :=
  classification_if_six_lifts six_lifts_verified

theorem earlier_check_verified : checkEnumeration = true :=
  Return.seven_lifts_iff.mpr (Return.six_lifts_iff.mp six_lifts_verified)

theorem by_original_reduction :
    Covers 71 rosin ∧ ∀ n s, Covers n s → 71 ≤ n :=
  optimal_if_six_lifts six_lifts_verified

#print six_lifts_verified
#check full_classification
#check by_original_reduction
#print axioms six_lifts_verified
#print axioms earlier_check_verified
#print axioms full_classification
#print axioms by_original_reduction
end Nine
