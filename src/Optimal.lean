import Assembly
import Census

/- There are no unproved parameters. The axiom report records exactly
   which native Boolean evaluations this proof relies on. -/
namespace Nine

theorem optimal :
    Covers 71 rosin ∧ ∀ n s, Covers n s → 71 ≤ n :=
  Speed.sufficient Speed.middle_passes

theorem no70 : ¬ ∃ s, Covers 70 s := by
  rintro ⟨s,hs⟩
  have h := optimal.2 _ _ hs
  omega

theorem least_length :
    (∃ s, Covers 71 s) ∧ ∀ n, (∃ s, Covers n s) → 71 ≤ n := by
  exact ⟨⟨rosin, upper⟩, fun n ⟨s,hs⟩ => optimal.2 n s hs⟩

#print Covers
#print Speed.middle_passes
#print Speed.checkedSevens
#check optimal
#check no70
#check least_length
#print axioms upper
#print axioms optimal
#print axioms no70
#print axioms least_length
end Nine
