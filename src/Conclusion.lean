import Upper
import Table

namespace Nine
/-- The only unproved mathematical premise used for this lower bound.
    Completeness is about *all balanced covers*, including disconnected ones. -/
def Classification : Prop := Complete table

/-- Any short covering sequence would give an explicitly missing balanced row.
    This implication is unconditional. -/
theorem counterexample_forces_omission {n : Nat} {s : Nat → Bool}
    (hc : Covers n s) (hn : n ≤ 70) :
    Admissible (padded n s) ∧ ∀ r ∈ table, ¬ (padded n s).Perm (edges r) := by
  refine ⟨pad hc hn, ?_⟩
  intro r hr hp
  exact padded_not_separated n s
    (separated_perm hp (checkedCut_sound (List.all_eq_true.mp table_ok r hr)))

theorem optimal_if_complete (h : Classification) :
    Covers 71 rosin ∧ ∀ n s, Covers n s → 71 ≤ n :=
  ⟨upper, reduce_to_table table_ok h⟩

#print Classification
#print Complete
#print Admissible
#print Covers
#check counterexample_forces_omission
#check optimal_if_complete
#print axioms upper
#print axioms pad
#print axioms padded_not_separated
#print axioms table_size
#print axioms table_ok
#print axioms counterexample_forces_omission
#print axioms optimal_if_complete
end Nine
