import Assembly

/- Explicit trust boundary: this theorem does not use either native
   evaluation axiom. Neither the cardinality 9944 nor a hash-table
   correctness assumption occurs in the hypotheses. -/
namespace Speed
open Speed.EndTree

theorem classified_if_checks
    (exhaustive : middle listed7 inputs4 = true)
    (leaves : sevens.all run8 = true) : CanonicalListed := by
  intro f tr canonical_f
  obtain ⟨z,hz,hg⟩ := Fourth.start_four tr
  have start : Rep 4 (unpack4 z) f := by
    refine ⟨tab_size _ _,?_⟩
    intro i hi
    unfold unpack4
    rw [tab_at _ hi]
    exact hg _ (by simp)
  have r4 := root_pass exhaustive z hz
  unfold fourToFive at r4
  obtain ⟨c5,h5,r5⟩ := run_sound (m:=3) (by decide) tr start r4
  simp only [fiveToSix,canonical_f c5 h5.1 h5.read,Bool.not_true,Bool.false_or] at r5
  obtain ⟨c6,h6,r6⟩ := run_sound (m:=4) (by decide) tr h5 r5
  simp only [sixToSeven,support6_pass tr h6.read,Bool.not_true,Bool.false_or] at r6
  obtain ⟨c7,h7,r7⟩ := run_sound (m:=5) (by decide) tr h6 r6
  simp only [end7,support7_pass tr h7.read,Bool.not_true,Bool.false_or] at r7
  obtain ⟨_,ha,ok⟩ := contains_sound (m:=7) h7.read leaves r7
  exact eighth_sound tr ha ok

theorem kernel_implication
    (exhaustive : middle listed7 inputs4 = true)
    (leaves : sevens.all run8 = true) :
    Nine.Covers 71 Nine.rosin ∧ ∀ n s, Nine.Covers n s → 71 ≤ n :=
  optimal_if_canonical (classified_if_checks exhaustive leaves)

#check kernel_implication
#print axioms kernel_implication
end Speed
