import DiveProof
import Support
import SpeedSym
import ParallelEnd
import Endgame

/- Join the arithmetic, search, support and endgame proofs. The symmetry
   argument supplies a representative of each putative counterexample.
   No inference about the final answer is made from a count of outputs. -/
namespace Speed

theorem Rep.read {m : Nat} {a : A} {f : Projection.Table} (h : Rep m a f) :
    ∀ i : Nat, i < 2^m → a[i]?.getD 0 = f (Nine.bitlist m i) := by
  intro i hi
  have e : i < a.size := by rw [h.1]; exact hi
  simpa [atI, Array.getElem?_eq_getElem e, e] using h.2 i hi

theorem canonical_listed (h : middle listed7 inputs4 = true) : CanonicalListed := by
  intro f tr canon
  obtain ⟨z,hz,hg⟩ := Fourth.start_four tr
  have start : Rep 4 (unpack4 z) f := by
    refine ⟨tab_size _ _, ?_⟩
    intro i hi
    unfold unpack4
    rw [tab_at _ hi]
    exact hg _ (by simp)
  have r4 := root_pass h z hz
  unfold fourToFive at r4
  obtain ⟨c5,h5,r5⟩ := run_sound (m:=3) (by decide) tr start r4
  have e5 := canon c5 h5.1 h5.read
  simp only [fiveToSix,e5,Bool.not_true,Bool.false_or] at r5
  obtain ⟨c6,h6,r6⟩ := run_sound (m:=4) (by decide) tr h5 r5
  have e6 := support6_pass tr h6.read
  simp only [sixToSeven,e6,Bool.not_true,Bool.false_or] at r6
  obtain ⟨c7,h7,r7⟩ := run_sound (m:=5) (by decide) tr h6 r6
  have e7 := support7_pass tr h7.read
  simp only [end7,e7,Bool.not_true,Bool.false_or] at r7
  exact finish7 tr h7.read r7

theorem sufficient (h : middle listed7 inputs4 = true) :
    Nine.Covers 71 Nine.rosin ∧ ∀ n s, Nine.Covers n s → 71 ≤ n :=
  optimal_if_canonical (canonical_listed h)

#print axioms canonical_listed
#print axioms sufficient
end Speed
