import ReturnProof

/- The older two-coordinate search can also be closed by the classification. -/
namespace Return
open Projection

theorem from_two (p : Nat × Nat) (hp : p ∈ First.pairs) :
    ∃ f, Partial 2 f ∧ Nine.Agrees 2 (Nine.root2 p) f := by
  obtain ⟨a,x⟩ := p
  obtain ⟨f,hb,hs,h1,h2,ha,hx⟩ := First.two_sound a x hp
  obtain ⟨_,h01,h10,h11⟩ := First.formula f hb hs
  have h0 : Good f 0 :=
    ⟨project_nonneg (hb 0 (by decide)) h1.1,
      project_nonneg (slack_layer (by decide) (hb 0 (by decide))) h1.2⟩
  refine ⟨f,⟨hs,fun k hk => hb k (by omega),?_⟩,?_⟩
  · intro k hk
    have : k=0 ∨ k=1 ∨ k=2 := by omega
    rcases this with rfl|rfl|rfl <;> assumption
  · intro w hw
    match w with
    | [b,c] => cases b <;> cases c <;> simp only [Nine.root2, h01,h10,h11,ha,hx]
    | [] | [_] | _::_::_::_ => simp at hw

theorem seven_lifts_iff : Nine.checkEnumeration = true ↔ Nine.AllTracesListed := by
  refine ⟨Nine.all_traces_if_enumerated, ?_⟩
  intro hall
  apply List.all_eq_true.mpr
  intro p hp
  obtain ⟨f,hf,hg⟩ := from_two p hp
  exact complete_walk hall (d:=7) (m:=1) (by decide) hf hg

#print axioms seven_lifts_iff
end Return
