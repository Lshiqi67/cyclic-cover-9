import Final

namespace Return
open Nine Projection Narrow

/-- When every coordinate has been pinned, the range test is exact,
    including a zero or negative diagonal coefficient. -/
private theorem feasible_leaf {m : Nat} {g a b : Projection.Table}
    (ha : Box m a (span g)) (eq : Agrees m a b)
    (h : possible m g a b = true) : Feasible m g a := by
  refine ⟨ha, ?_⟩
  intro i hi
  have e : adj i b = adj i a :=
    adj_congr i (fun j hj _ => (eq j (hj.trans hi)).symm)
  have hr := of_decide_eq_true (List.all_eq_true.mp h i (in_cube.mpr hi))
  simpa only [minRow, maxRow, row, ← eq i hi, e, ite_self] using hr

private theorem visit_rest {m : Nat} {g : Projection.Table}
    {accept : Projection.Table → Bool}
    (hs : ∀ v, Feasible m g v → accept (build g v) = true)
    (hw : ∀ i : Word, i.length = m → 0 ≤ span g i)
    (js : List Word) (a b : Projection.Table)
    (ha : Box m a (span g)) (hb : Box m b (span g))
    (fixed : ∀ i : Word, i.length = m → i ∉ js → a i = b i) :
    visit m g accept js a b = true := by
  induction js generalizing a b with
  | nil =>
    rw [visit]
    split
    · exact hs a (feasible_leaf ha (fun i hi => fixed i hi (by simp)) (by assumption))
    · rfl
  | cons j js ih =>
    rw [visit]
    split
    · apply List.all_eq_true.mpr
      intro z hz
      have hzr := List.mem_range.mp hz
      have pin_box (v : Projection.Table) (hv : Box m v (span g)) :
          Box m (pin v j z) (span g) := by
        intro i hi
        by_cases h : i = j
        · subst i
          have := hw j hi
          simp only [pin, ↓reduceIte]
          omega
        · simpa only [pin, h, ↓reduceIte] using hv i hi
      refine ih _ _ (pin_box a ha) (pin_box b hb) ?_
      intro i hi hn
      by_cases h : i = j
      · simp [pin,h]
      · simpa [pin,h] using fixed i hi (by simp [h,hn])
    · rfl

theorem visit_complete {m : Nat} {g : Projection.Table}
    {accept : Projection.Table → Bool}
    (hs : ∀ v, Projection.Feasible m g v → accept (Projection.build g v) = true)
    (hw : ∀ i : Word, i.length = m → 0 ≤ Projection.span g i) :
    Nine.visit m g accept (Nine.cube m) (fun _ => 0) (Projection.span g) = true := by
  refine visit_rest hs hw _ _ _ ?_ ?_ ?_
  · exact fun i hi => ⟨Int.le_refl _, hw i hi⟩
  · exact fun i hi => ⟨hw i hi, Int.le_refl _⟩
  · exact fun i hi hn => False.elim (hn (in_cube.mpr hi))

#print axioms visit_complete
end Return
