import Input

namespace Speed

/-- The final slice is clipped by extract. The index quotient selects
    an existing task, and the remainder selects an element of its slice. -/
theorem parallelAll_sound {p : A → Bool} {xs : Array A}
    (h : parallelAll p xs = true) : ∀ i (hi : i < xs.size), p xs[i] = true := by
  intro i hi
  let j := i / 32
  let k := i % 32
  have hj : j < xs.size / 32 + 1 := by unfold j; omega
  have hk : k < (xs.extract (j * 32) (j * 32 + 32)).size := by
    rw [Array.size_extract]
    unfold j k
    omega
  have he : j * 32 + k = i := by unfold j k; omega
  unfold parallelAll at h
  dsimp only at h
  have ha : (xs.extract (j * 32) (j * 32 + 32)).all p = true :=
    List.all_eq_true.mp h _ (List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩)
  have hb := Array.all_eq_true.mp ha k hk
  rw [Array.getElem_extract] at hb
  simpa only [he] using hb

theorem root_pass {last : A → Bool} (h : middle last inputs4 = true)
    (z : Fourth.Seed) (hz : z ∈ Fourth.seeds) : fourToFive last (unpack4 z) = true := by
  have hm : unpack4 z ∈ inputs4 := by
    unfold inputs4
    exact List.mem_toArray.mpr (List.mem_map.mpr ⟨z,hz,rfl⟩)
  obtain ⟨i,hi,he⟩ := Array.getElem_of_mem hm
  rw [←he]
  exact parallelAll_sound h i hi

#print axioms parallelAll_sound
#print axioms root_pass
end Speed
