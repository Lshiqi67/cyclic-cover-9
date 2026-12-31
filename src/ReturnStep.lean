import ReturnBase

/- A converse for the earlier executable specification. We retain every
   previous layer, appending one admissible lifted level at a time. -/
namespace Return
open Projection
open Nine (Agrees Trace bitlist bitlist_size)

theorem closed_trace {f : Table} (h : Partial 9 f) : Trace f := by
  obtain ⟨ht,hb,hg⟩ := h
  have hn := (hg 9 (by decide)).1
  have hc := (covers_iff f hn).mpr (hg 9 (by decide)).2
  have h1 := first_layer hb hn hc ht
  refine ⟨ht,hb,h1.1,h1.2.1,hg,?_⟩
  intro m hm
  exact (lift_iff hm (hb m (by omega)) (hb (m+1) (by omega))).mp (hg _ hm)

theorem good_of_equal {k : Nat} {f g : Table}
    (he : ∀ w, w.length = k → f w = g w) (h : Good g k) : Good f k := by
  constructor
  · intro w hw
    rw [he w hw]
    exact h.1 _ hw
  · intro w hw
    rw [slack,he w hw,adj_congr w (g:=g) (fun u hu _ => he u (hu.trans hw))]
    exact h.2 _ hw

theorem parent_layer {m : Nat} {f g : Table}
    (hp : Partial (m+1) f) (hg : Agrees (m+1) g f) : Layer f g m := by
  intro i hi
  unfold Marg
  rw [hg _ (by simp [hi]),hg _ (by simp [hi]),hg _ (by simp [hi]),hg _ (by simp [hi])]
  exact hp.2.1 m (by omega) i hi

theorem extend {m : Nat} {f g v : Table} (hm : m+2 ≤ 9)
    (hp : Partial (m+1) f) (hg : Agrees (m+1) g f) (hv : Feasible m g v) :
    ∃ t, Partial (m+2) t ∧ Agrees (m+2) (build g v) t := by
  have hmarg := parent_layer hp hg
  have hnext := build_layer hmarg v
  have good := (build_iff hm hmarg v).mpr hv
  let t : Table := fun w => if w.length = m+2 then build g v w else f w
  have small : ∀ w : Word, w.length ≤ m+1 → t w = f w := by
    intro w hw
    simp [t,show w.length ≠ m+2 by omega]
  have eq : ∀ w : Word, w.length = m+2 → t w = build g v w := by
    intro w hw
    simp [t,hw]
  refine ⟨t,⟨?_,?_,?_⟩,fun w hw => (eq w hw).symm⟩
  · rw [small _ (by simp),hp.1]
  · intro k hk i hi
    unfold Marg
    rw [small i (by omega)]
    by_cases e : k = m+1
    · rw [← hg i (by omega),eq _ (by simp [hi,e]),eq _ (by simp [hi,e]),
        eq _ (by simp [hi,e]),eq _ (by simp [hi,e])]
      exact hnext i (by omega)
    · rw [small _ (by simp [hi]; omega),small _ (by simp [hi]; omega),
        small _ (by simp [hi]; omega),small _ (by simp [hi]; omega)]
      exact hp.2.1 k (by omega) i hi
  · intro k hk
    by_cases e : k = m+2
    · subst k
      exact good_of_equal eq good
    · exact good_of_equal (fun w hw => small w (by omega)) (hp.2.2 k (by omega))

theorem width_ok {m : Nat} {f g : Table} (hp : Partial (m+1) f)
    (hg : Agrees (m+1) g f) (i : Word) (hi : i.length = m) :
    0 ≤ span g i := by
  have h : ∀ w : Word, w.length = m+1 → 0 ≤ g w := by
    intro w hw
    rw [hg w hw]
    exact (hp.2.2 _ (Nat.le_refl _)).1 w hw
  simp only [span,Int.le_min]
  exact ⟨⟨h _ (by simp [hi]), h _ (by simp [hi])⟩,h _ (by simp [hi]),h _ (by simp [hi])⟩

theorem listed_of_all {f g : Table} (hall : Nine.AllTracesListed)
    (hp : Partial 9 f) (hg : Agrees 9 g f) : Nine.listed g = true := by
  obtain ⟨r,hr,he⟩ := hall f (closed_trace hp)
  apply List.any_eq_true.mpr
  refine ⟨r,hr,List.all_eq_true.mpr ?_⟩
  intro i hi
  exact decide_eq_true ((hg _ (bitlist_size 9 i)).trans (he i (List.mem_range.mp hi)))

#print axioms extend
#print axioms listed_of_all
end Return
