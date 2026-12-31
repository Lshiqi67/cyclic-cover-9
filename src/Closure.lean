import SpeedSym

/-! Restore all nine-bit profiles from canonical representatives.
The finite closure check is independent of the enumeration of the middle
layers. It tests equality of sorted edge lists with all 70 multiplicities.
The theorem below deduces equality of the counts for each of the 512 words. -/

namespace Speed
open Nine (Row table edges bitlist)

def allSym : List Sym := (false,false) :: others

theorem allSym_mem (g : Sym) : g ∈ allSym := by
  rcases g with ⟨a,b⟩
  cases a <;> cases b <;> decide

def edgeImages : List (List Nat) := table.map edges

def moved (g : Sym) (l : List Nat) := (l.map (idx g 9)).mergeSort

def closureCheck : Bool :=
  edgeImages.all fun l => allSym.all fun g => edgeImages.contains (moved g l)

/-- Only the finite closure of the 952-row file is checked by this extra
native evaluation. The implication from a successful check is separate. -/
theorem closure_ok : closureCheck = true := by native_decide

theorem closure_perm_of_check (hc : closureCheck = true) (g : Sym) (r : Row)
    (hr : r ∈ table) :
    ∃ s ∈ table, ((edges r).map (idx g 9)).Perm (edges s) := by
  have he : edges r ∈ edgeImages := List.mem_map.mpr ⟨r,hr,rfl⟩
  have h := List.all_eq_true.mp (List.all_eq_true.mp hc _ he) g (allSym_mem g)
  have ht : moved g (edges r) ∈ edgeImages := List.contains_iff_mem.mp h
  obtain ⟨s,hs,eq⟩ := List.mem_map.mp ht
  refine ⟨s,hs,?_⟩
  rw [eq]
  exact (List.mergeSort_perm _ _).symm

theorem count_moved (g : Sym) (r : Row) (x : Nat) (hx : x < 512) :
    ((edges r).map (idx g 9)).count x = (edges r).count (idx g 9 x) := by
  rw [List.count_eq_countP,List.count_eq_countP,List.countP_map]
  apply List.countP_congr
  intro y hy
  have hb : y < 512 := Nine.decode_lt _ _ y hy
  simp only [Function.comp_apply, beq_iff_eq]
  constructor
  · intro h
    rw [← h,idx_idx g 9 y hb]
  · intro h
    rw [h,idx_idx g 9 x hx]

/-- Both directions use the same involution, including any tied
representatives. No uniqueness assumption on table entries is needed. -/
theorem closure_counts (hc : closureCheck = true) (g : Sym) (r : Row) (hr : r ∈ table) :
    ∃ s ∈ table, (∀ x < 512, (edges r).count (idx g 9 x) = (edges s).count x) ∧
      (∀ x < 512, (edges s).count (idx g 9 x) = (edges r).count x) := by
  obtain ⟨s,hs,hp⟩ := closure_perm_of_check hc g r hr
  have h (x : Nat) (hx : x < 512) : (edges r).count (idx g 9 x) = (edges s).count x :=
    (count_moved g r x hx).symm.trans (hp.count_eq x)
  refine ⟨s,hs,h,?_⟩
  intro x hx
  rw [← h _ (idx_bound g 9 x),idx_idx g 9 x hx]

theorem listed_of_canonical_and_closure (hc : closureCheck = true)
    (h : CanonicalListed) : Nine.AllTracesListed := by
  intro f tr
  obtain ⟨g,hg⟩ := canonical_exists f
  obtain ⟨r,hr,he⟩ := h _ (trace_transformed g tr) hg
  obtain ⟨s,hs,hsr,_⟩ := closure_counts hc g r hr
  refine ⟨s,hs,?_⟩
  intro x hx
  have h₁ := he (idx g 9 x) (idx_bound g 9 x)
  rw [transProfile,idx_bits,involutive,hsr x hx] at h₁
  exact h₁

theorem all_listed_of_canonical (h : CanonicalListed) : Nine.AllTracesListed :=
  listed_of_canonical_and_closure closure_ok h

#print axioms closure_ok
#print axioms closure_counts
#print axioms listed_of_canonical_and_closure
#print axioms all_listed_of_canonical

end Speed
