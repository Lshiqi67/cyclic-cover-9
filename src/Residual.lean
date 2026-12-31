import LiftInit
import Charge

/- A solution fixes one value at each coordinate. The two budgets pay
   for the portion above the minimum and below the maximum, respectively.
   This proof concerns the exact arrays traversed by Sprint.dive. -/
namespace Speed
open Projection
open Nine (bitlist bitlist_size number)

def left (m p : Nat) (v : Table) : Table := fun w =>
  if w.length = m ∧ number w < p then v w else 0

def Budget (m p : Nat) (d : Int) (v : Table) (a : A) : Prop :=
  a.size = 2^m ∧ ∀ j, j < 2^m → row d (left m p v) (bitlist m j) ≤ atI a j

theorem left_succ (m i : Nat) (v : Table) (hi : i < 2^m) :
    left m (i+1) v =
      fun w => left m i v w + point (bitlist m i) (v (bitlist m i)) w := by
  funext w
  by_cases e : w = bitlist m i
  · subst w
    simp [point,left,Nine.number_bits hi]
  have ne : w.length = m → number w ≠ i := by
    intro hw he
    apply e
    rw [← he, ← hw, Nine.bits_number]
  simp only [left,point,e,↓reduceIte,Int.add_zero]
  split <;> split <;> first | rfl | (exfalso; apply ne <;> omega)

theorem left_full (m : Nat) (v : Table) (d : Int) (w : Word) (hw : w.length = m) :
    row d (left m (2^m) v) w = row d v w := by
  have h : ∀ u : Word, u.length = m → left m (2^m) v u = v u := by
    intro u hu
    have hlt := Nine.number_lt u
    rw [hu] at hlt
    simp [left,hu,hlt]
  rw [row,row,h w hw,adj_congr w (g := v) (fun u hu _ => h u (hu.trans hw))]

theorem left_nonneg {m : Nat} {v : Table}
    (hv : NN v m) (p : Nat) (d : Int) (hd : 0 ≤ d) (j : Nat) :
    0 ≤ row d (left m p v) (bitlist m j) := by
  have h : Box m (left m p v) (left m p v) := by
    intro w hw
    have hh := hv w hw
    unfold left
    split <;> omega
  exact (row_bounds h _ (bitlist_size m j) _ hd).1

theorem budget_ok {m p : Nat} {d : Int} {v : Table} {a : A}
    (ha : Budget m p d v a) (hv : NN v m) (hd : 0 ≤ d) :
    a.any (fun z => decide (z < 0)) = false := by
  apply Array.any_eq_false.mpr
  intro j hj
  have h := ha.2 j (by rw [←ha.1]; exact hj)
  have hh := left_nonneg hv p d hd j
  simp [atI,hj] at h
  simp only [decide_eq_true_eq]
  omega

theorem consume {m i : Nat} {d : Int} {v : Table} {a : A}
    (hm : 3 ≤ m ∧ m ≤ 5) (hi : i < 2^m) (hd : 0 < d)
    (hv : NN v m) (ha : Budget m (i+1) d v a) :
    v (bitlist m i) ≤ capAt m d a i ∧
    Budget m i d v (Speed.charge m d a i (v (bitlist m i))) := by
  have hh (j : Nat) (hj : j < 2^m) :
      row d (left m i v) (bitlist m j) +
        coeff d (bitlist m j) (bitlist m i) * v (bitlist m i) ≤ atI a j := by
    have h := ha.2 j hj
    rw [left_succ m i v hi,row_add,row_point _ _ _ _ (by simp)] at h
    exact h
  refine ⟨fits_cap m hm a i hi d _ hd ?_,by rw [charge_size,ha.1],?_⟩
  · intro j hj
    have h := hh j hj
    have h0 := left_nonneg hv i d (by omega) j
    omega
  · intro j hj
    rw [charged m hm a ha.1 i j hi hj]
    have h := hh j hj
    omega

theorem start_budget {m : Nat} {f : Table} {a b : A} {v : Table}
    (hv : Feasible m f v)
    (hu : Rep m a (Projection.upper (m+2) f))
    (ht : Rep m b (fun i => row (q (m+2)) (span f) i - lower (m+2) f i)) :
    Budget m (2^m) (q (m+2)) v a ∧
    Budget m (2^m) (q (m+2)) (dual (span f) v) b := by
  refine ⟨⟨hu.1,?_⟩,⟨ht.1,?_⟩⟩
  · intro j hj
    rw [left_full _ _ _ _ (by simp),hu.2 j hj]
    exact (hv.2 _ (by simp)).2
  · intro j hj
    have hsum : row (q (m+2)) v (bitlist m j) +
        row (q (m+2)) (dual (span f) v) (bitlist m j) =
        row (q (m+2)) (span f) (bitlist m j) := by
      rw [← row_add]
      congr 2
      funext i
      unfold dual
      omega
    rw [left_full _ _ _ _ (by simp),ht.2 j hj]
    dsimp only
    have hh := (hv.2 (bitlist m j) (by simp)).1
    omega

theorem interval_covers {f : Int → Bool} {x z : Int} {n : Nat}
    (hx : x ≤ z) (hz : z < x+(n:Int)) (h : interval f x n = true) : f z = true := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    rw [interval, Bool.and_eq_true] at h
    by_cases e : z = x
    · exact e.symm ▸ h.1
    · exact ih (by omega) (by omega) h.2

def Current (m p : Nat) (f : Table) (x : A) : Prop :=
  x.size = 2^m ∧ ∀ j, j < 2^m →
    atI x j = if j < p then low f (bitlist m j) else corner f (bitlist m j)

theorem pin_current {m i : Nat} {f : Table} {x : A} (hi : i < 2^m)
    (h : Current m (i+1) f x) :
    Current m i f (setA x i (atI x i + choice f f (bitlist m i))) := by
  have hi' : i < x.size := by rw [h.1]; exact hi
  simp only [setA,dite_eq_left hi']
  refine ⟨by simp [h.1], ?_⟩
  intro j hj
  have hj' : j < x.size := by rw [h.1]; exact hj
  have h1 := h.2 j hj
  have h2 := h.2 i hi
  by_cases e : i = j
  · subst j
    simp [atI, hi',choice] at h2 ⊢
    omega
  · simp [atI, hj',e] at h1 ⊢
    split <;> split at h1 <;> first | assumption | omega

theorem assign_zero {x : A} {i : Nat} (hi : i < x.size) :
    setA x i (atI x i + 0) = x := by
  simp [setA,atI,hi]

#print axioms consume
#print axioms start_budget
end Speed
