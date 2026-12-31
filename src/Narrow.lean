import Projection

/- The second enumerator contracts all variable intervals. These lemmas
   concern its integer inequalities, not execution of C# or AVX2. -/
namespace Narrow
open Projection

def Inside (m : Nat) (a x b : Table) : Prop :=
  ∀ j, j.length = m → a j ≤ x j ∧ x j ≤ b j

def minRow (d : Int) (a b : Table) (i : Word) :=
  d * (if d < 0 then b i else a i) + adj i a

def maxRow (d : Int) (a b : Table) (i : Word) :=
  d * (if d < 0 then a i else b i) + adj i b

theorem row_range {m : Nat} {a x b : Table} (h : Inside m a x b)
    (d : Int) (i : Word) (hi : i.length = m) :
    minRow d a b i ≤ row d x i ∧ row d x i ≤ maxRow d a b i := by
  have ha := adj_mono i (f:=a) (g:=x) fun j hj => (h j (hj.trans hi)).1
  have hb := adj_mono i (f:=x) (g:=b) fun j hj => (h j (hj.trans hi)).2
  have hh := h i hi
  unfold minRow maxRow row
  split
  next hd =>
    exact ⟨Int.add_le_add (Int.mul_le_mul_of_nonpos_left (by omega) hh.2) ha,
           Int.add_le_add (Int.mul_le_mul_of_nonpos_left (by omega) hh.1) hb⟩
  next hd =>
    exact ⟨Int.add_le_add (Int.mul_le_mul_of_nonneg_left hh.1 (by omega)) ha,
           Int.add_le_add (Int.mul_le_mul_of_nonneg_left hh.2 (by omega)) hb⟩

theorem one_neighbour {i j : Word} {a b : Table}
    (hle : ∀ t, t.length = i.length → a t ≤ b t)
    (hj : j.length = i.length) (he : ham i j = 1) :
    b j - a j ≤ adj i b - adj i a := by
  have h : adj i (fun t => a t + point j (b j - a j) t) ≤ adj i b := by
    apply adj_mono
    intro t ht
    have ht' := hle t ht
    by_cases e : t = j <;> simp [point, e] <;> omega
  rw [adj_add, adj_point _ _ _ hj, ite_eq_left he] at h
  omega

/-- Slacks Q = maxRow - L, R = U - minRow. For a negative coefficient
    the two slacks trade places. A zero coefficient gives no restriction. -/
def Retained (a z b D Q R : Int) : Prop :=
  0 ≤ Q ∧ 0 ≤ R ∧ a ≤ z ∧ z ≤ b ∧
  (0 < D → b-Q/D ≤ z ∧ z ≤ a+R/D) ∧
  (D < 0 → b-R/(-D) ≤ z ∧ z ≤ a+Q/(-D))

theorem division (a z b D Q R : Int) (hd : 0 < D)
    (hq : D*(b-z) ≤ Q) (hr : D*(z-a) ≤ R) :
    b-Q/D ≤ z ∧ z ≤ a+R/D := by
  rw [Int.mul_comm] at hq hr
  have := (Int.le_ediv_iff_mul_le hd).mpr hq
  have := (Int.le_ediv_iff_mul_le hd).mpr hr
  omega

theorem retain {m : Nat} {a x b : Table} (h : Inside m a x b)
    (d L U : Int) (i j : Word) (hi : i.length = m) (hj : j.length = m)
    (hs : L ≤ row d x i ∧ row d x i ≤ U) :
    Retained (a j) (x j) (b j) (coeff d i j)
      (maxRow d a b i - L) (U - minRow d a b i) := by
  have hr := row_range h d i hi
  have hh := h j hj
  refine ⟨by omega, by omega, hh.1, hh.2, ?_⟩
  have ax : ∀ t, t.length = i.length → a t ≤ x t := fun t ht => (h t (ht.trans hi)).1
  have xb : ∀ t, t.length = i.length → x t ≤ b t := fun t ht => (h t (ht.trans hi)).2
  have ha := adj_mono i ax
  have hb := adj_mono i xb
  unfold row at hs
  unfold maxRow minRow
  by_cases e : i = j
  · subst j
    simp only [coeff, ↓reduceIte]
    constructor
    · intro hd
      rw [ite_eq_right (by omega : ¬d < 0), ite_eq_right (by omega : ¬d < 0)]
      apply division _ _ _ _ _ _ hd <;> rw [Int.mul_sub] <;> omega
    · intro hd
      rw [ite_eq_left hd, ite_eq_left hd]
      apply division _ _ _ _ _ _ (by omega) <;> rw [Int.neg_mul,Int.mul_sub] <;> omega
  · by_cases near : ham i j = 1
    · have h1 := one_neighbour ax (hj.trans hi.symm) near
      have h2 := one_neighbour xb (hj.trans hi.symm) near
      have e1 : d * (if d < 0 then b i else a i) ≤ d * x i := by
        split
        · exact Int.mul_le_mul_of_nonpos_left (by omega) (h i hi).2
        · exact Int.mul_le_mul_of_nonneg_left (h i hi).1 (by omega)
      have e2 : d * x i ≤ d * (if d < 0 then a i else b i) := by
        split
        · exact Int.mul_le_mul_of_nonpos_left (by omega) (h i hi).1
        · exact Int.mul_le_mul_of_nonneg_left (h i hi).2 (by omega)
      simp [coeff,e,near] <;> omega
    · simp [coeff,e,near]

/-- Applies after any number of valid contractions, in particular when
    contracting all rows in parallel. Intersecting the resulting intervals
    cannot remove x. Coordinates here are shifted by the fixed vector low. -/
theorem all_rows {m : Nat} {f x a b : Table}
    (hv : Feasible m f x) (h : Inside m a x b) (i j : Word)
    (hi : i.length = m) (hj : j.length = m) :
    Retained (a j) (x j) (b j) (coeff (q (m+2)) i j)
      (maxRow (q (m+2)) a b i - lower (m+2) f i)
      (upper (m+2) f i - minRow (q (m+2)) a b i) :=
  retain h _ _ _ i j hi hj (hv.2 i hi)

/-- The numerical bound used for the byte sign test. The application
    needs c0,c1 ≤ 24, the participating hi sum ≤ 46, and s ≤ 119. -/
theorem byte_range (c0 c1 sumHi extra value s offset : Int)
    (h0 : 0 ≤ c0 ∧ c0 ≤ 24) (h1 : 0 ≤ c1 ∧ c1 ≤ 24)
    (ht : 0 ≤ sumHi ∧ sumHi ≤ 46) (he : 0 ≤ extra ∧ extra ≤ 24)
    (hv : 0 ≤ value ∧ value ≤ c0+c1+sumHi+extra)
    (hs : 0 ≤ s ∧ s ≤ 119) (ho : 0 ≤ offset ∧ offset ≤ 8) :
    -127 ≤ value - (s+offset) ∧ value - (s+offset) ≤ 127 ∧
    ((value - (s+offset)) % 256 ≥ 128 ↔ value < s+offset) ∧
    (((s+offset) - value) % 256 ≥ 128 ↔ s+offset < value) := by
  omega

#print axioms all_rows
#print axioms byte_range
end Narrow
