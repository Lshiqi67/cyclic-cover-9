import Sprint
import Final

/- A variable i contributes d to its own linear row, one to each
   Hamming neighbour and zero elsewhere. Only the index identities are
   computed on a finite domain; all array values are arbitrary integers. -/
namespace Speed
open Nine (bitlist)

private def delta (i j : Nat) : Int := if i = j then 1 else 0

private def off (m i j : Nat) : Int :=
  delta (i ^^^ 1) j + delta (i ^^^ 2) j + delta (i ^^^ 4) j +
  (if m > 3 then delta (i ^^^ 8) j else 0) +
  (if m > 4 then delta (i ^^^ 16) j else 0)

set_option maxHeartbeats 3000000 in
private theorem check_off : ∀ m : Fin 6, 3 ≤ m.val →
    ∀ i j : Fin (2^m.val),
    off m.val i.val j.val = Projection.coeff 0 (bitlist m.val j.val) (bitlist m.val i.val) := by
  decide +kernel

set_option maxHeartbeats 3000000 in
private theorem check_flip : ∀ m : Fin 6, 3 ≤ m.val →
    ∀ i : Fin (2^m.val), ∀ b : Fin m.val,
    let j := i.val ^^^ 2^b.val
    j < 2^m.val ∧ i.val ≠ j ∧ off m.val i.val j = 1 := by
  decide +kernel

private theorem coeff_split (m : Nat) (hm : 3 ≤ m ∧ m ≤ 5)
    (i j : Nat) (hi : i < 2^m) (hj : j < 2^m) (d : Int) :
    Projection.coeff d (bitlist m j) (bitlist m i) =
      delta i j * d + off m i j := by
  have e : off m i j = Projection.coeff 0 (bitlist m j) (bitlist m i) :=
    check_off ⟨m,by omega⟩ hm.1 ⟨i,hi⟩ ⟨j,hj⟩
  rw [e]
  by_cases h : i = j
  · subst i
    simp [delta, Projection.coeff]
  · have hn : bitlist m j ≠ bitlist m i := by
      intro he
      have ht := congrArg Nine.number he
      rw [Nine.number_bits hj, Nine.number_bits hi] at ht
      exact h ht.symm
    simp [delta, Projection.coeff, h, hn]

private theorem sub_size (a : A) (i : Nat) (v : Int) :
    (subAt a i v).size = a.size := by
  unfold subAt setA
  split <;> simp

private theorem sub_at (a : A) (i j : Nat) (v : Int) (hj : j < a.size) :
    atI (subAt a i v) j = atI a j - delta i j * v := by
  by_cases h : i = j
  · subst i
    simp [subAt, setA, atI, hj, delta]
  · by_cases hi : i < a.size
    · simp [subAt, setA, atI, delta, hi, hj, h]
    · simp [subAt, setA, hi, delta, h]

theorem charge_size (m : Nat) (d : Int) (a : A) (i : Nat) (v : Int) :
    (Speed.charge m d a i v).size = a.size := by
  unfold charge
  by_cases hv : v = 0
  · simp [hv]
  by_cases h : m > 3 <;> by_cases k : m > 4 <;> simp only [hv,h,k,ite_true,ite_false,sub_size]


theorem charged (m : Nat) (hm : 3 ≤ m ∧ m ≤ 5)
    (a : A) (hs : a.size = 2^m)
    (i j : Nat) (hi : i < 2^m) (hj : j < 2^m) (d v : Int) :
    atI (Speed.charge m d a i v) j = atI a j -
      Projection.coeff d (Nine.bitlist m j) (Nine.bitlist m i) * v := by
  by_cases hv : v = 0
  · simp [charge,hv]
  rw [coeff_split m hm i j hi hj d]
  by_cases h : m > 3 <;> by_cases k : m > 4 <;>
    simp (disch := simp only [sub_size,hs]; exact hj) only
      [charge,hv,h,k,ite_true,ite_false,sub_at,off,Int.add_mul,Int.zero_mul,Int.mul_assoc] <;>
    omega

theorem fits_cap (m : Nat) (hm : 3 ≤ m ∧ m ≤ 5)
    (a : A) (i : Nat) (hi : i < 2^m) (d v : Int) (hd : 0 < d)
    (h : ∀ j : Nat, j < 2^m →
      Projection.coeff d (Nine.bitlist m j) (Nine.bitlist m i) * v ≤ atI a j) :
    v ≤ capAt m d a i := by
  have self : v ≤ atI a i / d := by
    rw [Int.le_ediv_iff_mul_le hd,Int.mul_comm]
    simpa [Projection.coeff] using h i hi
  have near (b : Nat) (hb : b < m) : v ≤ atI a (i ^^^ 2^b) := by
    let j := i ^^^ 2^b
    have u : j < 2^m ∧ i ≠ j ∧ off m i j = 1 :=
      check_flip ⟨m,by omega⟩ hm.1 ⟨i,hi⟩ ⟨b,hb⟩
    have hh := h j u.1
    rw [coeff_split m hm i j hi u.1 d, u.2.2] at hh
    simpa [delta,u.2.1] using hh
  unfold capAt
  simp only [Int.le_min]
  refine ⟨self,⟨near 0 (by omega),near 1 (by omega)⟩,near 2 (by omega),?_,?_⟩
  · split
    · exact near 3 (by omega)
    · exact near 0 (by omega)
  · split
    · exact near 4 (by omega)
    · exact near 0 (by omega)

#print axioms charged
#print axioms fits_cap
#print axioms charge_size
end Speed
