import Sprint
import Final

namespace Speed
open Nine Projection

private theorem number_snoc (u : Word) (b : Bool) :
    number (u ++ [b]) = number u + 2^u.length * b.toNat := by
  induction u with
  | nil => simp [number]
  | cons a u ih =>
    simp only [List.cons_append, number, ih, List.length_cons, Nat.pow_succ]
    rw [Nat.mul_comm (2^u.length) 2, Nat.mul_assoc]
    omega

private theorem at_tab_exp (n : Nat) (v : Nat → Int) (i : Nat) (hi : i < n) :
    atI (tab n v) i = v i := by
  have ht : i < (tab n v).size := by simpa [tab] using hi
  rw [atI, dite_eq_left ht]
  simp [tab]

private theorem from_array {n : Nat} {f : Projection.Table} {c : A}
    (hc : ∀ i : Nat, i < 2^n → atI c i = f (bitlist n i)) (u : Word) (hu : u.length = n) :
    atI c (number u) = f u := by
  subst n
  rw [hc _ (number_lt u), bits_number]

theorem expanded {m : Nat} {f : Projection.Table} (hm : m+2 ≤ 9)
    (tr : Nine.Trace f) {c x : A}
    (hc : ∀ i : Nat, i < 2^(m+1) → atI c i = f (Nine.bitlist (m+1) i))
    (hx : ∀ i : Nat, i < 2^m → atI x i = Projection.corner f (Nine.bitlist m i)) :
    let y := expand (2^m) c x
    y.size = 2^(m+2) ∧
      ∀ i : Nat, i < 2^(m+2) → atI y i = f (Nine.bitlist (m+2) i) := by
  have power : 2^(m+2) = 4*2^m := by rw [Nat.pow_add, Nat.mul_comm]
  constructor
  · simp [expand, tab, power]
  intro j hj
  rw [expand, at_tab_exp _ _ j (by omega)]
  dsimp only
  let u := bitlist m (j/2)
  let a := decide (j%2=1)
  obtain ⟨b,hb⟩ := bits_extend m (j/2)
  have hu : u.length = m := bitlist_size _ _
  have hw : bitlist (m+2) j = a :: (u ++ [b]) := by
    rw [bitlist, hb]
  have hnum : number u = (j/2) % 2^m := by
    unfold u
    rw [← bits_mod m (j/2)]
    exact number_bits (Nat.mod_lt _ (Nat.pow_pos (by decide)))
  have hdec : j = a.toNat + 2 * (number u + 2^m * b.toNat) := by
    calc
      j = number (bitlist (m+2) j) := (number_bits hj).symm
      _ = _ := by rw [hw, number, number_snoc, hu]
  have hn := number_lt u
  rw [hu] at hn
  have hc0 := from_array hc (u ++ [false]) (by simp [hu])
  have hc1 := from_array hc (false :: u) (by simp [hu])
  have hc2 := from_array hc (true :: u) (by simp [hu])
  simp only [number_snoc, number, Bool.toNat_false, Bool.toNat_true, Nat.mul_zero, Nat.add_zero,
    Nat.zero_add] at hc0 hc1 hc2
  rw [Nat.add_comm 1] at hc2
  have hz := from_array hx u hu
  have e₀ := (tr.2.1 (m+1) (by omega) (u ++ [false]) (by simp [hu])).2
  have e₁ := (tr.2.1 (m+1) (by omega) (false :: u) (by simp [hu])).1
  have e₂ := (tr.2.1 (m+1) (by omega) (true :: u) (by simp [hu])).1
  simp only [corner, cell, List.cons_append] at hz e₀ e₁ e₂
  rw [← hnum, hw, hz, hc0, hc1, hc2]
  cases aa : a <;> cases b <;> simp only [aa, Bool.toNat_false, Bool.toNat_true,
    Nat.mul_zero, Nat.mul_one] at hdec <;>
    split <;> split <;> omega

#print axioms expanded
end Speed
