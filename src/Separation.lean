import Ring

namespace Nine
/-- Seventy 9-bit words, low block first. Second integer is a 256-bit cut. -/
abbrev Row := Nat × Nat

def decode : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, p => (p % 512) :: decode n (p/512)
def edges (r : Row) := decode 70 r.1
def color (key v : Nat) := key / 2^v % 2

def checkedCut (r : Row) : Bool :=
  let l := edges r
  let c := color r.2
  l.all (fun w => decide (c (src w) = c (dst w))) &&
  l.any (fun w => decide (w ≠ 0 ∧ w ≠ 511 ∧ c (src w) = 0)) &&
  l.any (fun w => decide (w ≠ 0 ∧ w ≠ 511 ∧ c (src w) = 1))

theorem checkedCut_sound {r : Row} (h : checkedCut r = true) : Separated (edges r) := by
  simp only [checkedCut, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq] at h
  rcases h with ⟨⟨hc, a, ha, a0, a1, ac⟩, b, hb, b0, b1, bc⟩
  refine ⟨color r.2, hc, a, ha, b, hb, a0, a1, b0, b1, ?_⟩
  rw [ac,bc]; decide

/-- Precise finite classification obligation. The definition deliberately does
    not refer to rings, cuts, or the final length bound. -/
def Complete (table : List Row) : Prop :=
  ∀ l : List Nat, Admissible l → ∃ r ∈ table, l.Perm (edges r)

theorem reduce_to_table {table : List Row} (pass : table.all checkedCut = true)
    (complete : Complete table) : ∀ n s, Covers n s → 71 ≤ n := by
  apply lower_of_all_separated
  intro l hl
  obtain ⟨r, hr, hperm⟩ := complete l hl
  exact separated_perm hperm (checkedCut_sound (List.all_eq_true.mp pass r hr))

end Nine
