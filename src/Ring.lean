import Std

/- The vertices are 8-bit integers. An edge is read most significant bit first.
   Only values of s at positions < n enter a length-n word. -/
namespace Nine

def atBit (n : Nat) (s : Nat → Bool) (i : Nat) := (s (i % n)).toNat

def vertex (n : Nat) (s : Nat → Bool) (i : Nat) : Nat :=
  128 * atBit n s i + 64 * atBit n s (i+1) +
  32 * atBit n s (i+2) + 16 * atBit n s (i+3) +
  8 * atBit n s (i+4) + 4 * atBit n s (i+5) +
  2 * atBit n s (i+6) + atBit n s (i+7)

def word (n : Nat) (s : Nat → Bool) (i : Nat) :=
  2 * vertex n s i + atBit n s (i+8)

def ham : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k+1, a, b => (if a % 2 = b % 2 then 0 else 1) + ham k (a/2) (b/2)

def Covers (n : Nat) (s : Nat → Bool) : Prop :=
  0 < n ∧ ∀ t : Nat, t < 512 → ∃ i : Nat, i < n ∧ ham 9 t (word n s i) ≤ 1

def src (e : Nat) := e / 2
def dst (e : Nat) := e % 256
def windows (n : Nat) (s : Nat → Bool) := (List.range n).map (word n s)
def padded (n : Nat) (s : Nat → Bool) := windows n s ++ List.replicate (70-n) 0

/-- Only arithmetic and permutation conditions. No connectivity is required. -/
def Admissible (l : List Nat) : Prop :=
  l.length = 70 ∧ (∀ e ∈ l, e < 512) ∧
  (l.map src).Perm (l.map dst) ∧
  ∀ t : Nat, t < 512 → ∃ e ∈ l, ham 9 t e ≤ 1

variable {n : Nat} {s : Nat → Bool}

theorem atBit_le (n : Nat) (s : Nat → Bool) (i : Nat) : atBit n s i ≤ 1 :=
  Bool.toNat_le _

theorem vertex_lt (n : Nat) (s : Nat → Bool) (i : Nat) : vertex n s i < 256 := by
  have h0 := atBit_le n s i
  have h1 := atBit_le n s (i+1)
  have h2 := atBit_le n s (i+2)
  have h3 := atBit_le n s (i+3)
  have h4 := atBit_le n s (i+4)
  have h5 := atBit_le n s (i+5)
  have h6 := atBit_le n s (i+6)
  have h7 := atBit_le n s (i+7)
  unfold vertex
  omega

theorem word_lt (n : Nat) (s : Nat → Bool) (i : Nat) : word n s i < 512 := by
  have h0 := vertex_lt n s i
  have h1 := atBit_le n s (i+8)
  unfold word
  omega

@[simp] theorem source (n : Nat) (s : Nat → Bool) (i : Nat) :
    src (word n s i) = vertex n s i := by
  have h := atBit_le n s (i+8)
  unfold src word
  omega

@[simp] theorem dest (n : Nat) (s : Nat → Bool) (i : Nat) :
    dst (word n s i) = vertex n s (i+1) := by
  have h := vertex_lt n s (i+1)
  have h' : word n s i = 256 * atBit n s i + vertex n s (i+1) := by
    simp only [word, vertex, Nat.add_assoc, Nat.reduceAdd]
    omega
  unfold dst
  rw [h']
  omega

theorem periodic (n : Nat) (s : Nat → Bool) : vertex n s n = vertex n s 0 := by
  simp [vertex, atBit, Nat.add_mod_left]

theorem balance (n : Nat) (s : Nat → Bool) :
    ((windows n s).map src).Perm ((windows n s).map dst) := by
  simp only [windows, List.map_map, Function.comp_def, source, dest]
  cases n with
  | zero => simp
  | succ m =>
    have h1 : List.range (m+1) = 0 :: (List.range m).map Nat.succ := List.range_succ_eq_map
    have h2 : List.range (m+1) = List.range m ++ [m] := List.range_succ
    conv => lhs; rw [h1]
    conv => rhs; rw [h2]
    simp only [List.map_cons, List.map_map, Function.comp_def, List.map_append, List.map_nil, periodic]
    exact List.perm_append_comm (l₁ := [vertex (m+1) s 0]) (l₂ := (List.range m).map (fun x => vertex (m+1) s (x+1)))

theorem pad (hc : Covers n s) (hn : n ≤ 70) : Admissible (padded n s) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [padded, windows]; omega
  · intro e he
    rcases List.mem_append.mp he with hw | hz
    · rcases List.mem_map.mp hw with ⟨i, _, rfl⟩
      exact word_lt n s i
    · have hz' := (List.mem_replicate.mp hz).2
      omega
  · simp only [padded, List.map_append, List.map_replicate]
    exact (balance n s).append_right _
  · intro t ht
    obtain ⟨i,hi,h⟩ := hc.2 t ht
    exact ⟨_, List.mem_append.mpr (.inl (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)), h⟩

/-- A cut separates two *nonconstant* edges and is crossed by no edge. -/
def Separated (l : List Nat) : Prop :=
  ∃ col : Nat → Nat, (∀ e ∈ l, col (src e) = col (dst e)) ∧
    ∃ a ∈ l, ∃ b ∈ l, a ≠ 0 ∧ a ≠ 511 ∧ b ≠ 0 ∧ b ≠ 511 ∧ col (src a) ≠ col (src b)

theorem padded_not_separated (n : Nat) (s : Nat → Bool) :
    ¬ Separated (padded n s) := by
  rintro ⟨col, hedges, a, ha, b, hb, a0, _, b0, _, hdiff⟩
  have same : ∀ j, j ≤ n → col (vertex n s j) = col (vertex n s 0) := by
    intro j
    induction j with
    | zero => intro; rfl
    | succ i ih =>
      intro hi
      have hm : word n s i ∈ padded n s :=
        List.mem_append.mpr (.inl (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩))
      have he := hedges _ hm
      rw [source, dest] at he
      exact he.symm.trans (ih (by omega))
  have go : ∀ e ∈ padded n s, e ≠ 0 → col (src e) = col (vertex n s 0) := by
    intro e he h
    rcases List.mem_append.mp he with hw | hz
    · rcases List.mem_map.mp hw with ⟨i,hi,rfl⟩
      rw [source]
      exact same i (Nat.le_of_lt (List.mem_range.mp hi))
    · exact (h (List.mem_replicate.mp hz).2).elim
  exact hdiff ((go _ ha a0).trans (go _ hb b0).symm)

theorem separated_perm {l r : List Nat} (hp : l.Perm r) (h : Separated r) : Separated l := by
  obtain ⟨col, hh, a, ha, b, hb, facts⟩ := h
  exact ⟨col, fun e he => hh e (hp.mem_iff.mp he), a, hp.mem_iff.mpr ha, b, hp.mem_iff.mpr hb, facts⟩

theorem lower_of_all_separated (h : ∀ l, Admissible l → Separated l) :
    ∀ n s, Covers n s → 71 ≤ n := by
  intro n s hc
  by_cases hn : n ≤ 70
  · exact (padded_not_separated n s (h _ (pad hc hn))).elim
  · omega

end Nine
