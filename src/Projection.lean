import Std

/-!
A local completeness proof for the projection and lifting constraints.
Words are lists in reading order. Every count, slack, and residual capacity
is an integer. A table is used only on the lengths specified by hypotheses.
This file does not invoke an external search, import its output or verify
the implementation of the search.
-/
namespace Projection

abbrev Word := List Bool
abbrev Table := Word → Int

def ham : Word → Word → Nat
  | [], v => v.length
  | _ :: u, [] => u.length + 1
  | a :: u, b :: v => (if a = b then 0 else 1) + ham u v

@[simp] theorem ham_zero (u v : Word) : ham u v = 0 ↔ u = v := by
  induction u generalizing v with
  | nil => simp [ham]
  | cons a u ih =>
    cases v with
    | nil => simp [ham]
    | cons b v => by_cases h : a = b <;> simp [ham, h, ih]

theorem ham_comm (u v : Word) : ham u v = ham v u := by
  induction u generalizing v with
  | nil => cases v <;> simp [ham]
  | cons a u ih =>
    cases v with
    | nil => simp [ham]
    | cons b v => simp [ham, ih v, eq_comm]

/-- Sum over the words obtained by flipping one coordinate.
The first summand flips the first bit, the recursion flips a later bit. -/
def adj : Word → Table → Int
  | [], _ => 0
  | a :: u, f => f ((!a) :: u) + adj u (fun v => f (a :: v))

theorem adj_congr (u : Word) {f g : Table}
    (h : ∀ v, v.length = u.length → ham u v = 1 → f v = g v) :
    adj u f = adj u g := by
  induction u generalizing f g with
  | nil => rfl
  | cons a u ih =>
    simp only [adj]
    congr 1
    · apply h ((!a)::u) rfl
      have he : a ≠ !a := by cases a <;> decide
      simp [ham, he, (ham_zero u u).mpr rfl]
    · apply ih
      intro v hv hd
      apply h
      · simp [hv]
      · simp [ham, hd]

theorem adj_add (u : Word) (f g : Table) :
    adj u (fun v => f v + g v) = adj u f + adj u g := by
  induction u generalizing f g with
  | nil => rfl
  | cons a u ih =>
    simp only [adj]
    rw [ih (fun v => f (a :: v)) (fun v => g (a :: v))]
    omega

@[simp] theorem adj_zero (u : Word) : adj u (fun _ => 0) = 0 := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [adj, ih]

theorem adj_mono (u : Word) {f g : Table}
    (h : ∀ v, v.length = u.length → f v ≤ g v) :
    adj u f ≤ adj u g := by
  induction u generalizing f g with
  | nil => exact Int.le_refl _
  | cons a u ih =>
    simp only [adj]
    apply Int.add_le_add (h ((!a)::u) rfl)
    apply ih
    intro v hv
    apply h
    simp [hv]

theorem adj_snoc (u : Word) (b : Bool) (f : Table) :
    adj (u ++ [b]) f = f (u ++ [!b]) + adj u (fun v => f (v ++ [b])) := by
  induction u generalizing f with
  | nil => simp [adj]
  | cons a u ih =>
    simp only [List.cons_append, adj]
    rw [ih (fun v => f (a :: v))]
    omega

def point (j : Word) (z : Int) : Table := fun t => if t = j then z else 0

/-- Each equal-length Hamming neighbour is counted exactly once. -/
theorem adj_point (i j : Word) (z : Int) (hlen : j.length = i.length) :
    adj i (point j z) = if ham i j = 1 then z else 0 := by
  induction i generalizing j with
  | nil => simp [adj, ham, hlen]
  | cons a i ih =>
    cases j with
    | nil => simp at hlen
    | cons b j =>
      have he : i.length = j.length := by simpa using hlen.symm
      by_cases h : a = b
      · subst b
        have hn : (!a) ≠ a := by cases a <;> decide
        simp [ham, adj, point, hn]
        exact ih j he.symm
      · have hn : (!a) = b := by cases a <;> cases b <;> simp_all
        simp [ham, adj, point, hn, h]

def NN (f : Table) (k : Nat) : Prop := ∀ w, w.length = k → 0 ≤ f w

theorem adj_pos (w : Word) (f : Table) (hn : NN f w.length) :
    0 < adj w f ↔ ∃ v, v.length = w.length ∧ ham w v = 1 ∧ 0 < f v := by
  constructor
  · intro hp
    apply Classical.byContradiction
    intro h
    have he : adj w f = adj w (fun _ => 0) := by
      apply adj_congr
      intro v hv hd
      have h₁ := hn v hv
      have h₂ : ¬ 0 < f v := fun hpos => h ⟨v, hv, hd, hpos⟩
      omega
    rw [he, adj_zero] at hp
    omega
  · rintro ⟨v, hv, hd, hp⟩
    have h : adj w (point v (f v)) ≤ adj w f := by
      apply adj_mono
      intro t ht
      unfold point
      split
      · subst t
        exact Int.le_refl _
      · exact hn t ht
    simp only [adj_point w v _ hv, hd, ↓reduceIte] at h
    omega

def slack (f : Table) (u : Word) : Int :=
  (10 - (u.length : Int)) * f u + adj u f - 2 ^ (9 - u.length)

def Covers (f : Table) : Prop :=
  ∀ w : Word, w.length = 9 → ∃ v, v.length = 9 ∧ ham w v ≤ 1 ∧ 0 < f v

theorem covers_iff (f : Table) (hn : NN f 9) : Covers f ↔ NN (slack f) 9 := by
  have aux (w : Word) (hw : w.length = 9) :
      0 ≤ slack f w ↔ 0 < f w ∨ 0 < adj w f := by
    have h₁ := hn w hw
    have h₂ : adj w (fun _ => 0) ≤ adj w f := adj_mono w (by rw [hw]; exact hn)
    rw [adj_zero] at h₂
    simp [slack, hw]
    omega
  constructor
  · intro h w hw
    rw [aux w hw]
    obtain ⟨v, hv, hd, hp⟩ := h w hw
    by_cases hzero : ham w v = 0
    · rw [(ham_zero _ _).mp hzero]
      exact Or.inl hp
    · right
      exact (adj_pos w f (hw.symm ▸ hn)).mpr ⟨v, hv.trans hw.symm, by omega, hp⟩
  · intro h w hw
    rcases (aux w hw).mp (h w hw) with hp | hp
    · exact ⟨w, hw, by simp [(ham_zero w w).mpr rfl], hp⟩
    · obtain ⟨v, hv, hd, hvp⟩ := (adj_pos w f (hw.symm ▸ hn)).mp hp
      exact ⟨v, hv.trans hw, by omega, hvp⟩


/-- The two marginals at a common word. -/
def Marg (f g : Table) (u : Word) : Prop :=
  f u = g (u ++ [false]) + g (u ++ [true]) ∧
  f u = g (false :: u) + g (true :: u)

def Layer (f g : Table) (k : Nat) : Prop := ∀ u, u.length = k → Marg f g u

def Balanced (f : Table) : Prop := ∀ k, k < 9 → Layer f f k

def Good (f : Table) (k : Nat) : Prop := NN f k ∧ NN (slack f) k

private theorem merge (k : Nat) (hk : k < 9) (x y a b : Int) :
    (10 - (k : Int)) * (x+y) + (a+b) - 2^(9-k)
      = ((10 - ((k+1 : Nat) : Int)) * x + (y+a) - 2^(9-(k+1)))
      + ((10 - ((k+1 : Nat) : Int)) * y + (x+b) - 2^(9-(k+1))) := by
  have ht : (2 : Int)^(9-k) = 2^(9-(k+1)) * 2 := by
    rw [show 9-k = (9-(k+1)).succ from by omega, Int.pow_succ]
  have he : 10 - ((k+1 : Nat) : Int) = (10 - (k : Int)) - 1 := by omega
  rw [ht, he, Int.mul_add, Int.sub_mul (10 - (k : Int)) 1 x,
    Int.sub_mul (10 - (k : Int)) 1 y, Int.one_mul, Int.one_mul]
  omega

theorem slack_layer {f g : Table} {k : Nat} (hk : k < 9) (h : Layer f g k) :
    Layer (slack f) (slack g) k := by
  intro u hu
  have hh := h u hu
  constructor
  · have had : adj u f = adj u (fun t => g (t ++ [false])) +
                         adj u (fun t => g (t ++ [true])) := by
      rw [← adj_add]
      exact adj_congr u (fun t ht _ => (h t (ht.trans hu)).1)
    simp only [slack, List.length_append, List.length_cons, List.length_nil, hu,
      adj_snoc, Bool.not_true, Bool.not_false, had, hh.1]
    exact merge k hk _ _ _ _
  · have had : adj u f = adj u (fun t => g (false :: t)) +
                         adj u (fun t => g (true :: t)) := by
      rw [← adj_add]
      exact adj_congr u (fun t ht _ => (h t (ht.trans hu)).2)
    simp only [slack, List.length_cons, hu, adj, Bool.not_true, Bool.not_false,
      had, hh.2]
    exact merge k hk _ _ _ _

theorem project_nonneg {f g : Table} {k : Nat} (h : Layer f g k)
    (hn : NN g (k+1)) : NN f k := by
  intro u hu
  rw [(h u hu).1]
  exact Int.add_nonneg (hn _ (by simp [hu])) (hn _ (by simp [hu]))

theorem all_good {f : Table} (h : Balanced f) (hn : NN f 9) (hc : Covers f) :
    ∀ k, k ≤ 9 → Good f k := by
  suffices ∀ d k, k + d = 9 → Good f k from
    fun k hk => this (9-k) k (by omega)
  intro d
  induction d with
  | zero =>
    intro k hk
    rw [show k = 9 by omega]
    exact ⟨hn, (covers_iff f hn).mp hc⟩
  | succ d ih =>
    intro k hk
    have hg := ih (k+1) (by omega)
    have hh := h k (by omega)
    exact ⟨project_nonneg hh hg.1, project_nonneg (slack_layer (by omega) hh) hg.2⟩

theorem minimum_size {f : Table} (h : Balanced f) (hn : NN f 9) (hc : Covers f) :
    52 ≤ f [] := by
  have hs := (all_good h hn hc 0 (by decide)).2 [] rfl
  change 0 ≤ 10 * f [] + 0 - 512 at hs
  omega

theorem first_layer {f : Table} (h : Balanced f) (hn : NN f 9) (hc : Covers f)
    (h70 : f [] = 70) :
    24 ≤ f [false] ∧ 24 ≤ f [true] ∧ min (f [false]) (f [true]) ≤ 35 := by
  have hs := (all_good h hn hc 1 (by decide)).2
  have h₀ := hs [false] rfl
  have h₁ := hs [true] rfl
  have hf : f [] = f [false] + f [true] := (h 0 (by decide) [] rfl).2
  change 0 ≤ 9 * f [false] + (f [true]+0) - 256 at h₀
  change 0 ≤ 9 * f [true] + (f [false]+0) - 256 at h₁
  omega


/-! The 2 by 2 table over each interior word. -/

def cell (g : Table) (i : Word) (a b : Bool) := g (a :: (i ++ [b]))
def corner (g : Table) : Table := fun i => cell g i false false
def low (f : Table) : Table := fun i => max 0 (f (false :: i) - f (i ++ [true]))
def high (f : Table) : Table := fun i => min (f (false :: i)) (f (i ++ [false]))
def span (f : Table) : Table := fun i =>
  min (min (f (false :: i)) (f (true :: i))) (min (f (i ++ [false])) (f (i ++ [true])))

def entry (f : Table) (i : Word) (x : Int) : Bool → Bool → Int
  | false, false => x
  | false, true => f (false :: i) - x
  | true, false => f (i ++ [false]) - x
  | true, true => f (i ++ [true]) - f (false :: i) + x

theorem recover {f g : Table} {m : Nat} (h : Layer f g (m+1))
    (i : Word) (hi : i.length = m) (a b : Bool) :
    cell g i a b = entry f i (corner g i) a b := by
  have hr := (h (false :: i) (by simp [hi])).1
  have hc := (h (i ++ [false]) (by simp [hi])).2
  have hd := (h (i ++ [true]) (by simp [hi])).2
  simp only [List.cons_append] at hr
  cases a <;> cases b <;> simp only [entry, corner, cell] <;> omega

theorem span_eq {p f : Table} {m : Nat} (h : Layer p f m)
    (i : Word) (hi : i.length = m) : span f i = high f i - low f i := by
  have hr := (h i hi).1
  have hc := (h i hi).2
  unfold span high low
  omega

theorem cell_iff {f g : Table} {m : Nat} (h : Layer f g (m+1))
    (i : Word) (hi : i.length = m) :
    (∀ a b, 0 ≤ cell g i a b) ↔ low f i ≤ corner g i ∧ corner g i ≤ high f i := by
  simp only [recover h i hi, Bool.forall_bool, entry, high, low]
  omega

private theorem uncons {w : Word} {m : Nat} (hw : w.length = m+1) :
    ∃ a i, w = a :: i ∧ i.length = m := by
  cases w with
  | nil => simp at hw
  | cons b t => exact ⟨b, t, rfl, by simpa using hw⟩

private theorem unsnoc {w : Word} {m : Nat} (hw : w.length = m+1) :
    ∃ i b, w = i ++ [b] ∧ i.length = m := by
  obtain ⟨b, t, ht, hl⟩ := uncons (w:=w.reverse) (by simpa using hw)
  exact ⟨t.reverse, b, by simpa using congrArg List.reverse ht, by simpa using hl⟩

theorem nn_iff {f g : Table} {m : Nat} (h : Layer f g (m+1)) :
    NN g (m+2) ↔ ∀ i, i.length = m → low f i ≤ corner g i ∧ corner g i ≤ high f i := by
  constructor
  · intro hn i hi
    apply (cell_iff h i hi).mp
    exact fun a b => hn _ (by simp [hi])
  · intro hh w hw
    obtain ⟨a, t, rfl, ht⟩ := uncons hw
    obtain ⟨i, b, rfl, hi⟩ := unsnoc ht
    exact (cell_iff h i hi).mpr (hh i hi) a b

/-- Reconstruct the child at every word of length at least two. -/
def build (f v : Table) : Table
  | [] => 0
  | a :: t =>
    match t.reverse with
    | [] => 0
    | b :: r => entry f r.reverse (low f r.reverse + v r.reverse) a b

theorem build_cell (f v : Table) (i : Word) (a b : Bool) :
    cell (build f v) i a b = entry f i (low f i + v i) a b := by
  simp [cell, build]

theorem build_layer {p f : Table} {m : Nat} (h : Layer p f m) (v : Table) :
    Layer f (build f v) (m+1) := by
  intro u hu
  constructor
  · obtain ⟨a, i, rfl, hi⟩ := uncons hu
    change f (a :: i) = cell (build f v) i a false + cell (build f v) i a true
    have hr := (h i hi).1
    have hc := (h i hi).2
    cases a <;> simp only [build_cell, entry] <;> omega
  · obtain ⟨i, b, rfl, _⟩ := unsnoc hu
    change f (i ++ [b]) = cell (build f v) i false b + cell (build f v) i true b
    cases b <;> simp only [build_cell, entry] <;> omega

def choice (f g : Table) : Table := fun i => corner g i - low f i

theorem choice_build (f v : Table) : choice f (build f v) = v := by
  funext i
  simp only [choice, corner, build_cell, entry]
  omega

theorem build_choice {f g : Table} {m : Nat} (h : Layer f g (m+1))
    (w : Word) (hw : w.length = m+2) : build f (choice f g) w = g w := by
  obtain ⟨a, t, rfl, ht⟩ := uncons hw
  obtain ⟨i, b, rfl, hi⟩ := unsnoc ht
  change cell (build f (choice f g)) i a b = cell g i a b
  rw [build_cell, recover h i hi]
  congr 1
  unfold choice
  omega


/-! The two endpoint flips are outside the neighbour sum on interiors.
They remove two copies of the corner, giving the signed coefficient 8-k. -/

def q (k : Nat) : Int := 8 - (k : Int)

def row (d : Int) (v : Table) (i : Word) := d * v i + adj i v

theorem row_add (d : Int) (v t : Table) (i : Word) :
    row d (fun j => v j + t j) i = row d v i + row d t i := by
  rw [row, row, row, adj_add, Int.mul_add]
  omega

def base (k : Nat) (f : Table) (i : Word) :=
  row (q k) (low f) i + f (i ++ [false]) + f (false :: i) - 2^(9-k)

def lower (k : Nat) (f : Table) (i : Word) := low (slack f) i - base k f i
def upper (k : Nat) (f : Table) (i : Word) := high (slack f) i - base k f i

theorem corner_slack {f g : Table} {m : Nat} (h : Layer f g (m+1))
    (i : Word) (hi : i.length = m) :
    corner (slack g) i =
      row (q (m+2)) (corner g) i + f (i ++ [false]) + f (false :: i) - 2^(9-(m+2)) := by
  have had : adj (false :: (i ++ [false])) g =
      cell g i true false + (cell g i false true + adj i (corner g)) := by
    rw [adj, adj_snoc]
    rfl
  have hl : (false :: (i ++ [false])).length = m+2 := by simp [hi]
  have he : 10 - ((m+2 : Nat) : Int) = q (m+2) + 2 := by unfold q; omega
  change slack g (false :: (i ++ [false])) = _
  rw [slack, hl, he, Int.add_mul, had, recover h i hi, recover h i hi]
  simp only [entry, row, corner, cell]
  omega

theorem shifted_slack {f g : Table} {m : Nat} (h : Layer f g (m+1))
    (i : Word) (hi : i.length = m) :
    corner (slack g) i = base (m+2) f i + row (q (m+2)) (choice f g) i := by
  have hs : corner g = fun j => low f j + choice f g j := by
    funext j
    unfold choice
    omega
  rw [corner_slack h i hi, hs, row_add, base]
  omega

def Box (m : Nat) (v R : Table) : Prop :=
  ∀ i, i.length = m → 0 ≤ v i ∧ v i ≤ R i

def Feasible (m : Nat) (f v : Table) : Prop :=
  Box m v (span f) ∧
  ∀ i, i.length = m →
    lower (m+2) f i ≤ row (q (m+2)) v i ∧ row (q (m+2)) v i ≤ upper (m+2) f i

/-- Simultaneously necessary and sufficient for nonnegative child counts and slacks. -/
theorem lift_iff {p f g : Table} {m : Nat} (hm : m+2 ≤ 9)
    (hp : Layer p f m) (h : Layer f g (m+1)) :
    Good g (m+2) ↔ Feasible m f (choice f g) := by
  unfold Good Feasible Box
  rw [nn_iff h, nn_iff (slack_layer (by omega) h)]
  apply and_congr
  · apply forall_congr'
    intro i
    apply forall_congr'
    intro hi
    rw [span_eq hp i hi]
    unfold choice
    omega
  · apply forall_congr'
    intro i
    apply forall_congr'
    intro hi
    rw [shifted_slack h i hi]
    unfold lower upper
    omega

theorem build_iff {p f : Table} {m : Nat} (hm : m+2 ≤ 9)
    (hp : Layer p f m) (v : Table) :
    Good (build f v) (m+2) ↔ Feasible m f v := by
  rw [lift_iff hm hp (build_layer hp v), choice_build]


/-! Interval checks for a partially assigned row. A Boolean mask denotes
the variables already assigned. No ordering or independence of the
unassigned variables is assumed. -/

def coeff (d : Int) (i j : Word) : Int :=
  if i = j then d else if ham i j = 1 then 1 else 0

def known (seen : Word → Bool) (v : Table) : Table :=
  fun i => if seen i then v i else 0

def rest (seen : Word → Bool) (j : Word) (v : Table) : Table :=
  fun i => if seen i then 0 else if i = j then 0 else v i

theorem row_point (i j : Word) (d z : Int) (hlen : j.length = i.length) :
    row d (point j z) i = coeff d i j * z := by
  rw [row, adj_point i j z hlen]
  by_cases h : i = j
  · subst j
    simp [point, coeff, (ham_zero i i).mpr rfl]
  · by_cases hn : ham i j = 1 <;> simp [point, coeff, h, hn]

theorem row_split (i j : Word) (d : Int) (v : Table) (seen : Word → Bool)
    (hlen : j.length = i.length) (hj : seen j = false) :
    row d v i = row d (known seen v) i + coeff d i j * v j + row d (rest seen j v) i := by
  have he : (fun t => known seen v t + point j (v j) t + rest seen j v t) = v := by
    funext t
    by_cases h : t = j
    · subst t
      simp [known, point, rest, hj]
    · cases e : seen t <;> simp [known, point, rest, h, e]
  rw [← row_point i j d _ hlen, ← row_add, ← row_add, he]

theorem row_bounds {m : Nat} {v R : Table} (hv : Box m v R)
    (i : Word) (hi : i.length = m) (d : Int) (hd : 0 ≤ d) :
    0 ≤ row d v i ∧ row d v i ≤ row d R i := by
  have ha : adj i (fun _ => 0) ≤ adj i v :=
    adj_mono i fun t ht => (hv t (ht.trans hi)).1
  rw [adj_zero] at ha
  exact ⟨Int.add_nonneg (Int.mul_nonneg hd (hv i hi).1) ha,
    Int.add_le_add (Int.mul_le_mul_of_nonneg_left (hv i hi).2 hd)
      (adj_mono i fun t ht => (hv t (ht.trans hi)).2)⟩

theorem rest_box {m : Nat} {v R : Table} (hv : Box m v R)
    (seen : Word → Bool) (j : Word) : Box m (rest seen j v) (rest seen j R) := by
  intro t ht
  unfold rest
  split
  · omega
  · split
    · omega
    · exact hv t ht

theorem initial_check {m : Nat} {f v : Table} (hm : m+2 ≤ 7)
    (hv : Feasible m f v) (i : Word) (hi : i.length = m) :
    lower (m+2) f i ≤ row (q (m+2)) (span f) i ∧ 0 ≤ upper (m+2) f i := by
  have ha := hv.2 i hi
  have hb := row_bounds hv.1 i hi (q (m+2)) (by unfold q; omega)
  omega

/-- Integer ceiling/floor, valid for arbitrary signed endpoints. -/
def within (a b d M z : Int) : Prop := (a-M+d-1)/d ≤ z ∧ z ≤ b/d

theorem within_iff (a b d M z : Int) (hd : 0 < d) :
    within a b d M z ↔ a-M ≤ d*z ∧ d*z ≤ b := by
  rw [within, Int.ediv_le_iff_le_mul hd, Int.le_ediv_iff_mul_le hd, Int.mul_comm z d]
  omega

theorem interval_safe (a b d M z T : Int) (hd : 0 < d)
    (ht : 0 ≤ T ∧ T ≤ M) (h : a ≤ d*z+T ∧ d*z+T ≤ b) :
    within a b d M z := by
  rw [within_iff a b d M z hd]
  omega

theorem interval_last (a b d z : Int) (hd : 0 < d) :
    within a b d 0 z ↔ a ≤ d*z ∧ d*z ≤ b := by
  rw [within_iff a b d 0 z hd, Int.sub_zero]

/-- The guarded own-row formulas used where integer division truncates to zero.
Both divisions in the selected branches have nonnegative numerator. -/
theorem guarded_iff (a b d M z R : Int) (hd : 0 < d) :
    ((if a ≤ M then 0 else (a-M+d-1)/d) ≤ z ∧
       z ≤ if b < 0 then -1 else min (b/d) R) ↔
    (0 ≤ z ∧ z ≤ R) ∧ within a b d M z := by
  have hlow : (a-M+d-1)/d ≤ 0 ↔ a ≤ M := by
    rw [Int.ediv_le_iff_le_mul hd, Int.zero_mul]
    omega
  have hhigh : 0 ≤ b/d ↔ 0 ≤ b := by
    rw [Int.le_ediv_iff_mul_le hd, Int.zero_mul]
  unfold within
  split <;> split <;> omega

def Pass (m : Nat) (f partialValues : Table) (seen : Word → Bool) (j : Word) (z : Int) : Prop :=
  (0 ≤ z ∧ z ≤ span f j) ∧
  ∀ i, i.length = m → (i = j ∨ ham i j = 1) →
    let d := q (m+2)
    let K := row d (known seen partialValues) i
    within (lower (m+2) f i - K) (upper (m+2) f i - K) (coeff d i j)
      (row d (rest seen j (span f)) i) z

/-- The intersection over *all* affected rows retains the actual choice.
It applies to numeric order or any other choice of the next coordinate. -/
theorem pass_of_feasible {m : Nat} {f v : Table} (hm : m+2 ≤ 7)
    (hv : Feasible m f v) (seen : Word → Bool) (j : Word)
    (hj : j.length = m) (hu : seen j = false) :
    Pass m f v seen j (v j) := by
  refine ⟨hv.1 j hj, ?_⟩
  intro i hi ht
  have hd : 0 < coeff (q (m+2)) i j := by
    unfold coeff q
    by_cases he : i = j
    · simp only [he, ↓reduceIte]
      omega
    · simp [he, ht.resolve_left he]
  have hb := row_bounds (rest_box hv.1 seen j) i hi (q (m+2)) (by unfold q; omega)
  have ha := hv.2 i hi
  rw [row_split i j _ v seen (hj.trans hi.symm) hu] at ha
  exact interval_safe _ _ _ _ _ _ hd hb (by omega)


/-! The signed capacity formulation for k = 7, 8, 9. At k = 9 the own
coefficient is -1. Charge R - v instead of v and shift both bounds by R.
At k = 8 there is no own charge. -/

def own (k : Nat) (R z : Int) : Int :=
  if k = 7 then z else if k = 9 then R-z else 0

def shift (k : Nat) (R : Int) : Int := if k = 9 then R else 0

def cost (k : Nat) (R v : Table) (i : Word) : Int :=
  own k (R i) (v i) + adj i v

def volume (k : Nat) (R : Table) (i : Word) : Int :=
  (if k = 8 then 0 else R i) + adj i R

def dual (R v : Table) : Table := fun i => R i - v i

def cap (k : Nat) (f : Table) (i : Word) :=
  upper k f i + shift k (span f i)

def room (k : Nat) (f : Table) (i : Word) :=
  volume k (span f) i - (lower k f i + shift k (span f i))

theorem cost_eq (k : Nat) (hk : 7 ≤ k ∧ k ≤ 9) (R v : Table) (i : Word) :
    cost k R v i = row (q k) v i + shift k (R i) := by
  have he : k = 7 ∨ k = 8 ∨ k = 9 := by omega
  rcases he with h | h | h <;> subst k <;>
    simp [cost, own, row, q, shift] <;> omega

theorem cost_dual (k : Nat) (hk : 7 ≤ k ∧ k ≤ 9) (R v : Table) (i : Word) :
    cost k R v i + cost k R (dual R v) i = volume k R i := by
  have ha : adj i v + adj i (dual R v) = adj i R := by
    rw [← adj_add]
    congr 1
    funext t
    unfold dual
    omega
  have ho : own k (R i) (v i) + own k (R i) (dual R v i) =
      (if k = 8 then 0 else R i) := by
    unfold own dual
    split <;> split <;> first | omega | split <;> omega
  unfold cost volume
  omega

theorem caps_iff {m : Nat} {f v : Table} (hm : 7 ≤ m+2 ∧ m+2 ≤ 9) :
    Feasible m f v ↔
    Box m v (span f) ∧ ∀ i, i.length = m →
      cost (m+2) (span f) v i ≤ cap (m+2) f i ∧
      cost (m+2) (span f) (dual (span f) v) i ≤ room (m+2) f i := by
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  apply forall_congr'
  intro _
  have ha := cost_eq (m+2) hm (span f) v i
  have hb := cost_dual (m+2) hm (span f) v i
  unfold cap room
  omega

theorem dual_box {m : Nat} {v R : Table} (hv : Box m v R) :
    Box m (dual R v) R := by
  intro i hi
  have hh := hv i hi
  unfold dual
  omega

theorem cost_nn {m : Nat} {v R : Table} (hv : Box m v R)
    (k : Nat) (i : Word) (hi : i.length = m) : 0 ≤ cost k R v i := by
  have ha : adj i (fun _ => 0) ≤ adj i v :=
    adj_mono i fun t ht => (hv t (ht.trans hi)).1
  rw [adj_zero] at ha
  have hh := hv i hi
  unfold cost own
  split <;> first | omega | split <;> omega

theorem caps_initial {m : Nat} {f v : Table} (hm : 7 ≤ m+2 ∧ m+2 ≤ 9)
    (hv : Feasible m f v) (i : Word) (hi : i.length = m) :
    0 ≤ cap (m+2) f i ∧ 0 ≤ room (m+2) f i := by
  have h := ((caps_iff hm).mp hv).2 i hi
  have hc := cost_nn hv.1 (m+2) i hi
  have hr := cost_nn (dual_box hv.1) (m+2) i hi
  omega

def charge (k : Nat) (i j : Word) (R z : Int) :=
  if i = j then own k R z else if ham i j = 1 then z else 0

theorem cost_add (k : Nat) (R S v w : Table) (i : Word) :
    cost k (fun t => R t + S t) (fun t => v t + w t) i =
      cost k R v i + cost k S w i := by
  simp only [cost, adj_add, own]
  split <;> first | omega | split <;> omega

theorem cost_point (k : Nat) (i j : Word) (R z : Int) (hlen : j.length = i.length) :
    cost k (point j R) (point j z) i = charge k i j R z := by
  rw [cost, adj_point i j z hlen]
  by_cases h : i = j
  · subst j
    simp [point, charge, (ham_zero i i).mpr rfl]
  · simp [charge, point, h, own]

def mark (seen : Word → Bool) (j : Word) : Word → Bool :=
  fun t => if t = j then true else seen t

theorem known_mark (seen : Word → Bool) (j : Word) (v : Table) (hu : seen j = false) :
    known (mark seen j) v = fun t => known seen v t + point j (v j) t := by
  funext t
  by_cases h : t = j
  · subst t
    simp [known, mark, point, hu]
  · simp [known, mark, point, h]

def remaining (k : Nat) (R v : Table) (seen : Word → Bool) (i : Word) (budget : Int) :=
  budget - cost k (known seen R) (known seen v) i

/-- Exact incremental update of either budget, including unaffected rows. -/
theorem update (k : Nat) (R v : Table) (seen : Word → Bool) (i j : Word)
    (hlen : j.length = i.length) (hu : seen j = false) (budget : Int) :
    remaining k R v (mark seen j) i budget =
      remaining k R v seen i budget - charge k i j (R j) (v j) := by
  unfold remaining
  rw [known_mark seen j R hu, known_mark seen j v hu, cost_add, cost_point k i j _ _ hlen]
  omega

theorem residual_nonneg {m : Nat} {v R : Table} (hv : Box m v R)
    (k : Nat) (seen : Word → Bool) (i : Word) (hi : i.length = m)
    (budget : Int) (h : cost k R v i ≤ budget) :
    0 ≤ remaining k R v seen i budget := by
  have aux : adj i (known seen v) ≤ adj i v := by
    apply adj_mono
    intro t ht
    have hh := (hv t (ht.trans hi)).1
    unfold known
    split <;> omega
  have ho : own k (known seen R i) (known seen v i) ≤ own k (R i) (v i) := by
    have hh := hv i hi
    cases he : seen i
    · simp only [known, he, Bool.false_eq_true, ↓reduceIte, own]
      split <;> first | omega | split <;> omega
    · simp [known, he]
  unfold remaining cost
  unfold cost at h
  omega

def capLeft (k : Nat) (f v : Table) (seen : Word → Bool) (i : Word) :=
  remaining k (span f) v seen i (cap k f i)

def roomLeft (k : Nat) (f v : Table) (seen : Word → Bool) (i : Word) :=
  remaining k (span f) (dual (span f) v) seen i (room k f i)

theorem charge_safe {m : Nat} {f v : Table} (hm : 7 ≤ m+2 ∧ m+2 ≤ 9)
    (hv : Feasible m f v) (seen : Word → Bool) (j : Word)
    (hj : j.length = m) (hu : seen j = false) (i : Word) (hi : i.length = m) :
    charge (m+2) i j (span f j) (v j) ≤ capLeft (m+2) f v seen i ∧
    charge (m+2) i j (span f j) (span f j - v j) ≤ roomLeft (m+2) f v seen i := by
  have h := ((caps_iff hm).mp hv).2 i hi
  have h₁ := residual_nonneg hv.1 (m+2) (mark seen j) i hi _ h.1
  have h₂ := residual_nonneg (dual_box hv.1) (m+2) (mark seen j) i hi _ h.2
  rw [update _ _ _ _ _ _ (hj.trans hi.symm) hu] at h₁ h₂
  change 0 ≤ roomLeft (m+2) f v seen i - charge (m+2) i j (span f j) (span f j - v j) at h₂
  change 0 ≤ capLeft (m+2) f v seen i - charge (m+2) i j (span f j) (v j) at h₁
  omega


/-- On k=7 use the ordinary bound on the own row as well as on neighbours.
On k=8 the own row is absent. On k=9 it uses the opposite budget. -/
def BudgetPass (m : Nat) (f v : Table) (seen : Word → Bool) (j : Word) (z : Int) : Prop :=
  (0 ≤ z ∧ z ≤ span f j) ∧
  (∀ i, i.length = m → (ham j i = 1 ∨ (m+2 = 7 ∧ i = j)) →
    span f j - roomLeft (m+2) f v seen i ≤ z ∧ z ≤ capLeft (m+2) f v seen i) ∧
  (m+2 = 9 → span f j - capLeft (m+2) f v seen j ≤ z ∧ z ≤ roomLeft (m+2) f v seen j)

theorem budget_pass {m : Nat} {f v : Table} (hm : 7 ≤ m+2 ∧ m+2 ≤ 9)
    (hv : Feasible m f v) (seen : Word → Bool) (j : Word)
    (hj : j.length = m) (hu : seen j = false) :
    BudgetPass m f v seen j (v j) := by
  have hs := charge_safe hm hv seen j hj hu
  refine ⟨hv.1 j hj, ?_, ?_⟩
  · intro i hi ht
    have h := hs i hi
    rcases ht with hnear | ⟨hk, rfl⟩
    · have hne : i ≠ j := by
        intro he
        subst i
        rw [(ham_zero j j).mpr rfl] at hnear
        omega
      have he : ham i j = 1 := (ham_comm i j).trans hnear
      simp only [charge, hne, he, ↓reduceIte] at h
      omega
    · simp only [charge, own, hk, ↓reduceIte] at h
      rw [hk]
      omega
  · intro hk
    have h := hs j hj
    simp only [charge, own, hk, ↓reduceIte] at h
    rw [hk]
    omega

def Test (m : Nat) (f v : Table) (seen : Word → Bool) (j : Word) (z : Int) : Prop :=
  if m+2 < 7 then Pass m f v seen j z else BudgetPass m f v seen j z

theorem test_safe {m : Nat} {f v : Table} (hm : m+2 ≤ 9)
    (hv : Feasible m f v) (seen : Word → Bool) (j : Word)
    (hj : j.length = m) (hu : seen j = false) :
    Test m f v seen j (v j) := by
  unfold Test
  split
  · exact pass_of_feasible (by omega) hv seen j hj hu
  · exact budget_pass (by omega) hv seen j hj hu

/-- At each step an actual feasible vector can be followed regardless of the
choice of the next fresh coordinate. This inductive relation records a path,
not a claim about runtime, implementation or completeness of an output file. -/
inductive Path (m : Nat) (f v : Table) : (Word → Bool) → List Word → Prop where
  | done (seen : Word → Bool) : Path m f v seen []
  | step {seen : Word → Bool} {j : Word} {js : List Word} :
    j.length = m → seen j = false → Test m f v seen j (v j) →
    Path m f v (mark seen j) js → Path m f v seen (j :: js)

theorem follows {m : Nat} {f v : Table} (hm : m+2 ≤ 9) (hv : Feasible m f v)
    (seen : Word → Bool) (js : List Word) (hd : js.Nodup)
    (hj : ∀ j ∈ js, j.length = m ∧ seen j = false) : Path m f v seen js := by
  induction js generalizing seen with
  | nil => exact .done seen
  | cons j js ih =>
    obtain ⟨hl, hu⟩ := hj j (by simp)
    have hnd := List.nodup_cons.mp hd
    apply Path.step hl hu (test_safe hm hv seen j hl hu)
    apply ih _ hnd.2
    intro i hi
    have hne : i ≠ j := fun e => hnd.1 (e ▸ hi)
    obtain ⟨h₁, h₂⟩ := hj i (by simp [hi])
    exact ⟨h₁, by simp [mark, hne, h₂]⟩


/-! Actual cyclic sequences. A periodic stream is read at the n starting
positions 0,...,n-1, including windows crossing the cut. -/

def total (u : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => total u n + u n

theorem total_add (u v : Nat → Int) (n : Nat) :
    total (fun i => u i + v i) n = total u n + total v n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih]; omega

theorem total_shift (u : Nat → Int) (n : Nat) :
    total (fun i => u (i+1)) n + u 0 = total u n + u n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total]; omega

theorem total_nn (u : Nat → Int) (hn : ∀ i, 0 ≤ u i) (n : Nat) :
    0 ≤ total u n := by
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih => exact Int.add_nonneg ih (hn n)

theorem total_pos (u : Nat → Int) (hn : ∀ i, 0 ≤ u i) (n : Nat) :
    0 < total u n ↔ ∃ i, i < n ∧ 0 < u i := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total]
    have ha : 0 < total u n + u n ↔ 0 < total u n ∨ 0 < u n := by
      have h₁ := total_nn u hn n
      have h₂ := hn n
      omega
    rw [ha, ih]
    constructor
    · rintro (⟨i, hi, hp⟩ | hp)
      · exact ⟨i, by omega, hp⟩
      · exact ⟨n, by omega, hp⟩
    · rintro ⟨i, hi, hp⟩
      by_cases he : i = n
      · subst i
        exact Or.inr hp
      · exact Or.inl ⟨i, by omega, hp⟩

abbrev StreamBits := Nat → Bool
def Periodic (s : StreamBits) (n : Nat) : Prop := ∀ i, s (i+n) = s i

def win (s : StreamBits) (i : Nat) : Nat → Word
  | 0 => []
  | k+1 => s i :: win s (i+1) k

@[simp] theorem win_length (s : StreamBits) (i k : Nat) : (win s i k).length = k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => simp [win, ih]

theorem win_snoc (s : StreamBits) (i k : Nat) :
    win s i (k+1) = win s i k ++ [s (i+k)] := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [win, ih, show i+1+k=i+(k+1) by omega]
    rfl

theorem win_periodic {s : StreamBits} {n : Nat} (hs : Periodic s n) (i k : Nat) :
    win s (i+n) k = win s i k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    simp only [win, hs i, show i+n+1=i+1+n by omega, ih]

def hit (s : StreamBits) (u : Word) (i : Nat) : Int :=
  if win s i u.length = u then 1 else 0

def count (s : StreamBits) (n : Nat) : Table := fun u => total (hit s u) n

theorem hit_nn (s : StreamBits) (u : Word) (i : Nat) : 0 ≤ hit s u i := by
  unfold hit
  split <;> omega

theorem count_nn (s : StreamBits) (n k : Nat) : NN (count s n) k :=
  fun u _ => total_nn _ (hit_nn s u) n

theorem count_nil (s : StreamBits) (n : Nat) : count s n [] = n := by
  unfold count
  induction n with
  | zero => rfl
  | succ n ih => simp [total, hit, win] at ih ⊢; omega

theorem count_pos (s : StreamBits) (n : Nat) (u : Word) :
    0 < count s n u ↔ ∃ i, i < n ∧ win s i u.length = u := by
  rw [count, total_pos _ (hit_nn s u)]
  apply exists_congr
  intro i
  unfold hit
  split <;> simp_all

theorem hit_snoc (s : StreamBits) (u : Word) (i : Nat) :
    hit s u i = hit s (u ++ [false]) i + hit s (u ++ [true]) i := by
  simp only [hit, List.length_append, List.length_cons, List.length_nil, win_snoc]
  have he (b : Bool) : win s i u.length ++ [s (i+u.length)] = u ++ [b] ↔
      win s i u.length = u ∧ s (i+u.length) = b := by
    constructor
    · intro h
      have hh := congrArg List.reverse h
      simp at hh
      exact ⟨by simpa using congrArg List.reverse hh.2, hh.1⟩
    · rintro ⟨h₁, h₂⟩
      rw [h₁, h₂]
  simp only [he]
  cases e : s (i+u.length) <;> simp

theorem hit_cons (s : StreamBits) (u : Word) (i : Nat) :
    hit s u (i+1) = hit s (false :: u) i + hit s (true :: u) i := by
  cases e : s i <;> simp [hit, win, e]

theorem count_balanced {s : StreamBits} {n : Nat} (hs : Periodic s n) :
    Balanced (count s n) := by
  intro k _ u _
  constructor
  · unfold count
    rw [← total_add, funext (hit_snoc s u)]
  · unfold count
    rw [← total_add, ← funext (hit_cons s u)]
    have ht := total_shift (hit s u) n
    have he : hit s u n = hit s u 0 := by
      have hw : win s n u.length = win s 0 u.length := by
        simpa using win_periodic hs 0 u.length
      simp [hit, hw]
    omega

def CircularCover (s : StreamBits) (n : Nat) : Prop :=
  ∀ w : Word, w.length = 9 → ∃ i, i < n ∧ ham w (win s i 9) ≤ 1

theorem circular_iff (s : StreamBits) (n : Nat) :
    CircularCover s n ↔ Covers (count s n) := by
  constructor
  · intro h w hw
    obtain ⟨i, hi, hd⟩ := h w hw
    exact ⟨win s i 9, win_length _ _ _, hd,
      (count_pos _ _ _).mpr ⟨i, hi, by simp⟩⟩
  · intro h w hw
    obtain ⟨v, hv, hd, hp⟩ := h w hw
    obtain ⟨i, hi, he⟩ := (count_pos s n v).mp hp
    rw [hv] at he
    exact ⟨i, hi, by rw [he]; exact hd⟩


/-! Complement and padding. Extra multiplicities come from a separate
constant stream. No insertion into the original stream is assumed. -/

def complement (f : Table) : Table := fun w => f (w.map Bool.not)

@[simp] theorem flip_twice (w : Word) : (w.map Bool.not).map Bool.not = w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [ih]

@[simp] theorem complement_twice (f : Table) : complement (complement f) = f := by
  funext w
  simp only [complement, flip_twice]

theorem ham_flip (u v : Word) :
    ham (u.map Bool.not) (v.map Bool.not) = ham u v := by
  induction u generalizing v with
  | nil => simp [ham]
  | cons a u ih =>
    cases v with
    | nil => simp [ham]
    | cons b v => simp [ham, ih]

theorem complement_balanced {f : Table} (h : Balanced f) : Balanced (complement f) := by
  intro k hk u hu
  have hm := h k hk (u.map Bool.not) (by simpa using hu)
  simp only [Marg, complement, List.map_append, List.map_cons, List.map_nil,
    Bool.not_true, Bool.not_false]
  exact ⟨hm.1.trans (Int.add_comm _ _), hm.2.trans (Int.add_comm _ _)⟩

theorem complement_nn {f : Table} {k : Nat} (h : NN f k) : NN (complement f) k :=
  fun w hw => h _ (by simpa using hw)

theorem complement_covers {f : Table} (h : Covers f) : Covers (complement f) := by
  intro w hw
  obtain ⟨v, hv, hd, hp⟩ := h (w.map Bool.not) (by simpa using hw)
  refine ⟨v.map Bool.not, by simpa using hv, ?_, by simpa only [complement, flip_twice] using hp⟩
  rw [← ham_flip, flip_twice]
  exact hd

def normalize (f : Table) : Table := if f [false] ≤ 35 then f else complement f

theorem normalized_good {f : Table} (h : Balanced f) (hn : NN f 9) (hc : Covers f)
    (ht : f [] = 70) :
    Balanced (normalize f) ∧ NN (normalize f) 9 ∧ Covers (normalize f) ∧
    normalize f [] = 70 ∧ 24 ≤ normalize f [false] ∧ normalize f [false] ≤ 35 := by
  have hs := first_layer h hn hc ht
  unfold normalize
  split
  · exact ⟨h, hn, hc, ht, hs.1, by omega⟩
  · exact ⟨complement_balanced h, complement_nn hn, complement_covers hc, ht,
      hs.2.1, show f [true] ≤ 35 by omega⟩

def paddedCount (s : StreamBits) (n : Nat) : Table :=
  fun u => count s n u + count (fun _ => false) (70-n) u

theorem pad_balanced {s : StreamBits} {n : Nat} (hs : Periodic s n) :
    Balanced (paddedCount s n) := by
  intro k hk u hu
  have h := count_balanced hs k hk u hu
  have hp : Periodic (fun _ => false) (70-n) := fun _ => rfl
  have he := count_balanced hp k hk u hu
  unfold Marg at h he
  unfold Marg paddedCount
  omega

theorem pad_nn (s : StreamBits) (n k : Nat) : NN (paddedCount s n) k :=
  fun u hu => Int.add_nonneg (count_nn s n k u hu) (count_nn _ _ k u hu)

theorem pad_size (s : StreamBits) (n : Nat) (hn : n ≤ 70) :
    paddedCount s n [] = 70 := by
  simp only [paddedCount, count_nil]
  omega

theorem pad_covers {s : StreamBits} {n : Nat} (hc : CircularCover s n) :
    Covers (paddedCount s n) := by
  intro w hw
  obtain ⟨v, hv, hd, hp⟩ := (circular_iff s n).mp hc w hw
  exact ⟨v, hv, hd, Int.add_pos_of_pos_of_nonneg hp (count_nn _ _ _ _ hv)⟩


/-! The support tests. Every factor of an occurring word occurs in the
corresponding shorter table. This justifies checking all three 7-factors of
a 9-word and both 6-factors of each 7-factor, at the level of sets. -/

def Factors (P : Word → Prop) (k : Nat) (w : Word) : Prop :=
  ∀ a u b : Word, w = a ++ u ++ b → u.length = k → P u

def Supported (f : Table) (u : Word) : Prop := 0 < f u

def SupportCover (P : Word → Prop) : Prop :=
  ∀ w : Word, w.length = 9 →
    ∃ v, v.length = 9 ∧ ham w v ≤ 1 ∧ Factors P 7 v

theorem drop_first {f : Table} (h : Balanced f) (hn : ∀ k, k ≤ 9 → Good f k)
    (a : Bool) (w : Word) (hw : w.length < 9) (hp : 0 < f (a :: w)) :
    0 < f w := by
  rw [(h _ hw w rfl).2]
  have h₁ := (hn (w.length+1) (by omega)).1 (false :: w) rfl
  have h₂ := (hn (w.length+1) (by omega)).1 (true :: w) rfl
  cases a <;> omega

theorem drop_last {f : Table} (h : Balanced f) (hn : ∀ k, k ≤ 9 → Good f k)
    (b : Bool) (w : Word) (hw : w.length < 9) (hp : 0 < f (w ++ [b])) :
    0 < f w := by
  rw [(h _ hw w rfl).1]
  have h₁ := (hn (w.length+1) (by omega)).1 (w ++ [false]) (by simp)
  have h₂ := (hn (w.length+1) (by omega)).1 (w ++ [true]) (by simp)
  cases b <;> omega

theorem drop_front {f : Table} (h : Balanced f) (hn : ∀ k, k ≤ 9 → Good f k)
    (a w : Word) (hw : (a ++ w).length ≤ 9) (hp : 0 < f (a ++ w)) :
    0 < f w := by
  induction a with
  | nil => exact hp
  | cons b a ih =>
    rw [List.cons_append, List.length_cons] at hw
    exact ih (by omega) (drop_first h hn b _ (by omega) hp)

theorem drop_back {f : Table} (h : Balanced f) (hn : ∀ k, k ≤ 9 → Good f k)
    (w b : Word) (hw : (w ++ b).length ≤ 9) (hp : 0 < f (w ++ b)) :
    0 < f w := by
  induction b generalizing w with
  | nil => simpa using hp
  | cons a b ih =>
    have he : w ++ a :: b = (w ++ [a]) ++ b := by simp
    rw [he] at hw hp
    have hlen : w.length < 9 := by simp at hw; omega
    exact drop_last h hn a w hlen (ih _ hw hp)

theorem all_factors {f : Table} (h : Balanced f) (hn : ∀ k, k ≤ 9 → Good f k)
    (w : Word) (hw : w.length ≤ 9) (hp : 0 < f w) (k : Nat) :
    Factors (Supported f) k w := by
  intro a u b he _
  rw [he] at hw hp
  have ha : (a ++ u).length ≤ 9 := by rw [List.length_append] at hw; omega
  exact drop_front h hn a u ha (drop_back h hn (a ++ u) b hw hp)

theorem support_tests {f : Table} (h : Balanced f) (hn : NN f 9) (hc : Covers f) :
    SupportCover (Factors (Supported f) 6) ∧ SupportCover (Supported f) := by
  have hg := all_good h hn hc
  constructor
  · intro w hw
    obtain ⟨v, hv, hd, hp⟩ := hc w hw
    refine ⟨v, hv, hd, ?_⟩
    intro a u b he hu
    have hs := all_factors h hg v (by omega) hp 7 a u b he hu
    exact all_factors h hg u (by omega) hs 6
  · intro w hw
    obtain ⟨v, hv, hd, hp⟩ := hc w hw
    exact ⟨v, hv, hd, all_factors h hg v (by omega) hp 7⟩


/-- Local constraints, reconstruction and every fresh-variable scan order.
Only zero-range coordinates can be omitted without a choice. -/
def Projected (f : Table) : Prop :=
  f [] = 70 ∧ 24 ≤ f [false] ∧ f [false] ≤ 35 ∧
  Balanced f ∧ (∀ k, k ≤ 9 → Good f k) ∧
  SupportCover (Factors (Supported f) 6) ∧ SupportCover (Supported f) ∧
  ∀ m, m+2 ≤ 9 →
    Feasible m f (choice f f) ∧
    (∀ i, i.length = m → span f i = 0 → choice f f i = 0) ∧
    (∀ w, w.length = m+2 → build f (choice f f) w = f w) ∧
    (∀ js : List Word, js.Nodup → (∀ j ∈ js, j.length = m) →
      Path m f (choice f f) (fun _ => false) js)

theorem projection_complete {f : Table} (h : Balanced f) (hn : NN f 9)
    (hc : Covers f) (ht : f [] = 70) : Projected (normalize f) := by
  obtain ⟨hb, hp, hd, hs, hl, hu⟩ := normalized_good h hn hc ht
  have hg := all_good hb hp hd
  have hf := support_tests hb hp hd
  refine ⟨hs, hl, hu, hb, hg, hf.1, hf.2, ?_⟩
  intro m hm
  have he := hb (m+1) (by omega)
  have hv := (lift_iff hm (hb m (by omega)) he).mp (hg _ hm)
  refine ⟨hv, ?_, build_choice he, ?_⟩
  · intro i hi hz
    have hi' := hv.1 i hi
    omega
  · intro js hnd hlen
    exact follows hm hv _ js hnd (fun j hj => ⟨hlen j hj, rfl⟩)

/-- Every putative circular cover of length at most 70 survives the
mathematical tests. This does not assert that a particular run exhausted
its search tree or that every surviving table comes from one circle. -/
theorem circular_projection {s : StreamBits} {n : Nat} (hs : Periodic s n)
    (hc : CircularCover s n) (hn : n ≤ 70) :
    52 ≤ n ∧ Projected (normalize (paddedCount s n)) := by
  have h := minimum_size (count_balanced hs) (count_nn s n 9) ((circular_iff s n).mp hc)
  rw [count_nil] at h
  exact ⟨by omega, projection_complete (pad_balanced hs) (pad_nn s n 9)
    (pad_covers hc) (pad_size s n hn)⟩

#print axioms covers_iff
#print axioms slack_layer
#print axioms all_good
#print axioms minimum_size
#print axioms first_layer
#print axioms span_eq
#print axioms cell_iff
#print axioms build_layer
#print axioms build_choice
#print axioms corner_slack
#print axioms lift_iff
#print axioms build_iff
#print axioms initial_check
#print axioms guarded_iff
#print axioms interval_last
#print axioms pass_of_feasible
#print axioms caps_iff
#print axioms caps_initial
#print axioms update
#print axioms budget_pass
#print axioms follows
#print axioms count_balanced
#print axioms circular_iff
#print axioms normalized_good
#print axioms support_tests
#print axioms projection_complete
#print axioms circular_projection

end Projection
