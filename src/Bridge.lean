import Projection
import Conclusion

/- Link the nine-bit integer representation used in the graph certificates
   to Projection's list-of-bits model. The bit lists here are low-end first:
   reversing the coordinate order interchanges the two margins. -/
namespace Nine
open Projection

def bitlist : Nat → Nat → Word
  | 0, _ => []
  | k+1, x => decide (x%2=1) :: bitlist k (x/2)

def number : Word → Nat
  | [] => 0
  | b::bs => b.toNat + 2 * number bs

@[simp] theorem bitlist_size (k x : Nat) : (bitlist k x).length = k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp [bitlist, ih]

theorem number_lt (w : Word) : number w < 2^w.length := by
  induction w with
  | nil => decide
  | cons b t ih =>
    have h := b.toNat_le
    rw [number, List.length_cons, Nat.pow_succ]
    omega

@[simp] theorem bits_number (w : Word) : bitlist w.length (number w) = w := by
  induction w with
  | nil => rfl
  | cons b t ih =>
    have e : (b.toNat + 2 * number t) / 2 = number t := by have := b.toNat_le; omega
    rw [List.length_cons, bitlist, number, e, ih]
    cases b <;> simp [Nat.add_mul_mod_self_left]

theorem number_bits {k x : Nat} (h : x < 2^k) : number (bitlist k x) = x := by
  induction k generalizing x with
  | zero => simp [bitlist, number]; simpa using (show 0 = x by simp at h; omega)
  | succ k ih =>
    rw [Nat.pow_succ] at h
    rw [bitlist, number, ih (by omega)]
    by_cases p : x%2=1 <;> simp [p] <;> omega

theorem bits_distance (k x y : Nat) :
    Projection.ham (bitlist k x) (bitlist k y) = Nine.ham k x y := by
  induction k generalizing x y with
  | zero => rfl
  | succ k ih =>
    simp only [bitlist, Projection.ham, Nine.ham, ih]
    rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
      rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;> simp [hx, hy]

theorem bits_mod (k x : Nat) : bitlist k (x % 2^k) = bitlist k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ, bitlist, Nat.mod_mul_left_mod, Nat.mod_mul_left_div_self, ih]
    rfl

theorem bits_dst (k x : Nat) (hk : k ≤ 8) : bitlist k (dst x) = bitlist k x := by
  have h : 2^k ∣ 256 := Nat.pow_dvd_pow 2 hk
  unfold dst
  rw [← bits_mod k (x%256), Nat.mod_mod_of_dvd x h, bits_mod]

theorem bits_extend (k x : Nat) :
    ∃ b : Bool, bitlist (k+1) x = bitlist k x ++ [b] := by
  induction k generalizing x with
  | zero => exact ⟨_, rfl⟩
  | succ k ih =>
    obtain ⟨b,h⟩ := ih (x/2)
    exact ⟨b, congrArg (List.cons (decide (x%2=1))) h⟩

def profile (l : List Nat) (u : Word) : Int :=
  ((l.map (bitlist u.length)).count u : Nat)

theorem profile_cons (a : Nat) (l : List Nat) (u : Word) :
    profile (a::l) u = profile l u + (if bitlist u.length a = u then 1 else 0) := by
  by_cases h : bitlist u.length a = u <;> simp [profile, h]

theorem prof_nil (l : List Nat) : profile l [] = (l.length : Int) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [profile_cons, bitlist, ih]

theorem prof_nonneg (l : List Nat) : NN (profile l) 9 := by
  intro u _
  unfold profile
  omega

theorem prof_right (l : List Nat) (u : Word) :
    profile l u = profile l (u++[false]) + profile l (u++[true]) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨b,h⟩ := bits_extend u.length a
    simp only [profile_cons, ih, List.length_append, List.length_cons, List.length_nil, h]
    cases b <;> by_cases e : bitlist u.length a = u <;> simp [e] <;> omega

theorem prof_left (l : List Nat) (u : Word) :
    profile (l.map src) u = profile l (false::u) + profile l (true::u) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, profile_cons, ih, List.length_cons, bitlist, src, List.cons.injEq]
    by_cases h : a%2=1 <;> by_cases e : bitlist u.length (a/2) = u <;> simp [h,e] <;> omega

theorem prof_balanced (l : List Nat) (hp : (l.map src).Perm (l.map dst)) :
    Balanced (profile l) := by
  intro k hk u hu
  refine ⟨prof_right l u, ?_⟩
  rw [← prof_left]
  unfold profile
  rw [(hp.map (bitlist u.length)).count_eq]
  simp only [List.map_map, Function.comp_def, bits_dst _ _ (show u.length ≤ 8 by omega)]

theorem prof_cover (l : List Nat)
    (hc : ∀ t : Nat, t < 512 → ∃ e ∈ l, Nine.ham 9 t e ≤ 1) :
    Projection.Covers (profile l) := by
  intro w hw
  have ht := number_lt w
  rw [hw] at ht
  obtain ⟨e,he,hd⟩ := hc (number w) ht
  refine ⟨bitlist 9 e, bitlist_size _ _, ?_, ?_⟩
  · have h := bits_distance 9 (number w) e
    have hb : bitlist 9 (number w) = w := hw ▸ bits_number w
    rw [hb] at h
    exact h.symm ▸ hd
  · unfold profile
    rw [bitlist_size]
    have h : 0 < (l.map (bitlist 9)).count (bitlist 9 e) :=
      List.count_pos_iff.mpr (List.mem_map.mpr ⟨e, he, rfl⟩)
    omega

/-- The elementary sphere bound now uses the same Covers as the upper proof. -/
theorem lower52 {n : Nat} {s : Nat → Bool} (hc : Nine.Covers n s) : 52 ≤ n := by
  have h := minimum_size (prof_balanced _ (balance n s)) (prof_nonneg _) (prof_cover _ (by
    intro t ht
    obtain ⟨i,hi,hd⟩ := hc.2 t ht
    exact ⟨_,List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩,hd⟩))
  simp [prof_nil, windows] at h
  omega

theorem profile_count {l : List Nat} (hl : ∀ e ∈ l, e < 512)
    (x : Nat) (hx : x < 512) : profile l (bitlist 9 x) = (l.count x : Int) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha : a < 512 := hl _ (by simp)
    have eq : bitlist 9 a = bitlist 9 x ↔ a=x := by
      refine ⟨fun h => ?_, by rintro rfl; rfl⟩
      have hh := congrArg number h
      rwa [number_bits ha, number_bits hx] at hh
    rw [profile_cons, ih (by intro e he; exact hl e (by simp [he])), bitlist_size, List.count_cons]
    by_cases h : a=x <;> simp [eq, h]

/-- A mathematical description of the allowed paths, prior to implementation
    optimisations. It makes no reference to bit strings or graph connectivity. -/
def Trace (f : Projection.Table) : Prop :=
  f [] = 70 ∧ Balanced f ∧ 24 ≤ f [false] ∧ 24 ≤ f [true] ∧
  (∀ k, k ≤ 9 → Good f k) ∧
  (∀ m, m + 2 ≤ 9 → Feasible m f (choice f f))

theorem trace_of_admissible {l} (h : Admissible l) : Trace (profile l) := by
  obtain ⟨hl,_,hp,hc⟩ := h
  have bal := prof_balanced l hp
  have cv := prof_cover l hc
  have nn := prof_nonneg l
  have all := all_good bal nn cv
  have sz : profile l [] = 70 := by rw [prof_nil,hl]; decide
  have start := first_layer bal nn cv sz
  refine ⟨sz, bal, start.1, start.2.1, all, ?_⟩
  intro m hm
  exact (lift_iff hm (bal m (by omega)) (bal (m+1) (by omega))).mp (all _ hm)

theorem decode_lt (n p : Nat) : ∀ e ∈ decode n p, e < 512 := by
  induction n generalizing p with
  | zero => simp [decode]
  | succ n ih =>
    intro e he
    rw [decode,List.mem_cons] at he
    rcases he with rfl | ht
    · exact Nat.mod_lt _ (by decide)
    · exact ih _ e ht

/-- The one finite obligation, phrased as a count-table containment. -/
def AllTracesListed : Prop := ∀ f, Trace f →
  ∃ r ∈ table, ∀ x < 512, f (bitlist 9 x) = ((edges r).count x : Int)

theorem same_profile {l : List Nat} (h : Admissible l) {r : Row}
    (eq : ∀ x < 512, profile l (bitlist 9 x) = ((edges r).count x : Int)) :
    l.Perm (edges r) := by
  apply List.perm_iff_count.mpr
  intro x
  by_cases hx : x < 512
  · have hh := eq x hx
    rw [profile_count h.2.1 x hx] at hh
    omega
  · have h1 := List.count_eq_zero_of_not_mem (show x ∉ l from fun he => hx (h.2.1 x he))
    have h2 := List.count_eq_zero_of_not_mem (show x ∉ edges r from fun he => hx (decode_lt _ _ x he))
    rw [h1,h2]

theorem classification_of_traces (run : AllTracesListed) : Classification := by
  intro l h
  obtain ⟨r, hr, eq⟩ := run (profile l) (trace_of_admissible h)
  exact ⟨r,hr,same_profile h eq⟩

theorem optimal_if_traces_listed (run : AllTracesListed) :
    Nine.Covers 71 rosin ∧ ∀ n s, Nine.Covers n s → 71 ≤ n :=
  optimal_if_complete (classification_of_traces run)

/-- A hypothetical short cover survives every fresh-coordinate test in
    every order, yet it is missing from the final file, with multiplicities. -/
theorem missing_trace {n : Nat} {s : Nat → Bool}
    (hc : Nine.Covers n s) (hn : n ≤ 70) :
    ∃ f, Trace f ∧
      (∀ m, m+2 ≤ 9 → ∀ js : List Word, js.Nodup →
        (∀ j ∈ js, j.length = m) → Path m f (choice f f) (fun _ => false) js) ∧
      (∀ r ∈ table, ¬(∀ x < 512, f (bitlist 9 x) = ((edges r).count x : Int))) := by
  obtain ⟨h,miss⟩ := counterexample_forces_omission hc hn
  have tr := trace_of_admissible h
  refine ⟨_, tr, ?_, ?_⟩
  · intro m hm js hd hj
    exact follows hm (tr.2.2.2.2.2 m hm) _ js hd (fun j he => ⟨hj j he, rfl⟩)
  · exact fun r hr eq => miss r hr (same_profile h eq)

#print Trace
#print AllTracesListed
#check optimal_if_traces_listed
#print axioms missing_trace
#print axioms lower52
#print axioms trace_of_admissible
#print axioms classification_of_traces
#print axioms optimal_if_traces_listed
end Nine
