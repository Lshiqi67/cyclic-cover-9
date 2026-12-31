import Projection

namespace First
open Projection

def singles := List.range' 24 23

/- Write a for the number of zeros and x for the number of 00 windows.
   The four entries are x, a-x, a-x, 70-2a+x. The distinct slacks are
   6x+2a-128, 6a-6x-58, and 432-14a+6x.
   For 24 ≤ a ≤ 46 the lower endpoint below and x ≤ a-10 enforce
   both counts and slacks. Natural subtraction truncates at zero.
   The proof two_iff checks these rounding choices against Good directly. -/
def bottom (a : Nat) := max ((133 - 2*a)/6) ((14*a-427)/6)

def block (a : Nat) : List (Nat × Nat) :=
  (List.range' (bottom a) (a-9-bottom a)).map fun x => (a,x)

def pairs := singles.flatMap block

theorem count_one : singles.length = 23 := by decide +kernel
theorem count_two : pairs.length = 192 := by decide +kernel


theorem distinct_one : singles.Nodup := List.nodup_range' 1

theorem distinct_two : pairs.Nodup := by
  rw [pairs, List.nodup_iff_pairwise_ne, List.pairwise_flatMap]
  constructor
  · intro a _
    rw [block, List.pairwise_map]
    apply List.Pairwise.imp _ (List.nodup_range' 1)
    intro x y h e
    exact h (congrArg Prod.snd e)
  · apply List.Pairwise.imp _ distinct_one
    intro a b hab x hx y hy he
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
    exact hab (congrArg Prod.fst he)

theorem mem_one (a : Nat) : a ∈ singles ↔ 24 ≤ a ∧ a ≤ 46 := by
  simp only [singles, List.mem_range', Nat.one_mul]
  constructor
  · rintro ⟨i, hi, he⟩
    omega
  · intro h
    exact ⟨a-24, by omega, by omega⟩

theorem mem_two (a x : Nat) : (a,x) ∈ pairs ↔
    a ∈ singles ∧ bottom a ≤ x ∧ x ≤ a-10 := by
  have aux : (a,x) ∈ pairs ↔ a ∈ singles ∧ x ∈ List.range' (bottom a) (a-9-bottom a) := by
    simp [pairs, block]
  rw [aux, mem_one, List.mem_range']
  constructor
  · rintro ⟨h,i,hi,he⟩
    omega
  · rintro ⟨h,hl,hu⟩
    exact ⟨h,x-bottom a,by omega,by omega⟩

theorem single_iff (f : Table) (hf : Balanced f) (ht : f [] = 70) :
    Good f 1 ↔ 24 ≤ f [false] ∧ f [false] ≤ 46 := by
  have he : f [] = f [false] + f [true] := (hf 0 (by decide) [] rfl).2
  constructor
  · intro h
    have h₀ := h.2 [false] rfl
    have h₁ := h.2 [true] rfl
    change 0 ≤ 9 * f [false] + (f [true]+0) - 256 at h₀
    change 0 ≤ 9 * f [true] + (f [false]+0) - 256 at h₁
    omega
  · intro h
    constructor <;> intro w hw <;>
      (match w with
       | [] => simp at hw
       | [b] => cases b <;> simp [slack, adj] <;> omega
       | _ :: _ :: _ => simp at hw)

theorem formula (f : Table) (hf : Balanced f) (ht : f [] = 70) :
    f [true] = 70 - f [false] ∧
    f [false,true] = f [false] - f [false,false] ∧
    f [true,false] = f [false] - f [false,false] ∧
    f [true,true] = 70 - 2 * f [false] + f [false,false] := by
  have he : f [] = f [false] + f [true] := (hf 0 (by decide) [] rfl).2
  have h₁ : f [false] = f [false,false] + f [false,true] :=
    (hf 1 (by decide) [false] rfl).1
  have h₂ : f [false] = f [false,false] + f [true,false] :=
    (hf 1 (by decide) [false] rfl).2
  have h₃ : f [true] = f [true,false] + f [true,true] :=
    (hf 1 (by decide) [true] rfl).1
  omega

theorem two_iff (f : Table) (hf : Balanced f) (ht : f [] = 70)
    (a x : Nat) (ha : f [false] = a) (hx : f [false,false] = x) :
    Good f 1 ∧ Good f 2 ↔ (a,x) ∈ pairs := by
  obtain ⟨_,h₁,h₂,h₃⟩ := formula f hf ht
  rw [single_iff f hf ht, mem_two, mem_one]
  unfold bottom
  constructor
  · rintro ⟨h,hg⟩
    have s₀ := hg.2 [false,false] rfl
    have s₁ := hg.2 [false,true] rfl
    have s₂ := hg.2 [true,true] rfl
    simp [slack, adj] at s₀ s₁ s₂
    omega
  · intro h
    refine ⟨by omega,?_,?_⟩ <;> intro w hw <;>
      (match w with
       | [] => simp at hw
       | [_] => simp at hw
       | [b,c] => cases b <;> cases c <;> simp [slack, adj] <;> omega
       | _ :: _ :: _ :: _ => simp at hw)


theorem one_complete {f : Table} (hf : Balanced f) (ht : f [] = 70) (h : Good f 1) :
    ∃ a ∈ singles, f [false] = (a : Int) ∧ f [true] = 70 - (a : Int) := by
  have hs := (single_iff f hf ht).mp h
  have h₀ := (formula f hf ht).1
  refine ⟨(f [false]).toNat, ?_, by omega, by omega⟩
  rw [mem_one]
  omega

theorem two_complete {f : Table} (hf : Balanced f) (ht : f [] = 70)
    (h₁ : Good f 1) (h₂ : Good f 2) :
    ∃ a x : Nat, (a,x) ∈ pairs ∧ f [false] = a ∧ f [true] = 70 - (a : Int) ∧
      f [false,false] = x ∧ f [false,true] = (a : Int) - x ∧
      f [true,false] = (a : Int) - x ∧ f [true,true] = 70 - 2*(a : Int) + x := by
  obtain ⟨a, _, ha, ht'⟩ := one_complete hf ht h₁
  have hx := h₂.1 [false,false] rfl
  have he := formula f hf ht
  refine ⟨a,(f [false,false]).toNat,?_,by omega⟩
  exact (two_iff f hf ht _ _ ha (by omega)).mp ⟨h₁,h₂⟩

/-- A balanced table with the prescribed entries, using constant loops and
the two alternating windows. This does not require graph connectivity. -/
def alt : StreamBits := fun i => decide (i%2 = 1)

def rep (a x : Nat) : Table := fun u =>
  (x : Int) * count (fun _ => false) 1 u +
  ((a : Int)-x) * count alt 2 u +
  (70-2*(a : Int)+x) * count (fun _ => true) 1 u

theorem rep_balanced (a x : Nat) : Balanced (rep a x) := by
  intro k hk u hu
  have hs : Periodic alt 2 := by intro i; simp [alt, Nat.add_mod_right]
  have h₀ := count_balanced (s := fun _ => false) (n := 1) (fun _ => rfl) k hk u hu
  have h₁ := count_balanced hs k hk u hu
  have h₂ := count_balanced (s := fun _ => true) (n := 1) (fun _ => rfl) k hk u hu
  constructor
  · simp only [rep, h₀.1, h₁.1, h₂.1, Int.mul_add]
    omega
  · simp only [rep, h₀.2, h₁.2, h₂.2, Int.mul_add]
    omega

theorem rep_data (a x : Nat) :
    rep a x [] = 70 ∧ rep a x [false] = a ∧ rep a x [false,false] = x := by
  simp [rep, count, total, hit, win, alt]
  omega

theorem one_sound (a : Nat) (h : a ∈ singles) :
    ∃ f : Table, Balanced f ∧ f [] = 70 ∧ Good f 1 ∧ f [false] = a := by
  obtain ⟨ht,ha,_⟩ := rep_data a 0
  refine ⟨rep a 0, rep_balanced _ _, ht, ?_, ha⟩
  rw [single_iff _ (rep_balanced _ _) ht, ha]
  rw [mem_one] at h
  omega

theorem two_sound (a x : Nat) (h : (a,x) ∈ pairs) :
    ∃ f : Table, Balanced f ∧ f [] = 70 ∧ Good f 1 ∧ Good f 2 ∧
      f [false] = a ∧ f [false,false] = x := by
  obtain ⟨ht, ha, hx⟩ := rep_data a x
  obtain ⟨h₁,h₂⟩ := (two_iff (rep a x) (rep_balanced _ _) ht a x ha hx).mpr h
  exact ⟨rep a x, rep_balanced _ _, ht, h₁, h₂, ha, hx⟩

#print axioms count_one
#print axioms count_two
#print axioms distinct_one
#print axioms distinct_two
#print axioms one_complete
#print axioms two_complete
#print axioms one_sound
#print axioms two_sound

end First
