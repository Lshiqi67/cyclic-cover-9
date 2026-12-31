import First
import Bridge
import Narrow

/- Executable finite reference search. The proof below says that if its
   single Boolean check succeeds there is no missing table. There is no
   invocation of an external solver or assumption about a compiler. -/
namespace Nine
open Projection Narrow

def cube (m : Nat) : List Word :=
  (List.range (2^m)).map (bitlist m)

theorem in_cube {m : Nat} {i : Word} : i ∈ cube m ↔ i.length = m := by
  constructor
  · intro h
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
    exact bitlist_size _ _
  · rintro rfl
    exact List.mem_map.mpr ⟨number i,List.mem_range.mpr (number_lt i),bits_number i⟩

def possible (m : Nat) (g a b : Projection.Table) : Bool :=
  (cube m).all (fun i => decide (lower (m+2) g i ≤ maxRow (q (m+2)) a b i ∧
    minRow (q (m+2)) a b i ≤ Projection.upper (m+2) g i))

theorem possible_of_solution {m : Nat} {g a x b : Projection.Table}
    (hx : Feasible m g x) (h : Inside m a x b) : possible m g a b = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have he := in_cube.mp hi
  have h1 := hx.2 i he
  have h2 := row_range h (q (m+2)) i he
  exact decide_eq_true (by omega)

def pin (a : Projection.Table) (j : Word) (z : Nat) : Projection.Table :=
  fun i => if i=j then (z : Int) else a i

/-- Reject a box only if its row ranges exclude a solution. Otherwise
    explore all choices at a fresh coordinate. At a leaf, test the child. -/
def visit (m : Nat) (g : Projection.Table) (accept : Projection.Table → Bool) :
    List Word → Projection.Table → Projection.Table → Bool
  | [], a, b => if possible m g a b then accept (build g a) else true
  | j::js, a, b =>
    if possible m g a b then
      (List.range ((span g j).toNat+1)).all fun z =>
        visit m g accept js (pin a j z) (pin b j z)
    else true

def Agrees (k : Nat) (g f : Projection.Table) : Prop :=
  ∀ w, w.length = k → g w = f w

theorem build_eq {m : Nat} {g a x : Projection.Table} (h : Agrees m a x) :
    Agrees (m+2) (build g a) (build g x) := by
  intro w hw
  cases w with
  | nil => simp at hw
  | cons b t =>
    have ht : t.reverse.length = m+1 := by simpa using (show t.length = m+1 by simpa using hw)
    rw [build,build]
    cases he : t.reverse with
    | nil => simp [he] at ht
    | cons c r =>
      rw [he, List.length_cons] at ht
      simp only [h r.reverse (by simp; omega)]

/-- Every feasible choice is explored, including both endpoints. -/
theorem visited {m : Nat} {g x : Projection.Table} {accept : Projection.Table → Bool}
    (hx : Feasible m g x) {js : List Word} {a b : Projection.Table} (h : Inside m a x b)
    (hj : ∀ j ∈ js, j.length = m)
    (fixed : ∀ i, i.length = m → i ∉ js → a i = x i)
    (run : visit m g accept js a b = true) :
    ∃ child, Agrees (m+2) child (build g x) ∧ accept child = true := by
  induction js generalizing a b with
  | nil =>
    rw [visit, possible_of_solution hx h] at run
    exact ⟨_,build_eq (fun i hi => fixed i hi (by simp)),run⟩
  | cons j js ih =>
    have jl := hj j (by simp)
    have hjb := hx.1 j jl
    have hmem : (x j).toNat ∈ List.range ((span g j).toNat+1) :=
      List.mem_range.mpr (by omega)
    simp only [visit,possible_of_solution hx h,↓reduceIte] at run
    have r := List.all_eq_true.mp run _ hmem
    refine ih ?_ (fun i hi => hj i (by simp [hi])) ?_ r
    · intro i hi
      by_cases e : i=j
      · subst i
        simp only [pin, ↓reduceIte]
        omega
      · simpa [pin,e] using h i hi
    · intro i hi hn
      by_cases e : i=j
      · subst i
        simp only [pin, ↓reduceIte]
        omega
      · simpa [pin,e] using fixed i hi (by simp [e,hn])

def listed (g : Projection.Table) : Bool :=
  table.any fun r => (List.range 512).all fun x =>
    decide (g (bitlist 9 x) = ((edges r).count x : Int))

def walk (accept : Projection.Table → Bool) : Nat → Nat → Projection.Table → Bool
  | 0, _, g => accept g
  | d+1, m, g =>
    visit m g (walk accept d (m+1)) (cube m) (fun _ => 0) (span g)

theorem walk_sound {f : Projection.Table} (tr : Trace f) {d m : Nat} {g : Projection.Table}
    (depth : m+1+d=9) (hg : Agrees (m+1) g f)
    (run : walk listed d m g = true) :
    ∃ r ∈ table, ∀ x < 512, f (bitlist 9 x) = ((edges r).count x : Int) := by
  induction d generalizing m g with
  | zero =>
    rw [walk,listed] at run
    obtain ⟨r,hr,hok⟩ := List.any_eq_true.mp run
    refine ⟨r,hr,?_⟩
    intro x hx
    rw [← hg _ (by simp; omega)]
    exact of_decide_eq_true (List.all_eq_true.mp hok x (List.mem_range.mpr hx))
  | succ d ih =>
    have hp : Layer f g m := by
      intro i hi
      unfold Marg
      rw [hg _ (by simp [hi]),hg _ (by simp [hi]),hg _ (by simp [hi]),hg _ (by simp [hi])]
      exact tr.2.1 m (by omega) i hi
    have he : Layer g f (m+1) := by
      intro i hi
      unfold Marg
      rw [hg i hi]
      exact tr.2.1 (m+1) (by omega) i hi
    have hv := (lift_iff (by omega) hp he).mp (tr.2.2.2.2.1 (m+2) (by omega))
    rw [walk] at run
    obtain ⟨child,tc,rc⟩ := visited hv hv.1 (fun _ h => in_cube.mp h)
      (fun i hi hn => False.elim (hn (in_cube.mpr hi))) run
    exact ih (m:=m+1) (by omega) (fun w hw => (tc w hw).trans (build_choice he w hw)) rc

def root2 (p : Nat × Nat) : Projection.Table
  | [false,false] => p.2
  | [true,true] => 70 - 2 * (p.1 : Int) + p.2
  | _ => (p.1 : Int) - p.2

theorem start_pair {f : Projection.Table} (tr : Trace f) :
    ∃ p ∈ First.pairs, Agrees 2 (root2 p) f := by
  have h := tr.2.2.2.2.1
  obtain ⟨a,x,hp,_,_,h₀,h₁,h₂,h₃⟩ := First.two_complete tr.2.1 tr.1 (h 1 (by decide)) (h 2 (by decide))
  refine ⟨(a,x),hp,?_⟩
  intro w hw
  match w with
  | [b,c] => cases b <;> cases c <;> simp [root2,h₀,h₁,h₂,h₃]
  | [] | [_] | _::_::_::_ => simp at hw

/-- Closed finite computation left to certify. There are 192 initial nodes.
    This is a specification, not a claim that the kernel evaluated it. -/
def checkEnumeration : Bool :=
  First.pairs.all (fun p => walk listed 7 1 (root2 p))

theorem all_traces_if_enumerated (run : checkEnumeration = true) : AllTracesListed := by
  intro f tr
  obtain ⟨p,hp,hg⟩ := start_pair tr
  exact walk_sound tr (d:=7) (m:=1) (by decide) hg (List.all_eq_true.mp run p hp)

theorem optimal_if_enumerated (run : checkEnumeration = true) :
    Nine.Covers 71 rosin ∧ ∀ n s, Nine.Covers n s → 71 ≤ n :=
  optimal_if_traces_listed (all_traces_if_enumerated run)

#print checkEnumeration
#check optimal_if_enumerated
#print axioms visited
#print axioms walk_sound
#print axioms optimal_if_enumerated
end Nine
