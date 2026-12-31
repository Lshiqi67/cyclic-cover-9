import Final

/-!
Fourth-layer seeds, with no quotient by bit complementation.
P,Q,R,S denote the four absolute 0i0 counts for i = 00,01,10,11.
The opposite corners P,S have the same neighbour sum u=Q+R, and Q,R
have the same neighbour sum t=P+S. At fixed u,t there are two independent
one-dimensional intervals. The other two counts follow by subtraction.
-/

namespace Fourth
open Projection
open Nine (Agrees Trace start3 start_three)

abbrev Quad := Third.Quad
abbrev Seed := Quad × Quad

structure Range where
  lo : Int
  hi : Int

def Range.Has (I : Range) (x : Nat) : Prop := I.lo ≤ x ∧ (x : Int) ≤ I.hi

def Range.meet (I J : Range) : Range := ⟨max I.lo J.lo, min I.hi J.hi⟩

def Range.add (I J : Range) : Range := ⟨I.lo + J.lo, I.hi + J.hi⟩

def Range.splitAt (I J : Range) (t : Nat) : Range :=
  I.meet ⟨(t : Int) - J.hi, (t : Int) - J.lo⟩

def Range.values (I : Range) : List Nat := Third.interval I.lo I.hi

def Range.size (I : Range) : Nat := (I.hi+1-I.lo.toNat).toNat

theorem Range.mem (I : Range) (x : Nat) : x ∈ I.values ↔ I.Has x :=
  Third.mem_interval _ _ _

theorem Range.length (I : Range) : I.values.length = I.size := by
  simp [Range.values, Third.interval, Range.size]

theorem Range.meet_iff (I J : Range) (x : Nat) :
    (I.meet J).Has x ↔ I.Has x ∧ J.Has x := by
  simp only [meet, Has, Int.max_le, Int.le_min]
  omega

theorem Range.add_has {I J : Range} {x y : Nat} (h : I.Has x) (g : J.Has y) :
    (I.add J).Has (x+y) := by
  unfold Has add at *
  dsimp only
  omega

theorem Range.split_has {I J : Range} {x y : Nat} (h : I.Has x) (g : J.Has y) :
    x ∈ (I.splitAt J (x+y)).values := by
  rw [mem, splitAt, meet_iff]
  refine ⟨h,?_⟩
  unfold Has at *
  dsimp only
  omega

structure Row where
  box : Range
  band : Range

def Row.Fits (d : Row) (x u : Nat) : Prop :=
  d.box.Has x ∧ d.band.Has (4*x+u)

/-- Restrict x from its own constraint when the sum of its two neighbours is u. -/
def Row.slice (d : Row) (u : Nat) : Range :=
  d.box.meet ⟨(d.band.lo - u + 3)/4, (d.band.hi - u)/4⟩

theorem Row.slice_iff (d : Row) (u x : Nat) :
    (d.slice u).Has x ↔ d.Fits x u := by
  rw [slice,Range.meet_iff,Fits]
  apply and_congr_right
  intro _
  unfold Range.Has
  dsimp only
  omega

/-- 4Q+t and 4R+t add up to 4u+2t. Hence the interval for t below. -/
def induced (q r : Row) (u : Nat) : Range :=
  ⟨(q.band.lo + r.band.lo - 4*u + 1)/2, (q.band.hi + r.band.hi - 4*u)/2⟩

theorem induced_has {q r : Row} {Q R t : Nat}
    (h : q.Fits Q t) (g : r.Fits R t) : (induced q r (Q+R)).Has t := by
  have h₁ := h.2
  have h₂ := g.2
  unfold induced Range.Has at *
  dsimp only
  omega

def tRange (p q r s : Row) (u : Nat) : Range :=
  ((p.slice u).add (s.slice u)).meet (induced q r u)

def pRange (p s : Row) (u t : Nat) := (p.slice u).splitAt (s.slice u) t

def qRange (q r : Row) (u t : Nat) := (q.slice t).splitAt (r.slice t) u

def rectangle (p q r s : Row) (u t : Nat) : List Quad :=
  (pRange p s u t).values.flatMap fun P =>
    (qRange q r u t).values.map fun Q => (P,Q,u-Q,t-P)

def generate (p q r s : Row) : List Quad :=
  (q.box.add r.box).values.flatMap fun u =>
    (tRange p q r s u).values.flatMap fun t => rectangle p q r s u t

theorem generate_complete {p q r s : Row} {P Q R S : Nat}
    (hp : p.Fits P (Q+R)) (hq : q.Fits Q (P+S))
    (hr : r.Fits R (P+S)) (hs : s.Fits S (Q+R)) :
    (P,Q,R,S) ∈ generate p q r s := by
  have hp' := (p.slice_iff _ _).mpr hp
  have hq' := (q.slice_iff _ _).mpr hq
  have hr' := (r.slice_iff _ _).mpr hr
  have hs' := (s.slice_iff _ _).mpr hs
  apply List.mem_flatMap.mpr
  refine ⟨Q+R, (Range.mem _ _).mpr (Range.add_has hq.1 hr.1), ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨P+S, ?_, ?_⟩
  · rw [Range.mem,tRange,Range.meet_iff]
    exact ⟨Range.add_has hp' hs',induced_has hq hr⟩
  · apply List.mem_flatMap.mpr
    exact ⟨P, Range.split_has hp' hs', List.mem_map.mpr
      ⟨Q, Range.split_has hq' hr', by simp⟩⟩


def constraint (g : Projection.Table) (i : Word) : Row :=
  let d := 32 - g (i ++ [false]) - g (false :: i)
  ⟨⟨low g i, high g i⟩, ⟨low (slack g) i+d, high (slack g) i+d⟩⟩

def corners (a : Quad) : List Quad :=
  let g := start3 a
  generate (constraint g [false,false]) (constraint g [false,true])
    (constraint g [true,false]) (constraint g [true,true])

def seeds : List Seed :=
  Third.triples.flatMap fun a => (corners a).map fun b => (a,b)

def read (b : Quad) : Projection.Table
  | [false,false] => b.1
  | [false,true] => b.2.1
  | [true,false] => b.2.2.1
  | [true,true] => b.2.2.2
  | _ => 0

def start4 (z : Seed) : Projection.Table :=
  let g := start3 z.1
  build g (fun i => read z.2 i - low g i)

theorem fits_of_good {f g : Projection.Table} (h : Layer g f 3)
    (hg : Good f 4) (i : Word) (hi : i.length = 2) (x u : Nat)
    (hx : corner f i = x) (hu : adj i (corner f) = u) :
    (constraint g i).Fits x u := by
  have h₁ := (nn_iff (m:=2) h).mp hg.1 i hi
  have h₂ := (nn_iff (m:=2) (slack_layer (by decide) h)).mp hg.2 i hi
  rw [corner_slack h i hi, row, hx, hu] at h₂
  simp [q] at h₂
  simp only [Row.Fits, Range.Has, constraint]
  omega

theorem agree_four {f g : Projection.Table} (h : Layer g f 3)
    (b : Quad) (hb : Agrees 2 (read b) (corner f)) :
    Agrees 4 (build g (fun i => read b i - low g i)) f := by
  have hc : Agrees 2 (fun i => read b i - low g i) (choice g f) := by
    intro i hi
    simp only [choice,hb _ hi]
  intro w hw
  exact (Nine.build_eq hc w hw).trans (build_choice h w hw)


theorem corners_complete {f : Projection.Table} {a : Quad} (h : Layer (start3 a) f 3)
    (hg : Good f 4) : ∃ b ∈ corners a, Agrees 4 (start4 (a,b)) f := by
  have nn (i : Word) (hi : i.length = 2) :
      corner f i = (↑(corner f i).toNat : Int) := by
    have hnn : 0 ≤ corner f i := hg.1 _ (by simp [hi])
    omega
  let P := (corner f [false,false]).toNat
  let Q := (corner f [false,true]).toNat
  let R := (corner f [true,false]).toNat
  let S := (corner f [true,true]).toNat
  have hp : corner f [false,false] = (P : Int) := nn _ rfl
  have hq : corner f [false,true] = (Q : Int) := nn _ rfl
  have hr : corner f [true,false] = (R : Int) := nn _ rfl
  have hs : corner f [true,true] = (S : Int) := nn _ rfl
  refine ⟨(P,Q,R,S),?_,?_⟩
  · apply generate_complete
    · apply fits_of_good h hg _ rfl _ _ hp
      simp [adj,hq,hr,Int.add_comm]
    · apply fits_of_good h hg _ rfl _ _ hq
      simp [adj,hp,hs,Int.add_comm]
    · apply fits_of_good h hg _ rfl _ _ hr
      simp [adj,hp,hs,Int.add_comm]
    · apply fits_of_good h hg _ rfl _ _ hs
      simp [adj,hq,hr,Int.add_comm]
  · apply agree_four h
    intro w hw
    match w with
    | [false,false] => exact hp.symm
    | [false,true] => exact hq.symm
    | [true,false] => exact hr.symm
    | [true,true] => exact hs.symm
    | [] | [_] | _::_::_::_ => simp at hw

theorem start_four {f : Projection.Table} (tr : Trace f) :
    ∃ z ∈ seeds, Agrees 4 (start4 z) f := by
  obtain ⟨a,ha,hg⟩ := start_three tr
  have h : Layer (start3 a) f 3 := by
    intro i hi
    unfold Marg
    rw [hg _ hi]
    exact tr.2.1 3 (by decide) i hi
  obtain ⟨b,hb,he⟩ := corners_complete h (tr.2.2.2.2.1 4 (by decide))
  exact ⟨(a,b),List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩,he⟩

def checkFiveLifts : Bool := seeds.all fun z => Nine.walk Nine.listed 5 3 (start4 z)

theorem classification_if_five_lifts (run : checkFiveLifts = true) : Nine.Classification := by
  apply Nine.classification_of_traces
  intro f tr
  obtain ⟨z,hz,hg⟩ := start_four tr
  exact Nine.walk_sound tr (d:=5) (m:=3) (by decide) hg (List.all_eq_true.mp run z hz)

theorem optimal_if_five_lifts (run : checkFiveLifts = true) :
    Nine.Covers 71 Nine.rosin ∧ ∀ n s, Nine.Covers n s → 71 ≤ n :=
  Nine.optimal_if_complete (classification_if_five_lifts run)


/-! A separate way to compute the seed count without building each seed. -/

def totalBy {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | a :: t => f a + totalBy f t

theorem total_length {α β : Type} (xs : List α) (f : α → List β) (g : α → Nat)
    (h : ∀ a, (f a).length = g a) : (xs.flatMap f).length = totalBy g xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [totalBy, h, ih]

theorem rectangle_length (p q r s : Row) (u t : Nat) :
    (rectangle p q r s u t).length = (pRange p s u t).size * (qRange q r u t).size := by
  rw [← Range.length, ← Range.length]
  unfold rectangle
  induction (pRange p s u t).values with
  | nil => simp
  | cons P l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_map,
      List.length_cons, ih, Nat.succ_mul]
    omega

def countRows (p q r s : Row) : Nat :=
  totalBy (fun u =>
    totalBy (fun t => (pRange p s u t).size * (qRange q r u t).size)
      (tRange p q r s u).values)
    (q.box.add r.box).values

theorem count_rows (p q r s : Row) : (generate p q r s).length = countRows p q r s := by
  apply total_length
  intro u
  exact total_length _ _ _ (rectangle_length p q r s u)

def countAt (a : Quad) : Nat :=
  let g := start3 a
  countRows (constraint g [false,false]) (constraint g [false,true])
    (constraint g [true,false]) (constraint g [true,true])

theorem count_at (a : Quad) : (corners a).length = countAt a := count_rows _ _ _ _

theorem seed_length : seeds.length = totalBy countAt Third.triples := by
  apply total_length
  intro a
  rw [List.length_map, count_at]

#print axioms start_four
#print axioms optimal_if_five_lifts
#print axioms seed_length
end Fourth

