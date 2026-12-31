import First

namespace Third
open Projection

abbrev Quad := Nat × Nat × Nat × Nat

def interval (L U : Int) : List Nat := List.range' L.toNat (U+1-L.toNat).toNat

def xs (a x : Nat) := interval ((x : Int) - (a-x : Int)) x

/-- Intersect the count constraint and both slack constraints at fixed X. -/
def ys (a x X : Nat) :=
  let b : Int := (a : Int)-x
  let c : Int := 70-2*(a : Int)+x
  let s0 : Int := 6*(x : Int)+2*a-128
  let s1 : Int := 6*(a : Int)-6*x-58
  let s2 : Int := 432-14*(a : Int)+6*x
  let r : Int := 64-2*(x : Int)-5*X
  let t : Int := 64-2*b-X
  interval (max (b-c) (max (max 0 (s0-s1)+r) ((max 0 (s1-s2)+t+4)/5)))
    (min b (min (s0+r) ((s1+t)/5)))

def fibre (a x X : Nat) : List Quad :=
  (ys a x X).map fun Y => (a,x,X,Y)

def block (p : Nat × Nat) : List Quad := (xs p.1 p.2).flatMap (fibre p.1 p.2)

def triples := First.pairs.flatMap block

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem count_three : triples.length = 4146 := by decide +kernel

#print axioms count_three


theorem mem_interval (L U : Int) (z : Nat) :
    z ∈ interval L U ↔ L ≤ z ∧ (z : Int) ≤ U := by
  rw [interval, List.mem_range']
  constructor
  · rintro ⟨i,hi,he⟩
    omega
  · intro h
    exact ⟨z-L.toNat,by omega,by omega⟩

theorem mem_three (a x X Y : Nat) : (a,x,X,Y) ∈ triples ↔
    (a,x) ∈ First.pairs ∧ X ∈ xs a x ∧ Y ∈ ys a x X := by
  simp [triples, block, fibre]
  constructor
  · rintro ⟨_,_,hp,_,hX,_,hY,rfl,rfl,rfl,rfl⟩
    exact ⟨hp,hX,hY⟩
  · rintro ⟨hp,hX,hY⟩
    exact ⟨a,x,hp,X,hX,Y,hY,rfl,rfl,rfl,rfl⟩

def Data (f : Table) (a x X Y : Nat) : Prop :=
  f [false] = a ∧ f [false,false] = x ∧
  f [false,false,false] = X ∧ f [false,true,false] = Y

theorem reconstruct {f : Table} (hf : Balanced f) (ht : f [] = 70)
    {a x X Y : Nat} (hd : Data f a x X Y) :
    let b : Int := (a : Int)-x
    let c : Int := 70-2*(a : Int)+x
    f [false,false,false] = X ∧ f [false,false,true] = (x : Int)-X ∧
    f [false,true,false] = Y ∧ f [false,true,true] = b-Y ∧
    f [true,false,false] = (x : Int)-X ∧ f [true,false,true] = b-x+X ∧
    f [true,true,false] = b-Y ∧ f [true,true,true] = c-b+Y := by
  obtain ⟨ha,hx,hX,hY⟩ := hd
  have hh := First.formula f hf ht
  have h0 := hf 2 (by decide) [false,false] rfl
  have h1 := hf 2 (by decide) [false,true] rfl
  have h2 := hf 2 (by decide) [true,false] rfl
  have h3 := hf 2 (by decide) [true,true] rfl
  simp only [Marg, List.cons_append,List.nil_append] at h0 h1 h2 h3
  dsimp
  omega

set_option maxHeartbeats 500000 in
theorem three_iff {f : Table} (hf : Balanced f) (ht : f [] = 70)
    {a x X Y : Nat} (hd : Data f a x X Y) :
    Good f 1 ∧ Good f 2 ∧ Good f 3 ↔ (a,x,X,Y) ∈ triples := by
  have hr := reconstruct hf ht hd
  obtain ⟨ha,hx,hX,hY⟩ := hd
  obtain ⟨_,h01,h10,h11⟩ := First.formula f hf ht
  have hm := hf 2 (by decide)
  have hs := slack_layer (by decide) hm
  have aux (g : Table) (hg : Layer g g 2) :
      NN g 3 ↔ (low g [false] ≤ corner g [false] ∧ corner g [false] ≤ high g [false]) ∧
        (low g [true] ≤ corner g [true] ∧ corner g [true] ≤ high g [true]) := by
    rw [nn_iff (m:=1) hg]
    constructor
    · intro h
      exact ⟨h _ rfl, h _ rfl⟩
    · intro h i hi
      match i with
      | [] => simp at hi
      | [false] => exact h.1
      | [true] => exact h.2
      | _ :: _ :: _ => simp at hi
  rw [← and_assoc, First.two_iff f hf ht a x ha hx, mem_three]
  apply and_congr_right
  intro _
  rw [Good, aux f hm, aux (slack f) hs, xs, mem_interval, ys]
  rw [mem_interval]
  simp only [low, high, corner, cell, List.cons_append, List.nil_append, slack, adj,
    List.length_cons, List.length_nil, Bool.not_false, Bool.not_true,
    h01, h10, h11, ha, hx, hX, hY]
  simp at hr ⊢
  simp only [Int.max_le, Int.le_min, Int.ediv_le_iff_le_mul (by decide : (0:Int)<5),
    Int.le_ediv_iff_mul_le (by decide : (0:Int)<5)]
  constructor <;> intro h <;> repeat' apply And.intro
  all_goals omega


theorem three_complete {f : Table} (hf : Balanced f) (ht : f [] = 70)
    (h₁ : Good f 1) (h₂ : Good f 2) (h₃ : Good f 3) :
    ∃ a x X Y : Nat, (a,x,X,Y) ∈ triples ∧ Data f a x X Y := by
  obtain ⟨a,x,_,ha,_,hx,_⟩ := First.two_complete hf ht h₁ h₂
  have hp := h₃.1 [false,false,false] rfl
  have hq := h₃.1 [false,true,false] rfl
  have hd : Data f a x (f [false,false,false]).toNat (f [false,true,false]).toNat :=
    ⟨ha,hx,by omega,by omega⟩
  exact ⟨_,_,_,_,(three_iff hf ht hd).mp ⟨h₁,h₂,h₃⟩,hd⟩


theorem distinct_three : triples.Nodup := by
  rw [triples, List.nodup_iff_pairwise_ne, List.pairwise_flatMap]
  constructor
  · intro p _
    rw [block, List.pairwise_flatMap]
    constructor
    · intro X _
      rw [fibre, List.pairwise_map]
      apply List.Pairwise.imp _ (show (ys p.1 p.2 X).Nodup from List.nodup_range' 1)
      intro x y h e
      exact h (congrArg (fun q : Quad => q.2.2.2) e)
    · apply List.Pairwise.imp _ (show (xs p.1 p.2).Nodup from List.nodup_range' 1)
      intro x y h u hu v hv e
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hu
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv
      exact h (congrArg (fun q : Quad => q.2.2.1) e)
  · apply List.Pairwise.imp _ First.distinct_two
    intro p t h u hu v hv e
    obtain ⟨_,_,ha⟩ := List.mem_flatMap.mp hu
    obtain ⟨_,_,hb⟩ := List.mem_flatMap.mp hv
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
    exact h (congrArg (fun q : Quad => (q.1,q.2.1)) e)

#print axioms distinct_three
#print axioms reconstruct
#print axioms three_iff
#print axioms three_complete

end Third
