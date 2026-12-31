import ReturnBase

namespace Return
open Projection

/- We can use Third.three_iff by constructing a balanced extension to all
   word lengths. The five short cycles 0, 1, 01, 001, 011 span the space
   of balanced three-bit tables over the integers. Their coefficients may
   be negative; only the margins and the first three layers are used. -/
private def oneInThree : StreamBits := fun i => decide (i % 3 = 2)
private def twoInThree : StreamBits := fun i => decide (i % 3 ≠ 0)

private def extension (a x X Y : Nat) : Projection.Table := fun w =>
  let b : Int := (a : Int) - x
  let c : Int := 70 - 2*(a : Int) + x
  (X : Int) * count (fun _ => false) 1 w +
  (c-b+Y) * count (fun _ => true) 1 w +
  ((Y : Int)-x+X) * count First.alt 2 w +
  ((x : Int)-X) * count oneInThree 3 w +
  (b-Y) * count twoInThree 3 w

private theorem balanced_extension (a x X Y : Nat) :
    Balanced (extension a x X Y) := by
  intro k hk w hw
  have h0 := count_balanced (s:=fun _ => false) (n:=1) (fun _ => rfl) k hk w hw
  have h1 := count_balanced (s:=fun _ => true) (n:=1) (fun _ => rfl) k hk w hw
  have h2 := count_balanced (s:=First.alt) (n:=2)
    (by intro i; simp [First.alt,Nat.add_mod_right]) k hk w hw
  have h3 := count_balanced (s:=oneInThree) (n:=3)
    (by intro i; simp [oneInThree,Nat.add_mod_right]) k hk w hw
  have h4 := count_balanced (s:=twoInThree) (n:=3)
    (by intro i; simp [twoInThree,Nat.add_mod_right]) k hk w hw
  constructor
  · simp only [extension,h0.1,h1.1,h2.1,h3.1,h4.1,Int.mul_add]
    omega
  · simp only [extension,h0.2,h1.2,h2.2,h3.2,h4.2,Int.mul_add]
    omega

private theorem extension_data (a x X Y : Nat) :
    extension a x X Y [] = 70 ∧ Third.Data (extension a x X Y) a x X Y := by
  simp [Third.Data,extension,count,total,hit,win,First.alt,oneInThree,twoInThree]
  omega

private theorem empty_good {f : Projection.Table} (h : f [] = 70) : Good f 0 := by
  constructor <;> intro w hw <;> rw [List.length_eq_zero_iff.mp hw] <;> simp [slack,adj,h]

theorem initial (z : Third.Quad) (hz : z ∈ Third.triples) :
    ∃ f, Partial 3 f ∧ Nine.Agrees 3 (Nine.start3 z) f := by
  obtain ⟨a,x,X,Y⟩ := z
  let f := extension a x X Y
  have hb : Balanced f := balanced_extension a x X Y
  obtain ⟨ht,hd⟩ := extension_data a x X Y
  obtain ⟨g1,g2,g3⟩ := (Third.three_iff hb ht hd).mpr hz
  refine ⟨f,⟨ht,fun k hk => hb k (by omega),?_⟩,?_⟩
  · intro k hk
    match k with
    | 0 => exact empty_good ht
    | 1 => exact g1
    | 2 => exact g2
    | 3 => exact g3
    | n+4 => omega
  · have hr := Third.reconstruct hb ht hd
    dsimp only at hr
    intro w hw
    match w with
    | [i,j,k] =>
      cases i <;> cases j <;> cases k <;> simp only [Nine.start3] <;> omega
    | [] | [_] | [_,_] | _::_::_::_::_ => simp at hw

#print axioms initial
end Return
