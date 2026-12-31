import Sprint
import Final

namespace Speed
open Projection
open Nine (bitlist)

def Rep (m : Nat) (a : A) (f : Projection.Table) : Prop :=
  a.size = 2^m ∧ ∀ i : Nat, i < 2^m → atI a i = f (bitlist m i)

theorem tab_at {n i : Nat} (f : Nat → Int) (hi : i < n) : atI (tab n f) i = f i := by
  simp [atI,tab,hi]

theorem tab_size (n : Nat) (f : Nat → Int) : (tab n f).size = n := by
  simp [tab]


/-- The order follows the recursive definition of Projection.adj. -/
private def neighbours : Word → List Word
  | [] => []
  | b::u => ((!b)::u) :: (neighbours u).map (List.cons b)

private theorem neighbours_sum (f : Projection.Table) (w : Word) :
    ((neighbours w).map f).sum = adj w f := by
  induction w generalizing f with
  | nil => rfl
  | cons b w ih =>
    simp only [neighbours,List.map_cons,List.map_map,List.sum_cons,adj,ih]
    rfl

private def indices (m i : Nat) : List Nat :=
  [i ^^^ 1, i ^^^ 2, i ^^^ 4] ++
    (if m > 3 then [i ^^^ 8] else []) ++
    (if m > 4 then [i ^^^ 16] else []) ++
    (if m > 5 then [i ^^^ 32] else [])

/- This finite computation contains no table entries. It checks solely
the position of each toggled index and its bound. -/
set_option maxHeartbeats 2000000 in
private theorem indices_check :
    ∀ m : Fin 7, 3 ≤ m.val → ∀ i : Fin (2^m.val),
      (indices m.val i.val).map (bitlist m.val) = neighbours (bitlist m.val i.val) ∧
      (indices m.val i.val).all (fun j => decide (j < 2^m.val)) = true := by
  decide +kernel

private theorem indices_sum {m : Nat} (hm : 3 ≤ m ∧ m ≤ 6) (a : A) (i : Nat) :
    ((indices m i).map (atI a)).sum = sumAdj m a i := by
  have e : m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
  rcases e with e | e | e | e <;> subst m <;> simp [indices,sumAdj]

theorem sumAdj_rep {m : Nat} (hm : 3 ≤ m ∧ m ≤ 6)
    {f : Projection.Table} {a : A} (h : Rep m a f) (i : Nat) (hi : i < 2^m) :
    sumAdj m a i = adj (bitlist m i) f := by
  obtain ⟨he,hb⟩ := indices_check ⟨m,by omega⟩ hm.1 ⟨i,hi⟩
  rw [←indices_sum hm,←neighbours_sum,←he,List.map_map]
  congr 1
  apply List.map_congr_left
  intro j hj
  exact h.2 j (of_decide_eq_true (List.all_eq_true.mp hb j hj))

/- Appending a bit at the high end and adding a low zero bit. -/
set_option maxHeartbeats 2000000 in
private theorem position_check :
    ∀ m : Fin 6, 3 ≤ m.val → ∀ i : Fin (2^m.val),
      bitlist (m.val+1) i.val = bitlist m.val i.val ++ [false] ∧
      bitlist (m.val+1) (2^m.val+i.val) = bitlist m.val i.val ++ [true] ∧
      bitlist (m.val+1) (2*i.val) = false :: bitlist m.val i.val := by
  decide +kernel


theorem rep_positions {m : Nat} (hm : 3 ≤ m ∧ m ≤ 5)
    {f : Projection.Table} {c : A} (hc : Rep (m+1) c f) (i : Nat) (hi : i < 2^m) :
    atI c i = f (bitlist m i ++ [false]) ∧
    atI c (2^m+i) = f (bitlist m i ++ [true]) ∧
    atI c (2*i) = f (false :: bitlist m i) := by
  have he : 2^(m+1) = 2^m * 2 := Nat.pow_succ _ _
  obtain ⟨ha,hb,hd⟩ := position_check ⟨m,by omega⟩ hm.1 ⟨i,hi⟩
  rw [hc.2 i (by omega), hc.2 (2^m+i) (by omega), hc.2 (2*i) (by omega)]
  exact ⟨congrArg f ha,congrArg f hb,congrArg f hd⟩

theorem rep_slack {m : Nat} (hm : 3 ≤ m ∧ m ≤ 5)
    {f : Projection.Table} {c : A} (hc : Rep (m+1) c f) :
    Rep (m+1) (slackArray m c) (slack f) := by
  have he : 2^(m+1) = 2*2^m := by rw [Nat.pow_succ,Nat.mul_comm]
  refine ⟨by rw [slackArray,tab_size,he],?_⟩
  intro i hi
  have h₀ : 9-(m+1) = (7-m).succ := by omega
  have h₁ : 10-((m+1:Nat):Int) = 6-(m:Int)+3 := by omega
  rw [slackArray,tab_at _ (by omega)]
  rw [slack, Nine.bitlist_size, h₀, Int.pow_succ, h₁,
    hc.2 i hi, sumAdj_rep (by omega) hc i hi]
  omega

theorem rep_low {m : Nat} (hm : 3 ≤ m ∧ m ≤ 5)
    {f : Projection.Table} {c : A} (hc : Rep (m+1) c f) :
    Rep m (lowArray m c) (low f) := by
  refine ⟨by rw [lowArray,tab_size],?_⟩
  intro i hi
  obtain ⟨_,h₁,h₂⟩ := rep_positions hm hc i hi
  rw [lowArray,tab_at _ hi,h₁,h₂]
  rfl

theorem rep_high {m : Nat} (hm : 3 ≤ m ∧ m ≤ 5)
    {f : Projection.Table} {c : A} (hc : Rep (m+1) c f) :
    Rep m (highArray m c) (high f) := by
  refine ⟨by rw [highArray,tab_size],?_⟩
  intro i hi
  obtain ⟨h₀,_,h₂⟩ := rep_positions hm hc i hi
  rw [highArray,tab_at _ hi,h₀,h₂]
  rfl

theorem rep_width {m : Nat} (hm : 3 ≤ m ∧ m ≤ 5)
    {f : Projection.Table} (tr : Nine.Trace f)
    {l h : A} (hl : Rep m l (low f)) (hh : Rep m h (high f)) :
    Rep m (widthArray m l h) (span f) := by
  refine ⟨by rw [widthArray,tab_size],?_⟩
  intro i hi
  rw [widthArray,tab_at _ hi, hh.2 _ hi, hl.2 _ hi]
  exact (span_eq (tr.2.1 m (by omega)) _ (Nine.bitlist_size _ _)).symm


theorem rep_up {m : Nat} (hm : 3 ≤ m ∧ m ≤ 5)
    {f : Projection.Table} {c s l : A} (hc : Rep (m+1) c f)
    (hs : Rep (m+1) s (slack f)) (hl : Rep m l (low f)) :
    Rep m (upArray m c s l) (upper (m+2) f) := by
  refine ⟨by rw [upArray,tab_size],?_⟩
  intro i hi
  obtain ⟨h₀,_,h₂⟩ := rep_positions hm hc i hi
  obtain ⟨t₀,_,t₂⟩ := rep_positions hm hs i hi
  rw [upArray,tab_at _ hi,h₀,h₂,t₀,t₂,hl.2 _ hi,sumAdj_rep (by omega) hl i hi]
  rw [upper,base,row,high,show q (m+2) = 6 - (m:Int) by unfold q; omega,
    show 9-(m+2) = 7-m by omega]
  omega

theorem row_high_split {m : Nat} {f : Projection.Table}
    (h : Layer f f m) (d : Int) (i : Word) (hi : i.length = m) :
    row d (high f) i = row d (low f) i + row d (span f) i := by
  have he (u : Word) (hu : u.length = m) : high f u = low f u + span f u := by
    rw [span_eq h u hu]
    omega
  rw [←row_add,row,row,he i hi]
  exact congrArg (_ + ·) (adj_congr i fun v hv _ => he v (hv.trans hi))

theorem rep_down {m : Nat} (hm : 3 ≤ m ∧ m ≤ 5)
    {f : Projection.Table} (tr : Nine.Trace f) {c s h : A} (hc : Rep (m+1) c f)
    (hs : Rep (m+1) s (slack f)) (hh : Rep m h (high f)) :
    Rep m (downArray m c s h) (fun i => row (q (m+2)) (span f) i - lower (m+2) f i) := by
  refine ⟨by rw [downArray,tab_size],?_⟩
  intro i hi
  obtain ⟨h₀,_,h₂⟩ := rep_positions hm hc i hi
  obtain ⟨_,t₁,t₂⟩ := rep_positions hm hs i hi
  rw [downArray,tab_at _ hi,h₀,h₂,t₁,t₂,hh.2 _ hi,sumAdj_rep (by omega) hh i hi]
  have hr := row_high_split (tr.2.1 m (by omega)) (6-(m:Int)) _ (Nine.bitlist_size m i)
  dsimp only
  rw [lower,base,low,show q (m+2) = 6 - (m:Int) by unfold q; omega,
    show 9-(m+2) = 7-m by omega]
  rw [row] at hr
  omega

theorem init_arrays {m : Nat} (hm : 3 ≤ m ∧ m ≤ 5)
    {f : Projection.Table} (tr : Nine.Trace f) {c : A} (hc : Rep (m+1) c f) :
    let s := slackArray m c
    let l := lowArray m c
    let h := highArray m c
    Rep m l (low f) ∧
    Rep m (widthArray m l h) (span f) ∧
    Rep m (upArray m c s l) (upper (m+2) f) ∧
    Rep m (downArray m c s h) (fun i => row (q (m+2)) (span f) i - lower (m+2) f i) := by
  have hs := rep_slack hm hc
  have hl := rep_low hm hc
  have hh := rep_high hm hc
  exact ⟨hl,rep_width hm tr hl hh,rep_up hm hc hs hl,rep_down hm tr hc hs hh⟩

#print axioms indices_check
#print axioms position_check
#print axioms sumAdj_rep
#print axioms init_arrays

end Speed

