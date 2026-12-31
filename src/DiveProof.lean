import Residual
import ExpandFast

namespace Speed
open Projection
open Nine (bitlist bitlist_size)

/-- Unfold one actual recursive call, retaining the selected coordinate.
    The zero-width fast path must leave all three arrays unchanged. -/
theorem descend {m n i : Nat} {d : Int} {acc : A → Bool} {c w x u t : A}
    (ok : dive acc m n d c w (i+1) x u t = true)
    (hi : i < x.size) (z : Int) (hz : 0 ≤ z ∧ z ≤ atI w i)
    (hu : z ≤ capAt m d u i) (ht : atI w i - z ≤ capAt m d t i) :
    dive acc m n d c w i (setA x i (atI x i+z))
      (Speed.charge m d u i z) (Speed.charge m d t i (atI w i-z)) = true := by
  rw [dive] at ok
  by_cases hw : atI w i = 0
  · have he : z = 0 := by omega
    rw [he,hw,Int.sub_zero,assign_zero hi]
    simp only [Speed.charge,↓reduceIte]
    simpa only [hw,↓reduceIte] using ok
  simp only [hw,↓reduceIte] at ok
  have h1 : max 0 (atI w i-capAt m d t i) ≤ z := by omega
  have h2 : z ≤ min (atI w i) (capAt m d u i) := by omega
  split at ok
  · omega
  split at ok
  · rw [show z = max 0 (atI w i-capAt m d t i) by omega]
    exact ok
  · exact interval_covers h1 (by omega) ok

theorem dive_sound {m : Nat} (hm : 3 ≤ m ∧ m ≤ 5) {f : Table} (tr : Nine.Trace f)
    {c w : A} (hc : Rep (m+1) c f) (hw : Rep m w (span f))
    {acc : A → Bool} {p : Nat} (hp : p ≤ 2^m) {x u t : A}
    (hx : Current m p f x)
    (hu : Budget m p (q (m+2)) (choice f f) u)
    (ht : Budget m p (q (m+2)) (dual (span f) (choice f f)) t)
    (ok : dive acc m (2^m) (q (m+2)) c w p x u t = true) :
    ∃ y, Rep (m+2) y f ∧ acc y = true := by
  induction p generalizing x u t with
  | zero =>
    rw [dive] at ok
    refine ⟨_,expanded (by omega) tr hc.2 ?_, ok⟩
    intro j hj
    simpa using hx.2 j hj
  | succ i ih =>
    have hv := (tr.2.2.2.2.2 m (by omega)).1
    have hi : i < 2^m := hp
    have hd : 0 < q (m+2) := by unfold q; omega
    obtain ⟨h1,u'⟩ := consume hm hi hd (fun j hj => (hv j hj).1) hu
    obtain ⟨h2,t'⟩ := consume hm hi hd (fun j hj => (dual_box hv j hj).1) ht
    have hh := hv (bitlist m i) (by simp)
    have ok' := descend ok (by rw [hx.1]; exact hi) (choice f f (bitlist m i))
      (by rw [hw.2 i hi]; exact hh) h1 (by rw [hw.2 i hi]; exact h2)
    rw [hw.2 i hi] at ok'
    exact ih (by omega) (pin_current hi hx) u' t' ok'

/-- Every true trace has a successful continuation on each of the actual
    three computed lifts (m = 3,4,5, yielding lengths 5,6,7). -/
theorem run_sound {m : Nat} (hm : 3 ≤ m ∧ m ≤ 5) {f : Table} (tr : Nine.Trace f)
    {c : A} (hc : Rep (m+1) c f) {acc : A → Bool} (ok : run m c acc = true) :
    ∃ y, Rep (m+2) y f ∧ acc y = true := by
  obtain ⟨hl,hw,hu,ht⟩ := init_arrays hm tr hc
  have hv := tr.2.2.2.2.2 m (by omega)
  obtain ⟨bu,bt⟩ := start_budget hv hu ht
  have hd : 0 ≤ q (m+2) := by unfold q; omega
  have zu := budget_ok bu (fun j hj => (hv.1 j hj).1) hd
  have zt := budget_ok bt (fun j hj => (dual_box hv.1 j hj).1) hd
  have hx : Current m (2^m) f (lowArray m c) := by
    refine ⟨hl.1,?_⟩
    intro j hj
    simp [hj,hl.2 j hj]
  unfold run at ok
  have he : 6-(m:Int) = q (m+2) := by unfold q; omega
  simp only [zu,zt,Bool.or_self,Bool.false_eq_true,↓reduceIte,he] at ok
  exact dive_sound hm tr hc hw (by omega) hx bu bt ok

#print axioms descend
#print axioms dive_sound
#print axioms run_sound
end Speed
