import Assembly
import InitialTrace
import VisitReturn
import ReturnStep
import Closure

/- The earlier slow specification is also true. We do not run it by
   reducing the old implementation. Instead prove both directions between
   the old Boolean and the mathematical containment statement. -/
namespace Return
open Projection
open Nine (Agrees)

theorem complete_walk (hall : Nine.AllTracesListed) {d m : Nat}
    (depth : m+1+d = 9) {f g : Table} (hp : Partial (m+1) f)
    (hg : Agrees (m+1) g f) : Nine.walk Nine.listed d m g = true := by
  induction d generalizing m f g with
  | zero =>
    have e : m+1 = 9 := by omega
    rw [e] at hp hg
    exact listed_of_all hall hp hg
  | succ d ih =>
    rw [Nine.walk]
    apply visit_complete _ (width_ok hp hg)
    intro v hv
    obtain ⟨t,ht,he⟩ := extend (by omega) hp hg hv
    exact ih (m:=m+1) (by omega) ht he

theorem six_lifts_iff : Nine.checkSixLifts = true ↔ Nine.AllTracesListed := by
  constructor
  · intro run f tr
    obtain ⟨p,hp,hg⟩ := Nine.start_three tr
    exact Nine.walk_sound tr (d:=6) (m:=2) (by decide) hg (List.all_eq_true.mp run p hp)
  · intro hall
    apply List.all_eq_true.mpr
    intro p hp
    obtain ⟨f,hf,hg⟩ := initial p hp
    exact complete_walk hall (d:=6) (m:=2) (by decide) hf hg

theorem restore (h : Speed.middle Speed.listed7 Speed.inputs4 = true) :
    Nine.checkSixLifts = true :=
  six_lifts_iff.mpr (Speed.all_listed_of_canonical (Speed.canonical_listed h))

#print axioms complete_walk
#print axioms six_lifts_iff
#print axioms restore
end Return
