import Final
import EndgameCore

/- The untrusted text supplies candidates and search hints, not the result.
   The endpoint theorem does not assume that the file contains every
   seven-bit projection. A successful listed7 test is a hypothesis.
   native_decide below adds the Lean evaluation backend to the trusted base.
   Compile with 'lean -o Endgame.olean ./Endgame.lean' for include_str. -/
namespace Speed
open Projection Nine Speed.EndTree

def sevens : Array Nat := parseHints (include_str "hints8.txt")
def sevenIndex := positions 7 sevens
def listed7 (c : Array Int) : Bool := contains 7 sevens sevenIndex c

theorem checkedSevens : sevens.size = 9944 ∧ sevens.all run8 = true := by
  native_decide

theorem finish7 {f : Projection.Table} {c : Array Int} (tr : Nine.Trace f)
    (he : ∀ i : Nat, i < 128 → c[i]?.getD 0 = f (Nine.bitlist 7 i))
    (h : Speed.listed7 c = true) :
    ∃ r ∈ Nine.table, ∀ x < 512, f (Nine.bitlist 9 x) = ((Nine.edges r).count x : Int) := by
  obtain ⟨p,hg,ok⟩ := contains_sound (m:=7) he checkedSevens.2 h
  exact eighth_sound tr hg ok

#check finish7
#print axioms finish7
end Speed
