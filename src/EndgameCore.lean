import Final
import Std.Data.HashMap

/- A checker for a single lifting step. The integers provided by the
   producer are only suggestions. Every rejection must be backed by an
   impossible row, every split checks both children, and an accepting
   leaf must have a singleton interval at every coordinate. -/
namespace Speed.EndTree
open Projection Nine Narrow

abbrev EndGoal (f : Projection.Table) : Prop :=
  ∃ r ∈ Nine.table, ∀ x < 512, f (bitlist 9 x) = ((edges r).count x : Int)

def setAt (v : Projection.Table) (j : Word) (z : Int) : Projection.Table :=
  fun w => if w = j then z else v w

def singletonBox (m : Nat) (a b : Projection.Table) : Bool :=
  (cube m).all fun i => decide (a i = b i)

def blocked (m : Nat) (g a b : Projection.Table) (j : Word) : Bool :=
  decide (maxRow (q (m+2)) a b j < lower (m+2) g j ∨
    Projection.upper (m+2) g j < minRow (q (m+2)) a b j)

/-- A 9-bit tag indexes a contradictory row (0..127), a coordinate to
    bisect (128..255), or a leaf (256..511). At a split, use the next 20
    bits to find the right subtree. The size is not trusted. -/
def node (m : Nat) (g : Projection.Table) (ok : Projection.Table → Nat → Bool) :
    Nat → Projection.Table → Projection.Table → Nat → Bool
  | 0, _, _, _ => false
  | fuel+1, a, b, code =>
    let tag := code % 512
    if tag < 128 then blocked m g a b (bitlist m tag)
    else if tag < 256 then
      let j := bitlist m (tag-128)
      let z := (a j + b j) / 2
      let size := (code >>> 9) % 1048576
      let data := code >>> 29
      node m g ok fuel a (setAt b j z) (data % (1 <<< size)) &&
      node m g ok fuel (setAt a j (z+1)) b (data >>> size)
    else singletonBox m a b && ok (build g a) (code >>> 9)

theorem node_sound {m fuel code : Nat} {g a b x : Projection.Table}
    {ok : Projection.Table → Nat → Bool}
    (hx : Feasible m g x) (box : Inside m a x b)
    (run : node m g ok fuel a b code = true) :
    ∃ t p, Agrees (m+2) t (build g x) ∧ ok t p = true := by
  induction fuel generalizing a b code with
  | zero => simp [node] at run
  | succ fuel ih =>
    rw [node] at run
    dsimp only at run
    split at run
    · let i := bitlist m (code%512)
      have hi : i.length = m := bitlist_size _ _
      have hr := row_range box (q (m+2)) i hi
      have hg := hx.2 i hi
      have hb : maxRow (q (m+2)) a b i < lower (m+2) g i ∨
          Projection.upper (m+2) g i < minRow (q (m+2)) a b i := of_decide_eq_true run
      omega
    · split at run
      · simp only [Bool.and_eq_true] at run
        have hb := run
        let j := bitlist m (code%512-128)
        let z := (a j + b j) / 2
        by_cases h : x j ≤ z
        · refine ih ?_ hb.1
          intro w hw
          have e := box w hw
          by_cases hwj : w = j
          · subst w
            exact ⟨e.1, by change x j ≤ setAt b j z j; simpa [setAt] using h⟩
          · change a w ≤ x w ∧ x w ≤ setAt b j z w
            simpa [setAt, hwj] using e
        · refine ih ?_ hb.2
          intro w hw
          have e := box w hw
          by_cases hwj : w = j
          · subst w
            have hz : z + 1 ≤ x j := by omega
            exact ⟨by change setAt a j (z+1) j ≤ x j; simpa [setAt] using hz, e.2⟩
          · change setAt a j (z+1) w ≤ x w ∧ x w ≤ b w
            simpa [setAt, hwj] using e
      · simp only [Bool.and_eq_true] at run
        obtain ⟨single, accept⟩ := run
        refine ⟨_, _, build_eq ?_, accept⟩
        intro i hi
        have he : a i = b i := of_decide_eq_true (List.all_eq_true.mp single i (in_cube.mpr hi))
        have := box i hi
        omega

def step (m : Nat) (ok : Projection.Table → Nat → Bool)
    (g : Projection.Table) (p : Nat) : Bool :=
  node m g ok 32 (fun _ => 0) (span g) p

theorem step_sound {m p : Nat} {f g : Projection.Table} {ok : Projection.Table → Nat → Bool}
    (hm : m+2 ≤ 9) (tr : Trace f) (hg : Agrees (m+1) g f)
    (run : step m ok g p = true) :
    ∃ t q', Agrees (m+2) t f ∧ ok t q' = true := by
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
  have hv := (lift_iff hm hp he).mp (tr.2.2.2.2.1 (m+2) hm)
  obtain ⟨t,q',ha,hb⟩ := node_sound hv hv.1 run
  exact ⟨t,q',fun i hi => (ha i hi).trans (build_choice he i hi),hb⟩

def byIndex (g : Projection.Table) (p : Nat) : Bool :=
  match Nine.table[p%1024]? with
  | none => false
  | some r =>
    let l := edges r
    (List.range 512).all fun x => decide (g (bitlist 9 x) = (l.count x : Int))

theorem byIndex_sound {g f : Projection.Table} {p : Nat} (hg : Agrees 9 g f)
    (run : byIndex g p = true) : EndGoal f := by
  unfold byIndex at run
  split at run
  · contradiction
  · rename_i r hr
    refine ⟨r,List.mem_of_getElem? hr,?_⟩
    intro x hx
    rw [← hg _ (bitlist_size _ _)]
    exact of_decide_eq_true (List.all_eq_true.mp run x (List.mem_range.mpr hx))

def ninth := step 7 byIndex
def eighth := step 6 ninth

theorem ninth_sound {g f : Projection.Table} {p : Nat} (tr : Trace f)
    (hg : Agrees 8 g f) (run : ninth g p = true) : EndGoal f := by
  obtain ⟨t,k,ht,ok⟩ := step_sound (m:=7) (by decide) tr hg run
  exact byIndex_sound ht ok

theorem eighth_sound {g f : Projection.Table} {p : Nat} (tr : Trace f)
    (hg : Agrees 7 g f) (run : eighth g p = true) : EndGoal f := by
  obtain ⟨t,k,ht,ok⟩ := step_sound (m:=6) (by decide) tr hg run
  exact ninth_sound tr ht ok

def digit (p i : Nat) : Int := ((p >>> (4*i)) % 16 : Nat)
def profileOf (p : Nat) : Projection.Table := fun w => digit p (number w)

def parseHints (s : String) : Array Nat :=
  ((s.splitOn "\n").filterMap fun line => line.trimAscii.copy.toNat?).toArray

def run8 (p : Nat) := eighth (profileOf p) (p >>> 512)
def run9 (p : Nat) := ninth (profileOf p) (p >>> 1024)

theorem profile_agrees {m p : Nat} {c : Array Int} {f : Projection.Table}
    (he : ∀ i : Nat, i < 2^m → c[i]?.getD 0 = f (bitlist m i))
    (hf : (List.range (2^m)).all (fun i => decide (digit p i = c[i]?.getD 0)) = true) :
    Agrees m (profileOf p) f := by
  intro w hw
  have hw' := number_lt w
  rw [hw] at hw'
  have e : digit p (number w) = c[number w]?.getD 0 :=
    of_decide_eq_true (List.all_eq_true.mp hf _ (List.mem_range.mpr hw'))
  exact e.trans ((he _ hw').trans (congrArg f (show bitlist m (number w) = w by
    rw [←hw]; exact bits_number w)))

-- The index may be arbitrary. A lookup is always followed by 2^m direct comparisons.
def positions (m : Nat) (rows : Array Nat) : Std.HashMap Nat Nat := Id.run do
  let mut map : Std.HashMap Nat Nat := {}
  let mask : Nat := (1 <<< (4*2^m)) - 1
  for h : i in [:rows.size] do
    map := map.insert (rows[i] &&& mask) i
  return map

def key (m : Nat) (c : Array Int) : Nat := Id.run do
  let mut p := 0
  for i in [:2^m] do
    p := (p <<< 4) + (c[2^m-1-i]?.getD 0).toNat
  return p

def contains (m : Nat) (rows : Array Nat) (index : Std.HashMap Nat Nat) (c : Array Int) : Bool :=
  match rows[index.getD (key m c) rows.size]? with
  | none => false
  | some p => (List.range (2^m)).all fun i => decide (digit p i = c[i]?.getD 0)

theorem contains_sound {m : Nat} {rows : Array Nat} {index : Std.HashMap Nat Nat}
    {c : Array Int} {f : Projection.Table} {test : Nat → Bool}
    (he : ∀ i : Nat, i < 2^m → c[i]?.getD 0 = f (bitlist m i))
    (all : rows.all test = true) (run : contains m rows index c = true) :
    ∃ p, Agrees m (profileOf p) f ∧ test p = true := by
  unfold contains at run
  split at run
  · contradiction
  · rename_i p hp
    refine ⟨p,profile_agrees he run,?_⟩
    obtain ⟨hi,rfl⟩ := Array.getElem?_eq_some_iff.mp hp
    exact Array.all_eq_true.mp all _ hi

#print axioms eighth_sound
#print axioms contains_sound
end Speed.EndTree
