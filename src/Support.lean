import Masks
import Final

/-!
The support masks cannot reject a balanced covering trace.
1. Increasing any set of supported words only increases candidate and coverage bits.
2. Every positive nine-bit word has all its contiguous subwords supported.
3. Check each of 512 individual words and its ball, by kernel reduction, then
   use monotonicity. No external evaluator or native_decide is used.
-/

namespace Speed
namespace MaskProof


/-- Inclusion between sets of bits, with no assumption about how the masks
    are represented at run time. -/
def Sub (x y : UInt64) : Prop :=
  ∀ i, x.toNat.testBit i = true → y.toNat.testBit i = true

theorem Sub.refl (x : UInt64) : Sub x x := fun _ h => h

theorem Sub.or {a b c d : UInt64} (p : Sub a b) (q : Sub c d) :
    Sub (a ||| c) (b ||| d) := by
  intro i
  simp only [UInt64.toNat_or, Nat.testBit_or, Bool.or_eq_true]
  exact Or.imp (p i) (q i)

theorem Sub.and {a b c d : UInt64} (p : Sub a b) (q : Sub c d) :
    Sub (a &&& c) (b &&& d) := by
  intro i
  simp only [UInt64.toNat_and, Nat.testBit_and, Bool.and_eq_true]
  exact And.imp (p i) (q i)

theorem Sub.left {a b : UInt64} (p : Sub a b) (d : UInt64) :
    Sub (a <<< d) (b <<< d) := by
  intro i
  simp only [UInt64.toNat_shiftLeft, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Bool.and_eq_true]
  exact And.imp_right (And.imp_right (p _))

theorem Sub.right {a b : UInt64} (p : Sub a b) (d : UInt64) :
    Sub (a >>> d) (b >>> d) := by
  intro i
  simp only [UInt64.toNat_shiftRight, Nat.testBit_shiftRight]
  exact p _

theorem Sub.pair {a b c d : UInt64} (p : Sub a b) (q : Sub c d) (r : UInt64) :
    Sub (Speed.pair a c r) (Speed.pair b d r) := p.or (q.left _)

theorem Sub.scatter {a b : UInt64} (p : Sub a b) (r m : UInt64) :
    Sub (Speed.scatter a r m) (Speed.scatter b r m) := (p.or (p.left _)).and (.refl _)

theorem Sub.flip {a b : UInt64} (p : Sub a b) (r m : UInt64) :
    Sub (flipDim a r m) (flipDim b r m) :=
  ((p.and (.refl _)).left _).or ((p.right _).and (.refl _))

theorem Sub.dilate {a b : UInt64} (p : Sub a b) :
    Sub (Speed.dilate a) (Speed.dilate b) := by
  exact ((((((p.or (p.flip _ _)).or (p.flip _ _)).or (p.flip _ _)).or (p.flip _ _)).or (p.flip _ _)).or (p.flip _ _))

theorem Sub.doubled {a b : UInt64} (p : Sub a b) (r : UInt64) :
    Sub (Speed.pair a a r) (Speed.pair b b r) := p.pair p r

theorem Sub.spread2 {a b : UInt64} (p : Sub a b) :
    Sub (Speed.spread2 a) (Speed.spread2 b) := by
  exact (((((((p.and (Sub.refl _)).scatter _ _).scatter _ _).scatter _ _).scatter _ _).scatter _ _).doubled _)

theorem Sub.spread4 {a b : UInt64} (p : Sub a b) :
    Sub (Speed.spread4 a) (Speed.spread4 b) := by
  exact (((((((p.and (Sub.refl _)).scatter _ _).scatter _ _).scatter _ _).scatter _ _).doubled _).doubled _)

theorem Sub.spread8 {a b : UInt64} (p : Sub a b) :
    Sub (Speed.spread8 a) (Speed.spread8 b) := by
  exact (((((((p.and (Sub.refl _)).scatter _ _).scatter _ _).scatter _ _).doubled _).doubled _).doubled _)

theorem pack1_mono {f g : Nat → UInt64} (p : ∀ j, Sub (f j) (g j)) (i : Nat) :
    Sub (pack1 f i) (pack1 g i) :=
  Sub.pair (p i) (p (i+1)) _

theorem pack2_mono {f g : Nat → UInt64} (p : ∀ j, Sub (f j) (g j)) (i : Nat) :
    Sub (pack2 f i) (pack2 g i) :=
  Sub.pair (pack1_mono p i) (pack1_mono p (i+2)) _

theorem pack3_mono {f g : Nat → UInt64} (p : ∀ j, Sub (f j) (g j)) (i : Nat) :
    Sub (pack3 f i) (pack3 g i) :=
  Sub.pair (pack2_mono p i) (pack2_mono p (i+4)) _

theorem pack4_mono {f g : Nat → UInt64} (p : ∀ j, Sub (f j) (g j)) (i : Nat) :
    Sub (pack4 f i) (pack4 g i) :=
  Sub.pair (pack3_mono p i) (pack3_mono p (i+8)) _

theorem pack5_mono {f g : Nat → UInt64} (p : ∀ j, Sub (f j) (g j)) (i : Nat) :
    Sub (pack5 f i) (pack5 g i) :=
  Sub.pair (pack4_mono p i) (pack4_mono p (i+16)) _

theorem pack6_mono {f g : Nat → UInt64} (p : ∀ j, Sub (f j) (g j)) (i : Nat) :
    Sub (pack6 f i) (pack6 g i) :=
  Sub.pair (pack5_mono p i) (pack5_mono p (i+32)) _

structure Included (a b : Blocks) : Prop where
  x0 : Sub a.x0 b.x0
  x1 : Sub a.x1 b.x1
  x2 : Sub a.x2 b.x2
  x3 : Sub a.x3 b.x3
  x4 : Sub a.x4 b.x4
  x5 : Sub a.x5 b.x5
  x6 : Sub a.x6 b.x6
  x7 : Sub a.x7 b.x7

theorem candidate6_mono {f g : Nat → UInt64} (p : ∀ j, Sub (f j) (g j)) :
    Included (candidates6 f) (candidates6 g) := by
  have p00 := pack6_mono p 0
  have p10 := (p00.right 0).spread2
  have p11 := (p00.right 32).spread2
  have p20 := (p00.right 0).spread4
  have p21 := (p00.right 16).spread4
  have p22 := (p00.right 32).spread4
  have p23 := (p00.right 48).spread4
  have p30 := (p00.right 0).spread8
  have p31 := (p00.right 8).spread8
  have p32 := (p00.right 16).spread8
  have p33 := (p00.right 24).spread8
  have p34 := (p00.right 32).spread8
  have p35 := (p00.right 40).spread8
  have p36 := (p00.right 48).spread8
  have p37 := (p00.right 56).spread8
  exact ⟨(((p00.and p10).and p20).and p30),
         (((p00.and p11).and p21).and p31),
         (((p00.and p10).and p22).and p32),
         (((p00.and p11).and p23).and p33),
         (((p00.and p10).and p20).and p34),
         (((p00.and p11).and p21).and p35),
         (((p00.and p10).and p22).and p36),
         (((p00.and p11).and p23).and p37)⟩


theorem candidate7_mono {f g : Nat → UInt64} (p : ∀ j, Sub (f j) (g j)) :
    Included (candidates7 f) (candidates7 g) := by
  have p00 := pack6_mono p 0
  have p01 := pack6_mono p 64
  have p10 := (p00.right 0).spread2
  have p11 := (p00.right 32).spread2
  have p12 := (p01.right 0).spread2
  have p13 := (p01.right 32).spread2
  have p20 := (p00.right 0).spread4
  have p21 := (p00.right 16).spread4
  have p22 := (p00.right 32).spread4
  have p23 := (p00.right 48).spread4
  have p24 := (p01.right 0).spread4
  have p25 := (p01.right 16).spread4
  have p26 := (p01.right 32).spread4
  have p27 := (p01.right 48).spread4
  exact ⟨((p00.and p10).and p20),
         ((p01.and p11).and p21),
         ((p00.and p12).and p22),
         ((p01.and p13).and p23),
         ((p00.and p10).and p24),
         ((p01.and p11).and p25),
         ((p00.and p12).and p26),
         ((p01.and p13).and p27)⟩

theorem fill_mono {a b : Blocks} (p : Included a b) :
    Included (fill a) (fill b) :=
  ⟨(((p.x0.dilate.or p.x1).or p.x2).or p.x4),
   (((p.x1.dilate.or p.x0).or p.x3).or p.x5),
   (((p.x2.dilate.or p.x3).or p.x0).or p.x6),
   (((p.x3.dilate.or p.x2).or p.x1).or p.x7),
   (((p.x4.dilate.or p.x5).or p.x6).or p.x0),
   (((p.x5.dilate.or p.x4).or p.x7).or p.x1),
   (((p.x6.dilate.or p.x7).or p.x4).or p.x2),
   (((p.x7.dilate.or p.x6).or p.x5).or p.x3)⟩


open Nine

/- A positive table entry survives dropping either endpoint. -/
private theorem trim {f : Projection.Table} (tr : Trace f)
    {x k : Nat} (hk : k < 9) (p : 0 < f (bitlist (k+1) x)) :
    0 < f (bitlist k x) ∧ 0 < f (bitlist k (x/2)) := by
  have nn := (tr.2.2.2.2.1 _ hk).1
  constructor
  · have h := (tr.2.1 k hk _ (bitlist_size k x)).1
    have r := nn (bitlist k x ++ [true]) (by simp)
    have s := nn (bitlist k x ++ [false]) (by simp)
    obtain ⟨b,hh⟩ := bits_extend k x
    rw [hh] at p
    cases b <;> omega
  · have h := (tr.2.1 k hk _ (bitlist_size k (x/2))).2
    have r := nn (true :: bitlist k (x/2)) (by simp)
    have s := nn (false :: bitlist k (x/2)) (by simp)
    rw [bitlist] at p
    cases hb : decide (x%2=1) <;> rw [hb] at p <;> omega

private theorem clip {f : Projection.Table} (tr : Trace f)
    {e : Nat} (p : 0 < f (bitlist 9 e)) (d : Nat) (hd : d ≤ 9)
    (j : Nat) (hj : j ≤ d) :
    0 < f (bitlist (9-d) (e / 2^j)) := by
  induction d generalizing j with
  | zero =>
    have : j = 0 := by omega
    simpa [this] using p
  | succ d ih =>
    let k := 9-(d+1)
    have hk : k < 9 := by unfold k; omega
    have he : 9-d = k+1 := by unfold k; omega
    cases j with
    | zero =>
      have h := ih (by omega) 0 (by omega)
      rw [he] at h
      exact (trim tr hk h).1
    | succ j =>
      have h := ih (by omega) j (by omega)
      rw [he] at h
      have r := (trim tr hk h).2
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ] at r
      exact r

def single (k e i : Nat) : UInt64 :=
  if (List.range (10-k)).any (fun j => (e / 2^j) % 2^k == i) then 1 else 0

private theorem single_sub {f : Projection.Table} (tr : Trace f)
    {c : Array Int} {k : Nat} (hk : k ≤ 9)
    (eq : ∀ i : Nat, i < 2^k → c[i]?.getD 0 = f (bitlist k i))
    {e : Nat} (p : 0 < f (bitlist 9 e)) :
    ∀ i, Sub (single k e i) (active c i) := by
  intro i
  unfold single
  split
  next h =>
    obtain ⟨j, hj, hj'⟩ := List.any_eq_true.mp h
    simp only [beq_iff_eq] at hj'
    subst i
    have hj0 := List.mem_range.mp hj
    have q := clip tr p (9-k) (by omega) j (by omega)
    rw [show 9-(9-k) = k by omega] at q
    unfold active
    rw [eq _ (Nat.mod_lt _ (Nat.pow_pos (by decide))), bits_mod]
    simp only [beq_iff_eq, ite_eq_right (by omega : f (bitlist k (e / 2^j)) ≠ 0)]
    exact .refl _
  next =>
    intro i hi
    simp at hi

private theorem hit {f : Projection.Table} (tr : Trace f) (t : Nat) (_ : t < 512) :
    ∃ e, e < 512 ∧ 0 < f (bitlist 9 e) ∧ Nine.ham 9 t e ≤ 1 := by
  have g := tr.2.2.2.2.1 9 (by decide)
  have cv := (Projection.covers_iff f g.1).mpr g.2
  obtain ⟨v,hv,hd,hp⟩ := cv (bitlist 9 t) (bitlist_size _ _)
  have hb : bitlist 9 (number v) = v := hv ▸ bits_number v
  have he := number_lt v
  rw [hv] at he
  refine ⟨number v,he,?_,?_⟩
  · rwa [hb]
  · rwa [← bits_distance, hb]


def _root_.Speed.Blocks.part (a : Blocks) (n : Nat) : UInt64 :=
  match n with
  | 0 => a.x0
  | 1 => a.x1
  | 2 => a.x2
  | 3 => a.x3
  | 4 => a.x4
  | 5 => a.x5
  | 6 => a.x6
  | _ => a.x7

def _root_.Speed.Blocks.has (a : Blocks) (t : Nat) : Bool :=
  (a.part (t/64)).toNat.testBit (t%64)

theorem Included.part {a b : Blocks} (h : Included a b) (n : Nat) :
    Sub (a.part n) (b.part n) := by
  match n with
  | 0 => exact h.x0
  | 1 => exact h.x1
  | 2 => exact h.x2
  | 3 => exact h.x3
  | 4 => exact h.x4
  | 5 => exact h.x5
  | 6 => exact h.x6
  | _+7 => exact h.x7

theorem Included.has {a b : Blocks} (h : Included a b) (t : Nat) :
    a.has t = true → b.has t = true := h.part _ _

private theorem saturated {x : UInt64} (p : ∀ i, i < 64 → x.toNat.testBit i = true) :
    x = 0xffffffffffffffff := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have a : x.toBitVec.getLsbD i = true := p i hi
  have b : ∀ j : Fin 64, (0xffffffffffffffff : UInt64).toBitVec.getLsbD j.val = true := by decide +kernel
  exact a.trans (b ⟨i,hi⟩).symm

theorem full_of_has {a : Blocks} (h : ∀ t : Nat, t < 512 → a.has t = true) :
    full a = true := by
  have hs (n : Nat) (hn : n < 8) : a.part n = 0xffffffffffffffff := by
    apply saturated
    intro i hi
    have r := h (i+64*n) (by omega)
    unfold Blocks.has at r
    rwa [show (i+64*n)/64=n by omega,show (i+64*n)%64=i by omega] at r
  simp only [full, Bool.and_eq_true, beq_iff_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨hs 0 (by decide), hs 1 (by decide)⟩, hs 2 (by decide)⟩,
              hs 3 (by decide)⟩, hs 4 (by decide)⟩, hs 5 (by decide)⟩,
              hs 6 (by decide)⟩, hs 7 (by decide)⟩

open Nine

/-- All one-position changes followed by the centre, in recursive bit order. -/
def ball : Nat → Nat → List Nat
  | 0, e => [e]
  | k+1, e =>
    (2*(e/2) + (1-e%2)) :: (ball k (e/2)).map (fun x => 2*x+e%2)

theorem in_ball {t e k : Nat} (ht : t < 2^k) (he : e < 2^k)
    (hd : Nine.ham k t e ≤ 1) : t ∈ ball k e := by
  induction k generalizing t e with
  | zero =>
    simp only [Nat.pow_zero] at ht he
    simp only [ball, List.mem_singleton]
    omega
  | succ k ih =>
    rw [Nat.pow_succ] at ht he
    rw [ball, List.mem_cons, List.mem_map]
    rw [Nine.ham] at hd
    by_cases eq : t%2 = e%2
    · right
      refine ⟨t/2, ih (by omega) (by omega) (by omega), by omega⟩
    · left
      have hz : Nine.ham k (t/2) (e/2) = 0 := by rw [ite_eq_right eq] at hd; omega
      rw [← bits_distance, Projection.ham_zero] at hz
      have h := congrArg number hz
      rw [number_bits (by omega), number_bits (by omega)] at h
      omega


def point (e : Nat) : Blocks :=
  let w : Nat → UInt64 := fun j =>
    if e/64 = j then 1 <<< (UInt64.ofNat (e%64)) else 0
  ⟨w 0,w 1,w 2,w 3,w 4,w 5,w 6,w 7⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem point_ball : ∀ e : Fin 512, (ball 9 e.val).all (fill (point e.val)).has = true := by
  decide +kernel


private theorem onebit {n : Nat} (p : Nat.testBit 1 n = true) : n = 0 := by
  by_cases h : n = 0
  · exact h
  have z := Nat.testBit_lt_two_pow (x:=1) (i:=n) (Nat.one_lt_two_pow h)
  rw [z] at p
  contradiction

theorem point_sub {e : Nat} {c : Blocks} (p : c.has e = true) : Included (point e) c := by
  have sub (j : Nat) :
      Sub (if e/64 = j then 1 <<< (UInt64.ofNat (e%64)) else 0) (c.part j) := by
    intro i h
    split at h
    next hj =>
      subst j
      rw [UInt64.toNat_shiftLeft, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
          UInt64.toNat_one] at h
      have q : (UInt64.ofNat (e%64)).toNat % 64 = e%64 := by
        change ((e%64) % 2^64)%64 = e%64
        omega
      rw [q] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have ho := onebit h.2.2
      rw [show i=e%64 by omega]
      exact p
    next => simp at h
  exact ⟨sub 0, sub 1, sub 2, sub 3, sub 4, sub 5, sub 6, sub 7⟩

theorem fill_of_center {t e : Nat} {c : Blocks}
    (ht : t < 512) (he : e < 512) (hd : Nine.ham 9 t e ≤ 1) (p : c.has e = true) :
    (fill c).has t = true := by
  have hb : t ∈ ball 9 e := in_ball (k:=9) ht he hd
  have hb' : (fill (point e)).has t = true :=
    List.all_eq_true.mp (point_ball ⟨e,he⟩) t hb
  exact (fill_mono (point_sub p)).has t hb'


/- Check only the 512 singleton sources, independently of all enumeration data. -/
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
theorem seed6 : ∀ e : Fin 512, (candidates6 (single 6 e.val)).has e.val = true := by decide +kernel
theorem seed7 : ∀ e : Fin 512, (candidates7 (single 7 e.val)).has e.val = true := by decide +kernel

end MaskProof
open MaskProof

theorem support6_pass {f : Projection.Table} (tr : Nine.Trace f)
    {c : Array Int}
    (eq : ∀ i : Nat, i < 64 → c[i]?.getD 0 = f (Nine.bitlist 6 i)) :
    support6 c = true := by
  refine full_of_has (a:=fill (candidates6 (active c))) ?_
  intro t ht
  obtain ⟨e,he,p,hd⟩ := hit tr t ht
  refine fill_of_center (c:=candidates6 (active c)) ht he hd ?_
  have inc := candidate6_mono (single_sub tr (k:=6) (by decide) eq p)
  exact inc.has e (seed6 ⟨e,he⟩)

theorem support7_pass {f : Projection.Table} (tr : Nine.Trace f)
    {c : Array Int}
    (eq : ∀ i : Nat, i < 128 → c[i]?.getD 0 = f (Nine.bitlist 7 i)) :
    support7 c = true := by
  refine full_of_has (a:=fill (candidates7 (active c))) ?_
  intro t ht
  obtain ⟨e,he,p,hd⟩ := hit tr t ht
  refine fill_of_center (c:=candidates7 (active c)) ht he hd ?_
  have inc := candidate7_mono (single_sub tr (k:=7) (by decide) eq p)
  exact inc.has e (seed7 ⟨e,he⟩)

#print axioms support6_pass
#print axioms support7_pass
end Speed
