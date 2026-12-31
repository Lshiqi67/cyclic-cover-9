import Final
import Perms

/-! Five-bit symmetry reduction for the final finite search. The two bits
of a symmetry request bit complementation and reversal, respectively.
All comparisons are non-strict; ties do not discard all representatives. -/
namespace Speed
open Projection
open Nine (bitlist number)

abbrev Sym := Bool × Bool

def act (g : Sym) (w : Word) : Word :=
  let u := if g.2 then w.reverse else w
  if g.1 then u.map Bool.not else u

def idx (g : Sym) (k x : Nat) := number (act g (bitlist k x))

def others : List Sym := [(true,false),(false,true),(true,true)]

theorem permutations_eq : permutations =
    others.map (fun g => (List.range 32).map (idx g 5)) := by decide +kernel

def Canonical (f : Projection.Table) : Prop :=
  ∀ c : Array Int, c.size = 32 →
    (∀ i : Nat, i < 32 → c[i]?.getD 0 = f (bitlist 5 i)) → canonical c = true

def CanonicalListed : Prop :=
  ∀ f, Nine.Trace f → Canonical f →
    ∃ r ∈ Nine.table, ∀ x < 512, f (bitlist 9 x) = ((Nine.edges r).count x : Int)


/-! Lexicographic order and the action on profiles. -/

theorem lexLE_iff (c : Array Int) (i : Nat) (js : List Nat) :
    lexLE c i js = true ↔
    (List.range' i js.length).map (fun j => c[j]?.getD 0) ≤
      js.map (fun j => c[j]?.getD 0) := by
  induction js generalizing i with
  | nil => simp [lexLE]
  | cons j js ih =>
    simp only [lexLE, List.length_cons,List.range'_succ,List.map_cons,List.cons_le_cons_iff]
    split
    · exact iff_of_true rfl (Or.inl (by assumption))
    · split
      · have hn : c[i]?.getD 0 ≠ c[j]?.getD 0 := by omega
        simp [hn,show ¬c[i]?.getD 0 < c[j]?.getD 0 by omega]
      · have he : c[i]?.getD 0 = c[j]?.getD 0 := by omega
        simpa [he] using ih (i+1)

def transProfile (g : Sym) (f : Projection.Table) : Projection.Table :=
  fun w => f (act g w)

def key (f : Projection.Table) : List Int :=
  (List.range 32).map fun i => f (bitlist 5 i)

@[simp] theorem act_len (g : Sym) (w : Word) : (act g w).length = w.length := by
  rcases g with ⟨a,b⟩
  cases a <;> cases b <;> simp [act]

theorem idx_bound (g : Sym) (k x : Nat) : idx g k x < 2^k := by
  simpa [idx] using Nine.number_lt (act g (bitlist k x))

theorem idx_bits (g : Sym) (k x : Nat) : bitlist k (idx g k x) = act g (bitlist k x) := by
  simpa [idx] using Nine.bits_number (act g (bitlist k x))

theorem act_act (g h : Sym) (w : Word) :
    act g (act h w) = act (g.1 ^^ h.1, g.2 ^^ h.2) w := by
  rcases g with ⟨a,b⟩
  rcases h with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [act, ← List.map_reverse, -List.map_map]

@[simp] theorem involutive (g : Sym) (w : Word) : act g (act g w) = w := by
  rw [act_act]
  simp [act]

theorem idx_idx (g : Sym) (k x : Nat) (hx : x < 2^k) :
    idx g k (idx g k x) = x := by
  unfold idx
  rw [show bitlist k (number (act g (bitlist k x))) = _ from idx_bits g k x,
    involutive, Nine.number_bits hx]

theorem comparisons {c : Array Int} {f : Projection.Table}
    (hc : ∀ i : Nat, i < 32 → c[i]?.getD 0 = f (bitlist 5 i)) (g : Sym) :
    lexLE c 0 ((List.range 32).map (idx g 5)) = true ↔
      key f ≤ key (transProfile g f) := by
  rw [lexLE_iff,List.length_map,List.length_range,←List.range_eq_range',List.map_map]
  have h₀ : (List.range 32).map (fun j => c[j]?.getD 0) = key f :=
    List.map_congr_left fun i hi => hc i (List.mem_range.mp hi)
  rw [h₀]
  have h₁ : (List.range 32).map ((fun j => c[j]?.getD 0) ∘ idx g 5) =
      key (transProfile g f) := by
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply,hc _ (idx_bound g 5 i),idx_bits,transProfile]
  rw [h₁]

theorem canonical_of_minimum {f : Projection.Table}
    (h : ∀ g, key f ≤ key (transProfile g f)) : Canonical f := by
  intro c _ hc
  apply List.all_eq_true.mpr
  intro js hjs
  rw [permutations_eq] at hjs
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp hjs
  exact (comparisons hc g).mpr (h g)

def bestOf (f : Projection.Table) (a b : Sym) : Sym :=
  if key (transProfile a f) ≤ key (transProfile b f) then a else b

theorem best_le (f : Projection.Table) (a b : Sym) :
    key (transProfile (bestOf f a b) f) ≤ key (transProfile a f) ∧
    key (transProfile (bestOf f a b) f) ≤ key (transProfile b f) := by
  unfold bestOf
  split
  · exact ⟨List.le_refl _,by assumption⟩
  · exact ⟨(List.le_total _ _).resolve_left (by assumption),List.le_refl _⟩

theorem canonical_exists (f : Projection.Table) : ∃ g, Canonical (transProfile g f) := by
  let g := bestOf f (false,false) (true,false)
  let h := bestOf f (false,true) (true,true)
  let z := bestOf f g h
  have hg := best_le f (false,false) (true,false)
  have hh := best_le f (false,true) (true,true)
  have hz := best_le f g h
  have least (x : Sym) : key (transProfile z f) ≤ key (transProfile x f) := by
    rcases x with ⟨a,b⟩
    cases a <;> cases b
    · exact List.le_trans hz.1 hg.1
    · exact List.le_trans hz.2 hh.1
    · exact List.le_trans hz.1 hg.2
    · exact List.le_trans hz.2 hh.2
  refine ⟨z, canonical_of_minimum ?_⟩
  intro y
  have he : transProfile y (transProfile z f) = transProfile (z.1 ^^ y.1,z.2 ^^ y.2) f := by
    funext w
    simp only [transProfile,act_act]
  rw [he]
  exact least _


/-! Reversal exchanges the two margins and maps a one-coordinate flip to
a one-coordinate flip. In particular it preserves every slack. -/

def reverseProfile (f : Projection.Table) : Projection.Table := fun w => f w.reverse

theorem reverse_balanced {f : Projection.Table} (h : Balanced f) :
    Balanced (reverseProfile f) := by
  intro k hk u hu
  have hm := h k hk u.reverse (by simpa using hu)
  simp only [Marg,reverseProfile,List.reverse_append,List.reverse_cons,
    List.reverse_nil,List.nil_append,List.cons_append]
  exact ⟨hm.2,hm.1⟩

theorem reverse_nn {f : Projection.Table} {k : Nat} (h : NN f k) :
    NN (reverseProfile f) k := fun w hw => h _ (by simpa using hw)

theorem reverse_adj (f : Projection.Table) (w : Word) :
    adj w (reverseProfile f) = adj w.reverse f := by
  induction w generalizing f with
  | nil => rfl
  | cons a w ih =>
    rw [adj,List.reverse_cons,adj_snoc]
    simp only [reverseProfile,List.reverse_cons]
    exact congrArg (_ + ·) (ih (fun v => f (v ++ [a])))

theorem reverse_slack (f : Projection.Table) :
    slack (reverseProfile f) = reverseProfile (slack f) := by
  funext w
  change slack (reverseProfile f) w = slack f w.reverse
  rw [slack,slack,reverse_adj,List.length_reverse]
  rfl

theorem reverse_covers {f : Projection.Table} (hn : NN f 9) (h : Projection.Covers f) :
    Projection.Covers (reverseProfile f) := by
  rw [covers_iff _ (reverse_nn hn),reverse_slack]
  exact reverse_nn ((covers_iff _ hn).mp h)

theorem transformed {f : Projection.Table} (g : Sym) (hb : Balanced f)
    (hn : NN f 9) (hc : Projection.Covers f) :
    Balanced (transProfile g f) ∧ NN (transProfile g f) 9 ∧
    Projection.Covers (transProfile g f) := by
  rcases g with ⟨a,b⟩
  cases a <;> cases b
  · exact ⟨hb,hn,hc⟩
  · exact ⟨reverse_balanced hb,reverse_nn hn,reverse_covers hn hc⟩
  · exact ⟨complement_balanced hb,complement_nn hn,complement_covers hc⟩
  · exact ⟨reverse_balanced (complement_balanced hb),reverse_nn (complement_nn hn),
      reverse_covers (complement_nn hn) (complement_covers hc)⟩

theorem trace_transformed {f : Projection.Table} (g : Sym) (tr : Nine.Trace f) :
    Nine.Trace (transProfile g f) := by
  have hg := tr.2.2.2.2.1 9 (by decide)
  obtain ⟨hb,hn,hc⟩ := transformed g tr.2.1 hg.1 ((covers_iff _ hg.1).mpr hg.2)
  have ht : transProfile g f [] = 70 := by
    rcases g with ⟨a,b⟩
    cases a <;> cases b <;> exact tr.1
  have hfirst := first_layer hb hn hc ht
  have hall := all_good hb hn hc
  refine ⟨ht,hb,hfirst.1,hfirst.2.1,hall,?_⟩
  intro m hm
  exact (lift_iff hm (hb m (by omega)) (hb (m+1) (by omega))).mp (hall _ hm)


/-! Transport a separating cut. Reversal reverses every directed edge;
the certificate only needs equality of the endpoint colours. -/

open Nine (src dst)

theorem src_bits (x : Nat) : (bitlist 9 x).tail = bitlist 8 (src x) := rfl

theorem dst_bits (x : Nat) : (bitlist 9 x).dropLast = bitlist 8 (dst x) := by
  obtain ⟨b,h⟩ := Nine.bits_extend 8 x
  rw [h,List.dropLast_concat,Nine.bits_dst _ _ (by decide)]

theorem tail_act (g : Sym) (w : Word) :
    (act g w).tail = act g (if g.2 then w.dropLast else w.tail) := by
  rcases g with ⟨a,b⟩
  cases a <;> cases b <;>
    simp only [act,Bool.false_eq_true,↓reduceIte,← List.map_tail,List.tail_reverse]

theorem drop_act (g : Sym) (w : Word) :
    (act g w).dropLast = act g (if g.2 then w.tail else w.dropLast) := by
  rcases g with ⟨a,b⟩
  cases a <;> cases b <;>
    simp only [act,Bool.false_eq_true,↓reduceIte,← List.map_dropLast,List.dropLast_reverse]

theorem src_idx (g : Sym) (x : Nat) :
    src (idx g 9 x) = idx g 8 (if g.2 then dst x else src x) := by
  have h : idx g 9 x < 512 := idx_bound _ _ _
  have hs : src (idx g 9 x) < 2^8 := by unfold src; omega
  rw [← Nine.number_bits hs,← src_bits,idx_bits,tail_act,src_bits,dst_bits]
  cases he : g.2 <;> rfl

theorem dst_idx (g : Sym) (x : Nat) :
    dst (idx g 9 x) = idx g 8 (if g.2 then src x else dst x) := by
  have hd : dst (idx g 9 x) < 2^8 := Nat.mod_lt _ (by decide)
  rw [← Nine.number_bits hd,← dst_bits,idx_bits,drop_act,src_bits,dst_bits]
  cases he : g.2 <;> rfl

theorem constants (g : Sym) :
    (idx g 9 0 = 0 ∨ idx g 9 0 = 511) ∧
    (idx g 9 511 = 0 ∨ idx g 9 511 = 511) := by
  rcases g with ⟨a,b⟩
  cases a <;> cases b <;> decide +kernel

theorem nonconstant (g : Sym) (x : Nat) (hx : x < 512) (ha : x ≠ 0) (hb : x ≠ 511) :
    idx g 9 x ≠ 0 ∧ idx g 9 x ≠ 511 := by
  have hi := idx_idx g 9 x hx
  have hk := constants g
  constructor <;> intro h <;> rw [h] at hi <;> omega

theorem colours {g : Sym} {l r : List Nat} {col : Nat → Nat}
    (hed : ∀ e ∈ r, col (src e) = col (dst e))
    (h : ∀ x ∈ l, idx g 9 x ∈ r) (x : Nat) (hx : x ∈ l) :
    col (idx g 8 (src x)) = col (idx g 8 (dst x)) ∧
    col (idx g 8 (src x)) = col (src (idx g 9 x)) := by
  have he := hed _ (h x hx)
  rw [src_idx,dst_idx] at he
  rw [src_idx]
  cases hrev : g.2
  · simp only [hrev,Bool.false_eq_true,↓reduceIte] at he ⊢
    exact ⟨he,trivial⟩
  · simp only [hrev,↓reduceIte] at he ⊢
    exact ⟨he.symm,he.symm⟩

theorem pullback {g : Sym} {l r : List Nat}
    (hl : ∀ x ∈ l, x < 512) (hr : ∀ y ∈ r, y < 512)
    (he : ∀ y < 512, y ∈ r ↔ idx g 9 y ∈ l)
    (hs : Nine.Separated r) : Nine.Separated l := by
  have hm (x : Nat) (hx : x ∈ l) : idx g 9 x ∈ r := by
    rw [he _ (idx_bound g 9 x),idx_idx g 9 x (hl x hx)]
    exact hx
  obtain ⟨col,hcol,a,ha,b,hb,a0,a1,b0,b1,hne⟩ := hs
  have hca := (he a (hr a ha)).mp ha
  have hcb := (he b (hr b hb)).mp hb
  have hpa := nonconstant g a (hr a ha) a0 a1
  have hpb := nonconstant g b (hr b hb) b0 b1
  refine ⟨fun v => col (idx g 8 v), (fun x hx => (colours hcol hm x hx).1),
    idx g 9 a,hca,idx g 9 b,hcb,hpa.1,hpa.2,hpb.1,hpb.2,?_⟩
  have ha' := (colours hcol hm _ hca).2
  have hb' := (colours hcol hm _ hcb).2
  rw [idx_idx g 9 a (hr a ha)] at ha'
  rw [idx_idx g 9 b (hr b hb)] at hb'
  exact fun h => hne (ha'.symm.trans (h.trans hb'))


theorem support_iff {g : Sym} {l r : List Nat} (hl : ∀ x ∈ l, x < 512)
    (h : ∀ x < 512, transProfile g (Nine.profile l) (bitlist 9 x) = (r.count x : Int))
    (y : Nat) (hy : y < 512) : y ∈ r ↔ idx g 9 y ∈ l := by
  have hh := h y hy
  rw [transProfile,← idx_bits,Nine.profile_count hl _ (idx_bound g 9 y)] at hh
  rw [←List.count_pos_iff,←List.count_pos_iff]
  omega

/-- It is sufficient to classify traces whose five-bit table is minimal
under reversal, complementation and their composition. The listed edges
need not be closed under any of these operations. -/
theorem all_separated (run : CanonicalListed) (l : List Nat) (hl : Nine.Admissible l) :
    Nine.Separated l := by
  obtain ⟨g,hc⟩ := canonical_exists (Nine.profile l)
  have ht := trace_transformed g (Nine.trace_of_admissible hl)
  obtain ⟨r,hr,eq⟩ := run _ ht hc
  exact pullback hl.2.1 (fun x hx => Nine.decode_lt _ _ x hx)
    (support_iff hl.2.1 eq) (Nine.checkedCut_sound (List.all_eq_true.mp Nine.table_ok r hr))

theorem optimal_if_canonical (run : CanonicalListed) :
    Nine.Covers 71 Nine.rosin ∧ ∀ n s, Nine.Covers n s → 71 ≤ n :=
  ⟨Nine.upper, Nine.lower_of_all_separated (all_separated run)⟩

#print axioms permutations_eq
#print axioms lexLE_iff
#print axioms canonical_exists
#print axioms trace_transformed
#print axioms pullback
#print axioms all_separated
#print axioms optimal_if_canonical
end Speed

