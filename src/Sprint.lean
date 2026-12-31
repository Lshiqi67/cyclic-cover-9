import Std
namespace Speed
abbrev A := Array Int
@[inline] def atI (a : A) (i : Nat) : Int :=
  if h : i < a.size then a[i] else 0

@[inline] def sumAdj (m : Nat) (c : A) (i : Nat) : Int :=
  atI c (i ^^^ 1) + (atI c (i ^^^ 2) + (atI c (i ^^^ 4) +
    ((if m > 3 then atI c (i ^^^ 8) else 0) +
    ((if m > 4 then atI c (i ^^^ 16) else 0) + (if m > 5 then atI c (i ^^^ 32) else 0)))))

@[inline] def setA (a : A) (i : Nat) (v : Int) : A :=
  if h : i < a.size then a.set i v else a
@[inline] def subAt (a : A) (i : Nat) (v : Int) := setA a i (atI a i - v)
@[inline] def charge (m : Nat) (d : Int) (a : A) (i : Nat) (v : Int) : A :=
  if v = 0 then a else
  let a := subAt a i (d*v)
  let a := subAt a (i ^^^ 1) v
  let a := subAt a (i ^^^ 2) v
  let a := subAt a (i ^^^ 4) v
  let a := if m > 3 then subAt a (i ^^^ 8) v else a
  if m > 4 then subAt a (i ^^^ 16) v else a

@[inline] def capAt (m : Nat) (d : Int) (a : A) (i : Nat) : Int :=
  let b := if m > 3 then atI a (i ^^^ 8) else atI a (i ^^^ 1)
  let c := if m > 4 then atI a (i ^^^ 16) else atI a (i ^^^ 1)
  min ((atI a i)/d) (min (min (atI a (i ^^^ 1)) (atI a (i ^^^ 2))) (min (atI a (i ^^^ 4)) (min b c)))

@[specialize] def interval (f : Int → Bool) (v : Int) : Nat → Bool
  | 0 => true
  | n+1 => f v && interval f (v+1) n

@[inline] def tab (n : Nat) (f : Nat → Int) : A := Array.ofFn (fun i : Fin n => f i.val)

@[inline] def expand (n : Nat) (c x : A) : A := tab (4*n) fun j =>
  let i := (j/2)%n
  let z := atI x i
  let b := atI c i - z
  if j < 2*n then (if j%2 = 0 then z else b)
  else (if j%2 = 0 then atI c (2*i) - z else atI c (2*i+1) - b)

@[specialize] def dive (acc : A → Bool) (m n : Nat) (d : Int) (c w : A) :
    Nat → A → A → A → Bool
  | 0, x, _, _ => acc (expand n c x)
  | i+1, x, u, t =>
    let r := atI w i
    if r = 0 then dive acc m n d c w i x u t else
    let hi := min r (capAt m d u i)
    let lo := max 0 (r - capAt m d t i)
    if hi < lo then true else
    if hi = lo then
      dive acc m n d c w i (setA x i (atI x i + lo)) (charge m d u i lo) (charge m d t i (r-lo))
    else
      interval (fun z => dive acc m n d c w i (setA x i (atI x i + z)) (charge m d u i z) (charge m d t i (r-z))) lo (hi-lo+1).toNat


@[inline] def slackArray (m : Nat) (c : A) : A :=
  tab (2*2^m) (fun i => ((6-(m:Int))+3)*atI c i + sumAdj (m+1) c i - 2*2^(7-m))

@[inline] def lowArray (m : Nat) (c : A) : A :=
  tab (2^m) fun i => max 0 (atI c (2*i) - atI c (2^m+i))

@[inline] def highArray (m : Nat) (c : A) : A :=
  tab (2^m) fun i => min (atI c (2*i)) (atI c i)

@[inline] def widthArray (m : Nat) (l h : A) : A :=
  tab (2^m) fun i => atI h i - atI l i

@[inline] def upArray (m : Nat) (c s l : A) : A :=
  tab (2^m) fun i =>
    min (atI s (2*i)) (atI s i) -
      (atI c i + atI c (2*i) - 2^(7-m) + (6-(m:Int))*atI l i + sumAdj m l i)

@[inline] def downArray (m : Nat) (c s h : A) : A :=
  tab (2^m) fun i =>
    (atI c i + atI c (2*i) - 2^(7-m) + (6-(m:Int))*atI h i + sumAdj m h i) -
      max 0 (atI s (2*i) - atI s (2^m+i))

@[inline] def run (m : Nat) (c : A) (acc : A → Bool) : Bool :=
  let n := 2^m
  let d := 6-(m:Int)
  let s := slackArray m c
  let l := lowArray m c
  let h := highArray m c
  let w := widthArray m l h
  let u := upArray m c s l
  let t := downArray m c s h
  if u.any (fun z => decide (z < 0)) || t.any (fun z => decide (z < 0)) then true
  else dive acc m n d c w n l u t

end Speed
