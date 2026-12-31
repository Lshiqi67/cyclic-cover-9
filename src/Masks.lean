import Std

/- A support filter. The 512 possible centres are grouped by the three high
   bits. Each UInt64 is a set of possible low six bits. -/
namespace Speed

@[inline] def active (c : Array Int) (i : Nat) : UInt64 :=
  if c[i]?.getD 0 == 0 then 0 else 1

@[inline] def pair (x y r : UInt64) : UInt64 := x ||| (y <<< r)

@[inline] def pack1 (f : Nat → UInt64) (i : Nat) : UInt64 :=
  pair (f i) (f (i+1)) 1

@[inline] def pack2 (f : Nat → UInt64) (i : Nat) : UInt64 :=
  pair (pack1 f i) (pack1 f (i+2)) 2

@[inline] def pack3 (f : Nat → UInt64) (i : Nat) : UInt64 :=
  pair (pack2 f i) (pack2 f (i+4)) 4

@[inline] def pack4 (f : Nat → UInt64) (i : Nat) : UInt64 :=
  pair (pack3 f i) (pack3 f (i+8)) 8

@[inline] def pack5 (f : Nat → UInt64) (i : Nat) : UInt64 :=
  pair (pack4 f i) (pack4 f (i+16)) 16

@[inline] def pack6 (f : Nat → UInt64) (i : Nat) : UInt64 :=
  pair (pack5 f i) (pack5 f (i+32)) 32

@[inline] def scatter (x d m : UInt64) : UInt64 := (x ||| (x <<< d)) &&& m
@[inline] def flipDim (x d m : UInt64) : UInt64 :=
  ((x &&& m) <<< d) ||| ((x >>> d) &&& m)

@[inline] def spread2 (input : UInt64) : UInt64 :=
  let x := input &&& 0xffffffff
  let x := scatter x 16 0x0000ffff0000ffff
  let x := scatter x 8 0x00ff00ff00ff00ff
  let x := scatter x 4 0x0f0f0f0f0f0f0f0f
  let x := scatter x 2 0x3333333333333333
  let x := scatter x 1 0x5555555555555555
  let x := pair x x 1
  x

@[inline] def spread4 (input : UInt64) : UInt64 :=
  let x := input &&& 0xffff
  let x := scatter x 24 0x000000ff000000ff
  let x := scatter x 12 0x000f000f000f000f
  let x := scatter x 6 0x0303030303030303
  let x := scatter x 3 0x1111111111111111
  let x := pair x x 1
  let x := pair x x 2
  x

@[inline] def spread8 (input : UInt64) : UInt64 :=
  let x := input &&& 0xff
  let x := scatter x 28 0x0000000f0000000f
  let x := scatter x 14 0x0003000300030003
  let x := scatter x 7 0x0101010101010101
  let x := pair x x 1
  let x := pair x x 2
  let x := pair x x 4
  x

@[inline] def dilate (x : UInt64) : UInt64 :=
  x |||
  flipDim x 1 0x5555555555555555 |||
  flipDim x 2 0x3333333333333333 |||
  flipDim x 4 0x0f0f0f0f0f0f0f0f |||
  flipDim x 8 0x00ff00ff00ff00ff |||
  flipDim x 16 0x0000ffff0000ffff |||
  flipDim x 32 0x00000000ffffffff

structure Blocks where
  x0 : UInt64
  x1 : UInt64
  x2 : UInt64
  x3 : UInt64
  x4 : UInt64
  x5 : UInt64
  x6 : UInt64
  x7 : UInt64

@[inline] def candidates6 (f : Nat → UInt64) : Blocks :=
  let a00 := pack6 f 0
  let a10 := spread2 (a00 >>> 0)
  let a11 := spread2 (a00 >>> 32)
  let a20 := spread4 (a00 >>> 0)
  let a21 := spread4 (a00 >>> 16)
  let a22 := spread4 (a00 >>> 32)
  let a23 := spread4 (a00 >>> 48)
  let a30 := spread8 (a00 >>> 0)
  let a31 := spread8 (a00 >>> 8)
  let a32 := spread8 (a00 >>> 16)
  let a33 := spread8 (a00 >>> 24)
  let a34 := spread8 (a00 >>> 32)
  let a35 := spread8 (a00 >>> 40)
  let a36 := spread8 (a00 >>> 48)
  let a37 := spread8 (a00 >>> 56)
  ⟨a00 &&& a10 &&& a20 &&& a30,
   a00 &&& a11 &&& a21 &&& a31,
   a00 &&& a10 &&& a22 &&& a32,
   a00 &&& a11 &&& a23 &&& a33,
   a00 &&& a10 &&& a20 &&& a34,
   a00 &&& a11 &&& a21 &&& a35,
   a00 &&& a10 &&& a22 &&& a36,
   a00 &&& a11 &&& a23 &&& a37⟩

@[inline] def candidates7 (f : Nat → UInt64) : Blocks :=
  let a00 := pack6 f 0
  let a01 := pack6 f 64
  let a10 := spread2 (a00 >>> 0)
  let a11 := spread2 (a00 >>> 32)
  let a12 := spread2 (a01 >>> 0)
  let a13 := spread2 (a01 >>> 32)
  let a20 := spread4 (a00 >>> 0)
  let a21 := spread4 (a00 >>> 16)
  let a22 := spread4 (a00 >>> 32)
  let a23 := spread4 (a00 >>> 48)
  let a24 := spread4 (a01 >>> 0)
  let a25 := spread4 (a01 >>> 16)
  let a26 := spread4 (a01 >>> 32)
  let a27 := spread4 (a01 >>> 48)
  ⟨a00 &&& a10 &&& a20,
   a01 &&& a11 &&& a21,
   a00 &&& a12 &&& a22,
   a01 &&& a13 &&& a23,
   a00 &&& a10 &&& a24,
   a01 &&& a11 &&& a25,
   a00 &&& a12 &&& a26,
   a01 &&& a13 &&& a27⟩

@[inline] def fill (c : Blocks) : Blocks :=
  ⟨dilate c.x0 ||| c.x1 ||| c.x2 ||| c.x4,
   dilate c.x1 ||| c.x0 ||| c.x3 ||| c.x5,
   dilate c.x2 ||| c.x3 ||| c.x0 ||| c.x6,
   dilate c.x3 ||| c.x2 ||| c.x1 ||| c.x7,
   dilate c.x4 ||| c.x5 ||| c.x6 ||| c.x0,
   dilate c.x5 ||| c.x4 ||| c.x7 ||| c.x1,
   dilate c.x6 ||| c.x7 ||| c.x4 ||| c.x2,
   dilate c.x7 ||| c.x6 ||| c.x5 ||| c.x3⟩

@[inline] def full (c : Blocks) : Bool :=
  c.x0 == 0xffffffffffffffff &&
  c.x1 == 0xffffffffffffffff &&
  c.x2 == 0xffffffffffffffff &&
  c.x3 == 0xffffffffffffffff &&
  c.x4 == 0xffffffffffffffff &&
  c.x5 == 0xffffffffffffffff &&
  c.x6 == 0xffffffffffffffff &&
  c.x7 == 0xffffffffffffffff

def support6 (c : Array Int) : Bool := full (fill (candidates6 (active c)))
def support7 (c : Array Int) : Bool := full (fill (candidates7 (active c)))

end Speed

