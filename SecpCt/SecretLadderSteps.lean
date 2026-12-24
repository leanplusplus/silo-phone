import SecpCt.SecretOps
import SecpCt.Point

/-! # The cells a secret multiplication works in, and its steps (`SecpCt.SecretLadderSteps`)

`Point.mul` under secret types. The running point, the sum, the point being multiplied and the scratch values
are nineteen `SecretFe` cells held by one `SecretLadder`. A step takes the ladder, hands cells to the field
operations of `SecpCt/SecretOps.lean` (`mulTo a b t` is `t := a · b`), and gives the ladder back with the same
cells, some of them rewritten: nothing is allocated and nothing is freed while a multiplication runs.

The steps are `Point.double` and `Point.add` cut into pieces that touch at most eight cells each. A piece that
held more would have the C compiler keep some of the cells' addresses on the stack, and the binary audit
counts anything read out of a secret object as secret, an address included. Callers are in
`SecpCt/SecretLadder.lean`, a different file on purpose: the audit judges each function as compiled, and a
step the C compiler had inlined into its caller would be judged as part of it.

What the steps compute is proved in `SecpCt/SecretLadderProofs.lean`. -/

namespace SecpCt

/-- The cells: the running point (`x y z`), its sum with the point being multiplied (`sx sy sz`), that point
(`px py pz`), the constants 3b = 21 and 1, and eight scratch cells. -/
@[secret]
structure SecretLadder where
  x : @* SecretFe
  y : @* SecretFe
  z : @* SecretFe
  sx : @* SecretFe
  sy : @* SecretFe
  sz : @* SecretFe
  px : @* SecretFe
  py : @* SecretFe
  pz : @* SecretFe
  c21 : @* SecretFe
  one : @* SecretFe
  t0 : @* SecretFe
  t1 : @* SecretFe
  t2 : @* SecretFe
  t3 : @* SecretFe
  t4 : @* SecretFe
  t5 : @* SecretFe
  t6 : @* SecretFe
  t7 : @* SecretFe

namespace SecretLadder
open SecretFe

@[noinline, secret]
def double1 (w : @* SecretLadder) : @* SecretLadder :=
  let ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, t3, t4, t5, t6, t7⟩ := w
  let t0 := mulTo y y t0
  let t1 := addTo t0 t0 t1
  let t2 := addTo t1 t1 t2
  let t1 := addTo t2 t2 t1
  let t2 := mulTo y z t2
  ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, t3, t4, t5, t6, t7⟩

@[noinline, secret]
def double2 (w : @* SecretLadder) : @* SecretLadder :=
  let ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, t3, t4, t5, t6, t7⟩ := w
  let t3 := mulTo z z t3
  let t4 := mulTo c21 t3 t4
  let t3 := addTo t4 t4 t3
  let t5 := addTo t3 t4 t5
  let t3 := subTo t0 t5 t3
  ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, t3, t4, t5, t6, t7⟩

@[noinline, secret]
def double3 (w : @* SecretLadder) : @* SecretLadder :=
  let ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, t3, t4, t5, t6, t7⟩ := w
  let t5 := mulTo x y t5
  let t6 := mulTo t3 t5 t6
  let x := addTo t6 t6 x
  ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, t3, t4, t5, t6, t7⟩

@[noinline, secret]
def double4 (w : @* SecretLadder) : @* SecretLadder :=
  let ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, t3, t4, t5, t6, t7⟩ := w
  let t6 := addTo t0 t4 t6
  let t0 := mulTo t3 t6 t0
  let t6 := mulTo t4 t1 t6
  let y := addTo t6 t0 y
  ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, t3, t4, t5, t6, t7⟩

@[noinline, secret]
def double5 (w : @* SecretLadder) : @* SecretLadder :=
  let ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, t3, t4, t5, t6, t7⟩ := w
  let z := mulTo t2 t1 z
  ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, t3, t4, t5, t6, t7⟩

@[noinline, secret]
def add1 (w : @* SecretLadder) : @* SecretLadder :=
  let ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, t3, t4, t5, t6, t7⟩ := w
  let t0 := mulTo x px t0
  let t1 := mulTo y py t1
  ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, t3, t4, t5, t6, t7⟩

@[noinline, secret]
def add2 (w : @* SecretLadder) : @* SecretLadder :=
  let ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, t3, t4, t5, t6, t7⟩ := w
  let t2 := mulTo z pz t2
  ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, t3, t4, t5, t6, t7⟩

@[noinline, secret]
def add3 (w : @* SecretLadder) : @* SecretLadder :=
  let ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, t3, t4, t5, t6, t7⟩ := w
  let t3 := addTo x y t3
  let t4 := addTo px py t4
  let t5 := mulTo t3 t4 t5
  ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, t3, t4, t5, t6, t7⟩

@[noinline, secret]
def add4 (w : @* SecretLadder) : @* SecretLadder :=
  let ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, t3, t4, t5, t6, t7⟩ := w
  let t3 := addTo t0 t1 t3
  let t4 := subTo t5 t3 t4
  ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, t3, t4, t5, t6, t7⟩

@[noinline, secret]
def add5 (w : @* SecretLadder) : @* SecretLadder :=
  let ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, t3, t4, t5, t6, t7⟩ := w
  let t3 := addTo y z t3
  let t5 := addTo py pz t5
  let t6 := mulTo t3 t5 t6
  ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, t3, t4, t5, t6, t7⟩

@[noinline, secret]
def add6 (w : @* SecretLadder) : @* SecretLadder :=
  let ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, t3, t4, t5, t6, t7⟩ := w
  let t3 := addTo t1 t2 t3
  let t5 := subTo t6 t3 t5
  ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, t3, t4, t5, t6, t7⟩

@[noinline, secret]
def add7 (w : @* SecretLadder) : @* SecretLadder :=
  let ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, t3, t4, t5, t6, t7⟩ := w
  let t3 := addTo x z t3
  let t6 := addTo px pz t6
  let t7 := mulTo t3 t6 t7
  ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, t3, t4, t5, t6, t7⟩

@[noinline, secret]
def add8 (w : @* SecretLadder) : @* SecretLadder :=
  let ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, t3, t4, t5, t6, t7⟩ := w
  let t3 := addTo t0 t2 t3
  let t6 := subTo t7 t3 t6
  ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, t3, t4, t5, t6, t7⟩

@[noinline, secret]
def add9 (w : @* SecretLadder) : @* SecretLadder :=
  let ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, t3, t4, t5, t6, t7⟩ := w
  let t3 := addTo t0 t0 t3
  let t7 := addTo t3 t0 t7
  let t0 := mulTo c21 t2 t0
  let t2 := addTo t1 t0 t2
  let t3 := subTo t1 t0 t3
  let t0 := mulTo c21 t6 t0
  ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, t3, t4, t5, t6, t7⟩

@[noinline, secret]
def add10 (w : @* SecretLadder) : @* SecretLadder :=
  let ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, t3, t4, t5, t6, t7⟩ := w
  let t1 := mulTo t4 t3 t1
  let t6 := mulTo t5 t0 t6
  let sx := subTo t1 t6 sx
  ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, t3, t4, t5, t6, t7⟩

@[noinline, secret]
def add11 (w : @* SecretLadder) : @* SecretLadder :=
  let ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, t3, t4, t5, t6, t7⟩ := w
  let t1 := mulTo t2 t3 t1
  let t6 := mulTo t0 t7 t6
  let sy := addTo t1 t6 sy
  ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, t3, t4, t5, t6, t7⟩

@[noinline, secret]
def add12 (w : @* SecretLadder) : @* SecretLadder :=
  let ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, t3, t4, t5, t6, t7⟩ := w
  let t1 := mulTo t5 t2 t1
  let t6 := mulTo t7 t4 t6
  let sz := addTo t1 t6 sz
  ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, t3, t4, t5, t6, t7⟩

@[noinline, secret]
def powerStart (w : @* SecretLadder) : @* SecretLadder :=
  let ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, t3, t4, t5, t6, t7⟩ := w
  let t0 := setInPlace one t0
  ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, t3, t4, t5, t6, t7⟩

@[noinline, secret]
def powerSquare (w : @* SecretLadder) : @* SecretLadder :=
  let ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, t3, t4, t5, t6, t7⟩ := w
  let t1 := mulTo t0 t0 t1
  ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t1, t0, t2, t3, t4, t5, t6, t7⟩

@[noinline, secret]
def powerMultiply (w : @* SecretLadder) : @* SecretLadder :=
  let ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, t3, t4, t5, t6, t7⟩ := w
  let t1 := mulTo t0 z t1
  ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t1, t0, t2, t3, t4, t5, t6, t7⟩

@[noinline, secret]
def affineStep (w : @* SecretLadder) : @* SecretLadder :=
  let ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, t3, t4, t5, t6, t7⟩ := w
  let t1 := mulTo x t0 t1
  let t2 := mulTo y t0 t2
  ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, t3, t4, t5, t6, t7⟩


@[noinline, secret]
def choose (bit : UInt64) (w : @* SecretLadder) : @* SecretLadder :=
  let ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, t3, t4, t5, t6, t7⟩ := w
  let x := chooseInPlace bit sx x
  let y := chooseInPlace bit sy y
  let z := chooseInPlace bit sz z
  ⟨x, y, z, sx, sy, sz, px, py, pz, c21, one, t0, t1, t2, t3, t4, t5, t6, t7⟩

end SecretLadder

end SecpCt
