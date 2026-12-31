/-! Pure Lean 4 `Init` / `Std` / `Int` / `Float` Runtime Completion for Zero-C `WinnowEl1`.

    Replaces the `Init` runtime shims previously in `ln_unikernel_rt.c` and `winnow_rt_extra.c`.
    Compiled directly to ARM64 ELF64 by `lean-silicon` (`--no-main --no-init --no-boxed`).

    Ownership rule:
    - Borrowed parameters (`b_lean_obj_arg`) are passed as raw `UInt64` object addresses so Lean's
      `@[export]` owned-parameter convention never emits spurious `lean_dec` calls on borrowed args.
    - Owned parameters (`lean_obj_arg`) use typed Lean values (`Option Unit` stands for any boxed
      `lean_object*`) so Perceus RC is automatically balanced. -/

set_option compiler.extract_closed false

namespace WinnowEl1.InitRt

/-! ## Low-Level `lean-silicon` Intrinsics & Mini/MiniRt Externs -/

@[extern "__ls_load_u8"]    private opaque hwLoad8   (pa off : UInt64) : BaseIO UInt8
@[extern "__ls_load_u32"]   private opaque hwLoad32  (pa off : UInt64) : BaseIO UInt32
@[extern "__ls_load_u64"]   private opaque hwLoad64  (pa off : UInt64) : BaseIO UInt64
@[extern "__ls_store_u8"]   private opaque hwStore8  (pa off : UInt64) (v : UInt8)  : BaseIO Unit
@[extern "__ls_store_u64"]  private opaque hwStore64 (pa off : UInt64) (v : UInt64) : BaseIO Unit
@[extern "__ls_lean_inc"]   private opaque rawInc    (o : UInt64) : BaseIO Unit
@[extern "__ls_lean_dec"]   private opaque rawDec    (o : UInt64) : BaseIO Unit
@[extern "__ls_sext32"]     private opaque sext32    (v : UInt64) : UInt64
@[extern "__ls_slt"]        private opaque slt64     (a b : UInt64) : Bool
@[extern "__ls_f64_to_i64"] private opaque f64ToI64  (x : Float) : UInt64

@[extern "lean_alloc_object"]        private opaque allocObjRaw    (sz : UInt64) : BaseIO UInt64
@[extern "lean_alloc_sarray"]        private opaque allocSArrayRaw (esz : UInt32) (sz cap : UInt64) : BaseIO UInt64
@[extern "lean_mk_string_from_bytes"] private opaque mkStringFromBytes (ptr sz : UInt64) : BaseIO String
@[extern "lean_string_of_usize"]     private opaque stringOfUSize  (n : USize) : String
@[extern "lean_string_dec_eq"]       private opaque stringDecEqPtr (a b : UInt64) : BaseIO Bool
@[extern "lean_string_lt"]           private opaque stringLtPtr    (a b : UInt64) : BaseIO Bool
@[extern "lean_string_utf8_extract"] private opaque stringUtf8ExtractRaw (s b e : UInt64) : BaseIO UInt64
@[extern "lean_array_push"]          private opaque arrayPushRaw   (a v : UInt64) : BaseIO UInt64
@[extern "lean_array_to_list"]       private opaque arrayToListRaw (a : UInt64) : BaseIO UInt64
@[extern "lean_uint64_of_big_nat"]   private opaque uint64OfBigNat (a : UInt64) : BaseIO UInt64
@[extern "lean_int64_of_big_int"]    private opaque int64OfBigInt  (a : UInt64) : BaseIO UInt64
@[extern "lean_big_int64_to_int"]    private opaque bigInt64ToInt  (n : UInt64) : BaseIO UInt64
@[extern "lean_big_int_to_nat"]      private opaque bigIntToNat    (a : UInt64) : BaseIO UInt64
@[extern "rt_big_nat_shiftl"]        private opaque rtBigNatShiftl (a shift : UInt64) : BaseIO UInt64
@[extern "rt_utf8_claims"]           private opaque utf8Claims     (b most : UInt8) : UInt8
@[extern "rt_utf8_write"]            private opaque utf8Write      (c : UInt32) : UInt64

@[inline] private def boxNat (n : UInt64) : UInt64 := (n <<< 1) ||| 1
@[inline] private def unboxNat (o : UInt64) : UInt64 := o >>> 1
@[inline] private def isScalar (o : UInt64) : Bool := (o &&& 1) != 0

-- `lean_alloc_ctor(tag, numObjs, scalarSz)` returning raw `UInt64` object address
private def allocCtorRaw (tag numObjs scalarSz : UInt64) : BaseIO UInt64 := do
  let sz := 8 + numObjs * 8 + scalarSz
  let o ← allocObjRaw sz
  -- Header: m_rc=1 (bits 0..31), m_cs_sz=sz (bits 32..47), m_other=numObjs (bits 48..55), m_tag=tag (bits 56..63)
  let csSz := if sz <= 65535 then sz else 0
  let hdr : UInt64 := (1 : UInt64) ||| (csSz <<< 32) ||| ((numObjs &&& 0xFF) <<< 48) ||| ((tag &&& 0xFF) <<< 56)
  hwStore64 o 0 hdr
  pure o

-- Borrowed `lean_object*` string -> fresh owned `String` copy
private def copyStrPtr (sPtr : UInt64) : BaseIO String := do
  let szWithNul ← hwLoad64 sPtr 8
  let byteLen := if szWithNul > 0 then szWithNul - 1 else 0
  mkStringFromBytes (sPtr + 32) byteLen

-- Raw `Int` (borrowed) -> signed 64-bit two's complement `UInt64`
private def intPtrToI64 (aPtr : UInt64) : BaseIO UInt64 := do
  if isScalar aPtr then
    pure (sext32 (unboxNat aPtr))
  else
    int64OfBigInt aPtr

-- Signed 64-bit two's complement `UInt64` -> owned Lean `Int` raw address
private def i64ToIntPtr (n : UInt64) : BaseIO UInt64 := do
  let minSmall : UInt64 := 0xFFFFFFFF80000000
  let maxSmall : UInt64 := 0x000000007FFFFFFF
  if !slt64 n minSmall && !slt64 maxSmall n then
    pure (boxNat (n &&& 0xFFFFFFFF))
  else
    bigInt64ToInt n

/-! ## 1. Runtime & Module Initializers -/

@[extern "mini_string_to_utf8_borrowed"]
private opaque miniStringToUtf8Borrowed (s : @& String) : ByteArray

@[export lean_initialize_runtime_module]
def initRuntimeModule : BaseIO Unit := pure ()

@[export lean_initialize]
def initLean : BaseIO Unit := pure ()

@[export initialize_Init]
def initInit (_b : UInt8) : IO Unit := pure ()

@[export initialize_Init_System_Volatile]
def initInitSystemVolatile (_b : UInt8) : IO Unit := pure ()

@[export initialize_Init_Data_MutByteSlice]
def initInitDataMutByteSlice (_b : UInt8) : IO Unit := pure ()

@[export initialize_Std_Async]
def initStdAsync (_b : UInt8) : IO Unit := pure ()

@[export initialize_Std_Time]
def initStdTime (_b : UInt8) : IO Unit := pure ()

@[export initialize_Std_Data_HashMap]
def initStdHashMap (_b : UInt8) : IO Unit := pure ()

@[export initialize_Std_Data_HashSet]
def initStdHashSet (_b : UInt8) : IO Unit := pure ()

@[export initialize_Std_Sync_Mutex]
def initStdMutex (_b : UInt8) : IO Unit := pure ()

@[export initialize_Lean_Data_Json]
def initLeanJson (_b : UInt8) : IO Unit := pure ()

@[export initialize_Lean_Data_Json_Parser]
def initLeanJsonParser (_b : UInt8) : IO Unit := pure ()

@[extern "rt_stop"]
private opaque extRtStop (defVal : Option Unit) : Option Unit

@[export lean_panic_fn]
def panicFn (defVal : Option Unit) (_msg : String) : Option Unit := extRtStop defVal

@[export l_outOfBounds___redArg]
def outOfBounds (defVal : Option Unit) : Option Unit := defVal

/-! ## 2. `Int`, `Int32`, `Int64`, `Nat`, `Char`, `Float` Primitives -/

@[export l_Char_ofNat]
def charOfNat (nPtr : UInt64) : UInt32 :=
  let cp := (unboxNat nPtr).toUInt32
  if cp > 0x10FFFF || (cp >= 0xD800 && cp <= 0xDFFF) then 0 else cp

@[export l_Char_utf8Size]
def charUtf8Size (c : UInt32) : Nat :=
  if c <= 0x7F then 1
  else if c <= 0x7FF then 2
  else if c <= 0xFFFF then 3
  else 4

@[export l_Nat_reprFast]
def natReprFast (n : Nat) : String :=
  stringOfUSize n.toUSize

private partial def toDigitsLoop (base n : UInt64) (acc : List Char) : List Char :=
  if n == 0 then acc
  else
    let d := n % base
    let ch : Char :=
      if d < 10 then Char.ofNat (48 + d.toNat)
      else Char.ofNat (87 + d.toNat)
    toDigitsLoop base (n / base) (ch :: acc)

@[export l_Nat_toDigits]
def natToDigits (base n : Nat) : List Char :=
  let b := if base < 2 || base > 36 then 10 else base.toUInt64
  let v := n.toUInt64
  if v == 0 then
    let z := Char.ofNat (48 + v.toNat)
    z :: []
  else toDigitsLoop b v []

@[export lean_nat_big_shiftl]
def natBigShiftl (aPtr bPtr : UInt64) : BaseIO UInt64 := do
  if !isScalar bPtr then pure (boxNat 0)
  else rtBigNatShiftl aPtr (unboxNat bPtr)

@[export l_Int_toNat]
def intToNat (aPtr : UInt64) : BaseIO UInt64 := do
  if isScalar aPtr then
    let v := sext32 (unboxNat aPtr)
    if slt64 v 0 then pure (boxNat 0) else pure (boxNat v)
  else
    let neg ← hwLoad32 aPtr 8
    if neg != 0 then pure (boxNat 0)
    else
      rawInc aPtr
      bigIntToNat aPtr

@[export l_Int_repr]
def intRepr (aPtr : UInt64) : BaseIO String := do
  let v ← intPtrToI64 aPtr
  if slt64 v 0 then
    let mag := (0 : UInt64) - v
    pure ("-" ++ stringOfUSize mag.toUSize)
  else
    pure (stringOfUSize v.toUSize)

@[export lean_int_big_div]
def intBigDiv (aPtr bPtr : UInt64) : BaseIO UInt64 := do
  let a ← intPtrToI64 aPtr
  let b ← intPtrToI64 bPtr
  if b == 0 then return boxNat 0
  let negA := slt64 a 0
  let negB := slt64 b 0
  let absA := if negA then (0 : UInt64) - a else a
  let absB := if negB then (0 : UInt64) - b else b
  let q := absA / absB
  let res := if negA != negB then (0 : UInt64) - q else q
  i64ToIntPtr res

@[export lean_int32_of_nat]
def int32OfNat (aPtr : UInt64) : BaseIO UInt32 := do
  if isScalar aPtr then pure (unboxNat aPtr).toUInt32
  else pure (← uint64OfBigNat aPtr).toUInt32

@[export lean_int32_neg]
def int32Neg (a : UInt32) : UInt32 := (0 : UInt32) - a

@[export lean_int64_of_int]
def int64OfInt (aPtr : UInt64) : BaseIO UInt64 := intPtrToI64 aPtr

@[export lean_int64_of_nat]
def int64OfNat (aPtr : UInt64) : BaseIO UInt64 := do
  if isScalar aPtr then pure (unboxNat aPtr)
  else uint64OfBigNat aPtr

@[export lean_int64_to_int_sint]
def int64ToIntSint (a : UInt64) : BaseIO UInt64 := i64ToIntPtr a

@[export lean_int64_dec_lt]
def int64DecLt (a b : UInt64) : Bool := slt64 a b

@[export lean_int64_dec_le]
def int64DecLe (a b : UInt64) : Bool := !slt64 b a

@[export lean_float_of_nat]
def floatOfNat (aPtr : UInt64) : BaseIO Float := do
  let v ← if isScalar aPtr then pure (unboxNat aPtr) else uint64OfBigNat aPtr
  pure v.toFloat

private partial def pow10Loop (n : UInt64) (ten acc : Float) : Float :=
  if n == 0 then acc
  else pow10Loop (n - 1) ten (acc * ten)

@[export l_Float_ofScientific]
def floatOfScientific (m : Nat) (s : Bool) (e : Nat) : Float :=
  let v := m.toUInt64.toFloat
  let exp := let eu := e.toUInt64; if eu > 308 then 308 else eu
  let one := (1 : UInt64).toFloat
  let ten := (10 : UInt64).toFloat
  let factor := pow10Loop exp ten one
  if s then v / factor else v * factor

@[export round]
def bareRound (x : Float) : Float :=
  if x != x then x
  else
    let zero := (0 : UInt64).toFloat
    let half := (1 : UInt64).toFloat / (2 : UInt64).toFloat
    if x >= zero then
      let i := f64ToI64 (x + half)
      i.toFloat
    else
      let i := f64ToI64 ((zero - x) + half)
      zero - i.toFloat

/-! ## 3. `Mini/Array` Callbacks & `Array` Helpers -/

private def arrToListGo (a : Array (Option Unit)) : Nat → List (Option Unit) → List (Option Unit)
  | 0, acc => acc
  | i + 1, acc =>
    if h : i < a.size then
      arrToListGo a i (a[i] :: acc)
    else
      acc

@[export lean_array_to_list_impl]
def arrayToListImpl (_type : UInt64) (a : Array (Option Unit)) : List (Option Unit) :=
  arrToListGo a a.size []

private def listLenOwned : List (Option Unit) → Nat → Nat
  | [], acc => acc
  | _ :: t, acc => listLenOwned t (acc + 1)

private def listToArrGo : List (Option Unit) → Array (Option Unit) → Array (Option Unit)
  | [], acc => acc
  | h :: t, acc => listToArrGo t (acc.push h)

@[export lean_list_to_array]
def listToArray (_type : UInt64) (xs : List (Option Unit)) : Array (Option Unit) :=
  listToArrGo xs (Array.mkEmpty (listLenOwned xs 0))

private partial def arrAppendCopyLoop (dst srcPtr n i : UInt64) : BaseIO UInt64 := do
  if i < n then
    let elem ← hwLoad64 srcPtr (24 + i * 8)
    rawInc elem
    let dst' ← arrayPushRaw dst elem
    arrAppendCopyLoop dst' srcPtr n (i + 1)
  else
    pure dst

-- Owned `a1`, borrowed `a2Ptr`
@[export l_Array_append___redArg]
def arrayAppend (a1Ptr a2Ptr : UInt64) : BaseIO UInt64 := do
  let n2 ← hwLoad64 a2Ptr 8
  if n2 == 0 then pure a1Ptr
  else arrAppendCopyLoop a1Ptr a2Ptr n2 0

private partial def allocArrPtr (n : UInt64) : BaseIO UInt64 := do
  let sz := 24 + n * 8
  let o ← allocObjRaw sz
  let csSz := if sz <= 65535 then sz else 0
  let hdr : UInt64 := (1 : UInt64) ||| (csSz <<< 32) ||| ((246 : UInt64) <<< 56)
  hwStore64 o 0 hdr
  hwStore64 o 8 n
  hwStore64 o 16 n
  pure o

private partial def arrExtractLoop (dst srcPtr start n i : UInt64) : BaseIO Unit := do
  if i < n then
    let elem ← hwLoad64 srcPtr (24 + (start + i) * 8)
    rawInc elem
    hwStore64 dst (24 + i * 8) elem
    arrExtractLoop dst srcPtr start n (i + 1)

-- Borrowed `aPtr`, borrowed `bPtr`, borrowed `ePtr`
@[export l_Array_extract___redArg]
def arrayExtract (aPtr bPtr ePtr : UInt64) : BaseIO UInt64 := do
  let sz ← hwLoad64 aPtr 8
  let b0 := if isScalar bPtr then unboxNat bPtr else 0
  let e0 := if isScalar ePtr then unboxNat ePtr else sz
  let b := if b0 > sz then sz else b0
  let e := if e0 > sz then sz else e0
  let n := if e > b then e - b else 0
  let dst ← allocArrPtr n
  arrExtractLoop dst aPtr b n 0
  pure dst

private partial def arrInsertCopyLoop (dst srcPtr fromOff toOff count i : UInt64) : BaseIO Unit := do
  if i < count then
    let elem ← hwLoad64 srcPtr (24 + (fromOff + i) * 8)
    rawInc elem
    hwStore64 dst (24 + (toOff + i) * 8) elem
    arrInsertCopyLoop dst srcPtr fromOff toOff count (i + 1)

-- Owned `aPtr`, borrowed `idxPtr`, owned `vPtr`
@[export l_Array_insertIdxIfInBounds___redArg]
def arrayInsertIdx (aPtr idxPtr vPtr : UInt64) : BaseIO UInt64 := do
  let n ← hwLoad64 aPtr 8
  let idx := if isScalar idxPtr then unboxNat idxPtr else n + 1
  if idx > n then
    rawDec vPtr
    return aPtr
  let dst ← allocArrPtr (n + 1)
  arrInsertCopyLoop dst aPtr 0 0 idx 0
  hwStore64 dst (24 + idx * 8) vPtr
  arrInsertCopyLoop dst aPtr idx (idx + 1) (n - idx) 0
  rawDec aPtr
  pure dst

private partial def arrOfFnGo (n i : Nat) (f : Nat → Option Unit) (acc : Array (Option Unit)) : Array (Option Unit) :=
  if i < n then
    arrOfFnGo n (i + 1) f (acc.push (f i))
  else
    acc

@[export l_Array_ofFn___redArg]
def arrayOfFn (n : Nat) (f : Nat → Option Unit) : Array (Option Unit) :=
  arrOfFnGo n 0 f (Array.mkEmpty n)

private partial def arrRangeGo (n i : Nat) (acc : Array Nat) : Array Nat :=
  if i < n then arrRangeGo n (i + 1) (acc.push i) else acc

@[export l_Array_range]
def arrayRange (n : Nat) : Array Nat :=
  arrRangeGo n 0 (Array.mkEmpty n)

private partial def arrRevGo (a : Array (Option Unit)) (i : Nat) (acc : Array (Option Unit)) : Array (Option Unit) :=
  match i with
  | 0 => acc
  | k + 1 =>
    if h : k < a.size then arrRevGo a k (acc.push a[k])
    else acc

@[export l_Array_reverse___redArg]
def arrayReverse (a : Array (Option Unit)) : Array (Option Unit) :=
  arrRevGo a a.size (Array.mkEmpty a.size)

private partial def arrZipIdxGo (a : Array (Option Unit)) (start i : Nat)
    (acc : Array (Option Unit × Nat)) : Array (Option Unit × Nat) :=
  if h : i < a.size then
    arrZipIdxGo a start (i + 1) (acc.push (a[i], start + i))
  else
    acc

@[export l_Array_zipIdx___redArg]
def arrayZipIdx (a : Array (Option Unit)) (start : Nat) : Array (Option Unit × Nat) :=
  arrZipIdxGo a start 0 (Array.mkEmpty a.size)

/-! ## 4. `ByteArray` Helpers (Borrowed Arguments) -/

@[export l_ByteArray_isEmpty]
def byteArrayIsEmpty (bPtr : UInt64) : BaseIO Bool := do
  let sz ← hwLoad64 bPtr 8
  pure (sz == 0)

private partial def baExtractLoop (dst src start n i : UInt64) : BaseIO Unit := do
  if i < n then
    let b ← hwLoad8 src (24 + start + i)
    hwStore8 dst (24 + i) b
    baExtractLoop dst src start n (i + 1)

@[export l_ByteArray_extract]
def byteArrayExtract (aPtr bPtr ePtr : UInt64) : BaseIO UInt64 := do
  let sz ← hwLoad64 aPtr 8
  let b0 := if isScalar bPtr then unboxNat bPtr else 0
  let e0 := if isScalar ePtr then unboxNat ePtr else sz
  let b := if b0 > sz then sz else b0
  let e := if e0 > sz then sz else e0
  let n := if e > b then e - b else 0
  let out ← allocSArrayRaw 1 n n
  baExtractLoop out aPtr b n 0
  pure out

private partial def baToListLoop (aPtr i : UInt64) (acc : List UInt8) : BaseIO (List UInt8) := do
  if i > 0 then
    let im1 := i - 1
    let b ← hwLoad8 aPtr (24 + im1)
    baToListLoop aPtr im1 (b :: acc)
  else
    pure acc

@[export l_ByteArray_toList]
def byteArrayToList (aPtr : UInt64) : BaseIO (List UInt8) := do
  let sz ← hwLoad64 aPtr 8
  baToListLoop aPtr sz []

/-! ## 5. `List` & `Option` Helpers -/

private def listRevGo {α : Type} : List α → List α → List α
  | [], acc => acc
  | h :: t, acc => listRevGo t (h :: acc)

@[export l_List_reverse___redArg]
def listReverse (xs : List (Option Unit)) : List (Option Unit) :=
  listRevGo xs []

@[export l_List_appendTR___redArg]
def listAppend (xs ys : List (Option Unit)) : List (Option Unit) :=
  listRevGo (listRevGo xs []) ys

private partial def listLenPtrLoop (cur acc : UInt64) : BaseIO UInt64 := do
  if !isScalar cur then
    let nxt ← hwLoad64 cur 16
    listLenPtrLoop nxt (acc + 1)
  else
    pure (boxNat acc)

@[export l_List_lengthTR___redArg]
def listLength (xsPtr : UInt64) : BaseIO UInt64 :=
  listLenPtrLoop xsPtr 0

@[export l_List_isEmpty___redArg]
def listIsEmpty (xsPtr : UInt64) : Bool := isScalar xsPtr

@[export l_List_head_x3f___redArg]
def listHead? (xsPtr : UInt64) : BaseIO UInt64 := do
  if isScalar xsPtr then return boxNat 0
  let h ← hwLoad64 xsPtr 8
  rawInc h
  let someObj ← allocCtorRaw 1 1 0
  hwStore64 someObj 8 h
  pure someObj

private partial def listLastPtrLoop (cur : UInt64) : BaseIO UInt64 := do
  let nxt ← hwLoad64 cur 16
  if isScalar nxt then pure cur else listLastPtrLoop nxt

@[export l_List_getLast_x3f___redArg]
def listGetLast? (xsPtr : UInt64) : BaseIO UInt64 := do
  if isScalar xsPtr then return boxNat 0
  let last ← listLastPtrLoop xsPtr
  let v ← hwLoad64 last 8
  rawInc v
  let someObj ← allocCtorRaw 1 1 0
  hwStore64 someObj 8 v
  pure someObj

private partial def listGetPtrLoop (cur idx : UInt64) : BaseIO UInt64 := do
  if isScalar cur then pure 0
  else if idx == 0 then pure cur
  else listGetPtrLoop (← hwLoad64 cur 16) (idx - 1)

-- Borrowed `xsPtr`, owned `idx`
@[export l_List_get_x3fInternal___redArg]
def listGet? (xsPtr : UInt64) (idx : Nat) : BaseIO UInt64 := do
  let node ← listGetPtrLoop xsPtr idx.toUInt64
  if node == 0 then return boxNat 0
  let v ← hwLoad64 node 8
  rawInc v
  let someObj ← allocCtorRaw 1 1 0
  hwStore64 someObj 8 v
  pure someObj

-- Owned `defVal`, borrowed `xsPtr`, owned `idx`
@[export l_List_get_x21Internal___redArg]
def listGet! (defValPtr xsPtr idxPtr : UInt64) : BaseIO UInt64 := do
  let idx := if isScalar idxPtr then unboxNat idxPtr else 0xFFFFFFFFFFFFFFFF
  rawDec idxPtr
  let node ← listGetPtrLoop xsPtr idx
  if node == 0 then return defValPtr
  let v ← hwLoad64 node 8
  rawInc v
  rawDec defValPtr
  pure v

private partial def listDropPtrLoop (cur n : UInt64) : BaseIO UInt64 := do
  if n == 0 || isScalar cur then pure cur
  else listDropPtrLoop (← hwLoad64 cur 16) (n - 1)

-- Borrowed `nPtr`, borrowed `xsPtr`
@[export l_List_drop___redArg]
def listDrop (nPtr xsPtr : UInt64) : BaseIO UInt64 := do
  let n := if isScalar nPtr then unboxNat nPtr else 0
  let tail ← listDropPtrLoop xsPtr n
  rawInc tail
  pure tail

private partial def listRangeGo (i : Nat) (acc : List Nat) : List Nat :=
  match i with
  | 0 => acc
  | k + 1 => listRangeGo k (k :: acc)

@[export l_List_range]
def listRange (n : Nat) : List Nat := listRangeGo n []

private partial def listReplicateGo (n : Nat) (x : Option Unit) (acc : List (Option Unit)) : List (Option Unit) :=
  match n with
  | 0 => acc
  | k + 1 => listReplicateGo k x (x :: acc)

@[export l_List_replicateTR___redArg]
def listReplicate (n : Nat) (x : Option Unit) : List (Option Unit) :=
  listReplicateGo n x []

private def listModifyGo (idx : Nat) (f : Option Unit → Option Unit) :
    List (Option Unit) → List (Option Unit) → List (Option Unit)
  | [], rev => listRevGo rev []
  | h :: t, rev =>
    if idx == 0 then listRevGo rev (f h :: t)
    else listModifyGo (idx - 1) f t (h :: rev)

@[export l_List_modifyTR___redArg]
def listModify (xs : List (Option Unit)) (idx : Nat) (f : Option Unit → Option Unit) : List (Option Unit) :=
  listModifyGo idx f xs []

private def listZipIdxGo (i : Nat) : List (Option Unit) → List (Option Unit × Nat) → List (Option Unit × Nat)
  | [], acc => listRevGo acc []
  | h :: t, acc => listZipIdxGo (i + 1) t ((h, i) :: acc)

@[export l_List_zipIdxTR___redArg]
def listZipIdx (xs : List (Option Unit)) (start : Nat) : List (Option Unit × Nat) :=
  listZipIdxGo start xs []

private def listZipGo : List (Option Unit) → List (Option Unit) → List (Option Unit × Option Unit) → List (Option Unit × Option Unit)
  | x :: xs, y :: ys, acc => listZipGo xs ys ((x, y) :: acc)
  | _, _, acc => listRevGo acc []

@[export l_List_zipWith___at___00List_zip_spec__0___redArg]
def listZip (xs ys : List (Option Unit)) : List (Option Unit × Option Unit) :=
  listZipGo xs ys []

private def appendListFold (arr : Array (Option Unit)) : List (Option Unit) → Array (Option Unit)
  | [] => arr
  | h :: t => appendListFold (arr.push h) t

@[export l_List_foldl___at___00Array_appendList_spec__0___redArg]
def arrayAppendList (arr : Array (Option Unit)) (xs : List (Option Unit)) : Array (Option Unit) :=
  appendListFold arr xs

private def insertSorted (le : Option Unit → Option Unit → Bool) (x : Option Unit) :
    List (Option Unit) → List (Option Unit)
  | [] => [x]
  | y :: ys => if le x y then x :: y :: ys else y :: insertSorted le x ys

private def insertionSort (le : Option Unit → Option Unit → Bool) :
    List (Option Unit) → List (Option Unit) → List (Option Unit)
  | [], acc => acc
  | h :: t, acc => insertionSort le t (insertSorted le h acc)

@[export l_List_MergeSort_Internal_mergeSortTR_u2082___redArg]
def listMergeSort (xs : List (Option Unit)) (le : Option Unit → Option Unit → Bool) : List (Option Unit) :=
  insertionSort le xs []

private def listAnyPred (p : Option Unit → Bool) : List (Option Unit) → Bool
  | [] => false
  | h :: t => if p h then true else listAnyPred p t

private def listEraseDupsByGo (r : Option Unit → Option Unit → Bool) :
    List (Option Unit) → List (Option Unit) → List (Option Unit)
  | [], acc => listRevGo acc []
  | h :: t, acc =>
    if listAnyPred (r h) acc then listEraseDupsByGo r t acc
    else listEraseDupsByGo r t (h :: acc)

@[export l_List_eraseDupsBy___redArg]
def listEraseDupsBy (r : Option Unit → Option Unit → Bool) (xs : List (Option Unit)) : List (Option Unit) :=
  listEraseDupsByGo r xs []

-- Borrowed `fullPtr`, owned `xs`, owned `n`, owned `acc`
private partial def takeTrLoop (fullPtr xsPtr n accPtr : UInt64) : BaseIO UInt64 := do
  if n == 0 then
    rawDec xsPtr
    arrayToListRaw accPtr
  else if isScalar xsPtr then
    rawDec accPtr
    rawInc fullPtr
    pure fullPtr
  else
    let h ← hwLoad64 xsPtr 8
    let t ← hwLoad64 xsPtr 16
    rawInc h
    rawInc t
    rawDec xsPtr
    let acc' ← arrayPushRaw accPtr h
    takeTrLoop fullPtr t (n - 1) acc'

@[export l___private_Init_Data_List_Impl_0__List_takeTR_go___redArg]
def listTakeTrGo (fullPtr xsPtr nPtr accPtr : UInt64) : BaseIO UInt64 := do
  let n := if isScalar nPtr then unboxNat nPtr else 0
  rawDec nPtr
  takeTrLoop fullPtr xsPtr n accPtr

private partial def prependArrToList (arrPtr i tail : UInt64) : BaseIO UInt64 := do
  if i == 0 then pure tail
  else
    let im1 := i - 1
    let h ← hwLoad64 arrPtr (24 + im1 * 8)
    rawInc h
    let node ← allocCtorRaw 1 2 0
    hwStore64 node 8 h
    hwStore64 node 16 tail
    prependArrToList arrPtr im1 node

private partial def eraseIdxTrLoop (fullPtr xsPtr idx accPtr : UInt64) : BaseIO UInt64 := do
  if isScalar xsPtr then
    rawDec accPtr
    rawInc fullPtr
    pure fullPtr
  else if idx == 0 then
    let tail ← hwLoad64 xsPtr 16
    rawInc tail
    rawDec xsPtr
    let n ← hwLoad64 accPtr 8
    let out ← prependArrToList accPtr n tail
    rawDec accPtr
    pure out
  else
    let h ← hwLoad64 xsPtr 8
    let t ← hwLoad64 xsPtr 16
    rawInc h
    rawInc t
    rawDec xsPtr
    let acc' ← arrayPushRaw accPtr h
    eraseIdxTrLoop fullPtr t (idx - 1) acc'

@[export l___private_Init_Data_List_Impl_0__List_eraseIdxTR_go___redArg]
def listEraseIdxTrGo (fullPtr xsPtr idxPtr accPtr : UInt64) : BaseIO UInt64 := do
  let idx := if isScalar idxPtr then unboxNat idxPtr else 0xFFFFFFFFFFFFFFFF
  rawDec idxPtr
  eraseIdxTrLoop fullPtr xsPtr idx accPtr

private partial def listElemNatLoop (av cur : UInt64) : BaseIO Bool := do
  if isScalar cur then pure false
  else if unboxNat (← hwLoad64 cur 8) == av then pure true
  else listElemNatLoop av (← hwLoad64 cur 16)

@[export l_List_elem___at___00Lean_Meta_Occurrences_contains_spec__0]
def listElemNat (aPtr xsPtr : UInt64) : BaseIO Bool :=
  listElemNatLoop (unboxNat aPtr) xsPtr

private partial def listElemCharLoop (c : UInt32) (cur : UInt64) : BaseIO Bool := do
  if isScalar cur then pure false
  else if (unboxNat (← hwLoad64 cur 8)).toUInt32 == c then pure true
  else listElemCharLoop c (← hwLoad64 cur 16)

@[export l_List_elem___at___00System_Uri_UriEscape_uriEscapeAsciiChar_spec__1]
def listElemChar (c : UInt32) (xsPtr : UInt64) : BaseIO Bool :=
  listElemCharLoop c xsPtr

@[export l_Option_instBEq_beq___at___00System_FilePath_isAbsolute_spec__1]
def optBeqChar (aPtr bPtr : UInt64) : BaseIO Bool := do
  let sa := isScalar aPtr
  let sb := isScalar bPtr
  if sa && sb then pure true
  else if sa || sb then pure false
  else
    let ca := (unboxNat (← hwLoad64 aPtr 8)).toUInt32
    let cb := (unboxNat (← hwLoad64 bPtr 8)).toUInt32
    pure (ca == cb)

/-! ## 6. `String` & `String.Slice` Helpers -/

@[export lean_string_utf8_extract_fast]
def stringUtf8ExtractFast (sPtr bPtr ePtr : UInt64) : BaseIO UInt64 :=
  stringUtf8ExtractRaw sPtr bPtr ePtr

private partial def copyRangeBytes (dst dstOff src srcOff count i : UInt64) : BaseIO Unit := do
  if i < count then
    hwStore8 dst (dstOff + i) (← hwLoad8 src (srcOff + i))
    copyRangeBytes dst dstOff src srcOff count (i + 1)

-- Owned `sPtr`, borrowed `iPtr`, `c : UInt32`
@[export lean_string_utf8_set]
def stringUtf8Set (sPtr iPtr : UInt64) (c : UInt32) : BaseIO UInt64 := do
  if !isScalar iPtr then return sPtr
  let pos := unboxNat iPtr
  let szWithNul ← hwLoad64 sPtr 8
  let oldB := if szWithNul > 0 then szWithNul - 1 else 0
  if pos >= oldB then return sPtr
  let b0 ← hwLoad8 sPtr (32 + pos)
  let oldLen0 := (utf8Claims b0 4).toUInt64
  let oldLen := if pos + oldLen0 <= oldB then oldLen0 else oldB - pos
  let packed := utf8Write c
  let newLen := packed >>> 32
  let newB := oldB - oldLen + newLen
  let totalSz := 32 + newB + 1
  let out ← allocObjRaw totalSz
  let csSz := if totalSz <= 65535 then totalSz else 0
  let hdr : UInt64 := (1 : UInt64) ||| (csSz <<< 32) ||| ((249 : UInt64) <<< 56)
  hwStore64 out 0 hdr
  hwStore64 out 8 (newB + 1)
  hwStore64 out 16 (newB + 1)
  hwStore64 out 24 (← hwLoad64 sPtr 24)
  copyRangeBytes out 32 sPtr 32 pos 0
  if newLen >= 1 then hwStore8 out (32 + pos) (packed &&& 0xFF).toUInt8
  if newLen >= 2 then hwStore8 out (32 + pos + 1) ((packed >>> 8) &&& 0xFF).toUInt8
  if newLen >= 3 then hwStore8 out (32 + pos + 2) ((packed >>> 16) &&& 0xFF).toUInt8
  if newLen >= 4 then hwStore8 out (32 + pos + 3) ((packed >>> 24) &&& 0xFF).toUInt8
  copyRangeBytes out (32 + pos + newLen) sPtr (32 + pos + oldLen) (oldB - (pos + oldLen)) 0
  hwStore8 out (32 + newB) 0
  rawDec sPtr
  pure out

@[export l_String_decEq___boxed]
def stringDecEqBoxed (aPtr bPtr : UInt64) : BaseIO UInt64 := do
  let eq ← stringDecEqPtr aPtr bPtr
  rawDec bPtr
  rawDec aPtr
  pure (boxNat (if eq then 1 else 0))

@[export l_String_decLE___boxed]
def stringDecLeBoxed (aPtr bPtr : UInt64) : BaseIO UInt64 := do
  let eq ← stringDecEqPtr aPtr bPtr
  let lt ← if eq then pure true else stringLtPtr aPtr bPtr
  pure (boxNat (if lt then 1 else 0))

private def intercalateGo (sep : String) : List String → String → String
  | [], acc => acc
  | h :: t, acc => intercalateGo sep t (acc ++ sep ++ h)

@[export l_String_intercalate]
def stringIntercalate (sepPtr : UInt64) (xs : List String) : BaseIO String := do
  match xs with
  | [] => pure ""
  | [h] => pure h
  | h :: t =>
    let sepCopy ← copyStrPtr sepPtr
    pure (intercalateGo sepCopy t h)

private partial def bytesMatchAt (sPtr sepPtr pos sepLen k : UInt64) : BaseIO Bool := do
  if k < sepLen then
    if (← hwLoad8 sPtr (32 + pos + k)) != (← hwLoad8 sepPtr (32 + k)) then pure false
    else bytesMatchAt sPtr sepPtr pos sepLen (k + 1)
  else
    pure true

private partial def splitOnLoop (sPtr sepPtr sLen sepLen start pos : UInt64)
    (rev : List String) : BaseIO (List String) := do
  if pos + sepLen <= sLen then
    if ← bytesMatchAt sPtr sepPtr pos sepLen 0 then
      let part ← mkStringFromBytes (sPtr + 32 + start) (pos - start)
      let nxt := pos + sepLen
      splitOnLoop sPtr sepPtr sLen sepLen nxt nxt (part :: rev)
    else
      splitOnLoop sPtr sepPtr sLen sepLen start (pos + 1) rev
  else
    let tail ← mkStringFromBytes (sPtr + 32 + start) (sLen - start)
    pure (listRevGo (tail :: rev) [])

-- Borrowed `sPtr`, borrowed `sepPtr`, owned `b`, `i`, `j`, `acc`
@[export l_String_splitOnAux]
def stringSplitOnAux (sPtr sepPtr : UInt64) (b _i _j : Nat) (acc : List String) : BaseIO (List String) := do
  let sSz ← hwLoad64 sPtr 8
  let sLen := if sSz > 0 then sSz - 1 else 0
  let pSz ← hwLoad64 sepPtr 8
  let sepLen := if pSz > 0 then pSz - 1 else 0
  if sepLen == 0 then
    let sc ← copyStrPtr sPtr
    return sc :: acc
  let start := let bu := b.toUInt64; if bu > sLen then sLen else bu
  splitOnLoop sPtr sepPtr sLen sepLen start start acc

private def isAsciiWs (c : UInt8) : Bool :=
  c == 32 || c == 9 || c == 10 || c == 13

private partial def skipWsFwd (sPtr p stop : UInt64) : BaseIO UInt64 := do
  if p < stop && isAsciiWs (← hwLoad8 sPtr (32 + p)) then
    skipWsFwd sPtr (p + 1) stop
  else
    pure p

private partial def skipWsBack (sPtr start stop : UInt64) : BaseIO UInt64 := do
  if stop > start && isAsciiWs (← hwLoad8 sPtr (32 + stop - 1)) then
    skipWsBack sPtr start (stop - 1)
  else
    pure stop

-- Owned `slicePtr` (ctor tag 0, 3 objs: str, start, stop)
@[export l_String_Slice_trimAscii]
def sliceTrimAscii (slicePtr : UInt64) : BaseIO UInt64 := do
  let strPtr ← hwLoad64 slicePtr 8
  let s0 := unboxNat (← hwLoad64 slicePtr 16)
  let e0 := unboxNat (← hwLoad64 slicePtr 24)
  let maxB0 ← hwLoad64 strPtr 8
  let maxB := if maxB0 > 0 then maxB0 - 1 else 0
  let stop0 := if e0 > maxB then maxB else e0
  let start0 := if s0 > stop0 then stop0 else s0
  let start1 ← skipWsFwd strPtr start0 stop0
  let stop1 ← skipWsBack strPtr start1 stop0
  rawInc strPtr
  rawDec slicePtr
  let out ← allocCtorRaw 0 3 0
  hwStore64 out 8 strPtr
  hwStore64 out 16 (boxNat start1)
  hwStore64 out 24 (boxNat stop1)
  pure out

-- Borrowed `slicePtr`
@[export l_String_Slice_toString]
def sliceToString (slicePtr : UInt64) : BaseIO String := do
  let strPtr ← hwLoad64 slicePtr 8
  let s0 := unboxNat (← hwLoad64 slicePtr 16)
  let e0 := unboxNat (← hwLoad64 slicePtr 24)
  let maxB0 ← hwLoad64 strPtr 8
  let maxB := if maxB0 > 0 then maxB0 - 1 else 0
  let stop := if e0 > maxB then maxB else e0
  if s0 >= stop then pure ""
  else mkStringFromBytes (strPtr + 32 + s0) (stop - s0)

private partial def utf8SkipContFwd (strPtr p stop : UInt64) : BaseIO UInt64 := do
  if p < stop && ((← hwLoad8 strPtr (32 + p)) &&& 0xC0) == 0x80 then
    utf8SkipContFwd strPtr (p + 1) stop
  else
    pure p

private partial def utf8NextNLoop (strPtr stop p n : UInt64) : BaseIO UInt64 := do
  if n == 0 || p >= stop then pure p
  else
    let p1 ← utf8SkipContFwd strPtr (p + 1) stop
    utf8NextNLoop strPtr stop p1 (n - 1)

-- Borrowed `slicePtr`, owned `pos`, owned `n`
@[export l_String_Slice_Pos_nextn]
def slicePosNextn (slicePtr : UInt64) (pos n : Nat) : BaseIO Nat := do
  let strPtr ← hwLoad64 slicePtr 8
  let s0 := unboxNat (← hwLoad64 slicePtr 16)
  let e0 := unboxNat (← hwLoad64 slicePtr 24)
  let maxB0 ← hwLoad64 strPtr 8
  let maxB := if maxB0 > 0 then maxB0 - 1 else 0
  let stop := if e0 > maxB then maxB else e0
  let start := if s0 > stop then stop else s0
  let abs0 := let p := start + pos.toUInt64; if p > stop then stop else p
  let abs1 ← utf8NextNLoop strPtr stop abs0 n.toUInt64
  pure (abs1 - start).toNat

private partial def utf8SkipContBack (strPtr start p : UInt64) : BaseIO UInt64 := do
  if p > start && ((← hwLoad8 strPtr (32 + p)) &&& 0xC0) == 0x80 then
    utf8SkipContBack strPtr start (p - 1)
  else
    pure p

private partial def utf8PrevNLoop (strPtr start p n : UInt64) : BaseIO UInt64 := do
  if n == 0 || p <= start then pure p
  else
    let p1 ← utf8SkipContBack strPtr start (p - 1)
    utf8PrevNLoop strPtr start p1 (n - 1)

-- Borrowed `slicePtr`, owned `pos`, owned `n`
@[export l_String_Slice_Pos_prevn]
def slicePosPrevn (slicePtr : UInt64) (pos n : Nat) : BaseIO Nat := do
  let strPtr ← hwLoad64 slicePtr 8
  let s0 := unboxNat (← hwLoad64 slicePtr 16)
  let e0 := unboxNat (← hwLoad64 slicePtr 24)
  let maxB0 ← hwLoad64 strPtr 8
  let maxB := if maxB0 > 0 then maxB0 - 1 else 0
  let stop := if e0 > maxB then maxB else e0
  let start := if s0 > stop then stop else s0
  let abs0 := let p := start + pos.toUInt64; if p > stop then stop else p
  let abs1 ← utf8PrevNLoop strPtr start abs0 n.toUInt64
  pure (abs1 - start).toNat

-- Borrowed `slicePtr`, owned `pos`
@[export l_String_Slice_Pos_skipWhile___at___00String_Slice_trimLeft_spec__0]
def sliceSkipWhileTrimLeft (slicePtr : UInt64) (pos : Nat) : BaseIO Nat := do
  let strPtr ← hwLoad64 slicePtr 8
  let start := unboxNat (← hwLoad64 slicePtr 16)
  let e0 := unboxNat (← hwLoad64 slicePtr 24)
  let maxB0 ← hwLoad64 strPtr 8
  let maxB := if maxB0 > 0 then maxB0 - 1 else 0
  let stop := if e0 > maxB then maxB else e0
  let p1 ← skipWsFwd strPtr (start + pos.toUInt64) stop
  pure (p1 - start).toNat

-- Borrowed `slicePtr`, borrowed `bPtr`, borrowed `ePtr`
@[export l_String_Slice_subslice_x21]
def sliceSubslice! (slicePtr bPtr ePtr : UInt64) : BaseIO UInt64 := do
  let strPtr ← hwLoad64 slicePtr 8
  let start := unboxNat (← hwLoad64 slicePtr 16)
  let stop := unboxNat (← hwLoad64 slicePtr 24)
  let nb0 := start + unboxNat bPtr
  let ne0 := start + unboxNat ePtr
  let nb := if nb0 > stop then stop else nb0
  let ne1 := if ne0 > stop then stop else ne0
  let ne := if ne1 < nb then nb else ne1
  rawInc strPtr
  let out ← allocCtorRaw 0 3 0
  hwStore64 out 8 strPtr
  hwStore64 out 16 (boxNat nb)
  hwStore64 out 24 (boxNat ne)
  pure out

private partial def parseDecLoop (strPtr i stop acc : UInt64) : BaseIO (Option Nat) := do
  if i < stop then
    let c ← hwLoad8 strPtr (32 + i)
    if c < 48 || c > 57 then pure none
    else parseDecLoop strPtr (i + 1) stop (acc * 10 + (c - 48).toUInt64)
  else
    pure (some acc.toNat)

-- Borrowed `slicePtr`
@[export l_String_Slice_toNat_x3f]
def sliceToNat? (slicePtr : UInt64) : BaseIO (Option Nat) := do
  let strPtr ← hwLoad64 slicePtr 8
  let start := unboxNat (← hwLoad64 slicePtr 16)
  let e0 := unboxNat (← hwLoad64 slicePtr 24)
  let maxB0 ← hwLoad64 strPtr 8
  let maxB := if maxB0 > 0 then maxB0 - 1 else 0
  let stop := if e0 > maxB then maxB else e0
  if start >= stop then pure none
  else parseDecLoop strPtr start stop 0

-- Borrowed `slicePtr`
@[export l_String_Slice_toNat_x21]
def sliceToNat! (slicePtr : UInt64) : BaseIO Nat := do
  match ← sliceToNat? slicePtr with
  | some v => pure v
  | none => pure 0

-- Owned `i`, owned `s` (uppercases ASCII lowercase chars from byte offset `i`)
private partial def uriUpperLoop (sPtr pos len k : UInt64) (acc : List Char) : BaseIO String := do
  if k < len then
    let b ← hwLoad8 sPtr (32 + k)
    let c := if k >= pos && b >= 97 && b <= 122 then b - 32 else b
    uriUpperLoop sPtr pos len (k + 1) (Char.ofNat c.toNat :: acc)
  else
    pure (String.ofList (listRevGo acc []))

@[export l_String_mapAux___at___00__private_Init_System_Uri_0__System_Uri_UriEscape_uriEscapeAsciiChar_uInt8ToHex_spec__0]
def uriToHexUpper (i : Nat) (s : String) : BaseIO String := do
  let bs := s.toUTF8
  let pos := i
  if pos >= bs.size then return s
  let mut chars : List Char := []
  for idx in [:bs.size] do
    let k := bs.size - 1 - idx
    let b := bs.get! k
    let c := if k >= pos && b >= 97 && b <= 122 then b - 32 else b
    chars := Char.ofNat c.toNat :: chars
  pure (String.ofList chars)

@[export lean_string_to_utf8]
def stringToUtf8Owned (s : String) : ByteArray :=
  miniStringToUtf8Borrowed s

@[export l_instDecidableEqString]
def decEqStr (aPtr bPtr : UInt64) : BaseIO Bool :=
  stringDecEqPtr aPtr bPtr

@[export l_Char_instDecidableLe]
def charDecLe (a b : UInt32) : Bool :=
  a <= b

private partial def decodeUtf8Chars (sPtr pos len : UInt64) (rev : List Char) : BaseIO (List Char) := do
  if pos >= len then
    pure (listRevGo rev [])
  else
    let b0 ← hwLoad8 sPtr (32 + pos)
    if b0 < 0x80 then
      decodeUtf8Chars sPtr (pos + 1) len (Char.ofNat b0.toNat :: rev)
    else if (b0 &&& 0xE0) == 0xC0 && pos + 1 < len then
      let b1 ← hwLoad8 sPtr (32 + pos + 1)
      let cp := ((b0 &&& 0x1F).toNat <<< 6) ||| (b1 &&& 0x3F).toNat
      decodeUtf8Chars sPtr (pos + 2) len (Char.ofNat cp :: rev)
    else if (b0 &&& 0xF0) == 0xE0 && pos + 2 < len then
      let b1 ← hwLoad8 sPtr (32 + pos + 1)
      let b2 ← hwLoad8 sPtr (32 + pos + 2)
      let cp := ((b0 &&& 0x0F).toNat <<< 12) ||| ((b1 &&& 0x3F).toNat <<< 6) ||| (b2 &&& 0x3F).toNat
      decodeUtf8Chars sPtr (pos + 3) len (Char.ofNat cp :: rev)
    else if (b0 &&& 0xF8) == 0xF0 && pos + 3 < len then
      let b1 ← hwLoad8 sPtr (32 + pos + 1)
      let b2 ← hwLoad8 sPtr (32 + pos + 2)
      let b3 ← hwLoad8 sPtr (32 + pos + 3)
      let cp := ((b0 &&& 0x07).toNat <<< 18) ||| ((b1 &&& 0x3F).toNat <<< 12) ||| ((b2 &&& 0x3F).toNat <<< 6) ||| (b3 &&& 0x3F).toNat
      decodeUtf8Chars sPtr (pos + 4) len (Char.ofNat cp :: rev)
    else
      decodeUtf8Chars sPtr (pos + 1) len (Char.ofNat b0.toNat :: rev)

-- Borrowed `b_lean_obj_arg sPtr`
@[export l_String_toListImpl]
def stringToListImpl (sPtr : UInt64) : BaseIO (List Char) := do
  let sz ← hwLoad64 sPtr 8
  let len := if sz > 0 then sz - 1 else 0
  decodeUtf8Chars sPtr 0 len []

-- Borrowed `aPtr`, borrowed `bPtr` (`Option Nat` BEq specialization)
@[export l_instBEqOption_beq___at___00Lean_Grind_instBEqConfig_beq_spec__0]
def optNatBeq (aPtr bPtr : UInt64) : BaseIO Bool := do
  let aNone := (aPtr &&& 1) != 0
  let bNone := (bPtr &&& 1) != 0
  if aNone && bNone then pure true
  else if aNone || bNone then pure false
  else
    let av ← hwLoad64 aPtr 8
    let bv ← hwLoad64 bPtr 8
    pure (unboxNat av == unboxNat bv)

@[export l_mkPanicMessageWithDecl]
def mkPanicMessageWithDecl (_mod _decl : String) (_line _col : Nat) (_msg : String) : String :=
  ""

@[export l_panic___at___00System_Uri_UriEscape_decodeUri_spec__1]
def panicEmptyString (_msg : String) : String :=
  ""

private def zipWithTrGo (f : Option Unit → Option Unit → Option Unit) :
    List (Option Unit) → List (Option Unit) → List (Option Unit) → List (Option Unit)
  | a :: as, b :: bs, acc => zipWithTrGo f as bs (f a b :: acc)
  | _, _, acc => listRevGo acc []

@[export l___private_Init_Data_List_Impl_0__List_zipWithTR_go___redArg]
def listZipWithTrGo (f : Option Unit → Option Unit → Option Unit)
    (xs ys acc : List (Option Unit)) : List (Option Unit) :=
  zipWithTrGo f xs ys acc

@[export initialize_winnow__el1_Winnow_IO_Base]
def initWinnowIoBase (_builtin : UInt8) : IO Unit := pure ()

@[export initialize_winnow__el1_Winnow_IO_Transport]
def initWinnowIoTransport (_builtin : UInt8) : IO Unit := pure ()

end WinnowEl1.InitRt
