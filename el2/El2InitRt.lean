/-! Pure Lean 4 Minimal `Init` Runtime Helpers for Freestanding `silo-el2` (Zero `libInit.a`).

    Replaces the small `Init` / `Mini/Array` callback functions previously provided by
    `ln_unikernel_rt.c` / `el2ZeroCRtModule`. Borrowed (`b_lean_obj_arg`) parameters use
    raw `UInt64` object addresses so Lean's `@[export]` owned-param convention never emits
    spurious `lean_dec` calls on borrowed arguments. Compiled directly by `lean-silicon`. -/

set_option compiler.extract_closed false

namespace SiloEl2.InitRt

@[extern "__ls_load_u64"]
private opaque hwLoad64 (pa off : UInt64) : BaseIO UInt64

@[extern "lean_string_of_usize"]
private opaque stringOfUSize (n : USize) : String

@[extern "lean_string_dec_eq"]
private opaque stringDecEqPtr (a b : UInt64) : BaseIO Bool

@[extern "lean_mk_string_from_bytes"]
private opaque mkStringFromBytes (ptr sz : UInt64) : BaseIO String

@[extern "mini_string_to_utf8_borrowed"]
private opaque miniStringToUtf8Borrowed (s : @& String) : ByteArray

@[extern "__ls_trap"]
private opaque hwTrap : BaseIO Unit

@[extern "el2_fatal_halt"]
private opaque extFatalHaltU64 (defVal : UInt64) : UInt64

@[export lean_initialize_runtime_module]
def initRuntimeModule : BaseIO Unit := pure ()

@[export lean_initialize]
def initLean : BaseIO Unit := pure ()

@[export initialize_Init]
def initInit (_builtin : UInt8) : IO Unit := pure ()

@[export initialize_Init_System_Volatile]
def initInitSystemVolatile (_builtin : UInt8) : IO Unit := pure ()

@[export initialize_Init_Data_MutByteSlice]
def initInitDataMutByteSlice (_builtin : UInt8) : IO Unit := pure ()

@[export initialize_Init_Data_ByteSpan]
def initInitDataByteSpan (_builtin : UInt8) : IO Unit := pure ()

@[export initialize_Init_Data_DmaBuf]
def initInitDataDmaBuf (_builtin : UInt8) : IO Unit := pure ()

@[export lean_panic_fn]
def panicFn (defVal _msg : UInt64) : BaseIO UInt64 := do
  hwTrap
  pure (extFatalHaltU64 defVal)

-- Borrowed `b_lean_obj_arg n` (63-bit tagged small Nat)
@[export l_Char_ofNat]
def charOfNat (nPtr : UInt64) : UInt32 :=
  let cp := (nPtr >>> 1).toUInt32
  if cp > 0x10FFFF || (cp >= 0xD800 && cp <= 0xDFFF) then 0 else cp

-- Owned `lean_obj_arg n`
@[export l_Nat_reprFast]
def natReprFast (n : Nat) : String :=
  stringOfUSize n.toUSize

private def listRevGo {α : Type} : List α → List α → List α
  | [], acc => acc
  | h :: t, acc => listRevGo t (h :: acc)

-- Owned `lean_obj_arg xs` (`Option Unit` is an inhabited boxed `lean_object*`)
@[export l_List_reverse___redArg]
def listReverse (xs : List (Option Unit)) : List (Option Unit) :=
  listRevGo xs []

-- Owned `lean_obj_arg xs`, `lean_obj_arg ys`
@[export l_List_appendTR___redArg]
def listAppend (xs ys : List (Option Unit)) : List (Option Unit) :=
  listRevGo (listRevGo xs []) ys

private partial def listLenPtrLoop (cur acc : UInt64) : BaseIO UInt64 := do
  if (cur &&& 1) == 0 then
    let nxt ← hwLoad64 cur 16
    listLenPtrLoop nxt (acc + 1)
  else
    pure ((acc <<< 1) ||| 1)

-- Borrowed `b_lean_obj_arg xs` -> returns tagged small Nat
@[export l_List_lengthTR___redArg]
def listLength (xsPtr : UInt64) : BaseIO UInt64 :=
  listLenPtrLoop xsPtr 0

-- Borrowed `b_lean_obj_arg xs`
@[export l_List_isEmpty___redArg]
def listIsEmpty (xsPtr : UInt64) : Bool :=
  (xsPtr &&& 1) != 0

private def intercalateGo (sep : String) : List String → String → String
  | [], acc => acc
  | h :: t, acc => intercalateGo sep t (acc ++ sep ++ h)

-- Borrowed `b_lean_obj_arg sep`, owned `lean_obj_arg xs`
@[export l_String_intercalate]
def stringIntercalate (sepPtr : UInt64) (xs : List String) : BaseIO String := do
  match xs with
  | [] => pure ""
  | [h] => pure h
  | h :: t =>
    let sepSz ← hwLoad64 sepPtr 8
    let sepCopy ← mkStringFromBytes (sepPtr + 32) (sepSz - 1)
    pure (intercalateGo sepCopy t h)

@[export l_instDecidableEqUInt8]  def decEqU8  (a b : UInt8)  : Bool := a == b
@[export l_instDecidableEqUInt16] def decEqU16 (a b : UInt16) : Bool := a == b
@[export l_instDecidableEqUInt32] def decEqU32 (a b : UInt32) : Bool := a == b
@[export l_instDecidableEqUInt64] def decEqU64 (a b : UInt64) : Bool := a == b
@[export l_instDecidableEqUSize]  def decEqUSz (a b : USize)  : Bool := a == b

-- Borrowed `b_lean_obj_arg a`, `b_lean_obj_arg b`
@[export l_instDecidableEqString]
def decEqStr (aPtr bPtr : UInt64) : BaseIO Bool :=
  stringDecEqPtr aPtr bPtr

@[export l_Bool_repr___redArg]
def boolRepr (b : Bool) : String := if b then "true" else "false"

@[export l_String_quote]
def stringQuote (s : String) : String := s

-- Owned `lean_obj_arg f`, borrowed `b_lean_obj_arg prec`
@[export l_Repr_addAppParen]
def reprAddAppParen (f : Option Unit) (_precPtr : UInt64) : Option Unit := f

/-! ## `Mini/Array` Callbacks (`lean_array_to_list_impl`, `lean_list_to_array`) -/

private def arrToListGo (a : Array (Option Unit)) : Nat → List (Option Unit) → List (Option Unit)
  | 0, acc => acc
  | i + 1, acc =>
    if h : i < a.size then
      arrToListGo a i (a[i] :: acc)
    else
      acc

-- Called by `Mini/Array`: `lean_array_to_list_impl(1, a)` (owned `a`)
@[export lean_array_to_list_impl]
def arrayToListImpl (_type : UInt64) (a : Array (Option Unit)) : List (Option Unit) :=
  arrToListGo a a.size []

private def listLenOwned : List (Option Unit) → Nat → Nat
  | [], acc => acc
  | _ :: t, acc => listLenOwned t (acc + 1)

private def listToArrGo : List (Option Unit) → Array (Option Unit) → Array (Option Unit)
  | [], acc => acc
  | h :: t, acc => listToArrGo t (acc.push h)

-- Called by `Mini/Array`: `lean_list_to_array(1, xs)` (owned `xs`)
@[export lean_list_to_array]
def listToArray (_type : UInt64) (xs : List (Option Unit)) : Array (Option Unit) :=
  listToArrGo xs (Array.mkEmpty (listLenOwned xs 0))

-- Owned `lean_obj_arg s` (`String.toUTF8` in Lean 4.38): `mini_string.o` borrows `s`,
-- and Lean's `@[export]` owned-parameter convention emits `lean_dec_ref(s)` after copying.
@[export lean_string_to_utf8]
def stringToUtf8Owned (s : String) : ByteArray :=
  miniStringToUtf8Borrowed s

/-! ## Helpers the Bitcoin curve code (`Secp`, `SecpCt`) needs from `Init` -/

@[extern "__ls_load_u8"]
private opaque hwLoad8 (pa off : UInt64) : BaseIO UInt8

private partial def extractGo (src i e : UInt64) (out : ByteArray) : BaseIO ByteArray := do
  if i < e then
    extractGo src (i + 1) e (out.push (← hwLoad8 src (24 + i)))
  else
    pure out

-- Borrowed array and bounds. A bound too large to be a small `Nat` is a pointer, not a tagged number: it is
-- past the end of any array.
@[export l_ByteArray_extract]
def byteArrayExtract (aPtr bPtr ePtr : UInt64) : BaseIO ByteArray := do
  let sz ← hwLoad64 aPtr 8
  let bound (p : UInt64) : UInt64 := if (p &&& 1) == 1 && (p >>> 1) < sz then p >>> 1 else sz
  let b := bound bPtr
  let e := bound ePtr
  extractGo aPtr b e (ByteArray.emptyWithCapacity (if e > b then (e - b).toNat else 0))

-- Only for powers that stay a small `Nat` (SHA-256's padding uses `2 ^ 56` at most); anything else stops.
@[extern "lean_internal_panic_overflow"]
private opaque stopOverflow : BaseIO UInt64

private partial def powGo (base n acc : UInt64) : BaseIO UInt64 := do
  if n == 0 then pure acc
  else if base != 0 && acc > 0x3FFFFFFFFFFFFFFF / base then stopOverflow
  else powGo base (n - 1) (acc * base)

@[export lean_nat_pow]
def natPow (basePtr expPtr : UInt64) : BaseIO UInt64 := do
  if (basePtr &&& expPtr &&& 1) == 0 then stopOverflow
  else pure (((← powGo (basePtr >>> 1) (expPtr >>> 1) 1) <<< 1) ||| 1)

end SiloEl2.InitRt
