import Lean.Data.Json.Basic

/-! Pure Lean 4 Zero-C `Init` & `Lean.Json` Runtime Completion for MailVault v3 EL1.

    Compiled directly to ARM64 ELF64 by `lean-silicon` (`--no-main --no-init`).
    Replaces every single `Init`/`Std`/`Lean.Json` shim previously in `mailvault_rt_extra.c`.
    Every parameter's owned vs borrowed (`b_lean_obj_arg`) convention matches Lean 4.35.0's
    `Lean.IR.declMapExt` verbatim, using `borrowAs` (`m_rc` balanced inc/dec) on borrowed
    object parameters so zero manual pointer fiddling or refcount drift can occur. -/

set_option compiler.extract_closed false

namespace MailVaultEl1.InitRt

open Lean

@[extern "__ls_vload_u32"]  private opaque hwVLoad32  (pa off : UInt64) : BaseIO UInt32
@[extern "__ls_vstore_u32"] private opaque hwVStore32 (pa off : UInt64) (v : UInt32) : BaseIO Unit
@[extern "mv_raw_id_obj"]   private opaque rawToObj   (α : Type) [Nonempty α] (p : UInt64) : BaseIO α

@[extern "lean_string_of_usize"]    private opaque stringOfUSize (n : USize) : String
@[extern "lean_string_dec_eq"]      private opaque strDecEqRaw   (a b : @& String) : Bool
@[extern "lean_string_lt"]          private opaque strLtRaw      (a b : @& String) : Bool
@[extern "lean_string_utf8_extract"] private opaque strUtf8Extract (s : @& String) (b e : @& Nat) : String
@[extern "lean_string_from_utf8_unchecked"] private opaque strFromUtf8Unchecked (b : ByteArray) : String

@[inline] private def borrowAs (α : Type) [Nonempty α] (p : UInt64) : BaseIO α := do
  if (p &&& 1) == 0 && p != 0 then
    let rc ← hwVLoad32 p 0
    if rc != 0 && rc < 0x80000000 then
      hwVStore32 p 0 (rc + 1)
  rawToObj α p

/-! ## 1. Runtime & Module Initializer Hooks -/

@[export lean_initialize_runtime_module] def initRuntimeMod : BaseIO Unit := pure ()
@[export lean_initialize]                def initLean       : BaseIO Unit := pure ()
@[export initialize_Init]                def initInit       (_b : UInt8) : IO Unit := pure ()
@[export initialize_Lean_Data_Json]      def initLeanJson   (_b : UInt8) : IO Unit := pure ()
@[export initialize_Std_Data_HashMap]    def initStdHashMap (_b : UInt8) : IO Unit := pure ()
@[export initialize_Std_Data_HashSet]    def initStdHashSet (_b : UInt8) : IO Unit := pure ()
@[export initialize_Std_Sync_Mutex]      def initStdMutex   (_b : UInt8) : IO Unit := pure ()
@[export initialize_mailvault__el1_LeanNative_CmdCli]
def initCmdCli (_b : UInt8) : IO Unit := pure ()

@[extern "rt_stop_panic"]
private opaque extRtStopPanic (defVal : Option Unit) : Option Unit

@[export lean_panic_fn]
def panicFn (defVal : Option Unit) (_msg : String) : Option Unit := extRtStopPanic defVal

@[export l_outOfBounds___redArg]
def outOfBounds (defPtr : UInt64) : BaseIO (Option Unit) := do
  return extRtStopPanic (← borrowAs (Option Unit) defPtr)

/-! ## 2. `Mini/Array` Callbacks & Array Helpers -/

private def arrToListGo (a : Array (Option Unit)) : Nat → List (Option Unit) → List (Option Unit)
  | 0, acc => acc
  | i + 1, acc =>
    if h : i < a.size then arrToListGo a i (a[i] :: acc)
    else acc

@[export lean_array_to_list_impl]
def arrayToListImpl (_type : UInt64) (a : Array (Option Unit)) : List (Option Unit) :=
  arrToListGo a a.size []

private def listLenGo {α : Type} : List α → Nat → Nat
  | [], acc => acc
  | _ :: t, acc => listLenGo t (acc + 1)

private def listToArrGo : List (Option Unit) → Array (Option Unit) → Array (Option Unit)
  | [], acc => acc
  | h :: t, acc => listToArrGo t (acc.push h)

@[export lean_list_to_array]
def listToArray (_type : UInt64) (xs : List (Option Unit)) : Array (Option Unit) :=
  listToArrGo xs (Array.mkEmpty (listLenGo xs 0))

private partial def arrayAppendGo (dst src : Array (Option Unit)) (i : Nat) : Array (Option Unit) :=
  if h : i < src.size then
    arrayAppendGo (dst.push src[i]) src (i + 1)
  else dst

-- IR: ((obj), (@& obj)) -> obj
@[export l_Array_append___redArg]
def arrayAppend (a1 : Array (Option Unit)) (a2Ptr : UInt64) : BaseIO (Array (Option Unit)) := do
  let a2 ← borrowAs (Array (Option Unit)) a2Ptr
  pure (arrayAppendGo a1 a2 0)

private partial def arrayExtractGo (src dst : Array (Option Unit)) (i stop : Nat) : Array (Option Unit) :=
  if h : i < stop then
    if h2 : i < src.size then
      arrayExtractGo src (dst.push src[i]) (i + 1) stop
    else dst
  else dst

-- IR: ((@& obj), (tobj), (tobj)) -> obj
@[export l_Array_extract___redArg]
def arrayExtract (aPtr : UInt64) (b e : Nat) : BaseIO (Array (Option Unit)) := do
  let a ← borrowAs (Array (Option Unit)) aPtr
  let stop := if e > a.size then a.size else e
  let start := if b > stop then stop else b
  pure (arrayExtractGo a (Array.mkEmpty (stop - start)) start stop)

private partial def arrayRangeGo (i n : Nat) (acc : Array Nat) : Array Nat :=
  if i < n then arrayRangeGo (i + 1) n (acc.push i) else acc

-- IR: ((tobj)) -> obj
@[export l_Array_range]
def arrayRange (n : Nat) : Array Nat :=
  arrayRangeGo 0 n (Array.mkEmpty n)

/-! ## 3. ByteArray Helpers -/

private partial def baExtractGo (a out : ByteArray) (i stop : Nat) : ByteArray :=
  if i < stop then baExtractGo a (out.push (a.get! i)) (i + 1) stop
  else out

-- IR: ((@& obj), (tobj), (@& tobj)) -> obj
@[export l_ByteArray_extract]
def byteArrayExtract (aPtr : UInt64) (b : Nat) (ePtr : UInt64) : BaseIO ByteArray := do
  let a ← borrowAs ByteArray aPtr
  let e ← borrowAs Nat ePtr
  let stop := if e > a.size then a.size else e
  let start := if b > stop then stop else b
  pure (baExtractGo a (ByteArray.emptyWithCapacity (stop - start)) start stop)

-- IR: ((@& obj)) -> u8
@[export l_ByteArray_isEmpty]
def byteArrayIsEmpty (aPtr : UInt64) : BaseIO Bool := do
  let a ← borrowAs ByteArray aPtr
  pure (a.size == 0)

private def baToListGo (a : ByteArray) : Nat → List UInt8 → List UInt8
  | 0, acc => acc
  | i + 1, acc => baToListGo a i (a.get! i :: acc)

-- IR: ((@& obj)) -> tobj
@[export l_ByteArray_toList]
def byteArrayToList (aPtr : UInt64) : BaseIO (List UInt8) := do
  let a ← borrowAs ByteArray aPtr
  pure (baToListGo a a.size [])

/-! ## 4. List Helpers -/

private def listRevGo {α : Type} : List α → List α → List α
  | [], acc => acc
  | h :: t, acc => listRevGo t (h :: acc)

-- IR: ((tobj)) -> tobj
@[export l_List_reverse___redArg]
def listReverse (xs : List (Option Unit)) : List (Option Unit) :=
  listRevGo xs []

-- IR: ((tobj), (tobj)) -> tobj
@[export l_List_appendTR___redArg]
def listAppend (xs ys : List (Option Unit)) : List (Option Unit) :=
  listRevGo (listRevGo xs []) ys

-- IR: ((@& tobj)) -> tobj
@[export l_List_lengthTR___redArg]
def listLength (xsPtr : UInt64) : BaseIO Nat := do
  let xs ← borrowAs (List (Option Unit)) xsPtr
  pure (listLenGo xs 0)

-- IR: ((@& tobj)) -> u8
@[export l_List_isEmpty___redArg]
def listIsEmpty (xsPtr : UInt64) : Bool :=
  (xsPtr &&& 1) != 0

-- IR: ((@& tobj)) -> tobj
@[export l_List_head_x3f___redArg]
def listHead? (xsPtr : UInt64) : BaseIO (Option (Option Unit)) := do
  let xs ← borrowAs (List (Option Unit)) xsPtr
  pure (match xs with | [] => none | h :: _ => some h)

private def listGetLastOptGo {α : Type} : List α → Option α
  | [] => none
  | [x] => some x
  | _ :: t => listGetLastOptGo t

-- IR: ((@& tobj)) -> tobj
@[export l_List_getLast_x3f___redArg]
def listGetLast? (xsPtr : UInt64) : BaseIO (Option (Option Unit)) := do
  let xs ← borrowAs (List (Option Unit)) xsPtr
  pure (listGetLastOptGo xs)

-- IR: ((@& tobj), (@& tobj)) -> tobj
@[export l_List_getLastD___redArg]
def listGetLastD (xsPtr defPtr : UInt64) : BaseIO (Option Unit) := do
  let xs ← borrowAs (List (Option Unit)) xsPtr
  match listGetLastOptGo xs with
  | some v => pure v
  | none => borrowAs (Option Unit) defPtr

private def listGetOptGo {α : Type} : List α → Nat → Option α
  | [], _ => none
  | h :: _, 0 => some h
  | _ :: t, i + 1 => listGetOptGo t i

-- IR: ((@& tobj), (tobj)) -> tobj
@[export l_List_get_x3fInternal___redArg]
def listGet?Internal (xsPtr : UInt64) (idx : Nat) : BaseIO (Option (Option Unit)) := do
  let xs ← borrowAs (List (Option Unit)) xsPtr
  pure (listGetOptGo xs idx)

-- IR: ((@& tobj), (tobj), (@& tobj)) -> tobj
@[export l_List_getD___redArg]
def listGetD (xsPtr : UInt64) (idx : Nat) (defPtr : UInt64) : BaseIO (Option Unit) := do
  let xs ← borrowAs (List (Option Unit)) xsPtr
  match listGetOptGo xs idx with
  | some v => pure v
  | none => borrowAs (Option Unit) defPtr

private def listDropGo {α : Type} : Nat → List α → List α
  | 0, xs => xs
  | _, [] => []
  | n + 1, _ :: t => listDropGo n t

-- IR: ((tobj), (@& tobj)) -> tobj
@[export l_List_drop___redArg]
def listDrop (n : Nat) (xsPtr : UInt64) : BaseIO (List (Option Unit)) := do
  let xs ← borrowAs (List (Option Unit)) xsPtr
  pure (listDropGo n xs)

private def listRangeGo : Nat → List Nat → List Nat
  | 0, acc => acc
  | i + 1, acc => listRangeGo i (i :: acc)

-- IR: ((tobj)) -> tobj
@[export l_List_range]
def listRange (n : Nat) : List Nat :=
  listRangeGo n []

private def listRepGo {α : Type} (v : α) : Nat → List α → List α
  | 0, acc => acc
  | n + 1, acc => listRepGo v n (v :: acc)

-- IR: ((tobj), (tobj)) -> tobj
@[export l_List_replicateTR___redArg]
def listReplicate (n : Nat) (v : Option Unit) : List (Option Unit) :=
  listRepGo v n []

private def listZipIdxGo : List (Option Unit) → Nat → List (Option Unit × Nat) → List (Option Unit × Nat)
  | [], _, acc => listRevGo acc []
  | h :: t, i, acc => listZipIdxGo t (i + 1) ((h, i) :: acc)

-- IR: ((tobj), (@& tobj)) -> tobj
@[export l_List_zipIdxTR___redArg]
def listZipIdx (xs : List (Option Unit)) (startPtr : UInt64) : BaseIO (List (Option Unit × Nat)) := do
  let start ← borrowAs Nat startPtr
  pure (listZipIdxGo xs start [])

private def listIntersperseGo (sep : Option Unit) : List (Option Unit) → List (Option Unit) → List (Option Unit)
  | [], acc => listRevGo acc []
  | [x], acc => listRevGo (x :: acc) []
  | x :: t, acc => listIntersperseGo sep t (sep :: x :: acc)

-- IR: ((tobj), (tobj)) -> tobj
@[export l_List_intersperseTR___redArg]
def listIntersperse (sep : Option Unit) (xs : List (Option Unit)) : List (Option Unit) :=
  match xs with
  | [] => []
  | [x] => [x]
  | _ => listIntersperseGo sep xs []

private partial def anyInArray (eqFn : Option Unit → Option Unit → Bool) (a : Array (Option Unit)) (h : Option Unit) (i : Nat) : Bool :=
  if hi : i < a.size then
    if eqFn a[i] h then true else anyInArray eqFn a h (i + 1)
  else false

private partial def eraseDupsGo (eqFn : Option Unit → Option Unit → Bool) :
    List (Option Unit) → Array (Option Unit) → List (Option Unit)
  | [], kept => arrToListGo kept kept.size []
  | h :: t, kept =>
    if anyInArray eqFn kept h 0 then eraseDupsGo eqFn t kept
    else eraseDupsGo eqFn t (kept.push h)

-- IR: ((obj), (tobj)) -> tobj
@[export l_List_eraseDupsBy___redArg]
def listEraseDupsBy (eqFn : Option Unit → Option Unit → Bool) (xs : List (Option Unit)) : List (Option Unit) :=
  eraseDupsGo eqFn xs (Array.mkEmpty 8)

-- IR: ((obj), (tobj)) -> obj
@[export l_List_foldl___at___00Array_appendList_spec__0___redArg]
def arrayAppendListFoldl (arr : Array (Option Unit)) (xs : List (Option Unit)) : Array (Option Unit) :=
  listToArrGo xs arr

private def listTakeGo (fullPtr : UInt64) : List (Option Unit) → Nat → Array (Option Unit) → BaseIO (List (Option Unit))
  | _, 0, acc => pure (arrToListGo acc acc.size [])
  | [], _ + 1, _ => borrowAs (List (Option Unit)) fullPtr
  | h :: t, n + 1, acc => listTakeGo fullPtr t n (acc.push h)

-- IR: ((@& tobj), (tobj), (tobj), (obj)) -> tobj
@[export l___private_Init_Data_List_Impl_0__List_takeTR_go___redArg]
def listTakeTRGo (fullPtr : UInt64) (xs : List (Option Unit)) (n : Nat) (acc : Array (Option Unit)) : BaseIO (List (Option Unit)) :=
  listTakeGo fullPtr xs n acc

private def listStrBeqGo : List String → List String → Bool
  | [], [] => true
  | a :: ta, b :: tb => if strDecEqRaw a b then listStrBeqGo ta tb else false
  | _, _ => false

@[export l_List_beq___at___00Lean_Syntax_instBEqPreresolved_beq_spec__0]
def listStrBeq (aPtr bPtr : UInt64) : BaseIO Bool := do
  let a ← borrowAs (List String) aPtr
  let b ← borrowAs (List String) bPtr
  pure (listStrBeqGo a b)

private def listNatElemGo (x : Nat) : List Nat → Bool
  | [] => false
  | h :: t => if h == x then true else listNatElemGo x t

@[export l_List_elem___at___00Lean_Meta_Occurrences_contains_spec__0]
def listNatElem (aPtr xsPtr : UInt64) : BaseIO Bool := do
  let a ← borrowAs Nat aPtr
  let xs ← borrowAs (List Nat) xsPtr
  pure (listNatElemGo a xs)

private def listCharElemGo (c : Char) : List Char → Bool
  | [] => false
  | h :: t => if h.val == c.val then true else listCharElemGo c t

@[export l_List_elem___at___00System_Uri_UriEscape_uriEscapeAsciiChar_spec__1]
def listCharElem (c : UInt32) (xsPtr : UInt64) : BaseIO Bool := do
  let xs ← borrowAs (List Char) xsPtr
  pure (listCharElemGo (Char.ofNat c.toNat) xs)

@[export l_Option_instBEq_beq___at___00System_FilePath_isAbsolute_spec__1]
def optionCharBeq (aPtr bPtr : UInt64) : BaseIO Bool := do
  let a ← borrowAs (Option Char) aPtr
  let b ← borrowAs (Option Char) bPtr
  pure (match a, b with
    | none, none => true
    | some ca, some cb => ca.val == cb.val
    | _, _ => false)

/-! ## 5. Char, Nat & Int Helpers -/

-- IR: ((@& tobj)) -> u32
@[export l_Char_ofNat]
def charOfNat (nPtr : UInt64) : BaseIO UInt32 := do
  let n ← borrowAs Nat nPtr
  if n <= 0x10FFFF && !(n >= 0xD800 && n <= 0xDFFF) then pure n.toUInt32
  else pure 0

-- IR: ((u32)) -> tobj
@[export l_Char_utf8Size]
def charUtf8Size (c : UInt32) : Nat :=
  if c <= 0x7F then 1
  else if c <= 0x7FF then 2
  else if c <= 0xFFFF then 3
  else 4

private def digitChar (d : Nat) : Char :=
  if d < 10 then Char.ofNat (48 + d)
  else Char.ofNat (87 + d)

private partial def natToDigitsGo (base n : Nat) (acc : List Char) : List Char :=
  if n < base then digitChar n :: acc
  else natToDigitsGo base (n / base) (digitChar (n % base) :: acc)

-- IR: ((@& tobj), (tobj)) -> tobj
@[export l_Nat_toDigits]
def natToDigits (basePtr : UInt64) (n : Nat) : BaseIO (List Char) := do
  let baseRaw ← borrowAs Nat basePtr
  let base := if baseRaw < 2 || baseRaw > 36 then 10 else baseRaw
  pure (natToDigitsGo base n [])

-- IR: ((tobj)) -> obj
@[export l_Nat_reprFast]
def natReprFast (n : Nat) : String :=
  if n < 0xFFFFFFFFFFFFFFFF then stringOfUSize n.toUSize
  else String.ofList (natToDigitsGo 10 n [])

-- IR: ((@& tobj)) -> obj
@[export l_Int_repr]
def intRepr (aPtr : UInt64) : BaseIO String := do
  let a ← borrowAs Int aPtr
  match a with
  | Int.ofNat n => pure (natReprFast n)
  | Int.negSucc n => pure ("-" ++ natReprFast (n + 1))

-- IR: ((@& tobj)) -> tobj
@[export l_Int_toNat]
def intToNat (aPtr : UInt64) : BaseIO Nat := do
  let a ← borrowAs Int aPtr
  match a with
  | Int.ofNat n => pure n
  | Int.negSucc _ => pure 0

-- Floor division (`Int.fdiv`) matching Lean 4 `Init.Data.Int.DivMod.Basic`
-- IR: ((@& tobj), (@& tobj)) -> tobj
@[export l_Int_fdiv]
def intFdiv (aPtr bPtr : UInt64) : BaseIO Int := do
  let a ← borrowAs Int aPtr
  let b ← borrowAs Int bPtr
  match a, b with
  | Int.ofNat 0, _ => pure 0
  | _, Int.ofNat 0 => pure 0
  | Int.ofNat m, Int.ofNat n => pure (Int.ofNat (m / n))
  | Int.ofNat m, Int.negSucc n => pure (-(Int.ofNat ((m - 1) / (n + 1) + 1)))
  | Int.negSucc m, Int.ofNat n => pure (-(Int.ofNat (m / n + 1)))
  | Int.negSucc m, Int.negSucc n => pure (Int.ofNat ((m + 1) / (n + 1)))

-- Floor remainder (`Int.fmod`) matching Lean 4 `Init.Data.Int.DivMod.Basic`
-- IR: ((@& tobj), (@& tobj)) -> tobj
@[export l_Int_fmod]
def intFmod (aPtr bPtr : UInt64) : BaseIO Int := do
  let a ← borrowAs Int aPtr
  let b ← borrowAs Int bPtr
  let q ← intFdiv aPtr bPtr
  pure (a - b * q)

/-! ## 6. String, UTF-8, `String.Slice` & `Lean.Name` Helpers -/

-- IR: ((obj), (obj)) -> tagged (boxed Bool: 0 -> lean_box(0), 1 -> lean_box(1))
@[export l_String_decEq___boxed]
def stringDecEqBoxed (a b : String) : Nat :=
  if strDecEqRaw a b then 1 else 0

-- IR: ((@& obj), (@& obj)) -> u8
@[export l_String_decLE]
def stringDecLE (aPtr bPtr : UInt64) : BaseIO Bool := do
  let a ← borrowAs String aPtr
  let b ← borrowAs String bPtr
  pure (strDecEqRaw a b || strLtRaw a b)

private def intercalateGo (sep : String) : List String → String → String
  | [], acc => acc
  | h :: t, acc => intercalateGo sep t (acc ++ sep ++ h)

-- IR: ((@& obj), (tobj)) -> obj
@[export l_String_intercalate]
def stringIntercalate (sepPtr : UInt64) (xs : List String) : BaseIO String := do
  let sep ← borrowAs String sepPtr
  match xs with
  | [] => pure ""
  | [h] => pure h
  | h :: t => pure (intercalateGo sep t h)

private partial def bytesMatchAt (hay needle : ByteArray) (pos j : Nat) : Bool :=
  if j < needle.size then
    if hay.get! (pos + j) == needle.get! j then bytesMatchAt hay needle pos (j + 1)
    else false
  else true

private partial def splitOnLoop (s : String) (hb nb : ByteArray) (start pos : Nat) (acc : List String) : List String :=
  if pos + nb.size <= hb.size then
    if bytesMatchAt hb nb pos 0 then
      let part := strUtf8Extract s start pos
      splitOnLoop s hb nb (pos + nb.size) (pos + nb.size) (part :: acc)
    else
      splitOnLoop s hb nb start (pos + 1) acc
  else
    let tail := strUtf8Extract s start hb.size
    listRevGo (tail :: acc) []

-- IR: ((@& obj), (@& obj), (tobj), (tobj), (tobj), (tobj)) -> tobj
@[export l_String_splitOnAux]
def stringSplitOnAux (sPtr sepPtr : UInt64) (b _i _j : Nat) (acc : List String) : BaseIO (List String) := do
  let s ← borrowAs String sPtr
  let sep ← borrowAs String sepPtr
  let nb := sep.toUTF8
  if nb.size == 0 then
    pure (s :: acc)
  else
    let hb := s.toUTF8
    let start := if b > hb.size then hb.size else b
    pure (splitOnLoop s hb nb start start acc)

-- Runtime-isomorphic representation of `String.Slice` (tag 0, 3 object fields: str, start, stop)
private structure RawSlice where
  str : String
  start : Nat
  stop : Nat
  deriving Nonempty

@[inline] private def isAsciiWs (b : UInt8) : Bool :=
  b == 0x20 || b == 0x09 || b == 0x0A || b == 0x0D

@[inline] private def utf8CharLenAt (bs : ByteArray) (pos stop : Nat) : Nat :=
  if pos >= stop then 0
  else
    let b0 := bs.get! pos
    if b0 < 0x80 then 1
    else if (b0 &&& 0xE0) == 0xC0 then if pos + 2 <= stop then 2 else stop - pos
    else if (b0 &&& 0xF0) == 0xE0 then if pos + 3 <= stop then 3 else stop - pos
    else if (b0 &&& 0xF8) == 0xF0 then if pos + 4 <= stop then 4 else stop - pos
    else 1

-- IR: ((@& obj), (@& obj), (@& obj)) -> obj
@[export lean_string_utf8_extract_fast]
def stringUtf8ExtractFast (sPtr bPtr ePtr : UInt64) : BaseIO String := do
  let s ← borrowAs String sPtr
  let b ← borrowAs Nat bPtr
  let e ← borrowAs Nat ePtr
  pure (strUtf8Extract s b e)

private def pushUtf8Cp (out : ByteArray) (cp : UInt32) : ByteArray :=
  if cp <= 0x7F then
    out.push cp.toUInt8
  else if cp <= 0x7FF then
    out.push ((0xC0 : UInt8) ||| (cp >>> 6).toUInt8)
       |>.push ((0x80 : UInt8) ||| (cp &&& 0x3F).toUInt8)
  else if cp <= 0xFFFF then
    out.push ((0xE0 : UInt8) ||| (cp >>> 12).toUInt8)
       |>.push ((0x80 : UInt8) ||| ((cp >>> 6) &&& 0x3F).toUInt8)
       |>.push ((0x80 : UInt8) ||| (cp &&& 0x3F).toUInt8)
  else
    out.push ((0xF0 : UInt8) ||| (cp >>> 18).toUInt8)
       |>.push ((0x80 : UInt8) ||| ((cp >>> 12) &&& 0x3F).toUInt8)
       |>.push ((0x80 : UInt8) ||| ((cp >>> 6) &&& 0x3F).toUInt8)
       |>.push ((0x80 : UInt8) ||| (cp &&& 0x3F).toUInt8)

-- IR: (lean_obj_arg s, b_lean_obj_arg i, uint32_t c) -> obj
@[export lean_string_utf8_set]
def stringUtf8Set (s : String) (iPtr : UInt64) (c : UInt32) : BaseIO String := do
  let pos ← borrowAs Nat iPtr
  let bs := s.toUTF8
  if pos >= bs.size then return s
  let oldLen := utf8CharLenAt bs pos bs.size
  let pre := strUtf8Extract s 0 pos
  let suf := strUtf8Extract s (pos + oldLen) bs.size
  let mid := strFromUtf8Unchecked (pushUtf8Cp (ByteArray.emptyWithCapacity 4) c)
  pure (pre ++ mid ++ suf)

-- IR: ((@& obj)) -> obj
@[export l_String_Slice_toString]
def sliceToString (slPtr : UInt64) : BaseIO String := do
  let sl ← borrowAs RawSlice slPtr
  pure (strUtf8Extract sl.str sl.start sl.stop)

private partial def skipWsLeft (bs : ByteArray) (p stop : Nat) : Nat :=
  if p < stop && isAsciiWs (bs.get! p) then skipWsLeft bs (p + 1) stop else p

private partial def skipWsRight (bs : ByteArray) (start p : Nat) : Nat :=
  if p > start && isAsciiWs (bs.get! (p - 1)) then skipWsRight bs start (p - 1) else p

-- IR: ((obj)) -> obj
@[export l_String_Slice_trimAscii]
def sliceTrimAscii (sl : RawSlice) : RawSlice :=
  let bs := sl.str.toUTF8
  let stop := if sl.stop > bs.size then bs.size else sl.stop
  let start := if sl.start > stop then stop else sl.start
  let l := skipWsLeft bs start stop
  let r := skipWsRight bs l stop
  ⟨sl.str, l, r⟩

-- IR: ((@& obj), (tobj)) -> tobj
@[export l_String_Slice_Pos_revSkipWhile___at___00String_Slice_trimRight_spec__0]
def sliceRevSkipWs (slPtr : UInt64) (relPos : Nat) : BaseIO Nat := do
  let sl ← borrowAs RawSlice slPtr
  let bs := sl.str.toUTF8
  let stop := if sl.stop > bs.size then bs.size else sl.stop
  let p0 := sl.start + relPos
  let p := if p0 > stop then stop else p0
  let r := skipWsRight bs sl.start p
  pure (r - sl.start)

private partial def posNextnGo (bs : ByteArray) (absPos stop : Nat) : Nat → Nat
  | 0 => absPos
  | n + 1 =>
    if absPos >= stop then stop
    else
      let adv := utf8CharLenAt bs absPos stop
      let step := if adv == 0 then 1 else adv
      posNextnGo bs (absPos + step) stop n

-- IR: ((@& obj), (tobj), (tobj)) -> tobj
@[export l_String_Slice_Pos_nextn]
def slicePosNextn (slPtr : UInt64) (relPos n : Nat) : BaseIO Nat := do
  let sl ← borrowAs RawSlice slPtr
  let bs := sl.str.toUTF8
  let stop := if sl.stop > bs.size then bs.size else sl.stop
  let p0 := sl.start + relPos
  let p := if p0 > stop then stop else p0
  let p' := posNextnGo bs p stop n
  pure (p' - sl.start)

private partial def backToCharStart (bs : ByteArray) (start rel len : Nat) : Nat :=
  if rel > 0 && rel < len && ((bs.get! (start + rel)) &&& 0xC0) == 0x80 then
    backToCharStart bs start (rel - 1) len
  else rel

private partial def fwdToCharStart (bs : ByteArray) (start rel len : Nat) : Nat :=
  if rel < len && ((bs.get! (start + rel)) &&& 0xC0) == 0x80 then
    fwdToCharStart bs start (rel + 1) len
  else rel

-- IR: ((@& obj), (tobj)) -> tobj
@[export l_String_Slice_posLE]
def slicePosLE (slPtr : UInt64) (rawOff : Nat) : BaseIO Nat := do
  let sl ← borrowAs RawSlice slPtr
  let bs := sl.str.toUTF8
  let stop := if sl.stop > bs.size then bs.size else sl.stop
  let len := if stop > sl.start then stop - sl.start else 0
  let rel := if rawOff > len then len else rawOff
  pure (backToCharStart bs sl.start rel len)

-- IR: ((@& obj), (tobj)) -> tobj
@[export l_String_Slice_posGE___redArg]
def slicePosGE (slPtr : UInt64) (rawOff : Nat) : BaseIO Nat := do
  let sl ← borrowAs RawSlice slPtr
  let bs := sl.str.toUTF8
  let stop := if sl.stop > bs.size then bs.size else sl.stop
  let len := if stop > sl.start then stop - sl.start else 0
  let rel := if rawOff > len then len else rawOff
  pure (fwdToCharStart bs sl.start rel len)

-- IR: ((@& obj), (@& tobj)) -> tobj
@[export l_String_Slice_pos_x21]
def slicePosBang (slPtr offPtr : UInt64) : BaseIO Nat := do
  let sl ← borrowAs RawSlice slPtr
  let rawOff ← borrowAs Nat offPtr
  let bs := sl.str.toUTF8
  let stop := if sl.stop > bs.size then bs.size else sl.stop
  let len := if stop > sl.start then stop - sl.start else 0
  pure (if rawOff > len then len else rawOff)

-- IR: ((obj), (@& tobj), (@& tobj)) -> obj
@[export l_String_Slice_slice_x21]
def sliceSliceBang (sl : RawSlice) (bPtr ePtr : UInt64) : BaseIO RawSlice := do
  let b ← borrowAs Nat bPtr
  let e ← borrowAs Nat ePtr
  let nb0 := sl.start + b
  let ne0 := sl.start + e
  let nb := if nb0 > sl.stop then sl.stop else nb0
  let ne1 := if ne0 > sl.stop then sl.stop else ne0
  let ne := if ne1 < nb then nb else ne1
  pure ⟨sl.str, nb, ne⟩

private partial def sliceParseNatGo (bs : ByteArray) (i stop acc : Nat) : Option Nat :=
  if i < stop then
    let c := bs.get! i
    if c >= 48 && c <= 57 then
      sliceParseNatGo bs (i + 1) stop (acc * 10 + (c - 48).toNat)
    else none
  else some acc

-- IR: ((@& obj)) -> tobj
@[export l_String_Slice_toNat_x3f]
def sliceToNat? (slPtr : UInt64) : BaseIO (Option Nat) := do
  let sl ← borrowAs RawSlice slPtr
  let bs := sl.str.toUTF8
  let stop := if sl.stop > bs.size then bs.size else sl.stop
  if sl.start >= stop then pure none
  else pure (sliceParseNatGo bs sl.start stop 0)

private partial def kmpStep (bs : ByteArray) (start i guess : Nat) (tbl : Array Nat) : Nat :=
  if bs.get! (start + guess) == bs.get! (start + i) then guess + 1
  else if guess == 0 then 0
  else kmpStep bs start i tbl[guess - 1]! tbl

private partial def kmpBuildGo (bs : ByteArray) (start n i : Nat) (tbl : Array Nat) : Array Nat :=
  if i < n then
    let g := tbl[i - 1]!
    let v := kmpStep bs start i g tbl
    kmpBuildGo bs start n (i + 1) (tbl.push v)
  else tbl

-- IR: ((@& obj)) -> obj
@[export l_String_Slice_Pattern_ForwardSliceSearcher_buildTable]
def kmpBuildTable (patPtr : UInt64) : BaseIO (Array Nat) := do
  let sl ← borrowAs RawSlice patPtr
  let bs := sl.str.toUTF8
  let stop := if sl.stop > bs.size then bs.size else sl.stop
  let n := if stop > sl.start then stop - sl.start else 0
  if n == 0 then pure (Array.mkEmpty 0)
  else pure (kmpBuildGo bs sl.start n 1 ((Array.mkEmpty n).push 0))

-- IR: ((tobj), (u8)) -> obj
@[export l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0]
def nameToString (name : Lean.Name) (_escape : UInt8) : String :=
  match name with
  | .anonymous => "[anonymous]"
  | .str _ s => s
  | .num _ n => natReprFast n

/-! ## 7. Pure Lean `Lean.Json` (BST TreeMap + RFC 8259 Parser & Printer) -/

private abbrev JsonTree := Std.DTreeMap.Internal.Impl String (fun _ => Json)

private def tmSize : JsonTree → Nat
  | .leaf => 0
  | .inner sz _ _ _ _ => sz

private def tmMkInner (k : String) (v : Json) (l r : JsonTree) : JsonTree :=
  .inner (1 + tmSize l + tmSize r) k v l r

private def tmInsert : JsonTree → String → Json → JsonTree
  | .leaf, k, v => .inner 1 k v .leaf .leaf
  | .inner _ tk tv tl tr, k, v =>
    if strDecEqRaw k tk then tmMkInner k v tl tr
    else if strLtRaw k tk then tmMkInner tk tv (tmInsert tl k v) tr
    else tmMkInner tk tv tl (tmInsert tr k v)

private def tmLookup : JsonTree → String → Option Json
  | .leaf, _ => none
  | .inner _ tk tv tl tr, k =>
    if strDecEqRaw k tk then some tv
    else if strLtRaw k tk then tmLookup tl k
    else tmLookup tr k

-- IR: ((tobj)) -> obj
@[export l_Lean_JsonNumber_fromNat]
def jsonNumFromNat (n : Nat) : JsonNumber :=
  ⟨Int.ofNat n, 0⟩

private def mkObjGo : List (String × Json) → JsonTree → JsonTree
  | [], t => t
  | (k, v) :: rest, t => mkObjGo rest (tmInsert t k v)

-- IR: ((@& tobj)) -> tobj
@[export l_Lean_Json_mkObj]
def jsonMkObj (kvsPtr : UInt64) : BaseIO Json := do
  let kvs ← borrowAs (List (String × Json)) kvsPtr
  pure (Json.obj ⟨⟨mkObjGo kvs .leaf⟩⟩)

-- IR: ((tobj), (@& obj)) -> obj
@[export l_Lean_Json_getObjVal_x3f]
def jsonGetObjVal? (j : Json) (kPtr : UInt64) : BaseIO (Except String Json) := do
  let k ← borrowAs String kPtr
  match j with
  | .obj m =>
    match tmLookup m.inner.inner k with
    | some v => pure (.ok v)
    | none => pure (.error "property not found")
  | _ => pure (.error "object expected")

-- IR: ((tobj), (@& obj)) -> tobj
@[export l_Lean_Json_getObjValD]
def jsonGetObjValD (j : Json) (kPtr : UInt64) : BaseIO Json := do
  let k ← borrowAs String kPtr
  match j with
  | .obj m => pure ((tmLookup m.inner.inner k).getD .null)
  | _ => pure .null

-- IR: ((tobj)) -> obj
@[export l_Lean_Json_getStr_x3f]
def jsonGetStr? : Json → Except String String
  | .str s => .ok s
  | _ => .error "String expected"

-- IR: ((@& tobj)) -> obj
@[export l_Lean_Json_getBool_x3f]
def jsonGetBool? (jPtr : UInt64) : BaseIO (Except String Bool) := do
  let j ← borrowAs Json jPtr
  match j with
  | .bool b => pure (.ok b)
  | _ => pure (.error "Bool expected")

-- IR: ((tobj)) -> obj
@[export l_Lean_Json_getNat_x3f]
def jsonGetNat? : Json → Except String Nat
  | .num ⟨Int.ofNat m, 0⟩ => .ok m
  | _ => .error "Nat expected"

-- IR: ((tobj)) -> obj
@[export l_Lean_Json_getArr_x3f]
def jsonGetArr? : Json → Except String (Array Json)
  | .arr a => .ok a
  | _ => .error "Array expected"

-- IR: ((tobj), (obj), (tobj)) -> tobj
@[export l_Lean_Json_setObjVal_x21]
def jsonSetObjVal! (j : Json) (k : String) (v : Json) : Json :=
  match j with
  | .obj m => .obj ⟨⟨tmInsert m.inner.inner k v⟩⟩
  | other => other

/-! ### RFC 8259 JSON Printer (`l_Lean_Json_compress`, `l_Lean_Json_pretty`) -/

private def hexNib (n : UInt8) : UInt8 :=
  if n < 10 then 48 + n else 87 + n

private partial def pushStrRaw (out : ByteArray) (bs : ByteArray) (i : Nat) : ByteArray :=
  if i < bs.size then pushStrRaw (out.push (bs.get! i)) bs (i + 1) else out

private partial def pushJsonEscGo (out : ByteArray) (bs : ByteArray) (i : Nat) : ByteArray :=
  if i < bs.size then
    let c := bs.get! i
    let out' :=
      if c == 34 || c == 92 then out.push 92 |>.push c
      else if c == 10 then out.push 92 |>.push 110
      else if c == 13 then out.push 92 |>.push 114
      else if c == 9 then out.push 92 |>.push 116
      else if c == 8 then out.push 92 |>.push 98
      else if c == 12 then out.push 92 |>.push 102
      else if c < 32 then
        out.push 92 |>.push 117 |>.push 48 |>.push 48
           |>.push (hexNib ((c >>> 4) &&& 0xF))
           |>.push (hexNib (c &&& 0xF))
      else out.push c
    pushJsonEscGo out' bs (i + 1)
  else out

private def pushJsonStr (out : ByteArray) (s : String) : ByteArray :=
  let bs := s.toUTF8
  pushJsonEscGo (out.push 34) bs 0 |>.push 34

private def pushAscii (out : ByteArray) (s : String) : ByteArray :=
  let bs := s.toUTF8
  pushStrRaw out bs 0

private def pushRepeatByte (out : ByteArray) (b : UInt8) : Nat → ByteArray
  | 0 => out
  | n + 1 => pushRepeatByte (out.push b) b n

private def pushJsonNum (out : ByteArray) (jn : JsonNumber) : ByteArray :=
  let (neg, mag) := match jn.mantissa with
    | Int.ofNat m => (false, m)
    | Int.negSucc m => (true, m + 1)
  let out := if neg then out.push 45 else out
  if jn.exponent == 0 then
    pushAscii out (natReprFast mag)
  else
    let ds := (natReprFast mag).toUTF8
    if ds.size <= jn.exponent then
      let out := out.push 48 |>.push 46
      let out := pushRepeatByte out 48 (jn.exponent - ds.size)
      pushStrRaw out ds 0
    else
      let split := ds.size - jn.exponent
      let out := baExtractGo ds out 0 split
      let out := out.push 46
      baExtractGo ds out split ds.size

mutual
private partial def pushJson (out : ByteArray) : Json → ByteArray
  | .null => pushAscii out "null"
  | .bool b => pushAscii out (if b then "true" else "false")
  | .num jn => pushJsonNum out jn
  | .str s => pushJsonStr out s
  | .arr a => pushJsonArr (out.push 91) a 0 |>.push 93
  | .obj m => (pushJsonTree (out.push 123) m.inner.inner true).1.push 125

private partial def pushJsonArr (out : ByteArray) (a : Array Json) (i : Nat) : ByteArray :=
  if h : i < a.size then
    let out := if i > 0 then out.push 44 else out
    pushJsonArr (pushJson out a[i]) a (i + 1)
  else out

private partial def pushJsonTree (out : ByteArray) (t : JsonTree) (first : Bool) : ByteArray × Bool :=
  match t with
  | .leaf => (out, first)
  | .inner _ k v l r =>
    let (out1, f1) := pushJsonTree out l first
    let out2 := if f1 then out1 else out1.push 44
    let out3 := pushJson (pushJsonStr out2 k |>.push 58) v
    pushJsonTree out3 r false
end

-- IR: ((tobj)) -> obj
@[export l_Lean_Json_compress]
def jsonCompress (j : Json) : String :=
  let ba := pushJson (ByteArray.emptyWithCapacity 256) j
  strFromUtf8Unchecked ba

-- IR: ((tobj), (@& tobj)) -> obj
@[export l_Lean_Json_pretty]
def jsonPretty (j : Json) (_widthPtr : UInt64) : String :=
  jsonCompress j

/-! ### RFC 8259 Recursive-Descent JSON Parser (`l_Lean_Json_parse`) -/

private def jpHexNib (c : UInt8) : Option UInt32 :=
  if c >= 48 && c <= 57 then some (c - 48).toUInt32
  else if c >= 97 && c <= 102 then some (c - 87).toUInt32
  else if c >= 65 && c <= 70 then some (c - 55).toUInt32
  else none

private def jpHex4 (bs : ByteArray) (pos : Nat) : Option (UInt32 × Nat) := do
  if pos + 4 > bs.size then none
  let a ← jpHexNib (bs.get! pos)
  let b ← jpHexNib (bs.get! (pos + 1))
  let c ← jpHexNib (bs.get! (pos + 2))
  let d ← jpHexNib (bs.get! (pos + 3))
  some ((a <<< 12) ||| (b <<< 8) ||| (c <<< 4) ||| d, pos + 4)

private partial def jpSkipWs (bs : ByteArray) (pos : Nat) : Nat :=
  if pos < bs.size && isAsciiWs (bs.get! pos) then jpSkipWs bs (pos + 1) else pos

private partial def jpStrGo (bs : ByteArray) (pos : Nat) (out : ByteArray) : Option (String × Nat) :=
  if pos >= bs.size then none
  else
    let c := bs.get! pos
    if c == 34 then some (strFromUtf8Unchecked out, pos + 1)
    else if c < 32 then none
    else if c == 92 then
      if pos + 1 >= bs.size then none
      else
        let e := bs.get! (pos + 1)
        let p2 := pos + 2
        if e == 34 || e == 92 || e == 47 then jpStrGo bs p2 (out.push e)
        else if e == 98 then jpStrGo bs p2 (out.push 8)
        else if e == 102 then jpStrGo bs p2 (out.push 12)
        else if e == 110 then jpStrGo bs p2 (out.push 10)
        else if e == 114 then jpStrGo bs p2 (out.push 13)
        else if e == 116 then jpStrGo bs p2 (out.push 9)
        else if e == 117 then
          match jpHex4 bs p2 with
          | none => none
          | some (cp, p3) =>
            if cp >= 0xD800 && cp <= 0xDBFF && p3 + 6 <= bs.size &&
               bs.get! p3 == 92 && bs.get! (p3 + 1) == 117 then
              match jpHex4 bs (p3 + 2) with
              | some (lo, p4) =>
                if lo >= 0xDC00 && lo <= 0xDFFF then
                  let full : UInt32 := (0x10000 : UInt32) + (((cp - 0xD800) <<< 10) ||| (lo - 0xDC00))
                  jpStrGo bs p4 (pushUtf8Cp out full)
                else none
              | none => none
            else
              jpStrGo bs p3 (pushUtf8Cp out cp)
        else none
    else jpStrGo bs (pos + 1) (out.push c)

private def jpParseStr (bs : ByteArray) (pos : Nat) : Option (String × Nat) :=
  if pos < bs.size && bs.get! pos == 34 then
    jpStrGo bs (pos + 1) (ByteArray.emptyWithCapacity 32)
  else none

private partial def jpDigits (bs : ByteArray) (pos mant count : Nat) : Nat × Nat × Nat :=
  if pos < bs.size then
    let c := bs.get! pos
    if c >= 48 && c <= 57 then
      jpDigits bs (pos + 1) (mant * 10 + (c - 48).toNat) (count + 1)
    else (pos, mant, count)
  else (pos, mant, count)

private partial def jpMul10 (m : Nat) : Nat → Nat
  | 0 => m
  | k + 1 => jpMul10 (m * 10) k

private def jpParseNum (bs : ByteArray) (pos : Nat) : Option (Json × Nat) :=
  let (neg, p1) := if pos < bs.size && bs.get! pos == 45 then (true, pos + 1) else (false, pos)
  if p1 >= bs.size then none
  else
    let c0 := bs.get! p1
    if c0 < 48 || c0 > 57 then none
    else
      let (p2, mant1) :=
        if c0 == 48 then (p1 + 1, 0)
        else
          let (pe, m, _) := jpDigits bs p1 0 0
          (pe, m)
      let (okFrac, p3, mant2, fracDigs) :=
        if p2 < bs.size && bs.get! p2 == 46 then
          let (pe, m, cnt) := jpDigits bs (p2 + 1) mant1 0
          if cnt == 0 then (false, pe, m, 0) else (true, pe, m, cnt)
        else (true, p2, mant1, 0)
      if !okFrac then none
      else
        let (okExp, p4, expDelta) : Bool × Nat × Int :=
          if p3 < bs.size && (bs.get! p3 == 101 || bs.get! p3 == 69) then
            let pe0 := p3 + 1
            let (eneg, pe1) :=
              if pe0 < bs.size && bs.get! pe0 == 45 then (true, pe0 + 1)
              else if pe0 < bs.size && bs.get! pe0 == 43 then (false, pe0 + 1)
              else (false, pe0)
            let (pe2, ev, cnt) := jpDigits bs pe1 0 0
            if cnt == 0 then (false, pe2, 0)
            else
              let clamped := if ev > 1000 then 1000 else ev
              (true, pe2, if eneg then -(Int.ofNat clamped) else Int.ofNat clamped)
          else (true, p3, 0)
        if !okExp then none
        else
          let netExp : Int := expDelta - Int.ofNat fracDigs
          let (finalMant, finalExp) : Nat × Nat :=
            match netExp with
            | Int.ofNat k => (jpMul10 mant2 (if k > 18 then 18 else k), 0)
            | Int.negSucc k => (mant2, k + 1)
          let signedMant : Int :=
            if neg && finalMant != 0 then -(Int.ofNat finalMant) else Int.ofNat finalMant
          some (.num ⟨signedMant, finalExp⟩, p4)

mutual
private partial def jpVal (bs : ByteArray) (pos depth : Nat) : Option (Json × Nat) :=
  if depth > 64 then none
  else
    let p := jpSkipWs bs pos
    if p >= bs.size then none
    else
      let c := bs.get! p
      if c == 110 then -- null
        if p + 4 <= bs.size && bs.get! (p+1) == 117 && bs.get! (p+2) == 108 && bs.get! (p+3) == 108 then
          some (.null, p + 4)
        else none
      else if c == 116 then -- true
        if p + 4 <= bs.size && bs.get! (p+1) == 114 && bs.get! (p+2) == 117 && bs.get! (p+3) == 101 then
          some (.bool true, p + 4)
        else none
      else if c == 102 then -- false
        if p + 5 <= bs.size && bs.get! (p+1) == 97 && bs.get! (p+2) == 108 && bs.get! (p+3) == 115 && bs.get! (p+4) == 101 then
          some (.bool false, p + 5)
        else none
      else if c == 34 then -- string
        match jpParseStr bs p with
        | some (s, p') => some (.str s, p')
        | none => none
      else if c == 91 then -- array
        let p1 := jpSkipWs bs (p + 1)
        if p1 < bs.size && bs.get! p1 == 93 then some (.arr (Array.mkEmpty 0), p1 + 1)
        else jpArrGo bs p1 (depth + 1) (Array.mkEmpty 4)
      else if c == 123 then -- object
        let p1 := jpSkipWs bs (p + 1)
        if p1 < bs.size && bs.get! p1 == 125 then some (.obj ⟨⟨.leaf⟩⟩, p1 + 1)
        else jpObjGo bs p1 (depth + 1) .leaf
      else if c == 45 || (c >= 48 && c <= 57) then
        jpParseNum bs p
      else none

private partial def jpArrGo (bs : ByteArray) (pos depth : Nat) (acc : Array Json) : Option (Json × Nat) :=
  match jpVal bs pos depth with
  | none => none
  | some (v, p1) =>
    let acc' := acc.push v
    let p2 := jpSkipWs bs p1
    if p2 < bs.size && bs.get! p2 == 44 then jpArrGo bs (p2 + 1) depth acc'
    else if p2 < bs.size && bs.get! p2 == 93 then some (.arr acc', p2 + 1)
    else none

private partial def jpObjGo (bs : ByteArray) (pos depth : Nat) (tree : JsonTree) : Option (Json × Nat) :=
  let p0 := jpSkipWs bs pos
  match jpParseStr bs p0 with
  | none => none
  | some (k, p1) =>
    let p2 := jpSkipWs bs p1
    if p2 >= bs.size || bs.get! p2 != 58 then none
    else
      match jpVal bs (p2 + 1) depth with
      | none => none
      | some (v, p3) =>
        let tree' := tmInsert tree k v
        let p4 := jpSkipWs bs p3
        if p4 < bs.size && bs.get! p4 == 44 then jpObjGo bs (p4 + 1) depth tree'
        else if p4 < bs.size && bs.get! p4 == 125 then some (.obj ⟨⟨tree'⟩⟩, p4 + 1)
        else none
end

-- IR: ((obj)) -> obj
@[export l_Lean_Json_parse]
def jsonParse (s : String) : Except String Json :=
  let bs := s.toUTF8
  match jpVal bs 0 0 with
  | some (v, p) =>
    if jpSkipWs bs p == bs.size then .ok v
    else .error "invalid json"
  | none => .error "invalid json"

end MailVaultEl1.InitRt
