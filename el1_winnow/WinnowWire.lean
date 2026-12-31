import LeanNative.Wire

/-! Pure Lean 4 `LeanNative.Wire` -> canonical Wire JSON serializer.
    Replaces `ln_unikernel_wire.c` (`596` LOC C) with 100% type-safe pure Lean 4. -/

namespace WinnowWire
open LeanNative

private def qstr (s : String) : String := Id.run do
  let bs := s.toUTF8
  let mut out := ByteArray.emptyWithCapacity (bs.size + 16)
  out := out.push 34 -- '"'
  for i in [:bs.size] do
    let c := bs.get! i
    if c == 34 || c == 92 then
      out := out.push 92; out := out.push c
    else if c == 10 then
      out := out.push 92; out := out.push 110
    else if c == 13 then
      out := out.push 92; out := out.push 114
    else if c == 9 then
      out := out.push 92; out := out.push 116
    else if c < 32 then
      out := out.push 92; out := out.push 117; out := out.push 48; out := out.push 48
      let hi := (c >>> (4 : UInt8)) &&& (0xF : UInt8)
      let lo := c &&& (0xF : UInt8)
      out := out.push (if hi < 10 then 48 + hi else 87 + hi)
      out := out.push (if lo < 10 then 48 + lo else 87 + lo)
    else
      out := out.push c
  out := out.push 34
  return (String.fromUTF8? out).getD "\"\""

private def jbool (b : Bool) : String := if b then "true" else "false"

private def textStyleStr : TextStyle → String
  | .title => "title"
  | .body => "body"
  | .caption => "caption"
  | .largeTitle => "largeTitle"
  | .title3 => "title3"
  | .headline => "headline"
  | .subheadline => "subheadline"
  | .callout => "callout"
  | .footnote => "footnote"
  | .caption2 => "caption2"

private def toneStr : Tone → String
  | .standard => "standard"
  | .secondary => "secondary"
  | .tint => "tint"
  | .positive => "positive"
  | .negative => "negative"
  | .warning => "warning"

private def swipeStr : Swipe → String
  | .none => "none"
  | .leading => "leading"
  | .trailing => "trailing"

private def placementStr : Placement → String
  | .trailing => "trailing"
  | .leading => "leading"
  | .cancel => "cancel"
  | .confirm => "confirm"
  | .bottom => "bottom"

private def sheetSizeStr : SheetSize → String
  | .large => "large"
  | .medium => "medium"

private def alertStyleStr : AlertStyle → String
  | .alert => "alert"
  | .actionSheet => "actionSheet"

private def buttonRoleStr : ButtonRole → String
  | .plain => "plain"
  | .primary => "primary"
  | .destructive => "destructive"
  | .secondary => "secondary"
  | .cancel => "cancel"

private def inputKindStr : InputKind → String
  | .plain => "plain"
  | .secure => "secure"
  | .multiline => "multiline"
  | .number => "number"
  | .decimal => "decimal"
  | .email => "email"
  | .letter => "letter"

private def decorProp (dOpt : Option Decor) : List String :=
  match dOpt with
  | none => []
  | some d =>
    [ "\"decor\":{\"badge\":" ++ jbool d.badge ++
      ",\"centered\":" ++ jbool d.centered ++
      ",\"chevron\":" ++ jbool d.chevron ++
      ",\"key\":" ++ qstr d.key ++
      ",\"menu\":" ++ jbool d.menu ++
      ",\"mono\":" ++ jbool d.mono ++
      ",\"pointer\":" ++ qstr d.pointer ++
      ",\"selectable\":" ++ jbool d.selectable ++
      ",\"selected\":" ++ jbool d.selected ++
      ",\"swipe\":\"" ++ swipeStr d.swipe ++
      "\",\"symbol\":" ++ qstr d.symbol ++
      ",\"tone\":\"" ++ toneStr d.tone ++ "\"}" ]

private def idProp (idOpt : Option String) : List String :=
  match idOpt with
  | none => []
  | some i => ["\"id\":" ++ qstr i]

private def strListJson (xs : List String) : String :=
  "[" ++ ",".intercalate (xs.map qstr) ++ "]"

private def objOf (props : List String) : String :=
  "{" ++ ",".intercalate props ++ "}"

private partial def emitNode (w : Wire) (extDecor : Option Decor) (extId : Option String) : String :=
  match w with
  | .identified i child =>
    emitNode child extDecor (match extId with | some _ => extId | none => some i)
  | .decorated d child =>
    let merged := match extDecor with
      | some outer => Decor.merge d outer
      | none => d
    emitNode child (some merged) extId
  | .text s style =>
    objOf (decorProp extDecor ++ idProp extId ++
      ["\"s\":" ++ qstr s, "\"style\":\"" ++ textStyleStr style ++ "\"", "\"t\":\"text\""])
  | .col cs =>
    objOf (["\"c\":" ++ emitList cs] ++ decorProp extDecor ++ idProp extId ++ ["\"t\":\"col\""])
  | .row cs =>
    objOf (["\"c\":" ++ emitList cs] ++ decorProp extDecor ++ idProp extId ++ ["\"t\":\"row\""])
  | .button l r en =>
    objOf (decorProp extDecor ++ ["\"enabled\":" ++ jbool en] ++ idProp extId ++
      ["\"label\":" ++ qstr l, "\"role\":\"" ++ buttonRoleStr r ++ "\"", "\"t\":\"button\""])
  | .field p v sub =>
    objOf (decorProp extDecor ++ idProp extId ++
      ["\"placeholder\":" ++ qstr p, "\"submits\":" ++ jbool sub, "\"t\":\"field\"", "\"value\":" ++ qstr v])
  | .toggle l on =>
    objOf (decorProp extDecor ++ idProp extId ++
      ["\"label\":" ++ qstr l, "\"on\":" ++ jbool on, "\"t\":\"toggle\""])
  | .divider =>
    objOf (decorProp extDecor ++ idProp extId ++ ["\"t\":\"divider\""])
  | .spacer =>
    objOf (decorProp extDecor ++ idProp extId ++ ["\"t\":\"spacer\""])
  | .input k l p v sub =>
    objOf (decorProp extDecor ++ idProp extId ++
      ["\"kind\":\"" ++ inputKindStr k ++ "\"", "\"label\":" ++ qstr l,
       "\"placeholder\":" ++ qstr p, "\"submits\":" ++ jbool sub,
       "\"t\":\"input\"", "\"value\":" ++ qstr v])
  | .list cs =>
    objOf (["\"c\":" ++ emitList cs] ++ decorProp extDecor ++ idProp extId ++ ["\"t\":\"list\""])
  | .section h f cs =>
    objOf (["\"c\":" ++ emitList cs] ++ decorProp extDecor ++
      ["\"footer\":" ++ qstr f, "\"header\":" ++ qstr h] ++ idProp extId ++ ["\"t\":\"section\""])
  | .labeled l v =>
    objOf (decorProp extDecor ++ idProp extId ++
      ["\"label\":" ++ qstr l, "\"t\":\"labeled\"", "\"value\":" ++ qstr v])
  | .screen t b cs rf lt d =>
    objOf (["\"back\":" ++ jbool b, "\"c\":" ++ emitList cs] ++ decorProp extDecor ++
      ["\"depth\":" ++ Nat.repr d] ++ idProp extId ++
      ["\"largeTitle\":" ++ jbool lt, "\"refreshable\":" ++ jbool rf,
       "\"t\":\"screen\"", "\"title\":" ++ qstr t])
  | .toolbar cs p =>
    objOf (["\"c\":" ++ emitList cs] ++ decorProp extDecor ++ idProp extId ++
      ["\"placement\":\"" ++ placementStr p ++ "\"", "\"t\":\"toolbar\""])
  | .tabs ls is sel cs =>
    objOf (["\"c\":" ++ emitList cs] ++ decorProp extDecor ++
      ["\"icons\":" ++ strListJson is] ++ idProp extId ++
      ["\"labels\":" ++ strListJson ls, "\"selected\":" ++ Nat.repr sel, "\"t\":\"tabs\""])
  | .split sh cs =>
    objOf (["\"c\":" ++ emitList cs] ++ decorProp extDecor ++ idProp extId ++
      ["\"shown\":" ++ Nat.repr sh, "\"t\":\"split\""])
  | .sheet t d cs lt sz =>
    objOf (["\"c\":" ++ emitList cs] ++ decorProp extDecor ++
      ["\"dismissable\":" ++ jbool d] ++ idProp extId ++
      ["\"largeTitle\":" ++ jbool lt, "\"size\":\"" ++ sheetSizeStr sz ++ "\"",
       "\"t\":\"sheet\"", "\"title\":" ++ qstr t])
  | .alert t m cs st =>
    objOf (["\"c\":" ++ emitList cs] ++ decorProp extDecor ++ idProp extId ++
      ["\"message\":" ++ qstr m, "\"style\":\"" ++ alertStyleStr st ++ "\"",
       "\"t\":\"alert\"", "\"title\":" ++ qstr t])
  | .picker l os sel =>
    objOf (decorProp extDecor ++ idProp extId ++
      ["\"label\":" ++ qstr l, "\"options\":" ++ strListJson os,
       "\"selected\":" ++ Nat.repr sel, "\"t\":\"picker\""])
  | .progress l =>
    objOf (decorProp extDecor ++ idProp extId ++ ["\"label\":" ++ qstr l, "\"t\":\"progress\""])
  | .icon n =>
    objOf (decorProp extDecor ++ idProp extId ++ ["\"name\":" ++ qstr n, "\"t\":\"icon\""])
  | .qr t =>
    objOf (decorProp extDecor ++ idProp extId ++ ["\"t\":\"qr\"", "\"text\":" ++ qstr t])
  | .share l t f =>
    objOf (decorProp extDecor ++ ["\"file\":" ++ jbool f] ++ idProp extId ++
      ["\"label\":" ++ qstr l, "\"t\":\"share\"", "\"text\":" ++ qstr t])
  | .link l u =>
    objOf (decorProp extDecor ++ idProp extId ++
      ["\"label\":" ++ qstr l, "\"t\":\"link\"", "\"url\":" ++ qstr u])
  | .page p =>
    objOf (decorProp extDecor ++ idProp extId ++ ["\"path\":" ++ qstr p, "\"t\":\"page\""])
  | .document d r =>
    objOf (decorProp extDecor ++ ["\"doc\":" ++ qstr d] ++ idProp extId ++
      ["\"remote\":" ++ jbool r, "\"t\":\"document\""])
  | .empty t i m cs =>
    objOf (["\"c\":" ++ emitList cs] ++ decorProp extDecor ++
      ["\"icon\":" ++ qstr i] ++ idProp extId ++
      ["\"message\":" ++ qstr m, "\"t\":\"empty\"", "\"title\":" ++ qstr t])
  | .disclosure t e cs =>
    objOf (["\"c\":" ++ emitList cs] ++ decorProp extDecor ++
      ["\"expanded\":" ++ jbool e] ++ idProp extId ++
      ["\"t\":\"disclosure\"", "\"title\":" ++ qstr t])
  | .stepper l v lo hi d =>
    objOf (decorProp extDecor ++
      ["\"detail\":" ++ qstr d, "\"hi\":" ++ Nat.repr hi] ++ idProp extId ++
      ["\"label\":" ++ qstr l, "\"lo\":" ++ Nat.repr lo,
       "\"t\":\"stepper\"", "\"value\":" ++ Nat.repr v])
where
  emitList (xs : List Wire) : String :=
    "[" ++ ",".intercalate (xs.map fun c => emitNode c none none) ++ "]"

def wireToJson (w : Wire) : String :=
  emitNode w none none

end WinnowWire
