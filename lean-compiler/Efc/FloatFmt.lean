/-! Printing floats as C's `printf("%.<p>G")` does, exactly (rounding the exact binary value
half to even), and as OCaml's sexp converter does. -/

namespace Efc.FloatFmt

def sTake (s : String) (n : Nat) : String := String.ofList (s.toList.take n)
def sDrop (s : String) (n : Nat) : String := String.ofList (s.toList.drop n)

/-- `x = sign · m · 2^e` exactly, for finite `x`. -/
def decode (x : Float) : Bool × Nat × Int :=
  let b := x.toBits
  let sign := (b >>> 63) == 1
  let ex := ((b >>> 52) &&& 0x7FF).toNat
  let fr := (b &&& 0xFFFFFFFFFFFFF).toNat
  if ex == 0 then (sign, fr, -1074) else (sign, fr + 2 ^ 52, (ex : Int) - 1075)

/-- `round(n / d)`, half to even. -/
def divRound (n d : Nat) : Nat :=
  let q := n / d
  let r := n % d
  if 2 * r > d then q + 1 else if 2 * r < d then q else if q % 2 == 0 then q else q + 1

/-- `m · 2^e = num / den`. -/
def ratio (m : Nat) (e : Int) : Nat × Nat :=
  if e ≥ 0 then (m * 2 ^ e.toNat, 1) else (m, 2 ^ (-e).toNat)

/-- The decimal digits of `num/den` rounded to `p` significant digits, and the decimal
exponent `X` of the first, for `num > 0`. -/
def sigDigits (num den p : Nat) : Nat × Int := Id.run do
  -- X = floor(log10(num/den))
  let mut x : Int := (toString (num / den)).length - 1
  if num < den then
    -- find the smallest k with num * 10^k ≥ den
    let mut k : Nat := 0
    while num * 10 ^ k < den do k := k + 1
    x := -(k : Int)
  -- digits = round(num/den · 10^(p-1-X))
  let s : Int := (p : Int) - 1 - x
  let d := if s ≥ 0 then divRound (num * 10 ^ s.toNat) den else divRound num (den * 10 ^ (-s).toNat)
  if d == 10 ^ p then (10 ^ (p - 1), x + 1) else (d, x)

def stripZeros (s : String) : String :=
  if s.contains '.' then
    let s := (s.toList.reverse.dropWhile (· == '0')).reverse
    let s := if s.getLast? == some '.' then s.dropLast else s
    String.ofList s
  else s

def pad2 (n : Nat) : String := if n < 10 then "0" ++ toString n else toString n

/-- `printf("%.<p>G", x)`. -/
def formatG (p : Nat) (x : Float) : String :=
  if x.isNaN then "NAN" else if x.isInf then (if x < 0 then "-INF" else "INF") else
  let (neg, m, e) := decode x
  let sgn := if neg then "-" else ""
  let p := if p == 0 then 1 else p
  if m == 0 then sgn ++ "0" else
  let (num, den) := ratio m e
  let (d, X) := sigDigits num den p
  let ds := toString d   -- exactly p digits
  if X < p && X ≥ -4 then
    -- fixed notation with p-1-X decimals
    let body :=
      if X ≥ 0 then
        let ip := sTake ds (X.toNat + 1)
        let fp := sDrop ds (X.toNat + 1)
        if fp.isEmpty then ip else ip ++ "." ++ fp
      else "0." ++ String.ofList (List.replicate ((-X).toNat - 1) '0') ++ ds
    sgn ++ stripZeros body
  else
    let mant := stripZeros (if p > 1 then sTake ds 1 ++ "." ++ sDrop ds 1 else ds)
    sgn ++ mant ++ "E" ++ (if X < 0 then "-" else "+") ++ pad2 X.natAbs

/-- C's `strtod` on a decimal literal `digits[.digits]`. -/
def parseDecimal (s : String) : Float :=
  match s.splitOn "." with
  | [i] => Float.ofScientific i.toNat! false 0
  | [i, f] => Float.ofScientific (i ++ f).toNat! true f.length
  | _ => 0

/-- Sexplib's `sexp_of_float`. -/
def sexpFloat (x : Float) : String :=
  let y := formatG 15 x
  let back : Float :=
    -- reparse y (it may be in E notation)
    match y.splitOn "E" with
    | [m] => let neg := m.startsWith "-"; let v := parseDecimal (if neg then sDrop m 1 else m); if neg then -v else v
    | [m, ex] =>
      let neg := m.startsWith "-"
      let parts := (if neg then sDrop m 1 else m).splitOn "."
      let (digs, frac) := match parts with | [i] => (i, 0) | [i, f] => (i ++ f, f.length) | _ => ("0", 0)
      let ev : Int := if ex.startsWith "-" then -((sDrop ex 1).toNat! : Int) else ((sDrop ex 1).toNat! : Int)
      let k : Int := ev - frac
      let v := if k ≥ 0 then Float.ofScientific (digs.toNat! * 10 ^ k.toNat) false 0
               else Float.ofScientific digs.toNat! true (-k).toNat
      if neg then -v else v
    | _ => 0
  if back == x then y else formatG 17 x

end Efc.FloatFmt
