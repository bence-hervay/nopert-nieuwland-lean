/-!
# Certificate data: a bit stream in an ASCII string

A certificate's data is one `String` literal (read from a file by `include_str` when the chunk
theorem is elaborated). Every byte is below 128 and carries 7 bits, most significant first, so the
string is plain ASCII and its UTF-8 bytes are the data. The codes (the writer is the Rust exporter
`code/nopert4/examples/lean_export.rs`):
- `bits n`: an `n`-bit unsigned number;
- `gamma`: `v ≥ 0` as the Elias gamma code of `v + 1` (`L - 1` zeros, then the `L` bits of `v + 1`);
- `nat6`: `v ≥ 0` as its bit length `L` in 6 bits, then its `L - 1` bits below the leading one;
- `int6`: `nat6` of `|v|`, then for `v ≠ 0` a sign bit (1 negative).

The decoder needs no proof: a chunk theorem's soundness (`Certificate.checkChunk_sound`) holds for
whatever the data decodes to, and wrong data only makes the check fail. Every function is total and
plain (no `partial`, `implemented_by` or `extern` of its own), so compiled code and the definitions
agree as for any `native_decide`. This module imports only Lean's core, so that it can be compiled
to native code (the shared library of `CertificateCode` in the lakefile).
-/

namespace Nieuwland.HigherDimensions.Certificate

/-- A position in a bit stream: the data's bytes and the next bit's index. -/
structure Reader where
  data : ByteArray
  pos : Nat

/-- Decoding: reads the stream, or fails with a message. -/
abbrev Dec := EStateM String Reader

/-- The next bit. -/
def bit : Dec Bool := fun r =>
  let i := r.pos / 7
  if h : i < r.data.size then
    let b := r.data[i]
    if b < 128 then
      .ok ((b >>> (6 - r.pos % 7).toUInt8) &&& 1 == 1) { r with pos := r.pos + 1 }
    else .error s!"byte {i} is not 7-bit" r
  else .error "past the end of the data" r

/-- `n` more bits after the accumulated value `acc`. -/
def bitsAux : Nat → Nat → Dec Nat
  | 0, acc => pure acc
  | n + 1, acc => do
    let b ← bit
    bitsAux n (2 * acc + if b then 1 else 0)

/-- An `n`-bit unsigned number. -/
def bits (n : Nat) : Dec Nat := bitsAux n 0

/-- The number of zeros before the next one (at most `fuel`). -/
def zeros : Nat → Nat → Dec Nat
  | 0, _ => throw "a gamma code longer than 64 bits"
  | fuel + 1, z => do
    if ← bit then pure z else zeros fuel (z + 1)

/-- A number `v ≥ 0` in Elias gamma code (of `v + 1`). -/
def gamma : Dec Nat := do
  let z ← zeros 64 0
  let x ← bits z
  pure (2 ^ z + x - 1)

/-- A number `v ≥ 0` as its bit length in 6 bits and its bits below the leading one. -/
def nat6 : Dec Nat := do
  let l ← bits 6
  if l = 0 then pure 0 else do
    let x ← bits (l - 1)
    pure (2 ^ (l - 1) + x)

/-- An integer: `nat6` of its absolute value, then for a nonzero one its sign (1 negative). -/
def int6 : Dec Int := do
  let m ← nat6
  if m = 0 then pure 0 else do
    if ← bit then pure (-(m : Int)) else pure m

/-- Zero bits up to the next byte (`fuel` bits at most). -/
def alignAux : Nat → Dec Unit
  | 0 => pure ()
  | fuel + 1 => fun r =>
    if r.pos % 7 = 0 then .ok () r
    else match bit r with
      | .ok false r' => alignAux fuel r'
      | .ok true r' => .error "nonzero padding" r'
      | .error e r' => .error e r'

/-- Zero bits up to the next byte. -/
def align : Dec Unit := alignAux 7

/-- Whether the whole data is read. -/
def atEnd : Dec Bool := fun r => .ok (r.pos = 7 * r.data.size) r

/-- A fixed sequence of bytes (each read as 7 bits). -/
def expectBytes (want : List UInt8) : Dec Unit :=
  want.forM fun b => do
    let x ← bits 7
    unless x = b.toNat do throw s!"byte {x}, expected {b}"

/-! ## Examples

Each character of the data carries 7 bits: `"@"` (64) is `1000000`, `"\x10"` is `0010000`. -/

/-- The value `d` decodes from the start of `s` (`none` if it fails). -/
def decodeString {α : Type} (d : Dec α) (s : String) : Option α :=
  match d.run ⟨s.toUTF8, 0⟩ with
  | .ok a _ => some a
  | .error _ _ => none

/-- `1`: no zeros, then the one-bit number 1, so `1 - 1 = 0`. -/
example : decodeString gamma "@" = some 0 := by decide
/-- `00100`: two zeros, then `100 = 4`, so `4 - 1 = 3`. -/
example : decodeString gamma "\x10" = some 3 := by decide
/-- `000011 01`: the length 3, then `01` below the leading one: `101 = 5`. -/
example : decodeString nat6 "\x06@" = some 5 := by decide
/-- The same, then the sign bit `1`. -/
example : decodeString int6 "\x06`" = some (-5) := by decide
/-- `T` is `1010100`: the 3 bits `101 = 5`, then `gamma` `010` (one zero, `10 = 2`, so 1). -/
example : decodeString (do let a ← bits 3; let b ← gamma; pure (a, b)) "T" = some (5, 1) := by
  decide
/-- A character of 128 or more (here two UTF-8 bytes) is refused. -/
example : decodeString (bits 1) "\u00e9" = none := by decide
/-- Reading past the end fails. -/
example : decodeString (bits 8) "@" = none := by decide

end Nieuwland.HigherDimensions.Certificate
