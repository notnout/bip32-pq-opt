import Bip32PqLean.KoalaBear
import Bip32PqLean.ZeroGapQrom
import Bip32PqLean.SparseBase4
import Bip32PqLean.ShaBitGkr
import Bip32PqLean.TranscriptFraming

/-!
# Compiled Lean 4 Differential Refinement Oracle (`RefinementOracle.lean`)

Native Lean 4 executable that reads newline-delimited queries from stdin, evaluates the exact
kernel-proved definitions from `Bip32PqLean.{KoalaBear, ZeroGapQrom, SparseBase4, TranscriptFraming}`,
and writes canonical responses to stdout (flushed per line) for 3-way differential testing against
Rust (`bip32-pq-opt oracle-eval`) and pure Python (`scripts/verify_wire.py`).
-/

open Bip32PqLean.KoalaBear
open Bip32PqLean.ZeroGapQrom
open Bip32PqLean.SparseBase4
open Bip32PqLean.ShaBitGkr
open Bip32PqLean.TranscriptFraming

private def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n)
  else Char.ofNat ('a'.toNat + (n - 10))

private def bytesToHex (bs : List UInt8) : String :=
  let rec go : List UInt8 → List Char → List Char
    | [], acc => acc.reverse
    | b :: rest, acc =>
        let hi := hexDigit (b.toNat / 16)
        let lo := hexDigit (b.toNat % 16)
        go rest (lo :: hi :: acc)
  String.ofList (go bs [])

private def hexNibble (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (10 + c.toNat - 'a'.toNat)
  else if 'A' ≤ c && c ≤ 'F' then some (10 + c.toNat - 'A'.toNat)
  else none

private def parseHexBytes (s : String) : Option (List UInt8) :=
  let rec go : List Char → Option (List UInt8)
    | [] => some []
    | [_] => none
    | hi :: lo :: rest =>
        match hexNibble hi, hexNibble lo, go rest with
        | some h, some l, some bs => some (UInt8.ofNat (h * 16 + l) :: bs)
        | _, _, _ => none
  go s.toList

private def parseNats (toks : List String) : Option (List Nat) :=
  toks.mapM String.toNat?

private def handleCommand (line : String) : String :=
  let toks := (line.trimAscii.toString.splitOn " ").filter (fun s => !s.isEmpty)
  match toks with
  | [] => "OK"
  | ["barrett_mul", sa, sb] =>
      match sa.toNat?, sb.toNat? with
      | some a, some b => toString (koalaBarrettMul a b)
      | _, _ => "ERR bad args"
  | "fp5_mul" :: rest =>
      match parseNats rest with
      | some [a0, a1, a2, a3, a4, b0, b1, b2, b3, b4] =>
          let r := Fp5.mul ⟨a0, a1, a2, a3, a4⟩ ⟨b0, b1, b2, b3, b4⟩
          s!"{r.c0} {r.c1} {r.c2} {r.c3} {r.c4}"
      | _ => "ERR bad fp5_mul args"
  | "fp6_mul" :: rest =>
      match parseNats rest with
      | some [a0, a1, a2, a3, a4, a5, b0, b1, b2, b3, b4, b5] =>
          let r := Fp6.mul ⟨a0, a1, a2, a3, a4, a5⟩ ⟨b0, b1, b2, b3, b4, b5⟩
          s!"{r.c0} {r.c1} {r.c2} {r.c3} {r.c4} {r.c5}"
      | _ => "ERR bad fp6_mul args"
  | "fp6_frob" :: rest =>
      match parseNats rest with
      | some [a0, a1, a2, a3, a4, a5] =>
          let r := Fp6.frob ⟨a0, a1, a2, a3, a4, a5⟩
          s!"{r.c0} {r.c1} {r.c2} {r.c3} {r.c4} {r.c5}"
      | _ => "ERR bad fp6_frob args"
  | "fp7_mul" :: rest =>
      match parseNats rest with
      | some [a0, a1, a2, a3, a4, a5, a6, b0, b1, b2, b3, b4, b5, b6] =>
          let r := Fp7.mul ⟨a0, a1, a2, a3, a4, a5, a6⟩ ⟨b0, b1, b2, b3, b4, b5, b6⟩
          s!"{r.c0} {r.c1} {r.c2} {r.c3} {r.c4} {r.c5} {r.c6}"
      | _ => "ERR bad fp7_mul args"
  | "fp7_frob" :: rest =>
      match parseNats rest with
      | some [a0, a1, a2, a3, a4, a5, a6] =>
          let r := Fp7.frob ⟨a0, a1, a2, a3, a4, a5, a6⟩
          s!"{r.c0} {r.c1} {r.c2} {r.c3} {r.c4} {r.c5} {r.c6}"
      | _ => "ERR bad fp7_frob args"
  | ["sp8_fusion", sb] =>
      match sb.toNat? with
      | some b =>
          let s := sp8 b
          let h27 := sp8 (b / 4) + sp8 (b / 128)
          let h17 := sp8 (b / 2) + sp8 (b / 128)
          s!"{s} {h27} {h17}"
      | none => "ERR bad sp8_fusion arg"
  | ["frame_absorb", stHex, tagStr, dataHex] =>
      match parseHexBytes stHex, tagStr.toNat?, parseHexBytes dataHex with
      | some st, some tag, some dat =>
          bytesToHex (absorbFrame st (UInt8.ofNat tag) dat)
      | _, _, _ => "ERR bad frame_absorb args"
  | ["frame_sks_step", brStr, saltHex, stepStr, yHex] =>
      match brStr.toNat?, parseHexBytes saltHex, stepStr.toNat?, parseHexBytes yHex with
      | some br, some salt, some step, some y =>
          bytesToHex (sksStepPreimage br salt step y)
      | _, _, _, _ => "ERR bad frame_sks_step args"
  | ["bchks_line48", sn, sr, ssq, sm] =>
      match sn.toNat?, sr.toNat?, ssq.toNat?, sm.toNat? with
      | some n, some r, some sq, some m =>
          toString (bchks25LineNum48 n r sq m)
      | _, _, _, _ => "ERR bad bchks_line48 args"
  | ["bitgkr_polys", sx] =>
      match sx.toNat? with
      | some x => s!"{evalB1 x} {evalB2 x} {evalR8Factored x}"
      | none => "ERR bad bitgkr_polys arg"
  | ["bitgkr_gates", sx, sy, sz] =>
      match sx.toNat?, sy.toNat?, sz.toNat? with
      | some x, some y, some z => s!"{gateXor3 x y z} {gateCh x y z} {gateMaj x y z}"
      | _, _, _ => "ERR bad bitgkr_gates args"
  | _ => s!"ERR unknown command: {line}"

partial def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let rec loop : IO Unit := do
    let line ← stdin.getLine
    if line.isEmpty then
      return ()
    let trimmed := line.trimAscii.toString
    if trimmed == "quit" then
      return ()
    if !trimmed.isEmpty then
      stdout.putStrLn (handleCommand trimmed)
      stdout.flush
    loop
  loop
