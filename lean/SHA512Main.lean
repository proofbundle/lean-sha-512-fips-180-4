-- SPDX-License-Identifier: GPL-3.0-or-later
import SHA512
/-! Command-line driver for differential testing (E3). Not part of the audited library: it only
parses hex text from stdin into own `Byte` lists, runs `sha256`, and prints hex. -/
open SHA512

def hexVal (c : Char) : Nat :=
  if c.toNat ≥ 48 ∧ c.toNat ≤ 57 then c.toNat - 48
  else if c.toNat ≥ 97 ∧ c.toNat ≤ 102 then c.toNat - 87
  else if c.toNat ≥ 65 ∧ c.toNat ≤ 70 then c.toNat - 55
  else 0

def parseHex : List Char → List Byte
  | [] => []
  | [_] => []
  | a :: b :: rest => ⟨hexVal a * 16 + hexVal b⟩ :: parseHex rest

def hexDigit (n : Nat) : Char := Char.ofNat (if n < 10 then 48 + n else 87 + n)

def toHex : List Byte → String
  | [] => ""
  | b :: bs => String.singleton (hexDigit (b.v / 16)) ++ String.singleton (hexDigit (b.v % 16)) ++ toHex bs

partial def loop (stdin : IO.FS.Stream) (stdout : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then return
  let msg := parseHex (line.trim.toList)
  stdout.putStrLn (toHex (sha512 msg))
  stdout.flush
  loop stdin stdout

def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  loop stdin stdout
