module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lily Erickson, "Mage: Cracking Elliptic
   Curve Cryptography with Cross-Axis Transformers", arXiv:2512.12483,
   https://arxiv.org/abs/2512.12483. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.NormNum

/-!
# Shared Cryptographic and Hardware Scaling Constants (`arXiv:2512.12483`)

Defines the exact keyspace, cryptographic resistance, and CPU-cycle constants appearing in
Sections 1, 4, 5, and 6 (Tables 2–4 and 7) of Lily Erickson,
*Mage: Cracking Elliptic Curve Cryptography with Cross-Axis Transformers* (`arXiv:2512.12483`),
together with their evaluated arithmetic identities under standard Lean axioms.

## Main definitions

- `Papers.arxiv_2512_12483.secp256r1Keyspace`: the 32-byte keyspace cardinality `256 ^ 32`.
- `Papers.arxiv_2512_12483.nistSecurityOps`: NIST 128-bit resistance `2 ^ 128`.
- `Papers.arxiv_2512_12483.rainbowTableTotalBytes`: raw 64-byte-per-entry table storage.
- `Papers.arxiv_2512_12483.cyclesPerFieldMult`, `cyclesPerFieldSqr`, `totalKeygenCycles`:
  Table 2 keypair generation CPU cycle parameters.
- `Papers.arxiv_2512_12483.bf16MemMultiplier`, `catCyclesPerKeypair`,
  `llamaCyclesPerKeypair`: Table 3 machine-learning memorization cycle parameters.
- `Papers.arxiv_2512_12483.nistResistanceCycles`: Table 4 cryptographic resistance in cycles.
-/

public section

namespace Papers.arxiv_2512_12483

/-- Number of bytes in a 256-bit `secp256r1` private key (`main.tex:100`, `main.tex:301`). -/
def secp256r1ByteCount : ℕ := 32

/-- Number of values per byte (`0` through `255`, `main.tex:73`, `main.tex:100`). -/
def byteAlphabetSize : ℕ := 256

/-- Cardinality of the 256-bit `secp256r1` keyspace `256 ^ 32` (`main.tex:319`, `main.tex:389`). -/
def secp256r1Keyspace : ℕ := byteAlphabetSize ^ secp256r1ByteCount

/-- NIST 128-bit cryptographic resistance threshold `2 ^ 128` (`main.tex:98`, `main.tex:305`,
Table 4 `main.tex:316`). -/
def nistSecurityOps : ℕ := 2 ^ 128

/-- Uncompressed raw rainbow-table entry size (32-byte private key + 32-byte public key,
64 bytes per entry, `main.tex:100`). -/
def rainbowTableEntryBytes : ℕ := 64

/-- Total bytes required to store a complete unoptimized 64-byte-per-entry rainbow table over the
full `secp256r1` keyspace (`main.tex:100`). -/
def rainbowTableTotalBytes : ℕ := rainbowTableEntryBytes * secp256r1Keyspace

/-- Field multiplications required per `secp256r1` keypair (Table 2, `main.tex:257`). -/
def fieldMultsPerKeypair : ℕ := 3456

/-- Field squarings required per `secp256r1` keypair (Table 2, `main.tex:258`). -/
def fieldSqrsPerKeypair : ℕ := 1408

/-- CPU cycles per field multiplication: `167 * 7` (Table 2, `main.tex:260`). -/
def cyclesPerFieldMult : ℕ := 167 * 7

/-- CPU cycles per field squaring: `167 * 3` (Table 2, `main.tex:261`). -/
def cyclesPerFieldSqr : ℕ := 167 * 3

/-- Multiplication CPU cycles per keypair (Table 2, `main.tex:263`). -/
def multCyclesPerKeypair : ℕ := fieldMultsPerKeypair * cyclesPerFieldMult

/-- Squaring CPU cycles per keypair (labeled "Add Cycles per Keypair" in Table 2,
`main.tex:264`). -/
def sqrCyclesPerKeypair : ℕ := fieldSqrsPerKeypair * cyclesPerFieldSqr

/-- Total CPU cycles required to generate a single `secp256r1` keypair (Table 2,
`main.tex:265`). -/
def totalKeygenCycles : ℕ := multCyclesPerKeypair + sqrCyclesPerKeypair

/-- Dual x86 AVX-512 bfloat16 throughput in FLOPs per cycle (Table 3, `main.tex:282`). -/
def avx512Bf16FlopsPerCycle : ℕ := 128

/-- Empirical epochs to memorize a training keypair (Table 3, `main.tex:283`). -/
def memEpochs : ℕ := 14

/-- Combined forward-plus-backward training FLOP multiplier for bfloat16 (`2.5`, Table 3,
`main.tex:243`, `main.tex:284`). -/
noncomputable def bf16TrainMult : ℝ := 5 / 2

/-- Bfloat16 memorization multiplier `14 * 2.5 / 128` in cycles per inference FLOP (Table 3,
`main.tex:285`). -/
noncomputable def bf16MemMultiplier : ℝ :=
  (memEpochs : ℝ) * bf16TrainMult / (avx512Bf16FlopsPerCycle : ℝ)

/-- Cross-Axis Transformer (CAT) inference baseline FLOPs (`2.5 * 10^10`, Table 3,
`main.tex:287`). -/
noncomputable def catInferenceFlops : ℝ := (25 / 10 : ℝ) * (10 : ℝ) ^ 10

/-- CAT total CPU cycles required to memorize one keypair (Table 3, `main.tex:288`). -/
noncomputable def catCyclesPerKeypair : ℝ := catInferenceFlops * bf16MemMultiplier

/-- LLaMA-3 405B inference baseline FLOPs (`1.52 * 10^25`, Table 3, `main.tex:290`). -/
noncomputable def llamaInferenceFlops : ℝ := (152 / 100 : ℝ) * (10 : ℝ) ^ 25

/-- LLaMA-3 405B total CPU cycles required to memorize one keypair (Table 3, `main.tex:291`). -/
noncomputable def llamaCyclesPerKeypair : ℝ := llamaInferenceFlops * bf16MemMultiplier

/-- Cryptographic resistance in CPU cycles: `2 ^ 128 * cyclesPerFieldMult` (Table 4,
`main.tex:317`). -/
def nistResistanceCycles : ℕ := nistSecurityOps * cyclesPerFieldMult

/-- Yearly authentication requests across 500 large companies at 200,000 requests/day
(Table 7, `main.tex:423`): `200,000 * 365 * 500`. -/
def table7YearlyAuthPop : ℕ := 200000 * 365 * 500

/-- Compressed keypair byte size: 33-byte compressed public key plus 32-byte private key
(Section 6, `main.tex:404`). -/
def compressedKeypairBytes : ℕ := 33 + 32

/-- Storage in bytes for `10 ^ 12` compressed keypairs (Section 6, `main.tex:404`). -/
def compressedTrillionBytes : ℕ := compressedKeypairBytes * 10 ^ 12

/-- Storage in bits for `10 ^ 12` compressed keypairs (Section 6, `main.tex:404`). -/
def compressedTrillionBits : ℕ := compressedTrillionBytes * 8

/-- The `secp256r1` keyspace cardinality equals `2 ^ 256`. -/
theorem secp256r1Keyspace_eq_two_pow : secp256r1Keyspace = 2 ^ 256 := by
  unfold secp256r1Keyspace byteAlphabetSize secp256r1ByteCount
  have h256 : (256 : ℕ) = 2 ^ 8 := by decide
  conv_lhs => rw [h256, ← pow_mul]

/-- The `secp256r1` keyspace cardinality equals `256 ^ 32`. -/
theorem secp256r1Keyspace_eq : secp256r1Keyspace = 256 ^ 32 := by
  rfl

/-- The `secp256r1` keyspace is strictly positive. -/
theorem secp256r1Keyspace_pos : 0 < secp256r1Keyspace := by
  rw [secp256r1Keyspace_eq_two_pow]
  positivity

/-- The NIST resistance operation count equals `2 ^ 128`. -/
theorem nistSecurityOps_eq : nistSecurityOps = 2 ^ 128 := by
  rfl

/-- The full 64-byte-per-entry rainbow table requires exactly `2 ^ 262` bytes. -/
theorem rainbowTableTotalBytes_eq_two_pow : rainbowTableTotalBytes = 2 ^ 262 := by
  unfold rainbowTableTotalBytes rainbowTableEntryBytes
  have h64 : (64 : ℕ) = 2 ^ 6 := by decide
  rw [h64, secp256r1Keyspace_eq_two_pow, ← pow_add]

/-- Table 2 (`main.tex:260`): `cyclesPerFieldMult = 1169`. -/
theorem cyclesPerFieldMult_eq : cyclesPerFieldMult = 1169 := by
  rfl

/-- Table 2 (`main.tex:261`): `cyclesPerFieldSqr = 501`. -/
theorem cyclesPerFieldSqr_eq : cyclesPerFieldSqr = 501 := by
  rfl

/-- Table 2 (`main.tex:263`): `multCyclesPerKeypair = 4040064`. -/
theorem multCyclesPerKeypair_eq : multCyclesPerKeypair = 4040064 := by
  rfl

/-- Table 2 (`main.tex:264`): `sqrCyclesPerKeypair = 705408`. -/
theorem sqrCyclesPerKeypair_eq : sqrCyclesPerKeypair = 705408 := by
  rfl

/-- Table 2 (`main.tex:265`): `totalKeygenCycles = 4745472`. -/
theorem totalKeygenCycles_eq : totalKeygenCycles = 4745472 := by
  rfl

/-- Table 3 (`main.tex:285`): `bf16MemMultiplier = 35 / 128` (`0.2734375`). -/
theorem bf16MemMultiplier_eq : bf16MemMultiplier = 35 / 128 := by
  unfold bf16MemMultiplier memEpochs bf16TrainMult avx512Bf16FlopsPerCycle
  norm_num

/-- Table 3 (`main.tex:288`): `catCyclesPerKeypair = 6835937500` (`≈ 6.84 * 10^9`). -/
theorem catCyclesPerKeypair_eq : catCyclesPerKeypair = 6835937500 := by
  unfold catCyclesPerKeypair catInferenceFlops
  rw [bf16MemMultiplier_eq]
  norm_num

/-- Table 3 (`main.tex:291`): `llamaCyclesPerKeypair = 4.15625 * 10 ^ 24`. -/
theorem llamaCyclesPerKeypair_eq :
    llamaCyclesPerKeypair = (415625 / 100000 : ℝ) * (10 : ℝ) ^ 24 := by
  unfold llamaCyclesPerKeypair llamaInferenceFlops
  rw [bf16MemMultiplier_eq]
  norm_num

/-- Table 4 (`main.tex:317`): `nistResistanceCycles = 2 ^ 128 * 1169`. -/
theorem nistResistanceCycles_eq : nistResistanceCycles = 2 ^ 128 * 1169 := by
  rfl

/-- Table 7 (`main.tex:423`): `table7YearlyAuthPop = 36500000000`. -/
theorem table7YearlyAuthPop_eq : table7YearlyAuthPop = 36500000000 := by
  rfl

/-- Section 6 (`main.tex:404`): `compressedTrillionBytes = 65 * 10 ^ 12`. -/
theorem compressedTrillionBytes_eq : compressedTrillionBytes = 65 * 10 ^ 12 := by
  rfl

/-- Section 6 (`main.tex:404`): `compressedTrillionBits = 52 * 10 ^ 13`. -/
theorem compressedTrillionBits_eq : compressedTrillionBits = 52 * 10 ^ 13 := by
  rfl

end Papers.arxiv_2512_12483
