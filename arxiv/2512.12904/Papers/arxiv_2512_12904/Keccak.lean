module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Dong, Hui Feng, Qian Wang, "OptHQC:
   Optimize HQC for High-Performance Post-Quantum Cryptography", arXiv:2512.12904,
   https://arxiv.org/abs/2512.12904. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Basic

/-!
# AVX-Accelerated SHAKE (Keccak-f[1600]): Vectorized 256-Bit I/O and Multi-Buffer Parallelism

Formalization of Section 3.3 (`\label{sec:shake}`, `main.tex:227-237`) of
*OptHQC: Optimize HQC for High-Performance Post-Quantum Cryptography* (`arXiv:2512.12904`).

## Main definitions

* `Papers.arxiv_2512_12904.KeccakState`: the 5 × 5 array of 64-bit lanes (`1600` bits).
* `Papers.arxiv_2512_12904.keccakTheta`, `keccakRho`, `keccakPi`, `keccakChi`, `keccakIota`,
  `keccakRound`, `keccakF`, `keccakF1600`: FIPS 202 Keccak-f[1600] permutation with all 24
  standard round constants (`main.tex:233`).
* `Papers.arxiv_2512_12904.packVec256`, `unpackVec256`, `vec256AbsorbBlock`,
  `vec256SqueezeBlock`, `vec256Sponge`: 256-bit (4 × 64-bit) vectorized sponge absorb and
  squeeze with residual tail handling (`main.tex:232-233`).
* `Papers.arxiv_2512_12904.BatchKeccakState`, `batchKeccakF`, `batchSponge`: `B`-way
  lane-interleaved multi-buffer Keccak/SHAKE batch processing (`main.tex:235-236`), specializing
  to `B = 4` for AVX2 and rate `r = 17` lanes (`1088` bits) for SHAKE256.

## Main results

* `Papers.arxiv_2512_12904.vec256AbsorbBlock_eq_scalarAbsorbBlock`: 256-bit burst absorb is
  bit-for-bit identical to scalar 64-bit lane absorb for every rate `r ≤ 25`.
* `Papers.arxiv_2512_12904.vec256SqueezeBlock_eq_scalarSqueezeBlock`: 256-bit burst squeeze
  is bit-for-bit identical to scalar 64-bit lane squeeze.
* `Papers.arxiv_2512_12904.vec256Sponge_eq_scalarSponge`: full sponge equivalence between
  vectorized 256-bit I/O and scalar 64-bit I/O (including SHAKE256 rate `17`).
* `Papers.arxiv_2512_12904.batchKeccakF_extractLane`, `batchSponge_extractLane`: `B`-way
  lane-interleaved batch execution agrees bit-for-bit with independent scalar SHAKE on every
  instance `j : Fin B`.
* `Papers.arxiv_2512_12904.batchSponge_lane_independent`: complete non-interference across
  lanes in multi-buffer SHAKE batches.
-/

public section

namespace Papers.arxiv_2512_12904

/-! ### Keccak-f[1600] state and round permutation (`main.tex:233`) -/

section KeccakPermutation

/-- Keccak-f[1600] state arranged as a 5 × 5 grid of 64-bit lanes (`1600` bits total). -/
abbrev KeccakState : Type := Fin 5 → Fin 5 → BitVec 64

/-- All-zero initial Keccak-f[1600] state. -/
def keccakZeroState : KeccakState := fun _ _ ↦ 0#64

/-- Standard SHAKE256 rate in 64-bit lanes (`17 * 64 = 1088` bits; capacity `512` bits). -/
def shake256RateLanes : ℕ := 17

/-- Standard FIPS 202 Keccak-f[1600] per-lane rotation offsets for the `ρ` step. -/
def keccakRhoOffset (x y : Fin 5) : ℕ :=
  match x.val, y.val with
  | 0, 0 => 0  | 1, 0 => 1  | 2, 0 => 62 | 3, 0 => 28 | 4, 0 => 27
  | 0, 1 => 36 | 1, 1 => 44 | 2, 1 => 6  | 3, 1 => 55 | 4, 1 => 20
  | 0, 2 => 3  | 1, 2 => 10 | 2, 2 => 43 | 3, 2 => 25 | 4, 2 => 39
  | 0, 3 => 41 | 1, 3 => 45 | 2, 3 => 15 | 3, 3 => 21 | 4, 3 => 8
  | 0, 4 => 18 | 1, 4 => 2  | 2, 4 => 61 | 3, 4 => 56 | 4, 4 => 14
  | _, _ => 0

/-- Standard 24 FIPS 202 Keccak-f[1600] round constants for the `ι` step. -/
def keccakF1600RoundConstants : List (BitVec 64) :=
  [ 0x0000000000000001#64, 0x0000000000008082#64, 0x800000000000808a#64, 0x8000000080008000#64,
    0x000000000000808b#64, 0x0000000080000001#64, 0x8000000000008081#64, 0x8000000000008009#64,
    0x000000000000008a#64, 0x0000000000000088#64, 0x0000000080008009#64, 0x000000008000000a#64,
    0x000000008000808b#64, 0x800000000000008b#64, 0x8000000000008089#64, 0x8000000000008003#64,
    0x8000000000008002#64, 0x8000000000000080#64, 0x000000000000800a#64, 0x800000008000000a#64,
    0x8000000080008081#64, 0x8000000000008080#64, 0x0000000080000001#64, 0x8000000080008008#64 ]

/-- `keccakF1600RoundConstants` has exactly 24 rounds. -/
theorem length_keccakF1600RoundConstants : keccakF1600RoundConstants.length = 24 := by
  rfl

/-- Column parity helper `C[x] = ⊕_{y=0}^4 A[x, y]` for Keccak `θ`. -/
def keccakColumnParity (s : KeccakState) (x : Fin 5) : BitVec 64 :=
  s x 0 ^^^ s x 1 ^^^ s x 2 ^^^ s x 3 ^^^ s x 4

/-- Keccak `θ` step: XOR each lane with adjacent column parities (`main.tex:233`). -/
def keccakTheta (s : KeccakState) : KeccakState :=
  fun x y ↦
    let d := keccakColumnParity s (x - 1) ^^^ (keccakColumnParity s (x + 1)).rotateLeft 1
    s x y ^^^ d

/-- Keccak `ρ` step: rotate each 64-bit lane left by its fixed offset (`main.tex:233`). -/
def keccakRho (s : KeccakState) : KeccakState :=
  fun x y ↦ (s x y).rotateLeft (keccakRhoOffset x y)

/-- Keccak `π` step: permute lane coordinates `(x, y) ↦ (y, 2x + 3y mod 5)` via
`A'[x, y] = A[x + 3y mod 5, x]` (`main.tex:233`). -/
def keccakPi (s : KeccakState) : KeccakState :=
  fun x y ↦ s (x + 3 * y) x

/-- Keccak `χ` step: nonlinear bitwise row mixing `A[x, y] ⊕ (¬A[x+1, y] ∧ A[x+2, y])`
(`main.tex:233`). -/
def keccakChi (s : KeccakState) : KeccakState :=
  fun x y ↦ s x y ^^^ (~~~ (s (x + 1) y) &&& s (x + 2) y)

/-- Keccak `ι` step: XOR round constant `rc` into lane `(0, 0)` (`main.tex:233`). -/
def keccakIota (rc : BitVec 64) (s : KeccakState) : KeccakState :=
  fun x y ↦ if x = 0 ∧ y = 0 then s x y ^^^ rc else s x y

/-- Single Keccak-f[1600] round `ι_rc ∘ χ ∘ π ∘ ρ ∘ θ` (`main.tex:233`). -/
def keccakRound (rc : BitVec 64) (s : KeccakState) : KeccakState :=
  keccakIota rc (keccakChi (keccakPi (keccakRho (keccakTheta s))))

/-- Iterated Keccak-f permutation over an explicit list of round constants. -/
def keccakF (rcs : List (BitVec 64)) (s : KeccakState) : KeccakState :=
  rcs.foldl (fun st rc ↦ keccakRound rc st) s

/-- Full 24-round FIPS 202 Keccak-f[1600] permutation. -/
def keccakF1600 (s : KeccakState) : KeccakState :=
  keccakF keccakF1600RoundConstants s

/-- `keccakPi` is bijective on `KeccakState`, with explicit inverse `s' x y = s y (2x + 3y)`. -/
theorem keccakPi_bijective : Function.Bijective keccakPi := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun s x y ↦ s y (2 * x + 3 * y), ?_, ?_⟩
  · intro s
    funext x y
    dsimp only [keccakPi]
    have hxy : y + 3 * (2 * x + 3 * y) = x := by
      apply Fin.ext
      simp only [Fin.val_add, Fin.val_mul]
      change (y.val + 3 * ((2 * x.val % 5 + 3 * y.val % 5) % 5) % 5) % 5 = x.val
      omega
    rw [hxy]
  · intro s
    funext x y
    dsimp only [keccakPi]
    have hxy : 2 * (x + 3 * y) + 3 * x = y := by
      apply Fin.ext
      simp only [Fin.val_add, Fin.val_mul]
      change (2 * ((x.val + 3 * y.val % 5) % 5) % 5 + 3 * x.val % 5) % 5 = y.val
      omega
    rw [hxy]

/-- `keccakIota rc` is an involution on `KeccakState`. -/
theorem keccakIota_involutive (rc : BitVec 64) (s : KeccakState) :
    keccakIota rc (keccakIota rc s) = s := by
  funext x y
  unfold keccakIota
  split_ifs
  · rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  · rfl

end KeccakPermutation

/-! ### Scalar and vectorized 256-bit sponge I/O (`main.tex:232-233`) -/

section VectorizedIO

/-- Linear lane index `x + 5 * y < 25` corresponding to state coordinates `(x, y)`. -/
def laneIndex (x y : Fin 5) : Fin 25 :=
  ⟨x.val + 5 * y.val, by omega⟩

/-- Coordinate pair `(k % 5, k / 5)` for a linear lane index `k : Fin 25`. -/
def laneCoords (k : Fin 25) : Fin 5 × Fin 5 :=
  (⟨k.val % 5, Nat.mod_lt _ (by decide)⟩, ⟨k.val / 5, by omega⟩)

/-- `laneCoords` is left-inverse to `laneIndex`. -/
theorem laneCoords_laneIndex (x y : Fin 5) : laneCoords (laneIndex x y) = (x, y) := by
  refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
  · change (x.val + 5 * y.val) % 5 = x.val
    omega
  · change (x.val + 5 * y.val) / 5 = y.val
    omega

/-- `laneIndex` is right-inverse to `laneCoords`. -/
theorem laneIndex_laneCoords (k : Fin 25) :
    laneIndex (laneCoords k).1 (laneCoords k).2 = k := by
  refine Fin.ext ?_
  change k.val % 5 + 5 * (k.val / 5) = k.val
  omega

/-- Pack 4 consecutive 64-bit lanes into a single 256-bit AVX2 vector word (`main.tex:233`). -/
def packVec256 (v : Fin 4 → BitVec 64) : BitVec 256 :=
  (v 0).setWidth 256 |||
  ((v 1).setWidth 256 <<< 64) |||
  ((v 2).setWidth 256 <<< 128) |||
  ((v 3).setWidth 256 <<< 192)

/-- Unpack a 256-bit AVX2 vector word into 4 consecutive 64-bit lanes (`main.tex:233`). -/
def unpackVec256 (w : BitVec 256) : Fin 4 → BitVec 64 :=
  fun c ↦ (w >>> (64 * c.val)).setWidth 64

private theorem getLsbD_packVec256 (v : Fin 4 → BitVec 64) {i : ℕ} (hi : i < 256) :
    (packVec256 v).getLsbD i = (v ⟨i / 64, by omega⟩).getLsbD (i % 64) := by
  unfold packVec256
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, hi, decide_true,
    Bool.true_and]
  by_cases h1 : i < 64
  · have hq : (⟨i / 64, by omega⟩ : Fin 4) = 0 := Fin.ext (show i / 64 = 0 by omega)
    have hr : i % 64 = i := by omega
    have h2 : i < 128 := by omega
    have h3 : i < 192 := by omega
    simp [h1, h2, h3, hq, hr]
  · by_cases h2 : i < 128
    · have hq : (⟨i / 64, by omega⟩ : Fin 4) = 1 := Fin.ext (show i / 64 = 1 by omega)
      have hr : i % 64 = i - 64 := by omega
      have h3 : i < 192 := by omega
      have hsub : i - 64 < 256 := by omega
      have h0 : (v 0).getLsbD i = false := BitVec.getLsbD_of_ge (v 0) i (by omega)
      simp [h1, h2, h3, hq, hr, hsub, h0]
    · by_cases h3 : i < 192
      · have hq : (⟨i / 64, by omega⟩ : Fin 4) = 2 := Fin.ext (show i / 64 = 2 by omega)
        have hr : i % 64 = i - 128 := by omega
        have hsub1 : i - 64 < 256 := by omega
        have hsub2 : i - 128 < 256 := by omega
        have h0 : (v 0).getLsbD i = false := BitVec.getLsbD_of_ge (v 0) i (by omega)
        have h1' : (v 1).getLsbD (i - 64) = false :=
          BitVec.getLsbD_of_ge (v 1) (i - 64) (by omega)
        simp [h1, h2, h3, hq, hr, hsub1, hsub2, h0, h1']
      · have hq : (⟨i / 64, by omega⟩ : Fin 4) = 3 := Fin.ext (show i / 64 = 3 by omega)
        have hr : i % 64 = i - 192 := by omega
        have hsub1 : i - 64 < 256 := by omega
        have hsub2 : i - 128 < 256 := by omega
        have hsub3 : i - 192 < 256 := by omega
        have h0 : (v 0).getLsbD i = false := BitVec.getLsbD_of_ge (v 0) i (by omega)
        have h1' : (v 1).getLsbD (i - 64) = false :=
          BitVec.getLsbD_of_ge (v 1) (i - 64) (by omega)
        have h2' : (v 2).getLsbD (i - 128) = false :=
          BitVec.getLsbD_of_ge (v 2) (i - 128) (by omega)
        simp [h1, h2, h3, hq, hr, hsub1, hsub2, hsub3, h0, h1', h2']

/-- Unpacking a packed 256-bit vector recovers the exact 4 original 64-bit lanes. -/
theorem unpackVec256_packVec256 (v : Fin 4 → BitVec 64) :
    unpackVec256 (packVec256 v) = v := by
  funext c
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  unfold unpackVec256
  simp only [BitVec.getLsbD_setWidth, hb, decide_true, Bool.true_and, BitVec.getLsbD_ushiftRight]
  rw [getLsbD_packVec256 v (by omega)]
  have hq : (⟨(64 * c.val + b) / 64, by omega⟩ : Fin 4) = c :=
    Fin.ext (show (64 * c.val + b) / 64 = c.val by omega)
  have hr : (64 * c.val + b) % 64 = b := by omega
  rw [hq, hr]

/-- Packing commutes with bitwise XOR: 256-bit vector XOR equals lane-wise 64-bit XOR. -/
theorem packVec256_xor (u v : Fin 4 → BitVec 64) :
    packVec256 (fun c ↦ u c ^^^ v c) = packVec256 u ^^^ packVec256 v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_xor, getLsbD_packVec256 _ hi, getLsbD_packVec256 _ hi,
    getLsbD_packVec256 _ hi, BitVec.getLsbD_xor]

/-- Unpacking the XOR of two packed 256-bit vectors equals lane-wise 64-bit XOR. -/
theorem unpackVec256_xor_packVec256 (u v : Fin 4 → BitVec 64) (c : Fin 4) :
    unpackVec256 (packVec256 u ^^^ packVec256 v) c = u c ^^^ v c := by
  rw [← packVec256_xor, unpackVec256_packVec256]

/-- Scalar 64-bit lane-by-lane sponge absorb of one rate block `blk : Fin r → BitVec 64`. -/
def scalarAbsorbBlock {r : ℕ} (blk : Fin r → BitVec 64) (s : KeccakState) : KeccakState :=
  fun x y ↦
    if h : (laneIndex x y).val < r then
      s x y ^^^ blk ⟨(laneIndex x y).val, h⟩
    else
      s x y

/-- Scalar 64-bit lane-by-lane sponge squeeze of one rate block of `r ≤ 25` lanes. -/
def scalarSqueezeBlock {r : ℕ} (hr : r ≤ 25) (s : KeccakState) : Fin r → BitVec 64 :=
  fun k ↦
    let coords := laneCoords ⟨k.val, by omega⟩
    s coords.1 coords.2

/-- Extract a 4-lane (256-bit) aligned chunk starting at linear lane `4 * q` from a state. -/
def stateChunk256 (s : KeccakState) (q : ℕ) (hq : 4 * q + 4 ≤ 25) : BitVec 256 :=
  packVec256 fun c : Fin 4 ↦
    let coords := laneCoords ⟨4 * q + c.val, by omega⟩
    s coords.1 coords.2

/-- Extract a 4-lane (256-bit) aligned chunk starting at `4 * q` from a rate block `blk`. -/
def blockChunk256 {r : ℕ} (blk : Fin r → BitVec 64) (q : ℕ) (hq : 4 * q + 4 ≤ r) : BitVec 256 :=
  packVec256 fun c : Fin 4 ↦ blk ⟨4 * q + c.val, by omega⟩

/-- Vectorized 256-bit burst absorb of a rate block `blk : Fin r → BitVec 64` (`r ≤ 25`):
processes `r / 4` full 256-bit (4-lane) AVX2 bursts via 256-bit vector XOR and handles the
`r % 4` trailing 64-bit lanes cleanly (`main.tex:232-233`). -/
def vec256AbsorbBlock {r : ℕ} (hr : r ≤ 25) (blk : Fin r → BitVec 64)
    (s : KeccakState) : KeccakState :=
  fun x y ↦
    let idx := (laneIndex x y).val
    if hburst : idx < 4 * (r / 4) then
      let q := idx / 4
      let c : Fin 4 := ⟨idx % 4, Nat.mod_lt _ (by decide)⟩
      let hq25 : 4 * q + 4 ≤ 25 := by omega
      let hqr : 4 * q + 4 ≤ r := by omega
      unpackVec256 (stateChunk256 s q hq25 ^^^ blockChunk256 blk q hqr) c
    else if htail : idx < r then
      s x y ^^^ blk ⟨idx, htail⟩
    else
      s x y

/-- Vectorized 256-bit burst squeeze of `r ≤ 25` lanes using `r / 4` 256-bit loads plus
`r % 4` trailing 64-bit lanes (`main.tex:232-233`). -/
def vec256SqueezeBlock {r : ℕ} (hr : r ≤ 25) (s : KeccakState) : Fin r → BitVec 64 :=
  fun k ↦
    if hburst : k.val < 4 * (r / 4) then
      let q := k.val / 4
      let c : Fin 4 := ⟨k.val % 4, Nat.mod_lt _ (by decide)⟩
      let hq25 : 4 * q + 4 ≤ 25 := by omega
      unpackVec256 (stateChunk256 s q hq25) c
    else
      let coords := laneCoords ⟨k.val, by omega⟩
      s coords.1 coords.2

/-- Exact equivalence of 256-bit vectorized absorb and 64-bit scalar absorb (`main.tex:232-233`). -/
theorem vec256AbsorbBlock_eq_scalarAbsorbBlock {r : ℕ} (hr : r ≤ 25)
    (blk : Fin r → BitVec 64) (s : KeccakState) :
    vec256AbsorbBlock hr blk s = scalarAbsorbBlock blk s := by
  funext x y
  unfold vec256AbsorbBlock scalarAbsorbBlock
  dsimp only
  by_cases hburst : (laneIndex x y).val < 4 * (r / 4)
  · have hlt : (laneIndex x y).val < r := by omega
    simp only [hburst, hlt, dite_true]
    rw [stateChunk256, blockChunk256, unpackVec256_xor_packVec256]
    have hidx : 4 * ((laneIndex x y).val / 4) + (laneIndex x y).val % 4 = (laneIndex x y).val :=
      Nat.div_add_mod _ 4
    have hfin25 :
        (⟨4 * ((laneIndex x y).val / 4) + (laneIndex x y).val % 4, by omega⟩ : Fin 25) =
          laneIndex x y := Fin.ext hidx
    have hfinr :
        (⟨4 * ((laneIndex x y).val / 4) + (laneIndex x y).val % 4, by omega⟩ : Fin r) =
          ⟨(laneIndex x y).val, hlt⟩ := Fin.ext hidx
    simp only [hfin25, hfinr, laneCoords_laneIndex]
  · simp only [hburst, dite_false]

/-- Exact equivalence of 256-bit vectorized squeeze and 64-bit scalar squeeze
(`main.tex:232-233`). -/
theorem vec256SqueezeBlock_eq_scalarSqueezeBlock {r : ℕ} (hr : r ≤ 25) (s : KeccakState) :
    vec256SqueezeBlock hr s = scalarSqueezeBlock hr s := by
  funext k
  unfold vec256SqueezeBlock scalarSqueezeBlock
  dsimp only
  split_ifs with hburst
  · rw [stateChunk256, unpackVec256_packVec256]
    have hidx : 4 * (k.val / 4) + k.val % 4 = k.val := Nat.div_add_mod _ 4
    have hfin25 :
        (⟨4 * (k.val / 4) + k.val % 4, by omega⟩ : Fin 25) = ⟨k.val, by omega⟩ :=
      Fin.ext hidx
    simp only [hfin25]
  · rfl

/-- Scalar sponge absorb phase over a sequence of rate blocks. -/
def scalarAbsorb {r : ℕ} (rcs : List (BitVec 64)) (blocks : List (Fin r → BitVec 64))
    (init : KeccakState) : KeccakState :=
  blocks.foldl (fun st blk ↦ keccakF rcs (scalarAbsorbBlock blk st)) init

/-- Vectorized 256-bit sponge absorb phase over a sequence of rate blocks (`main.tex:232-233`). -/
def vec256Absorb {r : ℕ} (hr : r ≤ 25) (rcs : List (BitVec 64))
    (blocks : List (Fin r → BitVec 64)) (init : KeccakState) : KeccakState :=
  blocks.foldl (fun st blk ↦ keccakF rcs (vec256AbsorbBlock hr blk st)) init

/-- Scalar sponge squeeze phase producing `outBlocks` rate blocks. -/
def scalarSqueeze {r : ℕ} (hr : r ≤ 25) (rcs : List (BitVec 64)) :
    ℕ → KeccakState → List (Fin r → BitVec 64)
  | 0, _ => []
  | n + 1, st => scalarSqueezeBlock hr st :: scalarSqueeze hr rcs n (keccakF rcs st)

/-- Vectorized 256-bit sponge squeeze phase producing `outBlocks` rate blocks
(`main.tex:232-233`). -/
def vec256Squeeze {r : ℕ} (hr : r ≤ 25) (rcs : List (BitVec 64)) :
    ℕ → KeccakState → List (Fin r → BitVec 64)
  | 0, _ => []
  | n + 1, st => vec256SqueezeBlock hr st :: vec256Squeeze hr rcs n (keccakF rcs st)

/-- Full scalar sponge execution (absorb then squeeze). -/
def scalarSponge {r : ℕ} (hr : r ≤ 25) (rcs : List (BitVec 64))
    (blocks : List (Fin r → BitVec 64)) (outBlocks : ℕ) : List (Fin r → BitVec 64) :=
  scalarSqueeze hr rcs outBlocks (scalarAbsorb rcs blocks keccakZeroState)

/-- Full vectorized 256-bit sponge execution (absorb then squeeze, `main.tex:232-233`). -/
def vec256Sponge {r : ℕ} (hr : r ≤ 25) (rcs : List (BitVec 64))
    (blocks : List (Fin r → BitVec 64)) (outBlocks : ℕ) : List (Fin r → BitVec 64) :=
  vec256Squeeze hr rcs outBlocks (vec256Absorb hr rcs blocks keccakZeroState)

/-- Multi-block vectorized 256-bit absorb equals scalar absorb. -/
theorem vec256Absorb_eq_scalarAbsorb {r : ℕ} (hr : r ≤ 25) (rcs : List (BitVec 64))
    (blocks : List (Fin r → BitVec 64)) (init : KeccakState) :
    vec256Absorb hr rcs blocks init = scalarAbsorb rcs blocks init := by
  induction blocks generalizing init with
  | nil => rfl
  | cons blk rest ih =>
    simp only [vec256Absorb, scalarAbsorb, List.foldl_cons]
    rw [vec256AbsorbBlock_eq_scalarAbsorbBlock hr blk init]
    exact ih _

/-- Multi-block vectorized 256-bit squeeze equals scalar squeeze. -/
theorem vec256Squeeze_eq_scalarSqueeze {r : ℕ} (hr : r ≤ 25) (rcs : List (BitVec 64))
    (outBlocks : ℕ) (st : KeccakState) :
    vec256Squeeze hr rcs outBlocks st = scalarSqueeze hr rcs outBlocks st := by
  induction outBlocks generalizing st with
  | zero => rfl
  | succ n ih =>
    simp only [vec256Squeeze, scalarSqueeze, vec256SqueezeBlock_eq_scalarSqueezeBlock, ih]

/-- End-to-end equivalence of vectorized 256-bit sponge and scalar 64-bit sponge
(Section 3.3.1, `main.tex:232-233`). -/
theorem vec256Sponge_eq_scalarSponge {r : ℕ} (hr : r ≤ 25) (rcs : List (BitVec 64))
    (blocks : List (Fin r → BitVec 64)) (outBlocks : ℕ) :
    vec256Sponge hr rcs blocks outBlocks = scalarSponge hr rcs blocks outBlocks := by
  rw [vec256Sponge, scalarSponge, vec256Absorb_eq_scalarAbsorb, vec256Squeeze_eq_scalarSqueeze]

/-- SHAKE256 specialization (`r = 17` lanes = `1088` bits, 24 Keccak-f[1600] rounds):
vectorized 256-bit I/O (four 256-bit bursts + 1 trailing 64-bit lane) agrees bit-for-bit with
scalar SHAKE256. -/
theorem vec256Shake256_eq_scalarShake256 (blocks : List (Fin shake256RateLanes → BitVec 64))
    (outBlocks : ℕ) :
    vec256Sponge (by decide : shake256RateLanes ≤ 25) keccakF1600RoundConstants blocks outBlocks =
      scalarSponge (by decide : shake256RateLanes ≤ 25) keccakF1600RoundConstants
        blocks outBlocks :=
  vec256Sponge_eq_scalarSponge _ _ _ _

end VectorizedIO

/-! ### Multi-buffer `B`-way lane-interleaved Keccak/SHAKE (`main.tex:235-236`) -/

section MultiBufferBatch

/-- `B`-way lane-interleaved Keccak state (structure-of-arrays SIMD layout storing lane `(x, y)`
across all `B` concurrent instances together; `B = 4` for AVX2 256-bit registers,
`main.tex:83, 235-236`). -/
abbrev BatchKeccakState (B : ℕ) : Type := Fin 5 → Fin 5 → (Fin B → BitVec 64)

/-- Extract the scalar `KeccakState` of batch instance `j : Fin B`. -/
def extractLane {B : ℕ} (bst : BatchKeccakState B) (j : Fin B) : KeccakState :=
  fun x y ↦ bst x y j

/-- Pack `B` independent scalar Keccak states into a lane-interleaved `BatchKeccakState B`. -/
def interleaveStates {B : ℕ} (sts : Fin B → KeccakState) : BatchKeccakState B :=
  fun x y j ↦ sts j x y

/-- Zero-initialized `B`-way batch Keccak state. -/
def batchZeroState (B : ℕ) : BatchKeccakState B :=
  fun _ _ _ ↦ 0#64

/-- `B`-way SIMD column parity for batch `θ`. -/
def batchColumnParity {B : ℕ} (bst : BatchKeccakState B) (x : Fin 5) : Fin B → BitVec 64 :=
  fun j ↦ bst x 0 j ^^^ bst x 1 j ^^^ bst x 2 j ^^^ bst x 3 j ^^^ bst x 4 j

/-- `B`-way lane-interleaved Keccak `θ` step. -/
def batchTheta {B : ℕ} (bst : BatchKeccakState B) : BatchKeccakState B :=
  fun x y j ↦
    let d := batchColumnParity bst (x - 1) j ^^^ (batchColumnParity bst (x + 1) j).rotateLeft 1
    bst x y j ^^^ d

/-- `B`-way lane-interleaved Keccak `ρ` step. -/
def batchRho {B : ℕ} (bst : BatchKeccakState B) : BatchKeccakState B :=
  fun x y j ↦ (bst x y j).rotateLeft (keccakRhoOffset x y)

/-- `B`-way lane-interleaved Keccak `π` step. -/
def batchPi {B : ℕ} (bst : BatchKeccakState B) : BatchKeccakState B :=
  fun x y j ↦ bst (x + 3 * y) x j

/-- `B`-way lane-interleaved Keccak `χ` step. -/
def batchChi {B : ℕ} (bst : BatchKeccakState B) : BatchKeccakState B :=
  fun x y j ↦ bst x y j ^^^ (~~~ (bst (x + 1) y j) &&& bst (x + 2) y j)

/-- `B`-way lane-interleaved Keccak `ι` step. -/
def batchIota {B : ℕ} (rc : BitVec 64) (bst : BatchKeccakState B) : BatchKeccakState B :=
  fun x y j ↦ if x = 0 ∧ y = 0 then bst x y j ^^^ rc else bst x y j

/-- Single `B`-way lane-interleaved Keccak round. -/
def batchKeccakRound {B : ℕ} (rc : BitVec 64) (bst : BatchKeccakState B) : BatchKeccakState B :=
  batchIota rc (batchChi (batchPi (batchRho (batchTheta bst))))

/-- Iterated `B`-way lane-interleaved Keccak-f permutation. -/
def batchKeccakF {B : ℕ} (rcs : List (BitVec 64)) (bst : BatchKeccakState B) :
    BatchKeccakState B :=
  rcs.foldl (fun st rc ↦ batchKeccakRound rc st) bst

/-- `B`-way lane-interleaved absorb of one batch of rate blocks. -/
def batchAbsorbBlock {B r : ℕ} (blks : Fin B → Fin r → BitVec 64)
    (bst : BatchKeccakState B) : BatchKeccakState B :=
  fun x y j ↦
    if h : (laneIndex x y).val < r then
      bst x y j ^^^ blks j ⟨(laneIndex x y).val, h⟩
    else
      bst x y j

/-- `B`-way lane-interleaved squeeze of one batch of rate blocks. -/
def batchSqueezeBlock {B r : ℕ} (hr : r ≤ 25) (bst : BatchKeccakState B) :
    Fin B → Fin r → BitVec 64 :=
  fun j k ↦
    let coords := laneCoords ⟨k.val, by omega⟩
    bst coords.1 coords.2 j

/-- `B`-way lane-interleaved multi-block absorb. -/
def batchAbsorb {B r : ℕ} (rcs : List (BitVec 64))
    (blocks : List (Fin B → Fin r → BitVec 64)) (init : BatchKeccakState B) :
    BatchKeccakState B :=
  blocks.foldl (fun st blks ↦ batchKeccakF rcs (batchAbsorbBlock blks st)) init

/-- `B`-way lane-interleaved multi-block squeeze. -/
def batchSqueeze {B r : ℕ} (hr : r ≤ 25) (rcs : List (BitVec 64)) :
    ℕ → BatchKeccakState B → List (Fin B → Fin r → BitVec 64)
  | 0, _ => []
  | n + 1, st => batchSqueezeBlock hr st :: batchSqueeze hr rcs n (batchKeccakF rcs st)

/-- End-to-end `B`-way lane-interleaved multi-buffer SHAKE sponge (`main.tex:235-236`). -/
def batchSponge {B r : ℕ} (hr : r ≤ 25) (rcs : List (BitVec 64))
    (blocks : List (Fin B → Fin r → BitVec 64)) (outBlocks : ℕ) :
    List (Fin B → Fin r → BitVec 64) :=
  batchSqueeze hr rcs outBlocks (batchAbsorb rcs blocks (batchZeroState B))

/-- Extracting lane `j` commutes with a single `B`-way Keccak round. -/
theorem extractLane_batchKeccakRound {B : ℕ} (rc : BitVec 64) (bst : BatchKeccakState B)
    (j : Fin B) :
    extractLane (batchKeccakRound rc bst) j = keccakRound rc (extractLane bst j) := by
  rfl

/-- Extracting lane `j` commutes with the full iterated `B`-way Keccak-f permutation. -/
theorem batchKeccakF_extractLane {B : ℕ} (rcs : List (BitVec 64)) (bst : BatchKeccakState B)
    (j : Fin B) :
    extractLane (batchKeccakF rcs bst) j = keccakF rcs (extractLane bst j) := by
  induction rcs generalizing bst with
  | nil => rfl
  | cons rc rest ih =>
    simp only [batchKeccakF, keccakF, List.foldl_cons]
    exact ih (batchKeccakRound rc bst)

/-- Extracting lane `j` commutes with `B`-way multi-block absorb. -/
theorem batchAbsorb_extractLane {B r : ℕ} (rcs : List (BitVec 64))
    (blocks : List (Fin B → Fin r → BitVec 64)) (init : BatchKeccakState B) (j : Fin B) :
    extractLane (batchAbsorb rcs blocks init) j =
      scalarAbsorb rcs (blocks.map fun blks ↦ blks j) (extractLane init j) := by
  induction blocks generalizing init with
  | nil => rfl
  | cons blks rest ih =>
    simp only [batchAbsorb, scalarAbsorb, List.map_cons, List.foldl_cons]
    have hstep := ih (batchKeccakF rcs (batchAbsorbBlock blks init))
    simp only [batchAbsorb, scalarAbsorb] at hstep
    rw [hstep, batchKeccakF_extractLane]
    rfl

/-- Extracting lane `j` commutes with `B`-way multi-block squeeze. -/
theorem batchSqueeze_extractLane {B r : ℕ} (hr : r ≤ 25) (rcs : List (BitVec 64))
    (outBlocks : ℕ) (st : BatchKeccakState B) (j : Fin B) :
    (batchSqueeze hr rcs outBlocks st).map (fun out ↦ out j) =
      scalarSqueeze hr rcs outBlocks (extractLane st j) := by
  induction outBlocks generalizing st with
  | zero => rfl
  | succ n ih =>
    simp only [batchSqueeze, scalarSqueeze, List.map_cons, ih, batchKeccakF_extractLane]
    rfl

/-- **Multi-buffer batch equivalence (Section 3.3.2, `main.tex:235-236`)**:
running `B`-way lane-interleaved SHAKE produces bit-for-bit identical output blocks on every
instance `j : Fin B` to running an independent scalar SHAKE instance on stream `j`. -/
theorem batchSponge_extractLane {B r : ℕ} (hr : r ≤ 25) (rcs : List (BitVec 64))
    (blocks : List (Fin B → Fin r → BitVec 64)) (outBlocks : ℕ) (j : Fin B) :
    (batchSponge hr rcs blocks outBlocks).map (fun out ↦ out j) =
      scalarSponge hr rcs (blocks.map fun blks ↦ blks j) outBlocks := by
  rw [batchSponge, scalarSponge, batchSqueeze_extractLane, batchAbsorb_extractLane]
  rfl

/-- **Lane non-interference in multi-buffer SHAKE**: modifying any other streams `j' ≠ j` in a
`B`-way batch leaves instance `j`'s output bit-for-bit unchanged. -/
theorem batchSponge_lane_independent {B r : ℕ} (hr : r ≤ 25) (rcs : List (BitVec 64))
    (blocks₁ blocks₂ : List (Fin B → Fin r → BitVec 64)) (outBlocks : ℕ) (j : Fin B)
    (hj : blocks₁.map (fun blks ↦ blks j) = blocks₂.map (fun blks ↦ blks j)) :
    (batchSponge hr rcs blocks₁ outBlocks).map (fun out ↦ out j) =
      (batchSponge hr rcs blocks₂ outBlocks).map (fun out ↦ out j) := by
  rw [batchSponge_extractLane, batchSponge_extractLane, hj]

/-- Non-degenerate 4-way AVX2 SHAKE256 instantiation witness (`B = 4`, `r = 17`, 24 rounds):
distinct input streams in lanes `0` and `1` produce independent scalar SHAKE256 outputs. -/
theorem avx2_batchShake256_witness :
    let blk : Fin 4 → Fin shake256RateLanes → BitVec 64 :=
      fun j k ↦ BitVec.ofNat 64 (j.val * 100 + k.val + 1)
    ∀ j : Fin 4,
      (batchSponge (by decide : shake256RateLanes ≤ 25) keccakF1600RoundConstants [blk] 2).map
        (fun out ↦ out j) =
      vec256Sponge (by decide : shake256RateLanes ≤ 25) keccakF1600RoundConstants [blk j] 2 := by
  intro blk j
  rw [batchSponge_extractLane, vec256Sponge_eq_scalarSponge]
  rfl

end MultiBufferBatch

end Papers.arxiv_2512_12904
