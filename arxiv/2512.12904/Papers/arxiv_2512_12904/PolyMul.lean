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

public import Papers.arxiv_2512_12904.Defs

/-!
# Sparse-by-Dense Polynomial Multiplication, Word/Bit Rotation, and Threshold-Aware Scheduling

Formalization of Section 3.2 (`\label{sec:Mul}`, Equation (1) `\label{eq:multiply}`,
`main.tex:201-225`) of *OptHQC: Optimize HQC for High-Performance Post-Quantum Cryptography*
(`arXiv:2512.12904`).

## Main definitions

* `Papers.arxiv_2512_12904.sparseDenseMul`, `sparseDenseVecMul`: sparse-by-dense polynomial
  multiplication synthesized as the XOR-superposition of cyclic rotations indexed by `Supp(a₁)`
  (Equation (1), `main.tex:207-210`).
* `Papers.arxiv_2512_12904.WordBuf`, `packBits`, `unpackBits`, `maskModN`, `IsMasked`:
  contiguous `W`-bit word-array representation of polynomials in `F_2[X] / (X^N - 1)` aligned
  to AVX2 widths (`W = 64`, `4 ∣ L`) with modulus-enforcing tail masking (`main.tex:216`).
* `Papers.arxiv_2512_12904.shlWordBuf`, `shrWordBuf`, `cyclicWordRotate`, `sparseWordMul`:
  coarse word rotation + fine intra-word bit rotation with adjacent-word carry propagation and
  final `(X^N - 1)` tail masking (`main.tex:213-218`).
* `Papers.arxiv_2512_12904.densePolyMul`, `sparsePolyMul`, `adaptiveWordMul`: threshold-aware
  hybrid multiplication scheduler switching between sparse word-rotation and dense modular
  multiplication based on Hamming weight `ω(a₁)` (`main.tex:221-225`).

## Main results

* `Papers.arxiv_2512_12904.eq_multiply`: exact proof of Equation (1) (`main.tex:209`),
  `a₁ * a₂ = ∑ i ∈ polySupport a₁, (cyclicX N) ^ i.val * a₂`.
* `Papers.arxiv_2512_12904.polyWeight_mul_le`: Hamming-weight submultiplicativity
  `polyWeight (a₁ * a₂) ≤ polyWeight a₁ * polyWeight a₂`.
* `Papers.arxiv_2512_12904.unpackBits_cyclicWordRotate`, `cyclicWordRotate_packBits`:
  exactness of coarse-word + fine-bit carry-propagating cyclic rotation with tail masking for
  all `0 < W`, `0 < N`, `N ≤ L * W`, and shift `s`.
* `Papers.arxiv_2512_12904.unpackBits_sparseWordMul`, `sparseWordMul_packBits`: exactness of
  word-level sparse-by-dense XOR accumulation.
* `Papers.arxiv_2512_12904.adaptiveWordMul_eq_mul`: semantic equivalence of the
  threshold-aware hybrid scheduler for every threshold `τ : ℕ`.
-/

public section

open Finset Polynomial TauCeti

namespace Papers.arxiv_2512_12904

/-! ### Equation (1): Sparse-by-dense superposition of cyclic rotations (`main.tex:207-211`) -/

section SparseDenseEquation

/-- Support of a binary coefficient vector `v : Fin N → ZMod 2`. -/
def vecSupport {N : ℕ} (v : Fin N → ZMod 2) : Finset (Fin N) :=
  Finset.univ.filter fun i ↦ v i ≠ 0

/-- Membership in `vecSupport v` characterizes nonzero coordinates. -/
theorem mem_vecSupport_iff {N : ℕ} {v : Fin N → ZMod 2} {i : Fin N} :
    i ∈ vecSupport v ↔ v i ≠ 0 := by
  simp [vecSupport]

/-- The cardinality of `vecSupport v` equals `hammingNorm v`. -/
theorem card_vecSupport_eq_hammingNorm {N : ℕ} (v : Fin N → ZMod 2) :
    #(vecSupport v) = hammingNorm v := by
  rfl

/-- `vecSupport (polyToVec N a)` equals `polySupport a`. -/
theorem vecSupport_polyToVec {N : ℕ} [NeZero N] (a : CyclicPolyRing N) :
    vecSupport (polyToVec N a) = polySupport a := by
  ext i
  rw [mem_vecSupport_iff, mem_polySupport_iff]

/-- Ring-level sparse-by-dense multiplication (RHS of Equation (1), `main.tex:209`). -/
noncomputable def sparseDenseMul {N : ℕ} [NeZero N] (a₁ a₂ : CyclicPolyRing N) :
    CyclicPolyRing N :=
  ∑ i ∈ polySupport a₁, (cyclicX N) ^ i.val * a₂

/-- Vector-level sparse-by-dense multiplication as XOR-superposition of cyclic rotations
(`main.tex:209-211`). -/
def sparseDenseVecMul {N : ℕ} (v₁ v₂ : Fin N → ZMod 2) : Fin N → ZMod 2 :=
  ∑ i ∈ vecSupport v₁, cyclicShiftPow N i.val v₂

/-- **Equation (1) (`\label{eq:multiply}`, `main.tex:209`)**:
`a₁(X) · a₂(X) mod (X^N - 1) = ⊕_{i ∈ Supp(a₁)} X^i · a₂(X)` in `CyclicPolyRing N`. -/
theorem eq_multiply {N : ℕ} [NeZero N] (a₁ a₂ : CyclicPolyRing N) :
    a₁ * a₂ = sparseDenseMul a₁ a₂ := by
  calc a₁ * a₂
      = (∑ i ∈ polySupport a₁, (cyclicX N) ^ i.val) * a₂ := by
          rw [← eq_sum_polySupport_X_pow a₁]
    _ = ∑ i ∈ polySupport a₁, (cyclicX N) ^ i.val * a₂ := Finset.sum_mul _ _ _
    _ = sparseDenseMul a₁ a₂ := rfl

/-- Vector-level form of Equation (1): `polyToVec (a₁ * a₂)` equals the sum of `ω(a₁)` cyclic
shifts of `polyToVec a₂` indexed by `Supp(a₁)`. -/
theorem polyToVec_mul_eq_sparseDenseVecMul {N : ℕ} [NeZero N] (a₁ a₂ : CyclicPolyRing N) :
    polyToVec N (a₁ * a₂) = sparseDenseVecMul (polyToVec N a₁) (polyToVec N a₂) := by
  rw [eq_multiply, sparseDenseMul, map_sum, sparseDenseVecMul, vecSupport_polyToVec]
  refine Finset.sum_congr rfl fun i _ ↦ polyToVec_X_pow_mul i.val a₂

/-- Submultiplicativity of Hamming weight in `CyclicPolyRing N`:
`ω(a₁ · a₂) ≤ ω(a₁) · ω(a₂)`, immediate from Equation (1) (`main.tex:209-211`). -/
theorem polyWeight_mul_le {N : ℕ} [NeZero N] (a₁ a₂ : CyclicPolyRing N) :
    polyWeight (a₁ * a₂) ≤ polyWeight a₁ * polyWeight a₂ := by
  rw [eq_multiply, sparseDenseMul]
  calc polyWeight (∑ i ∈ polySupport a₁, (cyclicX N) ^ i.val * a₂)
      ≤ ∑ i ∈ polySupport a₁, polyWeight ((cyclicX N) ^ i.val * a₂) :=
        polyWeight_sum_le _ _
    _ = ∑ _i ∈ polySupport a₁, polyWeight a₂ :=
        Finset.sum_congr rfl fun i _ ↦ polyWeight_X_pow_mul i.val a₂
    _ = #(polySupport a₁) * polyWeight a₂ := by simp
    _ = polyWeight a₁ * polyWeight a₂ := by rw [card_polySupport]

end SparseDenseEquation

/-! ### Section 3.2.1: AVX-aligned word and bit rotation with tail masking (`main.tex:213-218`) -/

section WordBitRotation

private theorem mul_right_add_div {W : ℕ} (hW : 0 < W) (q r : ℕ) (hr : r < W) :
    (q * W + r) / W = q := by
  rw [mul_comm, Nat.mul_add_div hW, Nat.div_eq_of_lt hr, add_zero]

private theorem mul_right_add_mod {W : ℕ} (q r : ℕ) (hr : r < W) :
    (q * W + r) % W = r := by
  rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

private theorem div_lt_of_lt_mul_right {a L W : ℕ} (h : a < L * W) : a / W < L :=
  Nat.div_lt_of_lt_mul (by rwa [mul_comm])

/-- Construct a `W`-bit vector from a bit predicate `f : ℕ → Bool` on positions `0, ..., W - 1`. -/
def bitVecOfFun : (W : ℕ) → (ℕ → Bool) → BitVec W
  | 0, _ => 0#0
  | W + 1, f => BitVec.cons (f W) (bitVecOfFun W f)

/-- Bit `i < W` of `bitVecOfFun W f` equals `f i`. -/
theorem getLsbD_bitVecOfFun (W : ℕ) (f : ℕ → Bool) {i : ℕ} (hi : i < W) :
    (bitVecOfFun W f).getLsbD i = f i := by
  induction W with
  | zero => omega
  | succ W ih =>
    unfold bitVecOfFun
    rw [BitVec.getLsbD_cons]
    by_cases h : i = W
    · simp [h]
    · simp [h, ih (by omega)]

/-- Map `ZMod 2` to `Bool` (`0 ↦ false`, `1 ↦ true`). -/
def zmod2ToBool (x : ZMod 2) : Bool := decide (x ≠ 0)

/-- Map `Bool` to `ZMod 2` (`false ↦ 0`, `true ↦ 1`). -/
def boolToZMod2 (b : Bool) : ZMod 2 := if b then 1 else 0

/-- `boolToZMod2` is left-inverse to `zmod2ToBool`. -/
@[simp]
theorem boolToZMod2_zmod2ToBool : ∀ x : ZMod 2, boolToZMod2 (zmod2ToBool x) = x := by
  decide

/-- `zmod2ToBool` is left-inverse to `boolToZMod2`. -/
@[simp]
theorem zmod2ToBool_boolToZMod2 : ∀ b : Bool, zmod2ToBool (boolToZMod2 b) = b := by
  decide

/-- Boolean XOR translates to addition in `ZMod 2`. -/
theorem boolToZMod2_xor : ∀ a b : Bool,
    boolToZMod2 (a ^^ b) = boolToZMod2 a + boolToZMod2 b := by
  decide

/-- Addition in `ZMod 2` translates to Boolean XOR. -/
theorem zmod2ToBool_add : ∀ x y : ZMod 2,
    zmod2ToBool (x + y) = (zmod2ToBool x ^^ zmod2ToBool y) := by
  decide

/-- Contiguous array of `L` machine words of width `W` bits (e.g. `W = 64`, `4 ∣ L` for AVX2,
`main.tex:216`). -/
abbrev WordBuf (W L : ℕ) : Type := Fin L → BitVec W

/-- AVX2 256-bit-aligned count of 64-bit words covering `N` bits (`4 * ⌈N / 256⌉`). -/
def avx2WordCount (N : ℕ) : ℕ := 4 * ((N + 255) / 256)

/-- `avx2WordCount N` is divisible by 4 (256-bit AVX2 alignment). -/
theorem four_dvd_avx2WordCount (N : ℕ) : 4 ∣ avx2WordCount N :=
  ⟨(N + 255) / 256, rfl⟩

/-- `avx2WordCount N` 64-bit words hold at least `N` bits. -/
theorem le_avx2WordCount_mul_64 (N : ℕ) : N ≤ avx2WordCount N * 64 := by
  unfold avx2WordCount
  omega

/-- Bitwise XOR of two `WordBuf W L` buffers across all lanes. -/
def wordBufXor {W L : ℕ} (a b : WordBuf W L) : WordBuf W L :=
  fun w ↦ a w ^^^ b w

/-- All-zero `WordBuf W L`. -/
def wordBufZero (W L : ℕ) : WordBuf W L :=
  fun _ ↦ 0#W

/-- Commutativity of `wordBufXor`. -/
theorem wordBufXor_comm {W L : ℕ} (a b : WordBuf W L) :
    wordBufXor a b = wordBufXor b a := by
  funext w
  exact BitVec.xor_comm (a w) (b w)

/-- Associativity of `wordBufXor`. -/
theorem wordBufXor_assoc {W L : ℕ} (a b c : WordBuf W L) :
    wordBufXor (wordBufXor a b) c = wordBufXor a (wordBufXor b c) := by
  funext w
  exact BitVec.xor_assoc (a w) (b w) (c w)

local instance instCommutativeWordBufXor {W L : ℕ} :
    Std.Commutative (wordBufXor (W := W) (L := L)) :=
  ⟨wordBufXor_comm⟩

local instance instAssociativeWordBufXor {W L : ℕ} :
    Std.Associative (wordBufXor (W := W) (L := L)) :=
  ⟨wordBufXor_assoc⟩

/-- Pack a binary polynomial vector `v : Fin N → ZMod 2` into a contiguous buffer of `L` words
of width `W`, zero-padding any bits at positions `≥ N` (`main.tex:216`). -/
def packBits (N W L : ℕ) (v : Fin N → ZMod 2) : WordBuf W L :=
  fun w ↦ bitVecOfFun W fun b ↦
    if h : w.val * W + b < N then zmod2ToBool (v ⟨w.val * W + b, h⟩) else false

/-- Unpack a word buffer `buf : WordBuf W L` into `Fin N → ZMod 2`. -/
def unpackBits (N W L : ℕ) (hNL : N ≤ L * W) (buf : WordBuf W L) :
    Fin N → ZMod 2 :=
  fun i ↦
    boolToZMod2 ((buf ⟨i.val / W,
      Nat.div_lt_of_lt_mul (mul_comm L W ▸ lt_of_lt_of_le i.isLt hNL)⟩).getLsbD
      (i.val % W))

/-- Tail mask for word index `w` enforcing the `(X^N - 1)` modulus by clearing all bits at global
positions `w * W + b ≥ N` (`main.tex:216`). -/
def maskWord (N W w : ℕ) : BitVec W :=
  bitVecOfFun W fun b ↦ decide (w * W + b < N)

/-- Apply the modulus-`N` tail mask across all words of a `WordBuf W L` (`main.tex:216`). -/
def maskModN (N W L : ℕ) (buf : WordBuf W L) : WordBuf W L :=
  fun w ↦ buf w &&& maskWord N W w.val

/-- Predicate asserting that all padding bits at global positions `≥ N` are zero. -/
def IsMasked (N W L : ℕ) (buf : WordBuf W L) : Prop :=
  maskModN N W L buf = buf

/-- Bitwise characterization of `IsMasked`. -/
theorem isMasked_iff {N W L : ℕ} {buf : WordBuf W L} :
    IsMasked N W L buf ↔
      ∀ (w : Fin L) (b : ℕ), b < W → N ≤ w.val * W + b → (buf w).getLsbD b = false := by
  constructor
  · intro h w b hb hge
    have hbit : (maskModN N W L buf w).getLsbD b = (buf w).getLsbD b := by
      rw [h]
    rw [maskModN, BitVec.getLsbD_and, maskWord, getLsbD_bitVecOfFun W _ hb] at hbit
    have hnot : ¬ (w.val * W + b < N) := by omega
    simpa [hnot] using hbit.symm
  · intro h
    funext w
    apply BitVec.eq_of_getLsbD_eq
    intro b hb
    rw [maskModN, BitVec.getLsbD_and, maskWord, getLsbD_bitVecOfFun W _ hb]
    by_cases hlt : w.val * W + b < N
    · simp [hlt]
    · simp [hlt, h w b hb (by omega)]

/-- `packBits` always produces a masked buffer. -/
theorem isMasked_packBits (N W L : ℕ) (v : Fin N → ZMod 2) :
    IsMasked N W L (packBits N W L v) := by
  rw [isMasked_iff]
  intro w b hb hge
  rw [packBits, getLsbD_bitVecOfFun W _ hb]
  have hnot : ¬ (w.val * W + b < N) := by omega
  simp [hnot]

/-- `maskModN` is idempotent: its output is always masked. -/
theorem isMasked_maskModN (N W L : ℕ) (buf : WordBuf W L) :
    IsMasked N W L (maskModN N W L buf) := by
  rw [isMasked_iff]
  intro w b hb hge
  rw [maskModN, BitVec.getLsbD_and, maskWord, getLsbD_bitVecOfFun W _ hb]
  have hnot : ¬ (w.val * W + b < N) := by omega
  simp [hnot]

/-- Unpacking a packed buffer recovers the exact vector `v`. -/
theorem unpackBits_packBits (N W L : ℕ) (hW : 0 < W) (hNL : N ≤ L * W) (v : Fin N → ZMod 2) :
    unpackBits N W L hNL (packBits N W L v) = v := by
  funext i
  unfold unpackBits packBits
  rw [getLsbD_bitVecOfFun W _ (Nat.mod_lt i.val hW)]
  have hdiv : i.val / W * W + i.val % W = i.val := by
    rw [mul_comm]
    exact Nat.div_add_mod i.val W
  have hlt : i.val / W * W + i.val % W < N := by omega
  simp only [hlt, dite_true, boolToZMod2_zmod2ToBool]
  congr 1
  exact Fin.ext hdiv

/-- Packing an unpacked masked buffer recovers the exact buffer. -/
theorem packBits_unpackBits {N W L : ℕ} (hW : 0 < W) (hNL : N ≤ L * W) {buf : WordBuf W L}
    (hmask : IsMasked N W L buf) :
    packBits N W L (unpackBits N W L hNL buf) = buf := by
  funext w
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  rw [packBits, getLsbD_bitVecOfFun W _ hb]
  by_cases hlt : w.val * W + b < N
  · simp only [hlt, dite_true, unpackBits, zmod2ToBool_boolToZMod2]
    have hq : (w.val * W + b) / W = w.val := mul_right_add_div hW w.val b hb
    have hr : (w.val * W + b) % W = b := mul_right_add_mod w.val b hb
    have hfin :
        (⟨(w.val * W + b) / W,
          Nat.div_lt_of_lt_mul (mul_comm L W ▸ lt_of_lt_of_le hlt hNL)⟩ : Fin L) = w :=
      Fin.ext hq
    rw [hfin, hr]
  · simp only [hlt, dite_false]
    exact (isMasked_iff.mp hmask w b hb (by omega)).symm

/-- Masking leaves all active polynomial bits `< N` unchanged under `unpackBits`. -/
theorem unpackBits_maskModN (N W L : ℕ) (hW : 0 < W) (hNL : N ≤ L * W) (buf : WordBuf W L) :
    unpackBits N W L hNL (maskModN N W L buf) = unpackBits N W L hNL buf := by
  funext i
  unfold unpackBits maskModN
  rw [BitVec.getLsbD_and, maskWord, getLsbD_bitVecOfFun W _ (Nat.mod_lt i.val hW)]
  have hlt : i.val / W * W + i.val % W < N := by
    have hdm : W * (i.val / W) + i.val % W = i.val := Nat.div_add_mod i.val W
    have hmul : i.val / W * W = W * (i.val / W) := mul_comm _ _
    omega
  simp [hlt]

/-- `unpackBits` maps all-zero word buffers to `0`. -/
theorem unpackBits_wordBufZero (N W L : ℕ) (hNL : N ≤ L * W) :
    unpackBits N W L hNL (wordBufZero W L) = 0 := by
  funext i
  simp [unpackBits, wordBufZero, boolToZMod2]

/-- `unpackBits` maps lane-wise word XOR to vector addition over `ZMod 2`. -/
theorem unpackBits_wordBufXor (N W L : ℕ) (hNL : N ≤ L * W) (a b : WordBuf W L) :
    unpackBits N W L hNL (wordBufXor a b) =
      unpackBits N W L hNL a + unpackBits N W L hNL b := by
  funext i
  simp only [unpackBits, wordBufXor, Pi.add_apply, BitVec.getLsbD_xor, boolToZMod2_xor]

/-- Non-wrapping left shift of a `W`-bit word buffer by `s` bit positions, decomposed into a
coarse word shift `q = s / W` and fine intra-word bit shift `r = s % W` with adjacent-word carry
bits across `W`-bit boundaries (and pure word shift when `r = 0`, `main.tex:214`). -/
def shlWordBuf (W L : ℕ) (s : ℕ) (buf : WordBuf W L) : WordBuf W L :=
  let q := s / W
  let r := s % W
  fun w ↦
    if r = 0 then
      if q ≤ w.val then buf ⟨w.val - q, Nat.lt_of_le_of_lt (Nat.sub_le _ _) w.isLt⟩ else 0#W
    else
      let lo :=
        if q ≤ w.val then
          buf ⟨w.val - q, Nat.lt_of_le_of_lt (Nat.sub_le _ _) w.isLt⟩ <<< r
        else 0#W
      let hi :=
        if q + 1 ≤ w.val then
          buf ⟨w.val - q - 1,
            Nat.lt_of_le_of_lt ((Nat.sub_le _ _).trans (Nat.sub_le _ _)) w.isLt⟩ >>> (W - r)
        else 0#W
      lo ||| hi

/-- Non-wrapping right shift of a `W`-bit word buffer by `d` bit positions, decomposed into a
coarse word shift `q = d / W` and fine intra-word bit shift `r = d % W` with adjacent-word carry
bits across `W`-bit boundaries (and pure word shift when `r = 0`, `main.tex:214`). -/
def shrWordBuf (W L : ℕ) (d : ℕ) (buf : WordBuf W L) : WordBuf W L :=
  let q := d / W
  let r := d % W
  fun w ↦
    if r = 0 then
      if h : w.val + q < L then buf ⟨w.val + q, h⟩ else 0#W
    else
      let lo := if h : w.val + q < L then buf ⟨w.val + q, h⟩ >>> r else 0#W
      let hi := if h : w.val + q + 1 < L then buf ⟨w.val + q + 1, h⟩ <<< (W - r) else 0#W
      lo ||| hi

/-- Index bound helper: `w * W + b < L * W` when `w : Fin L` and `b < W`. -/
theorem word_bit_lt_mul {W L : ℕ} (w : Fin L) {b : ℕ} (hb : b < W) :
    w.val * W + b < L * W := by
  have h1 : (w.val + 1) * W ≤ L * W := Nat.mul_le_mul_right W w.isLt
  rw [Nat.add_mul, one_mul] at h1
  omega

/-- Exact bit specification of `shlWordBuf` for every `0 < W`, word `w : Fin L`, bit `b < W`,
and shift `s : ℕ`. -/
theorem getLsbD_shlWordBuf {W L : ℕ} (hW : 0 < W) (s : ℕ) (buf : WordBuf W L)
    (w : Fin L) {b : ℕ} (hb : b < W) :
    (shlWordBuf W L s buf w).getLsbD b =
      if s ≤ w.val * W + b then
        (buf ⟨(w.val * W + b - s) / W,
          Nat.div_lt_of_lt_mul (mul_comm L W ▸ lt_of_le_of_lt (Nat.sub_le _ _)
            (word_bit_lt_mul w hb))⟩).getLsbD ((w.val * W + b - s) % W)
      else
        false := by
  unfold shlWordBuf
  dsimp only
  set q := s / W with hq_def
  set r := s % W with hr_def
  have hsdm : q * W + r = s := by
    rw [hq_def, hr_def, mul_comm]
    exact Nat.div_add_mod s W
  have hrlt : r < W := hr_def ▸ Nat.mod_lt s hW
  by_cases hr0 : r = 0
  · simp only [hr0, ↓reduceIte]
    have hseq : s = q * W := by omega
    by_cases hqw : s / W ≤ w.val
    · have hqw' : q ≤ w.val := hqw
      have hle : s ≤ w.val * W + b := by
        have : q * W ≤ w.val * W := Nat.mul_le_mul_right W hqw'
        omega
      simp only [hqw, ↓reduceIte, hle]
      have hsub : w.val * W + b - s = (w.val - q) * W + b := by
        rw [hseq, Nat.sub_mul]
        have : q * W ≤ w.val * W := Nat.mul_le_mul_right W hqw'
        omega
      have hdiv : (w.val * W + b - s) / W = w.val - q := by
        rw [hsub]
        exact mul_right_add_div hW _ _ hb
      have hmod : (w.val * W + b - s) % W = b := by
        rw [hsub]
        exact mul_right_add_mod _ _ hb
      have hfin :
          (⟨w.val - s / W, Nat.lt_of_le_of_lt (Nat.sub_le _ _) w.isLt⟩ : Fin L) =
            ⟨(w.val * W + b - s) / W,
              Nat.div_lt_of_lt_mul (mul_comm L W ▸ lt_of_le_of_lt (Nat.sub_le _ _)
                (word_bit_lt_mul w hb))⟩ :=
        Fin.ext (show w.val - s / W = (w.val * W + b - s) / W from hdiv.symm)
      rw [hfin, hmod]
    · have hqw' : ¬ (q ≤ w.val) := hqw
      have hnot : ¬ (s ≤ w.val * W + b) := by
        have h1 : (w.val + 1) * W ≤ q * W := Nat.mul_le_mul_right W (by omega)
        rw [Nat.add_mul, one_mul] at h1
        omega
      simp [hqw, hnot]
  · simp only [hr0, ↓reduceIte, BitVec.getLsbD_or]
    by_cases hbr : r ≤ b
    · have hhi :
          (if s / W + 1 ≤ w.val then
              buf ⟨w.val - s / W - 1,
                Nat.lt_of_le_of_lt ((Nat.sub_le _ _).trans (Nat.sub_le _ _)) w.isLt⟩ >>>
                (W - r)
            else 0#W).getLsbD b = false := by
        split_ifs
        · rw [BitVec.getLsbD_ushiftRight]
          exact BitVec.getLsbD_of_ge _ _ (by omega)
        · exact BitVec.getLsbD_zero
      rw [hhi, Bool.or_false]
      by_cases hqw : s / W ≤ w.val
      · have hqw' : q ≤ w.val := hqw
        have hle : s ≤ w.val * W + b := by
          have : q * W ≤ w.val * W := Nat.mul_le_mul_right W hqw'
          omega
        simp only [hqw, ↓reduceIte, hle, BitVec.getLsbD_shiftLeft, hb, decide_true, Bool.true_and,
          show ¬ (b < r) by omega, decide_false, Bool.not_false]
        have hsub : w.val * W + b - s = (w.val - q) * W + (b - r) := by
          rw [← hsdm, Nat.sub_mul]
          have : q * W ≤ w.val * W := Nat.mul_le_mul_right W hqw'
          omega
        have hdiv : (w.val * W + b - s) / W = w.val - q := by
          rw [hsub]
          exact mul_right_add_div hW _ _ (by omega)
        have hmod : (w.val * W + b - s) % W = b - r := by
          rw [hsub]
          exact mul_right_add_mod _ _ (by omega)
        have hfin :
            (⟨w.val - s / W, Nat.lt_of_le_of_lt (Nat.sub_le _ _) w.isLt⟩ : Fin L) =
              ⟨(w.val * W + b - s) / W,
                Nat.div_lt_of_lt_mul (mul_comm L W ▸ lt_of_le_of_lt (Nat.sub_le _ _)
                  (word_bit_lt_mul w hb))⟩ :=
          Fin.ext (show w.val - s / W = (w.val * W + b - s) / W from hdiv.symm)
        rw [hfin, hmod]
      · have hqw' : ¬ (q ≤ w.val) := hqw
        have hnot : ¬ (s ≤ w.val * W + b) := by
          have h1 : (w.val + 1) * W ≤ q * W := Nat.mul_le_mul_right W (by omega)
          rw [Nat.add_mul, one_mul] at h1
          omega
        simp [hqw, hnot]
    · have hlo :
          (if s / W ≤ w.val then
              buf ⟨w.val - s / W, Nat.lt_of_le_of_lt (Nat.sub_le _ _) w.isLt⟩ <<< r
            else 0#W).getLsbD b = false := by
        split_ifs
        · rw [BitVec.getLsbD_shiftLeft]
          have : b < r := by omega
          simp [this]
        · exact BitVec.getLsbD_zero
      rw [hlo, Bool.false_or]
      by_cases hqw : s / W + 1 ≤ w.val
      · have hqw' : q + 1 ≤ w.val := hqw
        have hle : s ≤ w.val * W + b := by
          have h1 : (q + 1) * W ≤ w.val * W := Nat.mul_le_mul_right W hqw'
          rw [Nat.add_mul, one_mul] at h1
          omega
        simp only [hqw, ↓reduceIte, hle, BitVec.getLsbD_ushiftRight]
        have hsub : w.val * W + b - s = (w.val - q - 1) * W + (W - r + b) := by
          have h1 : (q + 1) * W ≤ w.val * W := Nat.mul_le_mul_right W hqw'
          have h2 : (w.val - q - 1) * W + (q + 1) * W = w.val * W := by
            rw [← Nat.add_mul]
            congr 1
            omega
          rw [Nat.add_mul, one_mul] at h1 h2
          omega
        have hdiv : (w.val * W + b - s) / W = w.val - q - 1 := by
          rw [hsub]
          exact mul_right_add_div hW _ _ (by omega)
        have hmod : (w.val * W + b - s) % W = W - r + b := by
          rw [hsub]
          exact mul_right_add_mod _ _ (by omega)
        have hfin :
            (⟨w.val - s / W - 1,
              Nat.lt_of_le_of_lt ((Nat.sub_le _ _).trans (Nat.sub_le _ _)) w.isLt⟩ : Fin L) =
              ⟨(w.val * W + b - s) / W,
                Nat.div_lt_of_lt_mul (mul_comm L W ▸ lt_of_le_of_lt (Nat.sub_le _ _)
                  (word_bit_lt_mul w hb))⟩ :=
          Fin.ext (show w.val - s / W - 1 = (w.val * W + b - s) / W from hdiv.symm)
        rw [hfin, hmod]
      · have hqw' : ¬ (q + 1 ≤ w.val) := hqw
        have hnot : ¬ (s ≤ w.val * W + b) := by
          have h1 : w.val * W ≤ q * W := Nat.mul_le_mul_right W (by omega)
          omega
        simp [hqw, hnot]

/-- Exact bit specification of `shrWordBuf` for every `0 < W`, word `w : Fin L`, bit `b < W`,
and shift `d : ℕ`. -/
theorem getLsbD_shrWordBuf {W L : ℕ} (hW : 0 < W) (d : ℕ) (buf : WordBuf W L)
    (w : Fin L) {b : ℕ} (hb : b < W) :
    (shrWordBuf W L d buf w).getLsbD b =
      if h : w.val * W + b + d < L * W then
        (buf ⟨(w.val * W + b + d) / W,
          Nat.div_lt_of_lt_mul (mul_comm L W ▸ h)⟩).getLsbD ((w.val * W + b + d) % W)
      else
        false := by
  unfold shrWordBuf
  dsimp only
  set q := d / W with hq_def
  set r := d % W with hr_def
  have hddm : q * W + r = d := by
    rw [hq_def, hr_def, mul_comm]
    exact Nat.div_add_mod d W
  have hrlt : r < W := hr_def ▸ Nat.mod_lt d hW
  by_cases hr0 : r = 0
  · simp only [hr0, ↓reduceIte]
    have hdeq : d = q * W := by omega
    by_cases hwq : w.val + q < L
    · have hlt : w.val * W + b + d < L * W := by
        have h1 : (w.val + q + 1) * W ≤ L * W := Nat.mul_le_mul_right W hwq
        rw [Nat.add_mul, Nat.add_mul, one_mul] at h1
        omega
      simp only [hwq, dite_true, hlt]
      have hadd : w.val * W + b + d = (w.val + q) * W + b := by
        rw [Nat.add_mul]
        omega
      have hdiv : (w.val * W + b + d) / W = w.val + q := by
        rw [hadd]
        exact mul_right_add_div hW _ _ hb
      have hmod : (w.val * W + b + d) % W = b := by
        rw [hadd]
        exact mul_right_add_mod _ _ hb
      have hfin :
          (⟨w.val + q, hwq⟩ : Fin L) =
            ⟨(w.val * W + b + d) / W, Nat.div_lt_of_lt_mul (mul_comm L W ▸ hlt)⟩ :=
        Fin.ext hdiv.symm
      rw [hfin, hmod]
    · have hnot : ¬ (w.val * W + b + d < L * W) := by
        have h1 : L * W ≤ (w.val + q) * W := Nat.mul_le_mul_right W (by omega)
        rw [Nat.add_mul] at h1
        omega
      simp [hwq, hnot]
  · simp only [hr0, ↓reduceIte, BitVec.getLsbD_or]
    by_cases hbr : b + r < W
    · have hhi :
          (if h : w.val + q + 1 < L then buf ⟨w.val + q + 1, h⟩ <<< (W - r)
            else 0#W).getLsbD b = false := by
        split_ifs
        · rw [BitVec.getLsbD_shiftLeft]
          have : b < W - r := by omega
          simp [this]
        · exact BitVec.getLsbD_zero
      rw [hhi, Bool.or_false]
      by_cases hwq : w.val + q < L
      · have hlt : w.val * W + b + d < L * W := by
          have h1 : (w.val + q + 1) * W ≤ L * W := Nat.mul_le_mul_right W hwq
          rw [Nat.add_mul, Nat.add_mul, one_mul] at h1
          omega
        simp only [hwq, dite_true, hlt, BitVec.getLsbD_ushiftRight]
        have hadd : w.val * W + b + d = (w.val + q) * W + (r + b) := by
          rw [Nat.add_mul]
          omega
        have hdiv : (w.val * W + b + d) / W = w.val + q := by
          rw [hadd]
          exact mul_right_add_div hW _ _ (by omega)
        have hmod : (w.val * W + b + d) % W = r + b := by
          rw [hadd]
          exact mul_right_add_mod _ _ (by omega)
        have hfin :
            (⟨w.val + q, hwq⟩ : Fin L) =
              ⟨(w.val * W + b + d) / W, Nat.div_lt_of_lt_mul (mul_comm L W ▸ hlt)⟩ :=
          Fin.ext hdiv.symm
        rw [hfin, hmod]
      · have hnot : ¬ (w.val * W + b + d < L * W) := by
          have h1 : L * W ≤ (w.val + q) * W := Nat.mul_le_mul_right W (by omega)
          rw [Nat.add_mul] at h1
          omega
        simp [hwq, hnot]
    · have hlo :
          (if h : w.val + q < L then buf ⟨w.val + q, h⟩ >>> r
            else 0#W).getLsbD b = false := by
        split_ifs
        · rw [BitVec.getLsbD_ushiftRight]
          exact BitVec.getLsbD_of_ge _ _ (by omega)
        · exact BitVec.getLsbD_zero
      rw [hlo, Bool.false_or]
      by_cases hwq : w.val + q + 1 < L
      · have hlt : w.val * W + b + d < L * W := by
          have h1 : (w.val + q + 2) * W ≤ L * W := Nat.mul_le_mul_right W hwq
          rw [Nat.add_mul, Nat.add_mul, show 2 * W = W + W by omega] at h1
          omega
        simp only [hwq, dite_true, hlt, BitVec.getLsbD_shiftLeft, hb, decide_true, Bool.true_and,
          show ¬ (b < W - r) by omega, decide_false, Bool.not_false]
        have hadd : w.val * W + b + d = (w.val + q + 1) * W + (b - (W - r)) := by
          rw [Nat.add_mul, Nat.add_mul, one_mul]
          omega
        have hdiv : (w.val * W + b + d) / W = w.val + q + 1 := by
          rw [hadd]
          exact mul_right_add_div hW _ _ (by omega)
        have hmod : (w.val * W + b + d) % W = b - (W - r) := by
          rw [hadd]
          exact mul_right_add_mod _ _ (by omega)
        have hfin :
            (⟨w.val + q + 1, hwq⟩ : Fin L) =
              ⟨(w.val * W + b + d) / W, Nat.div_lt_of_lt_mul (mul_comm L W ▸ hlt)⟩ :=
          Fin.ext hdiv.symm
        rw [hfin, hmod]
      · have hnot : ¬ (w.val * W + b + d < L * W) := by
          have h1 : L * W ≤ (w.val + q + 1) * W := Nat.mul_le_mul_right W (by omega)
          rw [Nat.add_mul, Nat.add_mul, one_mul] at h1
          omega
        simp [hwq, hnot]

/-- Cyclic rotation of a `W`-bit word buffer by `s` positions modulo `(X^N - 1)`:
combines the coarse-word + fine-bit shifted-up buffer and wrapped-down buffer via word-wise XOR
and applies final modulus-`N` tail masking (`main.tex:213-217`). -/
def cyclicWordRotate (N W L : ℕ) (s : ℕ) (buf : WordBuf W L) : WordBuf W L :=
  let s' := s % N
  if s' = 0 then
    maskModN N W L buf
  else
    maskModN N W L fun w ↦
      shlWordBuf W L s' buf w ^^^ shrWordBuf W L (N - s') buf w

/-- `cyclicWordRotate` always produces a masked buffer. -/
theorem isMasked_cyclicWordRotate (N W L s : ℕ) (buf : WordBuf W L) :
    IsMasked N W L (cyclicWordRotate N W L s buf) := by
  unfold cyclicWordRotate
  dsimp only
  split_ifs <;> exact isMasked_maskModN N W L _

/-- Word-aligned fast path (`main.tex:214`): when `W ∣ s` and `W ∣ N` with `0 < s % N`,
both shift halves reduce to pure whole-word shifts without intra-word bit rotation. -/
theorem cyclicWordRotate_wordAligned {N W L s : ℕ} (hWs : W ∣ s) (hWN : W ∣ N)
    (hs0 : s % N ≠ 0) (buf : WordBuf W L) :
    cyclicWordRotate N W L s buf =
      maskModN N W L fun w ↦
        (if (s % N) / W ≤ w.val then
            buf ⟨w.val - (s % N) / W, Nat.lt_of_le_of_lt (Nat.sub_le _ _) w.isLt⟩
          else 0#W) ^^^
        (if h : w.val + (N - s % N) / W < L then
            buf ⟨w.val + (N - s % N) / W, h⟩
          else 0#W) := by
  have h1 : (s % N) % W = 0 := by
    have hmod : W ∣ s % N := by
      have hdm : N * (s / N) + s % N = s := Nat.div_add_mod s N
      have hdivN : W ∣ N * (s / N) := dvd_mul_of_dvd_left hWN _
      exact (Nat.dvd_add_right hdivN).mp (hdm.symm ▸ hWs)
    exact Nat.mod_eq_zero_of_dvd hmod
  have h2 : (N - s % N) % W = 0 := by
    have hdiv1 : W ∣ s % N := Nat.dvd_of_mod_eq_zero h1
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_sub hWN hdiv1)
  unfold cyclicWordRotate shlWordBuf shrWordBuf
  simp only [hs0, ↓reduceIte, h1, h2]

/-- **Exact correctness of word-and-bit-decomposed cyclic rotation (Section 3.2.1,
`main.tex:213-218`)**: for every `0 < W`, `0 < N`, `N ≤ L * W`, shift `s`, and masked word buffer
`buf`, `cyclicWordRotate` unpacks to the exact cyclic shift `cyclicShiftPow N s`. -/
theorem unpackBits_cyclicWordRotate {N W L : ℕ} [NeZero N] (hW : 0 < W) (hNL : N ≤ L * W)
    (s : ℕ) {buf : WordBuf W L} (hmask : IsMasked N W L buf) :
    unpackBits N W L hNL (cyclicWordRotate N W L s buf) =
      cyclicShiftPow N s (unpackBits N W L hNL buf) := by
  have hN : 0 < N := NeZero.pos N
  funext i
  rw [cyclicShiftPow_apply]
  unfold cyclicWordRotate
  dsimp only
  set s' := s % N with hs'_def
  by_cases hs0 : s' = 0
  · simp only [hs0, ↓reduceIte, unpackBits_maskModN N W L hW hNL]
    congr 1
    apply Fin.ext
    change i.val = (i.val + (N - 0)) % N
    rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  · simp only [hs0, ↓reduceIte, unpackBits_maskModN N W L hW hNL]
    have hslt : s' < N := hs'_def ▸ Nat.mod_lt s hN
    let w : Fin L := ⟨i.val / W, Nat.div_lt_of_lt_mul (mul_comm L W ▸ lt_of_lt_of_le i.isLt hNL)⟩
    have hb : i.val % W < W := Nat.mod_lt i.val hW
    have hwi : w.val * W + i.val % W = i.val := by
      change i.val / W * W + i.val % W = i.val
      rw [mul_comm]
      exact Nat.div_add_mod i.val W
    change boolToZMod2
        ((shlWordBuf W L s' buf w ^^^ shrWordBuf W L (N - s') buf w).getLsbD
          (i.val % W)) =
      unpackBits N W L hNL buf ⟨(i.val + (N - s')) % N, Nat.mod_lt _ hN⟩
    rw [BitVec.getLsbD_xor, getLsbD_shlWordBuf hW s' buf w hb,
      getLsbD_shrWordBuf hW (N - s') buf w hb]
    by_cases hsi : s' ≤ i.val
    · have hle : s' ≤ w.val * W + i.val % W := by omega
      have hshr_false :
          (if h : w.val * W + i.val % W + (N - s') < L * W then
              (buf ⟨(w.val * W + i.val % W + (N - s')) / W,
                Nat.div_lt_of_lt_mul (mul_comm L W ▸ h)⟩).getLsbD
                ((w.val * W + i.val % W + (N - s')) % W)
            else false) = false := by
        split_ifs with hlt
        · refine isMasked_iff.mp hmask _ _ (Nat.mod_lt _ hW) ?_
          dsimp only
          have hdm :
              (w.val * W + i.val % W + (N - s')) / W * W +
                (w.val * W + i.val % W + (N - s')) % W =
              w.val * W + i.val % W + (N - s') := by
            rw [mul_comm]
            exact Nat.div_add_mod _ W
          omega
        · rfl
      simp only [hle, ↓reduceIte, hshr_false, Bool.xor_false]
      unfold unpackBits
      congr 1
      have hidx : w.val * W + i.val % W - s' = (i.val + (N - s')) % N := by
        have h1 : i.val + (N - s') = (i.val - s') + N := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (show i.val - s' < N by omega)]
        omega
      simp only [hidx]
    · have hnot : ¬ (s' ≤ w.val * W + i.val % W) := by omega
      have hlt : w.val * W + i.val % W + (N - s') < L * W := by omega
      simp only [hnot, ↓reduceIte, hlt, dite_true, Bool.false_xor]
      unfold unpackBits
      congr 1
      have hidx : w.val * W + i.val % W + (N - s') = (i.val + (N - s')) % N := by
        rw [hwi, Nat.mod_eq_of_lt (show i.val + (N - s') < N by omega)]
      simp only [hidx]

/-- Packed-form cyclic rotation identity: `cyclicWordRotate` commutes with `packBits`. -/
theorem cyclicWordRotate_packBits {N W L : ℕ} [NeZero N] (hW : 0 < W) (hNL : N ≤ L * W)
    (s : ℕ) (v : Fin N → ZMod 2) :
    cyclicWordRotate N W L s (packBits N W L v) = packBits N W L (cyclicShiftPow N s v) := by
  have h1 := unpackBits_cyclicWordRotate hW hNL s (isMasked_packBits N W L v)
  rw [unpackBits_packBits N W L hW hNL] at h1
  rw [← h1, packBits_unpackBits hW hNL (isMasked_cyclicWordRotate N W L s _)]

/-- Word-level sparse-by-dense multiplication accumulating rotated word buffers via XOR over
`vecSupport v₁` with final modulus-`N` tail masking (`main.tex:209-217`). -/
def sparseWordMul (N W L : ℕ) (v₁ : Fin N → ZMod 2) (buf₂ : WordBuf W L) : WordBuf W L :=
  maskModN N W L
    ((vecSupport v₁).fold wordBufXor (wordBufZero W L)
      (fun i : Fin N ↦ cyclicWordRotate N W L i.val buf₂))

/-- `sparseWordMul` always produces a masked buffer. -/
theorem isMasked_sparseWordMul (N W L : ℕ) (v₁ : Fin N → ZMod 2) (buf₂ : WordBuf W L) :
    IsMasked N W L (sparseWordMul N W L v₁ buf₂) :=
  isMasked_maskModN N W L _

private theorem unpackBits_fold_wordBufXor {α : Type*} {N W L : ℕ} (hNL : N ≤ L * W)
    (s : Finset α) (f : α → WordBuf W L) :
    unpackBits N W L hNL (s.fold wordBufXor (wordBufZero W L) f) =
      ∑ a ∈ s, unpackBits N W L hNL (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.fold_empty, Finset.sum_empty, unpackBits_wordBufZero]
  | insert a s ha ih =>
    rw [Finset.fold_insert ha, Finset.sum_insert ha, unpackBits_wordBufXor, ih]

/-- **Exact correctness of word-level sparse-by-dense multiplication**: unpacking
`sparseWordMul` recovers `polyToVec (a₁ * a₂)` bit-for-bit (`main.tex:209-218`). -/
theorem unpackBits_sparseWordMul {N W L : ℕ} [NeZero N] (hW : 0 < W) (hNL : N ≤ L * W)
    (a₁ a₂ : CyclicPolyRing N) :
    unpackBits N W L hNL
        (sparseWordMul N W L (polyToVec N a₁) (packBits N W L (polyToVec N a₂))) =
      polyToVec N (a₁ * a₂) := by
  rw [sparseWordMul, unpackBits_maskModN N W L hW hNL, unpackBits_fold_wordBufXor,
    polyToVec_mul_eq_sparseDenseVecMul, sparseDenseVecMul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [unpackBits_cyclicWordRotate hW hNL i.val (isMasked_packBits N W L _),
    unpackBits_packBits N W L hW hNL]

/-- Packed-form correctness of `sparseWordMul`. -/
theorem sparseWordMul_packBits {N W L : ℕ} [NeZero N] (hW : 0 < W) (hNL : N ≤ L * W)
    (a₁ a₂ : CyclicPolyRing N) :
    sparseWordMul N W L (polyToVec N a₁) (packBits N W L (polyToVec N a₂)) =
      packBits N W L (polyToVec N (a₁ * a₂)) := by
  rw [← unpackBits_sparseWordMul hW hNL a₁ a₂,
    packBits_unpackBits hW hNL (isMasked_sparseWordMul N W L _ _)]

end WordBitRotation

/-! ### Section 3.2.2: Threshold-aware hybrid multiplication scheduler (`main.tex:221-225`) -/

section ThresholdScheduler

/-- Dense polynomial multiplication fallback path with modular reduction modulo `X^N - 1`
(`main.tex:204, 222`). -/
noncomputable def densePolyMul {N : ℕ} [NeZero N] (a₁ a₂ : CyclicPolyRing N) : CyclicPolyRing N :=
  vecToPoly N
    (TauCeti.polyToCodeword N
      ((TauCeti.codewordToPoly (polyToVec N a₁) * TauCeti.codewordToPoly (polyToVec N a₂)) %ₘ
        ((Polynomial.X : (ZMod 2)[X]) ^ N - 1)))

/-- Sparse word-rotation multiplication path on `CyclicPolyRing N` (`main.tex:213-218`). -/
noncomputable def sparsePolyMul {N : ℕ} [NeZero N] (W L : ℕ) (hNL : N ≤ L * W)
    (a₁ a₂ : CyclicPolyRing N) : CyclicPolyRing N :=
  vecToPoly N
    (unpackBits N W L hNL
      (sparseWordMul N W L (polyToVec N a₁) (packBits N W L (polyToVec N a₂))))

/-- Threshold-aware hybrid scheduler switching between `sparsePolyMul` (when `ω(a₁) < τ`) and
`densePolyMul` (otherwise) (`main.tex:204, 221-225`). -/
noncomputable def adaptiveWordMul {N : ℕ} [NeZero N] (W L τ : ℕ) (hNL : N ≤ L * W)
    (a₁ a₂ : CyclicPolyRing N) : CyclicPolyRing N :=
  if polyWeight a₁ < τ then
    sparsePolyMul W L hNL a₁ a₂
  else
    densePolyMul a₁ a₂

/-- `densePolyMul` equals exact ring multiplication in `CyclicPolyRing N`. -/
theorem densePolyMul_eq_mul {N : ℕ} [NeZero N] (a₁ a₂ : CyclicPolyRing N) :
    densePolyMul a₁ a₂ = a₁ * a₂ := by
  unfold densePolyMul
  rw [← polyToVec_mk, vecToPoly_polyToVec, map_mul, ← vecToPoly_apply, ← vecToPoly_apply,
    vecToPoly_polyToVec, vecToPoly_polyToVec]

/-- `sparsePolyMul` equals exact ring multiplication in `CyclicPolyRing N`. -/
theorem sparsePolyMul_eq_mul {N : ℕ} [NeZero N] (W L : ℕ) (hW : 0 < W) (hNL : N ≤ L * W)
    (a₁ a₂ : CyclicPolyRing N) :
    sparsePolyMul W L hNL a₁ a₂ = a₁ * a₂ := by
  unfold sparsePolyMul
  rw [unpackBits_sparseWordMul hW hNL a₁ a₂, vecToPoly_polyToVec]

/-- **Threshold-aware scheduler equivalence (Section 3.2.2, `main.tex:221-225`)**:
for every sparsity threshold `τ : ℕ`, word width `0 < W`, aligned buffer length `N ≤ L * W`,
and all `a₁, a₂ ∈ CyclicPolyRing N`, `adaptiveWordMul` computes `a₁ * a₂` identically. -/
theorem adaptiveWordMul_eq_mul {N : ℕ} [NeZero N] (W L τ : ℕ) (hW : 0 < W) (hNL : N ≤ L * W)
    (a₁ a₂ : CyclicPolyRing N) :
    adaptiveWordMul W L τ hNL a₁ a₂ = a₁ * a₂ := by
  unfold adaptiveWordMul
  split_ifs
  · exact sparsePolyMul_eq_mul W L hW hNL a₁ a₂
  · exact densePolyMul_eq_mul a₁ a₂

/-- AVX2 64-bit word / 256-bit aligned specialization of `adaptiveWordMul` for any ring degree
`N` (including non-word-multiple HQC degrees `17669`, `35851`, `57637`). -/
theorem adaptiveWordMul_avx2_eq_mul {N : ℕ} [NeZero N] (τ : ℕ) (a₁ a₂ : CyclicPolyRing N) :
    adaptiveWordMul 64 (avx2WordCount N) τ (le_avx2WordCount_mul_64 N) a₁ a₂ =
      a₁ * a₂ :=
  adaptiveWordMul_eq_mul 64 (avx2WordCount N) τ (by decide) (le_avx2WordCount_mul_64 N) a₁ a₂

end ThresholdScheduler

end Papers.arxiv_2512_12904
