module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yufei Zhou, "Efficient Mod Approximation
   and Its Applications to CKKS Ciphertexts", arXiv:2512.19951,
   https://arxiv.org/abs/2512.19951. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_19951.Defs
public import Papers.arxiv_2512_19951.ModApproximation

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `BitStack` Packing, Unpacking, and Depth Optimization (`arXiv:2512.19951` §5.4)

This module formalizes Section 5.4 (`BitStack` Packing, `main.tex:468-536`) together with the
depth and error-propagation comparisons in Section 5.6 and Section 7.2.2
(`main.tex:597-602, 794, 809`) of Yufei Zhou, *Efficient Mod Approximation and Its Applications
to CKKS Ciphertexts* (`arXiv:2512.19951`).

## Main definitions

* `Papers.arxiv_2512_19951.mixedRadixPack` and `Papers.arxiv_2512_19951.bitStackPack`:
  general mixed-radix packing (`main.tex:478`) and binary `BitStack` packing (Eq. 11,
  `main.tex:476`).
* `Papers.arxiv_2512_19951.extractTopBit`, `Papers.arxiv_2512_19951.extractUpdate`, and
  `Papers.arxiv_2512_19951.extractAllBits`: recursive comparison-based bit extraction
  (Eq. 12, `main.tex:488-492`).
* `Papers.arxiv_2512_19951.bitStackUnpack` and `Papers.arxiv_2512_19951.mixedRadixUnpack`:
  recursive `ModP`-based unpacking (Eqs. 13–14, `main.tex:504-512`), omitting `ModP` on the
  final layer (`main.tex:599`).
* `Papers.arxiv_2512_19951.repeatedDouble`: recursive doubling
  `x * 2^l = x * 2^{l-1} + x * 2^{l-1}` with zero multiplications (Eq. 16, `main.tex:526`).

## Main results

* `Papers.arxiv_2512_19951.bitStackPack_lt` and `Papers.arxiv_2512_19951.mixedRadixPack_lt`:
  exact range bounds `bitStackPack l a < 2 ^ (∑ i, l i)`.
* `Papers.arxiv_2512_19951.extractUpdate_correct` and
  `Papers.arxiv_2512_19951.extractAllBits_correct`: exact MSB extraction and full `L`-bit
  reconstruction with `L` comparisons (Eq. 12).
* `Papers.arxiv_2512_19951.switchUnpack_correct`: exact 2-layer floor unpacking
  (`main.tex:494-496`).
* `Papers.arxiv_2512_19951.bitStackUnpack_bitStackPack` and
  `Papers.arxiv_2512_19951.mixedRadixUnpack_mixedRadixPack`: exact multi-layer unpacking
  (Eqs. 13–14, `main.tex:478, 504-512`).
* `Papers.arxiv_2512_19951.bitStack_constantFold_exact` and
  `Papers.arxiv_2512_19951.bitStack_constantFold_error_amplification`: exact equivalence and
  `2^{l_1}` error amplification of constant-folded unpacking (Eqs. 15–17, `main.tex:518-535, 794`).
-/

public section

namespace Papers.arxiv_2512_19951

/-! ### Mixed-Radix and Binary `BitStack` Packing (Eq. 11 & `main.tex:472-478`) -/

/-- Cumulative radix product `∏_{j < i} M_j` for mixed-radix packing (`main.tex:478`). -/
def radixProd {d : ℕ} (M : Fin d → ℕ) (i : Fin d) : ℕ :=
  ∏ j ∈ Finset.univ.filter (· < i), M j

/-- General mixed-radix packing `∑_i a_i * ∏_{j < i} M_j` (`main.tex:478`). -/
def mixedRadixPack {d : ℕ} (M a : Fin d → ℕ) : ℕ :=
  ∑ i : Fin d, a i * radixProd M i

/-- Cumulative bit shift `∑_{j < i} l_j` for binary `BitStack` packing (`main.tex:476`). -/
def bitShift {d : ℕ} (l : Fin d → ℕ) (i : Fin d) : ℕ :=
  ∑ j ∈ Finset.univ.filter (· < i), l j

/-- Binary `BitStack` packing (Eq. 11, `main.tex:476`):
`x = a_1 + a_2 * 2^{l_1} + ... + a_d * 2^{l_1 + ... + l_{d-1}}`. -/
def bitStackPack {d : ℕ} (l a : Fin d → ℕ) : ℕ :=
  ∑ i : Fin d, a i * 2 ^ bitShift l i

/-- `radixProd` at index `0` is `1`. -/
theorem radixProd_zero {d : ℕ} (M : Fin (d + 1) → ℕ) : radixProd M 0 = 1 := by
  unfold radixProd
  have h : Finset.univ.filter (· < (0 : Fin (d + 1))) = ∅ := by
    ext j; simp
  rw [h, Finset.prod_empty]

/-- `radixProd` at `i.succ` factors out `M 0`. -/
theorem radixProd_succ {d : ℕ} (M : Fin (d + 1) → ℕ) (i : Fin d) :
    radixProd M i.succ = M 0 * radixProd (Fin.tail M) i := by
  unfold radixProd
  have hset : Finset.univ.filter (· < i.succ) =
      insert (0 : Fin (d + 1)) ((Finset.univ.filter (· < i)).image Fin.succ) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image]
    refine Fin.cases ?_ ?_ j
    · simp
    · intro k
      simp [Fin.succ_lt_succ_iff]
  have hnot : (0 : Fin (d + 1)) ∉ (Finset.univ.filter (· < i)).image Fin.succ := by
    simp
  rw [hset, Finset.prod_insert hnot, Finset.prod_image (fun _ _ _ _ h ↦ Fin.succ_injective _ h)]
  rfl

/-- `mixedRadixPack` on empty input is `0`. -/
@[simp]
theorem mixedRadixPack_zero (M a : Fin 0 → ℕ) : mixedRadixPack M a = 0 := by
  simp [mixedRadixPack]

/-- Recursive decomposition `mixedRadixPack M a = a 0 + M 0 * mixedRadixPack (tail M) (tail a)`. -/
theorem mixedRadixPack_succ {d : ℕ} (M a : Fin (d + 1) → ℕ) :
    mixedRadixPack M a = a 0 + M 0 * mixedRadixPack (Fin.tail M) (Fin.tail a) := by
  unfold mixedRadixPack
  rw [Fin.sum_univ_succ, radixProd_zero, mul_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [radixProd_succ]
  dsimp only [Fin.tail]
  ring

/-- Binary `BitStack` packing is the special case of `mixedRadixPack` with radices `M_i = 2^{l_i}`
(`main.tex:478`). -/
theorem bitStackPack_eq_mixedRadixPack {d : ℕ} (l a : Fin d → ℕ) :
    bitStackPack l a = mixedRadixPack (fun i ↦ 2 ^ l i) a := by
  unfold bitStackPack mixedRadixPack bitShift radixProd
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.prod_pow_eq_pow_sum]

/-- Recursive decomposition of `bitStackPack`:
`bitStackPack l a = a 0 + 2^{l 0} * bitStackPack (tail l) (tail a)`. -/
theorem bitStackPack_succ {d : ℕ} (l a : Fin (d + 1) → ℕ) :
    bitStackPack l a = a 0 + 2 ^ l 0 * bitStackPack (Fin.tail l) (Fin.tail a) := by
  rw [bitStackPack_eq_mixedRadixPack, mixedRadixPack_succ, bitStackPack_eq_mixedRadixPack]
  rfl

/-- Range bound for mixed-radix packing: if `a i < M i` for all `i`, then
`mixedRadixPack M a < ∏ i, M i`. -/
theorem mixedRadixPack_lt {d : ℕ} (M a : Fin d → ℕ) (ha : ∀ i, a i < M i) :
    mixedRadixPack M a < ∏ i : Fin d, M i := by
  induction d with
  | zero =>
    simp [mixedRadixPack]
  | succ d ih =>
    rw [mixedRadixPack_succ, Fin.prod_univ_succ]
    have h0 : a 0 < M 0 := ha 0
    have htail : mixedRadixPack (Fin.tail M) (Fin.tail a) < ∏ i : Fin d, Fin.tail M i :=
      ih (Fin.tail M) (Fin.tail a) (fun i ↦ ha i.succ)
    have hstep : a 0 + M 0 * mixedRadixPack (Fin.tail M) (Fin.tail a) <
        M 0 + M 0 * mixedRadixPack (Fin.tail M) (Fin.tail a) := by omega
    have hmul : M 0 * (mixedRadixPack (Fin.tail M) (Fin.tail a) + 1) ≤
        M 0 * ∏ i : Fin d, Fin.tail M i :=
      Nat.mul_le_mul_left (M 0) htail
    change a 0 + M 0 * mixedRadixPack (Fin.tail M) (Fin.tail a) <
      M 0 * ∏ i : Fin d, Fin.tail M i
    nlinarith

/-- Range bound for `BitStack` packing (`main.tex:473`): if `a i < 2 ^ l i` for all `i`, then
`bitStackPack l a < 2 ^ (∑ i, l i)`. -/
theorem bitStackPack_lt {d : ℕ} (l a : Fin d → ℕ) (ha : ∀ i, a i < 2 ^ l i) :
    bitStackPack l a < 2 ^ (∑ i : Fin d, l i) := by
  rw [bitStackPack_eq_mixedRadixPack, ← Finset.prod_pow_eq_pow_sum]
  exact mixedRadixPack_lt (fun i ↦ 2 ^ l i) a ha

/-! ### Extract Method: Recursive Bit Extraction via Comparison (Eq. 12, `main.tex:484-492`) -/

/-- Comparison-based extraction of the `L`-th (most significant) bit (`main.tex:488`):
compares `x` against `2^{L - 1} - 1/2`. -/
noncomputable def extractTopBit (L : ℕ) (x : ℝ) : ℝ :=
  comp x ((2 : ℝ) ^ (L - 1) - 1 / 2)

/-- One subtraction step of the Extract method (Eq. 12, `main.tex:490`):
`x ← x - 2^{L - 1} * c_L`. -/
noncomputable def extractUpdate (L : ℕ) (x : ℝ) : ℝ :=
  x - (2 : ℝ) ^ (L - 1) * extractTopBit L x

/-- For any integer `x : ℕ`, `x ≠ 2^{L - 1} - 1/2`, so the offset `-0.5` prevents `comp` from
ever returning `0.5` (`main.tex:488`). -/
theorem extractTopBit_ne_half (L x : ℕ) : (x : ℝ) ≠ (2 : ℝ) ^ (L - 1) - 1 / 2 := by
  intro heq
  have h2 : (2 * x + 1 : ℕ) = 2 * 2 ^ (L - 1) := by
    have hreal : ((2 * x + 1 : ℕ) : ℝ) = ((2 * 2 ^ (L - 1) : ℕ) : ℝ) := by
      push_cast
      linarith
    exact Nat.cast_injective hreal
  omega

/-- Exact value of `extractTopBit L x` on an integer `x`: `1` if `2^{L - 1} ≤ x`, else `0`. -/
theorem extractTopBit_eq_ite (L x : ℕ) :
    extractTopBit L (x : ℝ) = if 2 ^ (L - 1) ≤ x then 1 else 0 := by
  unfold extractTopBit
  by_cases h : 2 ^ (L - 1) ≤ x
  · rw [ite_eq_left h]
    apply comp_of_gt
    have hle : ((2 ^ (L - 1) : ℕ) : ℝ) ≤ (x : ℝ) := Nat.cast_le.mpr h
    push_cast at hle
    linarith
  · rw [ite_eq_right h]
    apply comp_of_lt
    have hlt : x + 1 ≤ 2 ^ (L - 1) := by omega
    have hle : ((x + 1 : ℕ) : ℝ) ≤ ((2 ^ (L - 1) : ℕ) : ℝ) := Nat.cast_le.mpr hlt
    push_cast at hle
    linarith

/-- Correctness of one Extract update step (Eq. 12, `main.tex:490`): for `1 ≤ L` and `x < 2^L`,
subtracting `2^{L-1} * c_L` leaves `x mod 2^{L-1} < 2^{L-1}`. -/
theorem extractUpdate_correct {L x : ℕ} (hL : 1 ≤ L) (hx : x < 2 ^ L) :
    extractUpdate L (x : ℝ) = ((x % 2 ^ (L - 1) : ℕ) : ℝ) ∧ x % 2 ^ (L - 1) < 2 ^ (L - 1) := by
  have hpow : 2 ^ L = 2 ^ (L - 1) + 2 ^ (L - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hL]
    rw [pow_succ, mul_two]
  refine ⟨?_, Nat.mod_lt x (by positivity)⟩
  unfold extractUpdate
  rw [extractTopBit_eq_ite]
  by_cases h : 2 ^ (L - 1) ≤ x
  · rw [ite_eq_left h, mul_one]
    have hmod : x % 2 ^ (L - 1) = x - 2 ^ (L - 1) := by
      have hsub_lt : x - 2 ^ (L - 1) < 2 ^ (L - 1) := by omega
      conv_lhs => rw [← Nat.sub_add_cancel h]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub_lt]
    rw [hmod, Nat.cast_sub h]
    push_cast
    ring
  · rw [ite_eq_right h, mul_zero, sub_zero, Nat.mod_eq_of_lt (Nat.lt_of_not_ge h)]

/-- Recursive `L`-step bit extraction returning the bit vector `(c_0, ..., c_{L-1})` in `L`
comparisons (`main.tex:486-492`). -/
noncomputable def extractAllBits : (L : ℕ) → ℝ → Fin L → ℝ
  | 0, _ => Fin.elim0
  | L + 1, x =>
    Fin.snoc (extractAllBits L (extractUpdate (L + 1) x)) (extractTopBit (L + 1) x)

/-- Full correctness of recursive `L`-bit extraction (`main.tex:488-492`): for `x < 2^L`, the `L`
extracted bits are `{0, 1}`-valued and reconstruct `x` exactly. -/
theorem extractAllBits_correct (L : ℕ) :
    ∀ x : ℕ, x < 2 ^ L →
      (∀ k : Fin L, extractAllBits L (x : ℝ) k = 0 ∨ extractAllBits L (x : ℝ) k = 1) ∧
      ∑ k : Fin L, extractAllBits L (x : ℝ) k * (2 : ℝ) ^ k.val = (x : ℝ) := by
  induction L with
  | zero =>
    intro x hx
    have hx0 : x = 0 := by omega
    subst hx0
    simp [extractAllBits]
  | succ L ih =>
    intro x hx
    have hstep := extractUpdate_correct (L := L + 1) (by omega) hx
    have hupd : extractUpdate (L + 1) (x : ℝ) = ((x % 2 ^ L : ℕ) : ℝ) := by
      simpa using hstep.1
    have hmod_lt : x % 2 ^ L < 2 ^ L := by simpa using hstep.2
    obtain ⟨hbits_lo, hsum_lo⟩ := ih (x % 2 ^ L) hmod_lt
    have htop_bit : extractTopBit (L + 1) (x : ℝ) = 0 ∨ extractTopBit (L + 1) (x : ℝ) = 1 := by
      rw [extractTopBit_eq_ite]
      split_ifs <;> simp
    constructor
    · intro k
      refine Fin.lastCases ?_ ?_ k
      · simpa [extractAllBits] using htop_bit
      · intro j
        simpa [extractAllBits, hupd] using hbits_lo j
    · rw [Fin.sum_univ_castSucc]
      have hcast : ∑ j : Fin L,
          extractAllBits (L + 1) (x : ℝ) j.castSucc * (2 : ℝ) ^ j.castSucc.val =
          ((x % 2 ^ L : ℕ) : ℝ) := by
        simpa [extractAllBits, hupd] using hsum_lo
      have hlast : extractAllBits (L + 1) (x : ℝ) (Fin.last L) * (2 : ℝ) ^ (Fin.last L).val =
          (2 : ℝ) ^ L * extractTopBit (L + 1) (x : ℝ) := by
        simp [extractAllBits, mul_comm]
      rw [hcast, hlast]
      have heq : extractUpdate (L + 1) (x : ℝ) =
          (x : ℝ) - (2 : ℝ) ^ L * extractTopBit (L + 1) (x : ℝ) := by
        simp [extractUpdate]
      linarith

/-! ### Switch Method: Floor Unpacking (`main.tex:494-496`) -/

/-- Exactness of the Switch (floor) 2-layer unpacking method (`main.tex:495`): for `a₁ < 2^ℓ`
and `x = a₁ + a₂ * 2^ℓ`, `⌊x / 2^ℓ⌋ = a₂` and `x - 2^ℓ * ⌊x / 2^ℓ⌋ = a₁`. -/
theorem switchUnpack_correct {ℓ a₁ a₂ : ℕ} (ha₁ : a₁ < 2 ^ ℓ) :
    let x : ℕ := a₁ + a₂ * 2 ^ ℓ
    ⌊(x : ℝ) / (2 : ℝ) ^ ℓ⌋ = (a₂ : ℤ) ∧
    (x : ℝ) - (2 : ℝ) ^ ℓ * (⌊(x : ℝ) / (2 : ℝ) ^ ℓ⌋ : ℝ) = (a₁ : ℝ) := by
  intro x
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
  have hfl : ⌊(x : ℝ) / (2 : ℝ) ^ ℓ⌋ = (a₂ : ℤ) := by
    rw [Int.floor_eq_iff]
    constructor
    · rw [le_div_iff₀ hpow_pos]
      have : (a₂ * 2 ^ ℓ : ℕ) ≤ x := Nat.le_add_left _ _
      exact_mod_cast this
    · rw [div_lt_iff₀ hpow_pos]
      have : x < (a₂ + 1) * 2 ^ ℓ := by
        dsimp only [x]
        nlinarith
      exact_mod_cast this
  refine ⟨hfl, ?_⟩
  rw [hfl]
  dsimp only [x]
  push_cast
  ring

/-! ### `ModP`-Based Unpacking of `BitStack` and Mixed-Radix Packing (Eqs. 13–14) -/

/-- Recursive `ModP`-based unpacking for general mixed-radix packing (`main.tex:478, 504-512`),
performing `ModP` only on the first `d - 1` layers and returning the final layer directly
(`main.tex:599`). -/
def mixedRadixUnpack : {d : ℕ} → (M : Fin d → ℕ) → ℤ → Fin d → ℤ
  | 0, _, _ => Fin.elim0
  | 1, _, x => fun _ ↦ x
  | _ + 2, M, x =>
    let a₀ := modP x (M 0)
    let x₁ := (x - a₀) / (M 0 : ℤ)
    Fin.cons a₀ (mixedRadixUnpack (Fin.tail M) x₁)

/-- Recursive `ModP`-based unpacking of binary `BitStack` (Eqs. 13–14, `main.tex:504-512`). -/
def bitStackUnpack {d : ℕ} (l : Fin d → ℕ) (x : ℤ) : Fin d → ℤ :=
  mixedRadixUnpack (fun i ↦ 2 ^ l i) x

/-- Number of `ModP` evaluations performed by `bitStackUnpack` on `d` layers: `d - 1`, since the
final layer needs no `ModP` (`main.tex:599, 809`). -/
def bitStackModCalls (d : ℕ) : ℕ :=
  d - 1

/-- Exact correctness of mixed-radix `ModP` unpacking (`main.tex:478, 504-512`): for any positive
radices `M` and bounded inputs `a i < M i`, `mixedRadixUnpack` recovers every layer `a i`. -/
theorem mixedRadixUnpack_mixedRadixPack :
    ∀ {d : ℕ} (M a : Fin d → ℕ), (∀ i, a i < M i) →
      ∀ i : Fin d, mixedRadixUnpack M (mixedRadixPack M a : ℤ) i = (a i : ℤ)
  | 0, _, _, _, i => Fin.elim0 i
  | 1, M, a, _, i => by
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simp [mixedRadixUnpack, mixedRadixPack, radixProd_zero]
  | d + 2, M, a, ha, i => by
    have hM0_pos : 0 < M 0 := lt_of_le_of_lt (Nat.zero_le _) (ha 0)
    have hpack : (mixedRadixPack M a : ℤ) =
        (a 0 : ℤ) + (M 0 : ℤ) * (mixedRadixPack (Fin.tail M) (Fin.tail a) : ℤ) := by
      rw [mixedRadixPack_succ]
      push_cast
      ring
    have ha0 : modP (mixedRadixPack M a : ℤ) (M 0) = (a 0 : ℤ) := by
      rw [hpack, modP_add_mul, modP_eq_of_mem_Ico (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (ha 0))]
    have hx1 : ((mixedRadixPack M a : ℤ) - modP (mixedRadixPack M a : ℤ) (M 0)) / (M 0 : ℤ) =
        (mixedRadixPack (Fin.tail M) (Fin.tail a) : ℤ) := by
      rw [ha0, hpack]
      have hsub : (a 0 : ℤ) + (M 0 : ℤ) * (mixedRadixPack (Fin.tail M) (Fin.tail a) : ℤ) -
          (a 0 : ℤ) = (M 0 : ℤ) * (mixedRadixPack (Fin.tail M) (Fin.tail a) : ℤ) := by ring
      rw [hsub, Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr hM0_pos.ne')]
    refine Fin.cases ?_ ?_ i
    · simpa [mixedRadixUnpack] using ha0
    · intro j
      have hih := mixedRadixUnpack_mixedRadixPack (Fin.tail M) (Fin.tail a) (fun k ↦ ha k.succ) j
      change mixedRadixUnpack (Fin.tail M)
        (((mixedRadixPack M a : ℤ) - modP (mixedRadixPack M a : ℤ) (M 0)) / (M 0 : ℤ)) j =
        (a j.succ : ℤ)
      rw [hx1]
      exact hih

/-- Exact correctness of `BitStack` `ModP` unpacking (Eqs. 13–14, `main.tex:504-512`):
for any bit lengths `l` and inputs `a i < 2 ^ l i`, `bitStackUnpack` recovers every layer `a i`. -/
theorem bitStackUnpack_bitStackPack {d : ℕ} (l a : Fin d → ℕ) (ha : ∀ i, a i < 2 ^ l i)
    (i : Fin d) :
    bitStackUnpack l (bitStackPack l a : ℤ) i = (a i : ℤ) := by
  unfold bitStackUnpack
  rw [bitStackPack_eq_mixedRadixPack]
  exact mixedRadixUnpack_mixedRadixPack (fun j ↦ 2 ^ l j) a ha i

/-- Real-arithmetic step identity of Eq. (14) (`main.tex:509`):
`x^(1) = (1 / 2^{l_1}) * (x - ModP(x, 2^{l_1}))` equals the packed remaining layers
`a_2, ..., a_d`. -/
theorem bitStack_step_real {d : ℕ} (l a : Fin (d + 1) → ℕ) (ha0 : a 0 < 2 ^ l 0) :
    (1 / (2 : ℝ) ^ l 0) *
      ((bitStackPack l a : ℝ) - (modP (bitStackPack l a : ℤ) (2 ^ l 0) : ℝ)) =
      (bitStackPack (Fin.tail l) (Fin.tail a) : ℝ) := by
  have hpack_int : (bitStackPack l a : ℤ) =
      (a 0 : ℤ) + ((2 ^ l 0 : ℕ) : ℤ) * (bitStackPack (Fin.tail l) (Fin.tail a) : ℤ) := by
    rw [bitStackPack_succ]
    push_cast
    ring
  have hmod : modP (bitStackPack l a : ℤ) (2 ^ l 0) = (a 0 : ℤ) := by
    rw [hpack_int, modP_add_mul,
      modP_eq_of_mem_Ico (Int.natCast_nonneg _) (Int.ofNat_lt.mpr ha0)]
  rw [hmod, bitStackPack_succ]
  have hpow_ne : (2 : ℝ) ^ l 0 ≠ 0 := by positivity
  push_cast
  field_simp [hpow_ne]
  ring

/-! ### Multiplicative Depth Optimization via Constant Folding (Eqs. 15–17, `main.tex:515-535`) -/

/-- Recursive doubling `x * 2^k = x * 2^{k-1} + x * 2^{k-1}` using `k` additions and zero
multiplications (Eq. 16, `main.tex:526`). -/
def repeatedDouble {G : Type*} [AddMonoid G] : ℕ → G → G
  | 0, x => x
  | k + 1, x => repeatedDouble k x + repeatedDouble k x

/-- `repeatedDouble k x = 2^k • x` in any `AddCommMonoid`. -/
theorem repeatedDouble_eq_nsmul {G : Type*} [AddCommMonoid G] (k : ℕ) (x : G) :
    repeatedDouble k x = (2 ^ k) • x := by
  induction k with
  | zero => simp [repeatedDouble]
  | succ k ih =>
    simp only [repeatedDouble, ih, ← add_nsmul, pow_succ', two_mul]

/-- Over `ℝ`, `repeatedDouble k x = (2 : ℝ) ^ k * x`. -/
theorem repeatedDouble_real (k : ℕ) (x : ℝ) :
    repeatedDouble k x = (2 : ℝ) ^ k * x := by
  rw [repeatedDouble_eq_nsmul, nsmul_eq_mul]
  push_cast
  rfl

/-- Exactness of constant-folded `BitStack` unpacking (Eqs. 15–17, `main.tex:518-535`):
fusing `1 / 2^{l_1}` into the scaling factor `δ` computes `y_1 = a_1 / 2^{l_1}`, recovers
`a_1 = repeatedDouble l_1 y_1` without extra multiplications, and yields
`x^(1) = (1 / 2^{l_1}) * x - y_1`. -/
theorem bitStack_constantFold_exact {d B D : ℕ} (l a : Fin (d + 1) → ℕ)
    {α : Fin (D + 1) → ℝ} {δ : ℝ} (hδ : δ ≠ 0)
    (ha0 : a 0 < 2 ^ l 0) (hxB : bitStackPack l a ≤ B)
    (hα : ∀ k : Fin (B + 1),
      chebyshevEval B D α (k.val : ℝ) = (modP (k.val : ℤ) (2 ^ l 0) : ℝ)) :
    let x := bitStackPack l a
    let y₁ := (δ / (2 : ℝ) ^ l 0) * chebyshevEval B D (scaledCoeffs α δ) (x : ℝ)
    y₁ = (a 0 : ℝ) / (2 : ℝ) ^ l 0 ∧
    repeatedDouble (l 0) y₁ = (a 0 : ℝ) ∧
    (1 / (2 : ℝ) ^ l 0) * (x : ℝ) - y₁ = (bitStackPack (Fin.tail l) (Fin.tail a) : ℝ) := by
  intro x y₁
  have hpow_ne : (2 : ℝ) ^ l 0 ≠ 0 := by positivity
  have hx_lt : x < B + 1 := Nat.lt_succ_of_le hxB
  have heval : δ * chebyshevEval B D (scaledCoeffs α δ) (x : ℝ) =
      (modP (x : ℤ) (2 ^ l 0) : ℝ) :=
    scaled_chebyshevEval_modP hδ hα ⟨x, hx_lt⟩
  have hmod : modP (x : ℤ) (2 ^ l 0) = (a 0 : ℤ) := by
    have hpack_int : (x : ℤ) =
        (a 0 : ℤ) + ((2 ^ l 0 : ℕ) : ℤ) * (bitStackPack (Fin.tail l) (Fin.tail a) : ℤ) := by
      dsimp only [x]
      rw [bitStackPack_succ]
      push_cast
      ring
    rw [hpack_int, modP_add_mul,
      modP_eq_of_mem_Ico (Int.natCast_nonneg _) (Int.ofNat_lt.mpr ha0)]
  have hy1 : y₁ = (a 0 : ℝ) / (2 : ℝ) ^ l 0 := by
    dsimp only [y₁]
    rw [div_mul_eq_mul_div, heval, hmod]
    push_cast
    rfl
  refine ⟨hy1, ?_, ?_⟩
  · rw [repeatedDouble_real, hy1]
    field_simp [hpow_ne]
  · rw [hy1]
    have hstep := bitStack_step_real l a ha0
    rw [hmod] at hstep
    dsimp only [x]
    push_cast at hstep
    linear_combination hstep

/-- Error amplification in constant-folded `BitStack` unpacking (`main.tex:794`):
if the approximate evaluation `y₁Approx` of `a_1 / 2^{l_1}` has error at most `ε`, then
reconstructing `a_1` via `repeatedDouble` scales the error by `2^{l_1}`, while the shifted
remainder `x^(1) = (1 / 2^{l_1}) * x - y₁Approx` incurs error at most `ε`. -/
theorem bitStack_constantFold_error_amplification {l₁ : ℕ} {x a₁ x₁ y₁Approx ε : ℝ}
    (hrel : x = a₁ + (2 : ℝ) ^ l₁ * x₁)
    (herr : |y₁Approx - a₁ / (2 : ℝ) ^ l₁| ≤ ε) :
    |repeatedDouble l₁ y₁Approx - a₁| ≤ (2 : ℝ) ^ l₁ * ε ∧
    |((1 / (2 : ℝ) ^ l₁) * x - y₁Approx) - x₁| ≤ ε := by
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ l₁ := by positivity
  constructor
  · rw [repeatedDouble_real]
    have heq : (2 : ℝ) ^ l₁ * y₁Approx - a₁ = (2 : ℝ) ^ l₁ * (y₁Approx - a₁ / (2 : ℝ) ^ l₁) := by
      field_simp [hpow_pos.ne']
    rw [heq, abs_mul, abs_of_pos hpow_pos]
    exact mul_le_mul_of_nonneg_left herr hpow_pos.le
  · have heq : ((1 / (2 : ℝ) ^ l₁) * x - y₁Approx) - x₁ = -(y₁Approx - a₁ / (2 : ℝ) ^ l₁) := by
      rw [hrel]
      field_simp [hpow_pos.ne']
      ring
    rw [heq, abs_neg]
    exact herr

/-- Serial error propagation bound for `BitStack` (`main.tex:601`): if an input perturbation `η`
and a `ModP` approximation error `ε` occur at layer 1, the propagated error into `x^(1)` is at
most `(η + ε) / 2^{l_1}`. -/
theorem bitStack_serial_error_step {l₁ : ℕ} {x xApprox a₁ a₁Approx x₁ η ε : ℝ}
    (hrel : x = a₁ + (2 : ℝ) ^ l₁ * x₁)
    (hη : |xApprox - x| ≤ η) (hε : |a₁Approx - a₁| ≤ ε) :
    |(1 / (2 : ℝ) ^ l₁) * (xApprox - a₁Approx) - x₁| ≤ (η + ε) / (2 : ℝ) ^ l₁ := by
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ l₁ := by positivity
  have heq : (1 / (2 : ℝ) ^ l₁) * (xApprox - a₁Approx) - x₁ =
      ((xApprox - x) - (a₁Approx - a₁)) / (2 : ℝ) ^ l₁ := by
    rw [hrel]
    field_simp [hpow_pos.ne']
    ring
  rw [heq, abs_div, abs_of_pos hpow_pos]
  apply div_le_div_of_nonneg_right _ hpow_pos.le
  calc
    |(xApprox - x) - (a₁Approx - a₁)| ≤ |xApprox - x| + |a₁Approx - a₁| := abs_sub _ _
    _ ≤ η + ε := add_le_add hη hε

/-- Multiplicative depth comparison (`main.tex:809`, Table 4): for `d` layers with per-`ModP`
depth `dMod`, serial `BitStack` consumes `(d - 1) * dMod` levels on the deepest layer, whereas
parallel `CRTStack` consumes `dMod` levels independently at every layer. -/
theorem bitStack_vs_crtStack_depth {d dMod : ℕ} (hd : 2 ≤ d) :
    dMod ≤ bitStackModCalls d * dMod := by
  unfold bitStackModCalls
  have h1 : 1 ≤ d - 1 := by omega
  simpa using Nat.mul_le_mul_right dMod h1

end Papers.arxiv_2512_19951
