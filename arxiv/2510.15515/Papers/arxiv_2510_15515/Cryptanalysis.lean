module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meir Ariel, "High Memory Masked
   Convolutional Codes for PQC", arXiv:2510.15515, https://arxiv.org/abs/2510.15515. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.Code.ParityCheck
public import Papers.arxiv_2510_15515.Security
public import TauCeti.InformationTheory.Coding.GeneratorParityCheck
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cryptanalysis Resistance, ISD/QISD Complexity, and Decryption Performance

This module formalizes Section 8 (Equations (36)–(42)) and Section 9 security claims of
Meir Ariel, *High-Memory Masked Convolutional Codes for Post-Quantum Cryptography*
(`arXiv:2510.15515`):

- **Parity-Check Matrix and Syndrome Decoding (Equations (36)–(37))**: existence of a full-row-rank
  parity-check matrix `H` satisfying `G H^T = 0`, equality of `Cslib.Code.parityCheckCode H` with
  `pk.genMatrix.generatedBy`, plaintext-independence of the syndrome `H *ᵥ (m G + e) = H *ᵥ e`,
  and fixed-weight syndrome decoding uniqueness within half the minimum distance.
- **Classical ISD and Quantum QISD Complexity (Equations (38)–(41))**: exact definitions of
  `isdComplexity` and `qisdComplexity`, falling-product identity, monotonicity in `t`, verified
  bounds for Goppa `(4096, 3556, 45)` (`7.07 × 10^40 < C_ISD < 7.08 × 10^40`) and MCC
  `(5600, 2400, 400)` (`5.28 × 10^102 < C_ISD < 5.29 × 10^102`), classical security gain
  `> 0.72 × 2^206 > 2^200`, and quantum QISD security gain `∈ (0.85 × 2^103, 0.86 × 2^103)`
  (`> 2^100`, refining the paper's `0.35 × 2^103` prefactor).
- **Equation (42) Octal Rate-`1/4`, Memory-`10` Convolutional Code**: unconditional upper bound
  `d_free ≤ 28 < 29` for `G_P(x) = [2327, 2313, 2671, 3175]` (octal) under both LSB-first and
  MSB-first bit-order conventions, together with the repaired weight-29 variant replacing `2313`
  by `2353`.
- **Window Decoding Failure and Multi-Window Success Probabilities**: verified exact arithmetic
  for effective error rate `0.1175 = 47 / 400`, single 44-bit window failure probability
  `8.998 × 10⁻⁵ < P_fail < 8.999 × 10⁻⁵`, and 500-window success probability
  `0.955 < (1 - P_fail)^500 < 0.957`.
- **Parallel Viterbi ACS Complexity**: `2^l * 2^p = 2^(l + p)` ACS operations per plaintext bit,
  linear scaling in `K`, and concrete evaluation `2^(5 + 10) = 32768`.
-/

namespace Papers.arxiv_2510_15515

open Polynomial Matrix Finset BigOperators

public section

/-! ## Section 8.1: Parity-Check Matrix and Syndrome Decoding (Equations (36)–(37)) -/

/-- **Equation (36) — Parity-Check Matrix Existence**: for any MCC public key `pk`, its public
linear code `C = pk.genMatrix.generatedBy` admits a full-row-rank parity-check matrix `H` of size
`(N - rank G) × N` satisfying `G H^T = 0` and `Cslib.Code.parityCheckCode H = C`. -/
theorem exists_parityCheckMatrix_mcc {n K p q : ℕ} (pk : MCCPublicKey n K p q) :
    let N := n * (K + (p + q))
    ∃ H : Matrix (Fin (N - pk.genMatrix.rank)) (Fin N) (ZMod 2),
      pk.genMatrix.generatedBy.IsParityCheckMatrix H ∧
      LinearIndependent (ZMod 2) H.row ∧
      pk.genMatrix * Hᵀ = 0 ∧
      Cslib.Code.parityCheckCode H = pk.genMatrix.generatedBy := by
  intro N
  have hex := TauCeti.LinearCode.exists_isParityCheckMatrix pk.genMatrix.generatedBy
  rw [Fintype.card_fin, Matrix.finrank_generatedBy] at hex
  rcases hex with ⟨H, hH, hli⟩
  have hHG : H * pk.genMatrixᵀ = 0 :=
    (Matrix.isGeneratorMatrix_generatedBy pk.genMatrix).mul_transpose_eq_zero hH
  have hGH : pk.genMatrix * Hᵀ = 0 := by
    have ht := congrArg Matrix.transpose hHG
    simpa [Matrix.transpose_mul] using ht
  have hcode : Cslib.Code.parityCheckCode H = pk.genMatrix.generatedBy := by
    ext x
    rw [Cslib.Code.mem_parityCheckCode, ← Matrix.mem_checkedBy_iff,
      (TauCeti.LinearCode.isParityCheckMatrix_def _ _).mp hH]
  exact ⟨H, hH, hli, hGH, hcode⟩

/-- **Equation (37) — Syndrome Invariance**: for any parity-check matrix `H` of the MCC public
code, the syndrome of a ciphertext `c_e = m G + e` equals the syndrome of the error vector `e`. -/
theorem syndrome_encryptCiphertext {n K p q m : ℕ} (pk : MCCPublicKey n K p q)
    {H : Matrix (Fin m) (Fin (n * (K + (p + q)))) (ZMod 2)}
    (hH : pk.genMatrix.generatedBy.IsParityCheckMatrix H)
    (m_r : Fin K → ZMod 2) (err : Fin (n * (K + (p + q))) → ZMod 2) :
    Cslib.Code.syndrome H (encryptCiphertext pk m_r err) = Cslib.Code.syndrome H err := by
  rw [Cslib.Code.syndrome_eq, Cslib.Code.syndrome_eq, encryptCiphertext_eq, encryptCodeword_eq,
    Matrix.mulVec_add]
  have hcw : m_r ᵥ* pk.genMatrix ∈ pk.genMatrix.generatedBy :=
    Matrix.mem_generatedBy_iff.mpr ⟨m_r, rfl⟩
  have hzero : H *ᵥ (m_r ᵥ* pk.genMatrix) = 0 :=
    (TauCeti.LinearCode.isParityCheckMatrix_iff_mem.mp hH _).mp hcw
  rw [hzero, zero_add]

/-- Two vectors have the same syndrome under a parity-check matrix `H` of `C` if and only if their
difference belongs to `C`. -/
theorem syndrome_eq_iff_sub_mem_code {N m : ℕ} {C : TauCeti.LinearCode (ZMod 2) (Fin N)}
    {H : Matrix (Fin m) (Fin N) (ZMod 2)} (hH : C.IsParityCheckMatrix H)
    (x y : Fin N → ZMod 2) :
    Cslib.Code.syndrome H x = Cslib.Code.syndrome H y ↔ x - y ∈ C := by
  rw [Cslib.Code.syndrome_eq, Cslib.Code.syndrome_eq,
    TauCeti.LinearCode.isParityCheckMatrix_iff_mem.mp hH, Matrix.mulVec_sub, sub_eq_zero]

/-- **Fixed-Weight Syndrome Decoding Uniqueness (Equation (37))**: when `2 t + 1 ≤ d_min(C)` and
`err` has weight `≤ t`, the error vector `err` is the unique vector of weight `≤ t` matching the
ciphertext syndrome `Cslib.Code.syndrome H (encryptCiphertext pk m_r err)`. -/
theorem eq_of_syndrome_eq_encryptCiphertext {n K p q m t : ℕ} (pk : MCCPublicKey n K p q)
    {H : Matrix (Fin m) (Fin (n * (K + (p + q)))) (ZMod 2)}
    (hH : pk.genMatrix.generatedBy.IsParityCheckMatrix H)
    (hdist : 2 * t + 1 ≤
      Set.hammingMinDist (pk.genMatrix.generatedBy : Set (Fin (n * (K + (p + q))) → ZMod 2)))
    (m_r : Fin K → ZMod 2) (err e' : Fin (n * (K + (p + q))) → ZMod 2)
    (herr : hammingNorm err ≤ t) (he' : hammingNorm e' ≤ t)
    (hsyn : Cslib.Code.syndrome H e' = Cslib.Code.syndrome H (encryptCiphertext pk m_r err)) :
    e' = err := by
  rw [syndrome_encryptCiphertext pk hH] at hsyn
  have hmem : e' - err ∈ pk.genMatrix.generatedBy :=
    (syndrome_eq_iff_sub_mem_code hH e' err).mp hsyn
  have hwt : hammingNorm (e' - err) ≤ 2 * t := by
    have htri : hammingNorm (e' - err) ≤ hammingNorm e' + hammingNorm err := by
      have h1 : hammingNorm (e' - err) = hammingDist e' err := by
        rw [hammingDist_eq_hammingNorm]
        congr 1
        ext i
        simp only [Pi.add_apply, Pi.neg_apply, sub_eq_add_neg, zmod2_neg_eq]
      rw [h1]
      have h2 := hammingDist_triangle e' 0 err
      simpa [hammingDist_zero_right, hammingDist_zero_left] using h2
    omega
  by_contra hne
  have hsub_ne : e' - err ≠ 0 := sub_ne_zero.mpr hne
  have hle : Set.hammingMinDist
        (pk.genMatrix.generatedBy : Set (Fin (n * (K + (p + q))) → ZMod 2)) ≤
      hammingNorm (e' - err) :=
    Set.hammingMinDist_le_hammingNorm pk.genMatrix.generatedBy.zero_mem hmem hsub_ne
  omega

/-! ## Section 8.2: Classical ISD and Quantum QISD Complexity (Equations (38)–(41)) -/

/-- Classical Information Set Decoding (ISD) iteration complexity (Equation (38)):
`C_ISD(N, K, t) = C(N, K) / (0.29 * C(N - t, K))`. -/
noncomputable def isdComplexity (N K t : ℕ) : ℝ :=
  (N.choose K : ℝ) / ((29 / 100 : ℝ) * ((N - t).choose K : ℝ))

/-- Quantum Information Set Decoding (QISD) complexity via Grover square-root speedup
(Equation (39)): `C_QISD(N, K, t) = √(C_ISD(N, K, t))`. -/
noncomputable def qisdComplexity (N K t : ℕ) : ℝ :=
  Real.sqrt (isdComplexity N K t)

/-- Semantic unfolding of `isdComplexity`. -/
theorem isdComplexity_apply (N K t : ℕ) :
    isdComplexity N K t = (N.choose K : ℝ) / ((29 / 100 : ℝ) * ((N - t).choose K : ℝ)) := by
  rfl

/-- Semantic unfolding of `qisdComplexity`. -/
theorem qisdComplexity_apply (N K t : ℕ) :
    qisdComplexity N K t = Real.sqrt (isdComplexity N K t) := by
  rfl

/-- Positivity of `isdComplexity` whenever `K + t ≤ N`. -/
theorem isdComplexity_pos {N K t : ℕ} (h : K + t ≤ N) : 0 < isdComplexity N K t := by
  rw [isdComplexity_apply]
  have h1 : 0 < (N.choose K : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have h2 : 0 < ((N - t).choose K : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  positivity

/-- Positivity of `qisdComplexity` whenever `K + t ≤ N`. -/
theorem qisdComplexity_pos {N K t : ℕ} (h : K + t ≤ N) : 0 < qisdComplexity N K t :=
  Real.sqrt_pos.mpr (isdComplexity_pos h)

/-- Squaring `qisdComplexity` recovers `isdComplexity` (Equation (39)). -/
theorem qisdComplexity_sq {N K t : ℕ} (h : K + t ≤ N) :
    qisdComplexity N K t ^ 2 = isdComplexity N K t := by
  rw [qisdComplexity_apply, Real.sq_sqrt (le_of_lt (isdComplexity_pos h))]

private theorem choose_sub_mul_eq (m k : ℕ) (hk : k ≤ m) :
    (m + 1 - k) * (m + 1).choose k = (m + 1) * m.choose k := by
  have h1 := Nat.add_one_mul_choose_eq m (m - k)
  rw [show m - k + 1 = m + 1 - k by omega] at h1
  rw [Nat.choose_symm hk] at h1
  have h2 : (m + 1).choose (m + 1 - k) = (m + 1).choose k :=
    Nat.choose_symm (show k ≤ m + 1 by omega)
  rw [h2] at h1
  linarith

/-- Exact falling-product representation of `isdComplexity`:
`C_ISD(N, K, t) = (100 / 29) * ∏_{i = 0}^{t - 1} (N - i) / (N - K - i)`. -/
theorem isdComplexity_eq_prod {N K t : ℕ} (h : K + t ≤ N) :
    isdComplexity N K t =
      (100 / 29 : ℝ) * ∏ i ∈ Finset.range t, ((N - i : ℕ) : ℝ) / ((N - K - i : ℕ) : ℝ) := by
  rw [isdComplexity_apply]
  suffices hratio : (N.choose K : ℝ) / ((N - t).choose K : ℝ) =
      ∏ i ∈ Finset.range t, ((N - i : ℕ) : ℝ) / ((N - K - i : ℕ) : ℝ) by
    rw [div_mul_eq_div_div, div_right_comm, hratio]
    ring
  induction t with
  | zero =>
    have hpos : (N.choose K : ℝ) ≠ 0 :=
      ne_of_gt (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
    simp [hpos]
  | succ t ih =>
    rw [Finset.prod_range_succ, ← ih (by omega)]
    have hstep := choose_sub_mul_eq (N - t - 1) K (by omega)
    have hsub1 : N - t - 1 + 1 = N - t := by omega
    have hsub2 : N - t - K = N - K - t := by omega
    rw [hsub1, hsub2] at hstep
    have hcast : ((N - K - t : ℕ) : ℝ) * ((N - t).choose K : ℝ) =
        ((N - t : ℕ) : ℝ) * ((N - (t + 1)).choose K : ℝ) := by
      have h' : N - (t + 1) = N - t - 1 := by omega
      rw [h']
      exact_mod_cast hstep
    have hc1 : ((N - t).choose K : ℝ) ≠ 0 :=
      ne_of_gt (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
    have hc2 : ((N - (t + 1)).choose K : ℝ) ≠ 0 :=
      ne_of_gt (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
    have hd : ((N - K - t : ℕ) : ℝ) ≠ 0 :=
      ne_of_gt (Nat.cast_pos.mpr (by omega))
    field_simp [hc1, hc2, hd]
    linear_combination (N.choose K : ℝ) * hcast

/-- Monotonicity of `isdComplexity` in the error weight `t`. -/
theorem isdComplexity_mono_t {N K t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) (h : K + t₂ ≤ N) :
    isdComplexity N K t₁ ≤ isdComplexity N K t₂ := by
  rw [isdComplexity_apply, isdComplexity_apply]
  have hchoose_le : ((N - t₂).choose K : ℝ) ≤ ((N - t₁).choose K : ℝ) :=
    Nat.cast_le.mpr (Nat.choose_le_choose K (by omega))
  have hpos : 0 < (29 / 100 : ℝ) * ((N - t₂).choose K : ℝ) := by
    have := Nat.cast_pos (α := ℝ).mpr (Nat.choose_pos (show K ≤ N - t₂ by omega))
    positivity
  have hnum : 0 ≤ (N.choose K : ℝ) := Nat.cast_nonneg _
  exact div_le_div_of_nonneg_left hnum hpos (by linarith)

/-- **Equation (40) — Goppa `(4096, 3556, 45)` Classical ISD Complexity**:
`7.07 × 10^40 < C_ISD(4096, 3556, 45) < 7.08 × 10^40` (exact value `≈ 7.0755 × 10^40`). -/
theorem isdComplexity_goppa_bounds :
    (707 / 100 : ℝ) * (10 : ℝ) ^ 40 < isdComplexity 4096 3556 45 ∧
    isdComplexity 4096 3556 45 < (708 / 100 : ℝ) * (10 : ℝ) ^ 40 := by
  rw [isdComplexity_eq_prod (by omega)]
  have hprod :
      ∏ i ∈ Finset.range 45, ((4096 - i : ℕ) : ℝ) / ((4096 - 3556 - i : ℕ) : ℝ) =
        ((∏ i ∈ Finset.range 45, (4096 - i) : ℕ) : ℝ) /
          ((∏ i ∈ Finset.range 45, (540 - i) : ℕ) : ℝ) := by
    rw [Finset.prod_div_distrib]
    push_cast
    rfl
  rw [hprod]
  set num : ℕ := ∏ i ∈ Finset.range 45, (4096 - i)
  set den : ℕ := ∏ i ∈ Finset.range 45, (540 - i)
  have hden_pos : (0 : ℝ) < (den : ℝ) := by
    have : 0 < den := Finset.prod_pos fun i hi ↦ by
      have := Finset.mem_range.mp hi; omega
    exact Nat.cast_pos.mpr this
  have hlo_nat : 707 * 10 ^ 38 * 29 * den < 100 * num := by decide
  have hhi_nat : 100 * num < 708 * 10 ^ 38 * 29 * den := by decide
  have hlo : (707 : ℝ) * (10 : ℝ) ^ 38 * 29 * (den : ℝ) < 100 * (num : ℝ) := by
    exact_mod_cast hlo_nat
  have hhi : (100 : ℝ) * (num : ℝ) < 708 * (10 : ℝ) ^ 38 * 29 * (den : ℝ) := by
    exact_mod_cast hhi_nat
  constructor
  · rw [show (707 / 100 : ℝ) * (10 : ℝ) ^ 40 = 707 * (10 : ℝ) ^ 38 by ring]
    rw [mul_div_assoc', lt_div_iff₀ hden_pos]
    linarith
  · rw [show (708 / 100 : ℝ) * (10 : ℝ) ^ 40 = 708 * (10 : ℝ) ^ 38 by ring]
    rw [mul_div_assoc', div_lt_iff₀ hden_pos]
    linarith

private theorem prod_range_mul_eq (m k : ℕ) (f : ℕ → ℝ) :
    ∏ i ∈ Finset.range (m * k), f i =
      ∏ b ∈ Finset.range m, ∏ j ∈ Finset.range k, f (k * b + j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Finset.prod_range_add, Finset.prod_range_succ, ih]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [mul_comm k m]

private theorem mcc_block_bounds (b lo hi e : ℕ) (hb : b < 10)
    (hlo : lo * 10 ^ e * (∏ j ∈ Finset.range 40, (3200 - (40 * b + j))) <
      ∏ j ∈ Finset.range 40, (5600 - (40 * b + j)))
    (hhi : ∏ j ∈ Finset.range 40, (5600 - (40 * b + j)) <
      hi * 10 ^ e * (∏ j ∈ Finset.range 40, (3200 - (40 * b + j)))) :
    (lo : ℝ) * (10 : ℝ) ^ e <
      ∏ j ∈ Finset.range 40, ((5600 - (40 * b + j) : ℕ) : ℝ) /
        ((5600 - 2400 - (40 * b + j) : ℕ) : ℝ) ∧
    ∏ j ∈ Finset.range 40, ((5600 - (40 * b + j) : ℕ) : ℝ) /
        ((5600 - 2400 - (40 * b + j) : ℕ) : ℝ) <
      (hi : ℝ) * (10 : ℝ) ^ e := by
  have hprod :
      ∏ j ∈ Finset.range 40, ((5600 - (40 * b + j) : ℕ) : ℝ) /
        ((5600 - 2400 - (40 * b + j) : ℕ) : ℝ) =
        ((∏ j ∈ Finset.range 40, (5600 - (40 * b + j)) : ℕ) : ℝ) /
          ((∏ j ∈ Finset.range 40, (3200 - (40 * b + j)) : ℕ) : ℝ) := by
    rw [Finset.prod_div_distrib]
    push_cast
    rfl
  rw [hprod]
  have hden_pos : (0 : ℝ) < ((∏ j ∈ Finset.range 40, (3200 - (40 * b + j)) : ℕ) : ℝ) := by
    have : 0 < ∏ j ∈ Finset.range 40, (3200 - (40 * b + j)) :=
      Finset.prod_pos fun j hj ↦ by have := Finset.mem_range.mp hj; omega
    exact Nat.cast_pos.mpr this
  have hloR : (lo : ℝ) * (10 : ℝ) ^ e *
      ((∏ j ∈ Finset.range 40, (3200 - (40 * b + j)) : ℕ) : ℝ) <
      ((∏ j ∈ Finset.range 40, (5600 - (40 * b + j)) : ℕ) : ℝ) := by
    exact_mod_cast hlo
  have hhiR : ((∏ j ∈ Finset.range 40, (5600 - (40 * b + j)) : ℕ) : ℝ) <
      (hi : ℝ) * (10 : ℝ) ^ e *
      ((∏ j ∈ Finset.range 40, (3200 - (40 * b + j)) : ℕ) : ℝ) := by
    exact_mod_cast hhi
  exact ⟨(lt_div_iff₀ hden_pos).mpr hloR, (div_lt_iff₀ hden_pos).mpr hhiR⟩

/-- **Equation (41) — MCC `(5600, 2400, 400)` Classical ISD Complexity**:
`5.28 × 10^102 < C_ISD(5600, 2400, 400) < 5.29 × 10^102` (exact value `≈ 5.2823 × 10^102`). -/
theorem isdComplexity_mcc_bounds :
    (528 / 100 : ℝ) * (10 : ℝ) ^ 102 < isdComplexity 5600 2400 400 ∧
    isdComplexity 5600 2400 400 < (529 / 100 : ℝ) * (10 : ℝ) ^ 102 := by
  rw [isdComplexity_eq_prod (by omega)]
  have hsplit := prod_range_mul_eq 10 40
    (fun i ↦ ((5600 - i : ℕ) : ℝ) / ((5600 - 2400 - i : ℕ) : ℝ))
  have h400 : (10 : ℕ) * 40 = 400 := rfl
  rw [h400] at hsplit
  rw [hsplit]
  let f : ℕ → ℝ := fun b ↦
    ∏ j ∈ Finset.range 40, ((5600 - (40 * b + j) : ℕ) : ℝ) /
      ((5600 - 2400 - (40 * b + j) : ℕ) : ℝ)
  have hb0 := mcc_block_bounds 0 58504 58505 5 (by omega) (by decide) (by decide)
  have hb1 := mcc_block_bounds 1 72792 72793 5 (by omega) (by decide) (by decide)
  have hb2 := mcc_block_bounds 2 90970 90971 5 (by omega) (by decide) (by decide)
  have hb3 := mcc_block_bounds 3 11420 11421 6 (by omega) (by decide) (by decide)
  have hb4 := mcc_block_bounds 4 14404 14405 6 (by omega) (by decide) (by decide)
  have hb5 := mcc_block_bounds 5 18257 18258 6 (by omega) (by decide) (by decide)
  have hb6 := mcc_block_bounds 6 23255 23256 6 (by omega) (by decide) (by decide)
  have hb7 := mcc_block_bounds 7 29775 29776 6 (by omega) (by decide) (by decide)
  have hb8 := mcc_block_bounds 8 38326 38327 6 (by omega) (by decide) (by decide)
  have hb9 := mcc_block_bounds 9 49606 49607 6 (by omega) (by decide) (by decide)
  have h10 : ∏ b ∈ Finset.range 10, f b =
      f 0 * f 1 * f 2 * f 3 * f 4 * f 5 * f 6 * f 7 * f 8 * f 9 := by
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
  change (528 / 100 : ℝ) * (10 : ℝ) ^ 102 < (100 / 29 : ℝ) * (∏ b ∈ Finset.range 10, f b) ∧
    (100 / 29 : ℝ) * (∏ b ∈ Finset.range 10, f b) < (529 / 100 : ℝ) * (10 : ℝ) ^ 102
  rw [h10]
  have hlo_prod :
      (58504 * 10 ^ 5 : ℝ) * (72792 * 10 ^ 5) * (90970 * 10 ^ 5) * (11420 * 10 ^ 6) *
      (14404 * 10 ^ 6) * (18257 * 10 ^ 6) * (23255 * 10 ^ 6) * (29775 * 10 ^ 6) *
      (38326 * 10 ^ 6) * (49606 * 10 ^ 6) <
      f 0 * f 1 * f 2 * f 3 * f 4 * f 5 * f 6 * f 7 * f 8 * f 9 := by
    have h01 := mul_lt_mul'' hb0.1 hb1.1 (by positivity) (by positivity)
    have h02 := mul_lt_mul'' h01 hb2.1 (by positivity) (by positivity)
    have h03 := mul_lt_mul'' h02 hb3.1 (by positivity) (by positivity)
    have h04 := mul_lt_mul'' h03 hb4.1 (by positivity) (by positivity)
    have h05 := mul_lt_mul'' h04 hb5.1 (by positivity) (by positivity)
    have h06 := mul_lt_mul'' h05 hb6.1 (by positivity) (by positivity)
    have h07 := mul_lt_mul'' h06 hb7.1 (by positivity) (by positivity)
    have h08 := mul_lt_mul'' h07 hb8.1 (by positivity) (by positivity)
    exact mul_lt_mul'' h08 hb9.1 (by positivity) (by positivity)
  have hhi_prod :
      f 0 * f 1 * f 2 * f 3 * f 4 * f 5 * f 6 * f 7 * f 8 * f 9 <
      (58505 * 10 ^ 5 : ℝ) * (72793 * 10 ^ 5) * (90971 * 10 ^ 5) * (11421 * 10 ^ 6) *
      (14405 * 10 ^ 6) * (18258 * 10 ^ 6) * (23256 * 10 ^ 6) * (29776 * 10 ^ 6) *
      (38327 * 10 ^ 6) * (49607 * 10 ^ 6) := by
    have hf0 : 0 ≤ f 0 := le_of_lt (lt_trans (by positivity) hb0.1)
    have hf1 : 0 ≤ f 1 := le_of_lt (lt_trans (by positivity) hb1.1)
    have hf2 : 0 ≤ f 2 := le_of_lt (lt_trans (by positivity) hb2.1)
    have hf3 : 0 ≤ f 3 := le_of_lt (lt_trans (by positivity) hb3.1)
    have hf4 : 0 ≤ f 4 := le_of_lt (lt_trans (by positivity) hb4.1)
    have hf5 : 0 ≤ f 5 := le_of_lt (lt_trans (by positivity) hb5.1)
    have hf6 : 0 ≤ f 6 := le_of_lt (lt_trans (by positivity) hb6.1)
    have hf7 : 0 ≤ f 7 := le_of_lt (lt_trans (by positivity) hb7.1)
    have hf8 : 0 ≤ f 8 := le_of_lt (lt_trans (by positivity) hb8.1)
    have hf9 : 0 ≤ f 9 := le_of_lt (lt_trans (by positivity) hb9.1)
    have h01 := mul_lt_mul'' hb0.2 hb1.2 hf0 hf1
    have h02 := mul_lt_mul'' h01 hb2.2 (by positivity) hf2
    have h03 := mul_lt_mul'' h02 hb3.2 (by positivity) hf3
    have h04 := mul_lt_mul'' h03 hb4.2 (by positivity) hf4
    have h05 := mul_lt_mul'' h04 hb5.2 (by positivity) hf5
    have h06 := mul_lt_mul'' h05 hb6.2 (by positivity) hf6
    have h07 := mul_lt_mul'' h06 hb7.2 (by positivity) hf7
    have h08 := mul_lt_mul'' h07 hb8.2 (by positivity) hf8
    exact mul_lt_mul'' h08 hb9.2 (by positivity) hf9
  constructor
  · have hnat : 528 * 10 ^ 43 * 29 <
        100 * (58504 * 72792 * 90970 * 11420 * 14404 * 18257 * 23255 * 29775 * 38326 * 49606) := by
      decide
    have hR : (528 : ℝ) * (10 : ℝ) ^ 43 * 29 <
        100 * ((58504 : ℝ) * 72792 * 90970 * 11420 * 14404 * 18257 * 23255 * 29775 *
          38326 * 49606) := by
      exact_mod_cast hnat
    have hcmp : (528 / 100 : ℝ) * (10 : ℝ) ^ 102 <
        (100 / 29 : ℝ) *
          ((58504 * 10 ^ 5 : ℝ) * (72792 * 10 ^ 5) * (90970 * 10 ^ 5) * (11420 * 10 ^ 6) *
          (14404 * 10 ^ 6) * (18257 * 10 ^ 6) * (23255 * 10 ^ 6) * (29775 * 10 ^ 6) *
          (38326 * 10 ^ 6) * (49606 * 10 ^ 6)) := by
      have hL : (528 / 100 : ℝ) * (10 : ℝ) ^ 102 =
          ((528 : ℝ) * (10 : ℝ) ^ 43 * 29) * ((10 : ℝ) ^ 57 / 29) := by ring
      have hRt : (100 / 29 : ℝ) *
          ((58504 * 10 ^ 5 : ℝ) * (72792 * 10 ^ 5) * (90970 * 10 ^ 5) * (11420 * 10 ^ 6) *
          (14404 * 10 ^ 6) * (18257 * 10 ^ 6) * (23255 * 10 ^ 6) * (29775 * 10 ^ 6) *
          (38326 * 10 ^ 6) * (49606 * 10 ^ 6)) =
          (100 * ((58504 : ℝ) * 72792 * 90970 * 11420 * 14404 * 18257 * 23255 * 29775 *
            38326 * 49606)) * ((10 : ℝ) ^ 57 / 29) := by ring
      rw [hL, hRt]
      exact mul_lt_mul_of_pos_right hR (by positivity)
    exact lt_trans hcmp (mul_lt_mul_of_pos_left hlo_prod (by positivity))
  · have hnat :
        100 * (58505 * 72793 * 90971 * 11421 * 14405 * 18258 * 23256 * 29776 * 38327 * 49607) <
        529 * 10 ^ 43 * 29 := by
      decide
    have hR :
        (100 : ℝ) * ((58505 : ℝ) * 72793 * 90971 * 11421 * 14405 * 18258 * 23256 * 29776 *
          38327 * 49607) <
        (529 : ℝ) * (10 : ℝ) ^ 43 * 29 := by
      exact_mod_cast hnat
    have hcmp : (100 / 29 : ℝ) *
        ((58505 * 10 ^ 5 : ℝ) * (72793 * 10 ^ 5) * (90971 * 10 ^ 5) * (11421 * 10 ^ 6) *
        (14405 * 10 ^ 6) * (18258 * 10 ^ 6) * (23256 * 10 ^ 6) * (29776 * 10 ^ 6) *
        (38327 * 10 ^ 6) * (49607 * 10 ^ 6)) <
        (529 / 100 : ℝ) * (10 : ℝ) ^ 102 := by
      have hL : (100 / 29 : ℝ) *
          ((58505 * 10 ^ 5 : ℝ) * (72793 * 10 ^ 5) * (90971 * 10 ^ 5) * (11421 * 10 ^ 6) *
          (14405 * 10 ^ 6) * (18258 * 10 ^ 6) * (23256 * 10 ^ 6) * (29776 * 10 ^ 6) *
          (38327 * 10 ^ 6) * (49607 * 10 ^ 6)) =
          ((100 : ℝ) * ((58505 : ℝ) * 72793 * 90971 * 11421 * 14405 * 18258 * 23256 * 29776 *
            38327 * 49607)) * ((10 : ℝ) ^ 57 / 29) := by ring
      have hRt : (529 / 100 : ℝ) * (10 : ℝ) ^ 102 =
          ((529 : ℝ) * (10 : ℝ) ^ 43 * 29) * ((10 : ℝ) ^ 57 / 29) := by ring
      rw [hL, hRt]
      exact mul_lt_mul_of_pos_right hR (by positivity)
    exact lt_trans (mul_lt_mul_of_pos_left hhi_prod (by positivity)) hcmp

/-- **Classical ISD Security Gain (Section 8, line 733; Section 9, line 770)**:
MCC `(5600, 2400, 400)` outperforms Goppa `(4096, 3556, 45)` by a factor exceeding
`0.72 × 2^206` (hence strictly exceeding the headline `2^200` claim). -/
theorem isd_security_gain_bounds :
    (72 / 100 : ℝ) * (2 : ℝ) ^ 206 <
      isdComplexity 5600 2400 400 / isdComplexity 4096 3556 45 ∧
    (2 : ℝ) ^ 200 < isdComplexity 5600 2400 400 / isdComplexity 4096 3556 45 := by
  have hg := isdComplexity_goppa_bounds
  have hm := isdComplexity_mcc_bounds
  have hg_pos : 0 < isdComplexity 4096 3556 45 := isdComplexity_pos (by omega)
  have h1 : (72 / 100 : ℝ) * (2 : ℝ) ^ 206 <
      isdComplexity 5600 2400 400 / isdComplexity 4096 3556 45 := by
    rw [lt_div_iff₀ hg_pos]
    have hmul : (72 / 100 : ℝ) * (2 : ℝ) ^ 206 * isdComplexity 4096 3556 45 <
        (72 / 100 : ℝ) * (2 : ℝ) ^ 206 * ((708 / 100 : ℝ) * (10 : ℝ) ^ 40) :=
      mul_lt_mul_of_pos_left hg.2 (by positivity)
    have hnum : (72 / 100 : ℝ) * (2 : ℝ) ^ 206 * ((708 / 100 : ℝ) * (10 : ℝ) ^ 40) <
        (528 / 100 : ℝ) * (10 : ℝ) ^ 102 := by
      have hnat : 72 * 2 ^ 206 * 708 < 100 * 528 * 10 ^ 62 := by decide
      have hR : (72 : ℝ) * (2 : ℝ) ^ 206 * 708 < 100 * 528 * (10 : ℝ) ^ 62 := by
        exact_mod_cast hnat
      have hL : (72 / 100 : ℝ) * (2 : ℝ) ^ 206 * ((708 / 100 : ℝ) * (10 : ℝ) ^ 40) =
          ((72 : ℝ) * (2 : ℝ) ^ 206 * 708) * ((10 : ℝ) ^ 40 / 10000) := by ring
      have hRt : (528 / 100 : ℝ) * (10 : ℝ) ^ 102 =
          (100 * 528 * (10 : ℝ) ^ 62) * ((10 : ℝ) ^ 40 / 10000) := by ring
      rw [hL, hRt]
      exact mul_lt_mul_of_pos_right hR (by positivity)
    exact lt_trans (lt_trans hmul hnum) hm.1
  have h2 : (2 : ℝ) ^ 200 < (72 / 100 : ℝ) * (2 : ℝ) ^ 206 := by
    have hL : (2 : ℝ) ^ 200 = 1 * (2 : ℝ) ^ 200 := by ring
    have hR : (72 / 100 : ℝ) * (2 : ℝ) ^ 206 = ((72 / 100 : ℝ) * 2 ^ 6) * (2 : ℝ) ^ 200 := by ring
    rw [hL, hR]
    exact mul_lt_mul_of_pos_right (by norm_num) (by positivity)
  exact ⟨h1, lt_trans h2 h1⟩

/-- **Quantum QISD Security Gain and Formalization Note 3 (Section 8, line 733; Section 9,
line 770)**: the ratio `C_QISD(MCC) / C_QISD(Goppa) = √(C_ISD(MCC) / C_ISD(Goppa))` lies strictly
in `(0.85 × 2^103, 0.86 × 2^103)` (actual value `≈ 0.8520 × 2^103`). In particular, it exceeds
the headline `2^100` bound and is strictly larger than the `0.35 × 2^103` estimate reported on
line 733 of `paper.md` (which halves `0.7` rather than taking `√0.7`). -/
theorem qisd_security_gain_bounds :
    (85 / 100 : ℝ) * (2 : ℝ) ^ 103 <
      qisdComplexity 5600 2400 400 / qisdComplexity 4096 3556 45 ∧
    qisdComplexity 5600 2400 400 / qisdComplexity 4096 3556 45 <
      (86 / 100 : ℝ) * (2 : ℝ) ^ 103 ∧
    (2 : ℝ) ^ 100 < qisdComplexity 5600 2400 400 / qisdComplexity 4096 3556 45 ∧
    (35 / 100 : ℝ) * (2 : ℝ) ^ 103 <
      qisdComplexity 5600 2400 400 / qisdComplexity 4096 3556 45 := by
  have hg := isdComplexity_goppa_bounds
  have hm := isdComplexity_mcc_bounds
  have hg_pos : 0 < isdComplexity 4096 3556 45 := isdComplexity_pos (by omega)
  have hq_sq : (qisdComplexity 5600 2400 400 / qisdComplexity 4096 3556 45) ^ 2 =
      isdComplexity 5600 2400 400 / isdComplexity 4096 3556 45 := by
    rw [div_pow, qisdComplexity_sq (by omega), qisdComplexity_sq (by omega)]
  have hq_pos : 0 < qisdComplexity 5600 2400 400 / qisdComplexity 4096 3556 45 :=
    div_pos (qisdComplexity_pos (by omega)) (qisdComplexity_pos (by omega))
  have hlo_sq : ((85 / 100 : ℝ) * (2 : ℝ) ^ 103) ^ 2 <
      isdComplexity 5600 2400 400 / isdComplexity 4096 3556 45 := by
    rw [lt_div_iff₀ hg_pos]
    have h1 : ((85 / 100 : ℝ) * (2 : ℝ) ^ 103) ^ 2 * isdComplexity 4096 3556 45 <
        ((85 / 100 : ℝ) * (2 : ℝ) ^ 103) ^ 2 * ((708 / 100 : ℝ) * (10 : ℝ) ^ 40) :=
      mul_lt_mul_of_pos_left hg.2 (by positivity)
    have h2 : ((85 / 100 : ℝ) * (2 : ℝ) ^ 103) ^ 2 * ((708 / 100 : ℝ) * (10 : ℝ) ^ 40) <
        (528 / 100 : ℝ) * (10 : ℝ) ^ 102 := by
      have hnat : 85 ^ 2 * 2 ^ 206 * 708 < 100 ^ 2 * 528 * 10 ^ 62 := by decide
      have hR : (85 : ℝ) ^ 2 * (2 : ℝ) ^ 206 * 708 < 100 ^ 2 * 528 * (10 : ℝ) ^ 62 := by
        exact_mod_cast hnat
      have hL : ((85 / 100 : ℝ) * (2 : ℝ) ^ 103) ^ 2 * ((708 / 100 : ℝ) * (10 : ℝ) ^ 40) =
          ((85 : ℝ) ^ 2 * (2 : ℝ) ^ 206 * 708) * ((10 : ℝ) ^ 40 / 1000000) := by ring
      have hRt : (528 / 100 : ℝ) * (10 : ℝ) ^ 102 =
          (100 ^ 2 * 528 * (10 : ℝ) ^ 62) * ((10 : ℝ) ^ 40 / 1000000) := by ring
      rw [hL, hRt]
      exact mul_lt_mul_of_pos_right hR (by positivity)
    exact lt_trans (lt_trans h1 h2) hm.1
  have hhi_sq : isdComplexity 5600 2400 400 / isdComplexity 4096 3556 45 <
      ((86 / 100 : ℝ) * (2 : ℝ) ^ 103) ^ 2 := by
    rw [div_lt_iff₀ hg_pos]
    have h1 : (529 / 100 : ℝ) * (10 : ℝ) ^ 102 <
        ((86 / 100 : ℝ) * (2 : ℝ) ^ 103) ^ 2 * ((707 / 100 : ℝ) * (10 : ℝ) ^ 40) := by
      have hnat : 100 ^ 2 * 529 * 10 ^ 62 < 86 ^ 2 * 2 ^ 206 * 707 := by decide
      have hR : (100 : ℝ) ^ 2 * 529 * (10 : ℝ) ^ 62 < 86 ^ 2 * (2 : ℝ) ^ 206 * 707 := by
        exact_mod_cast hnat
      have hL : (529 / 100 : ℝ) * (10 : ℝ) ^ 102 =
          ((100 : ℝ) ^ 2 * 529 * (10 : ℝ) ^ 62) * ((10 : ℝ) ^ 40 / 1000000) := by ring
      have hRt : ((86 / 100 : ℝ) * (2 : ℝ) ^ 103) ^ 2 * ((707 / 100 : ℝ) * (10 : ℝ) ^ 40) =
          (86 ^ 2 * (2 : ℝ) ^ 206 * 707) * ((10 : ℝ) ^ 40 / 1000000) := by ring
      rw [hL, hRt]
      exact mul_lt_mul_of_pos_right hR (by positivity)
    have h2 : ((86 / 100 : ℝ) * (2 : ℝ) ^ 103) ^ 2 * ((707 / 100 : ℝ) * (10 : ℝ) ^ 40) <
        ((86 / 100 : ℝ) * (2 : ℝ) ^ 103) ^ 2 * isdComplexity 4096 3556 45 :=
      mul_lt_mul_of_pos_left hg.1 (by positivity)
    exact lt_trans (lt_trans hm.2 h1) h2
  have hlo : (85 / 100 : ℝ) * (2 : ℝ) ^ 103 <
      qisdComplexity 5600 2400 400 / qisdComplexity 4096 3556 45 := by
    nlinarith [hq_sq, hq_pos, hlo_sq]
  have hhi : qisdComplexity 5600 2400 400 / qisdComplexity 4096 3556 45 <
      (86 / 100 : ℝ) * (2 : ℝ) ^ 103 := by
    nlinarith [hq_sq, hq_pos, hhi_sq]
  have h200 : (2 : ℝ) ^ 100 < (85 / 100 : ℝ) * (2 : ℝ) ^ 103 := by
    have hL : (2 : ℝ) ^ 100 = 1 * (2 : ℝ) ^ 100 := by ring
    have hR : (85 / 100 : ℝ) * (2 : ℝ) ^ 103 = ((85 / 100 : ℝ) * 2 ^ 3) * (2 : ℝ) ^ 100 := by ring
    rw [hL, hR]
    exact mul_lt_mul_of_pos_right (by norm_num) (by positivity)
  have h35 : (35 / 100 : ℝ) * (2 : ℝ) ^ 103 < (85 / 100 : ℝ) * (2 : ℝ) ^ 103 :=
    mul_lt_mul_of_pos_right (by norm_num) (by positivity)
  exact ⟨hlo, hhi, lt_trans h200 hlo, lt_trans h35 hlo⟩

/-- Exact parameter identities for Section 8's rate-`1/2` MCC (lines 719–726):
blocklength `N = 2 * (2400 + (14 + 386)) = 5600` and wrong-candidate Gilbert distance
`0.11 * 5600 = 616`. -/
theorem mcc_5600_params :
    2 * (2400 + (14 + 386)) = 5600 ∧ (11 / 100 : ℝ) * 5600 = 616 := by
  constructor <;> norm_num

/-! ## Section 8.3: Formalization Note 2 — Equation (42) Octal Rate-1/4 Memory-10 CC -/

/-- Binary polynomial in `F_2[x]` of degree `< d` decoded from bitmask `w` in LSB-first order
(bit `k` is the coefficient of `x^k`). -/
noncomputable def natToPolyLSB (d w : ℕ) : Polynomial (ZMod 2) :=
  ∑ k ∈ Finset.range d, if w.testBit k then (X : Polynomial (ZMod 2)) ^ k else 0

/-- Binary polynomial in `F_2[x]` of degree `< d` decoded from bitmask `w` in MSB-first order
(bit `d - 1 - k` is the coefficient of `x^k`). -/
noncomputable def natToPolyMSB (d w : ℕ) : Polynomial (ZMod 2) :=
  ∑ k ∈ Finset.range d, if w.testBit (d - 1 - k) then (X : Polynomial (ZMod 2)) ^ k else 0

/-- Coefficient formula for `natToPolyLSB`. -/
theorem coeff_natToPolyLSB (d w k : ℕ) :
    (natToPolyLSB d w).coeff k = if k < d ∧ w.testBit k then 1 else 0 := by
  have hsum : (natToPolyLSB d w).coeff k =
      ∑ i ∈ Finset.range d, (if w.testBit i then (X : Polynomial (ZMod 2)) ^ i else 0).coeff k := by
    simp [natToPolyLSB]
  rw [hsum]
  by_cases hk : k < d
  · rw [Finset.sum_eq_single k]
    · by_cases hb : w.testBit k
      · simp [hk, hb, coeff_X_pow]
      · simp [hk, hb]
    · intro i _ hne
      by_cases hb : w.testBit i
      · simp [hb, coeff_X_pow, hne.symm]
      · simp [hb]
    · intro habs; exact False.elim (habs (Finset.mem_range.mpr hk))
  · have hcond : ¬ (k < d ∧ w.testBit k) := fun h ↦ hk h.1
    simp only [hcond, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro i hi
    have hne : k ≠ i := by have := Finset.mem_range.mp hi; omega
    by_cases hb : w.testBit i
    · simp [hb, coeff_X_pow, hne]
    · simp [hb]

/-- Coefficient formula for `natToPolyMSB`. -/
theorem coeff_natToPolyMSB (d w k : ℕ) :
    (natToPolyMSB d w).coeff k = if k < d ∧ w.testBit (d - 1 - k) then 1 else 0 := by
  have hsum : (natToPolyMSB d w).coeff k =
      ∑ i ∈ Finset.range d,
        (if w.testBit (d - 1 - i) then (X : Polynomial (ZMod 2)) ^ i else 0).coeff k := by
    simp [natToPolyMSB]
  rw [hsum]
  by_cases hk : k < d
  · rw [Finset.sum_eq_single k]
    · by_cases hb : w.testBit (d - 1 - k)
      · simp [hk, hb, coeff_X_pow]
      · simp [hk, hb]
    · intro i _ hne
      by_cases hb : w.testBit (d - 1 - i)
      · simp [hb, coeff_X_pow, hne.symm]
      · simp [hb]
    · intro habs; exact False.elim (habs (Finset.mem_range.mpr hk))
  · have hcond : ¬ (k < d ∧ w.testBit (d - 1 - k)) := fun h ↦ hk h.1
    simp only [hcond, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro i hi
    have hne : k ≠ i := by have := Finset.mem_range.mp hi; omega
    by_cases hb : w.testBit (d - 1 - i)
    · simp [hb, coeff_X_pow, hne]
    · simp [hb]

/-- Exact support of `natToPolyLSB d w`. -/
theorem support_natToPolyLSB (d w : ℕ) :
    (natToPolyLSB d w).support = (Finset.range d).filter (fun k ↦ w.testBit k) := by
  ext k
  simp only [mem_support_iff, coeff_natToPolyLSB, Finset.mem_filter, Finset.mem_range]
  by_cases h : k < d ∧ w.testBit k
  · simp [h]
  · simp [h]

/-- Exact support of `natToPolyMSB d w`. -/
theorem support_natToPolyMSB (d w : ℕ) :
    (natToPolyMSB d w).support = (Finset.range d).filter (fun k ↦ w.testBit (d - 1 - k)) := by
  ext k
  simp only [mem_support_iff, coeff_natToPolyMSB, Finset.mem_filter, Finset.mem_range]
  by_cases h : k < d ∧ w.testBit (d - 1 - k)
  · simp [h]
  · simp [h]

/-- Degree bound `natDegree ≤ d - 1` for `natToPolyLSB d w`. -/
theorem natDegree_natToPolyLSB_le (d w : ℕ) : (natToPolyLSB d w).natDegree ≤ d - 1 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_natToPolyLSB]
  have hnot : ¬ (k < d ∧ w.testBit k) := fun h ↦ by omega
  simp [hnot]

/-- Degree bound `natDegree ≤ d - 1` for `natToPolyMSB d w`. -/
theorem natDegree_natToPolyMSB_le (d w : ℕ) : (natToPolyMSB d w).natDegree ≤ d - 1 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_natToPolyMSB]
  have hnot : ¬ (k < d ∧ w.testBit (d - 1 - k)) := fun h ↦ by omega
  simp [hnot]

/-- Equation (42) generator tuple `G_P(x) = [2327, 2313, 2671, 3175]` (octal, memory `10`, `11`
bits per generator) under LSB-first octal bit ordering. -/
noncomputable def eq42GenPLSB : Fin 4 → Polynomial (ZMod 2) :=
  ![natToPolyLSB 11 0o2327, natToPolyLSB 11 0o2313,
    natToPolyLSB 11 0o2671, natToPolyLSB 11 0o3175]

/-- Equation (42) generator tuple `G_P(x) = [2327, 2313, 2671, 3175]` (octal, memory `10`, `11`
bits per generator) under MSB-first octal bit ordering. -/
noncomputable def eq42GenPMSB : Fin 4 → Polynomial (ZMod 2) :=
  ![natToPolyMSB 11 0o2327, natToPolyMSB 11 0o2313,
    natToPolyMSB 11 0o2671, natToPolyMSB 11 0o3175]

/-- All four Equation (42) generators have degree `≤ 10` under both bit-order conventions. -/
theorem eq42GenP_natDegree_le :
    (∀ j : Fin 4, (eq42GenPLSB j).natDegree ≤ 10) ∧
    (∀ j : Fin 4, (eq42GenPMSB j).natDegree ≤ 10) := by
  constructor
  · intro j; fin_cases j <;> exact natDegree_natToPolyLSB_le 11 _
  · intro j; fin_cases j <;> exact natDegree_natToPolyMSB_le 11 _

/-- **Formalization Note 2 — Disproof of `d_free = 29` for Equation (42)** (`paper.md:738-741`):
for the octal rate-`1/4`, memory-`10` convolutional code `G_P(x) = [2327, 2313, 2671, 3175]`,
evaluating at `m(x) = 1` gives binary weights `7 + 6 + 7 + 8 = 28` under **both** LSB-first and
MSB-first octal conventions, so `convFreeDist ≤ 28 < 29`. -/
theorem convFreeDist_eq42_le_28 :
    convFreeDist eq42GenPLSB ≤ 28 ∧ convFreeDist eq42GenPMSB ≤ 28 := by
  constructor
  · have hle := convFreeDist_le_of_ne_zero eq42GenPLSB (m := 1) one_ne_zero
    have hw : ∑ j : Fin 4, ((1 : Polynomial (ZMod 2)) * eq42GenPLSB j).support.card = 28 := by
      rw [Fin.sum_univ_four]
      simp only [one_mul, eq42GenPLSB, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        support_natToPolyLSB]
      decide
    omega
  · have hle := convFreeDist_le_of_ne_zero eq42GenPMSB (m := 1) one_ne_zero
    have hw : ∑ j : Fin 4, ((1 : Polynomial (ZMod 2)) * eq42GenPMSB j).support.card = 28 := by
      rw [Fin.sum_univ_four]
      simp only [one_mul, eq42GenPMSB, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        support_natToPolyMSB]
      decide
    omega

/-- Repaired weight-29 variant of Equation (42) obtained by changing octal `2313` (weight `6`)
to `2353` (weight `7`): evaluating at `m(x) = 1` gives generator weight `7 + 7 + 7 + 8 = 29`
under both bit-order conventions. -/
theorem eq42_repaired_weight_one :
    let repLSB : Fin 4 → Polynomial (ZMod 2) :=
      ![natToPolyLSB 11 0o2327, natToPolyLSB 11 0o2353,
        natToPolyLSB 11 0o2671, natToPolyLSB 11 0o3175]
    let repMSB : Fin 4 → Polynomial (ZMod 2) :=
      ![natToPolyMSB 11 0o2327, natToPolyMSB 11 0o2353,
        natToPolyMSB 11 0o2671, natToPolyMSB 11 0o3175]
    (∑ j : Fin 4, ((1 : Polynomial (ZMod 2)) * repLSB j).support.card = 29) ∧
    (∑ j : Fin 4, ((1 : Polynomial (ZMod 2)) * repMSB j).support.card = 29) := by
  constructor
  · rw [Fin.sum_univ_four]
    simp only [one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, support_natToPolyLSB]
    decide
  · rw [Fin.sum_univ_four]
    simp only [one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, support_natToPolyMSB]
    decide

/-! ## Section 8.4: Window Decoding Failure and Multi-Window Success Probabilities -/

/-- Binomial tail probability that more than `t` errors occur in a `W`-bit decoding window at
independent bit error rate `p` (Section 8, line 753). -/
noncomputable def windowFailProb (W t : ℕ) (p : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc (t + 1) W, (W.choose k : ℝ) * p ^ k * (1 - p) ^ (W - k)

/-- Probability that `M` independent decoding windows all succeed (Section 8, line 753). -/
noncomputable def multiWindowSuccessProb (W t M : ℕ) (p : ℝ) : ℝ :=
  (1 - windowFailProb W t p) ^ M

/-- Semantic unfolding of `windowFailProb`. -/
theorem windowFailProb_apply (W t : ℕ) (p : ℝ) :
    windowFailProb W t p =
      ∑ k ∈ Finset.Icc (t + 1) W, (W.choose k : ℝ) * p ^ k * (1 - p) ^ (W - k) := by
  rfl

/-- Semantic unfolding of `multiWindowSuccessProb`. -/
theorem multiWindowSuccessProb_apply (W t M : ℕ) (p : ℝ) :
    multiWindowSuccessProb W t M p = (1 - windowFailProb W t p) ^ M := by
  rfl

/-- Exact effective Viterbi-input error rate in Section 8 (lines 747–751):
`α / N = (0.18 + 0 + 0 + 0.13) / 4 = 0.0775` and `e + α / N = 0.04 + 0.0775 = 0.1175 = 47 / 400`. -/
theorem effective_error_rate_section8 :
    ((18 / 100 : ℝ) + 0 + 0 + 13 / 100) / 4 = 31 / 400 ∧
    (4 / 100 : ℝ) + 31 / 400 = 47 / 400 := by
  constructor <;> norm_num

/-- **Section 8 Single-Window Decoding Failure Probability (line 753)**:
for a `44`-bit window correcting up to `14` errors at bit error rate `p = 0.1175 = 47 / 400`,
`8.998 × 10⁻⁵ < windowFailProb 44 14 (47 / 400) < 8.999 × 10⁻⁵`. -/
theorem windowFailProb_section8_bounds :
    (8998 / 10 ^ 8 : ℝ) < windowFailProb 44 14 (47 / 400) ∧
    windowFailProb 44 14 (47 / 400) < (8999 / 10 ^ 8 : ℝ) := by
  rw [windowFailProb_apply]
  have hsum :
      ∑ k ∈ Finset.Icc 15 44, (Nat.choose 44 k : ℝ) * (47 / 400 : ℝ) ^ k *
          (1 - (47 / 400 : ℝ)) ^ (44 - k) =
        ((∑ k ∈ Finset.Icc 15 44, Nat.choose 44 k * 47 ^ k * 353 ^ (44 - k) : ℕ) : ℝ) /
          ((400 ^ 44 : ℕ) : ℝ) := by
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk44 : k ≤ 44 := (Finset.mem_Icc.mp hk).2
    have hsub : (1 - (47 / 400 : ℝ)) = 353 / 400 := by norm_num
    rw [hsub, div_pow, div_pow]
    have h400 : (400 : ℝ) ^ k * (400 : ℝ) ^ (44 - k) = (400 : ℝ) ^ 44 := by
      rw [← pow_add, Nat.add_sub_of_le hk44]
    have h400_ne : (400 : ℝ) ^ 44 ≠ 0 := by positivity
    have hk_ne : (400 : ℝ) ^ k ≠ 0 := by positivity
    have hmk_ne : (400 : ℝ) ^ (44 - k) ≠ 0 := by positivity
    field_simp [h400_ne, hk_ne, hmk_ne]
    rw [mul_assoc, h400]
    ring
  rw [hsum]
  set num : ℕ := ∑ k ∈ Finset.Icc 15 44, Nat.choose 44 k * 47 ^ k * 353 ^ (44 - k)
  set den : ℕ := 400 ^ 44
  have hden_pos : (0 : ℝ) < (den : ℝ) := by
    have : 0 < den := by positivity
    exact Nat.cast_pos.mpr this
  have hlo_nat : 8998 * den < 10 ^ 8 * num := by decide
  have hhi_nat : 10 ^ 8 * num < 8999 * den := by decide
  have hloR : (8998 : ℝ) * (den : ℝ) < (10 : ℝ) ^ 8 * (num : ℝ) := by exact_mod_cast hlo_nat
  have hhiR : (10 : ℝ) ^ 8 * (num : ℝ) < (8999 : ℝ) * (den : ℝ) := by exact_mod_cast hhi_nat
  constructor
  · rw [div_lt_div_iff₀ (by positivity) hden_pos]
    linarith
  · rw [div_lt_div_iff₀ hden_pos (by positivity)]
    linarith

/-- **Section 8 Multi-Window Decoding Success Probability (line 753)**:
over `500` independent `44`-bit windows, `0.955 < (1 - P_fail)^500 < 0.957`
(paper's approximation `≈ 0.956`). -/
theorem multiWindowSuccessProb_section8_bounds :
    (955 / 1000 : ℝ) < multiWindowSuccessProb 44 14 500 (47 / 400) ∧
    multiWindowSuccessProb 44 14 500 (47 / 400) < (957 / 1000 : ℝ) := by
  rw [multiWindowSuccessProb_apply]
  have hw := windowFailProb_section8_bounds
  have h1m_lo : (1 - 8999 / 10 ^ 8 : ℝ) < 1 - windowFailProb 44 14 (47 / 400) := by linarith
  have h1m_hi : 1 - windowFailProb 44 14 (47 / 400) < (1 - 8998 / 10 ^ 8 : ℝ) := by linarith
  have h1m_pos : 0 ≤ (1 - 8999 / 10 ^ 8 : ℝ) := by norm_num
  have h1m_wpos : 0 ≤ 1 - windowFailProb 44 14 (47 / 400) :=
    le_of_lt (lt_of_le_of_lt h1m_pos h1m_lo)
  constructor
  · have hpow : (1 - 8999 / 10 ^ 8 : ℝ) ^ 500 ≤
        (1 - windowFailProb 44 14 (47 / 400)) ^ 500 :=
      pow_le_pow_left₀ h1m_pos (le_of_lt h1m_lo) 500
    have hbern : 1 + (500 : ℕ) * (-(8999 / 10 ^ 8 : ℝ)) ≤
        (1 + (-(8999 / 10 ^ 8 : ℝ))) ^ 500 :=
      one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ -(8999 / 10 ^ 8)) 500
    have hval : (955 / 1000 : ℝ) < 1 + (500 : ℕ) * (-(8999 / 10 ^ 8 : ℝ)) := by norm_num
    rw [← sub_eq_add_neg] at hbern
    exact lt_of_lt_of_le (lt_of_lt_of_le hval hbern) hpow
  · have hpow : (1 - windowFailProb 44 14 (47 / 400)) ^ 500 ≤
        (1 - 8998 / 10 ^ 8 : ℝ) ^ 500 :=
      pow_le_pow_left₀ h1m_wpos (le_of_lt h1m_hi) 500
    have hsplit : (1 - 8998 / 10 ^ 8 : ℝ) ^ 500 = ((1 - 8998 / 10 ^ 8 : ℝ) ^ 25) ^ 20 := by
      rw [← pow_mul]
    have h25 : (1 - 8998 / 10 ^ 8 : ℝ) ^ 25 < 997754 / 1000000 := by
      have hnat : 99991002 ^ 25 * 1000000 < 997754 * (10 ^ 8) ^ 25 := by decide
      have hR : ((99991002 : ℝ) ^ 25) * 1000000 < 997754 * ((10 : ℝ) ^ 8) ^ 25 := by
        exact_mod_cast hnat
      rw [show (1 - 8998 / 10 ^ 8 : ℝ) = 99991002 / (10 : ℝ) ^ 8 by norm_num, div_pow,
        div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith
    have h20 : (997754 / 1000000 : ℝ) ^ 20 < 957 / 1000 := by
      have hnat : 997754 ^ 20 * 1000 < 957 * 1000000 ^ 20 := by decide
      have hR : (997754 : ℝ) ^ 20 * 1000 < 957 * (1000000 : ℝ) ^ 20 := by
        exact_mod_cast hnat
      rw [div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hstep : ((1 - 8998 / 10 ^ 8 : ℝ) ^ 25) ^ 20 < (997754 / 1000000 : ℝ) ^ 20 :=
      pow_lt_pow_left₀ h25 (by positivity) (by norm_num)
    rw [hsplit] at hpow
    exact lt_of_le_of_lt hpow (lt_trans hstep h20)

/-! ## Section 8.5: Parallel Viterbi ACS Decryption Complexity -/

/-- Number of Add-Compare-Select (ACS) modules per plaintext bit for `2^l` parallel Viterbi
decoders each traversing a `2^p`-state trellis (Section 8, line 764). -/
def totalACSPerBit (l p : ℕ) : ℕ :=
  2 ^ l * 2 ^ p

/-- Total number of ACS operations across a `K`-bit plaintext (Section 8, line 764). -/
def totalACS (K l p : ℕ) : ℕ :=
  K * totalACSPerBit l p

/-- Combined per-bit ACS complexity equals `2 ^ (l + p)` (Section 8, line 764). -/
theorem totalACSPerBit_eq (l p : ℕ) : totalACSPerBit l p = 2 ^ (l + p) := by
  rw [totalACSPerBit, pow_add]

/-- Total ACS complexity equals `K * 2 ^ (l + p)`. -/
theorem totalACS_eq (K l p : ℕ) : totalACS K l p = K * 2 ^ (l + p) := by
  rw [totalACS, totalACSPerBit_eq]

/-- Total ACS complexity scales linearly with plaintext length `K` (Section 8, line 764). -/
theorem totalACS_add (K₁ K₂ l p : ℕ) :
    totalACS (K₁ + K₂) l p = totalACS K₁ l p + totalACS K₂ l p := by
  rw [totalACS, totalACS, totalACS, Nat.add_mul]

/-- Concrete Section 8 evaluation (`l = 5`, `p = 10`): `2^(5 + 10) = 32768` ACS operations per
plaintext bit (line 764). -/
theorem totalACSPerBit_section8 : totalACSPerBit 5 10 = 32768 := by
  rw [totalACSPerBit_eq]
  norm_num

end

end Papers.arxiv_2510_15515
