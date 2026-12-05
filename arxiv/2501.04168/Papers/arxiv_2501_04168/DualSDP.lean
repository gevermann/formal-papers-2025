/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalPapers Contributors
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lev Stambler, "Quantum One-Time Memories
   from Stateless Hardware, Random Access Codes, and Simple Nonconvex Optimization",
   arXiv:2501.04168, https://arxiv.org/abs/2501.04168. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_04168.TailBounds

import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace

/-!
# Exact Dual SDP Certificate and Two-Stage Quantum Extraction Bound

This module establishes the information-theoretic core used to prove unconditional soundness of
Protocol 1 (`thm:otmSound`, `main.tex:741-844`) against arbitrary entangled adaptive quantum
adversaries.

## Main definitions

* `Papers.arxiv_2501_04168.qracWeightedTau`: Single-qubit exponentially weighted marginal QRAC
  operator `(1/2) (2^{1[x₁ = 0]} E(r₀, 0) + 2^{1[x₁ = 1]} E(r₀, 1))`.
* `Papers.arxiv_2501_04168.dualY`: Exact rational diagonal `2 × 2` dual SDP certificate matrices
  for each `(x₀, r₀) ∈ {0, 1}²`.

## Main results

* `Papers.arxiv_2501_04168.dualY_sub_tau_posSemidef`: Single-qubit dual SDP feasibility
  `dualY x₀ r₀ ⪰ (1/2) · 2^{1[x₀ = r₀]} · qracWeightedTau r₀ x₁` for all `x₀, r₀, x₁ ∈ Bool`.
* `Papers.arxiv_2501_04168.dualY_sum_r0`: Exact identity
  `dualY x₀ false + dualY x₀ true = (61 / 40) · I`.
* `Papers.arxiv_2501_04168.twoStage_exp_moment_le`: Tensorized exponential-moment bound
  `E[2^{match(x₀, r₀) + match(x₁, r₁)}] ≤ (61 / 20)^n` for any adaptive two-stage sub-POVM `(P, Q)`
  where `P x₀` is independent of `(r₀, r₁)` and `Q x₀ r₀ x₁` is independent of `r₁`.
* `Papers.arxiv_2501_04168.twoStage_win_prob_le_alpha`: Exponentially small upper bound
  `(19 / 20)^n` on the probability that an adaptive two-stage measurement outputs `x₀` accepted by
  `FuzzyLock_{r_α}` followed by `x₁` accepted by `FuzzyLock_{r_{1 - α}}`.

## References

* L. Stambler, *Quantum One-Time Memories from Stateless Hardware, Random Access Codes, and Simple
  Nonconvex Optimization*, arXiv:2501.04168, Section 4.
-/

public section

namespace Papers.arxiv_2501_04168

open Cslib.Quantum
open scoped Matrix ComplexOrder

/-! ### Helper: `2 × 2` Real-Symmetric Positive Semidefiniteness -/

/-- A `2 × 2` real-symmetric complex matrix with strictly positive top-left entry `a > 0` and
nonnegative determinant `a * d - b ^ 2 ≥ 0` is positive semidefinite. -/
private theorem posSemidef_bool_real_sym (M : Matrix Bool Bool ℂ) (a b d : ℝ)
    (h00 : M false false = (a : ℂ)) (h11 : M true true = (d : ℂ))
    (h01 : M false true = (b : ℂ)) (h10 : M true false = (b : ℂ))
    (ha : 0 < a) (hdet : b ^ 2 ≤ a * d) : M.PosSemidef := by
  have hH : M.IsHermitian := by
    ext i j
    cases i <;> cases j <;>
      simp [Matrix.conjTranspose_apply, h00, h11, h01, h10]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hH, fun x ↦ ?_⟩
  have hquad : star x ⬝ᵥ M *ᵥ x =
      (((a * ((x false).re ^ 2 + (x false).im ^ 2) +
        d * ((x true).re ^ 2 + (x true).im ^ 2) +
        2 * b * ((x false).re * (x true).re + (x false).im * (x true).im)) : ℝ) : ℂ) := by
    apply Complex.ext
    · simp only [dotProduct, Matrix.mulVec, Fintype.sum_bool, Pi.star_apply, Complex.star_def,
        h00, h11, h01, h10, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    · simp only [dotProduct, Matrix.mulVec, Fintype.sum_bool, Pi.star_apply, Complex.star_def,
        h00, h11, h01, h10, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
  rw [hquad, Complex.nonneg_iff]
  refine ⟨?_, (Complex.ofReal_im _).symm⟩
  simp only [Complex.ofReal_re]
  have hre : 0 ≤ a * (a * (x false).re ^ 2 + d * (x true).re ^ 2 +
      2 * b * ((x false).re * (x true).re)) := by
    have h1 := sq_nonneg (a * (x false).re + b * (x true).re)
    have h2 : 0 ≤ (a * d - b ^ 2) * (x true).re ^ 2 :=
      mul_nonneg (sub_nonneg.mpr hdet) (sq_nonneg _)
    linarith
  have him : 0 ≤ a * (a * (x false).im ^ 2 + d * (x true).im ^ 2 +
      2 * b * ((x false).im * (x true).im)) := by
    have h1 := sq_nonneg (a * (x false).im + b * (x true).im)
    have h2 : 0 ≤ (a * d - b ^ 2) * (x true).im ^ 2 :=
      mul_nonneg (sub_nonneg.mpr hdet) (sq_nonneg _)
    linarith
  nlinarith

/-! ### Single-Qubit Dual SDP Certificate -/

/-- Single-qubit exponentially weighted marginal QRAC operator
`τ(r₀, x₁) = (1/2) (2^{1[x₁ = 0]} E(r₀, 0) + 2^{1[x₁ = 1]} E(r₀, 1))`. -/
noncomputable def qracWeightedTau (r₀ x₁ : Bool) : Matrix Bool Bool ℂ :=
  (2⁻¹ : ℂ) • ((if !x₁ then (2 : ℂ) else 1) • qracEnc (r₀, false) +
    (if x₁ then (2 : ℂ) else 1) • qracEnc (r₀, true))

/-- Sum expansion of `2 • qracWeightedTau`. -/
theorem two_smul_qracWeightedTau (r₀ x₁ : Bool) :
    (2 : ℂ) • qracWeightedTau r₀ x₁ =
      (if x₁ = false then (2 : ℂ) else 1) • qracEnc (r₀, false) +
        (if x₁ = true then (2 : ℂ) else 1) • qracEnc (r₀, true) := by
  unfold qracWeightedTau
  rw [smul_smul]
  have h2 : (2 : ℂ) * 2⁻¹ = 1 := by norm_num
  rw [h2, one_smul]
  cases x₁ <;> simp

/-- `qracWeightedTau r₀ x₁` is positive semidefinite. -/
theorem qracWeightedTau_posSemidef (r₀ x₁ : Bool) : (qracWeightedTau r₀ x₁).PosSemidef := by
  unfold qracWeightedTau
  have hhalf : (0 : ℂ) ≤ (2⁻¹ : ℂ) := Complex.nonneg_iff.mpr ⟨by norm_num, by simp⟩
  have h1 : (0 : ℂ) ≤ (1 : ℂ) := Complex.nonneg_iff.mpr ⟨by norm_num, by simp⟩
  have h2 : (0 : ℂ) ≤ (2 : ℂ) := Complex.nonneg_iff.mpr ⟨by norm_num, by simp⟩
  refine (Matrix.PosSemidef.add ?_ ?_).smul hhalf
  · cases x₁
    · exact (isDensityMatrix_qracEnc (r₀, false)).posSemidef.smul h2
    · exact (isDensityMatrix_qracEnc (r₀, false)).posSemidef.smul h1
  · cases x₁
    · exact (isDensityMatrix_qracEnc (r₀, true)).posSemidef.smul h1
    · exact (isDensityMatrix_qracEnc (r₀, true)).posSemidef.smul h2

/-- Diagonal entries of the exact rational dual SDP certificate `dualY x₀ r₀`. -/
private noncomputable def dualYDiag (x₀ r₀ b : Bool) : ℝ :=
  match x₀, r₀, b with
  | false, false, false => 11 / 8
  | false, false, true  => 5 / 8
  | false, true,  false => 3 / 20
  | false, true,  true  => 9 / 10
  | true,  false, false => 9 / 10
  | true,  false, true  => 3 / 20
  | true,  true,  false => 5 / 8
  | true,  true,  true  => 11 / 8

/-- Exact rational diagonal `2 × 2` dual SDP certificate matrix `Y(x₀, r₀)`. -/
noncomputable def dualY (x₀ r₀ : Bool) : Matrix Bool Bool ℂ :=
  Matrix.diagonal fun b ↦ (dualYDiag x₀ r₀ b : ℂ)

/-- Each `dualY x₀ r₀` is positive semidefinite. -/
theorem dualY_posSemidef (x₀ r₀ : Bool) : (dualY x₀ r₀).PosSemidef := by
  unfold dualY
  rw [Matrix.posSemidef_diagonal_iff]
  intro b
  rw [Complex.nonneg_iff]
  refine ⟨?_, by simp⟩
  cases x₀ <;> cases r₀ <;> cases b <;> norm_num [dualYDiag]

/-- Summing `dualY x₀ r₀` over `r₀ ∈ Bool` yields the exact scalar matrix `(61 / 40) • 1`. -/
theorem dualY_sum_r0 (x₀ : Bool) :
    dualY x₀ false + dualY x₀ true = (61 / 40 : ℂ) • 1 := by
  ext i j
  cases x₀ <;> cases i <;> cases j <;>
    simp [dualY, dualYDiag] <;>
    norm_num

/-- Closed entrywise formulas for `qracWeightedTau r₀ x₁`. -/
private theorem qracWeightedTau_entries (r₀ x₁ : Bool) :
    qracWeightedTau r₀ x₁ false false =
        (((3 + 3 * bitSign r₀ * (Real.sqrt 2 / 2)) / 4 : ℝ) : ℂ) ∧
    qracWeightedTau r₀ x₁ true true =
        (((3 - 3 * bitSign r₀ * (Real.sqrt 2 / 2)) / 4 : ℝ) : ℂ) ∧
    qracWeightedTau r₀ x₁ false true =
        (((bitSign x₁ * (Real.sqrt 2 / 2)) / 4 : ℝ) : ℂ) ∧
    qracWeightedTau r₀ x₁ true false =
        (((bitSign x₁ * (Real.sqrt 2 / 2)) / 4 : ℝ) : ℂ) := by
  unfold qracWeightedTau
  rw [qracEnc_pauli_form r₀ false, qracEnc_pauli_form r₀ true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · cases r₀ <;> cases x₁ <;>
      simp only [Bool.not_false, Bool.not_true, ↓reduceIte, bitSign_false, bitSign_true,
        one_mul, neg_mul, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
        pauliZ_apply, pauliX_apply, smul_eq_mul, Bool.false_eq_true, Bool.true_eq_false,
        Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
        Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat] <;>
      ring

/-- Single-qubit dual SDP feasibility: for all `x₀, r₀, x₁ ∈ Bool`,
`(1/2) · 2^{1[x₀ = r₀]} · τ(r₀, x₁) ⪯ dualY x₀ r₀`. -/
theorem dualY_sub_tau_posSemidef (x₀ r₀ x₁ : Bool) :
    (dualY x₀ r₀ - (2⁻¹ : ℂ) • (if x₀ = r₀ then (2 : ℂ) else 1) •
      qracWeightedTau r₀ x₁).PosSemidef := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_bounds : (1414 / 1000 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < (1415 / 1000 : ℝ) := by
    constructor <;> nlinarith
  obtain ⟨h00, h11, h01, h10⟩ := qracWeightedTau_entries r₀ x₁
  set M := dualY x₀ r₀ -
    (2⁻¹ : ℂ) • (if x₀ = r₀ then (2 : ℂ) else 1) • qracWeightedTau r₀ x₁
  have hentry :
      let w : ℝ := if x₀ = r₀ then 2 else 1
      let a : ℝ := dualYDiag x₀ r₀ false - (w / 8) * (3 + 3 * bitSign r₀ * (Real.sqrt 2 / 2))
      let d : ℝ := dualYDiag x₀ r₀ true - (w / 8) * (3 - 3 * bitSign r₀ * (Real.sqrt 2 / 2))
      let b : ℝ := -(w / 8) * (bitSign x₁ * (Real.sqrt 2 / 2))
      M false false = (a : ℂ) ∧ M true true = (d : ℂ) ∧
        M false true = (b : ℂ) ∧ M true false = (b : ℂ) := by
    dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp only [M, dualY, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply,
        Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, h00, h11, h01, h10, smul_eq_mul]
      cases x₀ <;> cases r₀ <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false] <;>
        push_cast <;> ring
  obtain ⟨hM00, hM11, hM01, hM10⟩ := hentry
  refine posSemidef_bool_real_sym M _ _ _ hM00 hM11 hM01 hM10 ?_ ?_
  · cases x₀ <;> cases r₀ <;>
      simp only [dualYDiag, bitSign_false, bitSign_true, ↓reduceIte, Bool.false_eq_true,
        Bool.true_eq_false] <;>
      nlinarith
  · cases x₀ <;> cases r₀ <;> cases x₁ <;>
      simp only [dualYDiag, bitSign_false, bitSign_true, ↓reduceIte, Bool.false_eq_true,
        Bool.true_eq_false] <;>
      nlinarith

/-! ### Tensorized Two-Stage Quantum Extraction Bound -/

/-- Helper: trace inner product of two PSD matrices has nonnegative real part. -/
private theorem trace_mul_re_nonneg {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  classical
  exact (Complex.nonneg_iff.mp (hA.trace_mul_nonneg hB)).1

/-- Helper: Loewner monotonicity of `(A * B).trace.re` in the right factor. -/
private theorem trace_mul_re_le_right {ι : Type*} [Fintype ι]
    {A B C : Matrix ι ι ℂ} (hA : A.PosSemidef) (hBC : (C - B).PosSemidef) :
    (A * B).trace.re ≤ (A * C).trace.re := by
  have hnn := trace_mul_re_nonneg hA hBC
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at hnn
  linarith

/-- Helper: Loewner monotonicity of `(A * B).trace.re` in the left factor. -/
private theorem trace_mul_re_le_left {ι : Type*} [Fintype ι]
    {A B C : Matrix ι ι ℂ} (hAB : (B - A).PosSemidef) (hC : C.PosSemidef) :
    (A * C).trace.re ≤ (B * C).trace.re := by
  have hnn := trace_mul_re_nonneg hAB hC
  rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re] at hnn
  linarith

/-- Tensorized exponential-moment bound for any two-stage adaptive quantum sub-POVM `(P, Q)` on
`ℂ^{Fin n → Bool}` where `P x₀` is independent of `(r₀, r₁)`, `Q x₀ r₀ x₁` is independent of `r₁`,
`∑ x₁, Q x₀ r₀ x₁ ⪯ P x₀`, and `∑ x₀, P x₀ ⪯ I`. -/
theorem twoStage_exp_moment_le {n : ℕ}
    (P : (Fin n → Bool) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (Q : (Fin n → Bool) → (Fin n → Bool) → (Fin n → Bool) →
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hQ_psd : ∀ x₀ r₀ x₁, (Q x₀ r₀ x₁).PosSemidef)
    (hQ_le : ∀ x₀ r₀, (P x₀ - ∑ x₁ : Fin n → Bool, Q x₀ r₀ x₁).PosSemidef)
    (hP_le : (1 - ∑ x₀ : Fin n → Bool, P x₀).PosSemidef) :
    ((4 : ℝ) ^ n)⁻¹ *
      ∑ r₀ : Fin n → Bool, ∑ r₁ : Fin n → Bool, ∑ x₀ : Fin n → Bool, ∑ x₁ : Fin n → Bool,
        (2 : ℝ) ^ (matchCount x₀ r₀ + matchCount x₁ r₁) *
          (Q x₀ r₀ x₁ * qracState r₀ r₁).trace.re ≤ (61 / 20 : ℝ) ^ n := by
  -- Step 1: Tensorize the single-qubit dual SDP inequality at each `(x₀, r₀, x₁)`.
  have htau_sum (r₀ x₁ : Fin n → Bool) :
      ∑ r₁ : Fin n → Bool, ((2 : ℂ) ^ matchCount x₁ r₁) • qracState r₀ r₁ =
        (2 : ℂ) ^ n • nTensor (fun i ↦ qracWeightedTau (r₀ i) (x₁ i)) := by
    have hterm (r₁ : Fin n → Bool) :
        ((2 : ℂ) ^ matchCount x₁ r₁) • qracState r₀ r₁ =
          nTensor (fun i ↦ (if x₁ i = r₁ i then (2 : ℂ) else 1) • qracEnc (r₀ i, r₁ i)) := by
      rw [nTensor_smul, prod_two_ite_eq_two_pow_matchCount, qracState_eq_nTensor]
    simp_rw [hterm]
    rw [sum_nTensor (fun i b ↦ (if x₁ i = b then (2 : ℂ) else 1) • qracEnc (r₀ i, b))]
    simp_rw [← two_smul_qracWeightedTau]
    rw [nTensor_smul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have htensor_sdp (x₀ r₀ x₁ : Fin n → Bool) :
      (nTensor (fun i ↦ dualY (x₀ i) (r₀ i)) -
        ((((4 : ℝ) ^ n)⁻¹ : ℝ) : ℂ) •
          ∑ r₁ : Fin n → Bool,
            ((2 : ℂ) ^ (matchCount x₀ r₀ + matchCount x₁ r₁)) • qracState r₀ r₁).PosSemidef := by
    have hrhs :
        ((((4 : ℝ) ^ n)⁻¹ : ℝ) : ℂ) •
          ∑ r₁ : Fin n → Bool,
            ((2 : ℂ) ^ (matchCount x₀ r₀ + matchCount x₁ r₁)) • qracState r₀ r₁ =
        nTensor (fun i ↦ (2⁻¹ : ℂ) • (if x₀ i = r₀ i then (2 : ℂ) else 1) •
          qracWeightedTau (r₀ i) (x₁ i)) := by
      have hpow : ∀ r₁ : Fin n → Bool,
          ((2 : ℂ) ^ (matchCount x₀ r₀ + matchCount x₁ r₁)) • qracState r₀ r₁ =
            ((2 : ℂ) ^ matchCount x₀ r₀) •
              (((2 : ℂ) ^ matchCount x₁ r₁) • qracState r₀ r₁) := by
        intro r₁
        rw [smul_smul, pow_add]
      simp_rw [hpow, ← Finset.smul_sum, htau_sum]
      rw [smul_smul, smul_smul]
      have hprod :
          nTensor (fun i ↦ (2⁻¹ : ℂ) • (if x₀ i = r₀ i then (2 : ℂ) else 1) •
            qracWeightedTau (r₀ i) (x₁ i)) =
          ((2⁻¹ : ℂ) ^ n * (2 : ℂ) ^ matchCount x₀ r₀) •
            nTensor (fun i ↦ qracWeightedTau (r₀ i) (x₁ i)) := by
        have hsm : ∀ i : Fin n,
            (2⁻¹ : ℂ) • (if x₀ i = r₀ i then (2 : ℂ) else 1) • qracWeightedTau (r₀ i) (x₁ i) =
              ((2⁻¹ : ℂ) * (if x₀ i = r₀ i then (2 : ℂ) else 1)) •
                qracWeightedTau (r₀ i) (x₁ i) := fun i ↦ by rw [smul_smul]
        simp_rw [hsm, nTensor_smul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, prod_two_ite_eq_two_pow_matchCount]
      rw [hprod]
      congr 1
      have h4 : ((((4 : ℝ) ^ n)⁻¹ : ℝ) : ℂ) * (2 : ℂ) ^ n = (2⁻¹ : ℂ) ^ n := by
        have h4r : ((4 : ℝ) ^ n)⁻¹ * (2 : ℝ) ^ n = (2⁻¹ : ℝ) ^ n := by
          rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, mul_inv, mul_assoc,
            inv_mul_cancel₀ (by positivity), mul_one, inv_pow]
        have h4c := congrArg Complex.ofReal h4r
        simpa [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv] using h4c
      calc ((((4 : ℝ) ^ n)⁻¹ : ℝ) : ℂ) * (2 : ℂ) ^ matchCount x₀ r₀ * (2 : ℂ) ^ n
          = ((((4 : ℝ) ^ n)⁻¹ : ℝ) : ℂ) * (2 : ℂ) ^ n * (2 : ℂ) ^ matchCount x₀ r₀ := by ring
        _ = (2⁻¹ : ℂ) ^ n * (2 : ℂ) ^ matchCount x₀ r₀ := by rw [h4]
    rw [hrhs]
    refine nTensor_le_nTensor ?_ (fun i ↦ dualY_sub_tau_posSemidef (x₀ i) (r₀ i) (x₁ i))
    intro i
    have hhalf : (0 : ℂ) ≤ (2⁻¹ : ℂ) := Complex.nonneg_iff.mpr ⟨by norm_num, by simp⟩
    have h1 : (0 : ℂ) ≤ (1 : ℂ) := Complex.nonneg_iff.mpr ⟨by norm_num, by simp⟩
    have h2 : (0 : ℂ) ≤ (2 : ℂ) := Complex.nonneg_iff.mpr ⟨by norm_num, by simp⟩
    refine (Matrix.PosSemidef.smul ?_ hhalf)
    split_ifs
    · exact (qracWeightedTau_posSemidef (r₀ i) (x₁ i)).smul h2
    · exact (qracWeightedTau_posSemidef (r₀ i) (x₁ i)).smul h1
  -- Step 2: Reorder the quadruple sum to `(x₀, r₀, x₁, r₁)` and apply the SDP bound.
  have hreord :
      ((4 : ℝ) ^ n)⁻¹ *
        ∑ r₀ : Fin n → Bool, ∑ r₁ : Fin n → Bool, ∑ x₀ : Fin n → Bool, ∑ x₁ : Fin n → Bool,
          (2 : ℝ) ^ (matchCount x₀ r₀ + matchCount x₁ r₁) *
            (Q x₀ r₀ x₁ * qracState r₀ r₁).trace.re =
      ∑ x₀ : Fin n → Bool, ∑ r₀ : Fin n → Bool, ∑ x₁ : Fin n → Bool,
        (Q x₀ r₀ x₁ * (((((4 : ℝ) ^ n)⁻¹ : ℝ) : ℂ) •
          ∑ r₁ : Fin n → Bool,
            ((2 : ℂ) ^ (matchCount x₀ r₀ + matchCount x₁ r₁)) • qracState r₀ r₁)).trace.re := by
    have hinner (x₀ r₀ x₁ : Fin n → Bool) :
        (Q x₀ r₀ x₁ * (((((4 : ℝ) ^ n)⁻¹ : ℝ) : ℂ) •
          ∑ r₁ : Fin n → Bool,
            ((2 : ℂ) ^ (matchCount x₀ r₀ + matchCount x₁ r₁)) • qracState r₀ r₁)).trace.re =
        ((4 : ℝ) ^ n)⁻¹ * ∑ r₁ : Fin n → Bool,
          (2 : ℝ) ^ (matchCount x₀ r₀ + matchCount x₁ r₁) *
            (Q x₀ r₀ x₁ * qracState r₀ r₁).trace.re := by
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      congr 1
      rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
      have hc : (2 : ℂ) ^ (matchCount x₀ r₀ + matchCount x₁ r₁) =
          (((2 : ℝ) ^ (matchCount x₀ r₀ + matchCount x₁ r₁) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hc, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
    simp_rw [hinner, ← Finset.mul_sum]
    congr 1
    calc ∑ r₀ : Fin n → Bool, ∑ r₁ : Fin n → Bool, ∑ x₀ : Fin n → Bool, ∑ x₁ : Fin n → Bool,
            (2 : ℝ) ^ (matchCount x₀ r₀ + matchCount x₁ r₁) *
              (Q x₀ r₀ x₁ * qracState r₀ r₁).trace.re
        = ∑ r₀ : Fin n → Bool, ∑ x₀ : Fin n → Bool, ∑ r₁ : Fin n → Bool, ∑ x₁ : Fin n → Bool,
            (2 : ℝ) ^ (matchCount x₀ r₀ + matchCount x₁ r₁) *
              (Q x₀ r₀ x₁ * qracState r₀ r₁).trace.re :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ x₀ : Fin n → Bool, ∑ r₀ : Fin n → Bool, ∑ r₁ : Fin n → Bool, ∑ x₁ : Fin n → Bool,
            (2 : ℝ) ^ (matchCount x₀ r₀ + matchCount x₁ r₁) *
              (Q x₀ r₀ x₁ * qracState r₀ r₁).trace.re := Finset.sum_comm
      _ = ∑ x₀ : Fin n → Bool, ∑ r₀ : Fin n → Bool, ∑ x₁ : Fin n → Bool, ∑ r₁ : Fin n → Bool,
            (2 : ℝ) ^ (matchCount x₀ r₀ + matchCount x₁ r₁) *
              (Q x₀ r₀ x₁ * qracState r₀ r₁).trace.re :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hreord]
  -- Step 3: Bound each `(x₀, r₀, x₁)` term via `Y(x₀, r₀)`, then sum `x₁`, `r₀`, `x₀`.
  have hY_psd (x₀ r₀ : Fin n → Bool) : (nTensor (fun i ↦ dualY (x₀ i) (r₀ i))).PosSemidef :=
    nTensor_posSemidef fun i ↦ dualY_posSemidef (x₀ i) (r₀ i)
  have hstep1 :
      ∑ x₀ : Fin n → Bool, ∑ r₀ : Fin n → Bool, ∑ x₁ : Fin n → Bool,
        (Q x₀ r₀ x₁ * (((((4 : ℝ) ^ n)⁻¹ : ℝ) : ℂ) •
          ∑ r₁ : Fin n → Bool,
            ((2 : ℂ) ^ (matchCount x₀ r₀ + matchCount x₁ r₁)) • qracState r₀ r₁)).trace.re ≤
      ∑ x₀ : Fin n → Bool, ∑ r₀ : Fin n → Bool,
        (P x₀ * nTensor (fun i ↦ dualY (x₀ i) (r₀ i))).trace.re := by
    refine Finset.sum_le_sum fun x₀ _ ↦ Finset.sum_le_sum fun r₀ _ ↦ ?_
    calc ∑ x₁ : Fin n → Bool,
          (Q x₀ r₀ x₁ * (((((4 : ℝ) ^ n)⁻¹ : ℝ) : ℂ) •
            ∑ r₁ : Fin n → Bool,
              ((2 : ℂ) ^ (matchCount x₀ r₀ + matchCount x₁ r₁)) •
                qracState r₀ r₁)).trace.re
        ≤ ∑ x₁ : Fin n → Bool,
            (Q x₀ r₀ x₁ * nTensor (fun i ↦ dualY (x₀ i) (r₀ i))).trace.re :=
          Finset.sum_le_sum fun x₁ _ ↦
            trace_mul_re_le_right (hQ_psd x₀ r₀ x₁) (htensor_sdp x₀ r₀ x₁)
      _ = ((∑ x₁ : Fin n → Bool, Q x₀ r₀ x₁) *
            nTensor (fun i ↦ dualY (x₀ i) (r₀ i))).trace.re := by
          rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
      _ ≤ (P x₀ * nTensor (fun i ↦ dualY (x₀ i) (r₀ i))).trace.re :=
          trace_mul_re_le_left (hQ_le x₀ r₀) (hY_psd x₀ r₀)
  have hsumY (x₀ : Fin n → Bool) :
      ∑ r₀ : Fin n → Bool, nTensor (fun i ↦ dualY (x₀ i) (r₀ i)) =
        (((61 / 40 : ℝ) ^ n : ℝ) : ℂ) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
    rw [sum_nTensor]
    simp_rw [dualY_sum_r0]
    rw [nTensor_smul, nTensor_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast
    rfl
  have hstep2 :
      ∑ x₀ : Fin n → Bool, ∑ r₀ : Fin n → Bool,
        (P x₀ * nTensor (fun i ↦ dualY (x₀ i) (r₀ i))).trace.re =
      (61 / 40 : ℝ) ^ n * (∑ x₀ : Fin n → Bool, P x₀).trace.re := by
    have hinner (x₀ : Fin n → Bool) :
        ∑ r₀ : Fin n → Bool, (P x₀ * nTensor (fun i ↦ dualY (x₀ i) (r₀ i))).trace.re =
          (61 / 40 : ℝ) ^ n * (P x₀).trace.re := by
      rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum, hsumY x₀, Matrix.mul_smul,
        Matrix.mul_one, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
    simp_rw [hinner, ← Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
  have htrP : (∑ x₀ : Fin n → Bool, P x₀).trace.re ≤ (2 : ℝ) ^ n := by
    have hnn := trace_mul_re_nonneg hP_le Matrix.PosSemidef.one
    rw [Matrix.mul_one, Matrix.trace_sub, Complex.sub_re] at hnn
    have htr1 : (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ).trace.re = (2 : ℝ) ^ n := by
      rw [Matrix.trace_one, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      have h : ((2 ^ n : ℕ) : ℂ) = (((2 : ℝ) ^ n : ℝ) : ℂ) := by push_cast; rfl
      rw [h, Complex.ofReal_re]
    linarith
  calc _ ≤ (61 / 40 : ℝ) ^ n * (∑ x₀ : Fin n → Bool, P x₀).trace.re := hstep2 ▸ hstep1
    _ ≤ (61 / 40 : ℝ) ^ n * (2 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_left htrP (by positivity)
    _ = (61 / 20 : ℝ) ^ n := by
        rw [← mul_pow]
        norm_num

/-- Markov consequence of `twoStage_exp_moment_le`: for `α = false`, the probability that a
two-stage adaptive sub-POVM `(P, Q)` outputs `x₀` accepted by `FuzzyLock_{r₀}` and then `x₁`
accepted by `FuzzyLock_{r₁}` is at most `(19 / 20)^n`. -/
theorem twoStage_win_prob_le {n : ℕ}
    (P : (Fin n → Bool) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (Q : (Fin n → Bool) → (Fin n → Bool) → (Fin n → Bool) →
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hQ_psd : ∀ x₀ r₀ x₁, (Q x₀ r₀ x₁).PosSemidef)
    (hQ_le : ∀ x₀ r₀, (P x₀ - ∑ x₁ : Fin n → Bool, Q x₀ r₀ x₁).PosSemidef)
    (hP_le : (1 - ∑ x₀ : Fin n → Bool, P x₀).PosSemidef) :
    ((4 : ℝ) ^ n)⁻¹ *
      ∑ r₀ : Fin n → Bool, ∑ r₁ : Fin n → Bool, ∑ x₀ : Fin n → Bool, ∑ x₁ : Fin n → Bool,
        (if fuzzyAccept r₀ x₀ ∧ fuzzyAccept r₁ x₁ then
          (Q x₀ r₀ x₁ * qracState r₀ r₁).trace.re else 0) ≤ (19 / 20 : ℝ) ^ n := by
  -- Integer threshold: `61^10 < 19^10 * 2^17`, so on `fuzzyAccept r₀ x₀ ∧ fuzzyAccept r₁ x₁`
  -- we have `(61/20)^n ≤ (19/20)^n * 2^{match(x₀, r₀) + match(x₁, r₁)}`.
  have hmarkov_term (r₀ r₁ x₀ x₁ : Fin n → Bool) :
      (61 / 20 : ℝ) ^ n *
        (if fuzzyAccept r₀ x₀ ∧ fuzzyAccept r₁ x₁ then
          (Q x₀ r₀ x₁ * qracState r₀ r₁).trace.re else 0) ≤
      (19 / 20 : ℝ) ^ n *
        ((2 : ℝ) ^ (matchCount x₀ r₀ + matchCount x₁ r₁) *
          (Q x₀ r₀ x₁ * qracState r₀ r₁).trace.re) := by
    have htr_nn : 0 ≤ (Q x₀ r₀ x₁ * qracState r₀ r₁).trace.re :=
      trace_mul_re_nonneg (hQ_psd x₀ r₀ x₁) (isDensityMatrix_qracState r₀ r₁).posSemidef
    by_cases hacc : fuzzyAccept r₀ x₀ ∧ fuzzyAccept r₁ x₁
    · simp only [hacc.1, hacc.2, and_self, ↓reduceIte]
      have hm0 : 17 * n ≤ 20 * matchCount x₀ r₀ := by
        have h0 := (fuzzyAccept_iff_matchCount r₀ x₀).mp hacc.1
        have h0' : (17 * n : ℝ) ≤ (20 * matchCount x₀ r₀ : ℝ) := by linarith
        exact_mod_cast h0'
      have hm1 : 17 * n ≤ 20 * matchCount x₁ r₁ := by
        have h1 := (fuzzyAccept_iff_matchCount r₁ x₁).mp hacc.2
        have h1' : (17 * n : ℝ) ≤ (20 * matchCount x₁ r₁ : ℝ) := by linarith
        exact_mod_cast h1'
      have hm_sum : 17 * n ≤ (matchCount x₀ r₀ + matchCount x₁ r₁) * 10 := by omega
      have hratio : (61 / 20 : ℝ) ^ n ≤
          (19 / 20 : ℝ) ^ n * (2 : ℝ) ^ (matchCount x₀ r₀ + matchCount x₁ r₁) := by
        have h10 : ((61 / 20 : ℝ) ^ n) ^ 10 ≤
            ((19 / 20 : ℝ) ^ n * (2 : ℝ) ^ (matchCount x₀ r₀ + matchCount x₁ r₁)) ^ 10 := by
          rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
          calc (61 / 20 : ℝ) ^ (n * 10)
              = ((61 / 20 : ℝ) ^ 10) ^ n := by rw [← pow_mul, mul_comm]
            _ ≤ ((19 / 20 : ℝ) ^ 10 * (2 : ℝ) ^ 17) ^ n := by
                gcongr
                norm_num
            _ = (19 / 20 : ℝ) ^ (n * 10) * (2 : ℝ) ^ (17 * n) := by
                rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 10 n]
            _ ≤ (19 / 20 : ℝ) ^ (n * 10) *
                  (2 : ℝ) ^ ((matchCount x₀ r₀ + matchCount x₁ r₁) * 10) :=
                mul_le_mul_of_nonneg_left
                  (pow_le_pow_right₀ (by norm_num) hm_sum) (by positivity)
        exact le_of_pow_le_pow_left₀ (by norm_num : (10 : ℕ) ≠ 0) (by positivity) h10
      nlinarith
    · simp only [hacc, ↓reduceIte, mul_zero]
      positivity
  have hmom := twoStage_exp_moment_le P Q hQ_psd hQ_le hP_le
  have hscaled :
      (61 / 20 : ℝ) ^ n * (((4 : ℝ) ^ n)⁻¹ *
        ∑ r₀ : Fin n → Bool, ∑ r₁ : Fin n → Bool, ∑ x₀ : Fin n → Bool, ∑ x₁ : Fin n → Bool,
          (if fuzzyAccept r₀ x₀ ∧ fuzzyAccept r₁ x₁ then
            (Q x₀ r₀ x₁ * qracState r₀ r₁).trace.re else 0)) ≤
      (19 / 20 : ℝ) ^ n * ((61 / 20 : ℝ) ^ n) := by
    calc _ = ((4 : ℝ) ^ n)⁻¹ *
            ∑ r₀ : Fin n → Bool, ∑ r₁ : Fin n → Bool, ∑ x₀ : Fin n → Bool, ∑ x₁ : Fin n → Bool,
              (61 / 20 : ℝ) ^ n *
                (if fuzzyAccept r₀ x₀ ∧ fuzzyAccept r₁ x₁ then
                  (Q x₀ r₀ x₁ * qracState r₀ r₁).trace.re else 0) := by
            simp_rw [← Finset.mul_sum]
            ring
      _ ≤ ((4 : ℝ) ^ n)⁻¹ *
            ∑ r₀ : Fin n → Bool, ∑ r₁ : Fin n → Bool, ∑ x₀ : Fin n → Bool, ∑ x₁ : Fin n → Bool,
              (19 / 20 : ℝ) ^ n *
                ((2 : ℝ) ^ (matchCount x₀ r₀ + matchCount x₁ r₁) *
                  (Q x₀ r₀ x₁ * qracState r₀ r₁).trace.re) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun r₀ _ ↦ Finset.sum_le_sum fun r₁ _ ↦
                Finset.sum_le_sum fun x₀ _ ↦ Finset.sum_le_sum fun x₁ _ ↦
                  hmarkov_term r₀ r₁ x₀ x₁) (by positivity)
      _ = (19 / 20 : ℝ) ^ n * (((4 : ℝ) ^ n)⁻¹ *
            ∑ r₀ : Fin n → Bool, ∑ r₁ : Fin n → Bool, ∑ x₀ : Fin n → Bool, ∑ x₁ : Fin n → Bool,
              (2 : ℝ) ^ (matchCount x₀ r₀ + matchCount x₁ r₁) *
                (Q x₀ r₀ x₁ * qracState r₀ r₁).trace.re) := by
            simp_rw [← Finset.mul_sum]
            ring
      _ ≤ (19 / 20 : ℝ) ^ n * (61 / 20 : ℝ) ^ n :=
            mul_le_mul_of_nonneg_left hmom (by positivity)
  have hpos : (0 : ℝ) < (61 / 20 : ℝ) ^ n := by positivity
  nlinarith

/-- Symmetric two-stage extraction bound for either oracle order `α ∈ Bool`: if `P x₀` is
independent of `(r₀, r₁)` and `Q x₀ r_α x₁` is independent of `r_{!α}`, then the probability of
simultaneous acceptance by `FuzzyLock_{r_α}` at stage 1 and `FuzzyLock_{r_{!α}}` at stage 2 is at
most `(19 / 20)^n`. -/
theorem twoStage_win_prob_le_alpha {n : ℕ} (α : Bool)
    (P : (Fin n → Bool) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (Q : (Fin n → Bool) → (Fin n → Bool) → (Fin n → Bool) →
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hQ_psd : ∀ x₀ rα x₁, (Q x₀ rα x₁).PosSemidef)
    (hQ_le : ∀ x₀ rα, (P x₀ - ∑ x₁ : Fin n → Bool, Q x₀ rα x₁).PosSemidef)
    (hP_le : (1 - ∑ x₀ : Fin n → Bool, P x₀).PosSemidef) :
    ((4 : ℝ) ^ n)⁻¹ *
      ∑ r₀ : Fin n → Bool, ∑ r₁ : Fin n → Bool, ∑ x₀ : Fin n → Bool, ∑ x₁ : Fin n → Bool,
        (if fuzzyAccept (if α then r₁ else r₀) x₀ ∧ fuzzyAccept (if α then r₀ else r₁) x₁ then
          (Q x₀ (if α then r₁ else r₀) x₁ * qracState r₀ r₁).trace.re else 0) ≤
      (19 / 20 : ℝ) ^ n := by
  cases α
  · simpa using twoStage_win_prob_le P Q hQ_psd hQ_le hP_le
  · -- Conjugate `P` and `Q` by transversal Hadamard `H^{⊗n}`, swapping `r₀` and `r₁`.
    let U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := nTensor (fun _ ↦ hadamardMat)
    have hUH : Uᴴ = U := by
      dsimp only [U]
      rw [nTensor_conjTranspose]
      congr 1; funext _
      exact hadamardMat_isHermitian.eq
    have hUU : U * U = 1 := by
      dsimp only [U]
      rw [nTensor_mul]
      simp_rw [hadamardMat_mul_self]
      exact nTensor_one
    let P' : (Fin n → Bool) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
      fun x₀ ↦ U * P x₀ * Uᴴ
    let Q' : (Fin n → Bool) → (Fin n → Bool) → (Fin n → Bool) →
        Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
      fun x₀ r₁ x₁ ↦ U * Q x₀ r₁ x₁ * Uᴴ
    have hQ'_psd : ∀ x₀ r₁ x₁, (Q' x₀ r₁ x₁).PosSemidef := fun x₀ r₁ x₁ ↦
      (hQ_psd x₀ r₁ x₁).mul_mul_conjTranspose_same U
    have hQ'_le : ∀ x₀ r₁, (P' x₀ - ∑ x₁ : Fin n → Bool, Q' x₀ r₁ x₁).PosSemidef := by
      intro x₀ r₁
      have heq : P' x₀ - ∑ x₁ : Fin n → Bool, Q' x₀ r₁ x₁ =
          U * (P x₀ - ∑ x₁ : Fin n → Bool, Q x₀ r₁ x₁) * Uᴴ := by
        simp only [P', Q', Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sum, Finset.sum_mul]
      rw [heq]
      exact (hQ_le x₀ r₁).mul_mul_conjTranspose_same U
    have hP'_le : (1 - ∑ x₀ : Fin n → Bool, P' x₀).PosSemidef := by
      have heq : (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) - ∑ x₀ : Fin n → Bool, P' x₀ =
          U * (1 - ∑ x₀ : Fin n → Bool, P x₀) * Uᴴ := by
        simp only [P', Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUH, hUU,
          Matrix.mul_sum, Finset.sum_mul]
      rw [heq]
      exact hP_le.mul_mul_conjTranspose_same U
    have htrace (r₀ r₁ x₀ x₁ : Fin n → Bool) :
        (Q x₀ r₁ x₁ * qracState r₀ r₁).trace.re = (Q' x₀ r₁ x₁ * qracState r₁ r₀).trace.re := by
      have hswap : qracState r₀ r₁ = U * qracState r₁ r₀ * Uᴴ := by
        have h := hadamard_nTensor_conj_qracState r₁ r₀
        dsimp only [U]
        exact h.symm
      rw [hswap]
      dsimp only [Q']
      congr 1
      calc (Q x₀ r₁ x₁ * (U * qracState r₁ r₀ * Uᴴ)).trace
          = ((Q x₀ r₁ x₁ * U * qracState r₁ r₀) * Uᴴ).trace := by
              simp only [Matrix.mul_assoc]
        _ = (Uᴴ * (Q x₀ r₁ x₁ * U * qracState r₁ r₀)).trace := Matrix.trace_mul_comm _ _
        _ = (U * Q x₀ r₁ x₁ * Uᴴ * qracState r₁ r₀).trace := by
              simp only [hUH, Matrix.mul_assoc]
    simp only [↓reduceIte]
    have hcomm :
        ∑ r₀ : Fin n → Bool, ∑ r₁ : Fin n → Bool, ∑ x₀ : Fin n → Bool, ∑ x₁ : Fin n → Bool,
          (if fuzzyAccept r₁ x₀ ∧ fuzzyAccept r₀ x₁ then
            (Q x₀ r₁ x₁ * qracState r₀ r₁).trace.re else 0) =
        ∑ r₁ : Fin n → Bool, ∑ r₀ : Fin n → Bool, ∑ x₀ : Fin n → Bool, ∑ x₁ : Fin n → Bool,
          (if fuzzyAccept r₁ x₀ ∧ fuzzyAccept r₀ x₁ then
            (Q' x₀ r₁ x₁ * qracState r₁ r₀).trace.re else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₀ _ ↦
        Finset.sum_congr rfl fun x₀ _ ↦ Finset.sum_congr rfl fun x₁ _ ↦ ?_
      rw [htrace r₀ r₁ x₀ x₁]
    rw [hcomm]
    exact twoStage_win_prob_le P' Q' hQ'_psd hQ'_le hP'_le

end Papers.arxiv_2501_04168
