
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daipeng Xiao, Weijian Liu, Jun Liu, Yuntao
   Wu, Qinglei Du, Xiaoqiang Hua, "Bayesian Rao test for distributed target detection in
   interference and noise with limited training data", arXiv:2504.13235,
   https://arxiv.org/abs/2504.13235v1, DOI: https://doi.org/10.1007/s11432-024-4422-3. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_13235.BayesianRao

import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Benchmark Detectors and Bayesian Wald Test Equivalence to `B-2S-GLRT-I`

Formalization of Section 4 benchmark detectors (`GLRT-I`, `2S-GLRT-I`, `B-GLRT-I`,
`B-2S-GLRT-I`, `SNR`, `INR`, Eqs. (34)–(39)) and the Appendix theorem proving that the
Bayesian Wald test for distributed target detection in subspace interference and Gaussian noise
is equivalent to the two-step Bayesian GLRT (`B-2S-GLRT-I`), Eqs. (40)–(52) of
`arXiv:2504.13235v1`.

## Main declarations

* `Papers.arxiv_2504_13235.glrtI`, `Papers.arxiv_2504_13235.twoStepGlrtI`,
  `Papers.arxiv_2504_13235.bGlrtI`, `Papers.arxiv_2504_13235.bTwoStepGlrtI`,
  `Papers.arxiv_2504_13235.snrValue`, `Papers.arxiv_2504_13235.inrValue`: Section 4
  benchmark detectors and signal/interference-to-noise ratio definitions.
* `Papers.arxiv_2504_13235.jointCoordMLE`, `Papers.arxiv_2504_13235.signalCoordMLE`,
  `Papers.arxiv_2504_13235.jointCoordMLE_firstBlock_eq`: joint coordinate MLE under $H_1$ and
  block-partitioned formula for $\hat{\mathbf{A}}(\mathbf{R})$.
* `Papers.arxiv_2504_13235.condWaldGivenR`, `Papers.arxiv_2504_13235.condWaldGivenR_eq_trace`,
  `Papers.arxiv_2504_13235.condWaldGivenR_eq_condRaoGivenR`,
  `Papers.arxiv_2504_13235.condWaldGivenR_eq_trace_delta_lambda`: equivalence between the
  conditional Wald and conditional Rao tests for known covariance $\mathbf{R}$.
* `Papers.arxiv_2504_13235.det_marginal_h1_eq`, `Papers.arxiv_2504_13235.jointCoordMap`,
  `Papers.arxiv_2504_13235.jointCoordMap_optimality`, `Papers.arxiv_2504_13235.covMapH1GivenC`,
  `Papers.arxiv_2504_13235.covMapH1`, `Papers.arxiv_2504_13235.covMapH1_posDef`,
  `Papers.arxiv_2504_13235.covMapH1_inv_eq`,
  `Papers.arxiv_2504_13235.covMapH1_inv_mul_signal`,
  `Papers.arxiv_2504_13235.covMapH1_inv_mul_interference`: $H_1$ MAP estimators and
  Sherman–Morrison–Woodbury inverse $\hat{\mathbf{R}}_1^{-1}$.
* `Papers.arxiv_2504_13235.bayesianWaldTest`,
  `Papers.arxiv_2504_13235.bayesianWaldTest_eq_smul_bTwoStepGlrtI`,
  `Papers.arxiv_2504_13235.bTwoStepGlrtI_im_eq_zero_and_re_nonneg`: theorem proving
  $t_{\text{B-Wald-I}} = (\eta + N + L + K) \, t_{\text{B-2S-GLRT-I}}$, showing threshold
  equivalence of the Bayesian Wald test and `B-2S-GLRT-I`.

## Source correspondence

* `SCIS.tex`:
  - Eqs. (34)–(39) (lines 716–735): `glrtI`, `twoStepGlrtI`, `bGlrtI`, `bTwoStepGlrtI`,
    `snrValue`, `inrValue`, `toeplitzScaleMat`.
  - Eqs. (40)–(45) (lines 837–861): `jointCoordMLE`, `signalCoordMLE`,
    `jointCoordMLE_firstBlock_eq`, `condWaldGivenR`, `condWaldGivenR_eq_trace`,
    `condWaldGivenR_eq_condRaoGivenR`, `condWaldGivenR_eq_trace_delta_lambda`.
  - Eqs. (46)–(52) and conclusion (lines 863–892): `det_marginal_h1_eq`, `jointCoordMap`,
    `jointCoordMap_optimality`, `covMapH1GivenC`, `covMapH1`, `covMapH1_posDef`,
    `covMapH1_inv_eq`, `covMapH1_inv_mul_signal`, `covMapH1_inv_mul_interference`,
    `bayesianWaldTest`, `bayesianWaldTest_eq_smul_bTwoStepGlrtI`.

## Formalization Notes

* Equation (19) (`SCIS.tex:569`, referenced in Eq. (45), `SCIS.tex:860`, and line 891) omits
  $\mathbf{\Upsilon}^H$ between $(\mathbf{\Upsilon}^H \mathbf{R}^{-1}\mathbf{\Upsilon})^{-1}$
  and $\mathbf{R}^{-1}\mathbf{Z}$; the equivalence proof here uses the corrected `deltaMat`.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder Kronecker

namespace Papers.arxiv_2504_13235

section Helpers

private lemma injective_posDefInvSqrt_mul' {N m : ℕ} {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.PosDef)
    {X : Matrix (Fin N) (Fin m) ℂ} (hX : Function.Injective X.mulVec) :
    Function.Injective (posDefInvSqrt R * X).mulVec := by
  intro u v huv
  have h1 := congrArg (posDefSqrt R *ᵥ ·) huv
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
    posDefSqrt_mul_posDefInvSqrt hR, Matrix.one_mul] at h1
  exact hX h1

private lemma injective_posDefInvSqrt_fromCols' {N p q : ℕ} {R : Matrix (Fin N) (Fin N) ℂ}
    (hR : R.PosDef) {Φ : Matrix (Fin N) (Fin p) ℂ} {Υ : Matrix (Fin N) (Fin q) ℂ}
    (hB : Function.Injective (Matrix.fromCols Φ Υ).mulVec) :
    Function.Injective (Matrix.fromCols (posDefInvSqrt R * Φ) (posDefInvSqrt R * Υ)).mulVec := by
  intro u v huv
  have h1 := congrArg (posDefSqrt R *ᵥ ·) huv
  have heq : posDefSqrt R *
      Matrix.fromCols (posDefInvSqrt R * Φ) (posDefInvSqrt R * Υ) = Matrix.fromCols Φ Υ := by
    rw [Matrix.mul_fromCols, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      posDefSqrt_mul_posDefInvSqrt hR, Matrix.one_mul, Matrix.one_mul]
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, heq] at h1
  exact hB h1

private lemma injective_right_fromCols' {N p q : ℕ} {Φ : Matrix (Fin N) (Fin p) ℂ}
    {Υ : Matrix (Fin N) (Fin q) ℂ} (hB : Function.Injective (Matrix.fromCols Φ Υ).mulVec) :
    Function.Injective Υ.mulVec := by
  intro u v huv
  have h1 : (Matrix.fromCols Φ Υ).mulVec (Sum.elim 0 u) =
      (Matrix.fromCols Φ Υ).mulVec (Sum.elim 0 v) := by
    rw [Matrix.fromCols_mulVec_sumElim, Matrix.fromCols_mulVec_sumElim, huv]
  exact funext fun j ↦ congrFun (hB h1) (.inr j)

private lemma matrix_inv_smul' {n : ℕ} (c : ℂ) (hc : c ≠ 0) (A : Matrix (Fin n) (Fin n) ℂ) :
    (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  by_cases hA : IsUnit A.det
  · apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
      Matrix.mul_nonsing_inv _ hA]
  · by_cases hn : n = 0
    · subst hn; ext i; exact Fin.elim0 i
    · have hcA : ¬ IsUnit (c • A).det := by
        simp only [Matrix.det_smul, Fintype.card_fin, isUnit_iff_ne_zero,
          mul_eq_zero, pow_eq_zero_iff', hc, false_and, false_or, ne_eq, not_not] at hA ⊢
        exact hA
      rw [Matrix.nonsing_inv_apply_not_isUnit _ hcA, Matrix.nonsing_inv_apply_not_isUnit _ hA,
        smul_zero]

private lemma posDefInvSqrt_fromCols {N p q : ℕ} (M : Matrix (Fin N) (Fin N) ℂ)
    (Φ : Matrix (Fin N) (Fin p) ℂ) (Υ : Matrix (Fin N) (Fin q) ℂ) :
    posDefInvSqrt M * Matrix.fromCols Φ Υ =
      Matrix.fromCols (posDefInvSqrt M * Φ) (posDefInvSqrt M * Υ) :=
  Matrix.mul_fromCols _ _ _

end Helpers

/-! ### 1. Section 4 benchmark detectors, SNR, INR, and prior covariance model -/

section BenchmarkDetectors

/-- Ordinary generalized likelihood ratio test for interference rejection (`GLRT-I`)
(Eq. (34)), where $\tilde{\mathbf{X}} = \mathbf{S}^{-1/2}\mathbf{X}$:
$$t_{\text{GLRT-I}} = \frac{\det(\mathbf{I}_K + \tilde{\mathbf{Z}}^H
\mathbf{P}_{\tilde{\mathbf{\Upsilon}}}^{\bot}\tilde{\mathbf{Z}})}{\det(\mathbf{I}_K +
\tilde{\mathbf{Z}}^H \mathbf{P}_{\tilde{\mathbf{B}}}^{\bot}\tilde{\mathbf{Z}})}.$$ -/
noncomputable def glrtI {N K p q : ℕ} (S : Matrix (Fin N) (Fin N) ℂ)
    (Φ : Matrix (Fin N) (Fin p) ℂ) (Υ : Matrix (Fin N) (Fin q) ℂ)
    (Z : Matrix (Fin N) (Fin K) ℂ) : ℂ :=
  let Φtilde := posDefInvSqrt S * Φ
  let Υtilde := posDefInvSqrt S * Υ
  let Ztilde := posDefInvSqrt S * Z
  let Q := orthoProjPerp Υtilde
  let QB := orthoProjPerp (Matrix.fromCols Φtilde Υtilde)
  (1 + Ztildeᴴ * Q * Ztilde).det / (1 + Ztildeᴴ * QB * Ztilde).det

/-- Ordinary two-step GLRT for interference rejection (`2S-GLRT-I`) (Eq. (35)):
$$t_{\text{2S-GLRT-I}} = \mathrm{tr}\!\left[\tilde{\mathbf{Z}}^H
\mathbf{P}_{\tilde{\mathbf{\Upsilon}}}^{\bot}\tilde{\mathbf{\Phi}}
(\tilde{\mathbf{\Phi}}^H \mathbf{P}_{\tilde{\mathbf{\Upsilon}}}^{\bot}
\tilde{\mathbf{\Phi}})^{-1}\tilde{\mathbf{\Phi}}^H
\mathbf{P}_{\tilde{\mathbf{\Upsilon}}}^{\bot}\tilde{\mathbf{Z}}\right].$$ -/
noncomputable def twoStepGlrtI {N K p q : ℕ} (S : Matrix (Fin N) (Fin N) ℂ)
    (Φ : Matrix (Fin N) (Fin p) ℂ) (Υ : Matrix (Fin N) (Fin q) ℂ)
    (Z : Matrix (Fin N) (Fin K) ℂ) : ℂ :=
  condRaoGivenR S Φ Υ Z

/-- Bayesian GLRT for interference rejection (`B-GLRT-I`) (Eq. (36)), where
$\breve{\mathbf{X}} = (\mathbf{S} + \eta\mathbf{\Sigma})^{-1/2}\mathbf{X}$:
$$t_{\text{B-GLRT-I}} = \frac{\det(\mathbf{I}_K + \breve{\mathbf{Z}}^H
\mathbf{P}_{\breve{\mathbf{\Upsilon}}}^{\bot}\breve{\mathbf{Z}})}{\det(\mathbf{I}_K +
\breve{\mathbf{Z}}^H \mathbf{P}_{\breve{\mathbf{B}}}^{\bot}\breve{\mathbf{Z}})}.$$ -/
noncomputable def bGlrtI {N K p q : ℕ} (S scaleMat : Matrix (Fin N) (Fin N) ℂ) (η : ℝ)
    (Φ : Matrix (Fin N) (Fin p) ℂ) (Υ : Matrix (Fin N) (Fin q) ℂ)
    (Z : Matrix (Fin N) (Fin K) ℂ) : ℂ :=
  let M := priorScaleMat S scaleMat η
  let Φbreve := posDefInvSqrt M * Φ
  let Υbreve := posDefInvSqrt M * Υ
  let Zbreve := posDefInvSqrt M * Z
  let Q := orthoProjPerp Υbreve
  let QB := orthoProjPerp (Matrix.fromCols Φbreve Υbreve)
  (1 + Zbreveᴴ * Q * Zbreve).det / (1 + Zbreveᴴ * QB * Zbreve).det

/-- Bayesian two-step GLRT for interference rejection (`B-2S-GLRT-I`) (Eq. (37)):
$$t_{\text{B-2S-GLRT-I}} = \mathrm{tr}\!\left[\breve{\mathbf{Z}}^H
\mathbf{P}_{\breve{\mathbf{\Upsilon}}}^{\bot}\breve{\mathbf{\Phi}}
(\breve{\mathbf{\Phi}}^H \mathbf{P}_{\breve{\mathbf{\Upsilon}}}^{\bot}
\breve{\mathbf{\Phi}})^{-1}\breve{\mathbf{\Phi}}^H
\mathbf{P}_{\breve{\mathbf{\Upsilon}}}^{\bot}\breve{\mathbf{Z}}\right].$$ -/
noncomputable def bTwoStepGlrtI {N K p q : ℕ} (S scaleMat : Matrix (Fin N) (Fin N) ℂ) (η : ℝ)
    (Φ : Matrix (Fin N) (Fin p) ℂ) (Υ : Matrix (Fin N) (Fin q) ℂ)
    (Z : Matrix (Fin N) (Fin K) ℂ) : ℂ :=
  condRaoGivenR (priorScaleMat S scaleMat η) Φ Υ Z

/-- Definitional unfolding of `bTwoStepGlrtI`. -/
theorem bTwoStepGlrtI_def {N K p q : ℕ} (S scaleMat : Matrix (Fin N) (Fin N) ℂ) (η : ℝ)
    (Φ : Matrix (Fin N) (Fin p) ℂ) (Υ : Matrix (Fin N) (Fin q) ℂ)
    (Z : Matrix (Fin N) (Fin K) ℂ) :
    bTwoStepGlrtI S scaleMat η Φ Υ Z = condRaoGivenR (priorScaleMat S scaleMat η) Φ Υ Z := rfl

/-- Signal-to-noise ratio (SNR) defined in Section 4 (Eq. (38)):
$$\text{SNR} = \mathrm{tr}(\mathbf{A}^H \mathbf{\Phi}^H \mathbf{\Sigma}^{-1}
\mathbf{\Phi}\mathbf{A}).$$ -/
noncomputable def snrValue {N K p : ℕ} (scaleMat : Matrix (Fin N) (Fin N) ℂ)
    (Φ : Matrix (Fin N) (Fin p) ℂ) (A : Matrix (Fin p) (Fin K) ℂ) : ℂ :=
  (Aᴴ * Φᴴ * scaleMat⁻¹ * Φ * A).trace

/-- Interference-to-noise ratio (INR) defined in Section 4 (Eq. (39)):
$$\text{INR} = \mathrm{tr}(\mathbf{W}^H \mathbf{\Upsilon}^H \mathbf{\Sigma}^{-1}
\mathbf{\Upsilon}\mathbf{W}).$$ -/
noncomputable def inrValue {N K q : ℕ} (scaleMat : Matrix (Fin N) (Fin N) ℂ)
    (Υ : Matrix (Fin N) (Fin q) ℂ) (W : Matrix (Fin q) (Fin K) ℂ) : ℂ :=
  (Wᴴ * Υᴴ * scaleMat⁻¹ * Υ * W).trace

/-- Exponentially correlated Toeplitz prior covariance matrix $\mathbf{\Sigma}(i, j) =
\sigma^2 \rho^{|i - j|}$ used in Section 4 simulations (line 735). -/
noncomputable def toeplitzScaleMat (N : ℕ) (σsq ρ : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦ (((σsq * ρ ^ Int.natAbs ((i : ℤ) - (j : ℤ))) : ℝ) : ℂ)

/-- Real nonnegativity of `twoStepGlrtI` when the sample covariance $\mathbf{S}$ is positive
definite. -/
theorem twoStepGlrtI_im_eq_zero_and_re_nonneg {N K p q : ℕ} {S : Matrix (Fin N) (Fin N) ℂ}
    (hS : S.PosDef) {Φ : Matrix (Fin N) (Fin p) ℂ} {Υ : Matrix (Fin N) (Fin q) ℂ}
    (hB : Function.Injective (Matrix.fromCols Φ Υ).mulVec) (Z : Matrix (Fin N) (Fin K) ℂ) :
    (twoStepGlrtI S Φ Υ Z).im = 0 ∧ 0 ≤ (twoStepGlrtI S Φ Υ Z).re := by
  let Φtilde := posDefInvSqrt S * Φ
  let Υtilde := posDefInvSqrt S * Υ
  let Ztilde := posDefInvSqrt S * Z
  have hBtilde := injective_posDefInvSqrt_fromCols' hS hB
  have hG : (Φtildeᴴ * orthoProjPerp Υtilde * Φtilde).PosDef :=
    (orthoProjPerp_fromCols_eq_sub hBtilde).1
  set U := Φtildeᴴ * orthoProjPerp Υtilde * Ztilde
  have hUH : Uᴴ = Ztildeᴴ * orthoProjPerp Υtilde * Φtilde := by
    calc (Φtildeᴴ * orthoProjPerp Υtilde * Ztilde)ᴴ
        = Ztildeᴴ * (Φtildeᴴ * orthoProjPerp Υtilde)ᴴ := Matrix.conjTranspose_mul _ _
      _ = Ztildeᴴ * ((orthoProjPerp Υtilde)ᴴ * Φtildeᴴᴴ) := by
          congr 1; exact Matrix.conjTranspose_mul _ _
      _ = Ztildeᴴ * orthoProjPerp Υtilde * Φtilde := by
          rw [(isHermitian_orthoProjPerp Υtilde).eq, Matrix.conjTranspose_conjTranspose,
            Matrix.mul_assoc]
  have heq : twoStepGlrtI S Φ Υ Z =
      (Uᴴ * (Φtildeᴴ * orthoProjPerp Υtilde * Φtilde)⁻¹ * U).trace := by
    dsimp only [twoStepGlrtI]
    rw [condRaoGivenR_def, hUH]
    dsimp only [U, Φtilde, Υtilde, Ztilde]
    simp only [Matrix.mul_assoc]
  have htr : 0 ≤ (twoStepGlrtI S Φ Υ Z) := by
    rw [heq]
    exact (hG.inv.posSemidef.conjTranspose_mul_mul_same U).trace_nonneg
  rw [RCLike.nonneg_iff] at htr
  exact ⟨htr.2, htr.1⟩

/-- Real nonnegativity of `bTwoStepGlrtI` whenever $\mathbf{S} \succeq 0$,
$\mathbf{\Sigma} \succ 0$, $\eta > 0$, and $[\mathbf{\Phi}, \mathbf{\Upsilon}]$ has full column
rank. -/
theorem bTwoStepGlrtI_im_eq_zero_and_re_nonneg {N K p q : ℕ}
    {S scaleMat : Matrix (Fin N) (Fin N) ℂ} (hS : S.PosSemidef) (hScale : scaleMat.PosDef)
    {η : ℝ} (hη : 0 < η) {Φ : Matrix (Fin N) (Fin p) ℂ} {Υ : Matrix (Fin N) (Fin q) ℂ}
    (hB : Function.Injective (Matrix.fromCols Φ Υ).mulVec) (Z : Matrix (Fin N) (Fin K) ℂ) :
    (bTwoStepGlrtI S scaleMat η Φ Υ Z).im = 0 ∧ 0 ≤ (bTwoStepGlrtI S scaleMat η Φ Υ Z).re :=
  twoStepGlrtI_im_eq_zero_and_re_nonneg (priorScaleMat_posDef hS hScale hη) hB Z

/-- Positivity of the numerator and denominator matrices inside `bGlrtI`
($\mathbf{I}_K + \breve{\mathbf{Z}}^H \mathbf{P}_{\breve{\mathbf{B}}}^{\bot}
\breve{\mathbf{Z}} \succ 0$ and
$\mathbf{I}_K + \breve{\mathbf{Z}}^H \mathbf{P}_{\breve{\mathbf{\Upsilon}}}^{\bot}
\breve{\mathbf{Z}} \succ 0$). -/
theorem bGlrtI_num_denom_posDef {N K p q : ℕ} {S scaleMat : Matrix (Fin N) (Fin N) ℂ}
    (hS : S.PosSemidef) (hScale : scaleMat.PosDef) {η : ℝ} (hη : 0 < η)
    {Φ : Matrix (Fin N) (Fin p) ℂ} {Υ : Matrix (Fin N) (Fin q) ℂ}
    (hB : Function.Injective (Matrix.fromCols Φ Υ).mulVec) (Z : Matrix (Fin N) (Fin K) ℂ) :
    (1 + (posDefInvSqrt (priorScaleMat S scaleMat η) * Z)ᴴ *
      orthoProjPerp (Matrix.fromCols (posDefInvSqrt (priorScaleMat S scaleMat η) * Φ)
        (posDefInvSqrt (priorScaleMat S scaleMat η) * Υ)) *
      (posDefInvSqrt (priorScaleMat S scaleMat η) * Z)).PosDef ∧
    (1 + (posDefInvSqrt (priorScaleMat S scaleMat η) * Z)ᴴ *
      orthoProjPerp (posDefInvSqrt (priorScaleMat S scaleMat η) * Υ) *
      (posDefInvSqrt (priorScaleMat S scaleMat η) * Z)).PosDef := by
  have hM := priorScaleMat_posDef hS hScale hη
  have hBbreve := injective_posDefInvSqrt_fromCols' hM hB
  have hΥbreve := injective_right_fromCols' hBbreve
  constructor
  · exact Matrix.PosDef.one.add_posSemidef
      ((posSemidef_orthoProjPerp hBbreve).conjTranspose_mul_mul_same _)
  · exact Matrix.PosDef.one.add_posSemidef
      ((posSemidef_orthoProjPerp hΥbreve).conjTranspose_mul_mul_same _)

/-- Real lower bound $t_{\text{B-GLRT-I}} \ge 1$ (`im = 0` and `1 ≤ re`) whenever
$\mathbf{S} \succeq 0$, $\mathbf{\Sigma} \succ 0$, $\eta > 0$, and
$[\mathbf{\Phi}, \mathbf{\Upsilon}]$ has full column rank. -/
theorem bGlrtI_im_eq_zero_and_re_ge_one {N K p q : ℕ} {S scaleMat : Matrix (Fin N) (Fin N) ℂ}
    (hS : S.PosSemidef) (hScale : scaleMat.PosDef) {η : ℝ} (hη : 0 < η)
    {Φ : Matrix (Fin N) (Fin p) ℂ} {Υ : Matrix (Fin N) (Fin q) ℂ}
    (hB : Function.Injective (Matrix.fromCols Φ Υ).mulVec) (Z : Matrix (Fin N) (Fin K) ℂ) :
    (bGlrtI S scaleMat η Φ Υ Z).im = 0 ∧ 1 ≤ (bGlrtI S scaleMat η Φ Υ Z).re := by
  have hM := priorScaleMat_posDef hS hScale hη
  have hBbreve := injective_posDefInvSqrt_fromCols' hM hB
  let M := priorScaleMat S scaleMat η
  let Φbreve := posDefInvSqrt M * Φ
  let Υbreve := posDefInvSqrt M * Υ
  let Zbreve := posDefInvSqrt M * Z
  let Q := orthoProjPerp Υbreve
  let PΦ := orthoProj (Q * Φbreve)
  let QB := orthoProjPerp (Matrix.fromCols Φbreve Υbreve)
  let Aden := 1 + Zbreveᴴ * QB * Zbreve
  let Anum := 1 + Zbreveᴴ * Q * Zbreve
  have hAden_pos : Aden.PosDef := by
    dsimp only [Aden, QB, Φbreve, Υbreve, Zbreve, M]
    exact (bGlrtI_num_denom_posDef hS hScale hη hB Z).1
  have hAnum_pos : Anum.PosDef := by
    dsimp only [Anum, Q, Υbreve, Zbreve, M]
    exact (bGlrtI_num_denom_posDef hS hScale hη hB Z).2
  have hproj_sub : Q = QB + PΦ := by
    dsimp only [Q, QB, PΦ, Φbreve, Υbreve, M]
    exact (eq_sub_iff_add_eq.mp (orthoProjPerp_fromCols_eq_sub hBbreve).2).symm
  have hsplit : Anum = Aden + Zbreveᴴ * PΦ * Zbreve := by
    dsimp only [Anum, Aden]
    rw [hproj_sub, Matrix.mul_add, Matrix.add_mul, add_assoc]
  have hE_psd : (Zbreveᴴ * PΦ * Zbreve).PosSemidef :=
    (posSemidef_orthoProj _).conjTranspose_mul_mul_same Zbreve
  have hdet_le : Aden.det ≤ Anum.det := by
    rw [hsplit]
    exact hAden_pos.posSemidef.det_le_det_add hE_psd
  have hden_pos : (0 : ℂ) < Aden.det := hAden_pos.det_pos
  have hnum_pos : (0 : ℂ) < Anum.det := hAnum_pos.det_pos
  rw [Complex.le_def] at hdet_le
  rw [RCLike.pos_iff] at hden_pos hnum_pos
  change (Anum.det / Aden.det).im = 0 ∧ 1 ≤ (Anum.det / Aden.det).re
  have hden_eq : Aden.det = (Aden.det.re : ℂ) := Complex.ext rfl (by simpa using hden_pos.2)
  have hnum_eq : Anum.det = (Anum.det.re : ℂ) := Complex.ext rfl (by simpa using hnum_pos.2)
  rw [hden_eq, hnum_eq, ← Complex.ofReal_div]
  refine ⟨Complex.ofReal_im _, ?_⟩
  have hden_re : 0 < Aden.det.re := hden_pos.1
  rw [Complex.ofReal_re, one_le_div hden_re]
  exact hdet_le.1

end BenchmarkDetectors

/-! ### 2. Conditional Wald test under $H_1$ and equivalence to conditional Rao -/

section ConditionalWald

/-- Joint MLE of the concatenated coordinate matrix $\mathbf{C} = [\mathbf{A}^T,
\mathbf{W}^T]^T$ for given covariance $\mathbf{R}$ (Eq. (41)):
$$\hat{\mathbf{C}}(\mathbf{R}) = (\mathbf{B}^H \mathbf{R}^{-1}\mathbf{B})^{-1}
\mathbf{B}^H \mathbf{R}^{-1}\mathbf{Z},$$
where $\mathbf{B} = [\mathbf{\Phi}, \mathbf{\Upsilon}]$. -/
noncomputable def jointCoordMLE {N K p q : ℕ} (R : Matrix (Fin N) (Fin N) ℂ)
    (Φ : Matrix (Fin N) (Fin p) ℂ) (Υ : Matrix (Fin N) (Fin q) ℂ)
    (Z : Matrix (Fin N) (Fin K) ℂ) : Matrix (Fin p ⊕ Fin q) (Fin K) ℂ :=
  let B := Matrix.fromCols Φ Υ
  (Bᴴ * R⁻¹ * B)⁻¹ * Bᴴ * R⁻¹ * Z

/-- Signal coordinate MLE $\hat{\mathbf{A}}(\mathbf{R})$ (Eq. (42)):
$$\hat{\mathbf{A}}(\mathbf{R}) = (\bar{\mathbf{\Phi}}^H \mathbf{P}_{\bar{\mathbf{\Upsilon}}}^{\bot}
\bar{\mathbf{\Phi}})^{-1}\bar{\mathbf{\Phi}}^H
\mathbf{P}_{\bar{\mathbf{\Upsilon}}}^{\bot}\bar{\mathbf{Z}}.$$ -/
noncomputable def signalCoordMLE {N K p q : ℕ} (R : Matrix (Fin N) (Fin N) ℂ)
    (Φ : Matrix (Fin N) (Fin p) ℂ) (Υ : Matrix (Fin N) (Fin q) ℂ)
    (Z : Matrix (Fin N) (Fin K) ℂ) : Matrix (Fin p) (Fin K) ℂ :=
  let Φbar := posDefInvSqrt R * Φ
  let Υbar := posDefInvSqrt R * Υ
  let Zbar := posDefInvSqrt R * Z
  (Φbarᴴ * orthoProjPerp Υbar * Φbar)⁻¹ * Φbarᴴ * orthoProjPerp Υbar * Zbar

/-- Block-matrix extraction theorem (Eqs. (41)–(42)): the first $p$ rows of
$\hat{\mathbf{C}}(\mathbf{R}) = (\mathbf{B}^H \mathbf{R}^{-1}\mathbf{B})^{-1}\mathbf{B}^H
\mathbf{R}^{-1}\mathbf{Z}$ equal
$\hat{\mathbf{A}}(\mathbf{R}) = (\bar{\mathbf{\Phi}}^H \mathbf{P}_{\bar{\mathbf{\Upsilon}}}^{\bot}
\bar{\mathbf{\Phi}})^{-1}\bar{\mathbf{\Phi}}^H
\mathbf{P}_{\bar{\mathbf{\Upsilon}}}^{\bot}\bar{\mathbf{Z}}$. -/
theorem jointCoordMLE_firstBlock_eq {N K p q : ℕ} {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.PosDef)
    {Φ : Matrix (Fin N) (Fin p) ℂ} {Υ : Matrix (Fin N) (Fin q) ℂ}
    (hB : Function.Injective (Matrix.fromCols Φ Υ).mulVec) (Z : Matrix (Fin N) (Fin K) ℂ) :
    (fun i j ↦ jointCoordMLE R Φ Υ Z (.inl i) j) = signalCoordMLE R Φ Υ Z := by
  let Φbar := posDefInvSqrt R * Φ
  let Υbar := posDefInvSqrt R * Υ
  let Zbar := posDefInvSqrt R * Z
  let Bbar := Matrix.fromCols Φbar Υbar
  have hBbar := injective_posDefInvSqrt_fromCols' hR hB
  have hΥbar := injective_right_fromCols' hBbar
  have hBbar_eq : posDefInvSqrt R * Matrix.fromCols Φ Υ = Bbar := posDefInvSqrt_fromCols R Φ Υ
  have hBB : (Matrix.fromCols Φ Υ)ᴴ * R⁻¹ * Matrix.fromCols Φ Υ = Bbarᴴ * Bbar := by
    calc (Matrix.fromCols Φ Υ)ᴴ * R⁻¹ * Matrix.fromCols Φ Υ
        = (Matrix.fromCols Φ Υ)ᴴ * ((posDefInvSqrt R)ᴴ * posDefInvSqrt R) *
            Matrix.fromCols Φ Υ := by
          rw [(isHermitian_posDefInvSqrt hR).eq, posDefInvSqrt_mul_self hR]
      _ = (posDefInvSqrt R * Matrix.fromCols Φ Υ)ᴴ * (posDefInvSqrt R * Matrix.fromCols Φ Υ) := by
          rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = Bbarᴴ * Bbar := by rw [hBbar_eq]
  have hBZ : (Matrix.fromCols Φ Υ)ᴴ * R⁻¹ * Z = Bbarᴴ * Zbar := by
    calc (Matrix.fromCols Φ Υ)ᴴ * R⁻¹ * Z
        = (Matrix.fromCols Φ Υ)ᴴ * ((posDefInvSqrt R)ᴴ * posDefInvSqrt R) * Z := by
          rw [(isHermitian_posDefInvSqrt hR).eq, posDefInvSqrt_mul_self hR]
      _ = (posDefInvSqrt R * Matrix.fromCols Φ Υ)ᴴ * (posDefInvSqrt R * Z) := by
          rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = Bbarᴴ * Zbar := by rw [hBbar_eq]
  have hChat : jointCoordMLE R Φ Υ Z = (Bbarᴴ * Bbar)⁻¹ * (Bbarᴴ * Zbar) := by
    dsimp only [jointCoordMLE]
    calc ((Matrix.fromCols Φ Υ)ᴴ * R⁻¹ * Matrix.fromCols Φ Υ)⁻¹ *
            (Matrix.fromCols Φ Υ)ᴴ * R⁻¹ * Z
        = ((Matrix.fromCols Φ Υ)ᴴ * R⁻¹ * Matrix.fromCols Φ Υ)⁻¹ *
            ((Matrix.fromCols Φ Υ)ᴴ * R⁻¹ * Z) := by
          simp only [Matrix.mul_assoc]
      _ = (Bbarᴴ * Bbar)⁻¹ * (Bbarᴴ * Zbar) := by rw [hBB, hBZ]
  let G11 : Matrix (Fin p) (Fin p) ℂ := Φbarᴴ * Φbar
  let G12 : Matrix (Fin p) (Fin q) ℂ := Φbarᴴ * Υbar
  let G21 : Matrix (Fin q) (Fin p) ℂ := Υbarᴴ * Φbar
  let G22 : Matrix (Fin q) (Fin q) ℂ := Υbarᴴ * Υbar
  have hG_block : Bbarᴴ * Bbar = Matrix.fromBlocks G11 G12 G21 G22 := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j => simp [Bbar, G11, Matrix.mul_apply]
      | inr j => simp [Bbar, G12, Matrix.mul_apply]
    | inr i =>
      cases j with
      | inl j => simp [Bbar, G21, Matrix.mul_apply]
      | inr j => simp [Bbar, G22, Matrix.mul_apply]
  have hG22_pos : G22.PosDef := Matrix.PosDef.conjTranspose_mul_self _ hΥbar
  have hSchur_eq : G11 - G12 * G22⁻¹ * G21 = Φbarᴴ * orthoProjPerp Υbar * Φbar := by
    dsimp only [G11, G12, G21, G22]
    rw [orthoProjPerp_def, orthoProj_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  have hSchur_pos : (G11 - G12 * G22⁻¹ * G21).PosDef := by
    rw [hSchur_eq]
    exact (orthoProjPerp_fromCols_eq_sub hBbar).1
  let _ : Invertible G22 := hG22_pos.isUnit.invertible
  let _ : Invertible (G11 - G12 * ⅟G22 * G21) := by
    simpa [invOf_eq_nonsing_inv] using hSchur_pos.isUnit.invertible
  let _ : Invertible (Matrix.fromBlocks G11 G12 G21 G22) :=
    Matrix.fromBlocks₂₂Invertible G11 G12 G21 G22
  have hinv_block : (Bbarᴴ * Bbar)⁻¹ =
      (Matrix.fromBlocks G11 G12 G21 G22)⁻¹ := by rw [hG_block]
  have hinv_eq := Matrix.invOf_fromBlocks₂₂_eq G11 G12 G21 G22
  rw [invOf_eq_nonsing_inv] at hinv_eq
  have hBZ_block : Bbarᴴ * Zbar = Matrix.fromRows (Φbarᴴ * Zbar) (Υbarᴴ * Zbar) := by
    ext i j
    cases i with
    | inl i => simp [Bbar, Matrix.mul_apply]
    | inr i => simp [Bbar, Matrix.mul_apply]
  have hprod_block : (Matrix.fromBlocks (G11 - G12 * G22⁻¹ * G21)⁻¹
        (-((G11 - G12 * G22⁻¹ * G21)⁻¹ * G12 * G22⁻¹))
        (-(G22⁻¹ * G21 * (G11 - G12 * G22⁻¹ * G21)⁻¹))
        (G22⁻¹ + G22⁻¹ * G21 * (G11 - G12 * G22⁻¹ * G21)⁻¹ * G12 * G22⁻¹)) *
      Matrix.fromRows (Φbarᴴ * Zbar) (Υbarᴴ * Zbar) =
      Matrix.fromRows
        ((G11 - G12 * G22⁻¹ * G21)⁻¹ * (Φbarᴴ * Zbar) -
          (G11 - G12 * G22⁻¹ * G21)⁻¹ * G12 * G22⁻¹ * (Υbarᴴ * Zbar))
        (-(G22⁻¹ * G21 * (G11 - G12 * G22⁻¹ * G21)⁻¹) * (Φbarᴴ * Zbar) +
          (G22⁻¹ + G22⁻¹ * G21 * (G11 - G12 * G22⁻¹ * G21)⁻¹ * G12 * G22⁻¹) * (Υbarᴴ * Zbar)) := by
    ext i j
    cases i with
    | inl i =>
      simp only [Matrix.fromRows_apply_inl, Matrix.mul_apply, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib, ← sub_eq_add_neg]
      rfl
    | inr i =>
      simp only [Matrix.fromRows_apply_inr, Matrix.mul_apply, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
      rfl
  have htotal : (G11 - G12 * G22⁻¹ * G21)⁻¹ * (Φbarᴴ * Zbar) -
      (G11 - G12 * G22⁻¹ * G21)⁻¹ * G12 * G22⁻¹ * (Υbarᴴ * Zbar) =
      signalCoordMLE R Φ Υ Z := by
    rw [hSchur_eq]
    dsimp only [signalCoordMLE, G12, G22]
    calc (Φbarᴴ * orthoProjPerp Υbar * Φbar)⁻¹ * (Φbarᴴ * Zbar) -
          (Φbarᴴ * orthoProjPerp Υbar * Φbar)⁻¹ * (Φbarᴴ * Υbar) * (Υbarᴴ * Υbar)⁻¹ *
            (Υbarᴴ * Zbar)
        = (Φbarᴴ * orthoProjPerp Υbar * Φbar)⁻¹ * Φbarᴴ *
            (1 - Υbar * (Υbarᴴ * Υbar)⁻¹ * Υbarᴴ) * Zbar := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = signalCoordMLE R Φ Υ Z := rfl
  ext i j
  rw [hChat, hinv_block, hinv_eq, hBZ_block]
  simp only [invOf_eq_nonsing_inv]
  rw [hprod_block, Matrix.fromRows_apply_inl, htotal]

/-- Conditional Wald test statistic for given covariance $\mathbf{R}$ (Eq. (40), (43)–(44)):
$$t_{\text{Wald}_{\mathbf{R}}} =
\mathrm{vec}(\hat{\mathbf{A}}(\mathbf{R}))^H
\left[\mathbf{I}_K \otimes (\bar{\mathbf{\Phi}}^H \mathbf{P}_{\bar{\mathbf{\Upsilon}}}^{\bot}
\bar{\mathbf{\Phi}})\right]
\mathrm{vec}(\hat{\mathbf{A}}(\mathbf{R})).$$ -/
noncomputable def condWaldGivenR {N K p q : ℕ} (R : Matrix (Fin N) (Fin N) ℂ)
    (Φ : Matrix (Fin N) (Fin p) ℂ) (Υ : Matrix (Fin N) (Fin q) ℂ)
    (Z : Matrix (Fin N) (Fin K) ℂ) : ℂ :=
  let Ahat := signalCoordMLE R Φ Υ Z
  let Φbar := posDefInvSqrt R * Φ
  let Υbar := posDefInvSqrt R * Υ
  let M := Φbarᴴ * orthoProjPerp Υbar * Φbar
  star Ahat.vec ⬝ᵥ (((1 : Matrix (Fin K) (Fin K) ℂ) ⊗ₖ M) *ᵥ Ahat.vec)

/-- Trace reduction of the conditional Wald test (Eq. (44)):
$$t_{\text{Wald}_{\mathbf{R}}} =
\mathrm{tr}\!\left[\bar{\mathbf{Z}}^H \mathbf{P}_{\bar{\mathbf{\Upsilon}}}^{\bot}
\bar{\mathbf{\Phi}}(\bar{\mathbf{\Phi}}^H \mathbf{P}_{\bar{\mathbf{\Upsilon}}}^{\bot}
\bar{\mathbf{\Phi}})^{-1}\bar{\mathbf{\Phi}}^H \mathbf{P}_{\bar{\mathbf{\Upsilon}}}^{\bot}
\bar{\mathbf{Z}}\right].$$ -/
theorem condWaldGivenR_eq_trace {N K p q : ℕ} {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.PosDef)
    {Φ : Matrix (Fin N) (Fin p) ℂ} {Υ : Matrix (Fin N) (Fin q) ℂ}
    (hB : Function.Injective (Matrix.fromCols Φ Υ).mulVec) (Z : Matrix (Fin N) (Fin K) ℂ) :
    let Φbar := posDefInvSqrt R * Φ
    let Υbar := posDefInvSqrt R * Υ
    let Zbar := posDefInvSqrt R * Z
    condWaldGivenR R Φ Υ Z =
      (Zbarᴴ * orthoProjPerp Υbar * Φbar * (Φbarᴴ * orthoProjPerp Υbar * Φbar)⁻¹ *
        Φbarᴴ * orthoProjPerp Υbar * Zbar).trace := by
  intro Φbar Υbar Zbar
  have hBbar := injective_posDefInvSqrt_fromCols' hR hB
  have hM_pos : (Φbarᴴ * orthoProjPerp Υbar * Φbar).PosDef :=
    (orthoProjPerp_fromCols_eq_sub hBbar).1
  have hM_unit : IsUnit (Φbarᴴ * orthoProjPerp Υbar * Φbar).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hM_pos.isUnit
  let Ahat := signalCoordMLE R Φ Υ Z
  let M := Φbarᴴ * orthoProjPerp Υbar * Φbar
  have hk : ((1 : Matrix (Fin K) (Fin K) ℂ) ⊗ₖ M) *ᵥ Ahat.vec = (M * Ahat).vec := by
    have h1 := Matrix.kronecker_mulVec_vec M Ahat (1 : Matrix (Fin K) (Fin K) ℂ)
    simpa only [Matrix.transpose_one, Matrix.mul_one] using h1
  have hstar_vec : star Ahat.vec = (Ahatᴴ)ᵀ.vec := by
    ext ⟨j, i⟩
    simp [Matrix.vec, Matrix.conjTranspose_apply]
  have hMA : M * Ahat = Φbarᴴ * orthoProjPerp Υbar * Zbar := by
    dsimp only [Ahat, signalCoordMLE, M]
    calc (Φbarᴴ * orthoProjPerp Υbar * Φbar) *
          ((Φbarᴴ * orthoProjPerp Υbar * Φbar)⁻¹ * Φbarᴴ * orthoProjPerp Υbar * Zbar)
        = ((Φbarᴴ * orthoProjPerp Υbar * Φbar) * (Φbarᴴ * orthoProjPerp Υbar * Φbar)⁻¹) *
            (Φbarᴴ * orthoProjPerp Υbar * Zbar) := by simp only [Matrix.mul_assoc]
      _ = Φbarᴴ * orthoProjPerp Υbar * Zbar := by
          rw [Matrix.mul_nonsing_inv _ hM_unit, Matrix.one_mul]
  have hAH : Ahatᴴ = Zbarᴴ * orthoProjPerp Υbar * Φbar * M⁻¹ := by
    dsimp only [Ahat, signalCoordMLE]
    calc ((Φbarᴴ * orthoProjPerp Υbar * Φbar)⁻¹ * Φbarᴴ * orthoProjPerp Υbar * Zbar)ᴴ
        = Zbarᴴ * ((Φbarᴴ * orthoProjPerp Υbar * Φbar)⁻¹ * Φbarᴴ * orthoProjPerp Υbar)ᴴ :=
          Matrix.conjTranspose_mul _ _
      _ = Zbarᴴ * ((orthoProjPerp Υbar)ᴴ *
            ((Φbarᴴ * orthoProjPerp Υbar * Φbar)⁻¹ * Φbarᴴ)ᴴ) := by
          congr 1; exact Matrix.conjTranspose_mul _ _
      _ = Zbarᴴ * ((orthoProjPerp Υbar)ᴴ *
            (Φbarᴴᴴ * (Φbarᴴ * orthoProjPerp Υbar * Φbar)⁻¹ᴴ)) := by
          congr 2; exact Matrix.conjTranspose_mul _ _
      _ = Zbarᴴ * orthoProjPerp Υbar * Φbar * M⁻¹ := by
          rw [(isHermitian_orthoProjPerp Υbar).eq, Matrix.conjTranspose_conjTranspose,
            hM_pos.inv.isHermitian.eq]
          dsimp only [M]
          simp only [Matrix.mul_assoc]
  dsimp only [condWaldGivenR]
  rw [hk, hstar_vec, Matrix.vec_dotProduct_vec, Matrix.transpose_transpose]
  change (Ahatᴴ * (M * Ahat)).trace = _
  rw [hMA, hAH]
  dsimp only [M]
  simp only [Matrix.mul_assoc]

/-- The conditional Wald test equals the conditional Rao test for given covariance $\mathbf{R}$
(Eq. (44)): $t_{\text{Wald}_{\mathbf{R}}} = t_{\text{Rao}_{\mathbf{R}}}$. -/
theorem condWaldGivenR_eq_condRaoGivenR {N K p q : ℕ} {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.PosDef)
    {Φ : Matrix (Fin N) (Fin p) ℂ} {Υ : Matrix (Fin N) (Fin q) ℂ}
    (hB : Function.Injective (Matrix.fromCols Φ Υ).mulVec) (Z : Matrix (Fin N) (Fin K) ℂ) :
    condWaldGivenR R Φ Υ Z = condRaoGivenR R Φ Υ Z := by
  rw [condWaldGivenR_eq_trace hR hB Z]
  rfl

/-- Equivalent $\mathbf{\Delta}$–$\mathbf{\Lambda}$ bilinear trace form of the conditional Wald
test (Eq. (45)):
$$t_{\text{Wald}_{\mathbf{R}}} =
\mathrm{tr}\!\left(\mathbf{\Delta}(\mathbf{R})^H \mathbf{\Lambda}(\mathbf{R})
\mathbf{\Delta}(\mathbf{R})\right).$$ -/
theorem condWaldGivenR_eq_trace_delta_lambda {N K p q : ℕ} {R : Matrix (Fin N) (Fin N) ℂ}
    (hR : R.PosDef) {Φ : Matrix (Fin N) (Fin p) ℂ} {Υ : Matrix (Fin N) (Fin q) ℂ}
    (hB : Function.Injective (Matrix.fromCols Φ Υ).mulVec) (Z : Matrix (Fin N) (Fin K) ℂ) :
    condWaldGivenR R Φ Υ Z = ((deltaMat R Φ Υ Z)ᴴ * lambdaMat R Φ Υ * deltaMat R Φ Υ Z).trace := by
  rw [condWaldGivenR_eq_condRaoGivenR hR hB Z, condRaoGivenR_eq_trace_delta_lambda hR]

end ConditionalWald

/-! ### 3. $H_1$ MAP estimators and Bayesian Wald equivalence to `B-2S-GLRT-I` -/

section BayesianWaldDerivation

/-- Determinant factorization for the $H_1$ marginal posterior (Eq. (46)):
$$\det\!\left[(\mathbf{Z} - \mathbf{B}\mathbf{C})(\mathbf{Z} - \mathbf{B}\mathbf{C})^H +
\mathbf{S} + \eta\mathbf{\Sigma}\right] =
\det(\mathbf{S} + \eta\mathbf{\Sigma}) \cdot \det\!\left[\mathbf{I}_K +
(\breve{\mathbf{Z}} - \breve{\mathbf{B}}\mathbf{C})^H
(\breve{\mathbf{Z}} - \breve{\mathbf{B}}\mathbf{C})\right].$$ -/
theorem det_marginal_h1_eq {N K p q : ℕ} {S scaleMat : Matrix (Fin N) (Fin N) ℂ}
    (hS : S.PosSemidef) (hScale : scaleMat.PosDef) {η : ℝ} (hη : 0 < η)
    (Φ : Matrix (Fin N) (Fin p) ℂ) (Υ : Matrix (Fin N) (Fin q) ℂ)
    (Z : Matrix (Fin N) (Fin K) ℂ) (C : Matrix (Fin p ⊕ Fin q) (Fin K) ℂ) :
    let M := priorScaleMat S scaleMat η
    let B := Matrix.fromCols Φ Υ
    let Bbreve := posDefInvSqrt M * B
    let Zbreve := posDefInvSqrt M * Z
    ((Z - B * C) * (Z - B * C)ᴴ + M).det =
      M.det * (1 + (Zbreve - Bbreve * C)ᴴ * (Zbreve - Bbreve * C)).det := by
  intro M B Bbreve Zbreve
  have hM : M.PosDef := priorScaleMat_posDef hS hScale hη
  have hM_unit : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hcomm : ((Z - B * C) * (Z - B * C)ᴴ + M).det = (M + (Z - B * C) * (Z - B * C)ᴴ).det :=
    by rw [add_comm]
  rw [hcomm, Matrix.det_add_mul (Z - B * C) (Z - B * C)ᴴ hM_unit]
  congr 3
  have hZ1 : posDefInvSqrt M * (Z - B * C) = Zbreve - Bbreve * C := by
    dsimp only [Zbreve, Bbreve]
    rw [Matrix.mul_sub, Matrix.mul_assoc]
  calc (Z - B * C)ᴴ * M⁻¹ * (Z - B * C)
      = (posDefInvSqrt M * (Z - B * C))ᴴ * (posDefInvSqrt M * (Z - B * C)) :=
        (conjTranspose_posDefInvSqrt_mul hM (Z - B * C) (Z - B * C)).symm
    _ = (Zbreve - Bbreve * C)ᴴ * (Zbreve - Bbreve * C) := by rw [hZ1]

/-- MAP estimator of the joint coordinate matrix $\mathbf{C} = [\mathbf{A}^T, \mathbf{W}^T]^T$
under $H_1$ (Eq. (47)):
$$\hat{\mathbf{C}}_{\text{MAP}} = (\breve{\mathbf{B}}^H \breve{\mathbf{B}})^{-1}
\breve{\mathbf{B}}^H \breve{\mathbf{Z}},$$
where $\breve{\mathbf{B}} = (\mathbf{S} + \eta\mathbf{\Sigma})^{-1/2}\mathbf{B}$. -/
noncomputable def jointCoordMap {N K p q : ℕ} (S scaleMat : Matrix (Fin N) (Fin N) ℂ) (η : ℝ)
    (Φ : Matrix (Fin N) (Fin p) ℂ) (Υ : Matrix (Fin N) (Fin q) ℂ)
    (Z : Matrix (Fin N) (Fin K) ℂ) : Matrix (Fin p ⊕ Fin q) (Fin K) ℂ :=
  let M := priorScaleMat S scaleMat η
  let Bbreve := posDefInvSqrt M * Matrix.fromCols Φ Υ
  let Zbreve := posDefInvSqrt M * Z
  (Bbreveᴴ * Bbreve)⁻¹ * Bbreveᴴ * Zbreve

/-- Quadratic objective factorization proving $\hat{\mathbf{C}}_{\text{MAP}}$ minimizes
$\mathbf{I}_K + (\breve{\mathbf{Z}} - \breve{\mathbf{B}}\mathbf{C})^H
(\breve{\mathbf{Z}} - \breve{\mathbf{B}}\mathbf{C})$ in the Loewner order (Eq. (47)). -/
theorem jointCoordMap_optimality {N K p q : ℕ} {S scaleMat : Matrix (Fin N) (Fin N) ℂ}
    (hS : S.PosSemidef) (hScale : scaleMat.PosDef) {η : ℝ} (hη : 0 < η)
    {Φ : Matrix (Fin N) (Fin p) ℂ} {Υ : Matrix (Fin N) (Fin q) ℂ}
    (hB : Function.Injective (Matrix.fromCols Φ Υ).mulVec)
    (Z : Matrix (Fin N) (Fin K) ℂ) (C : Matrix (Fin p ⊕ Fin q) (Fin K) ℂ) :
    let M := priorScaleMat S scaleMat η
    let Φbreve := posDefInvSqrt M * Φ
    let Υbreve := posDefInvSqrt M * Υ
    let Bbreve := posDefInvSqrt M * Matrix.fromCols Φ Υ
    let Zbreve := posDefInvSqrt M * Z
    let Chat := jointCoordMap S scaleMat η Φ Υ Z
    (Zbreve - Bbreve * C)ᴴ * (Zbreve - Bbreve * C) =
      Zbreveᴴ * orthoProjPerp (Matrix.fromCols Φbreve Υbreve) * Zbreve +
        (C - Chat)ᴴ * (Bbreveᴴ * Bbreve) * (C - Chat) := by
  intro M Φbreve Υbreve Bbreve Zbreve Chat
  have hM : M.PosDef := priorScaleMat_posDef hS hScale hη
  have hBbreve_col : Function.Injective (Matrix.fromCols Φbreve Υbreve).mulVec :=
    injective_posDefInvSqrt_fromCols' hM hB
  have hBbreve_eq : Bbreve = Matrix.fromCols Φbreve Υbreve := posDefInvSqrt_fromCols M Φ Υ
  have hBbreve : Function.Injective Bbreve.mulVec := by
    rw [hBbreve_eq]; exact hBbreve_col
  have hunit : IsUnit (Bbreveᴴ * Bbreve).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.PosDef.conjTranspose_mul_self Bbreve hBbreve).isUnit
  let Pbreve : Matrix (Fin N) (Fin N) ℂ := Bbreve * (Bbreveᴴ * Bbreve)⁻¹ * Bbreveᴴ
  let Qbreve : Matrix (Fin N) (Fin N) ℂ := 1 - Pbreve
  have hQ_eq : Qbreve = orthoProjPerp (Matrix.fromCols Φbreve Υbreve) := by
    dsimp only [Qbreve, Pbreve]
    rw [hBbreve_eq]; rfl
  have hChat : Bbreve * Chat = Pbreve * Zbreve := by
    dsimp only [Chat, jointCoordMap, Pbreve, M, Bbreve, Zbreve]
    simp only [Matrix.mul_assoc]
  set E := Bbreve * (C - Chat)
  have hsplit : Zbreve - Bbreve * C = Qbreve * Zbreve - E := by
    dsimp only [E, Qbreve]
    rw [Matrix.sub_mul, Matrix.one_mul, ← hChat, Matrix.mul_sub]
    abel
  have hPB_mul : Pbreve * Bbreve = Bbreve := by
    calc Pbreve * Bbreve
        = Bbreve * ((Bbreveᴴ * Bbreve)⁻¹ * (Bbreveᴴ * Bbreve)) := by
          dsimp only [Pbreve]; simp only [Matrix.mul_assoc]
      _ = Bbreve := by rw [Matrix.nonsing_inv_mul _ hunit, Matrix.mul_one]
  have hQB_mul : Qbreve * Bbreve = 0 := by
    dsimp only [Qbreve]
    rw [Matrix.sub_mul, Matrix.one_mul, hPB_mul, sub_self]
  have hQB_herm : Qbreve.IsHermitian := by
    have hP_herm : Pbreve.IsHermitian := by
      have hG : (Bbreveᴴ * Bbreve).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self _
      change (Bbreve * (Bbreveᴴ * Bbreve)⁻¹ * Bbreveᴴ)ᴴ =
        Bbreve * (Bbreveᴴ * Bbreve)⁻¹ * Bbreveᴴ
      calc (Bbreve * (Bbreveᴴ * Bbreve)⁻¹ * Bbreveᴴ)ᴴ
          = Bbreveᴴᴴ * (Bbreve * (Bbreveᴴ * Bbreve)⁻¹)ᴴ := Matrix.conjTranspose_mul _ _
        _ = Bbreve * ((Bbreveᴴ * Bbreve)⁻¹ᴴ * Bbreveᴴ) := by
            rw [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul]
        _ = Bbreve * (Bbreveᴴ * Bbreve)⁻¹ * Bbreveᴴ := by
            rw [hG.inv.eq]; dsimp only [Bbreve]; simp only [Matrix.mul_assoc]
    exact Matrix.IsHermitian.sub Matrix.isHermitian_one hP_herm
  have hQB_sq : Qbreve * Qbreve = Qbreve := by
    calc Qbreve * Qbreve = Qbreve * (1 - Pbreve) := rfl
      _ = Qbreve - (1 - Pbreve) * Pbreve := by rw [Matrix.mul_sub, Matrix.mul_one]
      _ = Qbreve - (Pbreve - Pbreve * Pbreve) := by rw [Matrix.sub_mul, Matrix.one_mul]
      _ = Qbreve := by
          have hPsq : Pbreve * Pbreve = Pbreve := by
            calc Pbreve * Pbreve
                = (Pbreve * Bbreve) * (Bbreveᴴ * Bbreve)⁻¹ * Bbreveᴴ := by
                  dsimp only [Pbreve]; simp only [Matrix.mul_assoc]
              _ = Pbreve := by rw [hPB_mul]
          rw [hPsq, sub_self, sub_zero]
  have hcross1 : (Qbreve * Zbreve)ᴴ * E = 0 := by
    calc (Qbreve * Zbreve)ᴴ * (Bbreve * (C - Chat))
        = Zbreveᴴ * (Qbreveᴴ * Bbreve) * (C - Chat) := by
          rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hQB_herm.eq, hQB_mul, Matrix.mul_zero, Matrix.zero_mul]
  have hcross2 : Eᴴ * (Qbreve * Zbreve) = 0 := by
    have h := congrArg Matrix.conjTranspose hcross1
    simpa [Matrix.conjTranspose_mul] using h
  have hquad1 : (Qbreve * Zbreve)ᴴ * (Qbreve * Zbreve) = Zbreveᴴ * Qbreve * Zbreve := by
    calc (Qbreve * Zbreve)ᴴ * (Qbreve * Zbreve)
        = Zbreveᴴ * (Qbreveᴴ * Qbreve) * Zbreve := by
          rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = Zbreveᴴ * Qbreve * Zbreve := by rw [hQB_herm.eq, hQB_sq]
  have hquad2 : Eᴴ * E = (C - Chat)ᴴ * (Bbreveᴴ * Bbreve) * (C - Chat) := by
    dsimp only [E]; rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
  rw [hsplit, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    hcross1, hcross2, hquad1, hquad2, hQ_eq]
  abel

/-- MAP covariance estimator under $H_1$ for given joint coordinates $\mathbf{C}$ (Eq. (48)):
$$\hat{\mathbf{R}}_1(\mathbf{C}) = \frac{(\mathbf{Z} - \mathbf{B}\mathbf{C})
(\mathbf{Z} - \mathbf{B}\mathbf{C})^H + \mathbf{S} + \eta\mathbf{\Sigma}}
{\eta + N + L + K}.$$ -/
noncomputable def covMapH1GivenC {N K p q : ℕ} (S scaleMat : Matrix (Fin N) (Fin N) ℂ) (η : ℝ)
    (L : ℕ) (Φ : Matrix (Fin N) (Fin p) ℂ) (Υ : Matrix (Fin N) (Fin q) ℂ)
    (Z : Matrix (Fin N) (Fin K) ℂ) (C : Matrix (Fin p ⊕ Fin q) (Fin K) ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  let B := Matrix.fromCols Φ Υ
  ((η + (N : ℝ) + (L : ℝ) + (K : ℝ) : ℝ) : ℂ)⁻¹ •
    ((Z - B * C) * (Z - B * C)ᴴ + priorScaleMat S scaleMat η)

/-- MAP estimator of the noise covariance matrix $\mathbf{R}$ under $H_1$ (Eq. (49)):
$$\hat{\mathbf{R}}_1 = (\mathbf{S} + \eta\mathbf{\Sigma})^{1/2}
\frac{\mathbf{P}_{\breve{\mathbf{B}}}^{\bot}\breve{\mathbf{Z}}\breve{\mathbf{Z}}^H
\mathbf{P}_{\breve{\mathbf{B}}}^{\bot} + \mathbf{I}_N}{\eta + N + L + K}
(\mathbf{S} + \eta\mathbf{\Sigma})^{1/2}.$$ -/
noncomputable def covMapH1 {N K p q : ℕ} (S scaleMat : Matrix (Fin N) (Fin N) ℂ) (η : ℝ) (L : ℕ)
    (Φ : Matrix (Fin N) (Fin p) ℂ) (Υ : Matrix (Fin N) (Fin q) ℂ)
    (Z : Matrix (Fin N) (Fin K) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  let M := priorScaleMat S scaleMat η
  let Φbreve := posDefInvSqrt M * Φ
  let Υbreve := posDefInvSqrt M * Υ
  let Zbreve := posDefInvSqrt M * Z
  let QB := orthoProjPerp (Matrix.fromCols Φbreve Υbreve)
  let α : ℂ := ((η + (N : ℝ) + (L : ℝ) + (K : ℝ) : ℝ) : ℂ)
  posDefSqrt M * (α⁻¹ • (QB * Zbreve * Zbreveᴴ * QB + 1)) * posDefSqrt M

/-- Evaluating $\hat{\mathbf{R}}_1(\mathbf{C})$ at $\hat{\mathbf{C}}_{\text{MAP}}$ yields
$\hat{\mathbf{R}}_1$ (Eqs. (48)–(49)). -/
theorem covMapH1GivenC_at_map_eq_covMapH1 {N K p q : ℕ}
    {S scaleMat : Matrix (Fin N) (Fin N) ℂ} (hS : S.PosSemidef) (hScale : scaleMat.PosDef)
    {η : ℝ} (hη : 0 < η) (L : ℕ) (Φ : Matrix (Fin N) (Fin p) ℂ)
    (Υ : Matrix (Fin N) (Fin q) ℂ) (Z : Matrix (Fin N) (Fin K) ℂ) :
    covMapH1GivenC S scaleMat η L Φ Υ Z (jointCoordMap S scaleMat η Φ Υ Z) =
      covMapH1 S scaleMat η L Φ Υ Z := by
  let M := priorScaleMat S scaleMat η
  let B := Matrix.fromCols Φ Υ
  let Bbreve := posDefInvSqrt M * B
  let Φbreve := posDefInvSqrt M * Φ
  let Υbreve := posDefInvSqrt M * Υ
  let Zbreve := posDefInvSqrt M * Z
  let QB := orthoProjPerp (Matrix.fromCols Φbreve Υbreve)
  let α : ℂ := ((η + (N : ℝ) + (L : ℝ) + (K : ℝ) : ℝ) : ℂ)
  have hM : M.PosDef := priorScaleMat_posDef hS hScale hη
  have hBbreve_eq : Bbreve = Matrix.fromCols Φbreve Υbreve := posDefInvSqrt_fromCols M Φ Υ
  have hZB : Z - B * jointCoordMap S scaleMat η Φ Υ Z =
      posDefSqrt M * (QB * Zbreve) := by
    have h1 : Z - B * jointCoordMap S scaleMat η Φ Υ Z =
        posDefSqrt M * (Zbreve - Bbreve * jointCoordMap S scaleMat η Φ Υ Z) := by
      dsimp only [Zbreve, Bbreve]
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, posDefSqrt_mul_posDefInvSqrt hM, Matrix.one_mul,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, posDefSqrt_mul_posDefInvSqrt hM, Matrix.one_mul]
    rw [h1]
    congr 1
    dsimp only [jointCoordMap]
    calc Zbreve - Bbreve * ((Bbreveᴴ * Bbreve)⁻¹ * Bbreveᴴ * Zbreve)
        = (1 - Bbreve * (Bbreveᴴ * Bbreve)⁻¹ * Bbreveᴴ) * Zbreve := by
          rw [Matrix.sub_mul, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = QB * Zbreve := by
          rw [hBbreve_eq]; rfl
  dsimp only [covMapH1GivenC, covMapH1]
  change α⁻¹ • ((Z - B * jointCoordMap S scaleMat η Φ Υ Z) *
      (Z - B * jointCoordMap S scaleMat η Φ Υ Z)ᴴ + M) = _
  calc α⁻¹ • ((Z - B * jointCoordMap S scaleMat η Φ Υ Z) *
          (Z - B * jointCoordMap S scaleMat η Φ Υ Z)ᴴ + M)
      = α⁻¹ • (posDefSqrt M * (QB * Zbreve) *
          (Zbreveᴴ * QB * posDefSqrt M) + posDefSqrt M * posDefSqrt M) := by
          rw [hZB, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
            (isHermitian_posDefSqrt hM.posSemidef).eq,
            (isHermitian_orthoProjPerp (Matrix.fromCols Φbreve Υbreve)).eq,
            posDefSqrt_mul_self hM.posSemidef]
    _ = α⁻¹ • (posDefSqrt M * (QB * Zbreve * Zbreveᴴ * QB + 1) * posDefSqrt M) := by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = posDefSqrt M * (α⁻¹ • (QB * Zbreve * Zbreveᴴ * QB + 1)) * posDefSqrt M := by
          rw [Matrix.mul_smul, Matrix.smul_mul]

/-- $\hat{\mathbf{R}}_1$ is positive definite whenever $\mathbf{S} \succeq 0$,
$\mathbf{\Sigma} \succ 0$, and $\eta > 0$. -/
theorem covMapH1_posDef {N K p q : ℕ} {S scaleMat : Matrix (Fin N) (Fin N) ℂ}
    (hS : S.PosSemidef) (hScale : scaleMat.PosDef) {η : ℝ} (hη : 0 < η) (L : ℕ)
    (Φ : Matrix (Fin N) (Fin p) ℂ) (Υ : Matrix (Fin N) (Fin q) ℂ)
    (Z : Matrix (Fin N) (Fin K) ℂ) : (covMapH1 S scaleMat η L Φ Υ Z).PosDef := by
  have hM := priorScaleMat_posDef hS hScale hη
  let M := priorScaleMat S scaleMat η
  let Φbreve := posDefInvSqrt M * Φ
  let Υbreve := posDefInvSqrt M * Υ
  let Zbreve := posDefInvSqrt M * Z
  let QB := orthoProjPerp (Matrix.fromCols Φbreve Υbreve)
  let U := QB * Zbreve
  have hα : 0 < η + (N : ℝ) + (L : ℝ) + (K : ℝ) := by positivity
  have hαC : (0 : ℂ) < ((η + (N : ℝ) + (L : ℝ) + (K : ℝ) : ℝ) : ℂ)⁻¹ := by
    have h1 : (0 : ℂ) < ((η + (N : ℝ) + (L : ℝ) + (K : ℝ) : ℝ) : ℂ) := by
      rw [RCLike.pos_iff]; exact ⟨by simpa using hα, by simp⟩
    exact inv_pos.mpr h1
  have hmid : (((η + (N : ℝ) + (L : ℝ) + (K : ℝ) : ℝ) : ℂ)⁻¹ • (U * Uᴴ + 1)).PosDef := by
    have h1 : (1 + U * Uᴴ).PosDef :=
      Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_self_mul_conjTranspose U)
    rw [add_comm] at h1
    exact h1.smul hαC
  have hsqrt_inj : Function.Injective (posDefSqrt M).mulVec := by
    intro u v huv
    have h1 := congrArg (posDefInvSqrt M *ᵥ ·) huv
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, posDefInvSqrt_mul_posDefSqrt hM] at h1
    simpa only [Matrix.one_mulVec] using h1
  have heq : covMapH1 S scaleMat η L Φ Υ Z =
      (posDefSqrt M)ᴴ * (((η + (N : ℝ) + (L : ℝ) + (K : ℝ) : ℝ) : ℂ)⁻¹ • (U * Uᴴ + 1)) *
        posDefSqrt M := by
    have hUUH : U * Uᴴ = QB * Zbreve * Zbreveᴴ * QB := by
      dsimp only [U, QB]
      rw [Matrix.conjTranspose_mul,
        (isHermitian_orthoProjPerp (Matrix.fromCols Φbreve Υbreve)).eq]
      simp only [Matrix.mul_assoc]
    rw [hUUH, (isHermitian_posDefSqrt hM.posSemidef).eq]
    dsimp only [covMapH1, M, Φbreve, Υbreve, Zbreve, QB]
  rw [heq]
  exact hmid.conjTranspose_mul_mul_same hsqrt_inj

/-- **Sherman–Morrison–Woodbury inverse of $\hat{\mathbf{R}}_1$** (Eq. (50)):
$$\hat{\mathbf{R}}_1^{-1} = \alpha (\mathbf{S} + \eta\mathbf{\Sigma})^{-1/2}
\left[\mathbf{I}_N - \mathbf{P}_{\breve{\mathbf{B}}}^{\bot}\breve{\mathbf{Z}}
(\mathbf{I}_K + \breve{\mathbf{Z}}^H \mathbf{P}_{\breve{\mathbf{B}}}^{\bot}\breve{\mathbf{Z}})^{-1}
\breve{\mathbf{Z}}^H \mathbf{P}_{\breve{\mathbf{B}}}^{\bot}\right]
(\mathbf{S} + \eta\mathbf{\Sigma})^{-1/2},$$
where $\alpha = \eta + N + L + K$. -/
theorem covMapH1_inv_eq {N K p q : ℕ} {S scaleMat : Matrix (Fin N) (Fin N) ℂ}
    (hS : S.PosSemidef) (hScale : scaleMat.PosDef) {η : ℝ} (hη : 0 < η) (L : ℕ)
    {Φ : Matrix (Fin N) (Fin p) ℂ} {Υ : Matrix (Fin N) (Fin q) ℂ}
    (hB : Function.Injective (Matrix.fromCols Φ Υ).mulVec) (Z : Matrix (Fin N) (Fin K) ℂ) :
    let M := priorScaleMat S scaleMat η
    let Φbreve := posDefInvSqrt M * Φ
    let Υbreve := posDefInvSqrt M * Υ
    let Zbreve := posDefInvSqrt M * Z
    let QB := orthoProjPerp (Matrix.fromCols Φbreve Υbreve)
    let α : ℂ := ((η + (N : ℝ) + (L : ℝ) + (K : ℝ) : ℝ) : ℂ)
    (covMapH1 S scaleMat η L Φ Υ Z)⁻¹ =
      α • (posDefInvSqrt M *
        (1 - QB * Zbreve * (1 + Zbreveᴴ * QB * Zbreve)⁻¹ * Zbreveᴴ * QB) *
        posDefInvSqrt M) := by
  intro M Φbreve Υbreve Zbreve QB α
  have hM := priorScaleMat_posDef hS hScale hη
  have hBbreve := injective_posDefInvSqrt_fromCols' hM hB
  let U := QB * Zbreve
  have hα_pos : 0 < η + (N : ℝ) + (L : ℝ) + (K : ℝ) := by positivity
  have hα_ne : α ≠ 0 := by dsimp only [α]; exact Complex.ofReal_ne_zero.mpr hα_pos.ne'
  have hwood : (1 + U * Uᴴ)⁻¹ = 1 - U * (1 + Uᴴ * U)⁻¹ * Uᴴ := by
    have hw := Matrix.PosDef.woodbury_inv_add_div_smul_self_mul_conjTranspose
      (Matrix.PosDef.one (n := Fin N) (R := ℂ)) zero_lt_one zero_le_one U
    simpa [inv_one] using hw
  have hmid_inv : (α⁻¹ • (U * Uᴴ + 1))⁻¹ = α • (1 - U * (1 + Uᴴ * U)⁻¹ * Uᴴ) := by
    rw [add_comm (U * Uᴴ) 1, matrix_inv_smul' _ (inv_ne_zero hα_ne), inv_inv, hwood]
  have hprod : covMapH1 S scaleMat η L Φ Υ Z =
      (posDefSqrt M * (α⁻¹ • (U * Uᴴ + 1))) * posDefSqrt M := by
    have hUUH : U * Uᴴ = QB * Zbreve * Zbreveᴴ * QB := by
      have hQBH : QBᴴ = QB := isHermitian_orthoProjPerp (Matrix.fromCols Φbreve Υbreve)
      calc U * Uᴴ = (QB * Zbreve) * (QB * Zbreve)ᴴ := rfl
        _ = (QB * Zbreve) * (Zbreveᴴ * QBᴴ) := by rw [Matrix.conjTranspose_mul]
        _ = QB * Zbreve * Zbreveᴴ * QB := by rw [hQBH]; simp only [Matrix.mul_assoc]
    dsimp only [covMapH1]
    change posDefSqrt M * (α⁻¹ • (QB * Zbreve * Zbreveᴴ * QB + 1)) * posDefSqrt M = _
    rw [← hUUH]
  rw [hprod, Matrix.mul_inv_rev, Matrix.mul_inv_rev (posDefSqrt M) (α⁻¹ • (U * Uᴴ + 1)),
    hmid_inv, ← posDefInvSqrt_def, Matrix.smul_mul, Matrix.mul_smul]
  simp only [Matrix.mul_assoc]
  refine congrArg (fun X ↦ α • (posDefInvSqrt M * (X * posDefInvSqrt M))) ?_
  have hQB_sq : QB * QB = QB := orthoProjPerp_mul_self hBbreve
  have hUU : Uᴴ * U = Zbreveᴴ * QB * Zbreve := by
    dsimp only [U]
    calc (QB * Zbreve)ᴴ * (QB * Zbreve)
        = Zbreveᴴ * (QBᴴ * QB) * Zbreve := by
          rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = Zbreveᴴ * QB * Zbreve := by
          rw [(isHermitian_orthoProjPerp (Matrix.fromCols Φbreve Υbreve)).eq, hQB_sq]
  have hUH : Uᴴ = Zbreveᴴ * QB := by
    dsimp only [U]
    rw [Matrix.conjTranspose_mul, (isHermitian_orthoProjPerp (Matrix.fromCols Φbreve Υbreve)).eq]
  rw [hUU, hUH]
  dsimp only [U]
  simp only [Matrix.mul_assoc]

/-- Key signal-subspace identity under $H_1$ (Eq. (51)):
$$\hat{\mathbf{R}}_1^{-1}\mathbf{\Phi} =
\alpha (\mathbf{S} + \eta\mathbf{\Sigma})^{-1}\mathbf{\Phi}.$$ -/
theorem covMapH1_inv_mul_signal {N K p q : ℕ} {S scaleMat : Matrix (Fin N) (Fin N) ℂ}
    (hS : S.PosSemidef) (hScale : scaleMat.PosDef) {η : ℝ} (hη : 0 < η) (L : ℕ)
    {Φ : Matrix (Fin N) (Fin p) ℂ} {Υ : Matrix (Fin N) (Fin q) ℂ}
    (hB : Function.Injective (Matrix.fromCols Φ Υ).mulVec) (Z : Matrix (Fin N) (Fin K) ℂ) :
    let M := priorScaleMat S scaleMat η
    let α : ℂ := ((η + (N : ℝ) + (L : ℝ) + (K : ℝ) : ℝ) : ℂ)
    (covMapH1 S scaleMat η L Φ Υ Z)⁻¹ * Φ = α • (M⁻¹ * Φ) := by
  intro M α
  have hM := priorScaleMat_posDef hS hScale hη
  have hBbreve := injective_posDefInvSqrt_fromCols' hM hB
  rw [covMapH1_inv_eq hS hScale hη L hB Z, Matrix.smul_mul]
  congr 1
  set Φbreve := posDefInvSqrt M * Φ
  set Υbreve := posDefInvSqrt M * Υ
  set Zbreve := posDefInvSqrt M * Z
  set QB := orthoProjPerp (Matrix.fromCols Φbreve Υbreve)
  have hQB_Φ : QB * Φbreve = 0 := (orthoProjPerp_fromCols_mul_left hBbreve).1
  set C := 1 - QB * Zbreve * (1 + Zbreveᴴ * QB * Zbreve)⁻¹ * Zbreveᴴ * QB
  have hC_Φ : C * Φbreve = Φbreve := by
    dsimp only [C]
    rw [Matrix.sub_mul, Matrix.one_mul]
    have h0 : QB * Zbreve * (1 + Zbreveᴴ * QB * Zbreve)⁻¹ * Zbreveᴴ * QB * Φbreve = 0 := by
      calc _ = QB * Zbreve * (1 + Zbreveᴴ * QB * Zbreve)⁻¹ * Zbreveᴴ * (QB * Φbreve) := by
            simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hQB_Φ, Matrix.mul_zero]
    rw [h0, sub_zero]
  calc posDefInvSqrt M * C * posDefInvSqrt M * Φ
      = posDefInvSqrt M * (C * Φbreve) := by dsimp only [Φbreve]; simp only [Matrix.mul_assoc]
    _ = (posDefInvSqrt M * posDefInvSqrt M) * Φ := by
        rw [hC_Φ]; dsimp only [Φbreve]; simp only [Matrix.mul_assoc]
    _ = M⁻¹ * Φ := by rw [posDefInvSqrt_mul_self hM]

/-- Key interference-subspace identity under $H_1$ (Eq. (52)):
$$\hat{\mathbf{R}}_1^{-1}\mathbf{\Upsilon} = \alpha (\mathbf{S} + \eta\mathbf{\Sigma})^{-1}
\mathbf{\Upsilon}.$$ -/
theorem covMapH1_inv_mul_interference {N K p q : ℕ} {S scaleMat : Matrix (Fin N) (Fin N) ℂ}
    (hS : S.PosSemidef) (hScale : scaleMat.PosDef) {η : ℝ} (hη : 0 < η) (L : ℕ)
    {Φ : Matrix (Fin N) (Fin p) ℂ} {Υ : Matrix (Fin N) (Fin q) ℂ}
    (hB : Function.Injective (Matrix.fromCols Φ Υ).mulVec) (Z : Matrix (Fin N) (Fin K) ℂ) :
    let M := priorScaleMat S scaleMat η
    let α : ℂ := ((η + (N : ℝ) + (L : ℝ) + (K : ℝ) : ℝ) : ℂ)
    (covMapH1 S scaleMat η L Φ Υ Z)⁻¹ * Υ = α • (M⁻¹ * Υ) := by
  intro M α
  have hM := priorScaleMat_posDef hS hScale hη
  have hBbreve := injective_posDefInvSqrt_fromCols' hM hB
  rw [covMapH1_inv_eq hS hScale hη L hB Z, Matrix.smul_mul]
  congr 1
  set Φbreve := posDefInvSqrt M * Φ
  set Υbreve := posDefInvSqrt M * Υ
  set Zbreve := posDefInvSqrt M * Z
  set QB := orthoProjPerp (Matrix.fromCols Φbreve Υbreve)
  have hQB_Υ : QB * Υbreve = 0 := (orthoProjPerp_fromCols_mul_left hBbreve).2
  set C := 1 - QB * Zbreve * (1 + Zbreveᴴ * QB * Zbreve)⁻¹ * Zbreveᴴ * QB
  have hC_Υ : C * Υbreve = Υbreve := by
    dsimp only [C]
    rw [Matrix.sub_mul, Matrix.one_mul]
    have h0 : QB * Zbreve * (1 + Zbreveᴴ * QB * Zbreve)⁻¹ * Zbreveᴴ * QB * Υbreve = 0 := by
      calc _ = QB * Zbreve * (1 + Zbreveᴴ * QB * Zbreve)⁻¹ * Zbreveᴴ * (QB * Υbreve) := by
            simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hQB_Υ, Matrix.mul_zero]
    rw [h0, sub_zero]
  calc posDefInvSqrt M * C * posDefInvSqrt M * Υ
      = posDefInvSqrt M * (C * Υbreve) := by dsimp only [Υbreve]; simp only [Matrix.mul_assoc]
    _ = (posDefInvSqrt M * posDefInvSqrt M) * Υ := by
        rw [hC_Υ]; dsimp only [Υbreve]; simp only [Matrix.mul_assoc]
    _ = M⁻¹ * Υ := by rw [posDefInvSqrt_mul_self hM]

/-- **The Bayesian Wald test statistic** obtained by substituting the $H_1$ MAP covariance
estimator $\hat{\mathbf{R}}_1$ into the conditional Wald test (Appendix, line 891):
$$t_{\text{B-Wald-I}} = t_{\text{Wald}_{\hat{\mathbf{R}}_1}} =
\mathrm{tr}\!\left(\mathbf{\Delta}(\hat{\mathbf{R}}_1)^H \mathbf{\Lambda}(\hat{\mathbf{R}}_1)
\mathbf{\Delta}(\hat{\mathbf{R}}_1)\right).$$ -/
noncomputable def bayesianWaldTest {N K p q : ℕ} (S scaleMat : Matrix (Fin N) (Fin N) ℂ) (η : ℝ)
    (L : ℕ) (Φ : Matrix (Fin N) (Fin p) ℂ) (Υ : Matrix (Fin N) (Fin q) ℂ)
    (Z : Matrix (Fin N) (Fin K) ℂ) : ℂ :=
  condWaldGivenR (covMapH1 S scaleMat η L Φ Υ Z) Φ Υ Z

/-- Simplified $\mathbf{\Delta}(\hat{\mathbf{R}}_1)$ factor under $H_1$ (Appendix, line 891):
$$\mathbf{\Delta}(\hat{\mathbf{R}}_1) = \alpha \breve{\mathbf{\Phi}}^H
\mathbf{P}_{\breve{\mathbf{\Upsilon}}}^{\bot}\breve{\mathbf{Z}}.$$ -/
theorem deltaMat_covMapH1 {N K p q : ℕ} {S scaleMat : Matrix (Fin N) (Fin N) ℂ}
    (hS : S.PosSemidef) (hScale : scaleMat.PosDef) {η : ℝ} (hη : 0 < η) (L : ℕ)
    {Φ : Matrix (Fin N) (Fin p) ℂ} {Υ : Matrix (Fin N) (Fin q) ℂ}
    (hB : Function.Injective (Matrix.fromCols Φ Υ).mulVec) (Z : Matrix (Fin N) (Fin K) ℂ) :
    let M := priorScaleMat S scaleMat η
    let Φbreve := posDefInvSqrt M * Φ
    let Υbreve := posDefInvSqrt M * Υ
    let Zbreve := posDefInvSqrt M * Z
    let α : ℂ := ((η + (N : ℝ) + (L : ℝ) + (K : ℝ) : ℝ) : ℂ)
    deltaMat (covMapH1 S scaleMat η L Φ Υ Z) Φ Υ Z =
      α • (Φbreveᴴ * orthoProjPerp Υbreve * Zbreve) := by
  intro M Φbreve Υbreve Zbreve α
  have hM := priorScaleMat_posDef hS hScale hη
  have hR1 := covMapH1_posDef hS hScale hη L Φ Υ Z
  have hα_pos : 0 < η + (N : ℝ) + (L : ℝ) + (K : ℝ) := by positivity
  have hα_ne : α ≠ 0 := by dsimp only [α]; exact Complex.ofReal_ne_zero.mpr hα_pos.ne'
  set R1 := covMapH1 S scaleMat η L Φ Υ Z
  have hR1_Φ := covMapH1_inv_mul_signal hS hScale hη L hB Z
  have hR1_Υ := covMapH1_inv_mul_interference hS hScale hη L hB Z
  have hΦ_R1 : Φᴴ * R1⁻¹ = α • (Φᴴ * M⁻¹) := by
    calc Φᴴ * R1⁻¹ = (R1⁻¹ * Φ)ᴴ := by
          rw [Matrix.conjTranspose_mul, hR1.inv.isHermitian.eq]
      _ = (α • (M⁻¹ * Φ))ᴴ := by rw [hR1_Φ]
      _ = α • (Φᴴ * M⁻¹) := by
          have hstar : star α = α := by dsimp only [α]; simp
          rw [Matrix.conjTranspose_smul, hstar, Matrix.conjTranspose_mul, hM.inv.isHermitian.eq]
  have hΥ_R1 : Υᴴ * R1⁻¹ = α • (Υᴴ * M⁻¹) := by
    calc Υᴴ * R1⁻¹ = (R1⁻¹ * Υ)ᴴ := by
          rw [Matrix.conjTranspose_mul, hR1.inv.isHermitian.eq]
      _ = (α • (M⁻¹ * Υ))ᴴ := by rw [hR1_Υ]
      _ = α • (Υᴴ * M⁻¹) := by
          have hstar : star α = α := by dsimp only [α]; simp
          rw [Matrix.conjTranspose_smul, hstar, Matrix.conjTranspose_mul, hM.inv.isHermitian.eq]
  have hΦ_R1_Z : Φᴴ * R1⁻¹ * Z = α • (Φbreveᴴ * Zbreve) := by
    rw [hΦ_R1, Matrix.smul_mul, conjTranspose_posDefInvSqrt_mul hM Φ Z]
  have hΦ_R1_Υ : Φᴴ * R1⁻¹ * Υ = α • (Φbreveᴴ * Υbreve) := by
    rw [hΦ_R1, Matrix.smul_mul, conjTranspose_posDefInvSqrt_mul hM Φ Υ]
  have hΥ_R1_Υ : Υᴴ * R1⁻¹ * Υ = α • (Υbreveᴴ * Υbreve) := by
    rw [hΥ_R1, Matrix.smul_mul, conjTranspose_posDefInvSqrt_mul hM Υ Υ]
  have hΥ_R1_Z : Υᴴ * R1⁻¹ * Z = α • (Υbreveᴴ * Zbreve) := by
    rw [hΥ_R1, Matrix.smul_mul, conjTranspose_posDefInvSqrt_mul hM Υ Z]
  rw [deltaMat_def, Matrix.mul_sub]
  have hterm : Φᴴ * R1⁻¹ * (Υ * (Υᴴ * R1⁻¹ * Υ)⁻¹ * Υᴴ * R1⁻¹ * Z) =
      (Φᴴ * R1⁻¹ * Υ) * (Υᴴ * R1⁻¹ * Υ)⁻¹ * (Υᴴ * R1⁻¹ * Z) := by
    simp only [Matrix.mul_assoc]
  rw [hterm, hΦ_R1_Z, hΦ_R1_Υ, hΥ_R1_Υ, hΥ_R1_Z, matrix_inv_smul' α hα_ne]
  have hprod_α : (α • (Φbreveᴴ * Υbreve)) * (α⁻¹ • (Υbreveᴴ * Υbreve)⁻¹) *
      (α • (Υbreveᴴ * Zbreve)) =
      α • (Φbreveᴴ * Υbreve * (Υbreveᴴ * Υbreve)⁻¹ * Υbreveᴴ * Zbreve) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [← mul_assoc, mul_inv_cancel₀ hα_ne, one_mul]
    simp only [Matrix.mul_assoc]
  rw [hprod_α, ← smul_sub]
  congr 1
  rw [orthoProjPerp_def, orthoProj_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
  simp only [Matrix.mul_assoc]

/-- Simplified $\mathbf{\Lambda}(\hat{\mathbf{R}}_1)$ factor under $H_1$ (Appendix, line 891):
$$\mathbf{\Lambda}(\hat{\mathbf{R}}_1) = \alpha^{-1} \left(\breve{\mathbf{\Phi}}^H
\mathbf{P}_{\breve{\mathbf{\Upsilon}}}^{\bot}\breve{\mathbf{\Phi}}\right)^{-1}.$$ -/
theorem lambdaMat_covMapH1 {N K p q : ℕ} {S scaleMat : Matrix (Fin N) (Fin N) ℂ}
    (hS : S.PosSemidef) (hScale : scaleMat.PosDef) {η : ℝ} (hη : 0 < η) (L : ℕ)
    {Φ : Matrix (Fin N) (Fin p) ℂ} {Υ : Matrix (Fin N) (Fin q) ℂ}
    (hB : Function.Injective (Matrix.fromCols Φ Υ).mulVec) (Z : Matrix (Fin N) (Fin K) ℂ) :
    let M := priorScaleMat S scaleMat η
    let Φbreve := posDefInvSqrt M * Φ
    let Υbreve := posDefInvSqrt M * Υ
    let α : ℂ := ((η + (N : ℝ) + (L : ℝ) + (K : ℝ) : ℝ) : ℂ)
    lambdaMat (covMapH1 S scaleMat η L Φ Υ Z) Φ Υ =
      α⁻¹ • (Φbreveᴴ * orthoProjPerp Υbreve * Φbreve)⁻¹ := by
  intro M Φbreve Υbreve α
  have hM := priorScaleMat_posDef hS hScale hη
  have hR1 := covMapH1_posDef hS hScale hη L Φ Υ Z
  have hα_pos : 0 < η + (N : ℝ) + (L : ℝ) + (K : ℝ) := by positivity
  have hα_ne : α ≠ 0 := by dsimp only [α]; exact Complex.ofReal_ne_zero.mpr hα_pos.ne'
  set R1 := covMapH1 S scaleMat η L Φ Υ Z
  have hR1_Φ := covMapH1_inv_mul_signal hS hScale hη L hB Z
  have hR1_Υ := covMapH1_inv_mul_interference hS hScale hη L hB Z
  have hΦ_R1 : Φᴴ * R1⁻¹ = α • (Φᴴ * M⁻¹) := by
    calc Φᴴ * R1⁻¹ = (R1⁻¹ * Φ)ᴴ := by
          rw [Matrix.conjTranspose_mul, hR1.inv.isHermitian.eq]
      _ = (α • (M⁻¹ * Φ))ᴴ := by rw [hR1_Φ]
      _ = α • (Φᴴ * M⁻¹) := by
          have hstar : star α = α := by dsimp only [α]; simp
          rw [Matrix.conjTranspose_smul, hstar, Matrix.conjTranspose_mul, hM.inv.isHermitian.eq]
  have hΥ_R1 : Υᴴ * R1⁻¹ = α • (Υᴴ * M⁻¹) := by
    calc Υᴴ * R1⁻¹ = (R1⁻¹ * Υ)ᴴ := by
          rw [Matrix.conjTranspose_mul, hR1.inv.isHermitian.eq]
      _ = (α • (M⁻¹ * Υ))ᴴ := by rw [hR1_Υ]
      _ = α • (Υᴴ * M⁻¹) := by
          have hstar : star α = α := by dsimp only [α]; simp
          rw [Matrix.conjTranspose_smul, hstar, Matrix.conjTranspose_mul, hM.inv.isHermitian.eq]
  have hΦ_R1_Φ : Φᴴ * R1⁻¹ * Φ = α • (Φbreveᴴ * Φbreve) := by
    rw [hΦ_R1, Matrix.smul_mul, conjTranspose_posDefInvSqrt_mul hM Φ Φ]
  have hΦ_R1_Υ : Φᴴ * R1⁻¹ * Υ = α • (Φbreveᴴ * Υbreve) := by
    rw [hΦ_R1, Matrix.smul_mul, conjTranspose_posDefInvSqrt_mul hM Φ Υ]
  have hΥ_R1_Υ : Υᴴ * R1⁻¹ * Υ = α • (Υbreveᴴ * Υbreve) := by
    rw [hΥ_R1, Matrix.smul_mul, conjTranspose_posDefInvSqrt_mul hM Υ Υ]
  have hΥ_R1_Φ : Υᴴ * R1⁻¹ * Φ = α • (Υbreveᴴ * Φbreve) := by
    rw [hΥ_R1, Matrix.smul_mul, conjTranspose_posDefInvSqrt_mul hM Υ Φ]
  have hsub : Φᴴ * R1⁻¹ * Φ - Φᴴ * R1⁻¹ * Υ * (Υᴴ * R1⁻¹ * Υ)⁻¹ * Υᴴ * R1⁻¹ * Φ =
      α • (Φbreveᴴ * orthoProjPerp Υbreve * Φbreve) := by
    have hassoc : Φᴴ * R1⁻¹ * Υ * (Υᴴ * R1⁻¹ * Υ)⁻¹ * Υᴴ * R1⁻¹ * Φ =
        (Φᴴ * R1⁻¹ * Υ) * (Υᴴ * R1⁻¹ * Υ)⁻¹ * (Υᴴ * R1⁻¹ * Φ) := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, hΦ_R1_Φ, hΦ_R1_Υ, hΥ_R1_Υ, hΥ_R1_Φ, matrix_inv_smul' α hα_ne]
    have hprod_α : (α • (Φbreveᴴ * Υbreve)) * (α⁻¹ • (Υbreveᴴ * Υbreve)⁻¹) *
        (α • (Υbreveᴴ * Φbreve)) =
        α • (Φbreveᴴ * Υbreve * (Υbreveᴴ * Υbreve)⁻¹ * Υbreveᴴ * Φbreve) := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [← mul_assoc, mul_inv_cancel₀ hα_ne, one_mul]
      simp only [Matrix.mul_assoc]
    rw [hprod_α, ← smul_sub]
    congr 1
    rw [orthoProjPerp_def, orthoProj_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  rw [lambdaMat_def, hsub, matrix_inv_smul' α hα_ne]

/-- **Equivalence of the Bayesian Wald test and `B-2S-GLRT-I`** (Appendix, line 891):
$$t_{\text{B-Wald-I}} = (\eta + N + L + K) \, t_{\text{B-2S-GLRT-I}},$$
whenever $\mathbf{S} \succeq 0$, $\mathbf{\Sigma} \succ 0$, $\eta > 0$, and
$[\mathbf{\Phi}, \mathbf{\Upsilon}]$ has full column rank. Since $\eta + N + L + K > 0$
is data-independent, the two detectors produce identical decision thresholds. -/
theorem bayesianWaldTest_eq_smul_bTwoStepGlrtI {N K p q : ℕ}
    {S scaleMat : Matrix (Fin N) (Fin N) ℂ} (hS : S.PosSemidef) (hScale : scaleMat.PosDef)
    {η : ℝ} (hη : 0 < η) (L : ℕ) {Φ : Matrix (Fin N) (Fin p) ℂ}
    {Υ : Matrix (Fin N) (Fin q) ℂ} (hB : Function.Injective (Matrix.fromCols Φ Υ).mulVec)
    (Z : Matrix (Fin N) (Fin K) ℂ) :
    let α : ℂ := ((η + (N : ℝ) + (L : ℝ) + (K : ℝ) : ℝ) : ℂ)
    bayesianWaldTest S scaleMat η L Φ Υ Z = α * bTwoStepGlrtI S scaleMat η Φ Υ Z := by
  intro α
  have hM := priorScaleMat_posDef hS hScale hη
  have hR1 := covMapH1_posDef hS hScale hη L Φ Υ Z
  have hα_pos : 0 < η + (N : ℝ) + (L : ℝ) + (K : ℝ) := by positivity
  have hα_ne : α ≠ 0 := by dsimp only [α]; exact Complex.ofReal_ne_zero.mpr hα_pos.ne'
  dsimp only [bayesianWaldTest]
  rw [condWaldGivenR_eq_trace_delta_lambda hR1 hB Z,
    deltaMat_covMapH1 hS hScale hη L hB Z,
    lambdaMat_covMapH1 hS hScale hη L hB Z]
  set M := priorScaleMat S scaleMat η
  set Φbreve := posDefInvSqrt M * Φ
  set Υbreve := posDefInvSqrt M * Υ
  set Zbreve := posDefInvSqrt M * Z
  have hstar : star α = α := by dsimp only [α]; simp
  simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.trace_smul, smul_eq_mul]
  rw [hstar, ← mul_assoc (α : ℂ) α⁻¹ α, mul_inv_cancel₀ hα_ne, one_mul]
  congr 1
  have hadj : (Φbreveᴴ * orthoProjPerp Υbreve * Zbreve)ᴴ =
      Zbreveᴴ * orthoProjPerp Υbreve * Φbreve := by
    calc (Φbreveᴴ * orthoProjPerp Υbreve * Zbreve)ᴴ
        = Zbreveᴴ * (Φbreveᴴ * orthoProjPerp Υbreve)ᴴ := Matrix.conjTranspose_mul _ _
      _ = Zbreveᴴ * ((orthoProjPerp Υbreve)ᴴ * Φbreveᴴᴴ) := by
          congr 1; exact Matrix.conjTranspose_mul _ _
      _ = Zbreveᴴ * orthoProjPerp Υbreve * Φbreve := by
          rw [(isHermitian_orthoProjPerp Υbreve).eq, Matrix.conjTranspose_conjTranspose,
            Matrix.mul_assoc]
  rw [hadj, bTwoStepGlrtI_def, condRaoGivenR_def]
  dsimp only [M, Φbreve, Υbreve, Zbreve]
  simp only [Matrix.mul_assoc]

/-- Decision-threshold equivalence between `bayesianWaldTest` and `bTwoStepGlrtI`:
$\mathrm{Re}(t_{\text{B-Wald-I}}) \ge \gamma$ iff
$\mathrm{Re}(t_{\text{B-2S-GLRT-I}}) \ge \gamma / (\eta + N + L + K)$. -/
theorem bayesianWaldTest_ge_iff {N K p q : ℕ} {S scaleMat : Matrix (Fin N) (Fin N) ℂ}
    (hS : S.PosSemidef) (hScale : scaleMat.PosDef) {η : ℝ} (hη : 0 < η) (L : ℕ)
    {Φ : Matrix (Fin N) (Fin p) ℂ} {Υ : Matrix (Fin N) (Fin q) ℂ}
    (hB : Function.Injective (Matrix.fromCols Φ Υ).mulVec) (Z : Matrix (Fin N) (Fin K) ℂ)
    (γ : ℝ) :
    γ ≤ (bayesianWaldTest S scaleMat η L Φ Υ Z).re ↔
      γ / (η + (N : ℝ) + (L : ℝ) + (K : ℝ)) ≤ (bTwoStepGlrtI S scaleMat η Φ Υ Z).re := by
  have hα_pos : 0 < η + (N : ℝ) + (L : ℝ) + (K : ℝ) := by positivity
  rw [bayesianWaldTest_eq_smul_bTwoStepGlrtI hS hScale hη L hB Z]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [div_le_iff₀ hα_pos, mul_comm]

end BayesianWaldDerivation

end Papers.arxiv_2504_13235
