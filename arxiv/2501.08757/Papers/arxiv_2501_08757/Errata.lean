

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fasma Diele, Andrew L. Krause, Deborah
   Lacitignola, Carmela Marangi, Angela Monti, Edgardo Villar-Sepúlveda, "Transient Instability
   and Patterns of Reactivity in Diffusive-Chemotaxis Soil Carbon Dynamics", arXiv:2501.08757,
   https://arxiv.org/abs/2501.08757, DOI: https://doi.org/10.1007/s11538-025-01543-w. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08757.WeaklyNonlinear

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Statement Discrepancies and Machine-Checked Counterexamples

This module formalizes concrete counterexamples on `ChemotaxisPDE` and `MomosParameters`
witnessing seven statement discrepancies in `main_arxiv.tex`,
together with the corresponding sharp universal bounds and boundary classifications.

## Main declarations

- `Papers.arxiv_2501_08757.nonNormalityComplexWitness`,
  `Papers.arxiv_2501_08757.nonNormalityComplexWitness_def`,
  `Papers.arxiv_2501_08757.nonNormalityComplexConstEllWitness`,
  `Papers.arxiv_2501_08757.nonNormalityComplexConstEllWitness_def`,
  `Papers.arxiv_2501_08757.nonNormalityComplexWitness_nonNormality_mismatch`,
  `Papers.arxiv_2501_08757.nonNormalityComplexConstEllWitness_nonNormality_mismatch`.
- `Papers.arxiv_2501_08757.tendsto_amplificationEnvelope_atTop_zero_of_isHurwitzStable`,
  `Papers.arxiv_2501_08757.not_exists_hasDerivAt_amplificationEnvelope_tendsto_spectralAbscissa`,
  `Papers.arxiv_2501_08757.amplificationEnvelope_limit_atTop_momosBenchmark`,
  `Papers.arxiv_2501_08757.diagonalDampedWitness`,
  `Papers.arxiv_2501_08757.diagonalDampedWitness_def`,
  `Papers.arxiv_2501_08757.amplificationEnvelope_deriv_tendsto_zero_ne_spectralAbscissa`,
  `Papers.arxiv_2501_08757.tendsto_inv_mul_log_l2_opNorm_exp_nhdsLT`,
  `Papers.arxiv_2501_08757.not_tendsto_inv_mul_log_amplificationEnvelope_nhdsNE_momosBenchmark`.
- `Papers.arxiv_2501_08757.case3_eq_k2minimo2_unsatisfiable`,
  `Papers.arxiv_2501_08757.case2_quad_coeff_zero_boundary`.
- `Papers.arxiv_2501_08757.not_kreissConst_le_amplificationEnvelope_forall_nonneg`,
  `Papers.arxiv_2501_08757.not_kreissConst_le_amplificationEnvelope_momosBenchmark`,
  `Papers.arxiv_2501_08757.amplificationEnvelope_zero_lt_kreissConst_momosBenchmark`.
- `Papers.arxiv_2501_08757.ChemotaxisPDE.klikaChiComplexPrinted`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.klikaChiComplexPrinted_def`,
  `Papers.arxiv_2501_08757.klikaChiComplexPrinted_mismatch_witness`,
  `Papers.arxiv_2501_08757.klikaChiComplexPrinted_mismatch_constEll_witness`.
- `Papers.arxiv_2501_08757.momosCase2_threshold_reversal_counterexample`,
  `Papers.arxiv_2501_08757.momosBottomLeft_case2_not_case3`,
  `Papers.arxiv_2501_08757.momosCase3_printed_sqrt_gt_true`.
- `Papers.arxiv_2501_08757.momosBenchmark_zero_no_equilibrium`,
  `Papers.arxiv_2501_08757.momosBenchmark_subcritical_1d_witness`.

## Source correspondence

- `main_arxiv.tex`:
  - Section 3.1 (`\label{eq:non_normality}`, lines 307–313):
    `nonNormalityComplexWitness`, `nonNormalityComplexConstEllWitness`,
    `nonNormalityComplexWitness_nonNormality_mismatch`,
    `nonNormalityComplexConstEllWitness_nonNormality_mismatch`.
  - Section 3.2 (lines 325–333):
    `tendsto_amplificationEnvelope_atTop_zero_of_isHurwitzStable`,
    `not_exists_hasDerivAt_amplificationEnvelope_tendsto_spectralAbscissa`,
    `amplificationEnvelope_limit_atTop_momosBenchmark`,
    `diagonalDampedWitness`, `amplificationEnvelope_deriv_tendsto_zero_ne_spectralAbscissa`,
    `tendsto_inv_mul_log_l2_opNorm_exp_nhdsLT`,
    `not_tendsto_inv_mul_log_amplificationEnvelope_nhdsNE_momosBenchmark`.
  - Section 3.2 & Section 4.2 (`\label{eq:k2minimo2}`, `\label{eq_range_wave_react}`,
    `\label{prop_15}`, `\label{tab:k2_cases_clean}`, lines 412–417, 421–463, 772–819):
    `case3_eq_k2minimo2_unsatisfiable`, `case2_quad_coeff_zero_boundary`.
  - Section 3.3 (`\label{kreiss}`, lines 498–507):
    `not_kreissConst_le_amplificationEnvelope_forall_nonneg`,
    `not_kreissConst_le_amplificationEnvelope_momosBenchmark`,
    `amplificationEnvelope_zero_lt_kreissConst_momosBenchmark`.
  - Section 3.3 (lines 522–529):
    `ChemotaxisPDE.klikaChiComplexPrinted`,
    `klikaChiComplexPrinted_mismatch_witness`,
    `klikaChiComplexPrinted_mismatch_constEll_witness`.
  - Section 4 (lines 598, 601, 604, 614):
    `momosCase2_threshold_reversal_counterexample`, `momosBottomLeft_case2_not_case3`,
    `momosCase3_printed_sqrt_gt_true`.
  - Section 5 (`\label{Sec_continuation}`, line 930):
    `momosBenchmark_zero_no_equilibrium`, `momosBenchmark_subcritical_1d_witness`.
-/

@[expose] public section

noncomputable section

open Filter Matrix NormedSpace Set
open scoped Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2501_08757

/-! ### Private Helper Lemmas -/

private lemma reactJacobian_of_affine {P : ChemotaxisPDE} {u₀ v₀ a b c d : ℝ}
    (hf : ∀ u v : ℝ, P.f u v = a * u + b * v)
    (hg : ∀ u v : ℝ, P.g u v = c * u + d * v) :
    P.reactJacobian u₀ v₀ =
      Matrix.of fun i j ↦ match i, j with | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d := by
  have hfu : HasDerivAt (fun s : ℝ ↦ P.f s v₀) a u₀ := by
    have hfn : (fun s : ℝ ↦ P.f s v₀) = fun s ↦ a * s + b * v₀ := funext fun s ↦ hf s v₀
    rw [hfn]
    exact (((hasDerivAt_id u₀).const_mul a).add (hasDerivAt_const u₀ (b * v₀))).congr_deriv
      (by ring)
  have hfv : HasDerivAt (fun t : ℝ ↦ P.f u₀ t) b v₀ := by
    have hfn : (fun t : ℝ ↦ P.f u₀ t) = fun t ↦ a * u₀ + b * t := funext fun t ↦ hf u₀ t
    rw [hfn]
    exact ((hasDerivAt_const v₀ (a * u₀)).add ((hasDerivAt_id v₀).const_mul b)).congr_deriv
      (by ring)
  have hgu : HasDerivAt (fun s : ℝ ↦ P.g s v₀) c u₀ := by
    have hfn : (fun s : ℝ ↦ P.g s v₀) = fun s ↦ c * s + d * v₀ := funext fun s ↦ hg s v₀
    rw [hfn]
    exact (((hasDerivAt_id u₀).const_mul c).add (hasDerivAt_const u₀ (d * v₀))).congr_deriv
      (by ring)
  have hgv : HasDerivAt (fun t : ℝ ↦ P.g u₀ t) d v₀ := by
    have hfn : (fun t : ℝ ↦ P.g u₀ t) = fun t ↦ c * u₀ + d * t := funext fun t ↦ hg u₀ t
    rw [hfn]
    exact ((hasDerivAt_const v₀ (c * u₀)).add ((hasDerivAt_id v₀).const_mul d)).congr_deriv
      (by ring)
  exact ChemotaxisPDE.reactJacobian_eq_of_hasDerivAt hfu hfv hgu hgv

private lemma rawEigvec_norm_prod_of_disc_neg {P : ChemotaxisPDE} {u₀ v₀ k2 : ℝ}
    (hdisc : P.modeDiscriminant u₀ v₀ k2 < 0)
    (hdiff : P.modeJacobian u₀ v₀ k2 0 0 - P.modeJacobian u₀ v₀ k2 1 1 = 0)
    (hc : P.modeJacobian u₀ v₀ k2 1 0 = 1) :
    ‖P.rawEigvecPlus u₀ v₀ k2‖ * ‖P.rawEigvecMinus u₀ v₀ k2‖ =
      4 - P.modeDiscriminant u₀ v₀ k2 := by
  have hsq_r : Real.sqrt (-P.modeDiscriminant u₀ v₀ k2) ^ 2 = -P.modeDiscriminant u₀ v₀ k2 :=
    Real.sq_sqrt (by linarith)
  have hp_sq : ‖P.rawEigvecPlus u₀ v₀ k2‖ ^ 2 = 4 - P.modeDiscriminant u₀ v₀ k2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      ChemotaxisPDE.rawEigvecPlus_ofLp_zero, ChemotaxisPDE.rawEigvecPlus_ofLp_one,
      ChemotaxisPDE.modeEigSqrt_of_neg hdisc, hdiff, hc]
    simp [hsq_r]
    ring
  have hm_sq : ‖P.rawEigvecMinus u₀ v₀ k2‖ ^ 2 = 4 - P.modeDiscriminant u₀ v₀ k2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      ChemotaxisPDE.rawEigvecMinus_ofLp_zero, ChemotaxisPDE.rawEigvecMinus_ofLp_one,
      ChemotaxisPDE.modeEigSqrt_of_neg hdisc, hdiff, hc]
    simp [hsq_r]
    ring
  have hsq : (‖P.rawEigvecPlus u₀ v₀ k2‖ * ‖P.rawEigvecMinus u₀ v₀ k2‖) ^ 2 =
      (4 - P.modeDiscriminant u₀ v₀ k2) ^ 2 := by
    rw [mul_pow, hp_sq, hm_sq, sq]
  exact (sq_eq_sq₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by linarith)).mp hsq

/-! ### 1. Complex-Eigenvalue Non-Normality Formula Mismatch -/

/-- Witness `ChemotaxisPDE` with linear kinetics (`f(u,v) = -u - 3v`, `g(u,v) = u - v`) and
linear chemotactic response `ℓ = id`, having complex eigenvalues at `(u₀, v₀, k²) = (0, 0, 1)`. -/
def nonNormalityComplexWitness : ChemotaxisPDE :=
  ⟨1, 1, 1, (fun u v ↦ -u - 3 * v), (fun u v ↦ u - v), id⟩

theorem nonNormalityComplexWitness_def :
    nonNormalityComplexWitness = ⟨1, 1, 1, (fun u v ↦ -u - 3 * v), (fun u v ↦ u - v), id⟩ := by
  rfl

/-- Constant-response chemotaxis witness (`f(u,v) = -u - 3v`, `g(u,v) = u - v`, `ℓ ≡ 1`) with
active chemotactic coupling `β ℓ(0) = 1` at `(u₀, v₀, k²) = (0, 0, 1)`. -/
def nonNormalityComplexConstEllWitness : ChemotaxisPDE :=
  ⟨1, 1, 1, (fun u v ↦ -u - 3 * v), (fun u v ↦ u - v), fun _ ↦ 1⟩

theorem nonNormalityComplexConstEllWitness_def :
    nonNormalityComplexConstEllWitness =
      ⟨1, 1, 1, (fun u v ↦ -u - 3 * v), (fun u v ↦ u - v), fun _ ↦ 1⟩ := by
  rfl

/-- On `nonNormalityComplexWitness` at `(0, 0, 1)`, all standing positivity, equilibrium,
homogeneous stability, and Hurwitz stability hypotheses hold with distinct complex eigenvalues
(`modeDiscriminant = -12 < 0`), while `eigvecOrthogonality = √3 / 2 < 1`,
`nonNormalityFormula = √3 > 1`, and the unnormalized eigenvector norm product `16` disagrees with
the real-eigenvalue denominator formula `8`. -/
theorem nonNormalityComplexWitness_nonNormality_mismatch :
    let P := nonNormalityComplexWitness
    P.HasPosParams ∧
      P.IsEquilibrium 0 0 ∧
      P.IsHomogStable 0 0 ∧
      (P.modeJacobian 0 0 1).IsHurwitzStable ∧
      P.reactJacobian 0 0 1 0 ≠ 0 ∧
      P.modeDiscriminant 0 0 1 = -12 ∧
      P.modeDiscriminant 0 0 1 < 0 ∧
      P.eigvecOrthogonality 0 0 1 = Real.sqrt 3 / 2 ∧
      P.eigvecOrthogonality 0 0 1 < 1 ∧
      P.nonNormalityFormula 0 0 1 = Real.sqrt 3 ∧
      1 < P.nonNormalityFormula 0 0 1 ∧
      P.eigvecOrthogonality 0 0 1 ≠ P.nonNormalityFormula 0 0 1 ∧
      ‖P.rawEigvecPlus 0 0 1‖ * ‖P.rawEigvecMinus 0 0 1‖ ≠
        4 * |P.reactJacobian 0 0 1 0| *
          Real.sqrt ((P.reactJacobian 0 0 0 0 - P.reactJacobian 0 0 1 1 +
              1 * (P.Dv - P.Du)) ^ 2 +
            (P.reactJacobian 0 0 1 0 + P.reactJacobian 0 0 0 1 + 1 * (P.beta * P.ell 0)) ^ 2) := by
  intro P
  have hJ0 : P.reactJacobian 0 0 =
      Matrix.of fun i j ↦ match i, j with | 0, 0 => -1 | 0, 1 => -3 | 1, 0 => 1 | 1, 1 => -1 :=
    reactJacobian_of_affine (fun u v ↦ by simp [P, nonNormalityComplexWitness]; ring)
      (fun u v ↦ by simp [P, nonNormalityComplexWitness]; ring)
  have h00 : P.reactJacobian 0 0 0 0 = -1 := by rw [hJ0]; rfl
  have h01 : P.reactJacobian 0 0 0 1 = -3 := by rw [hJ0]; rfl
  have h10 : P.reactJacobian 0 0 1 0 = 1 := by rw [hJ0]; rfl
  have h11 : P.reactJacobian 0 0 1 1 = -1 := by rw [hJ0]; rfl
  have hDu : P.Du = 1 := rfl
  have hDv : P.Dv = 1 := rfl
  have hbeta : P.beta = 1 := rfl
  have hell0 : P.ell 0 = 0 := rfl
  have hpos : P.HasPosParams := by
    rw [ChemotaxisPDE.hasPosParams_iff, hDu, hDv, hbeta]; norm_num
  have heq : P.IsEquilibrium 0 0 := by
    rw [ChemotaxisPDE.isEquilibrium_iff]; simp [P, nonNormalityComplexWitness]
  have hstab : P.IsHomogStable 0 0 := by
    rw [ChemotaxisPDE.isHomogStable_iff, h00, h01, h10, h11]; norm_num
  have hhur : (P.modeJacobian 0 0 1).IsHurwitzStable := by
    rw [ChemotaxisPDE.modeJacobian_isHurwitzStable_iff hstab (by rw [hDu]; norm_num)
      (by rw [hDv]; norm_num) zero_le_one, ChemotaxisPDE.dispersionPoly_def,
      ChemotaxisPDE.dispersionA_def, Matrix.det_fin_two, hDu, hDv, hbeta, hell0,
      h00, h01, h10, h11]
    norm_num
  have hdisc : P.modeDiscriminant 0 0 1 = -12 := by
    rw [ChemotaxisPDE.modeDiscriminant_eq, h00, h01, h10, h11, hDu, hDv, hbeta, hell0]
    norm_num
  have hdisc_neg : P.modeDiscriminant 0 0 1 < 0 := by linarith
  have hdelta : P.eigvecOrthogonality 0 0 1 = Real.sqrt 3 / 2 := by
    rw [ChemotaxisPDE.eigvecOrthogonality_complex_eq hdisc_neg, hdisc, h01, h10, hbeta, hell0]
    have h12 : Real.sqrt (-(-12 : ℝ)) = 2 * Real.sqrt 3 := by
      rw [show -(-12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    rw [h12]
    ring
  have hdelta_lt : P.eigvecOrthogonality 0 0 1 < 1 := by
    rw [hdelta]
    have hs : Real.sqrt 3 < 2 := by
      have : Real.sqrt 3 ^ 2 < 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      exact (sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp this
    linarith
  have hform : P.nonNormalityFormula 0 0 1 = Real.sqrt 3 := by
    rw [ChemotaxisPDE.nonNormalityFormula_def, hdisc, h00, h01, h10, h11, hDu, hDv, hbeta, hell0]
    norm_num
  have hform_gt : 1 < P.nonNormalityFormula 0 0 1 := by
    rw [hform]
    have : (1 : ℝ) ^ 2 < Real.sqrt 3 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    exact (sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp this
  have hprod : ‖P.rawEigvecPlus 0 0 1‖ * ‖P.rawEigvecMinus 0 0 1‖ = 16 := by
    have hdiff : P.modeJacobian 0 0 1 0 0 - P.modeJacobian 0 0 1 1 1 = 0 := by
      simp [h00, h11, hDu, hDv]
    have hc : P.modeJacobian 0 0 1 1 0 = 1 := by simp [h10]
    rw [rawEigvec_norm_prod_of_disc_neg hdisc_neg hdiff hc, hdisc]
    norm_num
  have hrhs : 4 * |P.reactJacobian 0 0 1 0| *
      Real.sqrt ((P.reactJacobian 0 0 0 0 - P.reactJacobian 0 0 1 1 + 1 * (P.Dv - P.Du)) ^ 2 +
        (P.reactJacobian 0 0 1 0 + P.reactJacobian 0 0 0 1 + 1 * (P.beta * P.ell 0)) ^ 2) = 8 := by
    rw [h00, h01, h10, h11, hDu, hDv, hbeta, hell0]
    norm_num [show Real.sqrt (4 : ℝ) = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  refine ⟨hpos, heq, hstab, hhur, by rw [h10]; norm_num, hdisc, hdisc_neg,
    hdelta, hdelta_lt, hform, hform_gt, by linarith, by rw [hprod, hrhs]; norm_num⟩

/-- On `nonNormalityComplexConstEllWitness` (`ℓ ≡ 1`) at `(0, 0, 1)`, all standing positivity,
equilibrium, homogeneous stability, and Hurwitz stability hypotheses hold with distinct complex
eigenvalues `modeDiscriminant = -8 < 0`, while `eigvecOrthogonality = 2 √2 / 3 < 1`,
`nonNormalityFormula = 2 √2 > 1`, and the unnormalized eigenvector norm product `12` disagrees with
the real-eigenvalue denominator formula `4`. -/
theorem nonNormalityComplexConstEllWitness_nonNormality_mismatch :
    let P := nonNormalityComplexConstEllWitness
    P.HasPosParams ∧
      P.IsEquilibrium 0 0 ∧
      P.IsHomogStable 0 0 ∧
      (P.modeJacobian 0 0 1).IsHurwitzStable ∧
      P.reactJacobian 0 0 1 0 ≠ 0 ∧
      P.modeDiscriminant 0 0 1 = -8 ∧
      P.modeDiscriminant 0 0 1 < 0 ∧
      P.eigvecOrthogonality 0 0 1 = 2 * Real.sqrt 2 / 3 ∧
      P.eigvecOrthogonality 0 0 1 < 1 ∧
      P.nonNormalityFormula 0 0 1 = 2 * Real.sqrt 2 ∧
      1 < P.nonNormalityFormula 0 0 1 ∧
      P.eigvecOrthogonality 0 0 1 ≠ P.nonNormalityFormula 0 0 1 ∧
      ‖P.rawEigvecPlus 0 0 1‖ * ‖P.rawEigvecMinus 0 0 1‖ ≠
        4 * |P.reactJacobian 0 0 1 0| *
          Real.sqrt ((P.reactJacobian 0 0 0 0 - P.reactJacobian 0 0 1 1 +
              1 * (P.Dv - P.Du)) ^ 2 +
            (P.reactJacobian 0 0 1 0 + P.reactJacobian 0 0 0 1 + 1 * (P.beta * P.ell 0)) ^ 2) := by
  intro P
  have hJ0 : P.reactJacobian 0 0 =
      Matrix.of fun i j ↦ match i, j with | 0, 0 => -1 | 0, 1 => -3 | 1, 0 => 1 | 1, 1 => -1 :=
    reactJacobian_of_affine (fun u v ↦ by simp [P, nonNormalityComplexConstEllWitness]; ring)
      (fun u v ↦ by simp [P, nonNormalityComplexConstEllWitness]; ring)
  have h00 : P.reactJacobian 0 0 0 0 = -1 := by rw [hJ0]; rfl
  have h01 : P.reactJacobian 0 0 0 1 = -3 := by rw [hJ0]; rfl
  have h10 : P.reactJacobian 0 0 1 0 = 1 := by rw [hJ0]; rfl
  have h11 : P.reactJacobian 0 0 1 1 = -1 := by rw [hJ0]; rfl
  have hDu : P.Du = 1 := rfl
  have hDv : P.Dv = 1 := rfl
  have hbeta : P.beta = 1 := rfl
  have hell0 : P.ell 0 = 1 := rfl
  have hpos : P.HasPosParams := by
    rw [ChemotaxisPDE.hasPosParams_iff, hDu, hDv, hbeta]; norm_num
  have heq : P.IsEquilibrium 0 0 := by
    rw [ChemotaxisPDE.isEquilibrium_iff]; simp [P, nonNormalityComplexConstEllWitness]
  have hstab : P.IsHomogStable 0 0 := by
    rw [ChemotaxisPDE.isHomogStable_iff, h00, h01, h10, h11]; norm_num
  have hhur : (P.modeJacobian 0 0 1).IsHurwitzStable := by
    rw [ChemotaxisPDE.modeJacobian_isHurwitzStable_iff hstab (by rw [hDu]; norm_num)
      (by rw [hDv]; norm_num) zero_le_one, ChemotaxisPDE.dispersionPoly_def,
      ChemotaxisPDE.dispersionA_def, Matrix.det_fin_two, hDu, hDv, hbeta, hell0,
      h00, h01, h10, h11]
    norm_num
  have hdisc : P.modeDiscriminant 0 0 1 = -8 := by
    rw [ChemotaxisPDE.modeDiscriminant_eq, h00, h01, h10, h11, hDu, hDv, hbeta, hell0]
    norm_num
  have hdisc_neg : P.modeDiscriminant 0 0 1 < 0 := by linarith
  have h8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hdelta : P.eigvecOrthogonality 0 0 1 = 2 * Real.sqrt 2 / 3 := by
    rw [ChemotaxisPDE.eigvecOrthogonality_complex_eq hdisc_neg, hdisc, h01, h10, hbeta, hell0]
    norm_num [h8]
  have hdelta_lt : P.eigvecOrthogonality 0 0 1 < 1 := by
    rw [hdelta]
    have hs : (2 * Real.sqrt 2) ^ 2 < 3 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hlt := (sq_lt_sq₀ (by positivity) (by norm_num)).mp hs
    linarith
  have hform : P.nonNormalityFormula 0 0 1 = 2 * Real.sqrt 2 := by
    rw [ChemotaxisPDE.nonNormalityFormula_def, hdisc, h00, h01, h10, h11, hDu, hDv, hbeta, hell0]
    norm_num [h8]
  have hform_gt : 1 < P.nonNormalityFormula 0 0 1 := by
    rw [hform]
    have hs : (1 : ℝ) ^ 2 < (2 * Real.sqrt 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    exact (sq_lt_sq₀ (by norm_num) (by positivity)).mp hs
  have hprod : ‖P.rawEigvecPlus 0 0 1‖ * ‖P.rawEigvecMinus 0 0 1‖ = 12 := by
    have hdiff : P.modeJacobian 0 0 1 0 0 - P.modeJacobian 0 0 1 1 1 = 0 := by
      simp [h00, h11, hDu, hDv]
    have hc : P.modeJacobian 0 0 1 1 0 = 1 := by simp [h10]
    rw [rawEigvec_norm_prod_of_disc_neg hdisc_neg hdiff hc, hdisc]
    norm_num
  have hrhs : 4 * |P.reactJacobian 0 0 1 0| *
      Real.sqrt ((P.reactJacobian 0 0 0 0 - P.reactJacobian 0 0 1 1 + 1 * (P.Dv - P.Du)) ^ 2 +
        (P.reactJacobian 0 0 1 0 + P.reactJacobian 0 0 0 1 + 1 * (P.beta * P.ell 0)) ^ 2) = 4 := by
    rw [h00, h01, h10, h11, hDu, hDv, hbeta, hell0]
    norm_num
  refine ⟨hpos, heq, hstab, hhur, by rw [h10]; norm_num, hdisc, hdisc_neg,
    hdelta, hdelta_lt, hform, hform_gt, by linarith, by rw [hprod, hrhs]; norm_num⟩

/-! ### 2. Asymptotic (`t → ∞`) and Two-Sided Initial (`t → 0`) Limits of `ρ_k(t)` -/

/-- For any Hurwitz-stable Fourier mode `J_k`, the amplification envelope `ρ_k(t)` decays to `0`
as `t → +∞`. -/
theorem tendsto_amplificationEnvelope_atTop_zero_of_isHurwitzStable
    (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ)
    (hJ : (P.modeJacobian u₀ v₀ k2).IsHurwitzStable) :
    Tendsto (P.amplificationEnvelope u₀ v₀ k2) atTop (𝓝 0) := by
  have hα : (P.modeJacobian u₀ v₀ k2).spectralAbscissa < 0 :=
    (Matrix.isHurwitzStable_iff_spectralAbscissa_lt_zero _).mp hJ
  have hlog := P.tendsto_inv_mul_log_amplificationEnvelope_atTop u₀ v₀ k2
  have hev_log : ∀ᶠ t : ℝ in atTop,
      t⁻¹ * Real.log (P.amplificationEnvelope u₀ v₀ k2 t) <
        (P.modeJacobian u₀ v₀ k2).spectralAbscissa / 2 :=
    hlog.eventually (Iio_mem_nhds (by linarith))
  have hev_upper : ∀ᶠ t : ℝ in atTop,
      P.amplificationEnvelope u₀ v₀ k2 t ≤
        Real.exp (((P.modeJacobian u₀ v₀ k2).spectralAbscissa / 2) * t) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hev_log] with t ht hlt
    have hbr := (P.amplificationEnvelope_bracket u₀ v₀ k2 ht.le).1
    have hpos : 0 < P.amplificationEnvelope u₀ v₀ k2 t := (Real.exp_pos _).trans_le hbr
    have hlog_lt : Real.log (P.amplificationEnvelope u₀ v₀ k2 t) <
        ((P.modeJacobian u₀ v₀ k2).spectralAbscissa / 2) * t := by
      have hm := mul_lt_mul_of_pos_left hlt ht
      rw [mul_inv_cancel_left₀ ht.ne'] at hm
      linarith
    have hexp := Real.exp_lt_exp.mpr hlog_lt
    rw [Real.exp_log hpos] at hexp
    exact hexp.le
  have hexp_lim : Tendsto
      (fun t : ℝ ↦ Real.exp (((P.modeJacobian u₀ v₀ k2).spectralAbscissa / 2) * t))
      atTop (𝓝 0) := by
    have hneg : 0 < -(P.modeJacobian u₀ v₀ k2).spectralAbscissa / 2 := by linarith
    have heq : (fun t : ℝ ↦ Real.exp (((P.modeJacobian u₀ v₀ k2).spectralAbscissa / 2) * t)) =
        fun t ↦ Real.exp (-((-(P.modeJacobian u₀ v₀ k2).spectralAbscissa / 2) * t)) := by
      ext t; ring_nf
    rw [heq]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hneg)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_lim
    (Eventually.of_forall (P.amplificationEnvelope_nonneg u₀ v₀ k2)) hev_upper

/-- For any Hurwitz-stable mode `J_k`, no function `f'` eventually representing the derivative
`dρ_k/dt` can converge to the spectral abscissa `α(J_k) < 0` as `t → +∞`. -/
theorem not_exists_hasDerivAt_amplificationEnvelope_tendsto_spectralAbscissa
    (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ)
    (hJ : (P.modeJacobian u₀ v₀ k2).IsHurwitzStable) :
    ¬ ∃ f' : ℝ → ℝ,
      (∀ᶠ t : ℝ in atTop, HasDerivAt (P.amplificationEnvelope u₀ v₀ k2) (f' t) t) ∧
      Tendsto f' atTop (𝓝 (P.modeJacobian u₀ v₀ k2).spectralAbscissa) := by
  rintro ⟨f', hderiv, hlim⟩
  have hα : (P.modeJacobian u₀ v₀ k2).spectralAbscissa < 0 :=
    (Matrix.isHurwitzStable_iff_spectralAbscissa_lt_zero _).mp hJ
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp hderiv
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp
    (hlim.eventually (Iic_mem_nhds (by linarith :
      (P.modeJacobian u₀ v₀ k2).spectralAbscissa <
        (P.modeJacobian u₀ v₀ k2).spectralAbscissa / 2)))
  set T : ℝ := max T₁ T₂
  have hT_ge1 : T₁ ≤ T := le_max_left _ _
  have hT_ge2 : T₂ ≤ T := le_max_right _ _
  set ρ := P.amplificationEnvelope u₀ v₀ k2
  have hpos_neg : 0 < -(P.modeJacobian u₀ v₀ k2).spectralAbscissa := neg_pos.mpr hα
  have hρT_nn : 0 ≤ ρ T := P.amplificationEnvelope_nonneg u₀ v₀ k2 T
  set t₁ : ℝ := T + 2 * (ρ T + 1) / -(P.modeJacobian u₀ v₀ k2).spectralAbscissa
  have ht₁_gt : T < t₁ := by
    have hstep : 0 < 2 * (ρ T + 1) / -(P.modeJacobian u₀ v₀ k2).spectralAbscissa := by positivity
    dsimp only [t₁]
    linarith
  have hcont : ContinuousOn ρ (Icc T t₁) := fun s hs ↦
    (hT₁ s (hT_ge1.trans hs.1)).continuousAt.continuousWithinAt
  have hdiff : ∀ s ∈ Ioo T t₁, HasDerivAt ρ (f' s) s := fun s hs ↦
    hT₁ s (hT_ge1.trans hs.1.le)
  obtain ⟨c, hc_mem, hslope⟩ := exists_hasDerivAt_eq_slope ρ f' ht₁_gt hcont hdiff
  have hc_le : f' c ≤ (P.modeJacobian u₀ v₀ k2).spectralAbscissa / 2 :=
    hT₂ c (hT_ge2.trans hc_mem.1.le)
  have hsub_pos : 0 < t₁ - T := sub_pos.mpr ht₁_gt
  have hρt₁_le : ρ t₁ ≤ ρ T + ((P.modeJacobian u₀ v₀ k2).spectralAbscissa / 2) * (t₁ - T) := by
    have hmul := mul_le_mul_of_nonneg_right (hslope.symm ▸ hc_le) hsub_pos.le
    rw [div_mul_cancel₀ _ hsub_pos.ne'] at hmul
    linarith
  have hprod_eq : ((P.modeJacobian u₀ v₀ k2).spectralAbscissa / 2) * (t₁ - T) = -(ρ T + 1) := by
    have hsub_eq : t₁ - T = 2 * (ρ T + 1) / -(P.modeJacobian u₀ v₀ k2).spectralAbscissa := by
      dsimp only [t₁]; ring
    rw [hsub_eq]
    field_simp [hα.ne]
  have hρt₁_neg : ρ t₁ < 0 := by linarith
  exact (P.amplificationEnvelope_nonneg u₀ v₀ k2 t₁).not_gt hρt₁_neg

/-- Specialization of the `t → ∞` amplification-envelope limit and non-convergence of derivatives
to `momosBenchmark (1 / 20) (1 / 2)` at `k2 = 1`. -/
theorem amplificationEnvelope_limit_atTop_momosBenchmark :
    let M := MomosParameters.momosBenchmark (1 / 20) (1 / 2)
    let P := M.toChemotaxisPDE
    (P.modeJacobian M.posEquilibU M.posEquilibV 1).IsHurwitzStable ∧
      Tendsto (P.amplificationEnvelope M.posEquilibU M.posEquilibV 1) atTop (𝓝 0) ∧
      ¬ ∃ f' : ℝ → ℝ,
        (∀ᶠ t : ℝ in atTop,
          HasDerivAt (P.amplificationEnvelope M.posEquilibU M.posEquilibV 1) (f' t) t) ∧
        Tendsto f' atTop
          (𝓝 (P.modeJacobian M.posEquilibU M.posEquilibV 1).spectralAbscissa) := by
  intro M P
  have hJ : (P.modeJacobian M.posEquilibU M.posEquilibV 1).IsHurwitzStable :=
    momosParameters_nonvacuous_intended.2.2.2.2.2.2.1 1 zero_le_one
  exact ⟨hJ,
    tendsto_amplificationEnvelope_atTop_zero_of_isHurwitzStable P M.posEquilibU M.posEquilibV 1 hJ,
    not_exists_hasDerivAt_amplificationEnvelope_tendsto_spectralAbscissa
      P M.posEquilibU M.posEquilibV 1 hJ⟩

/-- Concrete diagonal Hurwitz-stable `ChemotaxisPDE` witness (`Du = 1, Dv = 1, β = 1`,
`f(u,v) = -u`, `g(u,v) = -2v`, `ℓ = id`) exhibiting exact exponential decay `e^{-2t}` for `t ≥ 0`
at `k2 = 1`. -/
def diagonalDampedWitness : ChemotaxisPDE :=
  ⟨1, 1, 1, (fun u _ ↦ -u), (fun _ v ↦ -2 * v), id⟩

theorem diagonalDampedWitness_def :
    diagonalDampedWitness = ⟨1, 1, 1, (fun u _ ↦ -u), (fun _ v ↦ -2 * v), id⟩ := by rfl

/-- On `diagonalDampedWitness` at `(0, 0, 1)`, `P` satisfies `HasPosParams`, `IsEquilibrium 0 0`,
and `IsHomogStable 0 0`; its amplification envelope satisfies
`HasDerivAt (P.amplificationEnvelope 0 0 1) (-2 * Real.exp (-2 * t)) t` for all `t > 0`, so
`deriv (P.amplificationEnvelope 0 0 1) → 0` as `t → ∞`, whereas `spectralAbscissa = -2 ≠ 0`. -/
theorem amplificationEnvelope_deriv_tendsto_zero_ne_spectralAbscissa :
    let P := diagonalDampedWitness
    P.HasPosParams ∧
      P.IsEquilibrium 0 0 ∧
      P.IsHomogStable 0 0 ∧
      (∀ t : ℝ, 0 < t →
        HasDerivAt (P.amplificationEnvelope 0 0 1) (-2 * Real.exp (-2 * t)) t) ∧
      Tendsto (deriv (P.amplificationEnvelope 0 0 1)) atTop (𝓝 0) ∧
      (P.modeJacobian 0 0 1).spectralAbscissa = -2 ∧
      (P.modeJacobian 0 0 1).spectralAbscissa ≠ 0 := by
  intro P
  have hJ0 : P.reactJacobian 0 0 =
      Matrix.of fun i j ↦ match i, j with | 0, 0 => -1 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => -2 :=
    reactJacobian_of_affine (fun u v ↦ by simp [P, diagonalDampedWitness])
      (fun u v ↦ by simp [P, diagonalDampedWitness])
  have h00 : P.reactJacobian 0 0 0 0 = -1 := by rw [hJ0]; rfl
  have h01 : P.reactJacobian 0 0 0 1 = 0 := by rw [hJ0]; rfl
  have h10 : P.reactJacobian 0 0 1 0 = 0 := by rw [hJ0]; rfl
  have h11 : P.reactJacobian 0 0 1 1 = -2 := by rw [hJ0]; rfl
  have hDu : P.Du = 1 := rfl
  have hDv : P.Dv = 1 := rfl
  have hbeta : P.beta = 1 := rfl
  have hell0 : P.ell 0 = 0 := rfl
  have hpos : P.HasPosParams := by
    rw [ChemotaxisPDE.hasPosParams_iff, hDu, hDv, hbeta]; norm_num
  have heq : P.IsEquilibrium 0 0 := by
    rw [ChemotaxisPDE.isEquilibrium_iff]; simp [P, diagonalDampedWitness]
  have hstab : P.IsHomogStable 0 0 := by
    rw [ChemotaxisPDE.isHomogStable_iff, h00, h01, h10, h11]; norm_num
  have hJ1 : P.modeJacobian 0 0 1 = Matrix.diagonal ![-2, -3] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [h00, h01, h10, h11, hDu, hDv, hbeta, hell0, Matrix.diagonal] <;> norm_num
  have hamp_eq : ∀ t : ℝ, 0 ≤ t → P.amplificationEnvelope 0 0 1 t = Real.exp (-2 * t) := by
    intro t ht
    rw [ChemotaxisPDE.amplificationEnvelope_def, hJ1]
    have hsmul : t • Matrix.diagonal ![-2, -3] = Matrix.diagonal ![-2 * t, -3 * t] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
    have hexp_vec :
        NormedSpace.exp ![-2 * t, -3 * t] = ![Real.exp (-2 * t), Real.exp (-3 * t)] := by
      ext i; fin_cases i <;> simp [Real.exp_eq_exp_ℝ]
    rw [hsmul, Matrix.exp_diagonal, hexp_vec, Matrix.l2_opNorm_diagonal]
    have h0 : ‖![Real.exp (-2 * t), Real.exp (-3 * t)] 0‖ = Real.exp (-2 * t) := by
      simp [Real.norm_of_nonneg (Real.exp_pos _).le]
    have h1 : ‖![Real.exp (-2 * t), Real.exp (-3 * t)] 1‖ = Real.exp (-3 * t) := by
      simp [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg (Real.exp_pos _).le, Fin.forall_fin_two]
      exact ⟨h0.le, h1.le.trans (Real.exp_le_exp.mpr (by linarith))⟩
    · calc Real.exp (-2 * t)
        _ = ‖![Real.exp (-2 * t), Real.exp (-3 * t)] 0‖ := h0.symm
        _ ≤ ‖![Real.exp (-2 * t), Real.exp (-3 * t)]‖ := norm_le_pi_norm _ 0
  have hderiv : ∀ t : ℝ, 0 < t →
      HasDerivAt (P.amplificationEnvelope 0 0 1) (-2 * Real.exp (-2 * t)) t := by
    intro t ht
    have hhd : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-2 : ℝ)).exp
    refine hhd.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_Ioi.mem_nhds ht)] with s hs
    exact hamp_eq s (le_of_lt hs)
  have hderiv_lim : Tendsto (deriv (P.amplificationEnvelope 0 0 1)) atTop (𝓝 0) := by
    have hev :
        deriv (P.amplificationEnvelope 0 0 1) =ᶠ[atTop] fun t : ℝ ↦ -2 * Real.exp (-2 * t) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact (hderiv t ht).deriv
    refine Tendsto.congr' hev.symm ?_
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(2 * t))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (by norm_num))
    simpa [mul_zero, neg_mul] using (tendsto_const_nhds (x := (-2 : ℝ))).mul hexp
  have hsa : (P.modeJacobian 0 0 1).spectralAbscissa = -2 := by
    have hdisc : P.modeDiscriminant 0 0 1 = 1 := by
      rw [ChemotaxisPDE.modeDiscriminant_eq, h00, h01, h10, h11, hDu, hDv, hbeta, hell0]; norm_num
    rw [ChemotaxisPDE.spectralAbscissa_modeJacobian_eq,
      ChemotaxisPDE.eigenvaluePlus_re_of_disc_nonneg (by rw [hdisc]; norm_num),
      hdisc, Real.sqrt_one, ChemotaxisPDE.modeJacobian_trace, h00, h11, hDu, hDv]
    norm_num
  exact ⟨hpos, heq, hstab, hderiv, hderiv_lim, hsa, by rw [hsa]; norm_num⟩

/-- Left-hand initial logarithmic slope of `‖exp (t • M)‖` as `t → 0⁻` equals `-(-M).reactivity`,
the smallest eigenvalue of the Hermitian part `(M + Mᵀ) / 2`. -/
theorem tendsto_inv_mul_log_l2_opNorm_exp_nhdsLT (M : Matrix (Fin 2) (Fin 2) ℝ) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * Real.log ‖NormedSpace.exp (t • M)‖) (𝓝[<] 0)
      (𝓝 (-((-M).reactivity))) := by
  have hgt := (Matrix.tendsto_inv_mul_log_l2_opNorm_exp_nhdsGT (-M)).neg
  have hneg : Tendsto (fun t : ℝ ↦ -t) (𝓝[<] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun _ ht ↦ neg_pos.mpr ht⟩
  refine (hgt.comp hneg).congr fun t ↦ ?_
  dsimp only [Function.comp_def]
  simp only [RCLike.ofReal_real_eq_id, id_eq, neg_smul_neg, inv_neg, neg_mul, neg_neg]

/-- On `momosBenchmark (1 / 20) (1 / 2)` at `(posEquilibU, posEquilibV, 1)`, the left-hand limit
`-(-J₁).reactivity` is strictly smaller than `J₁.reactivity`, so the two-sided punctured limit
`t → 0` of `t⁻¹ log ρ₁(t)` fails to exist with limit `r(J₁)`. -/
theorem not_tendsto_inv_mul_log_amplificationEnvelope_nhdsNE_momosBenchmark :
    let M := MomosParameters.momosBenchmark (1 / 20) (1 / 2)
    let P := M.toChemotaxisPDE
    let J₁ := P.modeJacobian M.posEquilibU M.posEquilibV 1;
    -((-J₁).reactivity) < J₁.reactivity ∧
      ¬ Tendsto
        (fun t : ℝ ↦ t⁻¹ * Real.log (P.amplificationEnvelope M.posEquilibU M.posEquilibV 1 t))
        (𝓝[≠] 0) (𝓝 J₁.reactivity) := by
  intro M P J₁
  have hk : M.HasPosKinetics := MomosParameters.hasPosKinetics_momosBenchmark (by norm_num) _
  have hJ1_eq : J₁ = M.toChemotaxisPDE.modeJacobian M.posEquilibU M.posEquilibV 1 := rfl
  have hJ1_mat := MomosParameters.modeJacobian_posEquilib_eq hk 1
  have hcq : Real.sqrt (M.c * M.q) = 1 / 5 := by
    simp only [M, MomosParameters.momosBenchmark_c, MomosParameters.momosBenchmark_q]
    rw [show (4 / 5 * (1 / 20) : ℝ) = (1 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hdiv_cq : Real.sqrt (M.c / M.q) = 4 := by
    simp only [M, MomosParameters.momosBenchmark_c, MomosParameters.momosBenchmark_q]
    rw [show (4 / 5 / (1 / 20) : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h00 : J₁ 0 0 = -7 / 5 := by
    rw [hJ1_eq, hJ1_mat, hcq]; simp [M]; norm_num
  have h01 : J₁ 0 1 = 13 / 5 := by
    rw [hJ1_eq, hJ1_mat, hdiv_cq]; simp [M]; norm_num
  have h10 : J₁ 1 0 = 2 / 5 := by
    rw [hJ1_eq, hJ1_mat]; simp [M]
  have h11 : J₁ 1 1 = -6 / 5 := by
    rw [hJ1_eq, hJ1_mat]; simp [M]; norm_num
  have hr : J₁.reactivity =
      ((-13 / 5 : ℝ) + Real.sqrt ((1 / 5 : ℝ) ^ 2 + 3 ^ 2)) / 2 := by
    rw [Matrix.reactivity_finTwo_real, h00, h01, h10, h11]; norm_num
  have hrm : (-J₁).reactivity =
      ((13 / 5 : ℝ) + Real.sqrt ((1 / 5 : ℝ) ^ 2 + 3 ^ 2)) / 2 := by
    rw [Matrix.reactivity_finTwo_real]
    simp only [Matrix.neg_apply, h00, h01, h10, h11]
    norm_num
  have hs_pos : 0 < Real.sqrt ((1 / 5 : ℝ) ^ 2 + 3 ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hlt : -((-J₁).reactivity) < J₁.reactivity := by rw [hr, hrm]; linarith
  refine ⟨hlt, fun hne ↦ ?_⟩
  have hlt_lim : Tendsto
      (fun t : ℝ ↦ t⁻¹ * Real.log (P.amplificationEnvelope M.posEquilibU M.posEquilibV 1 t))
      (𝓝[<] 0) (𝓝 J₁.reactivity) := by
    exact hne.mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_lt hx)
  have hleft : Tendsto
      (fun t : ℝ ↦ t⁻¹ * Real.log (P.amplificationEnvelope M.posEquilibU M.posEquilibV 1 t))
      (𝓝[<] 0) (𝓝 (-((-J₁).reactivity))) := by
    simpa [ChemotaxisPDE.amplificationEnvelope_def] using
      tendsto_inv_mul_log_l2_opNorm_exp_nhdsLT J₁
  exact hlt.ne (tendsto_nhds_unique hleft hlt_lim)

/-! ### 3. Unsatisfiability of Case 3 and Vanishing Quadratic Denominator at `ã = 0` -/

/-- Case 3 of the Hermitian reactivity classification is unconditionally empty: under nonnegative
diffusion `0 ≤ D_u, D_v`, homogeneous stability `IsHomogStable`, non-reactivity of `J₀`, and
`|β ℓ(u₀)| ≤ 2 √(D_u D_v)`, the linear coefficient condition `-(f_v + g_u) β ℓ(u₀) / 2 < A`
cannot hold, and no mode `J_k` (`k² ≥ 0`) is reactive. -/
theorem case3_eq_k2minimo2_unsatisfiable (P : ChemotaxisPDE) (u₀ v₀ : ℝ)
    (hDu : 0 ≤ P.Du) (hDv : 0 ≤ P.Dv) (hstab : P.IsHomogStable u₀ v₀)
    (hnr : ¬ (P.reactJacobian u₀ v₀).IsReactive)
    (hcase : |P.beta * P.ell u₀| ≤ 2 * Real.sqrt (P.Du * P.Dv)) :
    ¬ (-(P.reactJacobian u₀ v₀ 0 1 + P.reactJacobian u₀ v₀ 1 0) * (P.beta * P.ell u₀) / 2 <
        P.dispersionA u₀ v₀) ∧
      (∀ k2 : ℝ, 0 ≤ k2 → ¬ (P.modeJacobian u₀ v₀ k2).IsReactive) := by
  have htr : (P.reactJacobian u₀ v₀).trace < 0 := by
    rw [ChemotaxisPDE.isHomogStable_def, Matrix.isHurwitzStable_fin_two_iff] at hstab
    exact hstab.1
  have hres :=
    ChemotaxisPDE.not_isReactive_modeJacobian_of_not_isReactive_reactJacobian
      hDu hDv htr hnr hcase
  refine ⟨?_, hres.2.2⟩
  have hlin := hres.1
  rw [ChemotaxisPDE.hermitianDispersionLinCoeff_def] at hlin
  linarith

/-- On the benchmark parameter point `momosBenchmark (9 / 800000) (9 / 2000)`, all positivity,
homogeneous stability, and `J₀` reactivity conditions hold while `hermitianDispersionQuadCoeff = 0`,
so the quadratic root denominator vanishes on this Case 2 boundary. -/
theorem case2_quad_coeff_zero_boundary :
    let M := MomosParameters.momosBenchmark (9 / 800000) (9 / 2000)
    let P := M.toChemotaxisPDE
    M.HasPosParams ∧
      P.HasPosParams ∧
      P.IsHomogStable M.posEquilibU M.posEquilibV ∧
      (P.reactJacobian M.posEquilibU M.posEquilibV).IsReactive ∧
      P.hermitianDispersionQuadCoeff M.posEquilibU = 0 := by
  intro M P
  have hk : M.HasPosKinetics := MomosParameters.hasPosKinetics_momosBenchmark (by norm_num) _
  have hp : M.HasPosParams :=
    MomosParameters.hasPosParams_momosBenchmark (by norm_num) (by norm_num)
  have hcq : Real.sqrt (M.c * M.q) = 3 / 1000 := by
    simp only [M, MomosParameters.momosBenchmark_c, MomosParameters.momosBenchmark_q]
    rw [show (4 / 5 * (9 / 800000) : ℝ) = (3 / 1000) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hj0 : (P.reactJacobian M.posEquilibU M.posEquilibV).IsReactive := by
    rw [MomosParameters.isReactive_reactJacobian_posEquilib_iff hk, hcq]
    simp only [M, MomosParameters.momosBenchmark_k1, MomosParameters.momosBenchmark_k2]
    norm_num
  have hquad : P.hermitianDispersionQuadCoeff M.posEquilibU = 0 := by
    rw [MomosParameters.hermitianDispersionQuadCoeff_posEquilib_eq hk,
      MomosParameters.reactivityThresholdBeta_def]
    simp only [M, MomosParameters.momosBenchmark_Du, MomosParameters.momosBenchmark_Dv,
      MomosParameters.momosBenchmark_q, MomosParameters.momosBenchmark_c,
      MomosParameters.momosBenchmark_beta]
    rw [show (3 / 5 * (3 / 5) * (9 / 800000) / (4 / 5) : ℝ) = (9 / 4000) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  exact ⟨hp, MomosParameters.hasPosParams_toChemotaxisPDE hp,
    MomosParameters.isHomogStable_posEquilib hk, hj0, hquad⟩

/-! ### 4. Counterexamples to Pointwise Kreiss Lower Bound `K(J_k) ≤ ρ_k(t)` -/

/-- For every Hurwitz-stable mode `J_k`, the pointwise lower bound `K(J_k) ≤ ρ_k(t)` fails at
sufficiently large `t ≥ 0` because `ρ_k(t) → 0` while `1 ≤ K(J_k)`. -/
theorem not_kreissConst_le_amplificationEnvelope_forall_nonneg
    (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ)
    (hJ : (P.modeJacobian u₀ v₀ k2).IsHurwitzStable) :
    ∃ t : ℝ, 0 ≤ t ∧ P.amplificationEnvelope u₀ v₀ k2 t < P.kreissConst u₀ v₀ k2 := by
  have hspec : ∀ μ ∈ spectrum ℂ (P.modeJacobian u₀ v₀ k2).toComplex, μ.re < 0 := fun μ hμ ↦
    Matrix.isHurwitzStable_iff.mp hJ μ
      ((Matrix.mem_spectrum_toComplex_iff_aeval_eq_zero _ μ).mp hμ)
  have h1K : 1 ≤ P.kreissConst u₀ v₀ k2 := by
    rw [ChemotaxisPDE.kreissConst_def]
    exact Matrix.one_le_kreissConst_of_hurwitz _ hspec
  have hlim := tendsto_amplificationEnvelope_atTop_zero_of_isHurwitzStable P u₀ v₀ k2 hJ
  have hev : ∀ᶠ t : ℝ in atTop, P.amplificationEnvelope u₀ v₀ k2 t < 1 :=
    hlim.eventually (Iio_mem_nhds zero_lt_one)
  obtain ⟨t, ht0, ht_lt⟩ := (eventually_ge_atTop (0 : ℝ) |>.and hev).exists
  exact ⟨t, ht0, ht_lt.trans_le h1K⟩

/-- Instantiation of `not_kreissConst_le_amplificationEnvelope_forall_nonneg` on
`momosBenchmark (1 / 20) (1 / 2)` at `(posEquilibU, posEquilibV, 1)`. -/
theorem not_kreissConst_le_amplificationEnvelope_momosBenchmark :
    let M := MomosParameters.momosBenchmark (1 / 20) (1 / 2)
    let P := M.toChemotaxisPDE
    ∃ t : ℝ, 0 ≤ t ∧
      P.amplificationEnvelope M.posEquilibU M.posEquilibV 1 t <
        P.kreissConst M.posEquilibU M.posEquilibV 1 := by
  intro M P
  exact not_kreissConst_le_amplificationEnvelope_forall_nonneg P M.posEquilibU M.posEquilibV 1
    (momosParameters_nonvacuous_intended.2.2.2.2.2.2.1 1 zero_le_one)

/-- On `M = momosBenchmark (1 / 20) (4 / 5)` at `k2 = 1`, `J₁` is Hurwitz-stable with
`10 / 9 ≤ K(J₁)`, so the pointwise Kreiss lower bound already fails at `t = 0`:
`ρ₁(0) = 1 < K(J₁)`. -/
theorem amplificationEnvelope_zero_lt_kreissConst_momosBenchmark :
    let M := MomosParameters.momosBenchmark (1 / 20) (4 / 5)
    let P := M.toChemotaxisPDE
    M.HasPosParams ∧
      M.beta < M.critBeta ∧
      (P.modeJacobian M.posEquilibU M.posEquilibV 1).IsHurwitzStable ∧
      10 / 9 ≤ P.kreissConst M.posEquilibU M.posEquilibV 1 ∧
      P.amplificationEnvelope M.posEquilibU M.posEquilibV 1 0 = 1 ∧
      P.amplificationEnvelope M.posEquilibU M.posEquilibV 1 0 <
        P.kreissConst M.posEquilibU M.posEquilibV 1 := by
  intro M P
  have hk : M.HasPosKinetics := MomosParameters.hasPosKinetics_momosBenchmark (by norm_num) _
  have hp : M.HasPosParams :=
    MomosParameters.hasPosParams_momosBenchmark (by norm_num) (by norm_num)
  have hcq : Real.sqrt (M.c * M.q) = 1 / 5 := by
    simp only [M, MomosParameters.momosBenchmark_c, MomosParameters.momosBenchmark_q]
    rw [show (4 / 5 * (1 / 20) : ℝ) = (1 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hdiv_cq : Real.sqrt (M.c / M.q) = 4 := by
    simp only [M, MomosParameters.momosBenchmark_c, MomosParameters.momosBenchmark_q]
    rw [show (4 / 5 / (1 / 20) : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hcrit : M.beta < M.critBeta := by
    rw [MomosParameters.critBeta_def]
    have h45 : Real.sqrt (4 / 5 * (1 / 20) : ℝ) = 1 / 5 := by simpa [M] using hcq
    simp only [M, MomosParameters.momosBenchmark_Du, MomosParameters.momosBenchmark_Dv,
      MomosParameters.momosBenchmark_k1, MomosParameters.momosBenchmark_k2,
      MomosParameters.momosBenchmark_q, MomosParameters.momosBenchmark_c,
      MomosParameters.momosBenchmark_beta, h45]
    have hq_div : Real.sqrt (1 / 20 : ℝ) / (2 / 5 * Real.sqrt (4 / 5)) = 5 / 8 := by
      have hr : Real.sqrt (1 / 20 : ℝ) / Real.sqrt (4 / 5) = 1 / 4 := by
        rw [← Real.sqrt_div (by norm_num), show (1 / 20 / (4 / 5) : ℝ) = (1 / 4) ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      calc Real.sqrt (1 / 20 : ℝ) / (2 / 5 * Real.sqrt (4 / 5))
        _ = (Real.sqrt (1 / 20 : ℝ) / Real.sqrt (4 / 5)) * (5 / 2) := by ring
        _ = 5 / 8 := by rw [hr]; norm_num
    have hrad_gt : (11 / 25 : ℝ) <
        Real.sqrt (8 * (3 / 5) * (3 / 5) * (3 / 5) * (1 / 5)) := by
      have hsq : (11 / 25 : ℝ) ^ 2 < 8 * (3 / 5) * (3 / 5) * (3 / 5) * (1 / 5) := by norm_num
      exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _)
        (by rw [Real.sq_sqrt (by norm_num)]; exact hsq)
    rw [hq_div]
    nlinarith [hrad_gt]
  have hJ1 : (P.modeJacobian M.posEquilibU M.posEquilibV 1).IsHurwitzStable :=
    MomosParameters.isHurwitzStable_modeJacobian_of_lt_critBeta hk hcrit zero_le_one
  have hspec :
      ∀ μ ∈ spectrum ℂ (P.modeJacobian M.posEquilibU M.posEquilibV 1).toComplex, μ.re < 0 :=
    fun μ hμ ↦ Matrix.isHurwitzStable_iff.mp hJ1 μ
      ((Matrix.mem_spectrum_toComplex_iff_aeval_eq_zero _ μ).mp hμ)
  set z : ℂ := (1 / 2 : ℂ)
  have hz_re : 0 < z.re := by norm_num [z]
  have hJ1_mat := MomosParameters.modeJacobian_posEquilib_eq hk 1
  have h00 : P.modeJacobian M.posEquilibU M.posEquilibV 1 0 0 = -7 / 5 := by
    rw [hJ1_mat, hcq]; simp [M]; norm_num
  have h01 : P.modeJacobian M.posEquilibU M.posEquilibV 1 0 1 = 19 / 5 := by
    rw [hJ1_mat, hdiv_cq]; simp [M]; norm_num
  have h10 : P.modeJacobian M.posEquilibU M.posEquilibV 1 1 0 = 2 / 5 := by
    rw [hJ1_mat]; simp [M]
  have h11 : P.modeJacobian M.posEquilibU M.posEquilibV 1 1 1 = -6 / 5 := by
    rw [hJ1_mat]; simp [M]; norm_num
  let A : Matrix (Fin 2) (Fin 2) ℂ :=
    z • 1 - (P.modeJacobian M.posEquilibU M.posEquilibV 1).toComplex
  let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
    match i, j with | 0, 0 => 170 / 171 | 0, 1 => 20 / 9 | 1, 0 => 40 / 171 | 1, 1 => 190 / 171
  have hAB : A * B = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, B, z, Matrix.mul_apply, Fin.sum_univ_two, h00, h01, h10, h11] <;> norm_num
  have hinv_eq : A⁻¹ = B := Matrix.inv_eq_right_inv hAB
  have hentry : ‖A⁻¹ 0 1‖ ≤ ‖A⁻¹‖ := Matrix.norm_apply_le_l2_opNorm A⁻¹ 0 1
  have hB01 : ‖A⁻¹ 0 1‖ = 20 / 9 := by
    rw [hinv_eq]
    change ‖(20 / 9 : ℂ)‖ = 20 / 9
    rw [show (20 / 9 : ℂ) = ((20 / 9 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num)]
  have hres := Matrix.re_mul_l2_opNorm_inv_le_kreissConst_of_hurwitz _ hspec hz_re
  have hK_ge : 10 / 9 ≤ P.kreissConst M.posEquilibU M.posEquilibV 1 := by
    rw [ChemotaxisPDE.kreissConst_def]
    calc (10 / 9 : ℝ)
      _ = z.re * ‖A⁻¹ 0 1‖ := by rw [hB01]; norm_num [z]
      _ ≤ z.re * ‖A⁻¹‖ := mul_le_mul_of_nonneg_left hentry hz_re.le
      _ ≤ (P.modeJacobian M.posEquilibU M.posEquilibV 1).toComplex.kreissConst := hres
  have h0 : P.amplificationEnvelope M.posEquilibU M.posEquilibV 1 0 = 1 :=
    P.amplificationEnvelope_zero M.posEquilibU M.posEquilibV 1
  exact ⟨hp, hcrit, hJ1, hK_ge, h0, by linarith⟩

/-! ### 5. Complex-Eigenvalue Klika Formula Counterexample -/

namespace ChemotaxisPDE

/-- Printed non-oscillatory complex-eigenvalue transient indicator
`e^{Re(λ₊) t} (δ⁻¹ (1 - e^{-2 δ Im(λ₊) t}) + 1)`. -/
def klikaChiComplexPrinted (P : ChemotaxisPDE) (u₀ v₀ k2 t : ℝ) : ℝ :=
  Real.exp ((P.eigenvaluePlus u₀ v₀ k2).re * t) *
    ((P.eigvecOrthogonality u₀ v₀ k2)⁻¹ *
      (1 - Real.exp (-2 * P.eigvecOrthogonality u₀ v₀ k2 * (P.eigenvaluePlus u₀ v₀ k2).im * t)) +
      1)

theorem klikaChiComplexPrinted_def (P : ChemotaxisPDE) (u₀ v₀ k2 t : ℝ) :
    P.klikaChiComplexPrinted u₀ v₀ k2 t =
      Real.exp ((P.eigenvaluePlus u₀ v₀ k2).re * t) *
        ((P.eigvecOrthogonality u₀ v₀ k2)⁻¹ *
          (1 - Real.exp (-2 * P.eigvecOrthogonality u₀ v₀ k2 *
            (P.eigenvaluePlus u₀ v₀ k2).im * t)) + 1) := by rfl

end ChemotaxisPDE

private lemma klikaChiComplexPrinted_mismatch_of_witness {P : ChemotaxisPDE} {u₀ v₀ k2 : ℝ}
    (hdisc : P.modeDiscriminant u₀ v₀ k2 < 0)
    (hdelta_pos : 0 < P.eigvecOrthogonality u₀ v₀ k2)
    (hdelta_lt : P.eigvecOrthogonality u₀ v₀ k2 < 1)
    (him_pos : 0 < (P.eigenvaluePlus u₀ v₀ k2).im) :
    P.klikaChiBarComplex u₀ v₀ k2 0 = 0 ∧
      P.klikaChiComplexPrinted u₀ v₀ k2 0 = 1 ∧
      P.klikaChiBarComplex u₀ v₀ k2 0 < P.klikaChiComplexPrinted u₀ v₀ k2 0 ∧
      let t₀ := Real.pi / (2 * (P.eigenvaluePlus u₀ v₀ k2).im)
      0 < t₀ ∧
        P.klikaChiComplexPrinted u₀ v₀ k2 t₀ < P.klikaChiBarComplex u₀ v₀ k2 t₀ ∧
        P.klikaChiComplexPrinted u₀ v₀ k2 t₀ ≠
          ‖((P.eigvecOrthogonality u₀ v₀ k2 : ℝ) : ℂ)⁻¹ *
            (Complex.exp ((t₀ : ℂ) * P.eigenvaluePlus u₀ v₀ k2) -
              Complex.exp ((t₀ : ℂ) * P.eigenvalueMinus u₀ v₀ k2))‖ := by
  have h0_bar : P.klikaChiBarComplex u₀ v₀ k2 0 = 0 := P.klikaChiBarComplex_zero u₀ v₀ k2
  have h0_pr : P.klikaChiComplexPrinted u₀ v₀ k2 0 = 1 := by
    simp [ChemotaxisPDE.klikaChiComplexPrinted_def]
  set t₀ := Real.pi / (2 * (P.eigenvaluePlus u₀ v₀ k2).im)
  have ht₀_pos : 0 < t₀ := div_pos Real.pi_pos (by linarith)
  have him_t₀ : (P.eigenvaluePlus u₀ v₀ k2).im * t₀ = Real.pi / 2 := by
    dsimp only [t₀]; field_simp [him_pos.ne']
  have hbar_t₀ : P.klikaChiBarComplex u₀ v₀ k2 t₀ =
      Real.exp ((P.eigenvaluePlus u₀ v₀ k2).re * t₀) *
        (2 * (P.eigvecOrthogonality u₀ v₀ k2)⁻¹) := by
    rw [ChemotaxisPDE.klikaChiBarComplex_def, him_t₀, Real.sin_pi_div_two, abs_one, mul_one]
    ring
  have hpr_t₀ : P.klikaChiComplexPrinted u₀ v₀ k2 t₀ =
      Real.exp ((P.eigenvaluePlus u₀ v₀ k2).re * t₀) *
        ((P.eigvecOrthogonality u₀ v₀ k2)⁻¹ *
          (1 - Real.exp (-P.eigvecOrthogonality u₀ v₀ k2 * Real.pi)) + 1) := by
    rw [ChemotaxisPDE.klikaChiComplexPrinted_def]
    congr 3
    have he : -2 * P.eigvecOrthogonality u₀ v₀ k2 * (P.eigenvaluePlus u₀ v₀ k2).im * t₀ =
        -P.eigvecOrthogonality u₀ v₀ k2 * Real.pi := by
      calc -2 * P.eigvecOrthogonality u₀ v₀ k2 * (P.eigenvaluePlus u₀ v₀ k2).im * t₀
        _ = -2 * P.eigvecOrthogonality u₀ v₀ k2 * ((P.eigenvaluePlus u₀ v₀ k2).im * t₀) := by ring
        _ = -P.eigvecOrthogonality u₀ v₀ k2 * Real.pi := by rw [him_t₀]; ring
    rw [he]
  have hinv_gt : 1 < (P.eigvecOrthogonality u₀ v₀ k2)⁻¹ := (one_lt_inv₀ hdelta_pos).mpr hdelta_lt
  have hinv_pos : 0 < (P.eigvecOrthogonality u₀ v₀ k2)⁻¹ := inv_pos.mpr hdelta_pos
  have hexp_pi : 0 < Real.exp (-P.eigvecOrthogonality u₀ v₀ k2 * Real.pi) := Real.exp_pos _
  have hfac_lt : (P.eigvecOrthogonality u₀ v₀ k2)⁻¹ *
      (1 - Real.exp (-P.eigvecOrthogonality u₀ v₀ k2 * Real.pi)) + 1 <
      2 * (P.eigvecOrthogonality u₀ v₀ k2)⁻¹ := by
    have h1 : (P.eigvecOrthogonality u₀ v₀ k2)⁻¹ *
        (1 - Real.exp (-P.eigvecOrthogonality u₀ v₀ k2 * Real.pi)) <
        (P.eigvecOrthogonality u₀ v₀ k2)⁻¹ * 1 :=
      mul_lt_mul_of_pos_left (by linarith) hinv_pos
    linarith
  have hlt_t₀ : P.klikaChiComplexPrinted u₀ v₀ k2 t₀ < P.klikaChiBarComplex u₀ v₀ k2 t₀ := by
    rw [hpr_t₀, hbar_t₀]
    exact mul_lt_mul_of_pos_left hfac_lt (Real.exp_pos _)
  have hnorm_eq := P.norm_exp_sub_conj_div_eq_klikaChiBarComplex hdisc t₀
  exact ⟨h0_bar, h0_pr, by rw [h0_bar, h0_pr]; norm_num, ht₀_pos, hlt_t₀,
    by rw [hnorm_eq]; exact hlt_t₀.ne⟩

/-- On `nonNormalityComplexWitness` at `(0, 0, 1)`, `klikaChiComplexPrinted` evaluates to `1 > 0`
at `t = 0` while `klikaChiBarComplex` vanishes, and at `t₀ = π / (2 Im λ₊) > 0`,
`klikaChiComplexPrinted` strictly underestimates `klikaChiBarComplex` and disagrees with the exact
matrix-exponential difference norm `‖δ⁻¹ (e^{t₀ λ₊} - e^{t₀ λ₋})‖`. -/
theorem klikaChiComplexPrinted_mismatch_witness :
    let P := nonNormalityComplexWitness
    P.klikaChiBarComplex 0 0 1 0 = 0 ∧
      P.klikaChiComplexPrinted 0 0 1 0 = 1 ∧
      P.klikaChiBarComplex 0 0 1 0 < P.klikaChiComplexPrinted 0 0 1 0 ∧
      let t₀ := Real.pi / (2 * (P.eigenvaluePlus 0 0 1).im)
      0 < t₀ ∧
        P.klikaChiComplexPrinted 0 0 1 t₀ < P.klikaChiBarComplex 0 0 1 t₀ ∧
        P.klikaChiComplexPrinted 0 0 1 t₀ ≠
          ‖((P.eigvecOrthogonality 0 0 1 : ℝ) : ℂ)⁻¹ *
            (Complex.exp ((t₀ : ℂ) * P.eigenvaluePlus 0 0 1) -
              Complex.exp ((t₀ : ℂ) * P.eigenvalueMinus 0 0 1))‖ := by
  intro P
  have hw := nonNormalityComplexWitness_nonNormality_mismatch
  have hdisc : P.modeDiscriminant 0 0 1 = -12 := hw.2.2.2.2.2.1
  have hdisc_neg : P.modeDiscriminant 0 0 1 < 0 := hw.2.2.2.2.2.2.1
  have hdelta : P.eigvecOrthogonality 0 0 1 = Real.sqrt 3 / 2 := hw.2.2.2.2.2.2.2.1
  have hdelta_pos : 0 < P.eigvecOrthogonality 0 0 1 := by rw [hdelta]; positivity
  have hdelta_lt : P.eigvecOrthogonality 0 0 1 < 1 := hw.2.2.2.2.2.2.2.2.1
  have him_pos : 0 < (P.eigenvaluePlus 0 0 1).im := by
    rw [ChemotaxisPDE.eigenvaluePlus_im_of_disc_neg hdisc_neg, hdisc]
    positivity
  exact klikaChiComplexPrinted_mismatch_of_witness hdisc_neg hdelta_pos hdelta_lt him_pos

/-- On `nonNormalityComplexConstEllWitness` (`ℓ ≡ 1`) at `(0, 0, 1)`, `klikaChiComplexPrinted`
exhibits the same discrepancy at `t = 0` and at `t₀ = π / (2 Im λ₊)`. -/
theorem klikaChiComplexPrinted_mismatch_constEll_witness :
    let P := nonNormalityComplexConstEllWitness
    P.klikaChiBarComplex 0 0 1 0 = 0 ∧
      P.klikaChiComplexPrinted 0 0 1 0 = 1 ∧
      P.klikaChiBarComplex 0 0 1 0 < P.klikaChiComplexPrinted 0 0 1 0 ∧
      let t₀ := Real.pi / (2 * (P.eigenvaluePlus 0 0 1).im)
      0 < t₀ ∧
        P.klikaChiComplexPrinted 0 0 1 t₀ < P.klikaChiBarComplex 0 0 1 t₀ ∧
        P.klikaChiComplexPrinted 0 0 1 t₀ ≠
          ‖((P.eigvecOrthogonality 0 0 1 : ℝ) : ℂ)⁻¹ *
            (Complex.exp ((t₀ : ℂ) * P.eigenvaluePlus 0 0 1) -
              Complex.exp ((t₀ : ℂ) * P.eigenvalueMinus 0 0 1))‖ := by
  intro P
  have hw := nonNormalityComplexConstEllWitness_nonNormality_mismatch
  have hdisc : P.modeDiscriminant 0 0 1 = -8 := hw.2.2.2.2.2.1
  have hdisc_neg : P.modeDiscriminant 0 0 1 < 0 := hw.2.2.2.2.2.2.1
  have hdelta : P.eigvecOrthogonality 0 0 1 = 2 * Real.sqrt 2 / 3 := hw.2.2.2.2.2.2.2.1
  have hdelta_pos : 0 < P.eigvecOrthogonality 0 0 1 := by rw [hdelta]; positivity
  have hdelta_lt : P.eigvecOrthogonality 0 0 1 < 1 := hw.2.2.2.2.2.2.2.2.1
  have him_pos : 0 < (P.eigenvaluePlus 0 0 1).im := by
    rw [ChemotaxisPDE.eigenvaluePlus_im_of_disc_neg hdisc_neg, hdisc]
    positivity
  exact klikaChiComplexPrinted_mismatch_of_witness hdisc_neg hdelta_pos hdelta_lt him_pos

/-! ### 6. MOMOS Case 2/3 `q^{1/4}` Reversal and Omitted `-(k₂ - k₁)²` -/

/-- On `momosBenchmark (1 / 20) (1 / 10)`, both `|β| / √q < 2 √(D_u D_v / c)` and
`|k₂ - k₁| / √(8 k₂ √c) < q^{1/4}` hold simultaneously, yet no mode `J_k` (`k² ≥ 0`) is reactive. -/
theorem momosCase2_threshold_reversal_counterexample :
    let M := MomosParameters.momosBenchmark (1 / 20) (1 / 10)
    M.HasPosParams ∧
      M.toChemotaxisPDE.IsHomogStable M.posEquilibU M.posEquilibV ∧
      |M.beta| / Real.sqrt M.q < 2 * Real.sqrt (M.Du * M.Dv / M.c) ∧
      |M.k2 - M.k1| / Real.sqrt (8 * M.k2 * Real.sqrt M.c) < M.q ^ ((1 : ℝ) / 4) ∧
      ∀ k2 : ℝ, 0 ≤ k2 →
        ¬ (M.toChemotaxisPDE.modeJacobian M.posEquilibU M.posEquilibV k2).IsReactive := by
  intro M
  have hk : M.HasPosKinetics := MomosParameters.hasPosKinetics_momosBenchmark (by norm_num) _
  have hp : M.HasPosParams :=
    MomosParameters.hasPosParams_momosBenchmark (by norm_num) (by norm_num)
  have hbeta_lt : |M.beta| < M.reactivityThresholdBeta := by
    rw [MomosParameters.reactivityThresholdBeta_def]
    simp only [M, MomosParameters.momosBenchmark_Du, MomosParameters.momosBenchmark_Dv,
      MomosParameters.momosBenchmark_q, MomosParameters.momosBenchmark_c,
      MomosParameters.momosBenchmark_beta]
    rw [show (3 / 5 * (3 / 5) * (1 / 20) / (4 / 5) : ℝ) = (3 / 20) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  have hcond1 : |M.beta| / Real.sqrt M.q < 2 * Real.sqrt (M.Du * M.Dv / M.c) := by
    have hq : 0 < Real.sqrt M.q := Real.sqrt_pos.mpr hk.2.2.2.2.1
    rw [div_lt_iff₀ hq]
    rw [MomosParameters.reactivityThresholdBeta_def] at hbeta_lt
    rwa [mul_assoc, ← Real.sqrt_mul (div_pos (mul_pos hk.1 hk.2.1) hk.2.2.2.2.2).le,
      show M.Du * M.Dv / M.c * M.q = M.Du * M.Dv * M.q / M.c by ring]
  have hcond2 : |M.k2 - M.k1| / Real.sqrt (8 * M.k2 * Real.sqrt M.c) < M.q ^ ((1 : ℝ) / 4) := by
    have hrpow_sq : (M.q ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt M.q := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hk.2.2.2.2.1.le, Real.sqrt_eq_rpow]
      norm_num
    have hrpow4 : (M.q ^ ((1 : ℝ) / 4)) ^ 4 = M.q := by
      calc (M.q ^ ((1 : ℝ) / 4)) ^ 4
        _ = ((M.q ^ ((1 : ℝ) / 4)) ^ 2) ^ 2 := by ring
        _ = Real.sqrt M.q ^ 2 := by rw [hrpow_sq]
        _ = M.q := Real.sq_sqrt hk.2.2.2.2.1.le
    have hden_pos : 0 < Real.sqrt (8 * M.k2 * Real.sqrt M.c) := by
      have hk2 := hk.2.2.2.1; have hc := hk.2.2.2.2.2; positivity
    rw [div_lt_iff₀ hden_pos]
    have hden4 : Real.sqrt (8 * M.k2 * Real.sqrt M.c) ^ 4 = 64 * M.k2 ^ 2 * M.c := by
      have hc := hk.2.2.2.2.2
      have hk2 := hk.2.2.2.1
      calc Real.sqrt (8 * M.k2 * Real.sqrt M.c) ^ 4
        _ = (Real.sqrt (8 * M.k2 * Real.sqrt M.c) ^ 2) ^ 2 := by ring
        _ = (8 * M.k2 * Real.sqrt M.c) ^ 2 := by rw [Real.sq_sqrt (by positivity)]
        _ = 64 * M.k2 ^ 2 * Real.sqrt M.c ^ 2 := by ring
        _ = 64 * M.k2 ^ 2 * M.c := by rw [Real.sq_sqrt hc.le]
    have h4 : |M.k2 - M.k1| ^ 4 <
        (M.q ^ ((1 : ℝ) / 4) * Real.sqrt (8 * M.k2 * Real.sqrt M.c)) ^ 4 := by
      rw [mul_pow, hrpow4, hden4]
      simp only [M, MomosParameters.momosBenchmark_k1, MomosParameters.momosBenchmark_k2,
        MomosParameters.momosBenchmark_q, MomosParameters.momosBenchmark_c]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 4
      (mul_nonneg (Real.rpow_nonneg hk.2.2.2.2.1.le _) (Real.sqrt_nonneg _)) h4
  have hkin : (M.k2 - M.k1) ^ 2 ≤ 8 * M.k2 * Real.sqrt (M.c * M.q) := by
    simp only [M, MomosParameters.momosBenchmark_k1, MomosParameters.momosBenchmark_k2,
      MomosParameters.momosBenchmark_c, MomosParameters.momosBenchmark_q]
    rw [show (4 / 5 * (1 / 20) : ℝ) = (1 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  exact ⟨hp, MomosParameters.isHomogStable_posEquilib hk, hcond1, hcond2,
    fun k2 hk2 ↦ MomosParameters.not_exists_reactive_mode_of_momosCase3 hk hbeta_lt.le hkin k2 hk2⟩

/-- On the small-parameter benchmark `momosBenchmark (9 / 800000) (1 / 1000)`, all parameters are
positive, `β < β_r` and `β < β_c`, and `J₀` is already reactive (placing this point in Case 2
rather than the empty Case 3). -/
theorem momosBottomLeft_case2_not_case3 :
    let M := MomosParameters.momosBenchmark (9 / 800000) (1 / 1000)
    M.HasPosParams ∧
      M.beta < M.reactivityThresholdBeta ∧
      M.beta < M.critBeta ∧
      (M.toChemotaxisPDE.reactJacobian M.posEquilibU M.posEquilibV).IsReactive := by
  intro M
  have hk : M.HasPosKinetics := MomosParameters.hasPosKinetics_momosBenchmark (by norm_num) _
  have hp : M.HasPosParams :=
    MomosParameters.hasPosParams_momosBenchmark (by norm_num) (by norm_num)
  have hcq : Real.sqrt (M.c * M.q) = 3 / 1000 := by
    simp only [M, MomosParameters.momosBenchmark_c, MomosParameters.momosBenchmark_q]
    rw [show (4 / 5 * (9 / 800000) : ℝ) = (3 / 1000) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hbeta_r : M.beta < M.reactivityThresholdBeta := by
    rw [MomosParameters.reactivityThresholdBeta_def]
    simp only [M, MomosParameters.momosBenchmark_Du, MomosParameters.momosBenchmark_Dv,
      MomosParameters.momosBenchmark_q, MomosParameters.momosBenchmark_c,
      MomosParameters.momosBenchmark_beta]
    rw [show (3 / 5 * (3 / 5) * (9 / 800000) / (4 / 5) : ℝ) = (9 / 4000) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  have hbeta_c : M.beta < M.critBeta := by
    rw [MomosParameters.critBeta_def]
    have h45 : Real.sqrt (4 / 5 * (9 / 800000) : ℝ) = 3 / 1000 := by simpa [M] using hcq
    simp only [M, MomosParameters.momosBenchmark_Du, MomosParameters.momosBenchmark_Dv,
      MomosParameters.momosBenchmark_k1, MomosParameters.momosBenchmark_k2,
      MomosParameters.momosBenchmark_q, MomosParameters.momosBenchmark_c,
      MomosParameters.momosBenchmark_beta, h45]
    have hdiv : Real.sqrt (9 / 800000 : ℝ) / (2 / 5 * Real.sqrt (4 / 5)) = 3 / 320 := by
      have hr : Real.sqrt (9 / 800000 : ℝ) / Real.sqrt (4 / 5) = 3 / 800 := by
        rw [← Real.sqrt_div (by norm_num),
          show (9 / 800000 / (4 / 5) : ℝ) = (3 / 800) ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      calc Real.sqrt (9 / 800000 : ℝ) / (2 / 5 * Real.sqrt (4 / 5))
        _ = (Real.sqrt (9 / 800000 : ℝ) / Real.sqrt (4 / 5)) * (5 / 2) := by ring
        _ = 3 / 320 := by rw [hr]; norm_num
    rw [hdiv]
    have hrad : 0 ≤ Real.sqrt (8 * (3 / 5) * (3 / 5) * (3 / 5) * (3 / 1000)) := Real.sqrt_nonneg _
    linarith
  have hj0 : (M.toChemotaxisPDE.reactJacobian M.posEquilibU M.posEquilibV).IsReactive := by
    rw [MomosParameters.isReactive_reactJacobian_posEquilib_iff hk, hcq]
    simp only [M, MomosParameters.momosBenchmark_k1, MomosParameters.momosBenchmark_k2]
    norm_num
  exact ⟨hp, hbeta_r, hbeta_c, hj0⟩

/-- Whenever `M.HasPosKinetics`, `k₁ ≠ k₂`, `|β| < β_r`, and `0 < 8 k₂ √(c q) - (k₂ - k₁)²`, the
printed MOMOS square-root term omitting `-(k₂ - k₁)²` strictly exceeds the exact expression
`√(D_u D_v - β² c / (4 q)) √(8 k₂ √(c q) - (k₂ - k₁)²)`. -/
theorem momosCase3_printed_sqrt_gt_true {M : MomosParameters} (h : M.HasPosKinetics)
    (hk12 : M.k1 ≠ M.k2) (hbeta : |M.beta| < M.reactivityThresholdBeta)
    (hpos : 0 < 8 * M.k2 * Real.sqrt (M.c * M.q) - (M.k2 - M.k1) ^ 2) :
    Real.sqrt (M.Du * M.Dv - M.beta ^ 2 * (M.c / (4 * M.q))) *
        Real.sqrt (8 * M.k2 * Real.sqrt (M.c * M.q) - (M.k2 - M.k1) ^ 2) <
      Real.sqrt (M.Du * M.Dv - M.beta ^ 2 * (M.c / (4 * M.q))) *
        Real.sqrt (8 * M.k2 * Real.sqrt (M.c * M.q)) := by
  have hquad_pos : 0 < M.Du * M.Dv - M.beta ^ 2 * (M.c / (4 * M.q)) := by
    have hq := h.2.2.2.2.1
    have hc := h.2.2.2.2.2
    have hcoeff : 0 < M.toChemotaxisPDE.hermitianDispersionQuadCoeff M.posEquilibU := by
      have hiff := MomosParameters.hermitianDispersionQuadCoeff_posEquilib_lt_zero_iff h
      by_contra! hle
      have hlt : M.toChemotaxisPDE.hermitianDispersionQuadCoeff M.posEquilibU < 0 := by
        rcases eq_or_lt_of_le hle with heq | hlt
        · rw [MomosParameters.hermitianDispersionQuadCoeff_posEquilib_eq h] at heq
          have hc_pos : (0 : ℝ) < M.c / (4 * M.q) := by positivity
          have hsq : M.reactivityThresholdBeta ^ 2 = M.beta ^ 2 := by nlinarith
          have habs : M.reactivityThresholdBeta = |M.beta| := by
            rw [← Real.sqrt_sq (MomosParameters.reactivityThresholdBeta_pos h).le, hsq,
              Real.sqrt_sq_eq_abs]
          linarith
        · exact hlt
      exact absurd (hiff.mp hlt) hbeta.not_gt
    rw [ChemotaxisPDE.hermitianDispersionQuadCoeff_def, MomosParameters.toChemotaxisPDE_Du,
      MomosParameters.toChemotaxisPDE_Dv, MomosParameters.toChemotaxisPDE_beta,
      MomosParameters.toChemotaxisPDE_ell, MomosParameters.posEquilibU_def,
      mul_pow, Real.sq_sqrt (div_pos hc hq).le] at hcoeff
    rwa [show M.Du * M.Dv - M.beta ^ 2 * (M.c / M.q) / 4 =
      M.Du * M.Dv - M.beta ^ 2 * (M.c / (4 * M.q)) by ring] at hcoeff
  have h1 : 0 < Real.sqrt (M.Du * M.Dv - M.beta ^ 2 * (M.c / (4 * M.q))) :=
    Real.sqrt_pos.mpr hquad_pos
  have hdiff_pos : 0 < (M.k2 - M.k1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hk12.symm)
  have h2 : Real.sqrt (8 * M.k2 * Real.sqrt (M.c * M.q) - (M.k2 - M.k1) ^ 2) <
      Real.sqrt (8 * M.k2 * Real.sqrt (M.c * M.q)) :=
    Real.sqrt_lt_sqrt hpos.le (by linarith)
  exact mul_lt_mul_of_pos_left h2 h1

/-! ### 7. 1D Stuart–Landau Cubic Coefficient Sign (`q = 0` and Subcritical `0 < q`) -/

/-- At `q = 0` on the benchmark family `momosBenchmark 0 β`, no spatially homogeneous equilibrium
exists (since `f(u, v) + g(u, v) = 4 / 5 ≠ 0`). -/
theorem momosBenchmark_zero_no_equilibrium (β : ℝ) :
    ¬ ∃ u v : ℝ, (MomosParameters.momosBenchmark 0 β).toChemotaxisPDE.IsEquilibrium u v := by
  rintro ⟨u, v, hf, hg⟩
  rw [MomosParameters.toChemotaxisPDE_f, MomosParameters.momosBenchmark_k1,
    MomosParameters.momosBenchmark_q, MomosParameters.momosBenchmark_k2] at hf
  rw [MomosParameters.toChemotaxisPDE_g, MomosParameters.momosBenchmark_k1,
    MomosParameters.momosBenchmark_k2, MomosParameters.momosBenchmark_c] at hg
  linarith

/-- On `M = momosBenchmark (9 / 800000) (momosBenchmark (9 / 800000) 0).critBeta`, all parameters
are strictly positive (`0 < q`), the 1D Stuart–Landau cubic coefficient equals
`c₃ = 2910499 / 7927040000000 > 0`, and the `O(ε³)` steady-state amplitude-equation bifurcation
shift `β₂ = -(c₃ / c₁_slope)` is strictly negative, annihilating the cubic coefficient of the
projected `cos(k_c x)` PDE residual. -/
theorem momosBenchmark_subcritical_1d_witness :
    let M := MomosParameters.momosBenchmark (9 / 800000)
      (MomosParameters.momosBenchmark (9 / 800000) 0).critBeta
    let β₂ := -(M.stuartLandauC3 / M.stuartLandauC1Slope)
    M.HasPosParams ∧
      0 < M.q ∧
      M.stuartLandauC3 = 2910499 / 7927040000000 ∧
      0 < M.stuartLandauC3 ∧
      β₂ < 0 ∧
      β₂ * M.stuartLandauC1Slope + M.stuartLandauC3 = 0 ∧
      ∀ ε : ℝ,
        let a₀ := M.secondHarmonicZero 0
        let ϕ₁ := M.critRightNullVec 1
        let a₂ := M.secondHarmonicTwo 0
        let b₂ := M.secondHarmonicTwo 1
        let r₁ := ε ^ 3 * (β₂ * M.critWavenumberSq * M.posEquilibU * ϕ₁ -
              2 * M.q * (a₀ + a₂ / 2) +
              M.critBeta * M.critWavenumberSq * (a₀ * ϕ₁ + b₂ - a₂ * ϕ₁ / 2)) +
            ε ^ 5 * (β₂ * M.critWavenumberSq * (a₀ * ϕ₁ + b₂ - a₂ * ϕ₁ / 2))
        M.critLeftNullVec ⬝ᵥ ![r₁, 0] =
          ε ^ 5 * (M.critLeftNullVec 0 * β₂ * M.critWavenumberSq *
            (a₀ * ϕ₁ + b₂ - a₂ * ϕ₁ / 2)) := by
  intro M β₂
  have hk : M.HasPosKinetics := MomosParameters.hasPosKinetics_momosBenchmark (by norm_num) _
  have hbeta_pos : 0 < M.beta :=
    MomosParameters.critBeta_pos (MomosParameters.hasPosKinetics_momosBenchmark (by norm_num) 0)
  have hp : M.HasPosParams := ⟨hk, hbeta_pos⟩
  have hq : 0 < M.q := by simp [M]
  have hc3_eq : M.stuartLandauC3 = 2910499 / 7927040000000 :=
    MomosParameters.stuartLandauC3_momosBenchmark_eval_9_800000 _
  have hc3_pos : 0 < M.stuartLandauC3 := by rw [hc3_eq]; norm_num
  have hc1_pos : 0 < M.stuartLandauC1Slope := MomosParameters.stuartLandauC1Slope_pos hk
  have hshift : β₂ < 0 := neg_lt_zero.mpr (div_pos hc3_pos hc1_pos)
  have hcancel : β₂ * M.stuartLandauC1Slope + M.stuartLandauC3 = 0 := by
    dsimp only [β₂]; field_simp [hc1_pos.ne']; ring
  refine ⟨hp, hq, hc3_eq, hc3_pos, hshift, hcancel, fun ε ↦ ?_⟩
  have hexp := (M.pdeRhs1D_stuartLandau_expansion hk β₂ ε 0).2.2
  dsimp only at hexp ⊢
  rw [hexp, hcancel, mul_zero, zero_add]

end Papers.arxiv_2501_08757

end
