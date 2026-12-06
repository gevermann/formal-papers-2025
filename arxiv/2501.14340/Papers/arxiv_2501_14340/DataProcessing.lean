module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitri Lanier, Julien Béguinot, Olivier
   Rioul, "From Classical to Quantum: Explicit Classical Distributions Achieving Maximal Quantum
   $f$-Divergence", arXiv:2501.14340 (v1), https://arxiv.org/abs/2501.14340. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_14340.MaximalDivergence
public import Papers.arxiv_2501_14340.OperatorConvexity

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# Specializations, Quantum Data Processing Inequality, and Classical-to-Quantum Lifting

This module formalizes Sections II.B–D of Dimitri Lanier, Julien Béguinot, and Olivier Rioul
(`arXiv:2501.14340v1`):

1. **Alternative expressions and specializations (Section II.B)**: similarity-CFC formulas
   `simCFCLeft` / `simCFCRight`, multiplicative generator identities $f(x) = x g(x)$ and
   $f(x) = x \log x$, `maxRelativeEntropy`, `quantumChiSq`, and trace-norm maximal divergence.
2. **Data processing inequality (Section II.C, Theorem 2) and concrete divergences**: operator
   Jensen proof of `thm_dpi_rs` and `thm_dpi`, plus `IsQuantumFDivergence` instances for
   `maxFDivergence`, `traceNorm`, `quantumChiSq`, and `measuredFDivergence`.
3. **From classical to quantum (Section II.D, Corollary 1)**: `corollary_ctq` and
   `corollary_ctq_ereal` lifting classical $f$-divergence bounds to all quantum $f$-divergences.

## Main declarations

- `Papers.arxiv_2501_14340.maxFDivergence_eq_re_trace_simCFCLeft`,
  `Papers.arxiv_2501_14340.maxFDivergence_eq_re_trace_simCFCRight`,
  `Papers.arxiv_2501_14340.maxFDivergence_mul_eq_re_trace_simCFC`,
  `Papers.arxiv_2501_14340.maxFDivergence_mul_log_eq_re_trace_sqrt_mul_log_mul_sqrt`,
  `Papers.arxiv_2501_14340.maxRelativeEntropy`,
  `Papers.arxiv_2501_14340.maxRelativeEntropy_def`,
  `Papers.arxiv_2501_14340.maxRelativeEntropy_eq_log_maxEigenvalue_sqrt_inv_sqrt`,
  `Papers.arxiv_2501_14340.quantumChiSq`, `Papers.arxiv_2501_14340.quantumChiSq_def`,
  `Papers.arxiv_2501_14340.quantumChiSq_eq_re_trace_sq_mul_inv_sub_one`,
  `Papers.arxiv_2501_14340.maxFDivergence_sq_sub_one`,
  `Papers.arxiv_2501_14340.maxFDivergence_sub_one_sq`,
  `Papers.arxiv_2501_14340.maxFDivergence_abs_sub_one_eq_re_trace_abs`.
- `Papers.arxiv_2501_14340.thm_dpi_rs`,
  `Papers.arxiv_2501_14340.thm_dpi_rs_maxFDivergence`,
  `Papers.arxiv_2501_14340.thm_dpi_rs_le_rho_sigma`,
  `Papers.arxiv_2501_14340.thm_dpi_eq_of_maxDivChannel`,
  `Papers.arxiv_2501_14340.thm_dpi`,
  `Papers.arxiv_2501_14340.isQuantumFDivergence_maxFDivergence`,
  `Papers.arxiv_2501_14340.isQuantumFDivergence_traceNorm`,
  `Papers.arxiv_2501_14340.isQuantumFDivergenceEReal_traceNorm`,
  `Papers.arxiv_2501_14340.isQuantumFDivergence_quantumChiSq`,
  `Papers.arxiv_2501_14340.isQuantumFDivergence_quantumChiSq_sub_one_sq`,
  `Papers.arxiv_2501_14340.IsPOVM`, `Papers.arxiv_2501_14340.isPOVM_def`,
  `Papers.arxiv_2501_14340.povmDist`, `Papers.arxiv_2501_14340.povmDist_def`,
  `Papers.arxiv_2501_14340.measuredFDivergence`,
  `Papers.arxiv_2501_14340.measuredFDivergence_def`,
  `Papers.arxiv_2501_14340.isQuantumFDivergence_measuredFDivergence`,
  `Papers.arxiv_2501_14340.measuredFDivergence_le_maxFDivergence`.
- `Papers.arxiv_2501_14340.corollary_ctq`,
  `Papers.arxiv_2501_14340.corollary_ctq_ereal`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2501.14340v1`):
- Section II.B (Eqs. (18)–(27), lines 346–420): `maxFDivergence_eq_re_trace_simCFCLeft`,
  `maxFDivergence_eq_re_trace_simCFCRight`, `maxFDivergence_mul_eq_re_trace_simCFC`,
  `maxFDivergence_mul_log_eq_re_trace_sqrt_mul_log_mul_sqrt`, `maxRelativeEntropy`,
  `quantumChiSq`, `quantumChiSq_eq_re_trace_sq_mul_inv_sub_one`, `maxFDivergence_sq_sub_one`,
  `maxFDivergence_sub_one_sq`, `maxFDivergence_abs_sub_one_eq_re_trace_abs`.
- Section II.C, Theorem 2 (Eqs. (30)–(38), lines 430–476):
  `thm_dpi_rs`, `thm_dpi_rs_maxFDivergence`, `thm_dpi_rs_le_rho_sigma`,
  `thm_dpi_eq_of_maxDivChannel`, `thm_dpi`, and concrete inhabitants.
- Section II.D, Corollary 1 (Eqs. (39)–(40), lines 486–497):
  `corollary_ctq`, `corollary_ctq_ereal`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_14340

open ProbabilityTheory
open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder

/-! ### Section 4: Alternative Expressions and Specializations (Section II.B) -/

section Specializations

private lemma isUnit_cfc_sqrt_aux {n : Type*} [Fintype n] [DecidableEq n]
    {σ : Matrix n n ℂ} (hσ : σ.PosDef) : IsUnit (CFC.sqrt σ) :=
  hσ.isStrictlyPositive.isUnit_cfcSqrt σ

private lemma inv_cfc_sqrt_inv {n : Type*} [Fintype n] [DecidableEq n]
    {σ : Matrix n n ℂ} (hσ : σ.PosDef) : (CFC.sqrt σ⁻¹)⁻¹ = CFC.sqrt σ := by
  rw [← hσ.posSemidef.inv_sqrt]
  exact Matrix.nonsing_inv_nonsing_inv (CFC.sqrt σ)
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_cfc_sqrt_aux hσ))

/-- Similarity-CFC representation `D_f^{max}(ρ ‖ σ) = Re Tr(σ f(σ⁻¹ ρ))` via `simCFCLeft`. -/
theorem maxFDivergence_eq_re_trace_simCFCLeft (f : ℝ → ℝ)
    {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) {σ : Matrix n n ℂ} (hσ : σ.PosDef) :
    maxFDivergence f ρ σ = RCLike.re (σ * simCFCLeft f σ⁻¹ ρ).trace := by
  have hss : CFC.sqrt σ * CFC.sqrt σ = σ := CFC.sqrt_mul_sqrt_self σ hσ.posSemidef.nonneg
  rw [maxFDivergence_def]; congr 2
  rw [simCFCLeft_def, inv_cfc_sqrt_inv hσ, ← hσ.posSemidef.inv_sqrt]
  calc
    CFC.sqrt σ * cfc f ((CFC.sqrt σ)⁻¹ * ρ * (CFC.sqrt σ)⁻¹) * CFC.sqrt σ
      = CFC.sqrt σ * (CFC.sqrt σ * (CFC.sqrt σ)⁻¹) *
          cfc f ((CFC.sqrt σ)⁻¹ * ρ * (CFC.sqrt σ)⁻¹) * CFC.sqrt σ := by
        rw [cfc_sqrt_mul_inv hσ, Matrix.mul_one]
    _ = (CFC.sqrt σ * CFC.sqrt σ) *
          ((CFC.sqrt σ)⁻¹ * cfc f ((CFC.sqrt σ)⁻¹ * ρ * (CFC.sqrt σ)⁻¹) * CFC.sqrt σ) := by
        simp only [Matrix.mul_assoc]
    _ = σ * ((CFC.sqrt σ)⁻¹ * cfc f ((CFC.sqrt σ)⁻¹ * ρ * (CFC.sqrt σ)⁻¹) * CFC.sqrt σ) := by
        rw [hss]

/-- Right similarity-CFC representation `D_f^{max}(ρ ‖ σ) = Re Tr(f(ρ σ⁻¹) σ)` via
`simCFCRight`. -/
theorem maxFDivergence_eq_re_trace_simCFCRight (f : ℝ → ℝ)
    {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) {σ : Matrix n n ℂ} (hσ : σ.PosDef) :
    maxFDivergence f ρ σ = RCLike.re (simCFCRight f σ⁻¹ ρ * σ).trace := by
  have hss : CFC.sqrt σ * CFC.sqrt σ = σ := CFC.sqrt_mul_sqrt_self σ hσ.posSemidef.nonneg
  rw [maxFDivergence_def]; congr 2
  rw [simCFCRight_def, inv_cfc_sqrt_inv hσ, ← hσ.posSemidef.inv_sqrt]
  calc
    CFC.sqrt σ * cfc f ((CFC.sqrt σ)⁻¹ * ρ * (CFC.sqrt σ)⁻¹) * CFC.sqrt σ
      = CFC.sqrt σ * cfc f ((CFC.sqrt σ)⁻¹ * ρ * (CFC.sqrt σ)⁻¹) *
          ((CFC.sqrt σ)⁻¹ * CFC.sqrt σ) * CFC.sqrt σ := by
        rw [cfc_sqrt_inv_mul hσ, Matrix.mul_one]
    _ = CFC.sqrt σ * cfc f ((CFC.sqrt σ)⁻¹ * ρ * (CFC.sqrt σ)⁻¹) * (CFC.sqrt σ)⁻¹ *
          (CFC.sqrt σ * CFC.sqrt σ) := by simp only [Matrix.mul_assoc]
    _ = CFC.sqrt σ * cfc f ((CFC.sqrt σ)⁻¹ * ρ * (CFC.sqrt σ)⁻¹) * (CFC.sqrt σ)⁻¹ * σ := by
        rw [hss]

/-- For a multiplicative generator `f(x) = x g(x)`, `D_f^{max}(ρ ‖ σ)` equals
`Re Tr(ρ g(σ⁻¹ ρ)) = Re Tr(ρ g(ρ σ⁻¹)) = Re Tr(ρ^{1/2} g(ρ^{1/2} σ⁻¹ ρ^{1/2}) ρ^{1/2})`. -/
theorem maxFDivergence_mul_eq_re_trace_simCFC (g : ℝ → ℝ)
    {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosDef) :
    maxFDivergence (fun x ↦ x * g x) ρ σ = RCLike.re (ρ * simCFCLeft g σ⁻¹ ρ).trace ∧
      maxFDivergence (fun x ↦ x * g x) ρ σ = RCLike.re (ρ * simCFCRight g σ⁻¹ ρ).trace ∧
      maxFDivergence (fun x ↦ x * g x) ρ σ =
        RCLike.re (CFC.sqrt ρ * cfc g (CFC.sqrt ρ * σ⁻¹ * CFC.sqrt ρ) * CFC.sqrt ρ).trace := by
  have hinv_inv : (σ⁻¹)⁻¹ = σ :=
    Matrix.nonsing_inv_nonsing_inv σ ((Matrix.isUnit_iff_isUnit_det σ).mp hσ.isUnit)
  have h1 : maxFDivergence (fun x ↦ x * g x) ρ σ = RCLike.re (ρ * simCFCLeft g σ⁻¹ ρ).trace := by
    rw [maxFDivergence_eq_re_trace_simCFCLeft (fun x ↦ x * g x) ρ hσ]
    have htr := trace_inv_mul_simCFCLeft_mul_self g hσ.inv hρ
    rw [hinv_inv] at htr; rw [htr]
  exact ⟨h1,
    h1.trans (congrArg RCLike.re (trace_mul_simCFCLeft_eq_trace_mul_simCFCRight g hσ.inv hρ)),
    h1.trans
      (congrArg RCLike.re (trace_mul_simCFCLeft_eq_trace_sqrt_mul_cfc_mul_sqrt g hσ.inv hρ))⟩

/-- Specialization of `maxFDivergence` to `f(x) = x log x`, yielding the Belavkin–Staszewski
relative entropy `Re Tr(ρ^{1/2} log(ρ^{1/2} σ⁻¹ ρ^{1/2}) ρ^{1/2})`. -/
theorem maxFDivergence_mul_log_eq_re_trace_sqrt_mul_log_mul_sqrt
    {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosDef) :
    maxFDivergence (fun x ↦ x * Real.log x) ρ σ =
      RCLike.re
        (CFC.sqrt ρ * cfc Real.log (CFC.sqrt ρ * σ⁻¹ * CFC.sqrt ρ) * CFC.sqrt ρ).trace :=
  (maxFDivergence_mul_eq_re_trace_simCFC Real.log hρ hσ).2.2

/-- **Max-relative entropy** `D_{max}(ρ ‖ σ) = log λ_{max}(σ^{-1/2} ρ σ^{-1/2})`. -/
noncomputable def maxRelativeEntropy {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.PosSemidef) : ℝ :=
  Real.log (relOp_posSemidef hρ σ).isHermitian.maxEigenvalue

/-- Definitional unfolding of `maxRelativeEntropy`. -/
theorem maxRelativeEntropy_def {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.PosSemidef) :
    maxRelativeEntropy ρ σ hρ =
      Real.log (relOp_posSemidef hρ σ).isHermitian.maxEigenvalue := by rfl

/-- Equivalent form `D_{max}(ρ ‖ σ) = log λ_{max}(ρ^{1/2} σ⁻¹ ρ^{1/2})`. -/
theorem maxRelativeEntropy_eq_log_maxEigenvalue_sqrt_inv_sqrt
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosDef) :
    maxRelativeEntropy ρ σ hρ =
      Real.log (Matrix.isHermitian_sqrt_mul_mul_sqrt ρ hσ.inv.isHermitian).maxEigenvalue := by
  open scoped Matrix.Norms.L2Operator in
  let X : Matrix n n ℂ := (CFC.sqrt σ)⁻¹ * CFC.sqrt ρ
  have hsqrt_ρ : (CFC.sqrt ρ)ᴴ = CFC.sqrt ρ :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian.eq
  have hsqrt_σinv : ((CFC.sqrt σ)⁻¹)ᴴ = (CFC.sqrt σ)⁻¹ :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)).inv.isHermitian.eq
  have hXX : X * star X = relOp ρ σ := by
    rw [Matrix.star_eq_conjTranspose, relOp_def]
    calc
      (CFC.sqrt σ)⁻¹ * CFC.sqrt ρ * ((CFC.sqrt σ)⁻¹ * CFC.sqrt ρ)ᴴ
        = (CFC.sqrt σ)⁻¹ * (CFC.sqrt ρ * CFC.sqrt ρ) * (CFC.sqrt σ)⁻¹ := by
          rw [Matrix.conjTranspose_mul, hsqrt_ρ, hsqrt_σinv]; simp only [Matrix.mul_assoc]
      _ = (CFC.sqrt σ)⁻¹ * ρ * (CFC.sqrt σ)⁻¹ := by rw [CFC.sqrt_mul_sqrt_self ρ hρ.nonneg]
  have hX'X : star X * X = CFC.sqrt ρ * σ⁻¹ * CFC.sqrt ρ := by
    rw [Matrix.star_eq_conjTranspose]
    calc
      ((CFC.sqrt σ)⁻¹ * CFC.sqrt ρ)ᴴ * ((CFC.sqrt σ)⁻¹ * CFC.sqrt ρ)
        = CFC.sqrt ρ * ((CFC.sqrt σ)⁻¹ * (CFC.sqrt σ)⁻¹) * CFC.sqrt ρ := by
          rw [Matrix.conjTranspose_mul, hsqrt_ρ, hsqrt_σinv]; simp only [Matrix.mul_assoc]
      _ = CFC.sqrt ρ * σ⁻¹ * CFC.sqrt ρ := by rw [cfc_sqrt_inv_sq hσ]
  have hpsd2 : (CFC.sqrt ρ * σ⁻¹ * CFC.sqrt ρ).PosSemidef := by
    rw [← hX'X, Matrix.star_eq_conjTranspose]; exact Matrix.posSemidef_conjTranspose_mul_self X
  rw [maxRelativeEntropy_def, (relOp_posSemidef hρ σ).l2_opNorm_eq_maxEigenvalue.symm,
    hpsd2.l2_opNorm_eq_maxEigenvalue.symm, ← hXX, ← hX'X,
    CStarRing.norm_self_mul_star, CStarRing.norm_star_mul_self]

/-- **Quantum $\chi^2$-divergence** `χ²(ρ ‖ σ) = Re Tr((ρ - σ)² σ⁻¹)`. -/
noncomputable def quantumChiSq {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) : ℝ :=
  RCLike.re ((ρ - σ) ^ 2 * σ⁻¹).trace

/-- Definitional unfolding of `quantumChiSq`. -/
theorem quantumChiSq_def {n : Type*} [Fintype n] [DecidableEq n] (ρ σ : Matrix n n ℂ) :
    quantumChiSq ρ σ = RCLike.re ((ρ - σ) ^ 2 * σ⁻¹).trace := by rfl

private lemma trace_sq_sub_mul_inv {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) {σ : Matrix n n ℂ} (hσ : σ.PosDef) :
    ((ρ - σ) ^ 2 * σ⁻¹).trace = (ρ ^ 2 * σ⁻¹).trace - 2 * ρ.trace + σ.trace := by
  have hdet : IsUnit σ.det := (Matrix.isUnit_iff_isUnit_det σ).mp hσ.isUnit
  have hexp :
      (ρ - σ) ^ 2 * σ⁻¹ = ρ ^ 2 * σ⁻¹ - ρ * (σ * σ⁻¹) - σ * ρ * σ⁻¹ + σ * (σ * σ⁻¹) := by
    simp only [sq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
  have htr_mid : (σ * ρ * σ⁻¹).trace = ρ.trace := by
    rw [Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul σ hdet, Matrix.one_mul]
  rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.mul_nonsing_inv σ hdet,
    Matrix.mul_one, Matrix.mul_one, htr_mid]
  ring

/-- Expanded trace formula `χ²(ρ ‖ σ) = Re Tr(ρ² σ⁻¹) - 1` for density matrices `ρ, σ`. -/
theorem quantumChiSq_eq_re_trace_sq_mul_inv_sub_one {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) (hσ_pos : σ.PosDef) :
    quantumChiSq ρ σ = RCLike.re (ρ ^ 2 * σ⁻¹).trace - 1 := by
  rw [quantumChiSq_def, trace_sq_sub_mul_inv ρ hσ_pos, hρ.trace, hσ.trace,
    map_add, map_sub, RCLike.one_re]
  have htwo : RCLike.re (2 * (1 : ℂ)) = 2 := by simp
  rw [htwo]
  ring

private lemma trace_sigma_mul_relOp_sq {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) {σ : Matrix n n ℂ} (hσ : σ.PosDef) :
    (σ * (relOp ρ σ) ^ 2).trace = (ρ ^ 2 * σ⁻¹).trace := by
  have hss : CFC.sqrt σ * CFC.sqrt σ = σ := CFC.sqrt_mul_sqrt_self σ hσ.posSemidef.nonneg
  calc
    (σ * (relOp ρ σ) ^ 2).trace
      = ((CFC.sqrt σ * CFC.sqrt σ) *
          (((CFC.sqrt σ)⁻¹ * ρ * (CFC.sqrt σ)⁻¹) *
            ((CFC.sqrt σ)⁻¹ * ρ * (CFC.sqrt σ)⁻¹))).trace := by
        rw [relOp_def, sq]; nth_rw 1 [← hss]
    _ = (CFC.sqrt σ * (CFC.sqrt σ * (CFC.sqrt σ)⁻¹) * ρ *
          ((CFC.sqrt σ)⁻¹ * (CFC.sqrt σ)⁻¹) * ρ * (CFC.sqrt σ)⁻¹).trace := by
        simp only [Matrix.mul_assoc]
    _ = ((CFC.sqrt σ * ρ * σ⁻¹ * ρ) * (CFC.sqrt σ)⁻¹).trace := by
        rw [cfc_sqrt_mul_inv hσ, Matrix.mul_one, cfc_sqrt_inv_sq hσ]
    _ = ((CFC.sqrt σ)⁻¹ * (CFC.sqrt σ * ρ * σ⁻¹ * ρ)).trace := Matrix.trace_mul_comm _ _
    _ = (((CFC.sqrt σ)⁻¹ * CFC.sqrt σ) * ρ * σ⁻¹ * ρ).trace := by
        simp only [Matrix.mul_assoc]
    _ = (ρ * σ⁻¹ * ρ).trace := by rw [cfc_sqrt_inv_mul hσ, Matrix.one_mul]
    _ = (ρ * (ρ * σ⁻¹)).trace := Matrix.trace_mul_comm _ _
    _ = (ρ ^ 2 * σ⁻¹).trace := by rw [sq, Matrix.mul_assoc]

/-- Coincidence `D_{x² - 1}^{max}(ρ ‖ σ) = χ²(ρ ‖ σ)` for density matrices `ρ, σ`. -/
theorem maxFDivergence_sq_sub_one {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) (hσ_pos : σ.PosDef) :
    maxFDivergence (fun x ↦ x ^ 2 - 1) ρ σ = quantumChiSq ρ σ := by
  have hrel_herm : (relOp ρ σ).IsHermitian := (relOp_posSemidef hρ.posSemidef σ).isHermitian
  have hcfc : cfc (fun x : ℝ ↦ x ^ 2 - 1) (relOp ρ σ) = (relOp ρ σ) ^ 2 - 1 := by
    rw [cfc_sub (fun x : ℝ ↦ x ^ 2) (fun _ : ℝ ↦ (1 : ℝ)) (relOp ρ σ)
      ((relOp ρ σ).finite_real_spectrum.continuousOn _)
      ((relOp ρ σ).finite_real_spectrum.continuousOn _),
      cfc_pow_id (relOp ρ σ) 2 hrel_herm.isSelfAdjoint,
      cfc_const_one ℝ (relOp ρ σ) hrel_herm.isSelfAdjoint]
  rw [maxFDivergence_eq_re_trace_sigma_mul (fun x ↦ x ^ 2 - 1) ρ hσ_pos, ← relOp_def, hcfc,
    Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, trace_sigma_mul_relOp_sq ρ hσ_pos,
    hσ.trace, quantumChiSq_eq_re_trace_sq_mul_inv_sub_one hρ hσ hσ_pos]
  simp

/-- `D_{(x - 1)²}^{max}(ρ ‖ σ) = χ²(ρ ‖ σ)` for Hermitian `ρ` and positive definite `σ`. -/
theorem maxFDivergence_sub_one_sq {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (hσ_pos : σ.PosDef) :
    maxFDivergence (fun x ↦ (x - 1) ^ 2) ρ σ = quantumChiSq ρ σ := by
  have hrel_herm := relOp_isHermitian hρ σ
  have hcfc : cfc (fun x : ℝ ↦ (x - 1) ^ 2) (relOp ρ σ) = (relOp ρ σ - 1) ^ 2 := by
    have hsub : cfc (fun x : ℝ ↦ x - 1) (relOp ρ σ) = relOp ρ σ - 1 := by
      rw [cfc_sub (fun x : ℝ ↦ x) (fun _ : ℝ ↦ (1 : ℝ)) (relOp ρ σ)
        ((relOp ρ σ).finite_real_spectrum.continuousOn _)
        ((relOp ρ σ).finite_real_spectrum.continuousOn _),
        cfc_id' ℝ (relOp ρ σ) hrel_herm.isSelfAdjoint,
        cfc_const_one ℝ (relOp ρ σ) hrel_herm.isSelfAdjoint]
    rw [← hsub, ← cfc_pow (fun x : ℝ ↦ x - 1) 2 (relOp ρ σ)
      ((relOp ρ σ).finite_real_spectrum.continuousOn _) hrel_herm.isSelfAdjoint]
  have hexp_rel :
      σ * (relOp ρ σ - 1) ^ 2 = σ * (relOp ρ σ) ^ 2 - σ * relOp ρ σ - σ * relOp ρ σ + σ := by
    simp only [sq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.one_mul]; abel
  rw [maxFDivergence_eq_re_trace_sigma_mul (fun x ↦ (x - 1) ^ 2) ρ hσ_pos, ← relOp_def, hcfc,
    hexp_rel, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
    trace_sigma_mul_relOp_sq ρ hσ_pos, trace_sigma_mul_relOp ρ hσ_pos, quantumChiSq_def,
    trace_sq_sub_mul_inv ρ hσ_pos]
  congr 2; ring

/-- For $f(x) = |x - 1|$,
`D_{|x - 1|}^{max}(ρ ‖ σ) = Re Tr(σ^{1/2} |σ^{-1/2} (ρ - σ) σ^{-1/2}| σ^{1/2})`. -/
theorem maxFDivergence_abs_sub_one_eq_re_trace_abs {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (hσ_pos : σ.PosDef) :
    maxFDivergence (fun x ↦ |x - 1|) ρ σ =
      RCLike.re (CFC.sqrt σ * CFC.abs ((CFC.sqrt σ)⁻¹ * (ρ - σ) * (CFC.sqrt σ)⁻¹) *
        CFC.sqrt σ).trace := by
  have hrel_herm : ((CFC.sqrt σ)⁻¹ * ρ * (CFC.sqrt σ)⁻¹).IsHermitian := by
    simpa only [relOp_def] using relOp_isHermitian hρ σ
  have hsub : cfc (fun x : ℝ ↦ x - 1) ((CFC.sqrt σ)⁻¹ * ρ * (CFC.sqrt σ)⁻¹) =
      (CFC.sqrt σ)⁻¹ * (ρ - σ) * (CFC.sqrt σ)⁻¹ := by
    rw [cfc_sub (fun x : ℝ ↦ x) (fun _ : ℝ ↦ (1 : ℝ)) ((CFC.sqrt σ)⁻¹ * ρ * (CFC.sqrt σ)⁻¹)
      (((CFC.sqrt σ)⁻¹ * ρ * (CFC.sqrt σ)⁻¹).finite_real_spectrum.continuousOn _)
      (((CFC.sqrt σ)⁻¹ * ρ * (CFC.sqrt σ)⁻¹).finite_real_spectrum.continuousOn _),
      cfc_id' ℝ _ hrel_herm.isSelfAdjoint, cfc_const_one ℝ _ hrel_herm.isSelfAdjoint]
    have hss : CFC.sqrt σ * CFC.sqrt σ = σ := CFC.sqrt_mul_sqrt_self σ hσ_pos.posSemidef.nonneg
    have h1 : (CFC.sqrt σ)⁻¹ * σ * (CFC.sqrt σ)⁻¹ = 1 := by
      have hmul : (CFC.sqrt σ)⁻¹ * (CFC.sqrt σ * CFC.sqrt σ) * (CFC.sqrt σ)⁻¹ = 1 := by
        simp only [Matrix.mul_assoc, cfc_sqrt_mul_inv hσ_pos, Matrix.mul_one,
          cfc_sqrt_inv_mul hσ_pos]
      simpa only [hss] using hmul
    rw [← h1, ← Matrix.sub_mul, ← Matrix.mul_sub]
  have habs_fn : (fun x : ℝ ↦ |x - 1|) = (fun x : ℝ ↦ ‖x - 1‖) := funext fun x ↦ Real.norm_eq_abs _
  have hsub_sa : IsSelfAdjoint ((CFC.sqrt σ)⁻¹ * (ρ - σ) * (CFC.sqrt σ)⁻¹) := by
    have hh : ((CFC.sqrt σ)⁻¹ * (ρ - σ) * (CFC.sqrt σ)⁻¹).IsHermitian := by
      simpa only [relOp_def] using relOp_isHermitian (hρ.sub hσ_pos.isHermitian) σ
    exact hh.isSelfAdjoint
  have hcomp :
      cfc (fun x : ℝ ↦ ‖x - 1‖) ((CFC.sqrt σ)⁻¹ * ρ * (CFC.sqrt σ)⁻¹) =
        CFC.abs ((CFC.sqrt σ)⁻¹ * (ρ - σ) * (CFC.sqrt σ)⁻¹) := by
    rw [cfc_comp' (fun x : ℝ ↦ ‖x‖) (fun x : ℝ ↦ x - 1) ((CFC.sqrt σ)⁻¹ * ρ * (CFC.sqrt σ)⁻¹)
      (((CFC.sqrt σ)⁻¹ * ρ * (CFC.sqrt σ)⁻¹).finite_real_spectrum.image _ |>.continuousOn _)
      (((CFC.sqrt σ)⁻¹ * ρ * (CFC.sqrt σ)⁻¹).finite_real_spectrum.continuousOn _)
      hrel_herm.isSelfAdjoint, hsub, CFC.abs_eq_cfc_norm _ hsub_sa]
  rw [maxFDivergence_def, habs_fn, hcomp]

end Specializations

/-! ### Section 5: Data Processing Inequality and Concrete Inhabitants -/

section DataProcessing

/-- Data processing inequality on the explicit classical states `(r, s)`: for any operator convex
function `f` and any quantum channel `W`, `D_f^{max}(W(r) ‖ W(s)) ≤ D_f(r ‖ s)`. -/
theorem thm_dpi_rs.{u, v} {f : ℝ → ℝ} (hf : IsOperatorConvex.{max u v} f)
    {n : Type u} [Fintype n] [DecidableEq n] {m : Type v} [Fintype m] [DecidableEq m]
    (W : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) (hW : IsQuantumChannel W)
    (ρ σ : Matrix n n ℂ) (hρ : ρ.IsDensityMatrix) (hσ_pos : σ.PosDef)
    (hWs_pos : (W (maxDivStateS ρ σ hρ hσ_pos)).PosDef) :
    maxFDivergence f (W (maxDivStateR ρ σ hρ hσ_pos)) (W (maxDivStateS ρ σ hρ hσ_pos)) ≤
      classicalFDiv f (maxDivDistR ρ σ hρ hσ_pos) (maxDivDistS ρ σ hρ hσ_pos) := by
  let hrel := relOp_posSemidef hρ.posSemidef σ
  let u := hrel.isHermitian.eigenvectorBasis
  let r := maxDivDistR ρ σ hρ hσ_pos
  let s := maxDivDistS ρ σ hρ hσ_pos
  let σtilde := W (maxDivStateS ρ σ hρ hσ_pos)
  let ρtilde := W (maxDivStateR ρ σ hρ hσ_pos)
  have hs_pos := maxDivDistS_pos ρ σ hρ hσ_pos
  let τ : n → Matrix m m ℂ := fun i ↦
    (s i : ℂ) • ((CFC.sqrt σtilde)⁻¹ * W (rankOneProj (u i)) * (CFC.sqrt σtilde)⁻¹)
  have hτ_psd : ∀ i, (τ i).PosSemidef := fun i ↦ by
    dsimp only [τ]
    have hsm : (s i : ℂ) • ((CFC.sqrt σtilde)⁻¹ * W (rankOneProj (u i)) * (CFC.sqrt σtilde)⁻¹) =
        s i • ((CFC.sqrt σtilde)⁻¹ * W (rankOneProj (u i)) * (CFC.sqrt σtilde)⁻¹) := by
      ext a b; simp [Complex.real_smul]
    rw [hsm]
    have hrel_psd :
        ((CFC.sqrt σtilde)⁻¹ * W (rankOneProj (u i)) * (CFC.sqrt σtilde)⁻¹).PosSemidef := by
      simpa only [relOp_def] using
        relOp_posSemidef (hW.posSemidef (rankOneProj_posSemidef (u i))) σtilde
    exact hrel_psd.smul (hs_pos i).le
  have hτ_sum : ∑ i, τ i = 1 := by
    have hsum_s : ∑ i, (s i : ℂ) • W (rankOneProj (u i)) = σtilde := by
      change ∑ i, (s i : ℂ) • W (rankOneProj (u i)) = W (maxDivStateS ρ σ hρ hσ_pos)
      rw [maxDivStateS_def, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (map_smul W (s i : ℂ) (rankOneProj (u i))).symm
    have hss : CFC.sqrt σtilde * CFC.sqrt σtilde = σtilde :=
      CFC.sqrt_mul_sqrt_self σtilde hWs_pos.posSemidef.nonneg
    have hmul : (CFC.sqrt σtilde)⁻¹ * (CFC.sqrt σtilde * CFC.sqrt σtilde) *
        (CFC.sqrt σtilde)⁻¹ = 1 := by
      calc (CFC.sqrt σtilde)⁻¹ * (CFC.sqrt σtilde * CFC.sqrt σtilde) * (CFC.sqrt σtilde)⁻¹
          = ((CFC.sqrt σtilde)⁻¹ * CFC.sqrt σtilde) *
              (CFC.sqrt σtilde * (CFC.sqrt σtilde)⁻¹) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [cfc_sqrt_inv_mul hWs_pos, cfc_sqrt_mul_inv hWs_pos, Matrix.one_mul]
    calc
      ∑ i, τ i
        = (CFC.sqrt σtilde)⁻¹ * (∑ i, (s i : ℂ) • W (rankOneProj (u i))) *
            (CFC.sqrt σtilde)⁻¹ := by
          simp only [τ, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
      _ = (CFC.sqrt σtilde)⁻¹ * σtilde * (CFC.sqrt σtilde)⁻¹ := by rw [hsum_s]
      _ = 1 := by simpa only [hss] using hmul
  have hweighted_sum : ∑ i, (r i / s i) • τ i = relOp ρtilde σtilde := by
    have hsum_r : ∑ i, (r i : ℂ) • W (rankOneProj (u i)) = ρtilde := by
      change ∑ i, (r i : ℂ) • W (rankOneProj (u i)) = W (maxDivStateR ρ σ hρ hσ_pos)
      rw [maxDivStateR_def, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (map_smul W (r i : ℂ) (rankOneProj (u i))).symm
    have hterm : ∀ i, (r i / s i) • τ i =
        (r i : ℂ) • ((CFC.sqrt σtilde)⁻¹ * W (rankOneProj (u i)) * (CFC.sqrt σtilde)⁻¹) := by
      intro i
      dsimp only [τ]
      have hsm1 : ∀ (c : ℝ) (M : Matrix m m ℂ), c • M = (c : ℂ) • M := fun c M ↦ by
        ext a b; simp [Complex.real_smul]
      rw [hsm1, smul_smul, ← Complex.ofReal_mul, div_mul_cancel₀ _ (hs_pos i).ne']
    simp_rw [hterm]
    calc
      ∑ i, (r i : ℂ) • ((CFC.sqrt σtilde)⁻¹ * W (rankOneProj (u i)) * (CFC.sqrt σtilde)⁻¹)
        = (CFC.sqrt σtilde)⁻¹ * (∑ i, (r i : ℂ) • W (rankOneProj (u i))) *
            (CFC.sqrt σtilde)⁻¹ := by
          simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
      _ = relOp ρtilde σtilde := by rw [hsum_r, relOp_def]
  have hjensen := lem_opconvex hf
    (fun i ↦ div_nonneg (mul_nonneg (hrel.eigenvalues_nonneg i) (hs_pos i).le) (hs_pos i).le)
    hτ_psd hτ_sum
  simp_rw [← maxDivDistR_def] at hjensen
  change cfc f (∑ i, (r i / s i) • τ i) ≤ ∑ i, f (r i / s i) • τ i at hjensen
  rw [hweighted_sum] at hjensen
  have htr_nonneg : 0 ≤ RCLike.re (CFC.sqrt σtilde *
      ((∑ i, f (r i / s i) • τ i) - cfc f (relOp ρtilde σtilde)) * CFC.sqrt σtilde).trace :=
    (Complex.nonneg_iff.mp
      (posSemidef_hermitian_mul_mul (Matrix.le_iff.mp hjensen)
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σtilde)).isHermitian).trace_nonneg).1
  have hsand_τ : ∀ i, (CFC.sqrt σtilde * τ i * CFC.sqrt σtilde).trace = ((s i : ℝ) : ℂ) := by
    intro i; dsimp only [τ]
    calc
      (CFC.sqrt σtilde * ((s i : ℂ) • ((CFC.sqrt σtilde)⁻¹ * W (rankOneProj (u i)) *
          (CFC.sqrt σtilde)⁻¹)) * CFC.sqrt σtilde).trace
        = ((s i : ℂ) • ((CFC.sqrt σtilde * (CFC.sqrt σtilde)⁻¹) * W (rankOneProj (u i)) *
            ((CFC.sqrt σtilde)⁻¹ * CFC.sqrt σtilde))).trace := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = ((s i : ℝ) : ℂ) := by
          rw [cfc_sqrt_mul_inv hWs_pos, cfc_sqrt_inv_mul hWs_pos, Matrix.one_mul, Matrix.mul_one,
            Matrix.trace_smul, smul_eq_mul, ((isQuantumChannel_def W).mp hW).2 (rankOneProj (u i)),
            trace_rankOneProj_orthonormal u i, mul_one]
  have hexp_diff :
      CFC.sqrt σtilde * ((∑ i, f (r i / s i) • τ i) - cfc f (relOp ρtilde σtilde)) *
        CFC.sqrt σtilde =
        (∑ i, (f (r i / s i) : ℂ) • (CFC.sqrt σtilde * τ i * CFC.sqrt σtilde)) -
          CFC.sqrt σtilde * cfc f (relOp ρtilde σtilde) * CFC.sqrt σtilde := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sum, Matrix.sum_mul]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
      have hsm1 : ∀ (c : ℝ) (M : Matrix m m ℂ), c • M = (c : ℂ) • M := fun c M ↦ by
        ext a b; simp [Complex.real_smul]
      rw [hsm1, Matrix.mul_smul, Matrix.smul_mul]
  rw [hexp_diff, Matrix.trace_sub, map_sub, Matrix.trace_sum, map_sum] at htr_nonneg
  have hsum_eq :
      ∑ i, RCLike.re ((f (r i / s i) : ℂ) • (CFC.sqrt σtilde * τ i * CFC.sqrt σtilde)).trace =
        classicalFDiv f r s := by
    rw [classicalFDiv_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.trace_smul, smul_eq_mul, hsand_τ i, ← Complex.ofReal_mul]; simp
  rw [hsum_eq] at htr_nonneg; rw [maxFDivergence_def, ← relOp_def]; linarith

/-- Data processing inequality on classical states in maximal-divergence form:
`D_f^{max}(W(r) ‖ W(s)) ≤ D_f^{max}(r ‖ s)` for any operator convex `f` and quantum channel `W`. -/
theorem thm_dpi_rs_maxFDivergence.{u, v} {f : ℝ → ℝ} (hf : IsOperatorConvex.{max u v} f)
    {n : Type u} [Fintype n] [DecidableEq n] {m : Type v} [Fintype m] [DecidableEq m]
    (W : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) (hW : IsQuantumChannel W)
    (ρ σ : Matrix n n ℂ) (hρ : ρ.IsDensityMatrix) (hσ_pos : σ.PosDef)
    (hWs_pos : (W (maxDivStateS ρ σ hρ hσ_pos)).PosDef) :
    maxFDivergence f (W (maxDivStateR ρ σ hρ hσ_pos)) (W (maxDivStateS ρ σ hρ hσ_pos)) ≤
      maxFDivergence f (maxDivStateR ρ σ hρ hσ_pos) (maxDivStateS ρ σ hρ hσ_pos) := by
  rw [maxFDivergence_maxDivState f ρ σ hρ hσ_pos]
  exact thm_dpi_rs hf W hW ρ σ hρ hσ_pos hWs_pos

/-- Upper bound `D_f^{max}(W(r) ‖ W(s)) ≤ D_f^{max}(ρ ‖ σ)` for any operator convex function `f`
and quantum channel `W`. -/
theorem thm_dpi_rs_le_rho_sigma.{u, v} {f : ℝ → ℝ} (hf : IsOperatorConvex.{max u v} f)
    {n : Type u} [Fintype n] [DecidableEq n] {m : Type v} [Fintype m] [DecidableEq m]
    (W : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) (hW : IsQuantumChannel W)
    (ρ σ : Matrix n n ℂ) (hρ : ρ.IsDensityMatrix) (hσ_pos : σ.PosDef)
    (hWs_pos : (W (maxDivStateS ρ σ hρ hσ_pos)).PosDef) :
    maxFDivergence f (W (maxDivStateR ρ σ hρ hσ_pos)) (W (maxDivStateS ρ σ hρ hσ_pos)) ≤
      maxFDivergence f ρ σ := by
  rw [maxFDivergence_eq_classicalFDiv_maxDivDist f ρ σ hρ hσ_pos]
  exact thm_dpi_rs hf W hW ρ σ hρ hσ_pos hWs_pos

/-- Equality holds in `thm_dpi_rs` when `W = maxDivChannel ρ σ hρ hσ_pos`. -/
theorem thm_dpi_eq_of_maxDivChannel (f : ℝ → ℝ)
    {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.IsDensityMatrix) (hσ_pos : σ.PosDef) :
    maxFDivergence f (maxDivChannel ρ σ hρ hσ_pos (maxDivStateR ρ σ hρ hσ_pos))
      (maxDivChannel ρ σ hρ hσ_pos (maxDivStateS ρ σ hρ hσ_pos)) =
      classicalFDiv f (maxDivDistR ρ σ hρ hσ_pos) (maxDivDistS ρ σ hρ hσ_pos) := by
  rw [maxDivChannel_apply_stateR ρ σ hρ hσ_pos, maxDivChannel_apply_stateS ρ σ hρ hσ_pos]
  exact maxFDivergence_eq_classicalFDiv_maxDivDist f ρ σ hρ hσ_pos

/-- **Quantum Data Processing Inequality for `maxFDivergence`**: for any operator convex function
`f` and any quantum channel `W`, `D_f^{max}(W(ρ) ‖ W(σ)) ≤ D_f^{max}(ρ ‖ σ)`. -/
theorem thm_dpi.{u, v} {f : ℝ → ℝ} (hf : IsOperatorConvex.{max u v} f)
    {n : Type u} [Fintype n] [DecidableEq n] {m : Type v} [Fintype m] [DecidableEq m]
    (W : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) (hW : IsQuantumChannel W)
    (ρ σ : Matrix n n ℂ) (hρ : ρ.IsDensityMatrix) (hσ_pos : σ.PosDef) (hWσ_pos : (W σ).PosDef) :
    maxFDivergence f (W ρ) (W σ) ≤ maxFDivergence f ρ σ := by
  let V := maxDivChannel ρ σ hρ hσ_pos
  have hWVs_pos : ((W.comp V) (maxDivStateS ρ σ hρ hσ_pos)).PosDef := by
    change (W (V (maxDivStateS ρ σ hρ hσ_pos))).PosDef
    rw [maxDivChannel_apply_stateS ρ σ hρ hσ_pos]; exact hWσ_pos
  have h1 := thm_dpi_rs hf (W.comp V) (hW.comp (isQuantumChannel_maxDivChannel ρ σ hρ hσ_pos))
    ρ σ hρ hσ_pos hWVs_pos
  have hR : (W.comp V) (maxDivStateR ρ σ hρ hσ_pos) = W ρ := by
    change W (V (maxDivStateR ρ σ hρ hσ_pos)) = W ρ; rw [maxDivChannel_apply_stateR ρ σ hρ hσ_pos]
  have hS : (W.comp V) (maxDivStateS ρ σ hρ hσ_pos) = W σ := by
    change W (V (maxDivStateS ρ σ hρ hσ_pos)) = W σ; rw [maxDivChannel_apply_stateS ρ σ hρ hσ_pos]
  rwa [hR, hS, ← maxFDivergence_eq_classicalFDiv_maxDivDist f ρ σ hρ hσ_pos] at h1

/-- `maxFDivergence f` is a quantum $f$-divergence when `f` is convex with `f 1 = 0` and
operator convex. -/
theorem isQuantumFDivergence_maxFDivergence.{u} {f : ℝ → ℝ}
    (hf_conv : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0) (hf_op : IsOperatorConvex.{u} f) :
    IsQuantumFDivergence.{u} f (maxFDivergence f) :=
  (isQuantumFDivergence_def f (maxFDivergence f)).mpr
    ⟨fun _ _ hρ hσ hσ_pos ↦ maxFDivergence_nonneg hf_conv hf1 hρ hσ hσ_pos,
     fun _ _ hρ _ hσ_pos _ u p q hp hq ↦
       maxFDivergence_eq_classicalFDiv_of_commute f hρ.isHermitian hσ_pos u p q hp hq,
     fun W hW ρ σ hρ _ hσ_pos hWσ_pos ↦ thm_dpi hf_op W hW ρ σ hρ hσ_pos hWσ_pos⟩

/-- Trace distance `‖ρ - σ‖₁` is a quantum $f$-divergence for $f(x) = |x - 1|$. -/
theorem isQuantumFDivergence_traceNorm.{u} :
    IsQuantumFDivergence.{u} (fun x ↦ |x - 1|) (fun ρ σ ↦ (ρ - σ).traceNorm) := by
  rw [isQuantumFDivergence_def]
  refine ⟨fun ρ σ _ _ _ ↦ Matrix.traceNorm_nonneg _, ?_, ?_⟩
  · intro n _ _ ρ σ _ _ hσ_pos _ u p q hp hq
    have hq_pos := posDef_eigenvalues_pos hσ_pos u q hq
    let U : Matrix n n ℂ := (EuclideanSpace.basisFun n ℂ).toBasis.toMatrix u.toBasis
    have hU : U ∈ Matrix.unitaryGroup n ℂ :=
      (EuclideanSpace.basisFun n ℂ).toMatrix_orthonormalBasis_mem_unitary u
    have hρ_sum := eq_sum_rankOneProj_of_eig ρ u p hp
    have hσ_sum := eq_sum_rankOneProj_of_eig σ u q hq
    have hU_diag : U * Matrix.diagonal (fun i ↦ ((p i - q i : ℝ) : ℂ)) * star U = ρ - σ := by
      have hU_entry (x y : n) : U x y = (u y).ofLp x := by
        simp [U, Module.Basis.toMatrix_apply, EuclideanSpace.basisFun_toBasis]
      rw [hρ_sum, hσ_sum, ← Finset.sum_sub_distrib]
      ext a b
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, Matrix.star_apply, Matrix.sum_apply, Matrix.sub_apply,
        Matrix.smul_apply, rankOneProj_apply, smul_eq_mul, hU_entry]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Complex.ofReal_sub]
      ring
    have htn : (ρ - σ).traceNorm = ∑ i, |p i - q i| := by
      let Uu : Matrix.unitaryGroup n ℂ := ⟨U, hU⟩
      let D : Matrix n n ℂ := Matrix.diagonal fun i ↦ ((p i - q i : ℝ) : ℂ)
      have hconj : (U * D * star U).traceNorm = D.traceNorm := by
        calc
          (U * D * star U).traceNorm
            = ((Uu : Matrix n n ℂ) * D * (star Uu : Matrix n n ℂ)).traceNorm := rfl
          _ = ((Uu : Matrix n n ℂ) * D).traceNorm := Matrix.traceNorm_mul_unitary _ (star Uu)
          _ = D.traceNorm := Matrix.traceNorm_unitary_mul Uu D
      rw [← hU_diag, hconj, Matrix.traceNorm_diagonal]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Complex.norm_real, Real.norm_eq_abs]
    rw [htn, classicalFDiv_def]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [div_sub_one (hq_pos i).ne', abs_div, abs_of_pos (hq_pos i),
        div_mul_cancel₀ _ (hq_pos i).ne']
  · intro n m _ _ _ _ W hW ρ σ hρ hσ _ _
    exact hW.traceNorm_sub_le hρ.isHermitian hσ.isHermitian

/-- Extended-real trace distance `((ρ - σ).traceNorm : EReal)` is an `EReal`-valued quantum
$f$-divergence for $f(x) = |x - 1|$. -/
theorem isQuantumFDivergenceEReal_traceNorm.{u} :
    IsQuantumFDivergenceEReal.{u} (fun x ↦ |x - 1|) (fun ρ σ ↦ ((ρ - σ).traceNorm : EReal)) := by
  rw [isQuantumFDivergenceEReal_def]
  refine ⟨fun ρ σ _ _ ↦ EReal.coe_nonneg.mpr (Matrix.traceNorm_nonneg _), ?_, ?_⟩
  · intro n _ _ ρ σ hρ hσ hσ_pos hcomm u p q hp hq
    exact congrArg Real.toEReal
      (isQuantumFDivergence_traceNorm.commute_eq hρ hσ hσ_pos hcomm u p q hp hq)
  · intro n m _ _ _ _ W hW ρ σ hρ hσ
    exact EReal.coe_le_coe_iff.mpr (hW.traceNorm_sub_le hρ.isHermitian hσ.isHermitian)

private lemma isQuantumFDivergence_congr.{u} {f : ℝ → ℝ}
    {D₁ D₂ : ∀ {n : Type u} [Fintype n] [DecidableEq n], Matrix n n ℂ → Matrix n n ℂ → ℝ}
    (hD₂ : IsQuantumFDivergence.{u} f D₂)
    (heq : ∀ {n : Type u} [Fintype n] [DecidableEq n] (ρ σ : Matrix n n ℂ),
      ρ.IsDensityMatrix → σ.IsDensityMatrix → σ.PosDef → D₁ ρ σ = D₂ ρ σ) :
    IsQuantumFDivergence.{u} f D₁ := by
  rw [isQuantumFDivergence_def]
  refine ⟨fun ρ σ hρ hσ hσ_pos ↦ ?_,
    fun ρ σ hρ hσ hσ_pos hcomm u p q hp hq ↦ ?_,
    fun W hW ρ σ hρ hσ hσ_pos hWσ_pos ↦ ?_⟩
  · rw [heq ρ σ hρ hσ hσ_pos]
    exact hD₂.nonneg hρ hσ hσ_pos
  · exact (heq ρ σ hρ hσ hσ_pos).trans (hD₂.commute_eq hρ hσ hσ_pos hcomm u p q hp hq)
  · rw [heq (W ρ) (W σ) (hW.isDensityMatrix hρ) (hW.isDensityMatrix hσ) hWσ_pos,
      heq ρ σ hρ hσ hσ_pos]
    exact hD₂.dpi W hW hρ hσ hσ_pos hWσ_pos

private lemma convexOn_sq_sub_one_Ici : ConvexOn ℝ (Set.Ici 0) (fun x : ℝ ↦ x ^ 2 - 1) := by
  refine ⟨convex_Ici 0, fun x _ y _ a b ha hb hab ↦ ?_⟩
  dsimp only [smul_eq_mul]
  have hsq : a * (x ^ 2 - 1) + b * (y ^ 2 - 1) - ((a * x + b * y) ^ 2 - 1) =
      a * b * (x - y) ^ 2 := by
    calc a * (x ^ 2 - 1) + b * (y ^ 2 - 1) - ((a * x + b * y) ^ 2 - 1)
        = 1 * (a * x ^ 2 + b * y ^ 2) - (a * x + b * y) ^ 2 + (1 - (a + b)) := by ring
      _ = (a + b) * (a * x ^ 2 + b * y ^ 2) - (a * x + b * y) ^ 2 + (1 - (a + b)) := by
          nth_rw 1 [← hab]
      _ = a * b * (x - y) ^ 2 + (1 - (a + b)) := by ring
      _ = a * b * (x - y) ^ 2 := by rw [hab, sub_self, add_zero]
  have hnonneg : 0 ≤ a * b * (x - y) ^ 2 := by positivity
  linarith

private lemma convexOn_sub_one_sq_Ici : ConvexOn ℝ (Set.Ici 0) (fun x : ℝ ↦ (x - 1) ^ 2) := by
  refine ⟨convex_Ici 0, fun x _ y _ a b ha hb hab ↦ ?_⟩
  dsimp only [smul_eq_mul]
  have hsq : a * (x - 1) ^ 2 + b * (y - 1) ^ 2 - (a * x + b * y - 1) ^ 2 =
      a * b * (x - y) ^ 2 := by
    calc a * (x - 1) ^ 2 + b * (y - 1) ^ 2 - (a * x + b * y - 1) ^ 2
        = 1 * (a * (x - 1) ^ 2 + b * (y - 1) ^ 2) - (a * x + b * y - 1) ^ 2 := by ring
      _ = (a + b) * (a * (x - 1) ^ 2 + b * (y - 1) ^ 2) -
            (a * x + b * y - (a + b)) ^ 2 := by rw [hab]
      _ = a * b * (x - y) ^ 2 := by ring
  have hnonneg : 0 ≤ a * b * (x - y) ^ 2 := by positivity
  linarith

/-- Quantum $\chi^2$-divergence `quantumChiSq` is a quantum $f$-divergence for $f(x) = x^2 - 1$. -/
theorem isQuantumFDivergence_quantumChiSq.{u} :
    IsQuantumFDivergence.{u} (fun x ↦ x ^ 2 - 1) quantumChiSq :=
  isQuantumFDivergence_congr
    (isQuantumFDivergence_maxFDivergence
      convexOn_sq_sub_one_Ici (by norm_num) isOperatorConvex_sq_sub_one.{u})
    (fun _ _ hρ hσ hσ_pos ↦ (maxFDivergence_sq_sub_one hρ hσ hσ_pos).symm)

/-- Quantum $\chi^2$-divergence `quantumChiSq` is a quantum $f$-divergence for
$f(x) = (x - 1)^2$. -/
theorem isQuantumFDivergence_quantumChiSq_sub_one_sq.{u} :
    IsQuantumFDivergence.{u} (fun x ↦ (x - 1) ^ 2) quantumChiSq :=
  isQuantumFDivergence_congr
    (isQuantumFDivergence_maxFDivergence convexOn_sub_one_sq_Ici (by norm_num)
      isOperatorConvex_sub_one_sq.{u})
    (fun _ _ hρ _ hσ_pos ↦ (maxFDivergence_sub_one_sq hρ.isHermitian hσ_pos).symm)

/-- A finite positive operator-valued measure (POVM) of size `m` on `Matrix n n ℂ`. -/
def IsPOVM {n : Type*} [DecidableEq n] {m : ℕ}
    (E : Fin m → Matrix n n ℂ) : Prop :=
  (∀ k, (E k).PosSemidef) ∧ ∑ k, E k = 1

/-- Definitional characterization of `IsPOVM`. -/
@[simp, grind =]
theorem isPOVM_def {n : Type*} [DecidableEq n] {m : ℕ}
    (E : Fin m → Matrix n n ℂ) :
    IsPOVM E ↔ (∀ k, (E k).PosSemidef) ∧ ∑ k, E k = 1 := by exact Iff.rfl

/-- Classical outcome probability distribution induced by measuring `ρ` with a POVM `E`. -/
noncomputable def povmDist {n : Type*} [Fintype n] {m : ℕ}
    (E : Fin m → Matrix n n ℂ) (ρ : Matrix n n ℂ) (k : Fin m) : ℝ :=
  RCLike.re (E k * ρ).trace

/-- Definitional unfolding of `povmDist`. -/
theorem povmDist_def {n : Type*} [Fintype n] {m : ℕ}
    (E : Fin m → Matrix n n ℂ) (ρ : Matrix n n ℂ) (k : Fin m) :
    povmDist E ρ k = RCLike.re (E k * ρ).trace := by rfl

/-- **Measured $f$-divergence** between `ρ` and `σ`, defined as the supremum of
`classicalFDiv f (povmDist E ρ) (povmDist E σ)` over all finite POVMs `E`. -/
noncomputable def measuredFDivergence (f : ℝ → ℝ) {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) : ℝ :=
  sSup {v : ℝ | ∃ (m : ℕ) (E : Fin m → Matrix n n ℂ),
    IsPOVM E ∧ v = classicalFDiv f (povmDist E ρ) (povmDist E σ)}

/-- Definitional unfolding of `measuredFDivergence`. -/
theorem measuredFDivergence_def (f : ℝ → ℝ) {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) :
    measuredFDivergence f ρ σ =
      sSup {v : ℝ | ∃ (m : ℕ) (E : Fin m → Matrix n n ℂ),
        IsPOVM E ∧ v = classicalFDiv f (povmDist E ρ) (povmDist E σ)} := by rfl

private lemma re_trace_mul_nonneg_of_posSemidef {n : Type*} [Fintype n]
    {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ RCLike.re (A * B).trace := by
  classical
  have hh : (CFC.sqrt A).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have htr : (A * B).trace = (CFC.sqrt A * B * CFC.sqrt A).trace := by
    calc
      (A * B).trace = (CFC.sqrt A * (CFC.sqrt A * B)).trace := by
        rw [← Matrix.mul_assoc, CFC.sqrt_mul_sqrt_self A hA.nonneg]
      _ = (CFC.sqrt A * B * CFC.sqrt A).trace := Matrix.trace_mul_comm _ _
  rw [htr]; exact (Complex.nonneg_iff.mp (posSemidef_hermitian_mul_mul hB hh).trace_nonneg).1

private lemma isProbDist_povmDist {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    {E : Fin m → Matrix n n ℂ} (hE : IsPOVM E) {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) :
    IsProbDist (povmDist E ρ) := by
  rw [isProbDist_iff]
  refine ⟨fun k ↦ re_trace_mul_nonneg_of_posSemidef (hE.1 k) hρ.posSemidef, ?_⟩
  simp only [povmDist_def, ← map_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, hE.2, Matrix.one_mul,
    hρ.re_trace]

private lemma measuredFDivergence_set_nonempty (f : ℝ → ℝ)
    {n : Type*} [Fintype n] [DecidableEq n] (ρ σ : Matrix n n ℂ) :
    {v : ℝ | ∃ (m : ℕ) (E : Fin m → Matrix n n ℂ),
      IsPOVM E ∧ v = classicalFDiv f (povmDist E ρ) (povmDist E σ)}.Nonempty :=
  ⟨_, 1, fun _ ↦ 1, ⟨fun _ ↦ Matrix.PosSemidef.one, by simp⟩, rfl⟩

private lemma measuredFDivergence_set_bddAbove {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f)
    {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) (hσ_pos : σ.PosDef) :
    BddAbove {v : ℝ | ∃ (m : ℕ) (E : Fin m → Matrix n n ℂ),
      IsPOVM E ∧ v = classicalFDiv f (povmDist E ρ) (povmDist E σ)} := by
  let R := relOp ρ σ
  have hR : R.PosSemidef := relOp_posSemidef hρ.posSemidef σ
  let M : ℝ := RCLike.re R.trace + 1
  have hR_tr_nn : 0 ≤ RCLike.re R.trace := (Complex.nonneg_iff.mp hR.trace_nonneg).1
  have hM_pos : 0 < M := by dsimp only [M]; linarith
  have hR_le : R ≤ M • (1 : Matrix n n ℂ) := by
    rw [Matrix.le_iff]
    let u := hR.isHermitian.eigenvectorBasis
    let d := hR.isHermitian.eigenvalues
    have hsm1 : ∀ (c : ℝ) (A : Matrix n n ℂ), c • A = (c : ℂ) • A := fun c A ↦ by
      ext a b; simp [Complex.real_smul]
    have hdiff : M • (1 : Matrix n n ℂ) - R = ∑ i, ((M - d i : ℝ) : ℂ) • rankOneProj (u i) := by
      have hR_eq : R = ∑ i, (d i : ℂ) • rankOneProj (u i) :=
        isHermitian_eq_sum_rankOneProj hR.isHermitian
      rw [← sum_rankOneProj_eq_one u, hsm1, Finset.smul_sum]
      calc ∑ x, (M : ℂ) • rankOneProj (u x) - R
          = ∑ x, (M : ℂ) • rankOneProj (u x) - ∑ i, (d i : ℂ) • rankOneProj (u i) :=
            congrArg (fun Z ↦ ∑ x, (M : ℂ) • rankOneProj (u x) - Z) hR_eq
        _ = ∑ i, ((M - d i : ℝ) : ℂ) • rankOneProj (u i) := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [← sub_smul, Complex.ofReal_sub]
    have hd_nn : ∀ i, 0 ≤ M - d i := fun i ↦ by
      have hdi_le : d i ≤ RCLike.re R.trace := by
        rw [hR.isHermitian.trace_eq_sum_eigenvalues, map_sum]; simp only [RCLike.ofReal_re]
        exact Finset.single_le_sum (fun j _ ↦ hR.eigenvalues_nonneg j) (Finset.mem_univ i)
      dsimp only [M]; linarith
    rw [hdiff]
    exact Matrix.posSemidef_sum Finset.univ fun i _ ↦ by
      rw [← hsm1]; exact (rankOneProj_posSemidef (u i)).smul (hd_nn i)
  have hρ_le : ρ ≤ M • σ := by
    rw [Matrix.le_iff]
    have hmat_eq : CFC.sqrt σ * (M • (1 : Matrix n n ℂ) - R) * CFC.sqrt σ = M • σ - ρ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        CFC.sqrt_mul_sqrt_self σ hσ_pos.posSemidef.nonneg]
      congr 1; dsimp only [R]; rw [relOp_def, conjugate_cfc_sqrt_relOp ρ hσ_pos]
    rw [← hmat_eq]
    exact posSemidef_hermitian_mul_mul (Matrix.le_iff.mp hR_le)
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)).isHermitian
  let C : ℝ := |f 0| + |f M|
  refine ⟨C, ?_⟩
  rintro _ ⟨m, E, hE, rfl⟩
  have hq_prob := isProbDist_iff.mp (isProbDist_povmDist hE hσ)
  have hp_prob := isProbDist_iff.mp (isProbDist_povmDist hE hρ)
  have hdom : ∀ k : Fin m, povmDist E ρ k ≤ M * povmDist E σ k := fun k ↦ by
    have htr_nn := re_trace_mul_nonneg_of_posSemidef (hE.1 k) (Matrix.le_iff.mp hρ_le)
    have hexp : RCLike.re (E k * (M • σ - ρ)).trace = M * povmDist E σ k - povmDist E ρ k := by
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, map_sub,
        RCLike.smul_re]
      simp [povmDist_def]
    linarith
  have hterm_le : ∀ k : Fin m,
      f (povmDist E ρ k / povmDist E σ k) * povmDist E σ k ≤ C * povmDist E σ k := fun k ↦ by
    rcases eq_or_lt_of_le (hq_prob.1 k) with hqk0 | hqk_pos
    · rw [← hqk0]; simp
    · set t := povmDist E ρ k / povmDist E σ k
      have ht_le : t ≤ M := (div_le_iff₀ hqk_pos).mpr (hdom k)
      have hb : 0 ≤ t / M := div_nonneg (div_nonneg (hp_prob.1 k) hqk_pos.le) hM_pos.le
      have ha : 0 ≤ 1 - t / M := sub_nonneg.mpr ((div_le_one hM_pos).mpr ht_le)
      have hconv := hf.2 Set.self_mem_Ici hM_pos.le ha hb (sub_add_cancel 1 (t / M))
      simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ hM_pos.ne'] at hconv
      have hft_le : f t ≤ C := by
        have h1 : (1 - t / M) * f 0 ≤ 1 * |f 0| :=
          (mul_le_mul_of_nonneg_left (le_abs_self (f 0)) ha).trans
            (mul_le_mul_of_nonneg_right (sub_le_self 1 hb) (abs_nonneg (f 0)))
        have h2 : (t / M) * f M ≤ 1 * |f M| :=
          (mul_le_mul_of_nonneg_left (le_abs_self (f M)) hb).trans
            (mul_le_mul_of_nonneg_right ((div_le_one hM_pos).mpr ht_le) (abs_nonneg (f M)))
        exact hconv.trans (by dsimp only [C]; linarith)
      exact mul_le_mul_of_nonneg_right hft_le hqk_pos.le
  rw [classicalFDiv_def]
  calc
    ∑ k, f (povmDist E ρ k / povmDist E σ k) * povmDist E σ k
      ≤ ∑ k, C * povmDist E σ k := Finset.sum_le_sum fun k _ ↦ hterm_le k
    _ = C := by rw [← Finset.mul_sum, hq_prob.2, mul_one]

/-- **Measured $f$-divergence is a quantum $f$-divergence** for ANY convex function `f` on
`[0, ∞)` with `f 1 = 0` (without requiring operator convexity). -/
theorem isQuantumFDivergence_measuredFDivergence.{u} {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0) :
    IsQuantumFDivergence.{u} f (measuredFDivergence f) := by
  rw [isQuantumFDivergence_def]
  refine ⟨?_, ?_, ?_⟩
  · intro n _ _ ρ σ hρ hσ hσ_pos
    let E₀ : Fin 1 → Matrix n n ℂ := fun _ ↦ 1
    have h0 : classicalFDiv f (povmDist E₀ ρ) (povmDist E₀ σ) = 0 := by
      have hp0 : povmDist E₀ ρ 0 = 1 := by simpa [E₀, povmDist_def] using hρ.re_trace
      have hq0 : povmDist E₀ σ 0 = 1 := by simpa [E₀, povmDist_def] using hσ.re_trace
      simp [classicalFDiv_def, hp0, hq0, hf1]
    rw [measuredFDivergence_def, ← h0]
    exact le_csSup (measuredFDivergence_set_bddAbove hf hρ hσ hσ_pos)
      ⟨1, E₀, ⟨fun _ ↦ Matrix.PosSemidef.one, by simp [E₀]⟩, rfl⟩
  · intro n _ _ ρ σ hρ hσ hσ_pos _ u p q hp hq
    have hq_pos := posDef_eigenvalues_pos hσ_pos u q hq
    refine le_antisymm ?_ ?_
    · rw [measuredFDivergence_def]
      refine csSup_le (measuredFDivergence_set_nonempty f ρ σ) ?_
      rintro _ ⟨m, E, hE, rfl⟩
      let W : Fin m → n → ℝ := fun k i ↦ RCLike.re ⟪u i, (E k).toEuclideanLin (u i)⟫_ℂ
      have hW_nn : ∀ i k, 0 ≤ W k i := fun i k ↦ by
        dsimp only [W]
        rw [(EuclideanSpace.inner_eq_star_dotProduct (u i) ((E k).toEuclideanLin (u i))).trans
          (dotProduct_comm _ _)]
        exact (hE.1 k).re_dotProduct_nonneg _
      have hW_sum : ∀ i, ∑ k, W k i = 1 := fun i ↦ by
        dsimp only [W]
        rw [← map_sum]
        have hsum_inner :
            ∑ k : Fin m, ⟪u i, (E k).toEuclideanLin (u i)⟫_ℂ =
              ⟪u i, (∑ k : Fin m, (E k).toEuclideanLin) (u i)⟫_ℂ := by
          rw [← inner_sum, LinearMap.sum_apply]
        have hsum_lin :
            (∑ k : Fin m, (E k).toEuclideanLin) = (1 : Matrix n n ℂ).toEuclideanLin := by
          rw [← map_sum, hE.2]
        have h1u : (1 : Matrix n n ℂ).toEuclideanLin (u i) = u i := by
          ext a; simp [Matrix.toEuclideanLin]
        rw [hsum_inner, hsum_lin, h1u, inner_self_eq_norm_sq_to_K, u.orthonormal.1 i]; simp
      have hρ_decomp := eq_sum_rankOneProj_of_eig ρ u p hp
      have hσ_decomp := eq_sum_rankOneProj_of_eig σ u q hq
      have hdist_eq : ∀ (A : Matrix n n ℂ) (w : n → ℝ),
          A = ∑ i, (w i : ℂ) • rankOneProj (u i) → povmDist E A = applyClassicalChannel W w := by
        intro A w hA; ext k
        rw [povmDist_def, applyClassicalChannel_def]; nth_rw 1 [hA]
        rw [Matrix.mul_sum, Matrix.trace_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_mul_rankOneProj,
          ← inner_hermitian_real (hE.1 k).isHermitian (u i), ← Complex.ofReal_mul]
        simp [W, mul_comm]
      have hprob_of : ∀ (A : Matrix n n ℂ) (w : n → ℝ),
          A.IsDensityMatrix → (∀ i, A.toEuclideanLin (u i) = (w i : ℂ) • u i) →
            A = ∑ i, (w i : ℂ) • rankOneProj (u i) → IsProbDist w := by
        intro A w hA hw hA_sum
        rw [isProbDist_iff]
        refine ⟨fun i ↦ ?_, ?_⟩
        · have hre : 0 ≤ RCLike.re ⟪u i, A.toEuclideanLin (u i)⟫_ℂ := by
            rw [(EuclideanSpace.inner_eq_star_dotProduct (u i) (A.toEuclideanLin (u i))).trans
              (dotProduct_comm _ _)]
            exact hA.posSemidef.re_dotProduct_nonneg _
          have hu1 : ⟪u i, u i⟫_ℂ = 1 := by
            rw [inner_self_eq_norm_sq_to_K, u.orthonormal.1 i]; simp
          simpa [hw i, inner_smul_right, hu1] using hre
        · have htr := hA.re_trace; rw [hA_sum, trace_sum_rankOneProj u w] at htr; simpa using htr
      rw [hdist_eq ρ p hρ_decomp, hdist_eq σ q hσ_decomp]
      exact classicalFDiv_channel_le hf hW_nn hW_sum
        (hprob_of ρ p hρ hp hρ_decomp) (hprob_of σ q hσ hq hσ_decomp)
        (fun i hi ↦ absurd hi (hq_pos i).ne')
    · let e : Fin (Fintype.card n) ≃ n := Fintype.equivOfCardEq (Fintype.card_fin _)
      let E : Fin (Fintype.card n) → Matrix n n ℂ := fun k ↦ rankOneProj (u (e k))
      have hE : IsPOVM E := ⟨fun k ↦ rankOneProj_posSemidef _,
        (Equiv.sum_comp e (fun i ↦ rankOneProj (u i))).trans (sum_rankOneProj_eq_one u)⟩
      have hu1 : ∀ k, ⟪u (e k), u (e k)⟫_ℂ = 1 := fun k ↦ by
        rw [inner_self_eq_norm_sq_to_K, u.orthonormal.1 (e k)]; simp
      have hp_eq : ∀ k, povmDist E ρ k = p (e k) := fun k ↦ by
        rw [povmDist_def, ← Matrix.trace_mul_comm, trace_mul_rankOneProj, hp (e k),
          inner_smul_right, hu1 k, mul_one]; simp
      have hq_eq : ∀ k, povmDist E σ k = q (e k) := fun k ↦ by
        rw [povmDist_def, ← Matrix.trace_mul_comm, trace_mul_rankOneProj, hq (e k),
          inner_smul_right, hu1 k, mul_one]; simp
      have hval : classicalFDiv f (povmDist E ρ) (povmDist E σ) = classicalFDiv f p q := by
        simp only [classicalFDiv_def, hp_eq, hq_eq]
        exact Equiv.sum_comp e (fun i ↦ f (p i / q i) * q i)
      rw [measuredFDivergence_def, ← hval]
      exact le_csSup (measuredFDivergence_set_bddAbove hf hρ hσ hσ_pos) ⟨_, E, hE, rfl⟩
  · intro n m _ _ _ _ W hW ρ σ hρ hσ hσ_pos _
    rw [measuredFDivergence_def]
    refine csSup_le (measuredFDivergence_set_nonempty f (W ρ) (W σ)) ?_
    rintro _ ⟨k, E, hE, rfl⟩
    let E' : Fin k → Matrix n n ℂ := fun r ↦
      Matrix.of fun i j ↦ (E r * W (Matrix.single j i 1)).trace
    have hadj : ∀ (r : Fin k) (X : Matrix n n ℂ), (E' r * X).trace = (E r * W X).trace := by
      intro r X
      have hsingle : ∀ i j, Matrix.single i j (X i j) = X i j • Matrix.single i j (1 : ℂ) :=
        fun i j ↦ by ext a b; simp [Matrix.single_apply]
      have hLHS : (E' r * X).trace = ∑ i, ∑ j, X i j * (E r * W (Matrix.single i j 1)).trace := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, E', Matrix.of_apply]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      have hRHS : (E r * W X).trace = ∑ i, ∑ j, X i j * (E r * W (Matrix.single i j 1)).trace := by
        nth_rw 1 [Matrix.matrix_eq_sum_single X]
        simp_rw [hsingle, map_sum, map_smul, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum,
          Matrix.trace_smul, smul_eq_mul]
      rw [hLHS, hRHS]
    have hE' : IsPOVM E' := by
      refine ⟨fun r ↦ ?_, ?_⟩
      · have hnonneg : (0 : CStarMatrix n n ℂ) ≤ CStarMatrix.ofMatrix (E' r) := by
          rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
          intro x
          have hquad :
              (∑ i, ∑ j, star (x i) * (CStarMatrix.ofMatrix (E' r)) i j * x j) =
                (E' r * Matrix.vecMulVec x (star x)).trace := by
            simp only [CStarMatrix.ofMatrix_apply, Matrix.trace, Matrix.diag_apply,
              Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply]
            exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
          rw [hquad, hadj r (Matrix.vecMulVec x (star x))]
          have hpsd := hW.posSemidef (Matrix.posSemidef_vecMulVec_self_star x)
          have htr :
              (E r * W (Matrix.vecMulVec x (star x))).trace =
                (CFC.sqrt (E r) * W (Matrix.vecMulVec x (star x)) * CFC.sqrt (E r)).trace := by
            calc
              (E r * W (Matrix.vecMulVec x (star x))).trace
                = (CFC.sqrt (E r) * (CFC.sqrt (E r) * W (Matrix.vecMulVec x (star x)))).trace := by
                  rw [← Matrix.mul_assoc, CFC.sqrt_mul_sqrt_self (E r) (hE.1 r).nonneg]
              _ = (CFC.sqrt (E r) * W (Matrix.vecMulVec x (star x)) * CFC.sqrt (E r)).trace :=
                  Matrix.trace_mul_comm _ _
          rw [htr]
          exact (posSemidef_hermitian_mul_mul hpsd
            (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (E r))).isHermitian).trace_nonneg
        exact CStarMatrix.nonneg_iff_posSemidef.mp hnonneg
      · ext i j
        simp only [Matrix.sum_apply, E', Matrix.of_apply]
        rw [← Matrix.trace_sum, ← Matrix.sum_mul, hE.2, Matrix.one_mul,
          ((isQuantumChannel_def W).mp hW).2]
        by_cases hij : i = j
        · subst hij; simp [Matrix.trace]
        · simp [Matrix.trace, hij, Ne.symm hij]
    have hp_eq : povmDist E (W ρ) = povmDist E' ρ := by
      ext r; rw [povmDist_def, povmDist_def, hadj r ρ]
    have hq_eq : povmDist E (W σ) = povmDist E' σ := by
      ext r; rw [povmDist_def, povmDist_def, hadj r σ]
    rw [hp_eq, hq_eq, measuredFDivergence_def]
    exact le_csSup (measuredFDivergence_set_bddAbove hf hρ hσ hσ_pos) ⟨k, E', hE', rfl⟩

/-- For any convex function `f` on `[0, ∞)` with `f 1 = 0`,
`measuredFDivergence f ρ σ ≤ maxFDivergence f ρ σ`. -/
theorem measuredFDivergence_le_maxFDivergence {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) (hσ_pos : σ.PosDef) :
    measuredFDivergence f ρ σ ≤ maxFDivergence f ρ σ :=
  (theorem_maintheo (isQuantumFDivergence_measuredFDivergence hf hf1) ρ σ hρ hσ hσ_pos).1

end DataProcessing

/-! ### Section 6: From Classical to Quantum (Section II.D, Corollary 1) -/

section ClassicalToQuantum

private lemma classicalFDiv_maxDivDist_le.{u, v} {f g : ℝ → ℝ} {φ : ℝ → ℝ}
    (hclass : ∀ {m : Type u} [Fintype m] (p q : m → ℝ),
      IsProbDist p → IsProbDist q → (∀ i, 0 < q i) →
      classicalFDiv f p q ≤ φ (classicalFDiv g p q))
    {n : Type v} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) (hσ_pos : σ.PosDef) :
    classicalFDiv f (maxDivDistR ρ σ hρ hσ_pos) (maxDivDistS ρ σ hρ hσ_pos) ≤
      φ (classicalFDiv g (maxDivDistR ρ σ hρ hσ_pos) (maxDivDistS ρ σ hρ hσ_pos)) := by
  let r := maxDivDistR ρ σ hρ hσ_pos
  let s := maxDivDistS ρ σ hρ hσ_pos
  have hr_prob := isProbDist_iff.mp (isProbDist_maxDivDistR ρ σ hρ hσ_pos)
  have hs_prob := isProbDist_iff.mp (isProbDist_maxDivDistS ρ σ hρ hσ hσ_pos)
  have hs_pos := maxDivDistS_pos ρ σ hρ hσ_pos
  let e : n ≃ ULift.{u} (Fin (Fintype.card n)) :=
    (Fintype.equivFin n).trans Equiv.ulift.symm
  let r' : ULift.{u} (Fin (Fintype.card n)) → ℝ := fun j ↦ r (e.symm j)
  let s' : ULift.{u} (Fin (Fintype.card n)) → ℝ := fun j ↦ s (e.symm j)
  have hr'_prob : IsProbDist r' := by
    rw [isProbDist_iff]
    exact ⟨fun j ↦ hr_prob.1 (e.symm j), (Equiv.sum_comp e.symm r).trans hr_prob.2⟩
  have hs'_prob : IsProbDist s' := by
    rw [isProbDist_iff]
    exact ⟨fun j ↦ hs_prob.1 (e.symm j), (Equiv.sum_comp e.symm s).trans hs_prob.2⟩
  have hrel_f : classicalFDiv f r' s' = classicalFDiv f r s := by
    simp only [classicalFDiv_def, r', s']; exact Equiv.sum_comp e.symm (fun i ↦ f (r i / s i) * s i)
  have hrel_g : classicalFDiv g r' s' = classicalFDiv g r s := by
    simp only [classicalFDiv_def, r', s']; exact Equiv.sum_comp e.symm (fun i ↦ g (r i / s i) * s i)
  have hbound := hclass r' s' hr'_prob hs'_prob (fun j ↦ hs_pos (e.symm j))
  rwa [hrel_f, hrel_g] at hbound

/-- **From Classical to Quantum**: any classical $f$-divergence bound
`D_f(p ‖ q) ≤ φ(D_g(p ‖ q))` holding for all positive discrete probability distributions `(p, q)`
lifts immediately to `D ρ σ ≤ φ(D_g^{max}(ρ ‖ σ))` for every quantum $f$-divergence `D`. -/
theorem corollary_ctq.{u, v} {f g : ℝ → ℝ} {φ : ℝ → ℝ}
    (hclass : ∀ {m : Type u} [Fintype m] (p q : m → ℝ),
      IsProbDist p → IsProbDist q → (∀ i, 0 < q i) →
      classicalFDiv f p q ≤ φ (classicalFDiv g p q))
    {D : ∀ {n : Type v} [Fintype n] [DecidableEq n], Matrix n n ℂ → Matrix n n ℂ → ℝ}
    (hD : IsQuantumFDivergence.{v} f D) {n : Type v} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) (hσ_pos : σ.PosDef) :
    D ρ σ ≤ φ (maxFDivergence g ρ σ) := by
  obtain ⟨hD_le, hmax_f⟩ := theorem_maintheo hD ρ σ hρ hσ hσ_pos
  have hmax_g := maxFDivergence_eq_classicalFDiv_maxDivDist g ρ σ hρ hσ_pos
  calc
    D ρ σ ≤ maxFDivergence f ρ σ := hD_le
    _ = classicalFDiv f (maxDivDistR ρ σ hρ hσ_pos) (maxDivDistS ρ σ hρ hσ_pos) := hmax_f
    _ ≤ φ (classicalFDiv g (maxDivDistR ρ σ hρ hσ_pos) (maxDivDistS ρ σ hρ hσ_pos)) :=
      classicalFDiv_maxDivDist_le hclass ρ σ hρ hσ hσ_pos
    _ = φ (maxFDivergence g ρ σ) := by rw [← hmax_g]

/-- Extended-real (`EReal`) classical-to-quantum transfer principle: for any `EReal`-valued
quantum $f$-divergence `D`, `D ρ σ ≤ (φ(D_g^{max}(ρ ‖ σ)) : EReal)`. -/
theorem corollary_ctq_ereal.{u, v} {f g : ℝ → ℝ} {φ : ℝ → ℝ}
    (hclass : ∀ {m : Type u} [Fintype m] (p q : m → ℝ),
      IsProbDist p → IsProbDist q → (∀ i, 0 < q i) →
      classicalFDiv f p q ≤ φ (classicalFDiv g p q))
    {D : ∀ {n : Type v} [Fintype n] [DecidableEq n], Matrix n n ℂ → Matrix n n ℂ → EReal}
    (hD : IsQuantumFDivergenceEReal.{v} f D) {n : Type v} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) (hσ_pos : σ.PosDef) :
    D ρ σ ≤ (φ (maxFDivergence g ρ σ) : EReal) := by
  obtain ⟨hD_le, hmax_f⟩ := theorem_maintheo_ereal hD ρ σ hρ hσ hσ_pos
  have hmax_g := maxFDivergence_eq_classicalFDiv_maxDivDist g ρ σ hρ hσ_pos
  calc
    D ρ σ ≤ (maxFDivergence f ρ σ : EReal) := hD_le
    _ = (classicalFDiv f (maxDivDistR ρ σ hρ hσ_pos) (maxDivDistS ρ σ hρ hσ_pos) : EReal) :=
      congrArg Real.toEReal hmax_f
    _ ≤ (φ (classicalFDiv g (maxDivDistR ρ σ hρ hσ_pos) (maxDivDistS ρ σ hρ hσ_pos)) : EReal) :=
      EReal.coe_le_coe_iff.mpr (classicalFDiv_maxDivDist_le hclass ρ σ hρ hσ hσ_pos)
    _ = (φ (maxFDivergence g ρ σ) : EReal) := by rw [← hmax_g]

end ClassicalToQuantum

end Papers.arxiv_2501_14340
