module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiliang Deng, Haiyang Liu, Xiaofei Guan,
   Zhiyuan Wang, Xiaomei Yang, "A persistent-homology-based Bayesian prior for potential
   coefficient reconstruction in an elliptic PDE", arXiv:2504.01360,
   https://arxiv.org/abs/2504.01360, DOI: https://doi.org/10.1007/s11222-026-10890-0. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Bayesian.HilbertInverse
public import PaperLib.Statistics.Bayesian.StuartWellPosedness

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Mahalanobis Data Misfit, Stuart Well-Posedness, and Bayes Rule (`arXiv:2504.01360`)

Formalization of the finite-dimensional Gaussian observation model, Mahalanobis misfit potential,
Stuart Bayesian well-posedness, and multivariate-noise regular conditional distribution in
Section 3 (`\label{sec:bayesian}`, `sn-article.tex` lines 1044–1068) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2504.01360».mahalanobisMisfit`,
  `Papers.«arxiv-2504.01360».mahalanobisMisfit_eq_norm_sq_inv_cfcSqrt`,
  `Papers.«arxiv-2504.01360».mahalanobisMisfit_eq_gaussianMisfitPotential`,
  `Papers.«arxiv-2504.01360».isStuartPotential_mahalanobisMisfit`,
  `Papers.«arxiv-2504.01360».isStuartPotential_mahalanobisMisfit_of_lipschitzWith`,
  `Papers.«arxiv-2504.01360».mahalanobisMisfit_wellPosed_of_isGaussian`,
  `Papers.«arxiv-2504.01360».mahalanobisPosteriorKernel`,
  `Papers.«arxiv-2504.01360».condDistrib_eq_gibbsPosteriorKernel_cov`.

## Source correspondence

* `sn-article.tex` (`\label{sec:bayesian}`, ll. 1044–1068):
  Mahalanobis likelihood and Bayesian posterior formulation for Gaussian observations
  $y = G(q) + \eta$, $\eta \sim \mathcal{N}(0, S)$ (`mahalanobisMisfit`,
  `isStuartPotential_mahalanobisMisfit`, `mahalanobisMisfit_wellPosed_of_isGaussian`,
  `condDistrib_eq_gibbsPosteriorKernel_cov`).
-/

public section

noncomputable section

namespace Papers.arxiv_2504_01360

open Filter InformationTheory InnerProductSpace MeasureTheory ProbabilityTheory
open TopologicalSpace
open scoped ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace

section MahalanobisMisfit

private lemma inv_cfcSqrt_props {m : ℕ} {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef) :
    IsUnit (CFC.sqrt S).det ∧ ((CFC.sqrt S)⁻¹)ᴴ = (CFC.sqrt S)⁻¹ ∧
      (CFC.sqrt S)⁻¹ * CFC.sqrt S = 1 ∧ CFC.sqrt S * (CFC.sqrt S)⁻¹ = 1 ∧
      (CFC.sqrt S)⁻¹ * (CFC.sqrt S)⁻¹ = S⁻¹ := by
  have hsq : CFC.sqrt S * CFC.sqrt S = S :=
    CFC.sqrt_mul_sqrt_self S (by exact hS.posSemidef.nonneg)
  have hpsd : (CFC.sqrt S).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)
  have hdet_ne : (CFC.sqrt S).det ≠ 0 := fun h ↦ by
    have hp := hS.det_pos; rw [← hsq, Matrix.det_mul, h, mul_zero] at hp; exact lt_irrefl 0 hp
  have hu : IsUnit (CFC.sqrt S).det := isUnit_iff_ne_zero.mpr hdet_ne
  exact ⟨hu, by rw [Matrix.conjTranspose_nonsing_inv, hpsd.isHermitian.eq],
    Matrix.nonsing_inv_mul _ hu, Matrix.mul_nonsing_inv _ hu,
    by conv_rhs => rw [← hsq, Matrix.mul_inv_rev]⟩

/-- The Mahalanobis data misfit functional
$\Phi(q; u_{\mathrm{obs}}) =
\frac{1}{2} (G(q) - u_{\mathrm{obs}})^\top S^{-1} (G(q) - u_{\mathrm{obs}})$. -/
def mahalanobisMisfit {E : Type*} {m : ℕ} (S : Matrix (Fin m) (Fin m) ℝ)
    (G : E → EuclideanSpace ℝ (Fin m)) (u_obs : EuclideanSpace ℝ (Fin m)) (q : E) : ℝ :=
  (1 / 2 : ℝ) * dotProduct (G q - u_obs) (S⁻¹ *ᵥ (G q - u_obs))

/-- Unfolding identity for `Papers.«arxiv-2504.01360».mahalanobisMisfit`. -/
theorem mahalanobisMisfit_def {E : Type*} {m : ℕ} (S : Matrix (Fin m) (Fin m) ℝ)
    (G : E → EuclideanSpace ℝ (Fin m)) (u_obs : EuclideanSpace ℝ (Fin m)) :
    mahalanobisMisfit S G u_obs =
      fun q ↦ (1 / 2 : ℝ) * dotProduct (G q - u_obs) (S⁻¹ *ᵥ (G q - u_obs)) := by rfl

/-- Pointwise evaluation of `Papers.«arxiv-2504.01360».mahalanobisMisfit`. -/
@[simp, grind =] theorem mahalanobisMisfit_apply {E : Type*} {m : ℕ}
    (S : Matrix (Fin m) (Fin m) ℝ) (G : E → EuclideanSpace ℝ (Fin m))
    (u_obs : EuclideanSpace ℝ (Fin m)) (q : E) : mahalanobisMisfit S G u_obs q =
      (1 / 2 : ℝ) * dotProduct (G q - u_obs) (S⁻¹ *ᵥ (G q - u_obs)) := by rfl

/-- Whitened Euclidean-norm formula for `Papers.«arxiv-2504.01360».mahalanobisMisfit`: when
`S.PosDef`, $\frac{1}{2}(G(q) - u_{\mathrm{obs}})^\top S^{-1}(G(q) - u_{\mathrm{obs}}) =
\frac{1}{2}\|S^{-1/2}(G(q) - u_{\mathrm{obs}})\|^2$. -/
theorem mahalanobisMisfit_eq_norm_sq_inv_cfcSqrt {E : Type*} {m : ℕ}
    {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef) (G : E → EuclideanSpace ℝ (Fin m))
    (u_obs : EuclideanSpace ℝ (Fin m)) (q : E) : mahalanobisMisfit S G u_obs q =
      (1 / 2 : ℝ) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((CFC.sqrt S)⁻¹) (G q - u_obs)‖ ^ 2 := by
  obtain ⟨_, hct, _, _, hmul⟩ := inv_cfcSqrt_props hS
  let A := Matrix.toEuclideanCLM (𝕜 := ℝ) ((CFC.sqrt S)⁻¹)
  have hadj : A.adjoint = A := by rw [Matrix.adjoint_toEuclideanCLM, hct]
  rw [mahalanobisMisfit_apply, ← real_inner_self_eq_norm_sq]
  change (1 / 2 : ℝ) * dotProduct (G q - u_obs) (S⁻¹ *ᵥ (G q - u_obs)) =
    (1 / 2 : ℝ) * ⟪A (G q - u_obs), A (G q - u_obs)⟫_ℝ
  rw [← ContinuousLinearMap.adjoint_inner_right, hadj,
    show A (A (G q - u_obs)) = Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹ (G q - u_obs) by
      change (A * A) (G q - u_obs) = _; rw [← map_mul, hmul], Matrix.inner_toEuclideanCLM]; rfl

/-- For positive-definite `S`, `Papers.«arxiv-2504.01360».mahalanobisMisfit` equals
`ProbabilityTheory.gaussianMisfitPotential 1` composed with the whitening map $S^{-1/2}$. -/
theorem mahalanobisMisfit_eq_gaussianMisfitPotential {E : Type*} {m : ℕ}
    {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef) (G : E → EuclideanSpace ℝ (Fin m))
    (u_obs : EuclideanSpace ℝ (Fin m)) (q : E) : mahalanobisMisfit S G u_obs q =
      gaussianMisfitPotential 1
        (fun q' ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) ((CFC.sqrt S)⁻¹) (G q'))
        (Matrix.toEuclideanCLM (𝕜 := ℝ) ((CFC.sqrt S)⁻¹) u_obs) q := by
  have hnorm : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((CFC.sqrt S)⁻¹) (G q - u_obs)‖ =
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((CFC.sqrt S)⁻¹) u_obs -
        Matrix.toEuclideanCLM (𝕜 := ℝ) ((CFC.sqrt S)⁻¹) (G q)‖ := by rw [map_sub, norm_sub_rev]
  rw [mahalanobisMisfit_eq_norm_sq_inv_cfcSqrt hS, gaussianMisfitPotential_apply, hnorm]; ring

/-- Nonnegativity of `Papers.«arxiv-2504.01360».mahalanobisMisfit` for positive-definite `S`. -/
theorem mahalanobisMisfit_nonneg {E : Type*} {m : ℕ} {S : Matrix (Fin m) (Fin m) ℝ}
    (hS : S.PosDef) (G : E → EuclideanSpace ℝ (Fin m)) (u_obs : EuclideanSpace ℝ (Fin m))
    (q : E) : 0 ≤ mahalanobisMisfit S G u_obs q := by
  rw [mahalanobisMisfit_eq_norm_sq_inv_cfcSqrt hS]; positivity

private lemma continuous_quadForm_matrix {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    Continuous (fun v : EuclideanSpace ℝ (Fin m) ↦ dotProduct v (M *ᵥ v)) := by
  rw [show (fun v : EuclideanSpace ℝ (Fin m) ↦ dotProduct v (M *ᵥ v)) =
      fun v ↦ ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) M v⟫_ℝ from
    funext fun v ↦ (Matrix.inner_toEuclideanCLM M v v).symm]
  exact Continuous.inner continuous_id (Matrix.toEuclideanCLM (𝕜 := ℝ) M).continuous

/-- Continuity of `Papers.«arxiv-2504.01360».mahalanobisMisfit` for a continuous forward map `G`.
-/
@[fun_prop] theorem continuous_mahalanobisMisfit {E : Type*} [TopologicalSpace E] {m : ℕ}
    (S : Matrix (Fin m) (Fin m) ℝ) {G : E → EuclideanSpace ℝ (Fin m)} (hG : Continuous G)
    (u_obs : EuclideanSpace ℝ (Fin m)) : Continuous (mahalanobisMisfit S G u_obs) := by
  rw [mahalanobisMisfit_def]
  exact continuous_const.mul ((continuous_quadForm_matrix S⁻¹).comp (hG.sub continuous_const))

/-- Measurability of `Papers.«arxiv-2504.01360».mahalanobisMisfit` for a measurable forward map
`G`. -/
@[fun_prop] theorem measurable_mahalanobisMisfit {E : Type*} [MeasurableSpace E] {m : ℕ}
    (S : Matrix (Fin m) (Fin m) ℝ) {G : E → EuclideanSpace ℝ (Fin m)} (hG : Measurable G)
    (u_obs : EuclideanSpace ℝ (Fin m)) : Measurable (mahalanobisMisfit S G u_obs) := by
  rw [mahalanobisMisfit_def]
  exact (continuous_const.mul (continuous_quadForm_matrix S⁻¹)).measurable.comp
    (hG.sub measurable_const)

private lemma half_abs_norm_sq_sub_le {H : Type*} [NormedAddCommGroup H] {u v : H}
    {B : ℝ} (hu : ‖u‖ ≤ B) (hv : ‖v‖ ≤ B) :
    |(1 / 2 : ℝ) * ‖u‖ ^ 2 - (1 / 2 : ℝ) * ‖v‖ ^ 2| ≤ B * ‖u - v‖ := by
  have hB : 0 ≤ B := (norm_nonneg u).trans hu
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2),
    show |‖u‖ ^ 2 - ‖v‖ ^ 2| = (‖u‖ + ‖v‖) * |‖u‖ - ‖v‖| by
      rw [← abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), ← abs_mul]
      congr 1; ring]
  calc (1 / 2 : ℝ) * ((‖u‖ + ‖v‖) * |‖u‖ - ‖v‖|)
      ≤ (1 / 2 : ℝ) * ((2 * B) * ‖u - v‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) (abs_norm_sub_norm_le u v)
          (abs_nonneg _) (by positivity)) (by positivity)
    _ = B * ‖u - v‖ := by ring

/-- **Stuart potential regularity for Mahalanobis misfit**: for any bounded and locally Lipschitz
forward operator `G : Z → EuclideanSpace ℝ (Fin m)` and positive-definite covariance matrix `S`,
`fun q y ↦ mahalanobisMisfit S G y q` satisfies `ProbabilityTheory.IsStuartPotential`. -/
theorem isStuartPotential_mahalanobisMisfit {Z : Type*} [NormedAddCommGroup Z] {m : ℕ}
    {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef) {G : Z → EuclideanSpace ℝ (Fin m)}
    (hG_bdd : ∃ M : ℝ, ∀ q : Z, ‖G q‖ ≤ M)
    (hG_lip : ∀ R > 0, ∃ L : ℝ, ∀ q₁ q₂ : Z, ‖q₁‖ < R → ‖q₂‖ < R →
      ‖G q₁ - G q₂‖ ≤ L * ‖q₁ - q₂‖) :
    IsStuartPotential (fun q y ↦ mahalanobisMisfit S G y q) := by
  let A := Matrix.toEuclideanCLM (𝕜 := ℝ) ((CFC.sqrt S)⁻¹); obtain ⟨M, hM⟩ := hG_bdd
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hΦ_eq (q : Z) (y : EuclideanSpace ℝ (Fin m)) :
      mahalanobisMisfit S G y q = (1 / 2 : ℝ) * ‖A (G q - y)‖ ^ 2 :=
    mahalanobisMisfit_eq_norm_sq_inv_cfcSqrt hS G y q
  have hA_bd (q : Z) {y : EuclideanSpace ℝ (Fin m)} {R : ℝ} (hy : ‖y‖ < R) :
      ‖A (G q - y)‖ ≤ ‖A‖ * (M + R) :=
    (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (add_le_add (hM q) hy.le)) (norm_nonneg _))
  refine isStuartPotential_of_nonneg (fun q y ↦ mahalanobisMisfit_nonneg hS G y q) ?_ ?_ ?_
  · intro R hR
    have h0 : 0 ≤ (1 / 2 : ℝ) * (‖A‖ * (M + R)) ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
    refine ⟨(1 / 2 : ℝ) * (‖A‖ * (M + R)) ^ 2 + 1, by linarith, fun q y _ hy ↦ ?_⟩
    rw [hΦ_eq]; linarith [pow_le_pow_left₀ (norm_nonneg _) (hA_bd q hy) 2]
  · intro R hR; obtain ⟨L, hL⟩ := hG_lip R hR
    have hK_nn : 0 ≤ ‖A‖ ^ 2 * (M + R) * max L 0 :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (le_max_right L 0)
    refine ⟨‖A‖ ^ 2 * (M + R) * max L 0 + 1, by linarith, fun q₁ q₂ y hq₁ hq₂ hy ↦ ?_⟩
    rw [hΦ_eq, hΦ_eq]; refine (half_abs_norm_sq_sub_le (hA_bd q₁ hy) (hA_bd q₂ hy)).trans ?_
    rw [← map_sub, sub_sub_sub_cancel_right]
    have hlip : ‖G q₁ - G q₂‖ ≤ max L 0 * ‖q₁ - q₂‖ :=
      (hL q₁ q₂ hq₁ hq₂).trans (mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _))
    have h1 :
        (‖A‖ * (M + R)) * ‖A (G q₁ - G q₂)‖ ≤ (‖A‖ ^ 2 * (M + R) * max L 0) * ‖q₁ - q₂‖ :=
      calc (‖A‖ * (M + R)) * ‖A (G q₁ - G q₂)‖ ≤ (‖A‖ * (M + R)) * (‖A‖ * ‖G q₁ - G q₂‖) :=
            mul_le_mul_of_nonneg_left (A.le_opNorm _) (mul_nonneg (norm_nonneg _) (by linarith))
        _ ≤ (‖A‖ * (M + R)) * (‖A‖ * (max L 0 * ‖q₁ - q₂‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlip (norm_nonneg _))
              (mul_nonneg (norm_nonneg _) (by linarith))
        _ = (‖A‖ ^ 2 * (M + R) * max L 0) * ‖q₁ - q₂‖ := by ring
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  · intro β _ R hR; let C := ‖A‖ ^ 2 * (M + R) + 1
    have hC_nn : 0 ≤ ‖A‖ ^ 2 * (M + R) := mul_nonneg (sq_nonneg _) (by linarith)
    refine ⟨C, by dsimp [C]; linarith, fun q y₁ y₂ hy₁ hy₂ ↦ ?_⟩; rw [hΦ_eq, hΦ_eq]
    have hconst : ‖A‖ ^ 2 * (M + R) ≤ Real.exp (β * ‖q‖ ^ 2 + C) :=
      (by have : 0 ≤ β * ‖q‖ ^ 2 := by positivity
          dsimp [C]; linarith : ‖A‖ ^ 2 * (M + R) ≤ β * ‖q‖ ^ 2 + C).trans
        (by linarith [Real.add_one_le_exp (β * ‖q‖ ^ 2 + C)])
    refine (half_abs_norm_sq_sub_le (hA_bd q hy₁) (hA_bd q hy₂)).trans ?_
    calc (‖A‖ * (M + R)) * ‖A (G q - y₁) - A (G q - y₂)‖ ≤
          (‖A‖ * (M + R)) * (‖A‖ * ‖y₁ - y₂‖) := by
          rw [← map_sub, sub_sub_sub_cancel_left]
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (norm_nonneg _) (by linarith))
          calc ‖A (y₂ - y₁)‖ ≤ ‖A‖ * ‖y₂ - y₁‖ := A.le_opNorm _
            _ = ‖A‖ * ‖y₁ - y₂‖ := by rw [norm_sub_rev]
      _ = (‖A‖ ^ 2 * (M + R)) * ‖y₁ - y₂‖ := by ring
      _ ≤ Real.exp (β * ‖q‖ ^ 2 + C) * ‖y₁ - y₂‖ :=
          mul_le_mul_of_nonneg_right hconst (norm_nonneg _)

/-- Specialization of `Papers.«arxiv-2504.01360».isStuartPotential_mahalanobisMisfit` to a
bounded globally Lipschitz forward map `G : Z → EuclideanSpace ℝ (Fin m)`. -/
theorem isStuartPotential_mahalanobisMisfit_of_lipschitzWith {Z : Type*} [NormedAddCommGroup Z]
    {m : ℕ} {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef)
    {G : Z → EuclideanSpace ℝ (Fin m)} {K : ℝ≥0}
    (hG_bdd : ∃ M : ℝ, ∀ q : Z, ‖G q‖ ≤ M) (hG_lip : LipschitzWith K G) :
    IsStuartPotential (fun q y ↦ mahalanobisMisfit S G y q) :=
  isStuartPotential_mahalanobisMisfit hS hG_bdd fun _ _ ↦
    ⟨K, fun q₁ q₂ _ _ ↦ by simpa [dist_eq_norm] using hG_lip.dist_le_mul q₁ q₂⟩

/-- **Bayesian well-posedness and Hellinger data-Lipschitz stability under a Gaussian prior**:
for any Gaussian Borel probability prior `μ₀` on a second-countable Banach space `Z`, bounded and
locally Lipschitz forward map `G`, and positive-definite noise covariance `S`, the posterior
`gibbsPosterior μ₀ (mahalanobisMisfit S G u_obs)` is a probability measure absolutely continuous
with respect to `μ₀` with Radon–Nikodym derivative `(Z)⁻¹ * exp (-Φ(q; u_obs))`, and is locally
Lipschitz in `u_obs` in the Hellinger metric. -/
theorem mahalanobisMisfit_wellPosed_of_isGaussian {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [SecondCountableTopology Z] [CompleteSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] {m : ℕ}
    {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef) {G : Z → EuclideanSpace ℝ (Fin m)}
    (hG_bdd : ∃ M : ℝ, ∀ q : Z, ‖G q‖ ≤ M)
    (hG_lip : ∀ R > 0, ∃ L : ℝ, ∀ q₁ q₂ : Z,
      ‖q₁‖ < R → ‖q₂‖ < R → ‖G q₁ - G q₂‖ ≤ L * ‖q₁ - q₂‖)
    (μ₀ : Measure Z) [IsGaussian μ₀] :
    (∀ u_obs, IsProbabilityMeasure (gibbsPosterior μ₀ (mahalanobisMisfit S G u_obs))) ∧
    (∀ u_obs, gibbsPosterior μ₀ (mahalanobisMisfit S G u_obs) ≪ μ₀) ∧
    (∀ u_obs, (gibbsPosterior μ₀ (mahalanobisMisfit S G u_obs)).rnDeriv μ₀ =ᵐ[μ₀]
      fun q ↦ ENNReal.ofReal
        ((gibbsPartition μ₀ (mahalanobisMisfit S G u_obs))⁻¹ *
          Real.exp (-mahalanobisMisfit S G u_obs q))) ∧
    (∀ r > 0, ∃ C > 0, ∀ y₁ y₂, ‖y₁‖ < r → ‖y₂‖ < r →
      hellingerDist (gibbsPosterior μ₀ (mahalanobisMisfit S G y₁))
        (gibbsPosterior μ₀ (mahalanobisMisfit S G y₂)) ≤ C * ‖y₁ - y₂‖) :=
  (isStuartPotential_mahalanobisMisfit hS hG_bdd hG_lip).wellPosed_of_isGaussian μ₀

section CondDistribCov
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] {m : ℕ}

/-- The Bayesian posterior Markov kernel `y ↦ gibbsPosterior π₀ (mahalanobisMisfit S G y)`. -/
def mahalanobisPosteriorKernel (π₀ : Measure E) [IsProbabilityMeasure π₀]
    [π₀.IsOpenPosMeasure] (S : Matrix (Fin m) (Fin m) ℝ)
    {G : E → EuclideanSpace ℝ (Fin m)} (hG : Continuous G) :
    Kernel (EuclideanSpace ℝ (Fin m)) E :=
  let A := Matrix.toEuclideanCLM (𝕜 := ℝ) ((CFC.sqrt S)⁻¹)
  (gibbsPosteriorKernel π₀ one_ne_zero (A.continuous.comp hG)).comap A A.continuous.measurable

/-- Unfolding identity for `Papers.«arxiv-2504.01360».mahalanobisPosteriorKernel`. -/
theorem mahalanobisPosteriorKernel_def (π₀ : Measure E) [IsProbabilityMeasure π₀]
    [π₀.IsOpenPosMeasure] (S : Matrix (Fin m) (Fin m) ℝ)
    {G : E → EuclideanSpace ℝ (Fin m)} (hG : Continuous G) : mahalanobisPosteriorKernel π₀ S hG =
    let A := Matrix.toEuclideanCLM (𝕜 := ℝ) ((CFC.sqrt S)⁻¹)
    (gibbsPosteriorKernel π₀ one_ne_zero (A.continuous.comp hG)).comap
      A A.continuous.measurable := by rfl

/-- Pointwise evaluation of `Papers.«arxiv-2504.01360».mahalanobisPosteriorKernel`. -/
@[simp, grind =] theorem mahalanobisPosteriorKernel_apply (π₀ : Measure E)
    [IsProbabilityMeasure π₀] [π₀.IsOpenPosMeasure] {S : Matrix (Fin m) (Fin m) ℝ}
    (hS : S.PosDef) {G : E → EuclideanSpace ℝ (Fin m)} (hG : Continuous G)
    (y : EuclideanSpace ℝ (Fin m)) :
    mahalanobisPosteriorKernel π₀ S hG y = gibbsPosterior π₀ (mahalanobisMisfit S G y) := by
  rw [mahalanobisPosteriorKernel_def, Kernel.comap_apply, gibbsPosteriorKernel_apply]
  congr 1; ext q; exact (mahalanobisMisfit_eq_gaussianMisfitPotential hS G y q).symm

/-- `Papers.«arxiv-2504.01360».mahalanobisPosteriorKernel` is a Markov kernel. -/
instance instIsMarkovKernelMahalanobisPosteriorKernel (π₀ : Measure E)
    [IsProbabilityMeasure π₀] [π₀.IsOpenPosMeasure] (S : Matrix (Fin m) (Fin m) ℝ)
    {G : E → EuclideanSpace ℝ (Fin m)} (hG : Continuous G) :
    IsMarkovKernel (mahalanobisPosteriorKernel π₀ S hG) := by
  rw [mahalanobisPosteriorKernel_def]; infer_instance

/-- **Bayes rule / regular conditional distribution for multivariate Gaussian noise**:
for independent prior sample `Θ ~ π₀` (open-positive probability measure) and noise
`E_noise ~ multivariateGaussian 0 S` with `S.PosDef`, the regular conditional distribution
`condDistrib Θ (fun ω ↦ G (Θ ω) + E_noise ω) P` coincides `P.map Y`-almost surely with
`fun y ↦ gibbsPosterior π₀ (mahalanobisMisfit S G y)`. -/
theorem condDistrib_eq_gibbsPosteriorKernel_cov [StandardBorelSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {π₀ : Measure E} [IsProbabilityMeasure π₀] [π₀.IsOpenPosMeasure]
    {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef)
    {G : E → EuclideanSpace ℝ (Fin m)} (hG : Continuous G)
    {Θ : Ω → E} {E_noise : Ω → EuclideanSpace ℝ (Fin m)}
    (hΘ_meas : Measurable Θ) (hE_meas : Measurable E_noise) (hΘ_law : P.map Θ = π₀)
    (hE_law : P.map E_noise = multivariateGaussian 0 S) (hindep : IndepFun Θ E_noise P) :
    condDistrib Θ (fun ω ↦ G (Θ ω) + E_noise ω) P =ᵐ[P.map (fun ω ↦ G (Θ ω) + E_noise ω)]
      fun y ↦ gibbsPosterior π₀ (mahalanobisMisfit S G y) := by
  obtain ⟨_, _, hmul_l, hmul_r, _⟩ := inv_cfcSqrt_props hS
  let A := Matrix.toEuclideanCLM (𝕜 := ℝ) ((CFC.sqrt S)⁻¹)
  let B := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
  have hAB (y : EuclideanSpace ℝ (Fin m)) : A (B y) = y := by
    change (A * B) y = y; rw [← map_mul, hmul_l, map_one]; rfl
  have hBA (y : EuclideanSpace ℝ (Fin m)) : B (A y) = y := by
    change (B * A) y = y; rw [← map_mul, hmul_r, map_one]; rfl
  let Y : Ω → EuclideanSpace ℝ (Fin m) := fun ω ↦ G (Θ ω) + E_noise ω
  have hY_meas : Measurable Y := (hG.measurable.comp hΘ_meas).add hE_meas
  let E_white : Ω → EuclideanSpace ℝ (Fin m) := fun ω ↦ A (E_noise ω)
  have hEw_meas : Measurable E_white := A.continuous.measurable.comp hE_meas
  have hEw_law : P.map E_white =
      multivariateGaussian 0 ((1 : ℝ) ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ)) := by
    rw [show E_white = A ∘ E_noise from rfl, ← Measure.map_map A.continuous.measurable hE_meas,
      hE_law, multivariateGaussian, Measure.map_map A.continuous.measurable (by fun_prop),
      show (⇑A ∘ fun x ↦ 0 + (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)) x) = id from
        funext fun x ↦ by simp only [Function.comp_apply, zero_add, id_eq]; exact hAB x,
      Measure.map_id]; simp [multivariateGaussian_zero_one]
  have hwhite_cd := condDistrib_eq_gibbsPosteriorKernel (π₀ := π₀) (σ := (1 : ℝ)) zero_lt_one
    (A.continuous.comp hG) hΘ_meas hEw_meas hΘ_law hEw_law
    (hindep.comp measurable_id A.continuous.measurable)
  let Yw : Ω → EuclideanSpace ℝ (Fin m) := fun ω ↦ A (G (Θ ω)) + E_white ω
  have hYw_eq : Yw = fun ω ↦ A (Y ω) := funext fun ω ↦ by simp [Yw, Y, E_white, map_add]
  have hYw_meas : Measurable Yw :=
    (A.continuous.measurable.comp (hG.measurable.comp hΘ_meas)).add hEw_meas
  have hcompProd_w := (condDistrib_ae_eq_iff_measure_eq_compProd hYw_meas.aemeasurable
    hΘ_meas.aemeasurable (gibbsPosteriorKernel π₀ one_ne_zero (A.continuous.comp hG))).1 hwhite_cd
  have hcompProd :
      P.map (fun ω ↦ (Y ω, Θ ω)) = P.map Y ⊗ₘ mahalanobisPosteriorKernel π₀ S hG := by
    have hmap_back : P.map (fun ω ↦ (Y ω, Θ ω)) =
        (P.map (fun ω ↦ (Yw ω, Θ ω))).map (Prod.map B id) := by
      rw [Measure.map_map ((B.continuous.measurable).prodMap measurable_id)
        (hYw_meas.prodMk hΘ_meas)]
      congr 1; ext ω <;> simp [Prod.map, hYw_eq, hBA (Y ω)]
    rw [hmap_back, hcompProd_w]; refine Measure.ext fun S' hS' ↦ ?_
    rw [Measure.map_apply ((B.continuous.measurable).prodMap measurable_id) hS',
      Measure.compProd_apply (hS'.preimage ((B.continuous.measurable).prodMap measurable_id)),
      Measure.compProd_apply hS', show P.map Yw = (P.map Y).map A by
        rw [Measure.map_map A.continuous.measurable hY_meas]
        exact congrArg (fun f ↦ Measure.map f P) hYw_eq, lintegral_map _ A.continuous.measurable]
    · exact lintegral_congr fun y ↦ by rw [show Prod.mk (A y) ⁻¹' (Prod.map B id ⁻¹' S') =
        Prod.mk y ⁻¹' S' by ext θ; simp [Prod.map, hBA y]]; rfl
    · exact Kernel.measurable_kernel_prodMk_left
        (hS'.preimage ((B.continuous.measurable).prodMap measurable_id))
  have hcd := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hY_meas hΘ_meas hcompProd
  filter_upwards [hcd] with y hy; rw [hy]; exact mahalanobisPosteriorKernel_apply π₀ hS hG y
end CondDistribCov
end MahalanobisMisfit
end Papers.arxiv_2504_01360
