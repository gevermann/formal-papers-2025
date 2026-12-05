module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eloy Mosig, Andrea Agazzi, Dario Trevisan,
   "Quantitative convergence of trained single layer neural networks to Gaussian processes",
   arXiv:2509.24544 (v1), https://arxiv.org/abs/2509.24544. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_24544.CoordinateTrajectory

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Polynomial-in-Time Linearization Bounds and Outer-Weight Bad-Event Estimates

Deterministic polynomial-in-time linearization bounds and outer-weight-only bad-event estimates for
nonlinear and linearized shallow-network gradient flows in `arXiv:2509.24544v1`, proved under
standard Lean axioms without spectral-gap or initialization-event restrictions:

1. **Polynomial-in-time test-vs-train and trajectory-difference bounds**:
   `poly_norm_testTrainDiff_paramFlow_sq_le`, `poly_norm_testTrainDiff_linParamFlow_sq_le`,
   `poly_norm_paramFlow_sub_linParamFlow_vec_sq_le`, and the combined wrapper
   `polynomial_time_bounds`.
2. **Outer-weight-only bad-event estimates**:
   `innerWeights θ₀`-independent pointwise bounds `badEvent_abs_shallowNet_sub_linearizedNet_sq_le`
   and `badEvent_abs_shallowNet_sub_linearizedNet_sq_le_one_add_pow_eight` used on `Sᶜ`.

## Source correspondence & errata

- `versione_finale.tex` (`arXiv:2509.24544v1`):
  - Theorem B.10 (`\label{thm:stime_polinomiali}`, lines 1552–1575, Appendix E lines 2616–2779) &
    Proposition 3.6 bad-event input (`\label{quasi_main}`, lines 1814–1940):
    `poly_norm_testTrainDiff_paramFlow_sq_le`, `poly_norm_testTrainDiff_linParamFlow_sq_le`,
    `poly_norm_paramFlow_sub_linParamFlow_vec_sq_le`, `polynomial_time_bounds`,
    `badEvent_abs_shallowNet_sub_linearizedNet_sq_le`.
- Errata: Theorem B.10 uses `‖innerWeights θ₀‖^2 * ‖outerWeights θ₀‖^2` for nonlinear input
  Lipschitz differences (alongside `outerWeights θ₀`-only bounds on `Sᶜ`), removes the spurious
  `1 / n₁^2` prefactor before `L(𝒳)^2` when summing `n₁` outer coordinates, and retains the
  `‖shallowNetVec Φ 𝒳 θ₀ - y‖` and `t^2` factors in the trajectory-difference bound.
-/

public section

open Filter MeasureTheory Matrix Set Topology WithLp
open scoped Matrix.Norms.Frobenius NNReal RealInnerProductSpace

namespace Papers.arxiv_2509_24544

private lemma le_of_sq_le_sq {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by nlinarith

private lemma abs_sq_le_of_abs_le {x b : ℝ} (_hb : 0 ≤ b) (h : |x| ≤ b) : x ^ 2 ≤ b ^ 2 := by
  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2

private lemma sq_add_le_two_mul_sq (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]


section PolynomialTimeBounds

variable {n₀ n₁ n : ℕ}

/-- First polynomial-in-time bound: squared Euclidean norm of the test-to-train discrepancy
along the nonlinear gradient flow. -/
theorem poly_norm_testTrainDiff_paramFlow_sq_le {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') (x : EuclideanSpace ℝ (Fin n₀))
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n))
    (θ₀ : ParamSpace n₀ n₁) {t : ℝ} (ht : 0 ≤ t) :
    ‖testTrainDiffVec (shallowNet Φ x (paramFlow Φ Φ' 𝒳 y θ₀ t))
        (shallowNetVec Φ 𝒳 (paramFlow Φ Φ' 𝒳 y θ₀ t))‖ ^ 2 ≤
      (4 * (n : ℝ) * (funcLipConst Φ) ^ 2 * (datasetMaxDist x 𝒳) ^ 2 /
          ((n₁ : ℝ) * (n₀ : ℝ))) * ‖innerWeights θ₀‖ ^ 2 * ‖outerWeights θ₀‖ ^ 2 +
        (4 * (n : ℝ) ^ 2 * (funcLipConst Φ) ^ 2 * (datasetMaxDist x 𝒳) ^ 2 *
            (funcSupNorm Φ) ^ 2 / ((n₁ : ℝ) * (n₀ : ℝ))) *
          ‖innerWeights θ₀‖ ^ 2 * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2 * t ^ 2 +
        (2 * (n : ℝ) ^ 2 * (funcLipConst Φ) ^ 2 * (datasetMaxDist x 𝒳) ^ 2 *
            (funcSupNorm Φ) ^ 2 * (funcSupNorm Φ') ^ 2 * ‖datasetMatrix 𝒳‖ ^ 2 /
            ((n₁ : ℝ) ^ 2 * (n₀ : ℝ) ^ 2)) *
          ‖outerWeights θ₀‖ ^ 2 * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 4 * t ^ 4 +
        (2 * (n : ℝ) ^ 3 * (funcLipConst Φ) ^ 2 * (datasetMaxDist x 𝒳) ^ 2 *
            (funcSupNorm Φ) ^ 4 * (funcSupNorm Φ') ^ 2 * ‖datasetMatrix 𝒳‖ ^ 2 /
            ((n₁ : ℝ) ^ 2 * (n₀ : ℝ) ^ 2)) *
          ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 6 * t ^ 6 +
        (8 * (n : ℝ) * (funcLipConst Φ) ^ 2 * (datasetMaxDist x 𝒳) ^ 2 *
            (funcSupNorm Φ') ^ 2 * ‖datasetMatrix 𝒳‖ ^ 2 / ((n₁ : ℝ) ^ 2 * (n₀ : ℝ) ^ 2)) *
          ‖outerWeights θ₀‖ ^ 4 * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2 * t ^ 2 +
        (8 * (n : ℝ) ^ 2 * (funcLipConst Φ) ^ 2 * (datasetMaxDist x 𝒳) ^ 2 *
            (funcSupNorm Φ) ^ 2 * (funcSupNorm Φ') ^ 2 * ‖datasetMatrix 𝒳‖ ^ 2 /
            ((n₁ : ℝ) ^ 2 * (n₀ : ℝ) ^ 2)) *
          ‖outerWeights θ₀‖ ^ 2 * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 4 * t ^ 4 := by
  set θt := paramFlow Φ Φ' 𝒳 y θ₀ t
  set s₀ := ‖shallowNetVec Φ 𝒳 θ₀ - y‖
  let M₀ := funcSupNorm Φ; let M₁ := funcSupNorm Φ'; let X_F := ‖datasetMatrix 𝒳‖
  have h0 : ∀ s ∈ Icc 0 t,
      (0 : ℝ) ≤ symmLamMin (empiricalNTKMatrix Φ Φ' 𝒳 (paramFlow Φ Φ' 𝒳 y θ₀ s)) :=
    fun s _ ↦ posSemidef_imp_symmLamMin_nonneg (posSemidef_empiricalNTKMatrix Φ Φ' 𝒳 _)
  have hin_split : ‖innerWeights θt‖ ^ 2 ≤
      2 * ‖innerWeights θ₀‖ ^ 2 +
        (((n : ℝ) * M₀ ^ 2 * M₁ ^ 2 * X_F ^ 2 / ((n₁ : ℝ) * (n₀ : ℝ))) * s₀ ^ 4 * t ^ 4 +
          (4 * M₁ ^ 2 * X_F ^ 2 / ((n₁ : ℝ) * (n₀ : ℝ))) *
            ‖outerWeights θ₀‖ ^ 2 * s₀ ^ 2 * t ^ 2) := by
    have hn : ‖innerWeights θt‖ ≤ ‖innerWeights (θt - θ₀)‖ + ‖innerWeights θ₀‖ := by
      simpa [innerWeights_sub] using norm_le_norm_sub_add (innerWeights θt) (innerWeights θ₀)
    have hsq := (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans
      (sq_add_le_two_mul_sq ‖innerWeights (θt - θ₀)‖ ‖innerWeights θ₀‖)
    have hin := norm_innerWeights_paramFlow_sub_sq_le hΦ 𝒳 y θ₀ ht h0
    simp only [scalarIt_zero_right] at hin
    change ‖innerWeights (θt - θ₀)‖ ^ 2 ≤ _ at hin
    have h2div : 2 * (((n : ℝ) * M₀ ^ 2 * M₁ ^ 2 * X_F ^ 2 / (2 * (n₁ : ℝ) * (n₀ : ℝ))) *
          s₀ ^ 4 * t ^ 4 +
        (2 * M₁ ^ 2 * X_F ^ 2 / ((n₁ : ℝ) * (n₀ : ℝ))) * ‖outerWeights θ₀‖ ^ 2 * s₀ ^ 2 * t ^ 2) =
      ((n : ℝ) * M₀ ^ 2 * M₁ ^ 2 * X_F ^ 2 / ((n₁ : ℝ) * (n₀ : ℝ))) * s₀ ^ 4 * t ^ 4 +
        (4 * M₁ ^ 2 * X_F ^ 2 / ((n₁ : ℝ) * (n₀ : ℝ))) *
          ‖outerWeights θ₀‖ ^ 2 * s₀ ^ 2 * t ^ 2 := by
      ring
    dsimp only [s₀, M₀, M₁, X_F] at hin h2div ⊢; linarith
  have hout_split : ‖outerWeights θt‖ ^ 2 ≤
      2 * ‖outerWeights θ₀‖ ^ 2 + 2 * (n : ℝ) * M₀ ^ 2 * s₀ ^ 2 * t ^ 2 := by
    have hn : ‖outerWeights θt‖ ≤ ‖outerWeights (θt - θ₀)‖ + ‖outerWeights θ₀‖ := by
      simpa [outerWeights_sub] using norm_le_norm_sub_add (outerWeights θt) (outerWeights θ₀)
    have hsq := (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans
      (sq_add_le_two_mul_sq ‖outerWeights (θt - θ₀)‖ ‖outerWeights θ₀‖)
    have hout := norm_outerWeights_paramFlow_sub_le hΦ 𝒳 y θ₀ ht h0
    simp only [scalarIt_zero_right] at hout
    have hout2 := pow_le_pow_left₀ (norm_nonneg _) hout 2
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), ← outerWeights_sub] at hout2
    dsimp only [s₀, M₀] at hout2 ⊢; linarith
  have hpre : 0 ≤ (n : ℝ) * (funcLipConst Φ) ^ 2 * (datasetMaxDist x 𝒳) ^ 2 /
      ((n₁ : ℝ) * (n₀ : ℝ)) := by have := hΦ.funcLipConst_nonneg; positivity
  refine (norm_testTrainDiffVec_shallowNet_sq_le hΦ x 𝒳 θt).trans ?_
  calc ((n : ℝ) * (funcLipConst Φ) ^ 2 * (datasetMaxDist x 𝒳) ^ 2 /
        ((n₁ : ℝ) * (n₀ : ℝ))) * ‖innerWeights θt‖ ^ 2 * ‖outerWeights θt‖ ^ 2
      ≤ ((n : ℝ) * (funcLipConst Φ) ^ 2 * (datasetMaxDist x 𝒳) ^ 2 / ((n₁ : ℝ) * (n₀ : ℝ))) *
          (2 * ‖innerWeights θ₀‖ ^ 2 +
            (((n : ℝ) * M₀ ^ 2 * M₁ ^ 2 * X_F ^ 2 / ((n₁ : ℝ) * (n₀ : ℝ))) * s₀ ^ 4 * t ^ 4 +
              (4 * M₁ ^ 2 * X_F ^ 2 / ((n₁ : ℝ) * (n₀ : ℝ))) *
                ‖outerWeights θ₀‖ ^ 2 * s₀ ^ 2 * t ^ 2)) *
          (2 * ‖outerWeights θ₀‖ ^ 2 + 2 * (n : ℝ) * M₀ ^ 2 * s₀ ^ 2 * t ^ 2) := by gcongr
    _ = _ := by dsimp only [M₀, M₁, X_F, s₀]; simp only [div_eq_mul_inv, mul_inv]; ring

/-- Second polynomial-in-time bound: squared Euclidean norm of the test-to-train discrepancy
along the linearized gradient flow. -/
theorem poly_norm_testTrainDiff_linParamFlow_sq_le {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') (x : EuclideanSpace ℝ (Fin n₀))
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n))
    (θ₀ : ParamSpace n₀ n₁) {t : ℝ} (ht : 0 ≤ t) :
    ‖testTrainDiffVec (linearizedNet Φ Φ' x θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t))
        (linearizedNetVec Φ Φ' 𝒳 θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t))‖ ^ 2 ≤
      (2 * (n : ℝ) * (funcLipConst Φ) ^ 2 * (datasetMaxDist x 𝒳) ^ 2 /
          ((n₁ : ℝ) * (n₀ : ℝ))) * ‖innerWeights θ₀‖ ^ 2 * ‖outerWeights θ₀‖ ^ 2 +
        (4 * (funcLipConst Φ') ^ 2 * (funcSupNorm Φ') ^ 2 * ‖datasetMatrix 𝒳‖ ^ 4 *
            (datasetMaxDist x 𝒳) ^ 2 / ((n₁ : ℝ) ^ 2 * (n₀ : ℝ) ^ 3)) *
          ‖innerWeights θ₀‖ ^ 2 * ‖outerWeights θ₀‖ ^ 4 *
          ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2 * t ^ 2 +
        (4 * (n : ℝ) * (funcLipConst Φ') ^ 2 * (funcSupNorm Φ) ^ 2 * ‖datasetMatrix 𝒳‖ ^ 2 *
            (datasetMaxDist x 𝒳) ^ 2 / ((n₁ : ℝ) * (n₀ : ℝ) ^ 2)) *
          ‖innerWeights θ₀‖ ^ 2 * ‖outerWeights θ₀‖ ^ 2 *
          ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2 * t ^ 2 +
        (4 * (n : ℝ) * (funcSupNorm Φ') ^ 4 * ‖datasetMatrix 𝒳‖ ^ 2 *
            (datasetMaxDist x 𝒳) ^ 2 / ((n₁ : ℝ) ^ 2 * (n₀ : ℝ) ^ 2)) *
          ‖outerWeights θ₀‖ ^ 4 * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2 * t ^ 2 +
        (4 * (n : ℝ) ^ 2 * (funcSupNorm Φ') ^ 2 * (funcSupNorm Φ) ^ 2 *
            (datasetMaxDist x 𝒳) ^ 2 / ((n₁ : ℝ) * (n₀ : ℝ))) *
          ‖outerWeights θ₀‖ ^ 2 * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2 * t ^ 2 +
        (2 * (n : ℝ) * (funcLipConst Φ) ^ 2 * (funcSupNorm Φ') ^ 2 * ‖datasetMatrix 𝒳‖ ^ 2 *
            (datasetMaxDist x 𝒳) ^ 2 / ((n₁ : ℝ) ^ 2 * (n₀ : ℝ) ^ 2)) *
          ‖innerWeights θ₀‖ ^ 2 * ‖outerWeights θ₀‖ ^ 2 *
          ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2 * t ^ 2 +
        (2 * (n : ℝ) ^ 2 * (funcLipConst Φ) ^ 2 * (funcSupNorm Φ) ^ 2 *
            (datasetMaxDist x 𝒳) ^ 2 / ((n₁ : ℝ) * (n₀ : ℝ))) *
          ‖innerWeights θ₀‖ ^ 2 * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2 * t ^ 2 := by
  set w := linParamFlow Φ Φ' 𝒳 y θ₀ t - θ₀
  set s₀ := ‖shallowNetVec Φ 𝒳 θ₀ - y‖
  have hdecomp : ‖testTrainDiffVec (linearizedNet Φ Φ' x θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t))
      (linearizedNetVec Φ Φ' 𝒳 θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t))‖ ^ 2 ≤
      2 * ‖testTrainDiffVec (shallowNet Φ x θ₀) (shallowNetVec Φ 𝒳 θ₀)‖ ^ 2 +
        2 * (∑ i : Fin n, ‖shallowNetGrad Φ Φ' x θ₀ - shallowNetGrad Φ Φ' (𝒳 i) θ₀‖ ^ 2) *
          ‖w‖ ^ 2 := by
    rw [norm_testTrainDiffVec_sq, norm_testTrainDiffVec_sq, Finset.mul_sum, Finset.mul_sum,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [linearizedNetVec_ofLp_apply, shallowNetVec_ofLp_apply, linearizedNet_def]
    rw [show (shallowNet Φ x θ₀ + ⟪shallowNetGrad Φ Φ' x θ₀, w⟫) -
          (shallowNet Φ (𝒳 i) θ₀ + ⟪shallowNetGrad Φ Φ' (𝒳 i) θ₀, w⟫) =
        (shallowNet Φ x θ₀ - shallowNet Φ (𝒳 i) θ₀) +
          ⟪shallowNetGrad Φ Φ' x θ₀ - shallowNetGrad Φ Φ' (𝒳 i) θ₀, w⟫ by
        rw [inner_sub_left]; ring]
    have hb2 : ⟪shallowNetGrad Φ Φ' x θ₀ - shallowNetGrad Φ Φ' (𝒳 i) θ₀, w⟫ ^ 2 ≤
        ‖shallowNetGrad Φ Φ' x θ₀ - shallowNetGrad Φ Φ' (𝒳 i) θ₀‖ ^ 2 * ‖w‖ ^ 2 := by
      rw [← mul_pow]; exact abs_sq_le_of_abs_le (by positivity) (abs_real_inner_le_norm _ _)
    linarith [sq_add_le_two_mul_sq (shallowNet Φ x θ₀ - shallowNet Φ (𝒳 i) θ₀)
      ⟪shallowNetGrad Φ Φ' x θ₀ - shallowNetGrad Φ Φ' (𝒳 i) θ₀, w⟫]
  have h1 := norm_testTrainDiffVec_shallowNet_sq_le hΦ x 𝒳 θ₀
  have h2 := sum_norm_shallowNetGrad_sub_input_sq_le hΦ x 𝒳 θ₀
  have h3 := norm_linParamFlow_sub_sq_le_time hΦ 𝒳 y θ₀ ht
  refine hdecomp.trans ?_
  calc 2 * ‖testTrainDiffVec (shallowNet Φ x θ₀) (shallowNetVec Φ 𝒳 θ₀)‖ ^ 2 +
        2 * (∑ i : Fin n, ‖shallowNetGrad Φ Φ' x θ₀ - shallowNetGrad Φ Φ' (𝒳 i) θ₀‖ ^ 2) *
          ‖w‖ ^ 2
      ≤ 2 * (((n : ℝ) * (funcLipConst Φ) ^ 2 * (datasetMaxDist x 𝒳) ^ 2 /
            ((n₁ : ℝ) * (n₀ : ℝ))) * ‖innerWeights θ₀‖ ^ 2 * ‖outerWeights θ₀‖ ^ 2) +
          2 * ((2 * (funcLipConst Φ') ^ 2 * ‖datasetMatrix 𝒳‖ ^ 2 * (datasetMaxDist x 𝒳) ^ 2 /
              ((n₁ : ℝ) * (n₀ : ℝ) ^ 2)) * ‖innerWeights θ₀‖ ^ 2 * ‖outerWeights θ₀‖ ^ 2 +
            (2 * (n : ℝ) * (funcSupNorm Φ') ^ 2 * (datasetMaxDist x 𝒳) ^ 2 /
              ((n₁ : ℝ) * (n₀ : ℝ))) * ‖outerWeights θ₀‖ ^ 2 +
            ((n : ℝ) * (funcLipConst Φ) ^ 2 * (datasetMaxDist x 𝒳) ^ 2 /
              ((n₁ : ℝ) * (n₀ : ℝ))) * ‖innerWeights θ₀‖ ^ 2) *
          (((funcSupNorm Φ') ^ 2 * ‖datasetMatrix 𝒳‖ ^ 2 / ((n₁ : ℝ) * (n₀ : ℝ))) *
              ‖outerWeights θ₀‖ ^ 2 * s₀ ^ 2 * t ^ 2 +
            (n : ℝ) * (funcSupNorm Φ) ^ 2 * s₀ ^ 2 * t ^ 2) := by gcongr
    _ = _ := by simp only [div_eq_mul_inv, mul_inv]; ring

private lemma norm_le_of_inner_deriv_le {k : ℕ} {d : ℝ → EuclideanSpace ℝ (Fin k)}
    {Ψ Ψ' : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hd0 : d 0 = 0) (hΨ0 : Ψ 0 = 0)
    (hΨ_nn : ∀ s ∈ Icc 0 t, 0 ≤ Ψ s)
    (hd_cont : ContinuousOn d (Icc 0 t)) (hΨ_cont : ContinuousOn Ψ (Icc 0 t))
    (hd_deriv : ∀ s ∈ Ico 0 t, ∃ d', HasDerivWithinAt d d' (Ici s) s ∧ ⟪d s, d'⟫ ≤ Ψ' s * ‖d s‖)
    (hΨ_deriv : ∀ s ∈ Ico 0 t, HasDerivWithinAt Ψ (Ψ' s) (Ici s) s ∧ 0 ≤ Ψ' s) :
    ‖d t‖ ≤ Ψ t := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  by_contra hlt; push Not at hlt
  let S : Set ℝ := {s ∈ Icc 0 t | Ψ s + ε ≤ ‖d s‖}
  have hS_closed : IsClosed S := by
    have hcl :=
      (hd_cont.norm.sub (hΨ_cont.add (continuousOn_const (c := ε)))).preimage_isClosed_of_isClosed
        isClosed_Icc (isClosed_Ici (a := (0 : ℝ)))
    convert hcl using 1; ext s; simp [S, sub_nonneg]
  have hS_bdd : BddBelow S := ⟨0, fun s hs ↦ hs.1.1⟩
  let t₁ : ℝ := sInf S
  have ht₁_mem : t₁ ∈ S := hS_closed.csInf_mem ⟨t, ⟨ht, le_rfl⟩, hlt.le⟩ hS_bdd
  have hstrict : ∀ s ∈ Ico 0 t₁, ‖d s‖ < Ψ s + ε := fun s hs ↦ by
    by_contra hge
    exact hs.2.not_ge (csInf_le hS_bdd ⟨⟨hs.1, hs.2.le.trans ht₁_mem.1.2⟩, not_lt.mp hge⟩)
  classical
  let f' : ℝ → ℝ := fun s ↦ if h : s ∈ Ico 0 t₁ then
    2 * ⟪d s, (hd_deriv s ⟨h.1, h.2.trans_le ht₁_mem.1.2⟩).choose⟫ else 0
  have hcmp := image_le_of_deriv_right_le_deriv_boundary
    (f := fun s ↦ ‖d s‖ ^ 2) (f' := f')
    (B := fun s ↦ (Ψ s + ε) ^ 2 - ε ^ 2 / 2) (B' := fun s ↦ 2 * (Ψ s + ε) * Ψ' s)
    ((hd_cont.mono (Icc_subset_Icc_right ht₁_mem.1.2)).norm.pow 2)
    (fun s hs ↦ by
      dsimp only [f']; rw [dite_eq_left hs]
      exact hasDerivWithinAt_euclid_norm_sq
        (hd_deriv s ⟨hs.1, hs.2.trans_le ht₁_mem.1.2⟩).choose_spec.1)
    (by simp only [hd0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          hΨ0, zero_add]; nlinarith [sq_pos_of_pos hε])
    (((hΨ_cont.mono (Icc_subset_Icc_right ht₁_mem.1.2)).add continuousOn_const).pow 2 |>.sub
      continuousOn_const)
    (fun s hs ↦ (((hΨ_deriv s ⟨hs.1, hs.2.trans_le ht₁_mem.1.2⟩).1.add_const ε).pow 2
      |>.sub_const (ε ^ 2 / 2)).congr_deriv (by norm_num))
    (fun s hs ↦ by
      dsimp only [f']; rw [dite_eq_left hs]
      have hinner := (hd_deriv s ⟨hs.1, hs.2.trans_le ht₁_mem.1.2⟩).choose_spec.2
      have hΨ'0 := (hΨ_deriv s ⟨hs.1, hs.2.trans_le ht₁_mem.1.2⟩).2
      have h1 : ‖d s‖ ≤ Ψ s + ε := (hstrict s hs).le
      nlinarith)
    ⟨ht₁_mem.1.1, le_rfl⟩
  have hΨ_t₁ : 0 ≤ Ψ t₁ := hΨ_nn t₁ ht₁_mem.1
  have hsq1 : (Ψ t₁ + ε) ^ 2 ≤ ‖d t₁‖ ^ 2 :=
    pow_le_pow_left₀ (by linarith) ht₁_mem.2 2
  nlinarith [sq_pos_of_pos hε]

private lemma sq_sum_nine_le (a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ : ℝ) :
    (a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ + a₈ + a₉) ^ 2 ≤
      9 * (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + a₄ ^ 2 + a₅ ^ 2 + a₆ ^ 2 + a₇ ^ 2 + a₈ ^ 2 + a₉ ^ 2) := by
  have h3 : ∀ x y z : ℝ, (x + y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := fun x y z ↦ by
    nlinarith [sq_nonneg (x - y), sq_nonneg (x - z), sq_nonneg (y - z)]
  have h1 := h3 a₁ a₂ a₃; have h2 := h3 a₄ a₅ a₆; have h4 := h3 a₇ a₈ a₉
  have h5 := h3 (a₁ + a₂ + a₃) (a₄ + a₅ + a₆) (a₇ + a₈ + a₉)
  rw [show a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ + a₈ + a₉ =
      (a₁ + a₂ + a₃) + (a₄ + a₅ + a₆) + (a₇ + a₈ + a₉) by ring]; linarith

/-- Third polynomial-in-time bound: squared Euclidean distance between nonlinear and linearized
training predictions
`‖shallowNetVec Φ 𝒳 (paramFlow ... t) - linearizedNetVec Φ Φ' 𝒳 θ₀ (linParamFlow ... t)‖ ^ 2`. -/
theorem poly_norm_paramFlow_sub_linParamFlow_vec_sq_le {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) (θ₀ : ParamSpace n₀ n₁) {t : ℝ} (ht : 0 ≤ t) :
    ‖shallowNetVec Φ 𝒳 (paramFlow Φ Φ' 𝒳 y θ₀ t) -
        linearizedNetVec Φ Φ' 𝒳 θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t)‖ ^ 2 ≤
      (anchoredDatasetJacLip Φ Φ' 𝒳 θ₀) ^ 2 *
        ((2 * (n : ℝ) * ‖datasetMatrix 𝒳‖ ^ 4 * (funcSupNorm Φ) ^ 2 * (funcSupNorm Φ') ^ 4 /
            ((n₁ : ℝ) ^ 2 * (n₀ : ℝ) ^ 2)) *
            ‖outerWeights θ₀‖ ^ 2 * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 6 * t ^ 6 +
          ((n : ℝ) ^ 2 * ‖datasetMatrix 𝒳‖ ^ 4 * (funcSupNorm Φ) ^ 4 * (funcSupNorm Φ') ^ 4 /
              (2 * (n₁ : ℝ) ^ 2 * (n₀ : ℝ) ^ 2)) *
            ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 8 * t ^ 8 +
          (2 * (n : ℝ) ^ 2 * ‖datasetMatrix 𝒳‖ ^ 2 * (funcSupNorm Φ) ^ 4 * (funcSupNorm Φ') ^ 2 /
              ((n₁ : ℝ) * (n₀ : ℝ))) *
            ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 6 * t ^ 6 +
          (18 * ‖datasetMatrix 𝒳‖ ^ 4 * (funcSupNorm Φ') ^ 4 /
              ((n₁ : ℝ) ^ 2 * (n₀ : ℝ) ^ 2)) *
            ‖outerWeights θ₀‖ ^ 4 * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 4 * t ^ 4 +
          (9 * (n : ℝ) * ‖datasetMatrix 𝒳‖ ^ 4 * (funcSupNorm Φ) ^ 2 * (funcSupNorm Φ') ^ 4 /
              (2 * (n₁ : ℝ) ^ 2 * (n₀ : ℝ) ^ 2)) *
            ‖outerWeights θ₀‖ ^ 2 * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 6 * t ^ 6 +
          (18 * (n : ℝ) * ‖datasetMatrix 𝒳‖ ^ 2 * (funcSupNorm Φ) ^ 2 * (funcSupNorm Φ') ^ 2 /
              ((n₁ : ℝ) * (n₀ : ℝ))) *
            ‖outerWeights θ₀‖ ^ 2 * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 4 * t ^ 4 +
          (9 * (n : ℝ) * ‖datasetMatrix 𝒳‖ ^ 2 * (funcSupNorm Φ) ^ 2 * (funcSupNorm Φ') ^ 2 /
              ((n₁ : ℝ) * (n₀ : ℝ))) *
            ‖outerWeights θ₀‖ ^ 2 * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 4 * t ^ 4 +
          (9 * (n : ℝ) ^ 2 * ‖datasetMatrix 𝒳‖ ^ 2 * (funcSupNorm Φ) ^ 4 * (funcSupNorm Φ') ^ 2 /
              (4 * (n₁ : ℝ) * (n₀ : ℝ))) *
            ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 6 * t ^ 6 +
          (9 * (n : ℝ) ^ 2 * (funcSupNorm Φ) ^ 4) *
            ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 4 * t ^ 4) := by
  set s₀ := ‖shallowNetVec Φ 𝒳 θ₀ - y‖
  set L := anchoredDatasetJacLip Φ Φ' 𝒳 θ₀
  set X_F := ‖datasetMatrix 𝒳‖; set M₀ := funcSupNorm Φ; set M₁ := funcSupNorm Φ'
  set Jbnd := (2 * X_F * M₁ / Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ))) * ‖outerWeights θ₀‖ +
    (Real.sqrt (n : ℝ) * M₀ * X_F * M₁ / Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ))) * s₀ * t +
    2 * Real.sqrt (n : ℝ) * M₀
  set A₂ := (Real.sqrt (n : ℝ) * M₀ * M₁ * X_F / Real.sqrt (2 * (n₁ : ℝ) * (n₀ : ℝ))) * s₀ ^ 2
  set A₁ := (Real.sqrt 2 * M₁ * X_F / Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ))) *
    ‖outerWeights θ₀‖ * s₀ + Real.sqrt (n : ℝ) * M₀ * s₀
  let Ψ : ℝ → ℝ := fun s ↦ L * Jbnd * s₀ * ((A₂ / 3) * s ^ 3 + (A₁ / 2) * s ^ 2)
  let Ψ' : ℝ → ℝ := fun s ↦ L * Jbnd * s₀ * (A₂ * s ^ 2 + A₁ * s)
  let d : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦
    shallowNetVec Φ 𝒳 (paramFlow Φ Φ' 𝒳 y θ₀ s) -
      linearizedNetVec Φ Φ' 𝒳 θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ s)
  have hlin_cont :
      Continuous (fun s ↦ linearizedNetVec Φ Φ' 𝒳 θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ s)) := by
    rw [show (fun s ↦ linearizedNetVec Φ Φ' 𝒳 θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ s)) =
        fun s ↦ WithLp.toLp 2 fun i : Fin n ↦
          shallowNet Φ (𝒳 i) θ₀ + ⟪shallowNetGrad Φ Φ' (𝒳 i) θ₀, linParamFlow Φ Φ' 𝒳 y θ₀ s - θ₀⟫ by
      ext s i; simp [linearizedNetVec_ofLp_apply, linearizedNet_def]]
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ continuous_const.add
      (continuous_const.inner ((continuous_iff_continuousAt.mpr fun s ↦
        (hasDerivAt_linParamFlow Φ Φ' 𝒳 y θ₀ s).continuousAt).sub continuous_const)))
  have hd_norm : ‖d t‖ ≤ Ψ t := by
    refine norm_le_of_inner_deriv_le (Ψ' := Ψ') ht (by simp [d]) (by simp [Ψ])
      (fun s hs ↦ by
        dsimp only [Ψ, Jbnd, A₂, A₁, X_F, M₀, M₁, s₀]
        have := anchoredDatasetJacLip_nonneg Φ Φ' 𝒳 θ₀
        have := hΦ.funcSupNorm_nonneg; have := hΦ.funcSupNorm_deriv_nonneg; have := hs.1
        positivity)
      (((continuous_shallowNetVec hΦ.continuous 𝒳).comp_continuousOn
        ((continuousOn_paramFlow hΦ 𝒳 y θ₀).mono Icc_subset_Ici_self)).sub
        hlin_cont.continuousOn)
      (Continuous.continuousOn (by fun_prop)) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · set ks := empiricalNTKMatrix Φ Φ' 𝒳 (paramFlow Φ Φ' 𝒳 y θ₀ s)
      set k₀ := empiricalNTKMatrix Φ Φ' 𝒳 θ₀
      set fs := shallowNetVec Φ 𝒳 (paramFlow Φ Φ' 𝒳 y θ₀ s)
      refine ⟨-Matrix.toEuclideanLin (ks - k₀) (fs - y) - Matrix.toEuclideanLin k₀ (d s), ?_, ?_⟩
      · refine (((hasDerivWithinAt_shallowNetVec_paramFlow hΦ 𝒳 y θ₀ hs.1).mono
          (Ici_subset_Ici.mpr hs.1)).sub
          (hasDerivAt_linearizedNetVec_linParamFlow Φ Φ' 𝒳 y θ₀ s).hasDerivWithinAt).congr_deriv ?_
        have hlin_sub : Matrix.toEuclideanLin (ks - k₀) (fs - y) =
            Matrix.toEuclideanLin ks (fs - y) - Matrix.toEuclideanLin k₀ (fs - y) :=
          LinearMap.congr_fun (Matrix.toEuclideanLin.map_sub ks k₀) (fs - y)
        rw [hlin_sub]
        ext i; dsimp only [d]
        simp only [WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_neg, Pi.neg_apply,
          Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
        rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib,
          ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      · have hpsd : 0 ≤ ⟪d s, Matrix.toEuclideanLin k₀ (d s)⟫ :=
          (mul_nonneg (posSemidef_imp_symmLamMin_nonneg (posSemidef_empiricalNTKMatrix Φ Φ' 𝒳 θ₀))
            (sq_nonneg _)).trans (symmLamMin_mul_norm_sq_le_inner
              (isSymm_empiricalNTKMatrix Φ Φ' 𝒳 θ₀) (d s))
        rw [show ⟪d s, -Matrix.toEuclideanLin (ks - k₀) (fs - y) -
              Matrix.toEuclideanLin k₀ (d s)⟫ =
            -⟪d s, Matrix.toEuclideanLin (ks - k₀) (fs - y)⟫ -
              ⟪d s, Matrix.toEuclideanLin k₀ (d s)⟫ by
          rw [sub_eq_add_neg, inner_add_right, inner_neg_right, inner_neg_right]; ring]
        have hk_le : ‖ks - k₀‖ ≤ L * Jbnd * (A₂ * s ^ 2 + A₁ * s) := by
          have h1 := norm_empiricalNTKMatrix_sub_le hΦ 𝒳 (paramFlow Φ Φ' 𝒳 y θ₀ s) θ₀
          have hJ_s := norm_datasetJacobianMatrix_le hΦ 𝒳 (paramFlow Φ Φ' 𝒳 y θ₀ s)
          have hJ_0 := norm_datasetJacobianMatrix_le hΦ 𝒳 θ₀
          have hout_s := norm_outerWeights_paramFlow_le_time hΦ 𝒳 y θ₀ hs.1
          have hJ_sum : ‖datasetJacobianMatrix Φ Φ' 𝒳 (paramFlow Φ Φ' 𝒳 y θ₀ s)‖ +
              ‖datasetJacobianMatrix Φ Φ' 𝒳 θ₀‖ ≤ Jbnd := by
            have hcoeff : 0 ≤ X_F * M₁ / Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)) := by
              have := hΦ.funcSupNorm_deriv_nonneg; positivity
            have hst : Real.sqrt (n : ℝ) * M₀ * s₀ * s ≤ Real.sqrt (n : ℝ) * M₀ * s₀ * t := by
              have := hΦ.funcSupNorm_nonneg; gcongr; exact hs.2.le
            have hout_t : ‖outerWeights (paramFlow Φ Φ' 𝒳 y θ₀ s)‖ ≤
                ‖outerWeights θ₀‖ + Real.sqrt (n : ℝ) * M₀ * s₀ * t := by
              dsimp only [M₀, s₀]; linarith
            have hmul := mul_le_mul_of_nonneg_left hout_t hcoeff
            dsimp only [Jbnd, X_F, M₀, M₁] at hmul hJ_s hJ_0 ⊢
            have hassoc1 : ‖datasetMatrix 𝒳‖ * funcSupNorm Φ' *
                  ‖outerWeights (paramFlow Φ Φ' 𝒳 y θ₀ s)‖ / Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)) =
                (‖datasetMatrix 𝒳‖ * funcSupNorm Φ' / Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ))) *
                  ‖outerWeights (paramFlow Φ Φ' 𝒳 y θ₀ s)‖ := by ring
            have hassoc2 : (‖datasetMatrix 𝒳‖ * funcSupNorm Φ' /
                  Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ))) *
                  (‖outerWeights θ₀‖ + Real.sqrt (n : ℝ) * funcSupNorm Φ * s₀ * t) +
                (‖datasetMatrix 𝒳‖ * funcSupNorm Φ' * ‖outerWeights θ₀‖ /
                  Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)) + Real.sqrt (n : ℝ) * funcSupNorm Φ) +
                Real.sqrt (n : ℝ) * funcSupNorm Φ =
              (2 * ‖datasetMatrix 𝒳‖ * funcSupNorm Φ' / Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ))) *
                  ‖outerWeights θ₀‖ +
                (Real.sqrt (n : ℝ) * funcSupNorm Φ * ‖datasetMatrix 𝒳‖ * funcSupNorm Φ' /
                  Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ))) * s₀ * t +
                2 * Real.sqrt (n : ℝ) * funcSupNorm Φ := by ring
            linarith
          have hθ_s : ‖paramFlow Φ Φ' 𝒳 y θ₀ s - θ₀‖ ≤ A₂ * s ^ 2 + A₁ * s :=
            (norm_paramFlow_sub_le hΦ 𝒳 y θ₀ hs.1 (fun τ _ ↦ posSemidef_imp_symmLamMin_nonneg
              (posSemidef_empiricalNTKMatrix Φ Φ' 𝒳 _))).trans_eq
              (by simp only [scalarIt_zero_right]; dsimp only [A₂, A₁, X_F, M₀, M₁, s₀]; ring)
          have hL0 : 0 ≤ L := anchoredDatasetJacLip_nonneg _ _ _ _
          have hJbnd0 : 0 ≤ Jbnd := by
            dsimp only [Jbnd, X_F, M₀, M₁, s₀]
            have := hΦ.funcSupNorm_nonneg; have := hΦ.funcSupNorm_deriv_nonneg; positivity
          exact h1.trans ((mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hJ_sum hL0) (norm_nonneg _)).trans
            ((mul_le_mul_of_nonneg_left hθ_s (mul_nonneg hJbnd0 hL0)).trans_eq (by ring)))
        have hcs : -⟪d s, Matrix.toEuclideanLin (ks - k₀) (fs - y)⟫ ≤
            ‖d s‖ * ‖Matrix.toEuclideanLin (ks - k₀) (fs - y)‖ :=
          (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
        have hbound_prod : ‖Matrix.toEuclideanLin (ks - k₀) (fs - y)‖ ≤ Ψ' s :=
          (norm_toEuclideanLin_mulVec_le (ks - k₀) (fs - y)).trans ((mul_le_mul hk_le
            (norm_shallowNetVec_paramFlow_sub_le hΦ 𝒳 y θ₀ hs.1) (norm_nonneg _)
            (by have := anchoredDatasetJacLip_nonneg Φ Φ' 𝒳 θ₀
                have := hΦ.funcSupNorm_nonneg; have := hΦ.funcSupNorm_deriv_nonneg
                have := hs.1; positivity)).trans_eq (by dsimp only [Ψ']; ring))
        nlinarith [norm_nonneg (d s)]
    · refine ⟨(((hasDerivAt_id' s).pow 3).const_mul (A₂ / 3) |>.add
          (((hasDerivAt_id' s).pow 2).const_mul (A₁ / 2))).const_mul (L * Jbnd * s₀)
          |>.congr_deriv (by norm_num; ring) |>.hasDerivWithinAt, ?_⟩
      dsimp only [Ψ', Jbnd, A₂, A₁, X_F, M₀, M₁, s₀]
      have := anchoredDatasetJacLip_nonneg Φ Φ' 𝒳 θ₀
      have := hΦ.funcSupNorm_nonneg; have := hΦ.funcSupNorm_deriv_nonneg; have := hs.1
      positivity
  refine (pow_le_pow_left₀ (norm_nonneg _) hd_norm 2).trans ?_
  set c₁ := (2 * X_F * M₁ / Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ))) * ‖outerWeights θ₀‖
  set c₂ := (Real.sqrt (n : ℝ) * M₀ * X_F * M₁ / Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ))) * s₀ * t
  set c₃ := 2 * Real.sqrt (n : ℝ) * M₀
  set b₁ := (Real.sqrt 2 * M₁ * X_F / Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ))) * ‖outerWeights θ₀‖ * s₀ / 2
  set b₂ := Real.sqrt (n : ℝ) * M₀ * s₀ / 2
  set u₁ := c₁ * (A₂ / 3) * t ^ 3 * s₀; set u₂ := c₂ * (A₂ / 3) * t ^ 3 * s₀
  set u₃ := c₃ * (A₂ / 3) * t ^ 3 * s₀; set u₄ := c₁ * b₁ * t ^ 2 * s₀
  set u₅ := c₂ * b₁ * t ^ 2 * s₀; set u₆ := c₃ * b₁ * t ^ 2 * s₀
  set u₇ := c₁ * b₂ * t ^ 2 * s₀; set u₈ := c₂ * b₂ * t ^ 2 * s₀; set u₉ := c₃ * b₂ * t ^ 2 * s₀
  rw [show Ψ t = L * (u₁ + u₂ + u₃ + u₄ + u₅ + u₆ + u₇ + u₈ + u₉) by
        dsimp only [Ψ, Jbnd, A₁, u₁, u₂, u₃, u₄, u₅, u₆, u₇, u₈, u₉, c₁, c₂, c₃, b₁, b₂]; ring,
      mul_pow]
  refine mul_le_mul_of_nonneg_left ((sq_sum_nine_le u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈ u₉).trans_eq ?_)
    (sq_nonneg L)
  dsimp only [u₁, u₂, u₃, u₄, u₅, u₆, u₇, u₈, u₉, c₁, c₂, c₃, b₁, b₂, A₂]
  simp only [div_eq_mul_inv, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n),
    Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg n₁) (Nat.cast_nonneg n₀)),
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * (n₁ : ℝ) * (n₀ : ℝ)),
    Real.sq_sqrt zero_le_two, mul_inv]
  ring

private lemma le_of_sub_nonneg {a b : ℝ} (h : 0 ≤ b - a) : a ≤ b := sub_nonneg.mp h

/-- Bundled polynomial-in-time bounds with strictly positive constants independent of `n₁`, `n₀`,
and `t`. -/
theorem polynomial_time_bounds {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    (x : EuclideanSpace ℝ (Fin n₀)) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) :
    ∃ (A₀ A₁ A₂ A₃ A₄ A₅ B₀ B₁ B₂ B₃ B₄ B₅ B₆ B₇ B₈ B₉
        C₁ C₂ C₃ C₄ C₅ C₆ C₇ C₈ C₉ : ℝ),
      0 < A₀ ∧ 0 < A₁ ∧ 0 < A₂ ∧ 0 < A₃ ∧ 0 < A₄ ∧ 0 < A₅ ∧
      0 < B₀ ∧ 0 < B₁ ∧ 0 < B₂ ∧ 0 < B₃ ∧ 0 < B₄ ∧ 0 < B₅ ∧ 0 < B₆ ∧ 0 < B₇ ∧ 0 < B₈ ∧ 0 < B₉ ∧
      0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧ 0 < C₄ ∧ 0 < C₅ ∧ 0 < C₆ ∧ 0 < C₇ ∧ 0 < C₈ ∧ 0 < C₉ ∧
      ∀ (θ₀ : ParamSpace n₀ n₁) {t : ℝ}, 0 ≤ t →
        ‖testTrainDiffVec (shallowNet Φ x (paramFlow Φ Φ' 𝒳 y θ₀ t))
            (shallowNetVec Φ 𝒳 (paramFlow Φ Φ' 𝒳 y θ₀ t))‖ ^ 2 ≤
          (A₀ / ((n₁ : ℝ) * (n₀ : ℝ))) * ‖innerWeights θ₀‖ ^ 2 * ‖outerWeights θ₀‖ ^ 2 +
            (A₁ * t ^ 2 / ((n₁ : ℝ) * (n₀ : ℝ))) *
              ‖innerWeights θ₀‖ ^ 2 * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2 +
            (A₂ * ‖outerWeights θ₀‖ ^ 2 * t ^ 4 / ((n₁ : ℝ) ^ 2 * (n₀ : ℝ) ^ 2)) *
              ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 4 +
            (A₃ * t ^ 6 / ((n₁ : ℝ) ^ 2 * (n₀ : ℝ) ^ 2)) * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 6 +
            (A₄ * t ^ 2 / ((n₁ : ℝ) ^ 2 * (n₀ : ℝ) ^ 2)) *
              ‖outerWeights θ₀‖ ^ 4 * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2 +
            (A₅ * t ^ 4 * ‖outerWeights θ₀‖ ^ 2 / ((n₁ : ℝ) ^ 2 * (n₀ : ℝ) ^ 2)) *
              ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 4 ∧
        ‖testTrainDiffVec (linearizedNet Φ Φ' x θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t))
            (linearizedNetVec Φ Φ' 𝒳 θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t))‖ ^ 2 ≤
          (B₀ / ((n₁ : ℝ) * (n₀ : ℝ))) * ‖innerWeights θ₀‖ ^ 2 * ‖outerWeights θ₀‖ ^ 2 +
            (B₁ / ((n₁ : ℝ) ^ 2 * (n₀ : ℝ) ^ 2)) *
              ‖innerWeights θ₀‖ ^ 2 * ‖outerWeights θ₀‖ ^ 2 *
              ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 4 * t ^ 4 +
            (B₂ / ((n₁ : ℝ) ^ 2 * (n₀ : ℝ) ^ 3)) *
              ‖innerWeights θ₀‖ ^ 2 * ‖outerWeights θ₀‖ ^ 4 *
              ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2 * t ^ 2 +
            (B₃ / ((n₁ : ℝ) * (n₀ : ℝ) ^ 2)) *
              ‖innerWeights θ₀‖ ^ 2 * ‖outerWeights θ₀‖ ^ 2 *
              ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2 * t ^ 2 +
            (B₄ / ((n₁ : ℝ) ^ 2 * (n₀ : ℝ))) *
              ‖outerWeights θ₀‖ ^ 2 * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 4 * t ^ 4 +
            (B₅ / ((n₁ : ℝ) ^ 2 * (n₀ : ℝ) ^ 2)) *
              ‖outerWeights θ₀‖ ^ 4 * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2 * t ^ 2 +
            (B₆ / ((n₁ : ℝ) * (n₀ : ℝ))) *
              ‖outerWeights θ₀‖ ^ 2 * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2 * t ^ 2 +
            (B₇ / ((n₁ : ℝ) ^ 2 * (n₀ : ℝ))) *
              ‖innerWeights θ₀‖ ^ 2 * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 4 * t ^ 4 +
            (B₈ / ((n₁ : ℝ) ^ 2 * (n₀ : ℝ) ^ 2)) *
              ‖innerWeights θ₀‖ ^ 2 * ‖outerWeights θ₀‖ ^ 2 *
              ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2 * t ^ 2 +
            (B₉ / ((n₁ : ℝ) * (n₀ : ℝ))) *
              ‖innerWeights θ₀‖ ^ 2 * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2 * t ^ 2 ∧
        ‖shallowNetVec Φ 𝒳 (paramFlow Φ Φ' 𝒳 y θ₀ t) -
            linearizedNetVec Φ Φ' 𝒳 θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t)‖ ^ 2 ≤
          (anchoredDatasetJacLip Φ Φ' 𝒳 θ₀) ^ 2 *
            ((C₁ * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 6 * ‖outerWeights θ₀‖ ^ 2 * t ^ 6 /
                ((n₁ : ℝ) ^ 2 * (n₀ : ℝ) ^ 2)) +
              (C₂ * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 8 * t ^ 8 /
                ((n₁ : ℝ) ^ 2 * (n₀ : ℝ) ^ 2)) +
              (C₃ * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 6 * t ^ 6 / ((n₁ : ℝ) * (n₀ : ℝ))) +
              (C₄ * ‖outerWeights θ₀‖ ^ 4 * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 4 * t ^ 4 /
                ((n₁ : ℝ) ^ 2 * (n₀ : ℝ) ^ 2)) +
              (C₅ * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 6 * ‖outerWeights θ₀‖ ^ 2 * t ^ 6 /
                ((n₁ : ℝ) ^ 2 * (n₀ : ℝ) ^ 2)) +
              (C₆ * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 4 * ‖outerWeights θ₀‖ ^ 2 * t ^ 4 /
                ((n₁ : ℝ) * (n₀ : ℝ))) +
              (C₇ * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 4 * ‖outerWeights θ₀‖ ^ 2 * t ^ 4 /
                ((n₁ : ℝ) * (n₀ : ℝ))) +
              (C₈ * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 6 * t ^ 6 / ((n₁ : ℝ) * (n₀ : ℝ))) +
              C₉ * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 4 * t ^ 4) := by
  have hL0 := hΦ.funcLipConst_nonneg; have hM0 := hΦ.funcSupNorm_nonneg
  have hM1 := hΦ.funcSupNorm_deriv_nonneg; have hd0 := datasetMaxDist_nonneg x 𝒳
  refine ⟨4 * (n : ℝ) * (funcLipConst Φ) ^ 2 * (datasetMaxDist x 𝒳) ^ 2 + 1,
    4 * (n : ℝ) ^ 2 * (funcLipConst Φ) ^ 2 * (datasetMaxDist x 𝒳) ^ 2 * (funcSupNorm Φ) ^ 2 + 1,
    2 * (n : ℝ) ^ 2 * (funcLipConst Φ) ^ 2 * (datasetMaxDist x 𝒳) ^ 2 *
      (funcSupNorm Φ) ^ 2 * (funcSupNorm Φ') ^ 2 * ‖datasetMatrix 𝒳‖ ^ 2 + 1,
    2 * (n : ℝ) ^ 3 * (funcLipConst Φ) ^ 2 * (datasetMaxDist x 𝒳) ^ 2 *
      (funcSupNorm Φ) ^ 4 * (funcSupNorm Φ') ^ 2 * ‖datasetMatrix 𝒳‖ ^ 2 + 1,
    8 * (n : ℝ) * (funcLipConst Φ) ^ 2 * (datasetMaxDist x 𝒳) ^ 2 *
      (funcSupNorm Φ') ^ 2 * ‖datasetMatrix 𝒳‖ ^ 2 + 1,
    8 * (n : ℝ) ^ 2 * (funcLipConst Φ) ^ 2 * (datasetMaxDist x 𝒳) ^ 2 *
      (funcSupNorm Φ) ^ 2 * (funcSupNorm Φ') ^ 2 * ‖datasetMatrix 𝒳‖ ^ 2 + 1,
    2 * (n : ℝ) * (funcLipConst Φ) ^ 2 * (datasetMaxDist x 𝒳) ^ 2 + 1, 1,
    4 * (funcLipConst Φ') ^ 2 * (funcSupNorm Φ') ^ 2 * ‖datasetMatrix 𝒳‖ ^ 4 *
      (datasetMaxDist x 𝒳) ^ 2 + 1,
    4 * (n : ℝ) * (funcLipConst Φ') ^ 2 * (funcSupNorm Φ) ^ 2 * ‖datasetMatrix 𝒳‖ ^ 2 *
      (datasetMaxDist x 𝒳) ^ 2 + 1, 1,
    4 * (n : ℝ) * (funcSupNorm Φ') ^ 4 * ‖datasetMatrix 𝒳‖ ^ 2 * (datasetMaxDist x 𝒳) ^ 2 + 1,
    4 * (n : ℝ) ^ 2 * (funcSupNorm Φ') ^ 2 * (funcSupNorm Φ) ^ 2 * (datasetMaxDist x 𝒳) ^ 2 + 1, 1,
    2 * (n : ℝ) * (funcLipConst Φ) ^ 2 * (funcSupNorm Φ') ^ 2 * ‖datasetMatrix 𝒳‖ ^ 2 *
      (datasetMaxDist x 𝒳) ^ 2 + 1,
    2 * (n : ℝ) ^ 2 * (funcLipConst Φ) ^ 2 * (funcSupNorm Φ) ^ 2 * (datasetMaxDist x 𝒳) ^ 2 + 1,
    2 * (n : ℝ) * ‖datasetMatrix 𝒳‖ ^ 4 * (funcSupNorm Φ) ^ 2 * (funcSupNorm Φ') ^ 4 + 1,
    (n : ℝ) ^ 2 * ‖datasetMatrix 𝒳‖ ^ 4 * (funcSupNorm Φ) ^ 4 * (funcSupNorm Φ') ^ 4 / 2 + 1,
    2 * (n : ℝ) ^ 2 * ‖datasetMatrix 𝒳‖ ^ 2 * (funcSupNorm Φ) ^ 4 * (funcSupNorm Φ') ^ 2 + 1,
    18 * ‖datasetMatrix 𝒳‖ ^ 4 * (funcSupNorm Φ') ^ 4 + 1,
    9 * (n : ℝ) * ‖datasetMatrix 𝒳‖ ^ 4 * (funcSupNorm Φ) ^ 2 * (funcSupNorm Φ') ^ 4 / 2 + 1,
    18 * (n : ℝ) * ‖datasetMatrix 𝒳‖ ^ 2 * (funcSupNorm Φ) ^ 2 * (funcSupNorm Φ') ^ 2 + 1,
    9 * (n : ℝ) * ‖datasetMatrix 𝒳‖ ^ 2 * (funcSupNorm Φ) ^ 2 * (funcSupNorm Φ') ^ 2 + 1,
    9 * (n : ℝ) ^ 2 * ‖datasetMatrix 𝒳‖ ^ 2 * (funcSupNorm Φ) ^ 4 * (funcSupNorm Φ') ^ 2 / 4 + 1,
    9 * (n : ℝ) ^ 2 * (funcSupNorm Φ) ^ 4 + 1, ?_⟩
  refine ⟨by positivity, by positivity, by positivity, by positivity, by positivity, by positivity,
    by positivity, by positivity, by positivity, by positivity, by positivity, by positivity,
    by positivity, by positivity, by positivity, by positivity, by positivity, by positivity,
    by positivity, by positivity, by positivity, by positivity, by positivity, by positivity,
    by positivity, fun θ₀ {t} ht ↦ ⟨?_, ?_, ?_⟩⟩
  · refine (poly_norm_testTrainDiff_paramFlow_sq_le hΦ x 𝒳 y θ₀ ht).trans (le_of_sub_nonneg ?_)
    rw [show _ - _ =
        (1 / ((n₁ : ℝ) * (n₀ : ℝ))) * ‖innerWeights θ₀‖ ^ 2 * ‖outerWeights θ₀‖ ^ 2 +
        (t ^ 2 / ((n₁ : ℝ) * (n₀ : ℝ))) * ‖innerWeights θ₀‖ ^ 2 * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2 +
        (‖outerWeights θ₀‖ ^ 2 * t ^ 4 / ((n₁ : ℝ) ^ 2 * (n₀ : ℝ) ^ 2)) *
          ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 4 +
        (t ^ 6 / ((n₁ : ℝ) ^ 2 * (n₀ : ℝ) ^ 2)) * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 6 +
        (t ^ 2 / ((n₁ : ℝ) ^ 2 * (n₀ : ℝ) ^ 2)) * ‖outerWeights θ₀‖ ^ 4 *
          ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2 +
        (t ^ 4 * ‖outerWeights θ₀‖ ^ 2 / ((n₁ : ℝ) ^ 2 * (n₀ : ℝ) ^ 2)) *
          ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 4 by simp only [div_eq_mul_inv]; ring]
    positivity
  · refine (poly_norm_testTrainDiff_linParamFlow_sq_le hΦ x 𝒳 y θ₀ ht).trans (le_of_sub_nonneg ?_)
    rw [show _ - _ =
        (1 / ((n₁ : ℝ) * (n₀ : ℝ))) * ‖innerWeights θ₀‖ ^ 2 * ‖outerWeights θ₀‖ ^ 2 +
        (1 / ((n₁ : ℝ) ^ 2 * (n₀ : ℝ) ^ 2)) * ‖innerWeights θ₀‖ ^ 2 * ‖outerWeights θ₀‖ ^ 2 *
          ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 4 * t ^ 4 +
        (1 / ((n₁ : ℝ) ^ 2 * (n₀ : ℝ) ^ 3)) * ‖innerWeights θ₀‖ ^ 2 * ‖outerWeights θ₀‖ ^ 4 *
          ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2 * t ^ 2 +
        (1 / ((n₁ : ℝ) * (n₀ : ℝ) ^ 2)) * ‖innerWeights θ₀‖ ^ 2 * ‖outerWeights θ₀‖ ^ 2 *
          ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2 * t ^ 2 +
        (1 / ((n₁ : ℝ) ^ 2 * (n₀ : ℝ))) * ‖outerWeights θ₀‖ ^ 2 *
          ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 4 * t ^ 4 +
        (1 / ((n₁ : ℝ) ^ 2 * (n₀ : ℝ) ^ 2)) * ‖outerWeights θ₀‖ ^ 4 *
          ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2 * t ^ 2 +
        (1 / ((n₁ : ℝ) * (n₀ : ℝ))) * ‖outerWeights θ₀‖ ^ 2 *
          ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2 * t ^ 2 +
        (1 / ((n₁ : ℝ) ^ 2 * (n₀ : ℝ))) * ‖innerWeights θ₀‖ ^ 2 *
          ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 4 * t ^ 4 +
        (1 / ((n₁ : ℝ) ^ 2 * (n₀ : ℝ) ^ 2)) * ‖innerWeights θ₀‖ ^ 2 * ‖outerWeights θ₀‖ ^ 2 *
          ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2 * t ^ 2 +
        (1 / ((n₁ : ℝ) * (n₀ : ℝ))) * ‖innerWeights θ₀‖ ^ 2 *
          ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2 * t ^ 2 by simp only [div_eq_mul_inv]; ring]
    positivity
  · refine (poly_norm_paramFlow_sub_linParamFlow_vec_sq_le hΦ 𝒳 y θ₀ ht).trans ?_
    refine mul_le_mul_of_nonneg_left (le_of_sub_nonneg ?_) (sq_nonneg _)
    rw [show _ - _ =
        (‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 6 * ‖outerWeights θ₀‖ ^ 2 * t ^ 6 /
          ((n₁ : ℝ) ^ 2 * (n₀ : ℝ) ^ 2)) +
        (‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 8 * t ^ 8 / ((n₁ : ℝ) ^ 2 * (n₀ : ℝ) ^ 2)) +
        (‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 6 * t ^ 6 / ((n₁ : ℝ) * (n₀ : ℝ))) +
        (‖outerWeights θ₀‖ ^ 4 * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 4 * t ^ 4 /
          ((n₁ : ℝ) ^ 2 * (n₀ : ℝ) ^ 2)) +
        (‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 6 * ‖outerWeights θ₀‖ ^ 2 * t ^ 6 /
          ((n₁ : ℝ) ^ 2 * (n₀ : ℝ) ^ 2)) +
        (‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 4 * ‖outerWeights θ₀‖ ^ 2 * t ^ 4 /
          ((n₁ : ℝ) * (n₀ : ℝ))) +
        (‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 4 * ‖outerWeights θ₀‖ ^ 2 * t ^ 4 /
          ((n₁ : ℝ) * (n₀ : ℝ))) +
        (‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 6 * t ^ 6 / ((n₁ : ℝ) * (n₀ : ℝ))) +
        ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 4 * t ^ 4 by simp only [div_eq_mul_inv]; ring]
    positivity

/-- Outer-weight-only pointwise bound on the squared test-output discrepancy
`|shallowNet Φ x (paramFlow ... t) - linearizedNet Φ Φ' x θ₀ (linParamFlow ... t)| ^ 2`,
independent of `innerWeights θ₀` and suited for integration over bad-event slices where only
`outerWeights θ₀` is controlled. -/
theorem badEvent_abs_shallowNet_sub_linearizedNet_sq_le {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') (x : EuclideanSpace ℝ (Fin n₀))
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n))
    (θ₀ : ParamSpace n₀ n₁) {t : ℝ} (ht : 0 ≤ t) :
    |shallowNet Φ x (paramFlow Φ Φ' 𝒳 y θ₀ t) -
        linearizedNet Φ Φ' x θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t)| ^ 2 ≤
      8 * (funcSupNorm Φ) ^ 2 * ‖outerWeights θ₀‖ ^ 2 +
        (4 * (n : ℝ) * (funcSupNorm Φ) ^ 4 +
          4 * ((‖x‖ * funcSupNorm Φ' * ‖outerWeights θ₀‖ /
              Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)) + funcSupNorm Φ) *
            (‖datasetMatrix 𝒳‖ * funcSupNorm Φ' * ‖outerWeights θ₀‖ /
              Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)) + Real.sqrt (n : ℝ) * funcSupNorm Φ)) ^ 2) *
          ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2 * t ^ 2 := by
  set yt := shallowNet Φ x (paramFlow Φ Φ' 𝒳 y θ₀ t)
  set ylint := linearizedNet Φ Φ' x θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t)
  set s₀ := ‖shallowNetVec Φ 𝒳 θ₀ - y‖
  set Gx := ‖x‖ * funcSupNorm Φ' * ‖outerWeights θ₀‖ / Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)) +
    funcSupNorm Φ
  set GX := ‖datasetMatrix 𝒳‖ * funcSupNorm Φ' * ‖outerWeights θ₀‖ /
    Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)) + Real.sqrt (n : ℝ) * funcSupNorm Φ
  have hM0 := hΦ.funcSupNorm_nonneg; have hM1 := hΦ.funcSupNorm_deriv_nonneg
  have hyt : |yt| ≤ funcSupNorm Φ * ‖outerWeights θ₀‖ +
      Real.sqrt (n : ℝ) * (funcSupNorm Φ) ^ 2 * s₀ * t :=
    (abs_shallowNet_le_funcSupNorm_mul_outerWeights hΦ x _).trans
      ((mul_le_mul_of_nonneg_left (norm_outerWeights_paramFlow_le_time hΦ 𝒳 y θ₀ ht) hM0).trans_eq
        (by ring))
  have hkvec : ‖empiricalNTKTestVec Φ Φ' x 𝒳 θ₀‖ ≤ Gx * GX := by
    refine le_of_sq_le_sq (by positivity) ?_
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ i : Fin n, ((empiricalNTKTestVec Φ Φ' x 𝒳 θ₀).ofLp i) ^ 2
        ≤ ∑ i : Fin n, ‖shallowNetGrad Φ Φ' x θ₀‖ ^ 2 * ‖shallowNetGrad Φ Φ' (𝒳 i) θ₀‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ by
            rw [empiricalNTKTestVec_ofLp_apply, empiricalNTK_def, ← mul_pow]
            exact abs_sq_le_of_abs_le (by positivity) (abs_real_inner_le_norm _ _)
      _ = ‖shallowNetGrad Φ Φ' x θ₀‖ ^ 2 * ‖datasetJacobianMatrix Φ Φ' 𝒳 θ₀‖ ^ 2 := by
          rw [← Finset.mul_sum, norm_datasetJacobianMatrix_sq]
      _ ≤ Gx ^ 2 * GX ^ 2 :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_shallowNetGrad_le hΦ x θ₀) 2)
            (pow_le_pow_left₀ (norm_nonneg _) (norm_datasetJacobianMatrix_le hΦ 𝒳 θ₀) 2)
            (sq_nonneg _) (sq_nonneg _)
      _ = (Gx * GX) ^ 2 := by ring
  have hylint : |ylint| ≤ funcSupNorm Φ * ‖outerWeights θ₀‖ + Gx * GX * s₀ * t := by
    rw [show ylint = shallowNet Φ x θ₀ -
        ⟪empiricalNTKTestVec Φ Φ' x 𝒳 θ₀,
          Matrix.toEuclideanLin (matrixIt t (empiricalNTKMatrix Φ Φ' 𝒳 θ₀))
            (shallowNetVec Φ 𝒳 θ₀ - y)⟫ from linearizedNet_linParamFlow Φ Φ' x 𝒳 y θ₀ t]
    have h1 := abs_shallowNet_le_funcSupNorm_mul_outerWeights hΦ x θ₀
    have h2 : |⟪empiricalNTKTestVec Φ Φ' x 𝒳 θ₀,
          Matrix.toEuclideanLin (matrixIt t (empiricalNTKMatrix Φ Φ' 𝒳 θ₀))
            (shallowNetVec Φ 𝒳 θ₀ - y)⟫| ≤ Gx * GX * s₀ * t :=
      (abs_real_inner_le_norm _ _).trans ((mul_le_mul hkvec
        (norm_matrixIt_toEuclideanLin_le_time (posSemidef_empiricalNTKMatrix Φ Φ' 𝒳 θ₀) ht
          (shallowNetVec Φ 𝒳 θ₀ - y)) (norm_nonneg _) (by positivity)).trans_eq (by ring))
    linarith [abs_sub (shallowNet Φ x θ₀)
      ⟪empiricalNTKTestVec Φ Φ' x 𝒳 θ₀,
        Matrix.toEuclideanLin (matrixIt t (empiricalNTKMatrix Φ Φ' 𝒳 θ₀))
          (shallowNetVec Φ 𝒳 θ₀ - y)⟫]
  have hdiff_sq : |yt - ylint| ^ 2 ≤ 2 * |yt| ^ 2 + 2 * |ylint| ^ 2 :=
    (pow_le_pow_left₀ (abs_nonneg _) (abs_sub yt ylint) 2).trans
      (sq_add_le_two_mul_sq |yt| |ylint|)
  have hyt2 : |yt| ^ 2 ≤ 2 * (funcSupNorm Φ) ^ 2 * ‖outerWeights θ₀‖ ^ 2 +
      2 * (n : ℝ) * (funcSupNorm Φ) ^ 4 * s₀ ^ 2 * t ^ 2 := by
    rw [sq_abs]
    have h1 := (abs_sq_le_of_abs_le (by positivity) hyt).trans (sq_add_le_two_mul_sq _ _)
    have hq2 : (Real.sqrt (n : ℝ) * (funcSupNorm Φ) ^ 2 * s₀ * t) ^ 2 =
        (n : ℝ) * (funcSupNorm Φ) ^ 4 * s₀ ^ 2 * t ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
    linarith
  have hylint2 : |ylint| ^ 2 ≤ 2 * (funcSupNorm Φ) ^ 2 * ‖outerWeights θ₀‖ ^ 2 +
      2 * (Gx * GX) ^ 2 * s₀ ^ 2 * t ^ 2 := by
    rw [sq_abs]
    have h1 := (abs_sq_le_of_abs_le (by positivity) hylint).trans (sq_add_le_two_mul_sq _ _)
    linarith [show (Gx * GX * s₀ * t) ^ 2 = (Gx * GX) ^ 2 * s₀ ^ 2 * t ^ 2 by ring]
  linarith

/-- Pointwise bad-event bound `|yt - ylint| ^ 2 ≤ C(‖outerWeights θ₀‖, s₀) * (1 + t ^ 8)`
for `0 ≤ t`. -/
theorem badEvent_abs_shallowNet_sub_linearizedNet_sq_le_one_add_pow_eight {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') (x : EuclideanSpace ℝ (Fin n₀))
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n))
    (θ₀ : ParamSpace n₀ n₁) {t : ℝ} (ht : 0 ≤ t) :
    |shallowNet Φ x (paramFlow Φ Φ' 𝒳 y θ₀ t) -
        linearizedNet Φ Φ' x θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t)| ^ 2 ≤
      (8 * (funcSupNorm Φ) ^ 2 * ‖outerWeights θ₀‖ ^ 2 +
        (4 * (n : ℝ) * (funcSupNorm Φ) ^ 4 +
          4 * ((‖x‖ * funcSupNorm Φ' * ‖outerWeights θ₀‖ /
              Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)) + funcSupNorm Φ) *
            (‖datasetMatrix 𝒳‖ * funcSupNorm Φ' * ‖outerWeights θ₀‖ /
              Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)) + Real.sqrt (n : ℝ) * funcSupNorm Φ)) ^ 2) *
          ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2) * (1 + t ^ 8) := by
  have ht2 : t ^ 2 ≤ 1 + t ^ 8 := by
    rcases le_total t 1 with ht1 | ht1
    · have : t ^ 2 ≤ 1 := by nlinarith [sq_nonneg t]
      linarith [pow_nonneg ht 8]
    · have ht4 : t ^ 2 ≤ t ^ 4 := by nlinarith [sq_nonneg t, sq_nonneg (t - 1)]
      have ht8 : t ^ 4 ≤ t ^ 8 := by nlinarith [sq_nonneg (t ^ 2)]
      linarith
  have h1 : (1 : ℝ) ≤ 1 + t ^ 8 := by linarith [pow_nonneg ht 8]
  set A := 8 * (funcSupNorm Φ) ^ 2 * ‖outerWeights θ₀‖ ^ 2
  set B := (4 * (n : ℝ) * (funcSupNorm Φ) ^ 4 +
    4 * ((‖x‖ * funcSupNorm Φ' * ‖outerWeights θ₀‖ /
        Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)) + funcSupNorm Φ) *
      (‖datasetMatrix 𝒳‖ * funcSupNorm Φ' * ‖outerWeights θ₀‖ /
        Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)) + Real.sqrt (n : ℝ) * funcSupNorm Φ)) ^ 2) *
    ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  refine (badEvent_abs_shallowNet_sub_linearizedNet_sq_le hΦ x 𝒳 y θ₀ ht).trans ?_
  nlinarith

end PolynomialTimeBounds

end Papers.arxiv_2509_24544
