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

public import Papers.arxiv_2509_24544.InitMoments
public import Papers.arxiv_2509_24544.KernelMoments
public import Papers.arxiv_2509_24544.PolynomialBounds
public import Papers.arxiv_2509_24544.QuenchedLinearization
public import Papers.arxiv_2509_24544.WassersteinProps

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic

/-!
# Trigonometric Limiting NTK Witnesses and Genuine-Carrier Errata Counterexamples

Concrete smooth bounded-Lipschitz trigonometric activations (`Real.cos`, `Real.sin`), positive
definiteness of the limiting analytical neural tangent kernel on singleton and two-point datasets,
and genuine-carrier counterexamples documenting statement discrepancies in `arXiv:2509.24544v1`
under standard Lean axioms (companion initialization and polynomial-bound counterexamples are in
`Papers.arxiv_2509_24544.AppendixCounterexamples`).

## Main declarations

- **Trigonometric activations & positive-definite limiting NTK**:
  `isBoundedLipActivation_cos`, `isBoundedLipActivation_sin`,
  `symmLamMin_limitingNTKMatrix_sin_singleton`, `symmLamMin_limitingNTKMatrix_cos_singleton`,
  `symmLamMin_limitingNTKMatrix_cos_zero_singleton`,
  `symmLamMin_limitingNTKMatrix_cos_two_points_pos`.
- **Genuine-carrier errata counterexamples**:
  `jacobian_norm_erratum_counterexample`,
  `gronwall_outer_missing_sqrt_n_counterexample`,
  `gronwall_inner_signed_coord_counterexample`,
  `literal_overparam_goodEvent_counterexample`,
  `prop_main_linear_train_counterexample`,
  `prop_main_linear_test_counterexample`.

## Source correspondence & errata

- `versione_finale.tex` (`arXiv:2509.24544v1`):
  - Assumptions 2 and 3:
    `isBoundedLipActivation_cos`, `isBoundedLipActivation_sin`,
    `symmLamMin_limitingNTKMatrix_sin_singleton`, `symmLamMin_limitingNTKMatrix_cos_singleton`,
    `symmLamMin_limitingNTKMatrix_cos_zero_singleton`,
    `symmLamMin_limitingNTKMatrix_cos_two_points_pos`.
  - Lemma B.15 (`\label{lem:jacobian}`, line 1648): `jacobian_norm_erratum_counterexample` shows
    that dividing `‖Φ‖_∞` by `√n₁` yields an impossible bound at the test input `x = 0` (`n₁ = 4`).
  - Lemma B.12 (`\label{lem:gronwallbeta}`, lines 1594–1600):
    `gronwall_outer_missing_sqrt_n_counterexample` and
    `gronwall_inner_signed_coord_counterexample` witness the missing `√n` factor across `n = 2`
    distinct training inputs `𝒳 = ![0, ![1]]` and the signed outer-weight coordinate
    `(θ₀^{(1)})_v < 0`.
  - Assumption 4 (`\label{ass:r}`, lines 640–647) and Proposition 3.6 (`\label{quasi_main}`,
    lines 1737, 1752–1763):
    `literal_overparam_goodEvent_counterexample` shows that literal Assumption 4 together with
    membership in `S` does not imply `IsQuenchedLinearizationRegime` because `‖f₀(𝒳)‖` can reach
    `√n₁` when `innerWeights θ₀ = 0`.
  - Proposition 3.7 (`\label{prop:main_linear}`, lines 762–763):
    `prop_main_linear_train_counterexample` and `prop_main_linear_test_counterexample` show that
    at fixed width `n₁ = 1`, random fluctuations of the initial empirical NTK `k₀(θ₀)` around `0`
    prevent exponential `e^{-λ_min^∞ t}` training decay and uniform-in-`t` test boundedness of
    the squared `2`-Wasserstein distance.
-/

public section

open Filter MeasureTheory ProbabilityTheory Matrix Set Topology WithLp
open scoped ENNReal Matrix.Norms.Frobenius NNReal RealInnerProductSpace

namespace Papers.arxiv_2509_24544

/-! ### 1. Trigonometric Activations and Positive-Definite Limiting NTK -/

section TrigActivations

private lemma frobenius_norm_sq_eq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, (A i j) ^ 2 := by
  have hnn : ‖A‖₊ ^ 2 = ∑ i : m, ∑ j : n, ‖A i j‖₊ ^ 2 := by
    rw [Matrix.frobenius_nnNorm_def, ← NNReal.sqrt_eq_rpow, NNReal.sq_sqrt]
    simp_rw [NNReal.rpow_two]
  simpa only [NNReal.coe_pow, coe_nnNorm, NNReal.coe_sum, Real.norm_eq_abs, sq_abs] using
    congrArg ((↑) : ℝ≥0 → ℝ) hnn

private lemma lipschitzWith_neg_sin : LipschitzWith 1 (-Real.sin) := by
  intro x y
  simpa [Pi.neg_apply, edist_neg_neg] using Real.lipschitzWith_sin x y

/-- Cosine activation `(Real.cos, -Real.sin)` satisfies `IsBoundedLipActivation`. -/
theorem isBoundedLipActivation_cos : IsBoundedLipActivation Real.cos (-Real.sin) where
  hasDerivAt z := by simpa [Pi.neg_apply] using Real.hasDerivAt_cos z
  bddAbove_abs := ⟨1, by rintro _ ⟨z, rfl⟩; exact Real.abs_cos_le_one z⟩
  bddAbove_deriv_abs := ⟨1, by rintro _ ⟨z, rfl⟩; simpa using Real.abs_sin_le_one z⟩
  exists_lipschitz := ⟨1, Real.lipschitzWith_cos⟩
  exists_deriv_lipschitz := ⟨1, lipschitzWith_neg_sin⟩

/-- Sine activation `(Real.sin, Real.cos)` satisfies `IsBoundedLipActivation`. -/
theorem isBoundedLipActivation_sin : IsBoundedLipActivation Real.sin Real.cos where
  hasDerivAt := Real.hasDerivAt_sin
  bddAbove_abs := ⟨1, by rintro _ ⟨z, rfl⟩; exact Real.abs_sin_le_one z⟩
  bddAbove_deriv_abs := ⟨1, by rintro _ ⟨z, rfl⟩; exact Real.abs_cos_le_one z⟩
  exists_lipschitz := ⟨1, Real.lipschitzWith_sin⟩
  exists_deriv_lipschitz := ⟨1, Real.lipschitzWith_cos⟩

private lemma funcSupNorm_cos : funcSupNorm Real.cos = 1 := by
  rw [funcSupNorm_def]
  refine le_antisymm (csSup_le ⟨|Real.cos 0|, ⟨0, rfl⟩⟩ ?_) ?_
  · rintro _ ⟨z, rfl⟩; exact Real.abs_cos_le_one z
  · exact le_csSup isBoundedLipActivation_cos.bddAbove_abs ⟨0, by simp⟩

private lemma funcSupNorm_sin : funcSupNorm Real.sin = 1 := by
  rw [funcSupNorm_def]
  refine le_antisymm (csSup_le ⟨|Real.sin 0|, ⟨0, rfl⟩⟩ ?_) ?_
  · rintro _ ⟨z, rfl⟩; exact Real.abs_sin_le_one z
  · exact le_csSup isBoundedLipActivation_sin.bddAbove_abs ⟨Real.pi / 2, by simp⟩

private lemma funcSupNorm_neg_sin : funcSupNorm (-Real.sin) = 1 := by
  rw [funcSupNorm_def]
  have hset : (Set.range fun z : ℝ ↦ |(-Real.sin) z|) = Set.range fun z : ℝ ↦ |Real.sin z| := by
    ext y; simp [Pi.neg_apply]
  rw [hset, ← funcSupNorm_def, funcSupNorm_sin]

private lemma funcLipConst_cos_le_one : funcLipConst Real.cos ≤ 1 := by
  rw [funcLipConst_def]
  exact csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨zero_le_one, 1, NNReal.coe_one, Real.lipschitzWith_cos⟩

private lemma funcLipConst_neg_sin_le_one : funcLipConst (-Real.sin) ≤ 1 := by
  rw [funcLipConst_def]
  exact csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨zero_le_one, 1, NNReal.coe_one, lipschitzWith_neg_sin⟩

private lemma symmLamMin_fin_one {M : Matrix (Fin 1) (Fin 1) ℝ} (hM : M.IsSymm) :
    symmLamMin M = M 0 0 := by
  have heq : symmLamMin M = symmLamMax M := by
    rw [symmLamMin_of_isSymm hM le_rfl, symmLamMax_of_isSymm hM le_rfl]
    congr 1
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hnorm : ‖e₀‖ ^ 2 = 1 := by simp [e₀]
  have hinner : ⟪e₀, Matrix.toEuclideanLin M e₀⟫ = M 0 0 := by
    simp [e₀, EuclideanSpace.inner_single_left, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have h1 := symmLamMin_mul_norm_sq_le_inner hM e₀
  have h2 := inner_le_symmLamMax_mul_norm_sq hM e₀
  rw [hnorm, mul_one, hinner] at h1 h2
  linarith

private lemma matrixIt_fin_one (t : ℝ) {M : Matrix (Fin 1) (Fin 1) ℝ} (hM : M.IsSymm) :
    matrixIt t M 0 0 = scalarIt t (M 0 0) := by
  rw [matrixIt_apply_eq_integral t hM 0 0, scalarIt_eq_integral]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have hexp : ((-s) • M) = Matrix.diagonal fun _ : Fin 1 ↦ -M 0 0 * s := by
    ext i j; fin_cases i; fin_cases j; simp [mul_comm]
  rw [hexp, Matrix.exp_diagonal]
  simp [Real.exp_eq_exp_ℝ]

private lemma preactKernel_unit_fin_one :
    preactKernel (WithLp.toLp 2 ![(1 : ℝ)] : EuclideanSpace ℝ (Fin 1))
      (WithLp.toLp 2 ![(1 : ℝ)]) = 1 := by
  rw [preactKernel_def]
  simp [EuclideanSpace.real_norm_sq_eq]

private lemma limitingNTK_sin_unit :
    limitingNTK Real.sin Real.cos
      (WithLp.toLp 2 ![(1 : ℝ)] : EuclideanSpace ℝ (Fin 1))
      (WithLp.toLp 2 ![(1 : ℝ)]) = 1 := by
  set x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(1 : ℝ)]
  rw [limitingNTK_eq_integral_stdGaussian isBoundedLipActivation_sin.measurable
      isBoundedLipActivation_sin.measurable_deriv x₁ x₁,
    preactKernel_unit_fin_one, one_mul]
  simp only [Nat.cast_one]
  let μ := stdGaussian (EuclideanSpace ℝ (Fin 1))
  have hint1 : Integrable (fun ξ : EuclideanSpace ℝ (Fin 1) ↦
      Real.sin ((Real.sqrt 1)⁻¹ * ⟪x₁, ξ⟫) * Real.sin ((Real.sqrt 1)⁻¹ * ⟪x₁, ξ⟫)) μ :=
    Integrable.of_bound (by fun_prop) 1 (.of_forall fun ξ ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have hint2 : Integrable (fun ξ : EuclideanSpace ℝ (Fin 1) ↦
      Real.cos ((Real.sqrt 1)⁻¹ * ⟪x₁, ξ⟫) * Real.cos ((Real.sqrt 1)⁻¹ * ⟪x₁, ξ⟫)) μ :=
    Integrable.of_bound (by fun_prop) 1 (.of_forall fun ξ ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
  change (∫ ξ, Real.sin ((Real.sqrt 1)⁻¹ * ⟪x₁, ξ⟫) * Real.sin ((Real.sqrt 1)⁻¹ * ⟪x₁, ξ⟫) ∂μ) +
      (∫ ξ, Real.cos ((Real.sqrt 1)⁻¹ * ⟪x₁, ξ⟫) * Real.cos ((Real.sqrt 1)⁻¹ * ⟪x₁, ξ⟫) ∂μ) = 1
  rw [← integral_add hint1 hint2,
    show (∫ ξ, (Real.sin ((Real.sqrt 1)⁻¹ * ⟪x₁, ξ⟫) * Real.sin ((Real.sqrt 1)⁻¹ * ⟪x₁, ξ⟫) +
        Real.cos ((Real.sqrt 1)⁻¹ * ⟪x₁, ξ⟫) * Real.cos ((Real.sqrt 1)⁻¹ * ⟪x₁, ξ⟫)) ∂μ) =
      ∫ _ξ, (1 : ℝ) ∂μ from
      integral_congr_ae (.of_forall fun ξ ↦ by
        dsimp only; rw [← sq, ← sq]; exact Real.sin_sq_add_cos_sq _)]
  simp [μ]

private lemma limitingNTK_cos_unit :
    limitingNTK Real.cos (-Real.sin)
      (WithLp.toLp 2 ![(1 : ℝ)] : EuclideanSpace ℝ (Fin 1))
      (WithLp.toLp 2 ![(1 : ℝ)]) = 1 := by
  set x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(1 : ℝ)]
  rw [limitingNTK_eq_integral_stdGaussian isBoundedLipActivation_cos.measurable
      isBoundedLipActivation_cos.measurable_deriv x₁ x₁,
    preactKernel_unit_fin_one, one_mul]
  simp only [Nat.cast_one]
  let μ := stdGaussian (EuclideanSpace ℝ (Fin 1))
  have hint1 : Integrable (fun ξ : EuclideanSpace ℝ (Fin 1) ↦
      Real.cos ((Real.sqrt 1)⁻¹ * ⟪x₁, ξ⟫) * Real.cos ((Real.sqrt 1)⁻¹ * ⟪x₁, ξ⟫)) μ :=
    Integrable.of_bound (by fun_prop) 1 (.of_forall fun ξ ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have hint2 : Integrable (fun ξ : EuclideanSpace ℝ (Fin 1) ↦
      (-Real.sin) ((Real.sqrt 1)⁻¹ * ⟪x₁, ξ⟫) * (-Real.sin) ((Real.sqrt 1)⁻¹ * ⟪x₁, ξ⟫)) μ :=
    Integrable.of_bound (by fun_prop) 1 (.of_forall fun ξ ↦ by
      simp only [Pi.neg_apply, neg_mul_neg, Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
  change (∫ ξ, Real.cos ((Real.sqrt 1)⁻¹ * ⟪x₁, ξ⟫) * Real.cos ((Real.sqrt 1)⁻¹ * ⟪x₁, ξ⟫) ∂μ) +
      (∫ ξ, (-Real.sin) ((Real.sqrt 1)⁻¹ * ⟪x₁, ξ⟫) *
        (-Real.sin) ((Real.sqrt 1)⁻¹ * ⟪x₁, ξ⟫) ∂μ) = 1
  rw [← integral_add hint1 hint2,
    show (∫ ξ, (Real.cos ((Real.sqrt 1)⁻¹ * ⟪x₁, ξ⟫) * Real.cos ((Real.sqrt 1)⁻¹ * ⟪x₁, ξ⟫) +
        (-Real.sin) ((Real.sqrt 1)⁻¹ * ⟪x₁, ξ⟫) *
          (-Real.sin) ((Real.sqrt 1)⁻¹ * ⟪x₁, ξ⟫)) ∂μ) = ∫ _ξ, (1 : ℝ) ∂μ from
      integral_congr_ae (.of_forall fun ξ ↦ by
        simp only [Pi.neg_apply, neg_mul_neg]; rw [← sq, ← sq]; exact Real.cos_sq_add_sin_sq _)]
  simp [μ]

/-- On the singleton dataset `𝒳₁ = ![1]` in dimension `n₀ = 1`, the limiting NTK matrix of
`(Real.sin, Real.cos)` has smallest eigenvalue `1`. -/
theorem symmLamMin_limitingNTKMatrix_sin_singleton :
    symmLamMin (limitingNTKMatrix Real.sin Real.cos
      (fun _ : Fin 1 ↦ (WithLp.toLp 2 ![(1 : ℝ)] : EuclideanSpace ℝ (Fin 1)))) = 1 := by
  rw [symmLamMin_fin_one (isSymm_limitingNTKMatrix _ _ _), limitingNTKMatrix_apply]
  exact limitingNTK_sin_unit

/-- On the singleton dataset `𝒳₁ = ![1]` in dimension `n₀ = 1`, the limiting NTK matrix of
`(Real.cos, -Real.sin)` has smallest eigenvalue `1`. -/
theorem symmLamMin_limitingNTKMatrix_cos_singleton :
    symmLamMin (limitingNTKMatrix Real.cos (-Real.sin)
      (fun _ : Fin 1 ↦ (WithLp.toLp 2 ![(1 : ℝ)] : EuclideanSpace ℝ (Fin 1)))) = 1 := by
  rw [symmLamMin_fin_one (isSymm_limitingNTKMatrix _ _ _), limitingNTKMatrix_apply]
  exact limitingNTK_cos_unit

private lemma limitingNTK_cos_zero_zero :
    limitingNTK Real.cos (-Real.sin)
      (0 : EuclideanSpace ℝ (Fin 1)) (0 : EuclideanSpace ℝ (Fin 1)) = 1 := by
  rw [limitingNTK_eq_integral_stdGaussian isBoundedLipActivation_cos.measurable
      isBoundedLipActivation_cos.measurable_deriv 0 0]
  simp [preactKernel_def]

/-- On the singleton dataset `𝒳₀ = ![0]` in dimension `n₀ = 1`, the limiting NTK matrix of
`(Real.cos, -Real.sin)` has smallest eigenvalue `1`. -/
theorem symmLamMin_limitingNTKMatrix_cos_zero_singleton :
    symmLamMin (limitingNTKMatrix Real.cos (-Real.sin)
      (fun _ : Fin 1 ↦ (0 : EuclideanSpace ℝ (Fin 1)))) = 1 := by
  rw [symmLamMin_fin_one (isSymm_limitingNTKMatrix _ _ _), limitingNTKMatrix_apply]
  exact limitingNTK_cos_zero_zero

private lemma limitingNTK_cos_zero_unit :
    limitingNTK Real.cos (-Real.sin)
      (0 : EuclideanSpace ℝ (Fin 1)) (WithLp.toLp 2 ![(1 : ℝ)]) = Real.exp (-1 / 2) := by
  set x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(1 : ℝ)]
  rw [limitingNTK_eq_integral_stdGaussian isBoundedLipActivation_cos.measurable
      isBoundedLipActivation_cos.measurable_deriv 0 x₁]
  have hp0 : preactKernel (0 : EuclideanSpace ℝ (Fin 1)) x₁ = 0 := by simp [preactKernel_def]
  rw [hp0, zero_mul, add_zero]
  simp only [Nat.cast_one]
  let μ := stdGaussian (EuclideanSpace ℝ (Fin 1))
  have hrew : (∫ ξ, Real.cos ((Real.sqrt 1)⁻¹ * ⟪(0 : EuclideanSpace ℝ (Fin 1)), ξ⟫) *
        Real.cos ((Real.sqrt 1)⁻¹ * ⟪x₁, ξ⟫) ∂μ) =
      ∫ ξ, (Complex.exp ((⟪ξ, x₁⟫ : ℂ) * Complex.I)).re ∂μ := by
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    simp only [inner_zero_left, mul_zero, Real.cos_zero, one_mul, Real.sqrt_one,
      inv_one, real_inner_comm x₁ ξ, Complex.exp_ofReal_mul_I_re]
  have hint_cexp : Integrable (fun ξ : EuclideanSpace ℝ (Fin 1) ↦
      Complex.exp ((⟪ξ, x₁⟫ : ℂ) * Complex.I)) μ :=
    Integrable.of_bound (by fun_prop) 1 (.of_forall fun ξ ↦ by
      rw [mul_comm, Complex.norm_exp_I_mul_ofReal])
  have hcf := congrArg Complex.re (charFun_stdGaussian (E := EuclideanSpace ℝ (Fin 1)) x₁)
  rw [charFun_apply, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_cexp] at hcf
  simp only [Complex.reCLM_apply] at hcf
  have hx₁_sq : ‖x₁‖ ^ 2 = 1 := by simp [x₁, EuclideanSpace.real_norm_sq_eq]
  change (∫ ξ, Real.cos ((Real.sqrt 1)⁻¹ * ⟪(0 : EuclideanSpace ℝ (Fin 1)), ξ⟫) *
      Real.cos ((Real.sqrt 1)⁻¹ * ⟪x₁, ξ⟫) ∂μ) = Real.exp (-1 / 2)
  rw [hrew, hcf, ← Complex.ofReal_pow, hx₁_sq,
    show (-(1 : ℝ) : ℂ) / 2 = ((-1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.exp_ofReal_re]

/-- On the non-degenerate two-point dataset `𝒳₂ = ![0, ![1]]` in dimension `n₀ = 1`, the limiting
NTK matrix of `(Real.cos, -Real.sin)` is positive definite with `0 < symmLamMin`. -/
theorem symmLamMin_limitingNTKMatrix_cos_two_points_pos :
    0 < symmLamMin (limitingNTKMatrix Real.cos (-Real.sin)
      ![(0 : EuclideanSpace ℝ (Fin 1)), WithLp.toLp 2 ![(1 : ℝ)]]) := by
  set x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(1 : ℝ)]
  set 𝒳₂ : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![0, x₁]
  have hsymm : (limitingNTKMatrix Real.cos (-Real.sin) 𝒳₂).IsSymm :=
    isSymm_limitingNTKMatrix _ _ 𝒳₂
  rw [← posDef_iff_symmLamMin_pos hsymm (by omega)]
  have hK00 : limitingNTKMatrix Real.cos (-Real.sin) 𝒳₂ 0 0 = 1 := by
    rw [limitingNTKMatrix_apply]; exact limitingNTK_cos_zero_zero
  have hK11 : limitingNTKMatrix Real.cos (-Real.sin) 𝒳₂ 1 1 = 1 := by
    rw [limitingNTKMatrix_apply]; exact limitingNTK_cos_unit
  have hK01 : limitingNTKMatrix Real.cos (-Real.sin) 𝒳₂ 0 1 = Real.exp (-1 / 2) := by
    rw [limitingNTKMatrix_apply]; exact limitingNTK_cos_zero_unit
  have hK10 : limitingNTKMatrix Real.cos (-Real.sin) 𝒳₂ 1 0 = Real.exp (-1 / 2) := by
    rw [limitingNTKMatrix_apply, limitingNTK_comm]; exact limitingNTK_cos_zero_unit
  have he_lt : Real.exp (-1 / 2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have he_pos : 0 < Real.exp (-1 / 2) := Real.exp_pos _
  have he_sq_lt : Real.exp (-1 / 2) ^ 2 < 1 := by nlinarith
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_limitingNTKMatrix _ _ 𝒳₂) ?_
  intro c hc
  rw [star_trivial]
  have hquad : c ⬝ᵥ (limitingNTKMatrix Real.cos (-Real.sin) 𝒳₂ *ᵥ c) =
      (c 0 + Real.exp (-1 / 2) * c 1) ^ 2 + (1 - Real.exp (-1 / 2) ^ 2) * c 1 ^ 2 := by
    simp only [dotProduct, mulVec, Fin.sum_univ_two, hK00, hK01, hK10, hK11]
    ring
  rw [hquad]
  by_cases hc1 : c 1 = 0
  · have hc0 : c 0 ≠ 0 := by
      intro hc0
      apply hc; ext i; fin_cases i <;> assumption
    rw [hc1]; simp [sq_pos_of_ne_zero hc0]
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
      (mul_pos (by linarith) (sq_pos_of_ne_zero hc1))

end TrigActivations

/-! ### 2. Genuine-Carrier Deterministic Counterexamples -/

section DeterministicCounterexamples

/-- At `n₀ = 1, n₁ = 4, 𝒳₁ = ![![1]], x = 0, (Φ, Φ') = (Real.cos, -Real.sin), r = 5, γ = 1`, the
limiting NTK on `𝒳₁` has `symmLamMin = 1 > 0` and every parameter `θ₀ : ParamSpace 1 4` satisfies
`‖shallowNetGrad Real.cos (-Real.sin) 0 θ₀‖ = 1`, whereas dividing `funcSupNorm Real.cos` by `√n₁`
gives `1 / 2`, making the event empty of probability `0` while
`1 - 1 / 4 ^ (5 * 1 / 2 - 1) - exp (-4) > 0`. -/
theorem jacobian_norm_erratum_counterexample :
    let 𝒳₁ : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![(1 : ℝ)]
    IsBoundedLipActivation Real.cos (-Real.sin) ∧
    0 < symmLamMin (limitingNTKMatrix Real.cos (-Real.sin) 𝒳₁) ∧
    (∀ θ₀ : ParamSpace 1 4,
      ‖shallowNetGrad Real.cos (-Real.sin) (0 : EuclideanSpace ℝ (Fin 1)) θ₀‖ = 1) ∧
    ‖(0 : EuclideanSpace ℝ (Fin 1))‖ * funcSupNorm (-Real.sin) * Real.sqrt 1 /
        Real.sqrt (1 : ℝ) + funcSupNorm Real.cos / Real.sqrt (4 : ℝ) = 1 / 2 ∧
    (gaussianInitMeasure 1 4).real {θ₀ : ParamSpace 1 4 |
      ‖shallowNetGrad Real.cos (-Real.sin) (0 : EuclideanSpace ℝ (Fin 1)) θ₀‖ ≤
        ‖(0 : EuclideanSpace ℝ (Fin 1))‖ * funcSupNorm (-Real.sin) * Real.sqrt 1 /
          Real.sqrt (1 : ℝ) + funcSupNorm Real.cos / Real.sqrt (4 : ℝ)} <
      1 - 1 / (4 : ℝ) ^ ((5 : ℝ) * 1 / 2 - 1) - Real.exp (-(1 : ℝ) * (4 : ℝ)) := by
  intro 𝒳₁
  have hlam : symmLamMin (limitingNTKMatrix Real.cos (-Real.sin) 𝒳₁) = 1 :=
    symmLamMin_limitingNTKMatrix_cos_singleton
  have h4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hgrad : ∀ θ₀ : ParamSpace 1 4,
      ‖shallowNetGrad Real.cos (-Real.sin) (0 : EuclideanSpace ℝ (Fin 1)) θ₀‖ = 1 := fun θ₀ ↦ by
    have hin : innerWeights (shallowNetGrad Real.cos (-Real.sin)
        (0 : EuclideanSpace ℝ (Fin 1)) θ₀) = 0 := by
      ext u v; rw [innerWeights_shallowNetGrad_apply]; simp
    have hout : ‖outerWeights (shallowNetGrad Real.cos (-Real.sin)
        (0 : EuclideanSpace ℝ (Fin 1)) θ₀)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      have hterm : ∀ v : Fin 4,
          ((outerWeights (shallowNetGrad Real.cos (-Real.sin)
            (0 : EuclideanSpace ℝ (Fin 1)) θ₀)).ofLp v) ^ 2 = 1 / 4 := fun v ↦ by
        rw [outerWeights_shallowNetGrad_apply, preactivation_def]; simp [h4]; norm_num
      simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    have hsq : ‖shallowNetGrad Real.cos (-Real.sin) (0 : EuclideanSpace ℝ (Fin 1)) θ₀‖ ^ 2 = 1 := by
      rw [norm_paramSpace_sq, hin, norm_zero, hout]; ring
    nlinarith [norm_nonneg (shallowNetGrad Real.cos (-Real.sin) (0 : EuclideanSpace ℝ (Fin 1)) θ₀)]
  have hrhs : ‖(0 : EuclideanSpace ℝ (Fin 1))‖ * funcSupNorm (-Real.sin) * Real.sqrt 1 /
      Real.sqrt (1 : ℝ) + funcSupNorm Real.cos / Real.sqrt (4 : ℝ) = 1 / 2 := by
    rw [norm_zero, funcSupNorm_cos, h4]; norm_num
  refine ⟨isBoundedLipActivation_cos, by linarith, hgrad, hrhs, ?_⟩
  have hempty : {θ₀ : ParamSpace 1 4 |
      ‖shallowNetGrad Real.cos (-Real.sin) (0 : EuclideanSpace ℝ (Fin 1)) θ₀‖ ≤
        ‖(0 : EuclideanSpace ℝ (Fin 1))‖ * funcSupNorm (-Real.sin) * Real.sqrt 1 /
          Real.sqrt (1 : ℝ) + funcSupNorm Real.cos / Real.sqrt (4 : ℝ)} = ∅ := by
    ext θ₀
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    rw [hgrad θ₀, hrhs]; norm_num
  rw [hempty, measureReal_empty]
  have hrpow : (4 : ℝ) ^ ((5 : ℝ) * 1 / 2 - 1) = 8 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
      show (2 : ℝ) * ((5 : ℝ) * 1 / 2 - 1) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    norm_num
  have hexp4 : Real.exp (-(1 : ℝ) * (4 : ℝ)) ≤ 1 / 5 := by
    rw [show -(1 : ℝ) * (4 : ℝ) = -4 by norm_num, Real.exp_neg]
    have h5 : (5 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
    exact (inv_anti₀ (by norm_num) h5).trans_eq (by norm_num)
  linarith

/-- At `n₀ = 1, n₁ = 1, n = 2, (Φ, Φ') = (Real.cos, -Real.sin), 𝒳 = ![0, ![1]], y = ![1, 1],
θ₀ = 0, t = 1 / 10`, the limiting NTK matrix is positive definite (`0 < symmLamMin`), yet omitting
the `√n` factor in the outer-weight linearized flow bound yields an upper bound `√2 / 10`, strictly
below the true coordinate `1 - exp (-1 / 5)`. -/
theorem gronwall_outer_missing_sqrt_n_counterexample :
    let 𝒳 : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      ![(0 : EuclideanSpace ℝ (Fin 1)), WithLp.toLp 2 ![(1 : ℝ)]]
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 1]
    let θ₀ : ParamSpace 1 1 := 0
    IsBoundedLipActivation Real.cos (-Real.sin) ∧
    0 < symmLamMin (limitingNTKMatrix Real.cos (-Real.sin) 𝒳) ∧
    symmLamMin (empiricalNTKMatrix Real.cos (-Real.sin) 𝒳 θ₀) = 0 ∧
    (outerWeights θ₀).ofLp 0 +
      funcSupNorm Real.cos * ‖shallowNetVec Real.cos 𝒳 θ₀ - y‖ / Real.sqrt (1 : ℝ) *
        scalarIt (1 / 10) (symmLamMin (empiricalNTKMatrix Real.cos (-Real.sin) 𝒳 θ₀)) <
      (outerWeights (linParamFlow Real.cos (-Real.sin) 𝒳 y θ₀ (1 / 10))).ofLp 0 := by
  intro 𝒳 y θ₀
  have hp0 : ∀ i : Fin 2, preactivation (𝒳 i) θ₀ 0 = 0 := fun i ↦ by
    simp [θ₀, preactivation_def]
  have hk_entry : ∀ i j : Fin 2, empiricalNTK Real.cos (-Real.sin) (𝒳 i) (𝒳 j) θ₀ = 1 := by
    intro i j
    rw [empiricalNTK_eq_sum]
    simp [θ₀, hp0]
  have hlam : symmLamMin (empiricalNTKMatrix Real.cos (-Real.sin) 𝒳 θ₀) = 0 := by
    have hnn := posSemidef_imp_symmLamMin_nonneg
      (posSemidef_empiricalNTKMatrix Real.cos (-Real.sin) 𝒳 θ₀)
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), -1]
    have hv : ‖v‖ ^ 2 = 2 := by
      simp only [v, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      norm_num
    have hkv : Matrix.toEuclideanLin (empiricalNTKMatrix Real.cos (-Real.sin) 𝒳 θ₀) v = 0 := by
      ext i
      simp only [v, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, empiricalNTKMatrix_apply, hk_entry, Matrix.cons_val_zero,
        Matrix.cons_val_one, WithLp.ofLp_zero, Pi.zero_apply]
      norm_num
    have hle := symmLamMin_mul_norm_sq_le_inner
      (isSymm_empiricalNTKMatrix Real.cos (-Real.sin) 𝒳 θ₀) v
    rw [hv, hkv, inner_zero_right] at hle
    linarith
  have hf0 : shallowNetVec Real.cos 𝒳 θ₀ = 0 := by
    ext i; simp [θ₀, shallowNet_def]
  have hy_norm : ‖shallowNetVec Real.cos 𝒳 θ₀ - y‖ = Real.sqrt 2 := by
    rw [hf0, zero_sub, norm_neg]
    have hsq : ‖y‖ ^ 2 = 2 := by
      simp only [y, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      norm_num
    rw [← Real.sqrt_sq (norm_nonneg y), hsq]
  let proj : ParamSpace 1 1 →L[ℝ] ℝ := EuclideanSpace.proj (Sum.inr 0)
  let g : ℝ → ℝ := ⇑proj ∘ linParamFlow Real.cos (-Real.sin) 𝒳 y θ₀
  have hg_eq : ∀ s, g s = (outerWeights (linParamFlow Real.cos (-Real.sin) 𝒳 y θ₀ s)).ofLp 0 :=
    fun s ↦ (outerWeights_ofLp_apply _ 0).symm
  have hlin_vec : ∀ s i,
      (linearizedNetVec Real.cos (-Real.sin) 𝒳 θ₀
        (linParamFlow Real.cos (-Real.sin) 𝒳 y θ₀ s)).ofLp i = g s := by
    intro s i
    rw [linearizedNetVec_ofLp_apply, linearizedNet_def, inner_paramSpace_eq, hg_eq]
    have h0 : shallowNet Real.cos (𝒳 i) θ₀ = 0 := by simp [θ₀, shallowNet_def]
    have hin0 : ∀ u v, innerWeights (shallowNetGrad Real.cos (-Real.sin) (𝒳 i) θ₀) u v = 0 := by
      intro u v; rw [innerWeights_shallowNetGrad_apply]; simp [θ₀]
    have hout1 : (outerWeights (shallowNetGrad Real.cos (-Real.sin) (𝒳 i) θ₀)).ofLp 0 = 1 := by
      rw [outerWeights_shallowNetGrad_apply, hp0]; simp
    rw [h0, zero_add, Fin.sum_univ_one, Fin.sum_univ_one, hin0, zero_mul, zero_add]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_one, hout1,
      θ₀, sub_zero, mul_one]
  have hg_deriv : ∀ s : ℝ, HasDerivAt (fun u ↦ Real.exp (2 * u) * (1 - g u)) 0 s := fun s ↦ by
    have hg' : HasDerivAt g (2 * (1 - g s)) s := by
      refine (proj.hasFDerivAt.comp_hasDerivAt s
        (hasDerivAt_linParamFlow Real.cos (-Real.sin) 𝒳 y θ₀ s)).congr_deriv ?_
      change (-Matrix.toEuclideanLin (datasetJacobianMatrix Real.cos (-Real.sin) 𝒳 θ₀)
        (linearizedNetVec Real.cos (-Real.sin) 𝒳 θ₀
          (linParamFlow Real.cos (-Real.sin) 𝒳 y θ₀ s) - y)).ofLp (Sum.inr 0) = 2 * (1 - g s)
      simp only [WithLp.ofLp_neg, Pi.neg_apply, toEuclideanLin_datasetJacobianMatrix,
        Fin.sum_univ_two, WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul, WithLp.ofLp_sub, Pi.sub_apply, hlin_vec, shallowNetGrad_ofLp_inr, hp0,
        Real.cos_zero, Nat.cast_one, Real.sqrt_one, inv_one, y, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      ring
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (2 * u)) (2 * Real.exp (2 * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id' s).const_mul (2 : ℝ)).exp
    exact (hexp.mul ((hasDerivAt_const s (1 : ℝ)).fun_sub hg')).congr_deriv (by ring)
  have hconst : Real.exp (2 * (1 / 10 : ℝ)) * (1 - g (1 / 10)) =
      Real.exp (2 * (0 : ℝ)) * (1 - g 0) :=
    is_const_of_deriv_eq_zero (fun s ↦ (hg_deriv s).differentiableAt)
      (fun s ↦ (hg_deriv s).deriv) (1 / 10) 0
  have hg0 : g 0 = 0 := by rw [hg_eq]; simp [θ₀]
  rw [hg0] at hconst
  have hg_val : g (1 / 10) = 1 - Real.exp (-1 / 5) := by
    have h1 : 1 - g (1 / 10) = Real.exp (-1 / 5) := by
      calc 1 - g (1 / 10)
          = Real.exp (-1 / 5) * (Real.exp (2 * (1 / 10 : ℝ)) * (1 - g (1 / 10))) := by
            rw [← mul_assoc, ← Real.exp_add]; norm_num
        _ = Real.exp (-1 / 5) := by rw [hconst]; norm_num
    linarith
  refine ⟨isBoundedLipActivation_cos, symmLamMin_limitingNTKMatrix_cos_two_points_pos, hlam, ?_⟩
  rw [← hg_eq (1 / 10), hlam, scalarIt_zero_right, funcSupNorm_cos, hy_norm, hg_val]
  simp only [θ₀, outerWeights_zero, WithLp.ofLp_zero, Pi.zero_apply, zero_add, Real.sqrt_one,
    div_one, one_mul]
  have hexp_le : Real.exp (-1 / 5) ≤ 5 / 6 := by
    rw [show (-1 / 5 : ℝ) = -(1 / 5) by norm_num, Real.exp_neg]
    have h65 : (6 / 5 : ℝ) ≤ Real.exp (1 / 5) := by linarith [Real.add_one_le_exp (1 / 5 : ℝ)]
    exact (inv_anti₀ (by norm_num) h65).trans_eq (by norm_num)
  have hsqrt_lt : Real.sqrt 2 * (1 / 10) < 1 / 6 := by
    have hsq : (Real.sqrt 2 * (1 / 10)) ^ 2 < (1 / 6 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  linarith

/-- At `n₀ = 1, n₁ = 1, n = 1, (Φ, Φ') = (Real.sin, Real.cos), 𝒳 = ![![1]], y = ![![-1]],
θ₀ = mkParams 0 ![-2], t = 1 / 10`, the limiting NTK matrix has `symmLamMin = 1 > 0`, yet omitting
the absolute value around the negative outer-weight coordinate `(outerWeights θ₀).ofLp 0 = -2`
makes the inner-weight upper bound strictly negative, while the true linearized inner-weight
coordinate is strictly positive. -/
theorem gronwall_inner_signed_coord_counterexample :
    let 𝒳 : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![(1 : ℝ)]
    let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(-1 : ℝ)]
    let θ₀ : ParamSpace 1 1 := mkParams 0 (WithLp.toLp 2 ![(-2 : ℝ)])
    IsBoundedLipActivation Real.sin Real.cos ∧
    0 < symmLamMin (limitingNTKMatrix Real.sin Real.cos 𝒳) ∧
    0 < innerWeights (linParamFlow Real.sin Real.cos 𝒳 y θ₀ (1 / 10)) 0 0 ∧
    innerWeights θ₀ 0 0 +
      funcSupNorm Real.sin * funcSupNorm Real.cos * ‖shallowNetVec Real.sin 𝒳 θ₀ - y‖ ^ 2 *
          ‖datasetCoordVec 𝒳 0‖ / (2 * (1 : ℝ) * Real.sqrt 1) *
          scalarIt (1 / 10) (symmLamMin (empiricalNTKMatrix Real.sin Real.cos 𝒳 θ₀)) ^ 2 +
      funcSupNorm Real.cos * ‖shallowNetVec Real.sin 𝒳 θ₀ - y‖ * ‖datasetCoordVec 𝒳 0‖ /
          Real.sqrt ((1 : ℝ) * 1) * (outerWeights θ₀).ofLp 0 *
          scalarIt (1 / 10) (symmLamMin (empiricalNTKMatrix Real.sin Real.cos 𝒳 θ₀)) < 0 := by
  intro 𝒳 y θ₀
  have hlam_inf : symmLamMin (limitingNTKMatrix Real.sin Real.cos 𝒳) = 1 :=
    symmLamMin_limitingNTKMatrix_sin_singleton
  have hf0 : shallowNetVec Real.sin 𝒳 θ₀ = 0 := by
    ext i; fin_cases i; simp [𝒳, θ₀, shallowNet_def, preactivation_def]
  have hy_norm : ‖shallowNetVec Real.sin 𝒳 θ₀ - y‖ = 1 := by
    rw [hf0, zero_sub, norm_neg]
    have hsq : ‖y‖ ^ 2 = 1 := by simp [y, EuclideanSpace.real_norm_sq_eq]
    nlinarith [norm_nonneg y]
  have hcoord_norm : ‖datasetCoordVec 𝒳 0‖ = 1 := by
    have hsq : ‖datasetCoordVec 𝒳 0‖ ^ 2 = 1 := by simp [𝒳, EuclideanSpace.real_norm_sq_eq]
    nlinarith [norm_nonneg (datasetCoordVec 𝒳 0)]
  have hk00 : empiricalNTKMatrix Real.sin Real.cos 𝒳 θ₀ 0 0 = 4 := by
    simp [𝒳, θ₀, empiricalNTKMatrix_apply, empiricalNTK_eq_sum, preactivation_def]
    norm_num
  have hlam : symmLamMin (empiricalNTKMatrix Real.sin Real.cos 𝒳 θ₀) = 4 := by
    rw [symmLamMin_fin_one (isSymm_empiricalNTKMatrix _ _ 𝒳 θ₀), hk00]
  have hIt_pos : 0 < scalarIt (1 / 10) 4 := by
    rw [scalarIt_of_ne_zero _ (by norm_num)]
    have hexp : Real.exp (-4 * (1 / 10 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  have hIt_le : scalarIt (1 / 10) 4 ≤ 1 / 10 := scalarIt_le_time (by norm_num) (by norm_num)
  have hlin_in : innerWeights (linParamFlow Real.sin Real.cos 𝒳 y θ₀ (1 / 10)) 0 0 =
      2 * scalarIt (1 / 10) 4 := by
    rw [innerWeights_apply, linParamFlow_def, WithLp.ofLp_sub, Pi.sub_apply,
      toEuclideanLin_datasetJacobianMatrix]
    have hmatIt := matrixIt_fin_one (1 / 10)
      (isSymm_empiricalNTKMatrix Real.sin Real.cos 𝒳 θ₀)
    rw [hk00] at hmatIt
    simp only [θ₀, mkParams_ofLp_inl, Matrix.zero_apply, hf0, zero_sub, map_neg,
      Fin.sum_univ_one, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_neg,
      Pi.neg_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      hmatIt, y, Matrix.cons_val_zero, shallowNetGrad_ofLp_inl, 𝒳, preactivation_def,
      innerWeights_mkParams, mul_zero, Finset.sum_const_zero, Real.cos_zero, outerWeights_mkParams,
      Nat.cast_one, mul_one, Real.sqrt_one, inv_one, one_mul]
    ring
  refine ⟨isBoundedLipActivation_sin, by linarith, by linarith, ?_⟩
  rw [hlam, hy_norm, hcoord_norm, funcSupNorm_sin, funcSupNorm_cos]
  simp only [θ₀, innerWeights_mkParams, Matrix.zero_apply, outerWeights_mkParams,
    Matrix.cons_val_zero, Real.sqrt_one, mul_one, one_pow, div_one]
  nlinarith

private lemma cos_unit_goodEvent_not_quenched {n₁ : ℕ} (hn₁ : 1 ≤ n₁)
    (hlog : 1 ≤ Real.log (n₁ : ℝ)) :
    let 𝒳₁ : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![(1 : ℝ)]
    let y : EuclideanSpace ℝ (Fin 1) := 0
    let θ₀ : ParamSpace 1 n₁ := mkParams 0 (WithLp.toLp 2 fun _ : Fin n₁ ↦ (1 : ℝ))
    ‖θ₀‖ ^ 2 / (n₁ : ℝ) ≤ 5 ∧
    paramInfNorm θ₀ ≤ Real.sqrt (5 * Real.log (n₁ : ℝ)) ∧
    ‖empiricalNTKMatrix Real.cos (-Real.sin) 𝒳₁ θ₀ -
        limitingNTKMatrix Real.cos (-Real.sin) 𝒳₁‖ ≤
      symmLamMin (limitingNTKMatrix Real.cos (-Real.sin) 𝒳₁) / 2 ∧
    ¬ IsQuenchedLinearizationRegime Real.cos (-Real.sin) 𝒳₁ y θ₀ := by
  intro 𝒳₁ y θ₀
  have hn₁_pos : (0 : ℝ) < (n₁ : ℝ) := by exact_mod_cast hn₁
  have hsqrt_pos : 0 < Real.sqrt (n₁ : ℝ) := Real.sqrt_pos.mpr hn₁_pos
  have hlam_inf : symmLamMin (limitingNTKMatrix Real.cos (-Real.sin) 𝒳₁) = 1 :=
    symmLamMin_limitingNTKMatrix_cos_singleton
  have hθ₀_norm : ‖θ₀‖ ^ 2 / (n₁ : ℝ) ≤ 5 := by
    rw [norm_paramSpace_sq]
    have h1 : ‖innerWeights θ₀‖ = 0 := by simp [θ₀]
    have h2 : ‖outerWeights θ₀‖ ^ 2 = (n₁ : ℝ) := by simp [θ₀, EuclideanSpace.real_norm_sq_eq]
    rw [h1, zero_pow two_ne_zero, zero_add, h2, div_self hn₁_pos.ne']
    norm_num
  have hθ₀_inf : paramInfNorm θ₀ ≤ Real.sqrt (5 * Real.log (n₁ : ℝ)) := by
    have hle1 : paramInfNorm θ₀ ≤ 1 := by
      rw [paramInfNorm_le_iff zero_le_one]
      rintro (⟨u, v⟩ | v) <;> simp [θ₀]
    refine hle1.trans ?_
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  have hp0 : ∀ v : Fin n₁, preactivation (𝒳₁ 0) θ₀ v = 0 := fun v ↦ by
    simp [𝒳₁, θ₀, preactivation_def]
  have hk_eq : empiricalNTKMatrix Real.cos (-Real.sin) 𝒳₁ θ₀ =
      limitingNTKMatrix Real.cos (-Real.sin) 𝒳₁ := by
    ext i j; fin_cases i; fin_cases j
    rw [limitingNTKMatrix_apply, show 𝒳₁ 0 = WithLp.toLp 2 ![(1 : ℝ)] from rfl,
      limitingNTK_cos_unit, empiricalNTKMatrix_apply,
      show (⟨0, Nat.zero_lt_one⟩ : Fin 1) = 0 from rfl, empiricalNTK_eq_sum]
    have hs0 : ∑ v : Fin n₁, (-Real.sin) (preactivation (𝒳₁ 0) θ₀ v) *
        (-Real.sin) (preactivation (𝒳₁ 0) θ₀ v) * ((outerWeights θ₀).ofLp v) ^ 2 = 0 :=
      Finset.sum_eq_zero fun v _ ↦ by rw [hp0 v]; simp
    have hc1 : ∑ v : Fin n₁,
        Real.cos (preactivation (𝒳₁ 0) θ₀ v) * Real.cos (preactivation (𝒳₁ 0) θ₀ v) =
        (n₁ : ℝ) := by
      have ht : ∀ v : Fin n₁, Real.cos (preactivation (𝒳₁ 0) θ₀ v) *
          Real.cos (preactivation (𝒳₁ 0) θ₀ v) = 1 := fun v ↦ by rw [hp0 v]; simp
      simp [ht]
    rw [hs0, hc1, mul_zero, zero_add, inv_mul_cancel₀ hn₁_pos.ne']
  refine ⟨hθ₀_norm, hθ₀_inf, by rw [hk_eq, sub_self, norm_zero, hlam_inf]; norm_num, ?_⟩
  intro hreg
  have hb := hreg.bound
  rw [hk_eq, hlam_inf] at hb
  have hf0_val : shallowNet Real.cos (𝒳₁ 0) θ₀ = Real.sqrt (n₁ : ℝ) := by
    rw [shallowNet_def]
    simp only [hp0, Real.cos_zero, θ₀, outerWeights_mkParams, mul_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hsqrt_pos.ne']
    exact (Real.sq_sqrt hn₁_pos.le).symm
  have hf0_norm : ‖shallowNetVec Real.cos 𝒳₁ θ₀ - y‖ = Real.sqrt (n₁ : ℝ) := by
    have hsq : ‖shallowNetVec Real.cos 𝒳₁ θ₀ - y‖ ^ 2 = (Real.sqrt (n₁ : ℝ)) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
      simp [y, hf0_val]
    nlinarith [norm_nonneg (shallowNetVec Real.cos 𝒳₁ θ₀ - y), hsqrt_pos.le]
  let θ₁ : ParamSpace 1 n₁ := mkParams (Matrix.of fun _ _ ↦ Real.pi / 2)
    (WithLp.toLp 2 fun _ : Fin n₁ ↦ (1 : ℝ))
  have hdiff_norm : ‖θ₁ - θ₀‖ = Real.sqrt (n₁ : ℝ) * (Real.pi / 2) := by
    have hsq : ‖θ₁ - θ₀‖ ^ 2 = (Real.sqrt (n₁ : ℝ) * (Real.pi / 2)) ^ 2 := by
      rw [norm_paramSpace_sq, frobenius_norm_sq_eq]
      have hout0 : outerWeights (θ₁ - θ₀) = 0 := by simp [θ₁, θ₀]
      rw [hout0, norm_zero, Fin.sum_univ_one]
      simp only [θ₁, θ₀, innerWeights_sub, innerWeights_mkParams, Matrix.sub_apply,
        Matrix.of_apply, Matrix.zero_apply, sub_zero, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_pow, Real.sq_sqrt hn₁_pos.le]
      ring
    have hnn : 0 ≤ Real.sqrt (n₁ : ℝ) * (Real.pi / 2) := by positivity [Real.pi_pos]
    nlinarith [norm_nonneg (θ₁ - θ₀)]
  have hgrad_diff : ‖shallowNetGrad Real.cos (-Real.sin) (𝒳₁ 0) θ₁ -
      shallowNetGrad Real.cos (-Real.sin) (𝒳₁ 0) θ₀‖ ^ 2 = 2 := by
    rw [norm_paramSpace_sq, frobenius_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    have hp1 : ∀ v : Fin n₁, preactivation (𝒳₁ 0) θ₁ v = Real.pi / 2 := fun v ↦ by
      simp [𝒳₁, θ₁, preactivation_def]
    rw [Fin.sum_univ_one]
    have hin_term : ∀ v : Fin n₁,
        (innerWeights (shallowNetGrad Real.cos (-Real.sin) (𝒳₁ 0) θ₁ -
          shallowNetGrad Real.cos (-Real.sin) (𝒳₁ 0) θ₀) 0 v) ^ 2 = (n₁ : ℝ)⁻¹ := fun v ↦ by
      rw [innerWeights_sub, Matrix.sub_apply, innerWeights_shallowNetGrad_apply,
        innerWeights_shallowNetGrad_apply, hp1, hp0]
      simp [𝒳₁, θ₁, θ₀, inv_pow, Real.sq_sqrt hn₁_pos.le]
    have hout_term : ∀ v : Fin n₁,
        ((outerWeights (shallowNetGrad Real.cos (-Real.sin) (𝒳₁ 0) θ₁ -
          shallowNetGrad Real.cos (-Real.sin) (𝒳₁ 0) θ₀)).ofLp v) ^ 2 = (n₁ : ℝ)⁻¹ := fun v ↦ by
      rw [outerWeights_sub, WithLp.ofLp_sub, Pi.sub_apply, outerWeights_shallowNetGrad_apply,
        outerWeights_shallowNetGrad_apply, hp1, hp0]
      simp [inv_pow, Real.sq_sqrt hn₁_pos.le]
    simp only [hin_term, hout_term, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_inv_cancel₀ hn₁_pos.ne']
    norm_num
  have hjac := sqrt_sum_norm_shallowNetGrad_sub_sq_le_anchoredDatasetJacLip
    isBoundedLipActivation_cos 𝒳₁ θ₁ θ₀
  rw [Fin.sum_univ_one, hgrad_diff, hdiff_norm, ← mul_assoc] at hjac
  have hsqrt2_gt : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hprod_nn : 0 ≤ anchoredDatasetJacLip Real.cos (-Real.sin) 𝒳₁ θ₀ * Real.sqrt (n₁ : ℝ) :=
    mul_nonneg (anchoredDatasetJacLip_nonneg Real.cos (-Real.sin) 𝒳₁ θ₀) hsqrt_pos.le
  have hjac2 : Real.sqrt 2 ≤
      anchoredDatasetJacLip Real.cos (-Real.sin) 𝒳₁ θ₀ * Real.sqrt (n₁ : ℝ) * 2 :=
    hjac.trans (mul_le_mul_of_nonneg_left (by linarith) hprod_nn)
  rw [hf0_norm] at hb
  linarith

/-- On `n₀ = 1, n = 1, 𝒳₁ = ![![1]], y = 0, r = 5, (Φ, Φ') = (Real.cos, -Real.sin)`, there exist
`n₁ ≥ 1` and `θ₀ : ParamSpace 1 n₁` satisfying both the literal overparametrization inequality and
all three defining bounds of the event `S`, while `IsQuenchedLinearizationRegime` fails because
`‖shallowNetVec Real.cos 𝒳₁ θ₀ - y‖ = √n₁`. -/
theorem literal_overparam_goodEvent_counterexample :
    let 𝒳₁ : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![(1 : ℝ)]
    let y : EuclideanSpace ℝ (Fin 1) := 0
    IsBoundedLipActivation Real.cos (-Real.sin) ∧
    0 < symmLamMin (limitingNTKMatrix Real.cos (-Real.sin) 𝒳₁) ∧
    ∃ (n₁ : ℕ) (θ₀ : ParamSpace 1 n₁), 1 ≤ n₁ ∧
      4 * ‖datasetMatrix 𝒳₁‖ * (Real.sqrt 5 * funcSupNorm Real.cos + ‖y‖) /
          Real.sqrt ((n₁ : ℝ) * (1 : ℝ)) *
          (funcSupNorm (-Real.sin) + funcLipConst Real.cos +
            ‖datasetMatrix 𝒳₁‖ * funcLipConst (-Real.sin) *
              Real.sqrt (5 * Real.log (n₁ : ℝ)) / Real.sqrt (1 : ℝ)) <
        symmLamMin (limitingNTKMatrix Real.cos (-Real.sin) 𝒳₁) ∧
      ‖θ₀‖ ^ 2 / (n₁ : ℝ) ≤ 5 ∧
      paramInfNorm θ₀ ≤ Real.sqrt (5 * Real.log (n₁ : ℝ)) ∧
      ‖empiricalNTKMatrix Real.cos (-Real.sin) 𝒳₁ θ₀ -
          limitingNTKMatrix Real.cos (-Real.sin) 𝒳₁‖ ≤
        symmLamMin (limitingNTKMatrix Real.cos (-Real.sin) 𝒳₁) / 2 ∧
      ¬ IsQuenchedLinearizationRegime Real.cos (-Real.sin) 𝒳₁ y θ₀ := by
  intro 𝒳₁ y
  have hlam_inf : symmLamMin (limitingNTKMatrix Real.cos (-Real.sin) 𝒳₁) = 1 :=
    symmLamMin_limitingNTKMatrix_cos_singleton
  have hn₁ : 1 ≤ (1000000 : ℕ) := by norm_num
  have hlog_ub : Real.log ((1000000 : ℕ) : ℝ) ≤ 54 := by
    rw [show ((1000000 : ℕ) : ℝ) = (10 : ℝ) ^ (6 : ℕ) by norm_num, Real.log_pow]
    have h10 : Real.log 10 ≤ 9 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10)]
    norm_num; linarith
  have hlog_lb : 1 ≤ Real.log ((1000000 : ℕ) : ℝ) := by
    rw [show ((1000000 : ℕ) : ℝ) = ((1 / 10 : ℝ) ^ (6 : ℕ))⁻¹ by norm_num, Real.log_inv,
      Real.log_pow]
    have h01 : Real.log (1 / 10 : ℝ) ≤ -9 / 10 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
    norm_num at h01 ⊢; linarith
  obtain ⟨hS1, hS2, hS3, hnotQ⟩ := cos_unit_goodEvent_not_quenched hn₁ hlog_lb
  refine ⟨isBoundedLipActivation_cos, by linarith, 1000000,
    mkParams 0 (WithLp.toLp 2 fun _ : Fin 1000000 ↦ (1 : ℝ)), hn₁, ?_, hS1, hS2, hS3, hnotQ⟩
  have hX_norm : ‖datasetMatrix 𝒳₁‖ = 1 := by
    have hsq : ‖datasetMatrix 𝒳₁‖ ^ 2 = 1 := by
      rw [norm_datasetMatrix_sq, Fin.sum_univ_one]
      simp [𝒳₁, EuclideanSpace.real_norm_sq_eq]
    nlinarith [norm_nonneg (datasetMatrix 𝒳₁)]
  have hsqrt_n₁ : Real.sqrt ((1000000 : ℕ) : ℝ) = 1000 := by
    rw [show ((1000000 : ℕ) : ℝ) = 1000 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hlam_inf, hX_norm, funcSupNorm_cos, funcSupNorm_neg_sin]
  simp only [y, norm_zero, add_zero, mul_one, Real.sqrt_one, div_one, one_mul, hsqrt_n₁]
  have hsqrt5 : Real.sqrt 5 ≤ 3 := by
    rw [show (3 : ℝ) = Real.sqrt (3 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hsqrt_log : Real.sqrt (5 * Real.log ((1000000 : ℕ) : ℝ)) ≤ 17 := by
    rw [show (17 : ℝ) = Real.sqrt (17 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hbr : 1 + funcLipConst Real.cos + funcLipConst (-Real.sin) *
      Real.sqrt (5 * Real.log ((1000000 : ℕ) : ℝ)) ≤ 19 := by
    have hm : funcLipConst (-Real.sin) * Real.sqrt (5 * Real.log ((1000000 : ℕ) : ℝ)) ≤ 1 * 17 :=
      mul_le_mul funcLipConst_neg_sin_le_one hsqrt_log (Real.sqrt_nonneg _) zero_le_one
    linarith [funcLipConst_cos_le_one]
  have hprod : (4 * Real.sqrt 5 / 1000) * (1 + funcLipConst Real.cos +
      funcLipConst (-Real.sin) * Real.sqrt (5 * Real.log ((1000000 : ℕ) : ℝ))) ≤
      (4 * 3 / 1000) * 19 :=
    mul_le_mul (by linarith) hbr
      (by have := isBoundedLipActivation_cos.funcLipConst_nonneg
          have := isBoundedLipActivation_cos.funcLipConst_deriv_nonneg
          positivity)
      (by norm_num)
  linarith

end DeterministicCounterexamples

/-! ### 3. Fixed-Width Linearized Wasserstein Counterexamples (`n₁ = 1`) -/

section WassersteinCounterexamples

private abbrev unitVec1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(1 : ℝ)]
private abbrev unitDataset1 : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ unitVec1

private def paramPairProj (θ : ParamSpace 1 1) : ℝ × ℝ :=
  (innerWeights θ 0 0, (outerWeights θ).ofLp 0)

private lemma measurable_paramPairProj : Measurable paramPairProj :=
  (((continuous_apply 0).comp (continuous_apply 0)).comp continuous_innerWeights).measurable.prodMk
    (((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).comp continuous_outerWeights).measurable

private lemma map_paramPairProj_gaussianInitMeasure :
    (gaussianInitMeasure 1 1).map paramPairProj =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  have hind : IndepFun (fun θ : ParamSpace 1 1 ↦ innerWeights θ 0 0)
      (fun θ : ParamSpace 1 1 ↦ (outerWeights θ).ofLp 0) (gaussianInitMeasure 1 1) :=
    indepFun_innerWeights_outerWeights.comp
      (((continuous_apply 0).comp (continuous_apply 0)).measurable)
      (((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).measurable)
  have hm1 : Measurable (fun θ : ParamSpace 1 1 ↦ innerWeights θ 0 0) :=
    (((continuous_apply 0).comp (continuous_apply 0)).comp continuous_innerWeights).measurable
  have hm2 : Measurable (fun θ : ParamSpace 1 1 ↦ (outerWeights θ).ofLp 0) :=
    (((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).comp continuous_outerWeights).measurable
  have hlaw1 : (gaussianInitMeasure 1 1).map (fun θ : ParamSpace 1 1 ↦ innerWeights θ 0 0) =
      gaussianReal 0 1 := by
    have hm_ev : Measurable (fun ξ : EuclideanSpace ℝ (Fin 1) ↦ ξ.ofLp 0) :=
      ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).measurable
    have hcomp : (fun θ : ParamSpace 1 1 ↦ innerWeights θ 0 0) =
        (fun ξ : EuclideanSpace ℝ (Fin 1) ↦ ξ.ofLp 0) ∘ (fun θ ↦ neuronCol θ 0) := by ext θ; simp
    rw [hcomp, ← Measure.map_map hm_ev (measurable_neuronCol 0),
      map_neuronCol_gaussianInitMeasure 0]
    apply Measure.ext_of_charFun; ext t
    rw [charFun_apply_real, charFun_gaussianReal, integral_map hm_ev.aemeasurable (by fun_prop)]
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    have he₀ : ‖e₀‖ ^ 2 = 1 := by simp [e₀]
    have hrew : (fun ξ : EuclideanSpace ℝ (Fin 1) ↦
        Complex.exp ((t : ℂ) * (ξ.ofLp 0 : ℂ) * Complex.I)) =
        fun ξ ↦ Complex.exp ((⟪ξ, t • e₀⟫ : ℂ) * Complex.I) := by
      ext ξ; congr 2
      rw [real_inner_comm, inner_smul_left, EuclideanSpace.inner_single_left]; simp
    rw [hrew, ← charFun_apply, charFun_stdGaussian]
    have hnorm : ‖t • e₀‖ ^ 2 = t ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, he₀, mul_one]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_one,
      Complex.ofReal_one, one_mul]
    rw [← Complex.ofReal_pow, hnorm, Complex.ofReal_pow]; congr 1; ring
  rw [show paramPairProj = fun θ : ParamSpace 1 1 ↦
      (innerWeights θ 0 0, (outerWeights θ).ofLp 0) from rfl,
    (indepFun_iff_map_prod_eq_prod_map_map hm1.aemeasurable hm2.aemeasurable).mp hind,
    hlaw1, map_outerWeights_apply_gaussianInitMeasure 0]

private noncomputable def gaussLowerConst : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-2)

private lemma gaussLowerConst_pos : 0 < gaussLowerConst := by
  unfold gaussLowerConst; positivity [Real.pi_pos]

private lemma gaussianReal_ge_mul_volume {A : Set ℝ} (hA : MeasurableSet A)
    (hsub : A ⊆ Set.Icc (-2) 2) :
    ENNReal.ofReal gaussLowerConst * volume A ≤ (gaussianReal 0 1) A := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ hA]
  have hle : ∀ x ∈ A, ENNReal.ofReal gaussLowerConst ≤ gaussianPDF 0 1 x := fun x hx ↦ by
    rcases hsub hx with ⟨hx1, hx2⟩
    rw [gaussianPDF_def]; refine ENNReal.ofReal_le_ofReal ?_
    rw [gaussianPDFReal_def]; dsimp only [gaussLowerConst]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity [Real.pi_pos])
    nlinarith
  exact (setLIntegral_mono' hA hle).trans_eq' (by simp)

private lemma scalarIt_antitone_right {t a b : ℝ} (ht : 0 ≤ t) (hab : a ≤ b) :
    scalarIt t b ≤ scalarIt t a := by
  rw [scalarIt_eq_integral, scalarIt_eq_integral]
  exact intervalIntegral.integral_mono_on ht (Continuous.intervalIntegrable (by fun_prop) 0 t)
    (Continuous.intervalIntegrable (by fun_prop) 0 t) fun s hs ↦
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hab) hs.1)

private noncomputable def smallBoxProb : ℝ := (2 / 3 * gaussLowerConst) ^ 2

private lemma smallBoxProb_pos : 0 < smallBoxProb := by
  unfold smallBoxProb; positivity [gaussLowerConst_pos]

private lemma train_lin_dirac_lower {t : ℝ} (ht0 : 0 ≤ t) :
    let X_lin : ParamSpace 1 1 → EuclideanSpace ℝ (Fin 1) := fun θ₀ ↦
      linearizedNetVec Real.sin Real.cos unitDataset1 θ₀
        (linParamFlow Real.sin Real.cos unitDataset1 unitVec1 θ₀ t)
    Measurable X_lin ∧
    ENNReal.ofReal ((smallBoxProb / 4) * Real.exp (-(4 / 9) * t)) ≤
      TauCeti.wassersteinEDist 2 ((gaussianInitMeasure 1 1).map X_lin)
        (Measure.dirac unitVec1) ^ (2 : ℝ) := by
  intro X_lin
  have hΦ := isBoundedLipActivation_sin
  have hX_meas : Measurable X_lin := by
    have hc : Continuous (fun p : ParamSpace 1 1 × ParamSpace 1 1 ↦
        linearizedNetVec Real.sin Real.cos unitDataset1 p.1 p.2) := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
      simp only [linearizedNetVec_ofLp_apply, linearizedNet_def]
      exact ((continuous_shallowNet hΦ.continuous (unitDataset1 i)).comp continuous_fst).add
        (((continuous_shallowNetGrad hΦ.continuous hΦ.continuous_deriv (unitDataset1 i)).comp
          continuous_fst).inner (continuous_snd.sub continuous_fst))
    exact hc.measurable.comp (measurable_id.prodMk
      (measurable_linParamFlow_init hΦ.continuous hΦ.continuous_deriv unitDataset1 unitVec1 t))
  have _ : IsProbabilityMeasure ((gaussianInitMeasure 1 1).map X_lin) :=
    { measure_univ := by rw [Measure.map_apply hX_meas .univ, Set.preimage_univ, measure_univ] }
  refine ⟨hX_meas, ?_⟩
  let B : Set (ParamSpace 1 1) :=
    paramPairProj ⁻¹' (Set.Icc (-(1 / 3 : ℝ)) (1 / 3) ×ˢ Set.Icc (-(1 / 3 : ℝ)) (1 / 3))
  have hB_meas : MeasurableSet B :=
    (measurableSet_Icc.prod measurableSet_Icc).preimage measurable_paramPairProj
  have hPB : ENNReal.ofReal smallBoxProb ≤ (gaussianInitMeasure 1 1) B := by
    rw [show (gaussianInitMeasure 1 1) B = ((gaussianReal 0 1).prod (gaussianReal 0 1))
        (Set.Icc (-(1 / 3 : ℝ)) (1 / 3) ×ˢ Set.Icc (-(1 / 3 : ℝ)) (1 / 3)) by
      rw [← map_paramPairProj_gaussianInitMeasure,
        Measure.map_apply measurable_paramPairProj (measurableSet_Icc.prod measurableSet_Icc)],
      Measure.prod_prod]
    have hI : ENNReal.ofReal (2 / 3 * gaussLowerConst) ≤
        (gaussianReal 0 1) (Set.Icc (-(1 / 3 : ℝ)) (1 / 3)) := by
      refine (gaussianReal_ge_mul_volume measurableSet_Icc
        (fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩)).trans' ?_
      rw [Real.volume_Icc, ← ENNReal.ofReal_mul gaussLowerConst_pos.le]
      exact ENNReal.ofReal_le_ofReal (by linarith [gaussLowerConst_pos])
    rw [show ENNReal.ofReal smallBoxProb =
        ENNReal.ofReal (2 / 3 * gaussLowerConst) * ENNReal.ofReal (2 / 3 * gaussLowerConst) by
      unfold smallBoxProb
      rw [sq, ENNReal.ofReal_mul (mul_nonneg (by norm_num) gaussLowerConst_pos.le)]]
    gcongr
  have hdirac := wasserstein_rpow_dirac_right_eq_lintegral (p := 2) one_le_two
    ((gaussianInitMeasure 1 1).map X_lin) unitVec1
  rw [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num] at hdirac
  rw [hdirac, lintegral_map (f := fun z ↦ ENNReal.ofReal (‖z - unitVec1‖ ^ (2 : ℝ)))
    (by fun_prop) hX_meas]
  have hpt : ∀ θ₀ ∈ B, ENNReal.ofReal ((1 / 4 : ℝ) * Real.exp (-(4 / 9) * t)) ≤
      ENNReal.ofReal (‖X_lin θ₀ - unitVec1‖ ^ (2 : ℝ)) := fun θ₀ hθ₀ ↦ by
    rcases hθ₀ with ⟨⟨hw1, hw2⟩, ⟨ha1, ha2⟩⟩
    dsimp [paramPairProj] at hw1 hw2 ha1 ha2
    set w := innerWeights θ₀ 0 0; set a := (outerWeights θ₀).ofLp 0
    have habs_w : |w| ≤ 1 / 3 := abs_le.mpr ⟨hw1, hw2⟩
    have habs_a : |a| ≤ 1 / 3 := abs_le.mpr ⟨ha1, ha2⟩
    have hp_eq : preactivation (unitDataset1 0) θ₀ 0 = w := by simp [preactivation_def, w]
    have hf0_ge : 1 / 2 ≤ ‖shallowNetVec Real.sin unitDataset1 θ₀ - unitVec1‖ := by
      have hval : (shallowNetVec Real.sin unitDataset1 θ₀ - unitVec1).ofLp 0 =
          Real.sin w * a - 1 := by simp [shallowNet_def, hp_eq, a]
      have habs_sa : |Real.sin w * a| ≤ 1 / 3 := by
        rw [abs_mul]
        exact (mul_le_mul (Real.abs_sin_le_one w) habs_a (abs_nonneg _) zero_le_one).trans_eq
          (one_mul _)
      have hsq : (1 / 2 : ℝ) ^ 2 ≤ ‖shallowNetVec Real.sin unitDataset1 θ₀ - unitVec1‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, hval]
        rcases abs_le.mp habs_sa with ⟨_, _⟩; nlinarith
      nlinarith [norm_nonneg (shallowNetVec Real.sin unitDataset1 θ₀ - unitVec1)]
    have hne : shallowNetVec Real.sin unitDataset1 θ₀ - unitVec1 ≠ 0 := by
      intro hz; rw [hz, norm_zero] at hf0_ge; norm_num at hf0_ge
    have hk_le : empiricalNTKMatrix Real.sin Real.cos unitDataset1 θ₀ 0 0 ≤ 2 / 9 := by
      rw [empiricalNTKMatrix_apply, empiricalNTK_eq_sum]
      simp only [unitDataset1, unitVec1, Matrix.cons_val_zero, mul_one, Fin.sum_univ_one, hp_eq,
        Nat.cast_one, inv_one, one_mul]
      have hc2 : Real.cos w ^ 2 * a ^ 2 ≤ 1 / 9 := by
        nlinarith [Real.cos_sq_le_one w, sq_nonneg a]
      have hs2 : Real.sin w ^ 2 ≤ 1 / 9 := by
        rw [← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _)
          (Real.abs_sin_le_abs.trans habs_w) 2).trans_eq (by norm_num)
      linarith
    have hexp_ge := norm_exp_neg_smul_toEuclideanLin_ge
      (isSymm_empiricalNTKMatrix Real.sin Real.cos unitDataset1 θ₀) t hne
    rw [← linearizedNetVec_linParamFlow_sub] at hexp_ge
    set z := shallowNetVec Real.sin unitDataset1 θ₀ - unitVec1
    have hray : ⟪z, Matrix.toEuclideanLin
          (empiricalNTKMatrix Real.sin Real.cos unitDataset1 θ₀) z⟫ / ‖z‖ ^ 2 =
        empiricalNTKMatrix Real.sin Real.cos unitDataset1 θ₀ 0 0 := by
      have hzn : ‖z‖ ^ 2 = (z.ofLp 0) ^ 2 := by simp [EuclideanSpace.real_norm_sq_eq]
      have hzi : ⟪z, Matrix.toEuclideanLin
            (empiricalNTKMatrix Real.sin Real.cos unitDataset1 θ₀) z⟫ =
          empiricalNTKMatrix Real.sin Real.cos unitDataset1 θ₀ 0 0 * (z.ofLp 0) ^ 2 := by
        simp [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
          dotProduct]; ring
      have hz2_ne : (z.ofLp 0) ^ 2 ≠ 0 := by rw [← hzn]; exact (sq_pos_of_pos (by linarith)).ne'
      rw [hzi, hzn, mul_div_cancel_right₀ _ hz2_ne]
    rw [hray] at hexp_ge
    have hlow : (1 / 2 : ℝ) * Real.exp (-(2 / 9) * t) ≤ ‖X_lin θ₀ - unitVec1‖ :=
      (mul_le_mul hf0_ge (Real.exp_le_exp.mpr (by nlinarith))
        (Real.exp_pos _).le (by norm_num)).trans hexp_ge
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.rpow_two]
    exact (pow_le_pow_left₀ (by positivity) hlow 2).trans'
      (by rw [mul_pow, ← Real.exp_nat_mul]; norm_num; ring_nf; exact le_rfl)
  have hset : ∫⁻ _ in B, ENNReal.ofReal ((1 / 4 : ℝ) * Real.exp (-(4 / 9) * t))
        ∂(gaussianInitMeasure 1 1) ≤
      ∫⁻ θ₀, ENNReal.ofReal (‖X_lin θ₀ - unitVec1‖ ^ (2 : ℝ)) ∂(gaussianInitMeasure 1 1) :=
    (setLIntegral_mono' hB_meas hpt).trans (setLIntegral_le_lintegral B _)
  rw [setLIntegral_const] at hset
  refine hset.trans' ?_
  have hmulPB : ENNReal.ofReal ((1 / 4 : ℝ) * Real.exp (-(4 / 9) * t)) *
        ENNReal.ofReal smallBoxProb ≤
      ENNReal.ofReal ((1 / 4 : ℝ) * Real.exp (-(4 / 9) * t)) * (gaussianInitMeasure 1 1) B := by
    gcongr
  refine hmulPB.trans' ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by ring_nf; exact le_rfl)

private lemma train_gp_dirac_upper :
    ∃ M_gp : ℝ, 0 ≤ M_gp ∧ ∀ {t : ℝ}, 0 ≤ t →
      TauCeti.wassersteinEDist 2
        (gpTrainLaw Real.sin Real.cos unitDataset1 unitVec1 t)
        (Measure.dirac unitVec1) ^ (2 : ℝ) ≤
      ENNReal.ofReal (M_gp * Real.exp (-2 * t)) := by
  have hΦ := isBoundedLipActivation_sin
  have hlam : symmLamMin (limitingNTKMatrix Real.sin Real.cos unitDataset1) = 1 :=
    symmLamMin_limitingNTKMatrix_sin_singleton
  have hint_gp : Integrable (fun g : EuclideanSpace ℝ (Fin 2) ↦ 2 * ‖g‖ ^ 2 + 2)
      (gpJointInitLaw Real.sin unitDataset1 0) := by
    have hmem : MemLp (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 2
        (gpJointInitLaw Real.sin unitDataset1 0) := by
      rw [gpJointInitLaw_def]; exact IsGaussian.memLp_id _ 2 (by norm_num)
    exact ((memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp hmem).const_mul 2
      |>.add (integrable_const 2)
  refine ⟨max (∫ g, (2 * ‖g‖ ^ 2 + 2) ∂(gpJointInitLaw Real.sin unitDataset1 0)) 0,
    le_max_right _ _, fun {t} ht0 ↦ ?_⟩
  have hdirac := wasserstein_rpow_dirac_right_eq_lintegral (p := 2) one_le_two
    (gpTrainLaw Real.sin Real.cos unitDataset1 unitVec1 t) unitVec1
  rw [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num] at hdirac
  rw [hdirac, ← map_gpTrainSample hΦ unitDataset1 unitVec1 t 0,
    lintegral_map (f := fun z ↦ ENNReal.ofReal (‖z - unitVec1‖ ^ (2 : ℝ)))
      (by fun_prop) (measurable_gpTrainSample _ _ _ _ _)]
  have hpt : ∀ g : EuclideanSpace ℝ (Fin 2),
      ‖gpTrainSample Real.sin Real.cos unitDataset1 unitVec1 t g - unitVec1‖ ^ (2 : ℝ) ≤
        (2 * ‖g‖ ^ 2 + 2) * Real.exp (-2 * t) := fun g ↦ by
    rw [Real.rpow_two, gpTrainSample_sub]
    have hexp := norm_exp_neg_smul_toEuclideanLin_le
      (isSymm_limitingNTKMatrix Real.sin Real.cos unitDataset1) ht0
      ((WithLp.toLp 2 fun i : Fin 1 ↦ g.ofLp i.castSucc) - unitVec1)
    rw [hlam, neg_one_mul] at hexp
    have hgn : ‖(WithLp.toLp 2 fun i : Fin 1 ↦ g.ofLp i.castSucc : EuclideanSpace ℝ (Fin 1)) -
        unitVec1‖ ^ 2 ≤ 2 * ‖g‖ ^ 2 + 2 := by
      have h1 := norm_sub_le
        (WithLp.toLp 2 fun i : Fin 1 ↦ g.ofLp i.castSucc : EuclideanSpace ℝ (Fin 1)) unitVec1
      have h2 : ‖(WithLp.toLp 2 fun i : Fin 1 ↦ g.ofLp i.castSucc :
          EuclideanSpace ℝ (Fin 1))‖ ^ 2 ≤ ‖g‖ ^ 2 := by
        simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, Fin.sum_univ_two,
          Fin.castSucc_zero]; linarith [sq_nonneg (g.ofLp 1)]
      have hy1 : ‖unitVec1‖ ^ 2 = 1 := by simp [EuclideanSpace.real_norm_sq_eq]
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2,
        sq_nonneg (‖(WithLp.toLp 2 fun i : Fin 1 ↦ g.ofLp i.castSucc :
          EuclideanSpace ℝ (Fin 1))‖ - ‖unitVec1‖)]
    refine (pow_le_pow_left₀ (norm_nonneg _) hexp 2).trans ?_
    rw [mul_pow, ← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * -t = -2 * t by push_cast; ring, mul_comm]
    exact mul_le_mul_of_nonneg_right hgn (Real.exp_pos _).le
  refine (lintegral_mono fun g ↦ ENNReal.ofReal_le_ofReal (hpt g)).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (hint_gp.mul_const _)
    (.of_forall fun g ↦ by positivity), integral_mul_const]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)

/-- At `n₀ = 1, n₁ = 1, n = 1, 𝒳₁ = ![![1]], y = ![![1]], (Φ, Φ') = (Real.sin, Real.cos)`, the
limiting NTK has `symmLamMin = 1 > 0`, yet for every `C > 0` there exists `t ≥ 0` at which the
squared `2`-Wasserstein distance between the linearized training trajectory and `gpTrainLaw`
strictly exceeds `C * (t + 1) * exp (-symmLamMin k_∞ * t) / n₁`. -/
theorem prop_main_linear_train_counterexample :
    let 𝒳₁ : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![(1 : ℝ)]
    let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(1 : ℝ)]
    IsBoundedLipActivation Real.sin Real.cos ∧
    0 < symmLamMin (limitingNTKMatrix Real.sin Real.cos 𝒳₁) ∧
    ∀ C : ℝ, 0 < C → ∃ t : ℝ, 0 ≤ t ∧
      ENNReal.ofReal
          (C * (t + 1) * Real.exp (-symmLamMin (limitingNTKMatrix Real.sin Real.cos 𝒳₁) * t) /
            (1 : ℝ)) <
        TauCeti.wassersteinEDist 2
          ((gaussianInitMeasure 1 1).map (fun θ₀ ↦
            linearizedNetVec Real.sin Real.cos 𝒳₁ θ₀
              (linParamFlow Real.sin Real.cos 𝒳₁ y θ₀ t)))
          (gpTrainLaw Real.sin Real.cos 𝒳₁ y t) ^ (2 : ℝ) := by
  intro 𝒳₁ y
  have hlam : symmLamMin (limitingNTKMatrix Real.sin Real.cos 𝒳₁) = 1 :=
    symmLamMin_limitingNTKMatrix_sin_singleton
  refine ⟨isBoundedLipActivation_sin, by linarith, fun C hC ↦ ?_⟩
  obtain ⟨M_gp, hM_gp_nn, hW_gp_all⟩ := train_gp_dirac_upper
  have hp₀_pos : 0 < smallBoxProb := smallBoxProb_pos
  obtain ⟨c₂, hc₂_pos, hc₂_eq⟩ : ∃ c₂ : ℝ, 0 < c₂ ∧
      c₂ = (smallBoxProb / 4) * ((5 / 9 : ℝ) ^ 2 / 2) :=
    ⟨(smallBoxProb / 4) * ((5 / 9 : ℝ) ^ 2 / 2), by positivity, rfl⟩
  obtain ⟨t, ht1, ht_ge⟩ : ∃ t : ℝ, 1 ≤ t ∧
      (2 * C + (2 * C + 2 * M_gp + 1)) / c₂ ≤ t :=
    ⟨max 1 ((2 * C + (2 * C + 2 * M_gp + 1)) / c₂), le_max_left _ _, le_max_right _ _⟩
  have ht0 : 0 ≤ t := by linarith
  refine ⟨t, ht0, ?_⟩
  obtain ⟨hX_meas, hW_lin⟩ := train_lin_dirac_lower ht0
  have hW_gp := hW_gp_all ht0
  have _ : IsProbabilityMeasure ((gaussianInitMeasure 1 1).map (fun θ₀ ↦
      linearizedNetVec Real.sin Real.cos 𝒳₁ θ₀ (linParamFlow Real.sin Real.cos 𝒳₁ y θ₀ t))) :=
    { measure_univ := by rw [Measure.map_apply hX_meas .univ, Set.preimage_univ, measure_univ] }
  by_contra hnot; push Not at hnot
  have htri := wasserstein_two_sq_triangle_le
    ((gaussianInitMeasure 1 1).map (fun θ₀ ↦
      linearizedNetVec Real.sin Real.cos 𝒳₁ θ₀ (linParamFlow Real.sin Real.cos 𝒳₁ y θ₀ t)))
    (gpTrainLaw Real.sin Real.cos 𝒳₁ y t) (Measure.dirac y)
  have hcomb : ENNReal.ofReal ((smallBoxProb / 4) * Real.exp (-(4 / 9) * t)) ≤
      ENNReal.ofReal (2 * (C * (t + 1) * Real.exp (-t)) + 2 * (M_gp * Real.exp (-2 * t))) := by
    refine hW_lin.trans (htri.trans ?_)
    have hnot' : TauCeti.wassersteinEDist 2
        ((gaussianInitMeasure 1 1).map (fun θ₀ ↦
          linearizedNetVec Real.sin Real.cos 𝒳₁ θ₀ (linParamFlow Real.sin Real.cos 𝒳₁ y θ₀ t)))
        (gpTrainLaw Real.sin Real.cos 𝒳₁ y t) ^ (2 : ℝ) ≤
        ENNReal.ofReal (C * (t + 1) * Real.exp (-t)) := by simpa [hlam, div_one] using hnot
    have hsum : 2 * TauCeti.wassersteinEDist 2
          ((gaussianInitMeasure 1 1).map (fun θ₀ ↦
            linearizedNetVec Real.sin Real.cos 𝒳₁ θ₀ (linParamFlow Real.sin Real.cos 𝒳₁ y θ₀ t)))
          (gpTrainLaw Real.sin Real.cos 𝒳₁ y t) ^ (2 : ℝ) +
        2 * TauCeti.wassersteinEDist 2 (gpTrainLaw Real.sin Real.cos 𝒳₁ y t)
          (Measure.dirac y) ^ (2 : ℝ) ≤
        2 * ENNReal.ofReal (C * (t + 1) * Real.exp (-t)) +
          2 * ENNReal.ofReal (M_gp * Real.exp (-2 * t)) := by gcongr
    exact hsum.trans_eq (by
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two,
        ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (by positivity) (by positivity)])
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hcomb
  have hmul := mul_le_mul_of_nonneg_right hcomb (Real.exp_pos t).le
  have hexp1 : Real.exp (-(4 / 9) * t) * Real.exp t = Real.exp ((5 / 9) * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp2 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  have hexp3 : Real.exp (-2 * t) * Real.exp t ≤ 1 := by
    rw [← Real.exp_add, show -2 * t + t = -t by ring]
    exact Real.exp_le_one_iff.mpr (by linarith)
  have hlin_bd : (smallBoxProb / 4) * Real.exp ((5 / 9) * t) ≤
      2 * C * t + (2 * C + 2 * M_gp) := by
    have hrew1 : (smallBoxProb / 4) * Real.exp (-(4 / 9) * t) * Real.exp t =
        (smallBoxProb / 4) * Real.exp ((5 / 9) * t) := by rw [mul_assoc, hexp1]
    have hrew2 : (2 * (C * (t + 1) * Real.exp (-t)) + 2 * (M_gp * Real.exp (-2 * t))) *
        Real.exp t = 2 * C * (t + 1) * (Real.exp (-t) * Real.exp t) +
        2 * M_gp * (Real.exp (-2 * t) * Real.exp t) := by ring
    rw [hrew1, hrew2, hexp2, mul_one] at hmul; nlinarith
  have hquad : c₂ * t ^ 2 ≤ (smallBoxProb / 4) * Real.exp ((5 / 9) * t) := by
    have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ (5 / 9 : ℝ) * t by positivity) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
    have h2 : ((5 / 9 : ℝ) * t) ^ 2 / 2 ≤ Real.exp ((5 / 9) * t) := by linarith
    rw [hc₂_eq]; nlinarith
  have hct : 2 * C + (2 * C + 2 * M_gp + 1) ≤ t * c₂ := (div_le_iff₀ hc₂_pos).mp ht_ge
  nlinarith

private lemma test_gp_dirac_upper :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ {t : ℝ}, 0 ≤ t →
      TauCeti.wassersteinEDist 2
        (gpTestLaw Real.cos (-Real.sin) unitDataset1 unitVec1 t (0 : EuclideanSpace ℝ (Fin 1)))
        (Measure.dirac (0 : ℝ)) ^ (2 : ℝ) ≤
      ENNReal.ofReal M₀ := by
  have hΦ := isBoundedLipActivation_cos
  have hlam : symmLamMin (limitingNTKMatrix Real.cos (-Real.sin) unitDataset1) = 1 :=
    symmLamMin_limitingNTKMatrix_cos_singleton
  have hk_pd : (limitingNTKMatrix Real.cos (-Real.sin) unitDataset1).PosDef :=
    (posDef_iff_symmLamMin_pos (isSymm_limitingNTKMatrix _ _ unitDataset1) le_rfl).mpr (by linarith)
  set x₀ : EuclideanSpace ℝ (Fin 1) := 0
  set B_vec : ℝ := ‖limitingNTKTestVec Real.cos (-Real.sin) x₀ unitDataset1‖
  have hint_gp : Integrable (fun g : EuclideanSpace ℝ (Fin 2) ↦
      2 * (1 + B_vec) ^ 2 * ‖g‖ ^ 2 + 2 * B_vec ^ 2)
      (gpJointInitLaw Real.cos unitDataset1 x₀) := by
    have hmem : MemLp (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 2
        (gpJointInitLaw Real.cos unitDataset1 x₀) := by
      rw [gpJointInitLaw_def]; exact IsGaussian.memLp_id _ 2 (by norm_num)
    exact ((memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp hmem).const_mul _
      |>.add (integrable_const _)
  refine ⟨max (∫ g, (2 * (1 + B_vec) ^ 2 * ‖g‖ ^ 2 + 2 * B_vec ^ 2)
      ∂(gpJointInitLaw Real.cos unitDataset1 x₀)) 0,
    le_max_right _ _, fun {t} ht0 ↦ ?_⟩
  have hdirac := wasserstein_rpow_dirac_right_eq_lintegral (p := 2) one_le_two
    (gpTestLaw Real.cos (-Real.sin) unitDataset1 unitVec1 t x₀) (0 : ℝ)
  rw [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num] at hdirac
  rw [hdirac, ← map_gpTestSample hΦ unitDataset1 unitVec1 t x₀,
    lintegral_map (f := fun z : ℝ ↦ ENNReal.ofReal (‖z - 0‖ ^ (2 : ℝ)))
      (by fun_prop) (measurable_gpTestSample _ _ _ _ _ _)]
  have hpt : ∀ g : EuclideanSpace ℝ (Fin 2),
      ‖gpTestSample Real.cos (-Real.sin) unitDataset1 unitVec1 t x₀ g - 0‖ ^ (2 : ℝ) ≤
        2 * (1 + B_vec) ^ 2 * ‖g‖ ^ 2 + 2 * B_vec ^ 2 := fun g ↦ by
    rw [sub_zero, Real.rpow_two, Real.norm_eq_abs, sq_abs, gpTestSample_def]
    set g₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun i ↦ g.ofLp i.castSucc
    have hg_last : |g.ofLp (Fin.last 1)| ≤ ‖g‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le g (Fin.last 1)
    have hg₀_le : ‖g₀‖ ≤ ‖g‖ := by
      have hsq : ‖g₀‖ ^ 2 ≤ ‖g‖ ^ 2 := by
        simp only [g₀, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, Fin.sum_univ_two,
          Fin.castSucc_zero]; linarith [sq_nonneg (g.ofLp 1)]
      nlinarith [norm_nonneg g₀, norm_nonneg g]
    have hy_norm : ‖unitVec1‖ = 1 := by
      have hsq : ‖unitVec1‖ ^ 2 = 1 := by simp [EuclideanSpace.real_norm_sq_eq]
      nlinarith [norm_nonneg unitVec1]
    have hIt_bd := norm_matrixIt_toEuclideanLin_le_inv hk_pd le_rfl ht0 (g₀ - unitVec1)
    rw [hlam, inv_one, one_mul] at hIt_bd
    have hinner_bd : |⟪limitingNTKTestVec Real.cos (-Real.sin) x₀ unitDataset1,
        Matrix.toEuclideanLin (matrixIt t (limitingNTKMatrix Real.cos (-Real.sin) unitDataset1))
          (g₀ - unitVec1)⟫| ≤ B_vec * (‖g‖ + 1) :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        (hIt_bd.trans ((norm_sub_le g₀ unitVec1).trans (by linarith))) (norm_nonneg _))
    have habs : |g.ofLp (Fin.last 1) - ⟪limitingNTKTestVec Real.cos (-Real.sin) x₀ unitDataset1,
        Matrix.toEuclideanLin (matrixIt t (limitingNTKMatrix Real.cos (-Real.sin) unitDataset1))
          (g₀ - unitVec1)⟫| ≤ (1 + B_vec) * ‖g‖ + B_vec := by
      linarith [abs_sub (g.ofLp (Fin.last 1))
        ⟪limitingNTKTestVec Real.cos (-Real.sin) x₀ unitDataset1,
          Matrix.toEuclideanLin (matrixIt t (limitingNTKMatrix Real.cos (-Real.sin) unitDataset1))
            (g₀ - unitVec1)⟫]
    have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [sq_abs] at hsq
    nlinarith [sq_nonneg ((1 + B_vec) * ‖g‖ - B_vec)]
  refine (lintegral_mono fun g ↦ ENNReal.ofReal_le_ofReal (hpt g)).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hint_gp (.of_forall fun g ↦ by positivity)]
  exact ENNReal.ofReal_le_ofReal (le_max_left _ _)

private noncomputable def dyadicCellConst : ℝ := gaussLowerConst ^ 2 / 3200
private lemma dyadicCellConst_pos : 0 < dyadicCellConst := by
  unfold dyadicCellConst; positivity [gaussLowerConst_pos]

private noncomputable def dyadicScale (k : ℕ) : ℝ := (1 / 8 : ℝ) / (2 : ℝ) ^ (k + 1)
private lemma dyadicScale_pos (k : ℕ) : 0 < dyadicScale k := by unfold dyadicScale; positivity
private lemma dyadicScale_le (k : ℕ) : dyadicScale k ≤ 1 / 16 := by
  unfold dyadicScale
  have hpow : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (k + 1) := pow_le_pow_right₀ one_le_two (by omega)
  exact (div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow).trans_eq (by norm_num)

private lemma test_cell_pointwise_bound {t s : ℝ} (hs_pos : 0 < s) (hs_le : s ≤ 1 / 16)
    (hts : 1 ≤ t * s ^ 2) {θ₀ : ParamSpace 1 1}
    (hw1 : Real.pi / 2 - 2 * s < innerWeights θ₀ 0 0)
    (hw2 : innerWeights θ₀ 0 0 ≤ Real.pi / 2 - s)
    (ha1 : -s ≤ (outerWeights θ₀).ofLp 0) (ha2 : (outerWeights θ₀).ofLp 0 ≤ s) :
    1 / (80 * s) ≤
      linearizedNet Real.cos (-Real.sin) (0 : EuclideanSpace ℝ (Fin 1)) θ₀
        (linParamFlow Real.cos (-Real.sin) unitDataset1 unitVec1 θ₀ t) := by
  have ht0 : 0 ≤ t := by nlinarith [sq_nonneg s]
  obtain ⟨w, hw_eq⟩ : ∃ w, w = innerWeights θ₀ 0 0 := ⟨_, rfl⟩
  obtain ⟨a, ha_eq⟩ : ∃ a, a = (outerWeights θ₀).ofLp 0 := ⟨_, rfl⟩
  obtain ⟨u, hu_eq⟩ : ∃ u, u = Real.pi / 2 - w := ⟨_, rfl⟩
  rw [← hw_eq] at hw1 hw2; rw [← ha_eq] at ha1 ha2
  have hu_lo : s ≤ u := by linarith
  have hu_hi : u < 2 * s := by linarith
  have hcos_eq : Real.cos w = Real.sin u := by
    rw [show w = Real.pi / 2 - u by linarith, Real.cos_pi_div_two_sub]
  have hcos_lb : s / 2 ≤ Real.cos w := by
    rw [hcos_eq]
    have hcube := (Real.sin_gt_sub_cube (hs_pos.trans_le hu_lo)).le
    have hu2 : u ^ 2 ≤ 1 := by nlinarith
    nlinarith [show u ^ 3 = u * u ^ 2 by ring]
  have hcos_ub : Real.cos w ≤ 2 * s := by
    rw [hcos_eq]; exact (Real.sin_le (hs_pos.trans_le hu_lo).le).trans hu_hi.le
  have hcos_pos : 0 < Real.cos w := by linarith
  obtain ⟨κ, hκ_eq⟩ : ∃ κ : ℝ, κ = a ^ 2 * Real.sin w ^ 2 + Real.cos w ^ 2 := ⟨_, rfl⟩
  have hκ_pos : 0 < κ := by rw [hκ_eq]; positivity
  have hκ_ub : κ ≤ 5 * s ^ 2 := by
    have ha2_le : a ^ 2 ≤ s ^ 2 := by nlinarith
    have hc2_le : Real.cos w ^ 2 ≤ 4 * s ^ 2 := by nlinarith
    rw [hκ_eq]; nlinarith [Real.sin_sq_le_one w, sq_nonneg a]
  have hIt_lb : 1 / (10 * s ^ 2) ≤ scalarIt t κ := by
    refine (scalarIt_antitone_right ht0 hκ_ub).trans' ?_
    rw [scalarIt_of_ne_zero t (by positivity)]
    have hexp_le : Real.exp (-(5 * s ^ 2) * t) ≤ 1 / 2 := by
      refine (Real.exp_le_exp.mpr (show -(5 * s ^ 2) * t ≤ -1 by nlinarith)).trans ?_
      rw [Real.exp_neg]
      exact (inv_anti₀ zero_lt_two (by linarith [Real.add_one_le_exp (1 : ℝ)])).trans_eq
        (by norm_num)
    exact (div_le_div_of_nonneg_right (show (1 / 2 : ℝ) ≤ 1 - Real.exp (-(5 * s ^ 2) * t) by
      linarith) (by positivity)).trans' (le_of_eq (by ring))
  have hY_eq : linearizedNet Real.cos (-Real.sin) (0 : EuclideanSpace ℝ (Fin 1)) θ₀
        (linParamFlow Real.cos (-Real.sin) unitDataset1 unitVec1 θ₀ t) =
      a + Real.cos w * scalarIt t κ * (1 - a * Real.cos w) := by
    rw [linearizedNet_linParamFlow]
    have hp_x : preactivation (0 : EuclideanSpace ℝ (Fin 1)) θ₀ 0 = 0 := by
      simp [preactivation_def]
    have hp_1 : preactivation (unitDataset1 0) θ₀ 0 = w := by rw [hw_eq]; simp [preactivation_def]
    have hfx : shallowNet Real.cos (0 : EuclideanSpace ℝ (Fin 1)) θ₀ = a := by
      rw [ha_eq]; simp [shallowNet_def, hp_x]
    have hf1 : shallowNet Real.cos (unitDataset1 0) θ₀ = Real.cos w * a := by
      rw [ha_eq]; simp [shallowNet_def, hp_1]
    have hk_test : (empiricalNTKTestVec Real.cos (-Real.sin)
        (0 : EuclideanSpace ℝ (Fin 1)) unitDataset1 θ₀).ofLp 0 = Real.cos w := by
      rw [empiricalNTKTestVec_ofLp_apply, empiricalNTK_eq_sum]; simp [hp_x, hp_1]
    have hk_mat : empiricalNTKMatrix Real.cos (-Real.sin) unitDataset1 θ₀ 0 0 = κ := by
      rw [empiricalNTKMatrix_apply, empiricalNTK_eq_sum]
      simp only [unitDataset1, unitVec1, Matrix.cons_val_zero, mul_one, Fin.sum_univ_one, hp_1,
        Pi.neg_apply, neg_mul_neg, Nat.cast_one, inv_one, one_mul, hκ_eq, ← ha_eq]
      ring
    have hmatIt := matrixIt_fin_one t
      (isSymm_empiricalNTKMatrix Real.cos (-Real.sin) unitDataset1 θ₀)
    rw [hk_mat] at hmatIt; rw [hfx]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_one, hk_test,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, hmatIt,
      WithLp.ofLp_sub, Pi.sub_apply, shallowNetVec_ofLp_apply, hf1, unitVec1,
      Matrix.cons_val_zero]
    ring
  have h1_sub : 1 / 2 ≤ 1 - a * Real.cos w := by nlinarith
  have hterm_lb : 1 / (40 * s) ≤ Real.cos w * scalarIt t κ * (1 - a * Real.cos w) := by
    have h12 : (s / 2) * (1 / (10 * s ^ 2)) ≤ Real.cos w * scalarIt t κ :=
      mul_le_mul hcos_lb hIt_lb (by positivity) hcos_pos.le
    refine (mul_le_mul h12 h1_sub (by norm_num)
      (mul_nonneg hcos_pos.le (scalarIt_nonneg ht0 κ))).trans' (le_of_eq ?_)
    field_simp [hs_pos.ne']; ring
  have ha_small : s ≤ 1 / (80 * s) := by rw [le_div_iff₀ (by positivity)]; nlinarith
  rw [hY_eq]; linarith [show 1 / (40 * s) = 2 * (1 / (80 * s)) by ring]

private lemma test_lin_dirac_dyadic_lower (K : ℕ) {t : ℝ} (ht_ge : (8 * (2 : ℝ) ^ K) ^ 2 ≤ t) :
    let Y_lin : ParamSpace 1 1 → ℝ := fun θ₀ ↦
      linearizedNet Real.cos (-Real.sin) (0 : EuclideanSpace ℝ (Fin 1)) θ₀
        (linParamFlow Real.cos (-Real.sin) unitDataset1 unitVec1 θ₀ t)
    Measurable Y_lin ∧
    ENNReal.ofReal ((K : ℝ) * dyadicCellConst) ≤
      TauCeti.wassersteinEDist 2 ((gaussianInitMeasure 1 1).map Y_lin)
        (Measure.dirac (0 : ℝ)) ^ (2 : ℝ) := by
  intro Y_lin
  have hΦ := isBoundedLipActivation_cos
  have hY_meas : Measurable Y_lin := by
    have hc : Continuous (fun p : ParamSpace 1 1 × ParamSpace 1 1 ↦
        linearizedNet Real.cos (-Real.sin) (0 : EuclideanSpace ℝ (Fin 1)) p.1 p.2) := by
      simp only [linearizedNet_def]
      exact ((continuous_shallowNet hΦ.continuous 0).comp continuous_fst).add
        (((continuous_shallowNetGrad hΦ.continuous hΦ.continuous_deriv 0).comp
          continuous_fst).inner (continuous_snd.sub continuous_fst))
    exact hc.measurable.comp (measurable_id.prodMk
      (measurable_linParamFlow_init hΦ.continuous hΦ.continuous_deriv unitDataset1 unitVec1 t))
  have _ : IsProbabilityMeasure ((gaussianInitMeasure 1 1).map Y_lin) :=
    { measure_univ := by rw [Measure.map_apply hY_meas .univ, Set.preimage_univ, measure_univ] }
  refine ⟨hY_meas, ?_⟩
  let rect : ℕ → Set (ℝ × ℝ) := fun k ↦
    Set.Ioc (Real.pi / 2 - 2 * dyadicScale k) (Real.pi / 2 - dyadicScale k) ×ˢ
      Set.Icc (-dyadicScale k) (dyadicScale k)
  let S_k : ℕ → Set (ParamSpace 1 1) := fun k ↦ paramPairProj ⁻¹' rect k
  have hS_meas : ∀ k, MeasurableSet (S_k k) := fun k ↦
    (measurableSet_Ioc.prod measurableSet_Icc).preimage measurable_paramPairProj
  have hscale_mono : ∀ {j k : ℕ}, j < k → 2 * dyadicScale k ≤ dyadicScale j := fun {j k} hjk ↦ by
    unfold dyadicScale
    rw [show 2 * ((1 / 8 : ℝ) / (2 : ℝ) ^ (k + 1)) = (1 / 8 : ℝ) / (2 : ℝ) ^ k by
      rw [pow_succ]; field_simp]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_right₀ one_le_two (by omega))
  have hS_disj : Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ) S_k := by
    intro j _ k _ hjk; change Disjoint (S_k j) (S_k k); rw [Set.disjoint_iff]
    rintro θ₀ ⟨⟨⟨hwj1, hwj2⟩, _⟩, ⟨⟨hwk1, hwk2⟩, _⟩⟩
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · linarith [hscale_mono hlt]
    · linarith [hscale_mono hgt]
  have hdirac := wasserstein_rpow_dirac_right_eq_lintegral (p := 2) one_le_two
    ((gaussianInitMeasure 1 1).map Y_lin) (0 : ℝ)
  rw [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num] at hdirac
  rw [hdirac, lintegral_map (f := fun z : ℝ ↦ ENNReal.ofReal (‖z - 0‖ ^ (2 : ℝ)))
    (by fun_prop) hY_meas]
  have hcell : ∀ k ∈ Finset.range K, ENNReal.ofReal dyadicCellConst ≤
      ∫⁻ θ₀ in S_k k, ENNReal.ofReal (‖Y_lin θ₀ - 0‖ ^ (2 : ℝ)) ∂(gaussianInitMeasure 1 1) := by
    intro k hk
    have hk_lt : k < K := Finset.mem_range.mp hk
    have hs_pos : 0 < dyadicScale k := dyadicScale_pos k
    have hs_le : dyadicScale k ≤ 1 / 16 := dyadicScale_le k
    have htu_ge : 1 ≤ t * (dyadicScale k) ^ 2 := by
      have h1 : 1 ≤ 8 * (2 : ℝ) ^ K * dyadicScale k := by
        unfold dyadicScale
        exact ((one_le_div (by positivity)).mpr
          (pow_le_pow_right₀ one_le_two (by omega) : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ K)).trans_eq
          (by ring)
      have hsq := pow_le_pow_left₀ zero_le_one h1 2
      rw [one_pow, mul_pow] at hsq
      exact hsq.trans (mul_le_mul_of_nonneg_right ht_ge (sq_nonneg _))
    have hpt : ∀ θ₀ ∈ S_k k,
        ENNReal.ofReal (1 / (6400 * (dyadicScale k) ^ 2)) ≤
          ENNReal.ofReal (‖Y_lin θ₀ - 0‖ ^ (2 : ℝ)) := fun θ₀ hθ₀ ↦ by
      rcases hθ₀ with ⟨⟨hw1, hw2⟩, ⟨ha1, ha2⟩⟩
      have hY_lb := test_cell_pointwise_bound hs_pos hs_le htu_ge hw1 hw2 ha1 ha2
      refine ENNReal.ofReal_le_ofReal ?_
      rw [sub_zero, Real.rpow_two, Real.norm_eq_abs, sq_abs]
      exact (pow_le_pow_left₀ (by positivity) hY_lb 2).trans'
        (le_of_eq (by field_simp [hs_pos.ne']; ring))
    have hP_Sk : ENNReal.ofReal (2 * gaussLowerConst ^ 2 * (dyadicScale k) ^ 2) ≤
        (gaussianInitMeasure 1 1) (S_k k) := by
      rw [show (gaussianInitMeasure 1 1) (S_k k) =
          ((gaussianReal 0 1).prod (gaussianReal 0 1)) (rect k) by
        rw [← map_paramPairProj_gaussianInitMeasure,
          Measure.map_apply measurable_paramPairProj (measurableSet_Ioc.prod measurableSet_Icc)],
        Measure.prod_prod]
      have hpi3 : 3 < Real.pi := Real.pi_gt_three
      have hpi4 : Real.pi < 4 := Real.pi_lt_four
      have hI1 : ENNReal.ofReal (gaussLowerConst * dyadicScale k) ≤
          (gaussianReal 0 1)
            (Set.Ioc (Real.pi / 2 - 2 * dyadicScale k) (Real.pi / 2 - dyadicScale k)) := by
        refine (gaussianReal_ge_mul_volume measurableSet_Ioc
          (fun z hz ↦ ⟨by linarith [hz.1], by linarith [hz.2]⟩)).trans' ?_
        rw [Real.volume_Ioc, ← ENNReal.ofReal_mul gaussLowerConst_pos.le]
        exact ENNReal.ofReal_le_ofReal (by ring_nf; exact le_rfl)
      have hI2 : ENNReal.ofReal (gaussLowerConst * (2 * dyadicScale k)) ≤
          (gaussianReal 0 1) (Set.Icc (-dyadicScale k) (dyadicScale k)) := by
        refine (gaussianReal_ge_mul_volume measurableSet_Icc
          (fun z hz ↦ ⟨by linarith [hz.1], by linarith [hz.2]⟩)).trans' ?_
        rw [Real.volume_Icc, ← ENNReal.ofReal_mul gaussLowerConst_pos.le]
        exact ENNReal.ofReal_le_ofReal (by ring_nf; exact le_rfl)
      have hprod12 : ENNReal.ofReal (gaussLowerConst * dyadicScale k) *
            ENNReal.ofReal (gaussLowerConst * (2 * dyadicScale k)) ≤
          (gaussianReal 0 1)
            (Set.Ioc (Real.pi / 2 - 2 * dyadicScale k) (Real.pi / 2 - dyadicScale k)) *
            (gaussianReal 0 1) (Set.Icc (-dyadicScale k) (dyadicScale k)) := by gcongr
      exact hprod12.trans' (by
        rw [← ENNReal.ofReal_mul (by positivity [gaussLowerConst_pos])]
        exact ENNReal.ofReal_le_ofReal (by ring_nf; exact le_rfl))
    have hset : ∫⁻ _ in S_k k, ENNReal.ofReal (1 / (6400 * (dyadicScale k) ^ 2))
          ∂(gaussianInitMeasure 1 1) ≤
        ∫⁻ θ₀ in S_k k, ENNReal.ofReal (‖Y_lin θ₀ - 0‖ ^ (2 : ℝ)) ∂(gaussianInitMeasure 1 1) :=
      setLIntegral_mono' (hS_meas k) hpt
    rw [setLIntegral_const] at hset
    have hmulSk : ENNReal.ofReal (1 / (6400 * (dyadicScale k) ^ 2)) *
          ENNReal.ofReal (2 * gaussLowerConst ^ 2 * (dyadicScale k) ^ 2) ≤
        ENNReal.ofReal (1 / (6400 * (dyadicScale k) ^ 2)) *
          (gaussianInitMeasure 1 1) (S_k k) := by gcongr
    refine hset.trans' (hmulSk.trans' ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal
      (le_of_eq (by unfold dyadicCellConst; field_simp [hs_pos.ne']; ring))
  have hunion : ∑ k ∈ Finset.range K,
        ∫⁻ θ₀ in S_k k, ENNReal.ofReal (‖Y_lin θ₀ - 0‖ ^ (2 : ℝ)) ∂(gaussianInitMeasure 1 1) ≤
      ∫⁻ θ₀, ENNReal.ofReal (‖Y_lin θ₀ - 0‖ ^ (2 : ℝ)) ∂(gaussianInitMeasure 1 1) :=
    (lintegral_biUnion_finset hS_disj (fun k _ ↦ hS_meas k)
      (fun θ₀ ↦ ENNReal.ofReal (‖Y_lin θ₀ - 0‖ ^ (2 : ℝ)))).symm.trans_le
      (setLIntegral_le_lintegral _ _)
  refine hunion.trans' ((Finset.sum_le_sum hcell).trans' ?_)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg K), ENNReal.ofReal_natCast]

/-- At `n₀ = 1, n₁ = 1, n = 1, 𝒳₁ = ![![1]], x = 0, y = ![![1]], (Φ, Φ') = (Real.cos, -Real.sin)`,
the limiting NTK has `symmLamMin = 1 > 0`, yet for every `C_bar > 0` and `D_bar > 0` there exists
`t ≥ 0` at which the squared `2`-Wasserstein distance between the linearized test output and
`gpTestLaw` strictly exceeds `(C_bar + D_bar * (t + 1) * exp (-symmLamMin k_∞ * t)) / n₁`. -/
theorem prop_main_linear_test_counterexample :
    let 𝒳₁ : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![(1 : ℝ)]
    let x : EuclideanSpace ℝ (Fin 1) := 0
    let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(1 : ℝ)]
    IsBoundedLipActivation Real.cos (-Real.sin) ∧
    0 < symmLamMin (limitingNTKMatrix Real.cos (-Real.sin) 𝒳₁) ∧
    ∀ C_bar D_bar : ℝ, 0 < C_bar → 0 < D_bar → ∃ t : ℝ, 0 ≤ t ∧
      ENNReal.ofReal
          ((C_bar + D_bar * (t + 1) *
            Real.exp (-symmLamMin (limitingNTKMatrix Real.cos (-Real.sin) 𝒳₁) * t)) / (1 : ℝ)) <
        TauCeti.wassersteinEDist 2
          ((gaussianInitMeasure 1 1).map (fun θ₀ ↦
            linearizedNet Real.cos (-Real.sin) x θ₀
              (linParamFlow Real.cos (-Real.sin) 𝒳₁ y θ₀ t)))
          (gpTestLaw Real.cos (-Real.sin) 𝒳₁ y t x) ^ (2 : ℝ) := by
  intro 𝒳₁ x y
  have hlam : symmLamMin (limitingNTKMatrix Real.cos (-Real.sin) 𝒳₁) = 1 :=
    symmLamMin_limitingNTKMatrix_cos_singleton
  refine ⟨isBoundedLipActivation_cos, by linarith, fun C_bar D_bar hC hD ↦ ?_⟩
  obtain ⟨M₀, hM₀_nn, hW_gp_all⟩ := test_gp_dirac_upper
  have hc_pos : 0 < dyadicCellConst := dyadicCellConst_pos
  obtain ⟨K, hK_gt⟩ : ∃ K : ℕ, 2 * (C_bar + D_bar) + 2 * M₀ < (K : ℝ) * dyadicCellConst := by
    let K₀ := Nat.ceil ((2 * (C_bar + D_bar) + 2 * M₀ + 1) / dyadicCellConst) + 1
    refine ⟨K₀, ?_⟩
    have h1 : (2 * (C_bar + D_bar) + 2 * M₀ + 1) / dyadicCellConst ≤
        (Nat.ceil ((2 * (C_bar + D_bar) + 2 * M₀ + 1) / dyadicCellConst) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil ((2 * (C_bar + D_bar) + 2 * M₀ + 1) / dyadicCellConst) : ℝ) + 1 =
        (K₀ : ℝ) := by exact_mod_cast rfl
    have h3 : (2 * (C_bar + D_bar) + 2 * M₀ + 1) / dyadicCellConst < (K₀ : ℝ) := by linarith
    rw [div_lt_iff₀ hc_pos] at h3; linarith
  obtain ⟨t, ht_ge⟩ : ∃ t : ℝ, (8 * (2 : ℝ) ^ K) ^ 2 ≤ t := ⟨(8 * (2 : ℝ) ^ K) ^ 2, le_rfl⟩
  have ht0 : 0 ≤ t := (sq_nonneg _).trans ht_ge
  refine ⟨t, ht0, ?_⟩
  obtain ⟨hY_meas, hW_lin⟩ := test_lin_dirac_dyadic_lower K ht_ge
  have hW_gp := hW_gp_all ht0
  have _ : IsProbabilityMeasure ((gaussianInitMeasure 1 1).map (fun θ₀ ↦
      linearizedNet Real.cos (-Real.sin) x θ₀ (linParamFlow Real.cos (-Real.sin) 𝒳₁ y θ₀ t))) :=
    { measure_univ := by rw [Measure.map_apply hY_meas .univ, Set.preimage_univ, measure_univ] }
  by_contra hnot; push Not at hnot
  have htri := wasserstein_two_sq_triangle_le
    ((gaussianInitMeasure 1 1).map (fun θ₀ ↦
      linearizedNet Real.cos (-Real.sin) x θ₀ (linParamFlow Real.cos (-Real.sin) 𝒳₁ y θ₀ t)))
    (gpTestLaw Real.cos (-Real.sin) 𝒳₁ y t x) (Measure.dirac (0 : ℝ))
  have hrhs_le : (C_bar + D_bar * (t + 1) * Real.exp (-1 * t)) / (1 : ℝ) ≤ C_bar + D_bar := by
    rw [div_one, neg_one_mul]
    have hte : (t + 1) * Real.exp (-t) ≤ 1 :=
      (mul_le_mul_of_nonneg_right (Real.add_one_le_exp t) (Real.exp_pos (-t)).le).trans_eq
        (by rw [← Real.exp_add]; simp)
    nlinarith
  have hcomb : ENNReal.ofReal ((K : ℝ) * dyadicCellConst) ≤
      ENNReal.ofReal (2 * (C_bar + D_bar) + 2 * M₀) := by
    refine hW_lin.trans (htri.trans ?_)
    have hnot' : TauCeti.wassersteinEDist 2
        ((gaussianInitMeasure 1 1).map (fun θ₀ ↦
          linearizedNet Real.cos (-Real.sin) x θ₀ (linParamFlow Real.cos (-Real.sin) 𝒳₁ y θ₀ t)))
        (gpTestLaw Real.cos (-Real.sin) 𝒳₁ y t x) ^ (2 : ℝ) ≤
        ENNReal.ofReal (C_bar + D_bar) :=
      hnot.trans (by rw [hlam]; exact ENNReal.ofReal_le_ofReal hrhs_le)
    have hsum : 2 * TauCeti.wassersteinEDist 2
          ((gaussianInitMeasure 1 1).map (fun θ₀ ↦
            linearizedNet Real.cos (-Real.sin) x θ₀
              (linParamFlow Real.cos (-Real.sin) 𝒳₁ y θ₀ t)))
          (gpTestLaw Real.cos (-Real.sin) 𝒳₁ y t x) ^ (2 : ℝ) +
        2 * TauCeti.wassersteinEDist 2 (gpTestLaw Real.cos (-Real.sin) 𝒳₁ y t x)
          (Measure.dirac (0 : ℝ)) ^ (2 : ℝ) ≤
        2 * ENNReal.ofReal (C_bar + D_bar) + 2 * ENNReal.ofReal M₀ := by gcongr
    exact hsum.trans_eq (by
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two,
        ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (by positivity) (by positivity)])
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hcomb
  linarith

end WassersteinCounterexamples

end Papers.arxiv_2509_24544
