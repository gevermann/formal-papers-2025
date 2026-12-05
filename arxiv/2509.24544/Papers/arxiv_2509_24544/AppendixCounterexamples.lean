module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eloy Mosig, Andrea Agazzi, Dario Trevisan,
   "Quantitative convergence of trained single layer neural networks to Gaussian processes",
   arXiv:2509.24544 (v3), https://arxiv.org/abs/2509.24544. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_24544.Counterexamples
public import Papers.arxiv_2509_24544.InitMoments
public import Papers.arxiv_2509_24544.KernelMoments
public import Papers.arxiv_2509_24544.PolynomialBounds

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Support

/-!
# Appendix Initialization and Polynomial-Bound Counterexamples

Genuine-carrier counterexamples under all standing assumptions (`IsBoundedLipActivation` and
`0 < symmLamMin (limitingNTKMatrix ...)`) documenting statement adjustments in the auxiliary
initialization and polynomial-bound results of `arXiv:2509.24544v3` (plus a historical `v1` remark
for Proposition B.4) under standard Lean axioms.

## Main declarations

- `poly_bounds_testTrainDiff_counterexample`: positive-time, positive-`gaussianInitMeasure`-measure
  refutation of bounding the nonlinear test-to-train squared discrepancy solely via the
  matrix-vector product `(innerWeights θ₀).mulVec (outerWeights θ₀).ofLp` at `t → 0⁺`.
- `trevisan_preact_cov_missing_abs_counterexample`: refutation of omitting `|φ 0|` in the Lipschitz
  constant prefactor `(funcLipConst φ + φ 0) ^ 2` for the empirical preactivation covariance
  `1`-Wasserstein bound (`φ z = |z| - 1`).
- `trevisan_output_tensorSq_missing_abs_counterexample`: refutation of omitting `|φ 0|` in the
  Lipschitz constant prefactor `(funcLipConst φ + φ 0) ^ 2` for the network output tensor-square
  `1`-Wasserstein bound (`φ z = |z| - 1`).
- `prop_kernelp_hidden_nngp_counterexample`: historical `arXiv:2509.24544v1` remark (already
  corrected in `v3` to `k̃₁₁ - 𝒦̃ = 0`) showing that identifying `hiddenEmpiricalKernel` diagonal
  entries with `nngpKernel` gives `𝔼[|k̃₁₁(0, 0) - 𝒦(0, 0)|^1] = 1 ≠ 0` for `Real.cos`.
- `prop_kernelbound_l1_counterexample`: refutation of the exact `L¹` equality
  `𝔼[|k(x, x')|] = ‖Φ‖_∞^2` (`0 ≠ 1` at `x = x' = 0` for `Real.sin`).

## Source correspondence

- `versione_finale.tex` (`arXiv:2509.24544v3`):
  - Theorem B.3 (second display):
    `trevisan_preact_cov_missing_abs_counterexample` and
    `trevisan_output_tensorSq_missing_abs_counterexample` show that `φ(z) = |z| - 1` has
    `funcLipConst φ + φ 0 = 0` while both `1`-Wasserstein distances are strictly positive.
  - Proposition B.4 (historical `arXiv:2509.24544v1` remark; corrected in `v3` to
    `k̃₁₁ - 𝒦̃ = 0`):
    `prop_kernelp_hidden_nngp_counterexample` shows that `k̃₁₁(0, 0) = 0` whereas
    `𝒦(0, 0) = 1` for `(Real.cos, -Real.sin)`, so `𝔼[|k̃₁₁ - 𝒦|^1] = 1 ≠ 0`.
  - Proposition B.6:
    `prop_kernelbound_l1_counterexample` shows that `k(0, 0) = 0` identically for
    `(Real.sin, Real.cos)` while `‖Real.sin‖_∞^2 = 1`.
  - Theorem B.10 (first display):
    `poly_bounds_testTrainDiff_counterexample` shows that for every `A₀, …, A₅ : ℝ` there exists
    `t > 0` at which the `θ₀^{(0)} θ₀^{(1)}` polynomial bound fails on a positive-probability set
    under `gaussianInitMeasure 1 2`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Matrix Set Topology WithLp
open scoped ENNReal Matrix.Norms.Frobenius NNReal RealInnerProductSpace

namespace Papers.arxiv_2509_24544

/-! ### 1. Positive-Time Polynomial Test-Train Discrepancy Counterexample -/

section PolyBoundsCounterexample

/-- At `n₀ = 1, n₁ = 2, n = 1, (Φ, Φ') = (Real.cos, -Real.sin), 𝒳₁ = ![0], x = ![Real.pi], y = 0`,
the limiting NTK matrix has `symmLamMin = 1 > 0`, yet for every choice of constants
`A₀, A₁, A₂, A₃, A₄, A₅ : ℝ` there exists a training time `t > 0` at which the `gaussianInitMeasure`
almost-everywhere polynomial upper bound with leading term `‖θ₀^{(0)} θ₀^{(1)}‖ ^ 2` fails. -/
theorem poly_bounds_testTrainDiff_counterexample :
    let 𝒳₁ : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![Real.pi]
    let y : EuclideanSpace ℝ (Fin 1) := 0
    IsBoundedLipActivation Real.cos (-Real.sin) ∧
    0 < symmLamMin (limitingNTKMatrix Real.cos (-Real.sin) 𝒳₁) ∧
    ∀ A₀ A₁ A₂ A₃ A₄ A₅ : ℝ, ∃ t : ℝ, 0 < t ∧
      ¬ (∀ᵐ θ₀ ∂(gaussianInitMeasure 1 2),
        ‖testTrainDiffVec
            (shallowNet Real.cos x (paramFlow Real.cos (-Real.sin) 𝒳₁ y θ₀ t))
            (shallowNetVec Real.cos 𝒳₁ (paramFlow Real.cos (-Real.sin) 𝒳₁ y θ₀ t))‖ ^ 2 ≤
          A₀ / (1 : ℝ) *
            ‖(WithLp.toLp 2 ((innerWeights θ₀).mulVec (outerWeights θ₀).ofLp) :
              EuclideanSpace ℝ (Fin 1))‖ ^ 2 +
          A₁ * t ^ 2 / ((1 : ℝ) * 2) * ‖innerWeights θ₀‖ ^ 2 *
            ‖shallowNetVec Real.cos 𝒳₁ θ₀ - y‖ ^ 2 +
          A₂ * ‖outerWeights θ₀‖ ^ 2 * t ^ 4 / ((2 : ℝ) ^ 2 * 1) *
            ‖shallowNetVec Real.cos 𝒳₁ θ₀ - y‖ ^ 4 +
          A₃ * t ^ 6 / ((2 : ℝ) ^ 2 * 1) * ‖shallowNetVec Real.cos 𝒳₁ θ₀ - y‖ ^ 6 +
          A₄ * t ^ 2 / ((2 : ℝ) * 1) * ‖outerWeights θ₀‖ ^ 4 *
            ‖shallowNetVec Real.cos 𝒳₁ θ₀ - y‖ ^ 2 +
          A₅ * t ^ 4 * ‖outerWeights θ₀‖ ^ 2 / ((2 : ℝ) ^ 2 * 1) *
            ‖shallowNetVec Real.cos 𝒳₁ θ₀ - y‖ ^ 4) := by
  intro 𝒳₁ x y
  have hΦ := isBoundedLipActivation_cos
  have hlam : symmLamMin (limitingNTKMatrix Real.cos (-Real.sin) 𝒳₁) = 1 :=
    symmLamMin_limitingNTKMatrix_cos_zero_singleton
  refine ⟨hΦ, by linarith, fun A₀ A₁ A₂ A₃ A₄ A₅ ↦ ?_⟩
  let θStar : ParamSpace 1 2 :=
    mkParams (Matrix.of fun _ v ↦ if v = 0 then (1 : ℝ) else -1) (WithLp.toLp 2 ![(1 : ℝ), 1])
  let diffSq : ParamSpace 1 2 → ℝ := fun θ ↦
    ‖testTrainDiffVec (shallowNet Real.cos x θ) (shallowNetVec Real.cos 𝒳₁ θ)‖ ^ 2
  have hdiffSq_eq : ∀ θ : ParamSpace 1 2,
      diffSq θ = (shallowNet Real.cos x θ - shallowNet Real.cos (𝒳₁ 0) θ) ^ 2 := fun θ ↦ by
    dsimp only [diffSq]
    rw [norm_testTrainDiffVec_sq, Fin.sum_univ_one, shallowNetVec_ofLp_apply]
  have hdiffSq_cont : Continuous diffSq := by
    rw [funext hdiffSq_eq]
    exact ((continuous_shallowNet hΦ.continuous x).sub
      (continuous_shallowNet hΦ.continuous (𝒳₁ 0))).pow 2
  let lhsFn : ParamSpace 1 2 → ℝ → ℝ := fun θ₀ t ↦
    diffSq (paramFlow Real.cos (-Real.sin) 𝒳₁ y θ₀ t)
  let rhsFn : ParamSpace 1 2 → ℝ → ℝ := fun θ₀ t ↦
    A₀ / (1 : ℝ) *
      ‖(WithLp.toLp 2 ((innerWeights θ₀).mulVec (outerWeights θ₀).ofLp) :
        EuclideanSpace ℝ (Fin 1))‖ ^ 2 +
    A₁ * t ^ 2 / ((1 : ℝ) * 2) * ‖innerWeights θ₀‖ ^ 2 *
      ‖shallowNetVec Real.cos 𝒳₁ θ₀ - y‖ ^ 2 +
    A₂ * ‖outerWeights θ₀‖ ^ 2 * t ^ 4 / ((2 : ℝ) ^ 2 * 1) *
      ‖shallowNetVec Real.cos 𝒳₁ θ₀ - y‖ ^ 4 +
    A₃ * t ^ 6 / ((2 : ℝ) ^ 2 * 1) * ‖shallowNetVec Real.cos 𝒳₁ θ₀ - y‖ ^ 6 +
    A₄ * t ^ 2 / ((2 : ℝ) * 1) * ‖outerWeights θ₀‖ ^ 4 *
      ‖shallowNetVec Real.cos 𝒳₁ θ₀ - y‖ ^ 2 +
    A₅ * t ^ 4 * ‖outerWeights θ₀‖ ^ 2 / ((2 : ℝ) ^ 2 * 1) *
      ‖shallowNetVec Real.cos 𝒳₁ θ₀ - y‖ ^ 4
  have hmulVec_sq : ∀ θ₀ : ParamSpace 1 2,
      ‖(WithLp.toLp 2 ((innerWeights θ₀).mulVec (outerWeights θ₀).ofLp) :
        EuclideanSpace ℝ (Fin 1))‖ ^ 2 =
        (innerWeights θ₀ 0 0 * (outerWeights θ₀).ofLp 0 +
          innerWeights θ₀ 0 1 * (outerWeights θ₀).ofLp 1) ^ 2 := fun θ₀ ↦ by
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Matrix.mulVec, dotProduct]
  have hlhs0 : lhsFn θStar 0 = 8 := by
    dsimp only [lhsFn]
    rw [paramFlow_zero, hdiffSq_eq]
    have hpx0 : preactivation x θStar 0 = Real.pi := by simp [x, θStar, preactivation_def]
    have hpx1 : preactivation x θStar 1 = -Real.pi := by simp [x, θStar, preactivation_def]
    have hp0 : ∀ v : Fin 2, preactivation (𝒳₁ 0) θStar v = 0 := fun v ↦ by
      simp [𝒳₁, θStar, preactivation_def]
    have hfx : shallowNet Real.cos x θStar = -2 * (Real.sqrt 2)⁻¹ := by
      rw [shallowNet_def, Fin.sum_univ_two, hpx0, hpx1, Real.cos_neg, Real.cos_pi]
      simp [θStar]; ring
    have hf0 : shallowNet Real.cos (𝒳₁ 0) θStar = 2 * (Real.sqrt 2)⁻¹ := by
      rw [shallowNet_def, Fin.sum_univ_two, hp0 0, hp0 1, Real.cos_zero]
      simp [θStar]; ring
    rw [hfx, hf0, show (-2 * (Real.sqrt 2)⁻¹ - 2 * (Real.sqrt 2)⁻¹) ^ 2 =
        16 * ((Real.sqrt 2)⁻¹) ^ 2 by ring, inv_pow, Real.sq_sqrt zero_le_two]
    norm_num
  have hrhs0 : rhsFn θStar 0 = 0 := by
    dsimp only [rhsFn]
    rw [hmulVec_sq]
    simp [θStar]
  have htime_cont : ContinuousWithinAt (fun s ↦ lhsFn θStar s - rhsFn θStar s) (Ici 0) 0 := by
    have h1 : ContinuousWithinAt (lhsFn θStar) (Ici 0) 0 :=
      hdiffSq_cont.continuousAt.comp_continuousWithinAt
        (continuousOn_paramFlow hΦ 𝒳₁ y θStar 0 le_rfl)
    have h2 : Continuous (rhsFn θStar) := by dsimp only [rhsFn]; fun_prop
    exact h1.sub h2.continuousWithinAt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp htime_cont 4 (by norm_num)
  let t : ℝ := δ / 2
  have ht_pos : 0 < t := half_pos hδ_pos
  have ht_dist : dist (lhsFn θStar t - rhsFn θStar t) (lhsFn θStar 0 - rhsFn θStar 0) < 4 :=
    hδ ht_pos.le (by rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]; dsimp only [t]; linarith)
  rw [hlhs0, hrhs0, sub_zero, Real.dist_eq] at ht_dist
  have ht_strict : rhsFn θStar t < lhsFn θStar t := by linarith [(abs_lt.mp ht_dist).1]
  refine ⟨t, ht_pos, fun hae ↦ ?_⟩
  have hcont_lhs_init : Continuous (fun θ₀ : ParamSpace 1 2 ↦ lhsFn θ₀ t) :=
    hdiffSq_cont.comp (continuous_paramFlow_init hΦ 𝒳₁ y ht_pos.le)
  have hcont_mulVec : Continuous (fun θ₀ : ParamSpace 1 2 ↦
      ‖(WithLp.toLp 2 ((innerWeights θ₀).mulVec (outerWeights θ₀).ofLp) :
        EuclideanSpace ℝ (Fin 1))‖ ^ 2) := by
    rw [funext hmulVec_sq]
    have hi0 := ((continuous_apply (0 : Fin 2)).comp ((continuous_apply (0 : Fin 1)).comp
      (continuous_innerWeights (n₀ := 1) (n₁ := 2))))
    have hi1 := ((continuous_apply (1 : Fin 2)).comp ((continuous_apply (0 : Fin 1)).comp
      (continuous_innerWeights (n₀ := 1) (n₁ := 2))))
    have ho0 := ((continuous_apply (0 : Fin 2)).comp (PiLp.continuous_ofLp 2 _)).comp
      (continuous_outerWeights (n₀ := 1) (n₁ := 2))
    have ho1 := ((continuous_apply (1 : Fin 2)).comp (PiLp.continuous_ofLp 2 _)).comp
      (continuous_outerWeights (n₀ := 1) (n₁ := 2))
    exact ((hi0.mul ho0).add (hi1.mul ho1)).pow 2
  have hcont_res : Continuous (fun θ₀ : ParamSpace 1 2 ↦
      ‖shallowNetVec Real.cos 𝒳₁ θ₀ - y‖) :=
    ((continuous_shallowNetVec hΦ.continuous 𝒳₁).sub continuous_const).norm
  have hcont_rhs_init : Continuous (fun θ₀ : ParamSpace 1 2 ↦ rhsFn θ₀ t) := by
    dsimp only [rhsFn]
    have h_in : Continuous (fun θ₀ : ParamSpace 1 2 ↦ ‖innerWeights θ₀‖) :=
      continuous_innerWeights.norm
    have h_out : Continuous (fun θ₀ : ParamSpace 1 2 ↦ ‖outerWeights θ₀‖) :=
      continuous_outerWeights.norm
    fun_prop
  have hclosed : IsClosed {θ₀ : ParamSpace 1 2 | lhsFn θ₀ t ≤ rhsFn θ₀ t} :=
    isClosed_le hcont_lhs_init hcont_rhs_init
  have hsupp := Measure.support_subset_of_isClosed hclosed hae
  rw [gaussianInitMeasure_def, TauCeti.Probability.support_stdGaussian] at hsupp
  exact ht_strict.not_ge (hsupp (Set.mem_univ θStar))

end PolyBoundsCounterexample

/-! ### 2. Missing Absolute-Value Wasserstein Counterexamples (`φ(z) = |z| - 1`) -/

section TrevisanMissingAbsCounterexamples

private lemma lipschitzWith_abs_sub_one : LipschitzWith 1 (fun z : ℝ ↦ |z| - 1) :=
  LipschitzWith.of_dist_le_mul fun a b ↦ by
    simpa only [NNReal.coe_one, one_mul, Real.dist_eq, sub_sub_sub_cancel_right] using
      abs_abs_sub_abs_le a b

private lemma funcLipConst_abs_sub_one : funcLipConst (fun z : ℝ ↦ |z| - 1) = 1 := by
  rw [funcLipConst_def]
  refine le_antisymm
    (csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨zero_le_one, 1, NNReal.coe_one, lipschitzWith_abs_sub_one⟩) ?_
  refine le_csInf ⟨1, zero_le_one, 1, NNReal.coe_one, lipschitzWith_abs_sub_one⟩
    fun L ⟨_, K, hKL, hK⟩ ↦ ?_
  subst hKL
  have h := hK.dist_le_mul 1 0
  simpa [Real.dist_eq] using h

private lemma symmLamMin_sin_vec_singleton :
    0 < symmLamMin (limitingNTKMatrix Real.sin Real.cos
      ![(WithLp.toLp 2 ![(1 : ℝ)] : EuclideanSpace ℝ (Fin 1))]) := by
  have heq : (![(WithLp.toLp 2 ![(1 : ℝ)] : EuclideanSpace ℝ (Fin 1))] :
      Fin 1 → EuclideanSpace ℝ (Fin 1)) =
      fun _ ↦ WithLp.toLp 2 ![(1 : ℝ)] := by
    ext i j; fin_cases i; rfl
  rw [heq, symmLamMin_limitingNTKMatrix_sin_singleton]
  exact zero_lt_one

/-- For `φ(z) = |z| - 1` (`LipschitzWith 1 φ`, `funcLipConst φ = 1`, `funcLipConst φ + φ 0 = 0`) at
`n₀ = 1, n₁ = 1, p = 1, x = ![1], 𝒳₁ = ![x]`, every multiple of
`(funcLipConst φ + φ 0) ^ 2 / √1` equals `0`, whereas the `1`-Wasserstein distance between the
empirical preactivation covariance and its deterministic `nngpKernel` Dirac limit is strictly
positive. -/
theorem trevisan_preact_cov_missing_abs_counterexample :
    let φ : ℝ → ℝ := fun z ↦ |z| - 1
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(1 : ℝ)]
    let 𝒳₁ : Fin 1 → EuclideanSpace ℝ (Fin 1) := ![x]
    IsBoundedLipActivation Real.sin Real.cos ∧
    0 < symmLamMin (limitingNTKMatrix Real.sin Real.cos 𝒳₁) ∧
    LipschitzWith 1 φ ∧
    funcLipConst φ = 1 ∧
    funcLipConst φ + φ 0 = 0 ∧
    ∀ c : ℝ,
      ENNReal.ofReal (c * (funcLipConst φ + φ 0) ^ 2 / Real.sqrt (1 : ℝ)) <
        TauCeti.wassersteinEDist 1
          ((gaussianInitMeasure 1 1).map (fun θ : ParamSpace 1 1 ↦
            ProbabilityTheory.euclideanSpaceFinOneEquiv
              ((1 : ℝ)⁻¹ * ∑ v : Fin 1, φ (preactivation x θ v) * φ (preactivation x θ v))))
          (Measure.dirac (ProbabilityTheory.euclideanSpaceFinOneEquiv (nngpKernel φ x x))) := by
  intro φ x 𝒳₁
  have hfl : funcLipConst φ = 1 := funcLipConst_abs_sub_one
  have hsum0 : funcLipConst φ + φ 0 = 0 := by rw [hfl]; simp [φ]
  refine ⟨isBoundedLipActivation_sin, symmLamMin_sin_vec_singleton, lipschitzWith_abs_sub_one,
    hfl, hsum0, fun c ↦ ?_⟩
  rw [hsum0]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
    ENNReal.ofReal_zero, pos_iff_ne_zero]
  let f : ParamSpace 1 1 → EuclideanSpace ℝ (Fin 1) := fun θ ↦
    ProbabilityTheory.euclideanSpaceFinOneEquiv
      ((1 : ℝ)⁻¹ * ∑ v : Fin 1, φ (preactivation x θ v) * φ (preactivation x θ v))
  let c₀ : EuclideanSpace ℝ (Fin 1) :=
    ProbabilityTheory.euclideanSpaceFinOneEquiv (nngpKernel φ x x)
  have hf_cont : Continuous f := by
    refine ProbabilityTheory.euclideanSpaceFinOneEquiv.continuous.comp ?_
    have hp_cont := continuous_preactivation (n₁ := 1) x 0
    have hφ_cont : Continuous φ := lipschitzWith_abs_sub_one.continuous
    simp only [Fin.sum_univ_one, inv_one, one_mul]
    exact (hφ_cont.comp hp_cont).mul (hφ_cont.comp hp_cont)
  have _ : IsProbabilityMeasure ((gaussianInitMeasure 1 1).map f) :=
    { measure_univ := by
        rw [Measure.map_apply hf_cont.measurable .univ, Set.preimage_univ, measure_univ] }
  intro hw0
  have hmeq : (gaussianInitMeasure 1 1).map f = Measure.dirac c₀ :=
    TauCeti.eq_of_wassersteinEDist_eq_zero one_ne_zero _ _ hw0
  have hsupp_eq := congrArg Measure.support hmeq
  rw [Measure.support_map_eq_closure_range (gaussianInitMeasure 1 1)
      (by rw [gaussianInitMeasure_def]; exact TauCeti.Probability.support_stdGaussian _) hf_cont,
    Measure.support_dirac, closure_singleton] at hsupp_eq
  have hf0_mem : f 0 ∈ ({c₀} : Set (EuclideanSpace ℝ (Fin 1))) :=
    hsupp_eq ▸ subset_closure ⟨0, rfl⟩
  let θ₁ : ParamSpace 1 1 := mkParams (Matrix.of fun _ _ ↦ (1 : ℝ)) 0
  have hf1_mem : f θ₁ ∈ ({c₀} : Set (EuclideanSpace ℝ (Fin 1))) :=
    hsupp_eq ▸ subset_closure ⟨θ₁, rfl⟩
  rw [Set.mem_singleton_iff] at hf0_mem hf1_mem
  have heval := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0) (hf0_mem.trans hf1_mem.symm)
  simp [f, φ, x, θ₁, preactivation_def, ProbabilityTheory.euclideanSpaceFinOneEquiv_apply] at heval

private lemma integral_pos_gaussianReal_of_continuous_nonneg {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_nn : ∀ z, 0 ≤ g z) (hg_int : Integrable g (gaussianReal 0 1))
    {z₀ : ℝ} (hz₀ : 0 < g z₀) : 0 < ∫ z, g z ∂(gaussianReal 0 1) := by
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg hg_nn hg_int]
  have hz_supp : z₀ ∈ (gaussianReal 0 1).support := by
    rw [TauCeti.Probability.support_gaussianReal]; simp
  have hopen : IsOpen (Function.support g) := hg_cont.isOpen_support
  exact (Measure.mem_support_iff_forall z₀).mp hz_supp _
    (hopen.mem_nhds (Function.mem_support.mpr hz₀.ne'))

private lemma paramPairProj_law_one_one :
    (gaussianInitMeasure 1 1).map (fun θ : ParamSpace 1 1 ↦
      (innerWeights θ 0 0, (outerWeights θ).ofLp 0)) =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  have hm1 : Measurable (fun θ : ParamSpace 1 1 ↦ innerWeights θ 0 0) :=
    (((continuous_apply 0).comp (continuous_apply 0)).comp continuous_innerWeights).measurable
  have hm2 : Measurable (fun θ : ParamSpace 1 1 ↦ (outerWeights θ).ofLp 0) :=
    (((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).comp continuous_outerWeights).measurable
  have hind : IndepFun (fun θ : ParamSpace 1 1 ↦ innerWeights θ 0 0)
      (fun θ : ParamSpace 1 1 ↦ (outerWeights θ).ofLp 0) (gaussianInitMeasure 1 1) :=
    indepFun_innerWeights_outerWeights.comp
      (((continuous_apply 0).comp (continuous_apply 0)).measurable)
      (((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).measurable)
  have hlaw1 : (gaussianInitMeasure 1 1).map (fun θ : ParamSpace 1 1 ↦ innerWeights θ 0 0) =
      gaussianReal 0 1 := by
    have hm_ev : Measurable (fun ξ : EuclideanSpace ℝ (Fin 1) ↦ ξ.ofLp 0) :=
      ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).measurable
    have hcomp : (fun θ : ParamSpace 1 1 ↦ innerWeights θ 0 0) =
        (fun ξ : EuclideanSpace ℝ (Fin 1) ↦ ξ.ofLp 0) ∘ (fun θ ↦ neuronCol θ 0) := by ext θ; simp
    rw [hcomp, ← Measure.map_map hm_ev (measurable_neuronCol 0),
      map_neuronCol_gaussianInitMeasure 0,
      ← ProbabilityTheory.map_euclideanSpaceFinOneEquiv_gaussianReal,
      Measure.map_map hm_ev ProbabilityTheory.euclideanSpaceFinOneEquiv.continuous.measurable]
    have hid : ((fun ξ : EuclideanSpace ℝ (Fin 1) ↦ ξ.ofLp 0) ∘
        ProbabilityTheory.euclideanSpaceFinOneEquiv) = id := by
      ext r; simp [ProbabilityTheory.euclideanSpaceFinOneEquiv_apply]
    rw [hid, Measure.map_id]
  rw [(indepFun_iff_map_prod_eq_prod_map_map hm1.aemeasurable hm2.aemeasurable).mp hind,
    hlaw1, map_outerWeights_apply_gaussianInitMeasure 0]

private lemma map_coord_multivariateGaussian_fin_one {B : Matrix (Fin 1) (Fin 1) ℝ}
    (hB : B.PosSemidef) (hB00 : 0 ≤ B 0 0) :
    (multivariateGaussian 0 B).map (fun u : EuclideanSpace ℝ (Fin 1) ↦ u.ofLp 0) =
      (gaussianReal 0 1).map (fun z : ℝ ↦ Real.sqrt (B 0 0) * z) := by
  have hm_u : Measurable (fun u : EuclideanSpace ℝ (Fin 1) ↦ u.ofLp 0) :=
    ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).measurable
  have hm_z : Measurable (fun z : ℝ ↦ Real.sqrt (B 0 0) * z) := by fun_prop
  apply Measure.ext_of_charFun; ext t
  rw [charFun_apply_real, charFun_apply_real,
    integral_map hm_u.aemeasurable (by fun_prop),
    integral_map hm_z.aemeasurable (by fun_prop)]
  have h1 : (fun u : EuclideanSpace ℝ (Fin 1) ↦
      Complex.exp ((t : ℂ) * (u.ofLp 0 : ℂ) * Complex.I)) =
      fun u ↦ Complex.exp ((⟪u, WithLp.toLp 2 ![t]⟫ : ℂ) * Complex.I) := by
    ext u; congr 2; simp [PiLp.inner_apply]
  have h2 : (fun z : ℝ ↦ Complex.exp ((t : ℂ) * ((Real.sqrt (B 0 0) * z : ℝ) : ℂ) * Complex.I)) =
      fun z : ℝ ↦ Complex.exp (((t * Real.sqrt (B 0 0) : ℝ) : ℂ) * (z : ℂ) * Complex.I) := by
    ext z; congr 2; push_cast; ring
  rw [h1, ← charFun_apply, charFun_multivariateGaussian hB,
    h2, ← charFun_apply_real, charFun_gaussianReal]
  simp only [inner_zero_right, Complex.ofReal_zero, mul_zero, zero_mul, zero_sub,
    dotProduct, mulVec, Fin.sum_univ_one, Matrix.cons_val_zero, NNReal.coe_one,
    Complex.ofReal_one, one_mul]
  congr 1
  rw [← Complex.ofReal_pow, mul_pow, Real.sq_sqrt hB00]
  push_cast; ring

/-- For `φ(z) = |z| - 1` (`LipschitzWith 1 φ`, `funcLipConst φ = 1`, `funcLipConst φ + φ 0 = 0`) at
`n₀ = 1, n₁ = 1, n = 1, p = 1, 𝒳₁ = ![![1]]` and `(Φ, Φ') = (Real.sin, Real.cos)`, every multiple
of `(funcLipConst φ + φ 0) ^ 2 / √1` equals `0`, whereas the `1`-Wasserstein distance between the
tensor-square pushforwards of `shallowNetVec Real.sin 𝒳₁` and its NNGP Gaussian limit is strictly
positive. -/
theorem trevisan_output_tensorSq_missing_abs_counterexample :
    let φ : ℝ → ℝ := fun z ↦ |z| - 1
    let 𝒳₁ : Fin 1 → EuclideanSpace ℝ (Fin 1) := ![WithLp.toLp 2 ![(1 : ℝ)]]
    let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1 × Fin 1) :=
      fun u ↦ WithLp.toLp 2 fun ij ↦ φ (u.ofLp ij.1) * φ (u.ofLp ij.2)
    IsBoundedLipActivation Real.sin Real.cos ∧
    0 < symmLamMin (limitingNTKMatrix Real.sin Real.cos 𝒳₁) ∧
    LipschitzWith 1 φ ∧
    funcLipConst φ = 1 ∧
    funcLipConst φ + φ 0 = 0 ∧
    ∀ c : ℝ,
      ENNReal.ofReal (c * (funcLipConst φ + φ 0) ^ 2 / Real.sqrt (1 : ℝ)) <
        TauCeti.wassersteinEDist 1
          (((gaussianInitMeasure 1 1).map (shallowNetVec Real.sin 𝒳₁)).map F)
          ((multivariateGaussian 0 (nngpKernelMatrix Real.sin 𝒳₁)).map F) := by
  intro φ 𝒳₁ F
  have hΦ := isBoundedLipActivation_sin
  have hfl : funcLipConst φ = 1 := funcLipConst_abs_sub_one
  have hsum0 : funcLipConst φ + φ 0 = 0 := by rw [hfl]; simp [φ]
  refine ⟨hΦ, symmLamMin_sin_vec_singleton, lipschitzWith_abs_sub_one, hfl, hsum0, fun c ↦ ?_⟩
  rw [hsum0]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
    ENNReal.ofReal_zero, pos_iff_ne_zero]
  let ν₁ := (gaussianInitMeasure 1 1).map (shallowNetVec Real.sin 𝒳₁)
  let ν₂ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) (nngpKernelMatrix Real.sin 𝒳₁)
  have hF_cont : Continuous F :=
    (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun ij ↦
      (lipschitzWith_abs_sub_one.continuous.comp
        ((continuous_apply ij.1).comp (PiLp.continuous_ofLp 2 _))).mul
      (lipschitzWith_abs_sub_one.continuous.comp
        ((continuous_apply ij.2).comp (PiLp.continuous_ofLp 2 _)))
  have hnet_meas : Measurable (shallowNetVec Real.sin 𝒳₁ : ParamSpace 1 1 → _) :=
    measurable_shallowNetVec hΦ.measurable 𝒳₁
  have _ : IsProbabilityMeasure ν₁ :=
    { measure_univ := by rw [Measure.map_apply hnet_meas .univ, Set.preimage_univ, measure_univ] }
  have _ : IsProbabilityMeasure (ν₁.map F) :=
    { measure_univ := by
        rw [Measure.map_apply hF_cont.measurable .univ, Set.preimage_univ, measure_univ] }
  intro hw0
  have hmeq : ν₁.map F = ν₂.map F := TauCeti.eq_of_wassersteinEDist_eq_zero one_ne_zero _ _ hw0
  let γ : Measure ℝ := gaussianReal 0 1
  have hmem2 : MemLp (id : ℝ → ℝ) 2 γ := IsGaussian.memLp_id γ 2 (by norm_num)
  have hmem1 : MemLp (id : ℝ → ℝ) 1 γ := hmem2.mono_exponent one_le_two
  have hint_sq : Integrable (fun z : ℝ ↦ z ^ 2) γ := by
    simpa [Real.norm_eq_abs, sq_abs] using hmem2.integrable_sq
  have hint_abs : Integrable (fun z : ℝ ↦ |z|) γ := by
    simpa [Real.norm_eq_abs] using (memLp_one_iff_integrable.mp hmem1).norm
  have hint_sin_sq : Integrable (fun w : ℝ ↦ Real.sin w ^ 2) γ :=
    Integrable.of_bound (by fun_prop) 1 (.of_forall fun w ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact Real.sin_sq_le_one w)
  have hint_abs_sin : Integrable (fun w : ℝ ↦ |Real.sin w|) γ :=
    Integrable.of_bound (by fun_prop) 1 (.of_forall fun w ↦ by
      rw [Real.norm_of_nonneg (abs_nonneg _)]; exact Real.abs_sin_le_one w)
  let B := nngpKernelMatrix Real.sin 𝒳₁
  have hB_psd : B.PosSemidef := hΦ.posSemidef_nngpKernelMatrix 𝒳₁
  have hB00_eq : B 0 0 = ∫ w, Real.sin w ^ 2 ∂γ := by
    have hcont_g : Continuous (fun ξ : EuclideanSpace ℝ (Fin 1) ↦
        Real.sin ((Real.sqrt (1 : ℝ))⁻¹ * ⟪𝒳₁ 0, ξ⟫) *
          Real.sin ((Real.sqrt (1 : ℝ))⁻¹ * ⟪𝒳₁ 0, ξ⟫)) := by
      have hlin : Continuous (fun ξ : EuclideanSpace ℝ (Fin 1) ↦
          (Real.sqrt (1 : ℝ))⁻¹ * ⟪𝒳₁ 0, ξ⟫) :=
        continuous_const.mul (continuous_const.inner continuous_id)
      exact (Real.continuous_sin.comp hlin).mul (Real.continuous_sin.comp hlin)
    rw [show B 0 0 = nngpKernel Real.sin (𝒳₁ 0) (𝒳₁ 0) from nngpKernelMatrix_apply _ _ 0 0,
      nngpKernel_eq_integral_stdGaussian hΦ.measurable]
    simp only [Nat.cast_one]
    rw [← ProbabilityTheory.map_euclideanSpaceFinOneEquiv_gaussianReal,
      integral_map ProbabilityTheory.euclideanSpaceFinOneEquiv.continuous.measurable.aemeasurable
        hcont_g.aestronglyMeasurable]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    simp [𝒳₁, PiLp.inner_apply, ProbabilityTheory.euclideanSpaceFinOneEquiv_apply, sq]
  have hB00_nn : 0 ≤ B 0 0 := hB00_eq ▸ integral_nonneg fun _ ↦ sq_nonneg _
  set σ : ℝ := Real.sqrt (B 0 0)
  have hσ_nn : 0 ≤ σ := Real.sqrt_nonneg _
  have hσ_sq : σ ^ 2 = ∫ w, Real.sin w ^ 2 ∂γ := (Real.sq_sqrt hB00_nn).trans hB00_eq
  let ev : EuclideanSpace ℝ (Fin 1 × Fin 1) → ℝ := fun z ↦ z.ofLp (0, 0)
  have hev_meas : Measurable ev := (continuous_apply (0, 0)).comp (PiLp.continuous_ofLp 2 _)
    |>.measurable
  have hint_eq := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin 1 × Fin 1)) ↦ ∫ z, ev z ∂μ) hmeq
  have hlaw_u1 : ν₁.map (fun u : EuclideanSpace ℝ (Fin 1) ↦ u.ofLp 0) =
      (γ.prod γ).map (fun p : ℝ × ℝ ↦ Real.sin p.1 * p.2) := by
    have hm_u0 : Measurable (fun u : EuclideanSpace ℝ (Fin 1) ↦ u.ofLp 0) :=
      ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).measurable
    have hm_prod : Measurable (fun p : ℝ × ℝ ↦ Real.sin p.1 * p.2) := by fun_prop
    have hm_pair : Measurable (fun θ : ParamSpace 1 1 ↦
        (innerWeights θ 0 0, (outerWeights θ).ofLp 0)) :=
      ((((continuous_apply 0).comp (continuous_apply 0)).comp
        continuous_innerWeights).measurable).prodMk
        ((((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).comp
          continuous_outerWeights).measurable)
    rw [show ν₁ = (gaussianInitMeasure 1 1).map (shallowNetVec Real.sin 𝒳₁) from rfl,
      Measure.map_map hm_u0 hnet_meas, ← paramPairProj_law_one_one,
      Measure.map_map hm_prod hm_pair]
    congr 1; ext θ
    simp [𝒳₁, shallowNet_def, preactivation_def]
  have hlaw_u2 : ν₂.map (fun u : EuclideanSpace ℝ (Fin 1) ↦ u.ofLp 0) =
      γ.map (fun z : ℝ ↦ σ * z) := map_coord_multivariateGaussian_fin_one hB_psd hB00_nn
  have hcomp_F : ∀ μ : Measure (EuclideanSpace ℝ (Fin 1)),
      Measurable (fun u : EuclideanSpace ℝ (Fin 1) ↦ u.ofLp 0) →
      ∫ z, ev z ∂(μ.map F) =
        ∫ r, (|r| - 1) ^ 2 ∂(μ.map fun u : EuclideanSpace ℝ (Fin 1) ↦ u.ofLp 0) :=
    fun μ hm_u0 ↦ by
      by_cases hint_r : Integrable (fun r : ℝ ↦ (|r| - 1) ^ 2)
          (μ.map fun u : EuclideanSpace ℝ (Fin 1) ↦ u.ofLp 0)
      · have h1 := integral_map (μ := μ) hm_u0.aemeasurable hint_r.aestronglyMeasurable
        have hfun : ((fun r : ℝ ↦ (|r| - 1) ^ 2) ∘ fun u : EuclideanSpace ℝ (Fin 1) ↦ u.ofLp 0) =
            ev ∘ F := by ext u; simp [ev, F, φ, sq]
        have hint_evF : Integrable (ev ∘ F) μ :=
          hfun ▸ (integrable_map_measure hint_r.aestronglyMeasurable hm_u0.aemeasurable).mp hint_r
        have hint_ev : Integrable ev (μ.map F) :=
          (integrable_map_measure hev_meas.aestronglyMeasurable hF_cont.measurable.aemeasurable).mpr
            hint_evF
        rw [integral_map hF_cont.measurable.aemeasurable hint_ev.aestronglyMeasurable, h1]
        exact integral_congr_ae (.of_forall fun u ↦ by simp [ev, F, φ, sq])
      · rw [integral_undef hint_r, integral_undef]
        intro hint_ev
        apply hint_r
        have hint_evF : Integrable (ev ∘ F) μ :=
          (integrable_map_measure hev_meas.aestronglyMeasurable hF_cont.measurable.aemeasurable).mp
            hint_ev
        have hfun : ((fun r : ℝ ↦ (|r| - 1) ^ 2) ∘ fun u : EuclideanSpace ℝ (Fin 1) ↦ u.ofLp 0) =
            ev ∘ F := by ext u; simp [ev, F, φ, sq]
        exact (integrable_map_measure (by fun_prop) hm_u0.aemeasurable).mpr (hfun.symm ▸ hint_evF)
  have hm_u0 : Measurable (fun u : EuclideanSpace ℝ (Fin 1) ↦ u.ofLp 0) :=
    ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).measurable
  rw [hcomp_F ν₁ hm_u0, hcomp_F ν₂ hm_u0, hlaw_u1, hlaw_u2] at hint_eq
  have hint_p1 : Integrable (fun p : ℝ × ℝ ↦ (|Real.sin p.1 * p.2| - 1) ^ 2) (γ.prod γ) := by
    have heq : (fun p : ℝ × ℝ ↦ (|Real.sin p.1 * p.2| - 1) ^ 2) = fun p ↦
        (Real.sin p.1 ^ 2 * p.2 ^ 2 - 2 * (|Real.sin p.1| * |p.2|)) + 1 := by
      ext p; rw [abs_mul, sub_sq, mul_pow, sq_abs, sq_abs]; ring
    rw [heq]
    exact ((hint_sin_sq.mul_prod hint_sq).sub ((hint_abs_sin.mul_prod hint_abs).const_mul 2)).add
      (integrable_const 1)
  have hint_p2 : Integrable (fun z : ℝ ↦ (|σ * z| - 1) ^ 2) γ := by
    have heq : (fun z : ℝ ↦ (|σ * z| - 1) ^ 2) = fun z ↦
        (σ ^ 2 * z ^ 2 - 2 * σ * |z|) + 1 := by
      ext z; rw [abs_mul, abs_of_nonneg hσ_nn, sub_sq, mul_pow, sq_abs]; ring
    rw [heq]
    exact ((hint_sq.const_mul (σ ^ 2)).sub (hint_abs.const_mul (2 * σ))).add (integrable_const 1)
  rw [integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)] at hint_eq
  have hval1 : ∫ p : ℝ × ℝ, (|Real.sin p.1 * p.2| - 1) ^ 2 ∂(γ.prod γ) =
      (σ ^ 2 * ∫ z, z ^ 2 ∂γ) - 2 * ((∫ w, |Real.sin w| ∂γ) * ∫ z, |z| ∂γ) + 1 := by
    have hsub1 : Integrable (fun p : ℝ × ℝ ↦
        Real.sin p.1 ^ 2 * p.2 ^ 2 - 2 * (|Real.sin p.1| * |p.2|)) (γ.prod γ) :=
      (hint_sin_sq.mul_prod hint_sq).sub ((hint_abs_sin.mul_prod hint_abs).const_mul 2)
    have heq : (fun p : ℝ × ℝ ↦ (|Real.sin p.1 * p.2| - 1) ^ 2) = fun p ↦
        (Real.sin p.1 ^ 2 * p.2 ^ 2 - 2 * (|Real.sin p.1| * |p.2|)) + 1 := by
      ext p; rw [abs_mul, sub_sq, mul_pow, sq_abs, sq_abs]; ring
    rw [heq, integral_add (f := fun p : ℝ × ℝ ↦
          Real.sin p.1 ^ 2 * p.2 ^ 2 - 2 * (|Real.sin p.1| * |p.2|))
        (g := fun _ ↦ (1 : ℝ)) hsub1 (integrable_const 1),
      integral_sub (f := fun p : ℝ × ℝ ↦ Real.sin p.1 ^ 2 * p.2 ^ 2)
        (g := fun p : ℝ × ℝ ↦ 2 * (|Real.sin p.1| * |p.2|))
        (hint_sin_sq.mul_prod hint_sq) ((hint_abs_sin.mul_prod hint_abs).const_mul 2),
      integral_const_mul, integral_prod_mul (fun w ↦ Real.sin w ^ 2) (fun z ↦ z ^ 2),
      integral_prod_mul (fun w ↦ |Real.sin w|) (fun z ↦ |z|), integral_const, probReal_univ,
      one_smul, hσ_sq]
  have hval2 : ∫ z : ℝ, (|σ * z| - 1) ^ 2 ∂γ =
      (σ ^ 2 * ∫ z, z ^ 2 ∂γ) - 2 * (σ * ∫ z, |z| ∂γ) + 1 := by
    have hsub2 : Integrable (fun z : ℝ ↦ σ ^ 2 * z ^ 2 - 2 * (σ * |z|)) γ :=
      (hint_sq.const_mul _).sub ((hint_abs.const_mul _).const_mul 2)
    have heq : (fun z : ℝ ↦ (|σ * z| - 1) ^ 2) = fun z ↦
        (σ ^ 2 * z ^ 2 - 2 * (σ * |z|)) + 1 := by
      ext z; rw [abs_mul, abs_of_nonneg hσ_nn, sub_sq, mul_pow, sq_abs]; ring
    rw [heq, integral_add (f := fun z : ℝ ↦ σ ^ 2 * z ^ 2 - 2 * (σ * |z|))
        (g := fun _ ↦ (1 : ℝ)) hsub2 (integrable_const 1),
      integral_sub (f := fun z : ℝ ↦ σ ^ 2 * z ^ 2) (g := fun z : ℝ ↦ 2 * (σ * |z|))
        (hint_sq.const_mul _) ((hint_abs.const_mul _).const_mul 2),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const, probReal_univ,
      one_smul]
  rw [hval1, hval2] at hint_eq
  have habs_pos : 0 < ∫ z, |z| ∂γ :=
    integral_pos_gaussianReal_of_continuous_nonneg continuous_abs abs_nonneg hint_abs
      (z₀ := 1) (by simp)
  set m₁ : ℝ := ∫ w, |Real.sin w| ∂γ
  have hm₁_eq_σ : m₁ = σ := by
    have hprod_eq : m₁ * ∫ z, |z| ∂γ = σ * ∫ z, |z| ∂γ := by linarith
    exact mul_right_cancel₀ habs_pos.ne' hprod_eq
  have hvar_int : Integrable (fun w : ℝ ↦ (|Real.sin w| - m₁) ^ 2) γ := by
    have heq : (fun w : ℝ ↦ (|Real.sin w| - m₁) ^ 2) =
        fun w ↦ (Real.sin w ^ 2 - (2 * m₁) * |Real.sin w|) + m₁ ^ 2 := by
      ext w; rw [sub_sq, sq_abs]; ring
    rw [heq]
    exact (hint_sin_sq.sub (hint_abs_sin.const_mul _)).add (integrable_const _)
  have hvar_zero : ∫ w, (|Real.sin w| - m₁) ^ 2 ∂γ = 0 := by
    have heq : (fun w : ℝ ↦ (|Real.sin w| - m₁) ^ 2) =
        fun w ↦ (Real.sin w ^ 2 - (2 * m₁) * |Real.sin w|) + m₁ ^ 2 := by
      ext w; rw [sub_sq, sq_abs]; ring
    rw [heq, integral_add (f := fun w : ℝ ↦ Real.sin w ^ 2 - (2 * m₁) * |Real.sin w|)
        (g := fun _ ↦ m₁ ^ 2) (hint_sin_sq.sub (hint_abs_sin.const_mul _)) (integrable_const _),
      integral_sub (f := fun w : ℝ ↦ Real.sin w ^ 2)
        (g := fun w : ℝ ↦ (2 * m₁) * |Real.sin w|) hint_sin_sq (hint_abs_sin.const_mul _),
      integral_const_mul, integral_const, probReal_univ, one_smul, ← hσ_sq, ← hm₁_eq_σ]
    change m₁ ^ 2 - 2 * m₁ * m₁ + m₁ ^ 2 = 0
    ring
  have hvar_pos : 0 < ∫ w, (|Real.sin w| - m₁) ^ 2 ∂γ := by
    by_cases hm0 : m₁ = 0
    · exact integral_pos_gaussianReal_of_continuous_nonneg (by fun_prop) (fun _ ↦ sq_nonneg _)
        hvar_int (z₀ := Real.pi / 2) (by rw [hm0]; simp)
    · exact integral_pos_gaussianReal_of_continuous_nonneg (by fun_prop) (fun _ ↦ sq_nonneg _)
        hvar_int (z₀ := 0) (by simp [sq_pos_of_ne_zero hm0])
  linarith

end TrevisanMissingAbsCounterexamples

/-! ### 3. Hidden Empirical Kernel and Empirical NTK `L¹` Counterexamples -/

section KernelMomentCounterexamples

private lemma funcSupNorm_sin_eq_one : funcSupNorm Real.sin = 1 := by
  rw [funcSupNorm_def]
  refine le_antisymm (csSup_le ⟨|Real.sin 0|, ⟨0, rfl⟩⟩ ?_) ?_
  · rintro _ ⟨z, rfl⟩; exact Real.abs_sin_le_one z
  · exact le_csSup isBoundedLipActivation_sin.bddAbove_abs ⟨Real.pi / 2, by simp⟩

/-- Historical `arXiv:2509.24544v1` remark (already corrected in `v3` to `k̃₁₁ - 𝒦̃ = 0`): at
`n₀ = 1, n₁ = 1, (Φ, Φ') = (Real.cos, -Real.sin), 𝒳₁ = ![![1]], x = 0`, the limiting NTK
matrix has `symmLamMin = 1 > 0`, whereas `hiddenEmpiricalKernel x x θ 0 0 = 0` and
`nngpKernel Real.cos x x = 1`, giving `∫ θ, |hiddenEmpiricalKernel x x θ 0 0 - nngpKernel Real.cos
x x| ^ (1 : ℝ) = 1 ≠ 0`. -/
theorem prop_kernelp_hidden_nngp_counterexample :
    let 𝒳₁ : Fin 1 → EuclideanSpace ℝ (Fin 1) := ![WithLp.toLp 2 ![(1 : ℝ)]]
    let x : EuclideanSpace ℝ (Fin 1) := 0
    IsBoundedLipActivation Real.cos (-Real.sin) ∧
    0 < symmLamMin (limitingNTKMatrix Real.cos (-Real.sin) 𝒳₁) ∧
    ∫ θ : ParamSpace 1 1,
      |hiddenEmpiricalKernel x x θ 0 0 - nngpKernel Real.cos x x| ^ (1 : ℝ)
        ∂(gaussianInitMeasure 1 1) = 1 := by
  intro 𝒳₁ x
  have h𝒳 : 𝒳₁ = fun _ : Fin 1 ↦ WithLp.toLp 2 ![(1 : ℝ)] := by ext i j; fin_cases i; rfl
  have hlam : symmLamMin (limitingNTKMatrix Real.cos (-Real.sin) 𝒳₁) = 1 := by
    rw [h𝒳, symmLamMin_limitingNTKMatrix_cos_singleton]
  have hnngp : nngpKernel Real.cos x x = 1 := by
    rw [nngpKernel_eq_integral_stdGaussian isBoundedLipActivation_cos.measurable]
    simp [x]
  have hhid : ∀ θ : ParamSpace 1 1, hiddenEmpiricalKernel x x θ 0 0 = 0 := fun θ ↦ by
    rw [hiddenEmpiricalKernel_diag_eq_preactKernel]
    simp [x, preactKernel_def]
  refine ⟨isBoundedLipActivation_cos, by linarith, ?_⟩
  simp_rw [hhid, hnngp]
  norm_num

/-- At `n₀ = 1, n₁ = 1, (Φ, Φ') = (Real.sin, Real.cos), 𝒳₁ = ![![1]], x = 0`, the limiting NTK
matrix has `symmLamMin = 1 > 0`, whereas `empiricalNTK Real.sin Real.cos x x θ = 0` identically and
`funcSupNorm Real.sin ^ 2 = 1`, so `∫ θ, |empiricalNTK Real.sin Real.cos x x θ| ≠
funcSupNorm Real.sin ^ 2`. -/
theorem prop_kernelbound_l1_counterexample :
    let 𝒳₁ : Fin 1 → EuclideanSpace ℝ (Fin 1) := ![WithLp.toLp 2 ![(1 : ℝ)]]
    let x : EuclideanSpace ℝ (Fin 1) := 0
    IsBoundedLipActivation Real.sin Real.cos ∧
    0 < symmLamMin (limitingNTKMatrix Real.sin Real.cos 𝒳₁) ∧
    ∫ θ : ParamSpace 1 1,
      |empiricalNTK Real.sin Real.cos x x θ| ∂(gaussianInitMeasure 1 1) ≠
        funcSupNorm Real.sin ^ 2 := by
  intro 𝒳₁ x
  have hk0 : ∀ θ : ParamSpace 1 1, empiricalNTK Real.sin Real.cos x x θ = 0 := fun θ ↦ by
    simp [x, empiricalNTK_eq_preactKernel_add, preactKernel_def, preactivation_def]
  refine ⟨isBoundedLipActivation_sin, symmLamMin_sin_vec_singleton, ?_⟩
  simp [hk0, funcSupNorm_sin_eq_one]

end KernelMomentCounterexamples

end Papers.arxiv_2509_24544
