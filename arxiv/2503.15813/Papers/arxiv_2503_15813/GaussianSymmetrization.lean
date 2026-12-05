module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Gao, Kui Wang, "An isoperimetric
   inequality for lower order Neumann eigenvalues in Gauss space", arXiv:2503.15813,
   https://arxiv.org/abs/2503.15813. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_15813/README.md.
-/

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Papers.arxiv_2503_15813.TrialFunctions

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Gaussian Symmetrization, Ball Volume Matching, and Rigidity

This module develops the Gaussian symmetrization comparison, polar radial integration on centered
balls, unique ball radius matching for domains of intermediate Gaussian volume, spherical
coordinate-square symmetry on centered balls, and equality-case topological rigidity on Lipschitz
domains under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_15813.setIntegral_radial_ball_eq_const_mul`,
  `Papers.arxiv_2503_15813.gaussianMeasure_ball_eq_integral`,
  `Papers.arxiv_2503_15813.continuous_gaussianMeasure_ball_toReal`,
  `Papers.arxiv_2503_15813.strictMonoOn_gaussianMeasure_ball_toReal`,
  `Papers.arxiv_2503_15813.gaussianMeasure_ball_lt_one`,
  `Papers.arxiv_2503_15813.tendsto_gaussianMeasure_ball_toReal_atTop`,
  `Papers.arxiv_2503_15813.existsUnique_ball_radius_gaussianMeasure_eq`: polar radial integral
  formula, continuity, strict monotonicity, range `(0, 1)`, limit `1`, and unique ball radius.
* `Papers.arxiv_2503_15813.gaussian_symmetrization_antitone`,
  `Papers.arxiv_2503_15813.gaussian_symmetrization_monotone`,
  `Papers.arxiv_2503_15813.integrableOn_comp_norm_of_continuousOn_bounded`: Gaussian
  symmetrization monotonicity on equal-volume domains and bounded-continuous integrability helpers.
* `Papers.arxiv_2503_15813.setIntegral_radial_mul_coord_sq_div_norm_sq_ball`,
  `Papers.arxiv_2503_15813.setIntegral_radialExtensionDeriv_sq_coord_le`,
  `Papers.arxiv_2503_15813.gaussianMeasure_ball_diff_eq_zero_of_sum_eq`,
  `Papers.arxiv_2503_15813.eq_ball_of_gaussianMeasure_eq_of_diff_eq_zero`: coordinate-square
  spherical symmetry on `ball 0 R`, radial-derivative inequality and null-difference equality
  characterization, and Lipschitz-domain rigidity $\Omega = B_R$.

## Source correspondence

* `main.tex` (`arXiv:2503.15813`), Section 3: Lemma 3.1, inequality `(3.5)`, inequalities
  `(3.7)` and `(3.10)`, and the equality
  characterization $\Omega = B$.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module ProbabilityTheory Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ENNReal InnerProductSpace Interval NNReal Real Topology

namespace Papers.arxiv_2503_15813

/-! ### 1. Polar Radial Integrals and Gaussian Measure of Centered Balls -/

section BallGaussianMeasure

private lemma nontrivial_euclideanSpace_of_le {m : ℕ} (hm : 1 ≤ m) :
    Nontrivial (EuclideanSpace ℝ (Fin m)) :=
  ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, 0, fun h ↦ by
    have := congrArg (fun y : EuclideanSpace ℝ (Fin m) ↦ y ⟨0, by omega⟩) h
    simp at this⟩

/-- Every singleton in `ℝ^m` ($1 \le m$) has zero standard Gaussian measure. -/
theorem gaussianMeasure_singleton_eq_zero {m : ℕ} (hm : 1 ≤ m)
    (x : EuclideanSpace ℝ (Fin m)) :
    gaussianMeasure m ({x} : Set (EuclideanSpace ℝ (Fin m))) = 0 := by
  have := nontrivial_euclideanSpace_of_le hm
  exact gaussianMeasure_absolutelyContinuous_volume m (measure_singleton x)

/-- Polar-coordinate formula for the integral of any radial function $x \mapsto f(\|x\|)$ over
`ball 0 R` ($R \ge 0$) with respect to `gaussianMeasure m` ($1 \le m$). -/
theorem setIntegral_radial_ball_eq_const_mul (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 ≤ R)
    (f : ℝ → ℝ) :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin m)) R, f ‖x‖ ∂gaussianMeasure m =
      (2 * Real.pi) ^ (-(m : ℝ) / 2) *
        (volume : Measure (EuclideanSpace ℝ (Fin m))).toSphere.real Set.univ *
        ∫ r in (0 : ℝ)..R, f r * r ^ (m - 1) * Real.exp (-r ^ 2 / 2) := by
  have := nontrivial_euclideanSpace_of_le hm
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = m := finrank_euclideanSpace_fin
  let c : ℝ := (2 * Real.pi) ^ (-(m : ℝ) / 2)
  let g : ℝ → ℝ := fun r ↦ f r * Real.exp (-r ^ 2 / 2)
  have hdens : ∫ x in ball (0 : EuclideanSpace ℝ (Fin m)) R, f ‖x‖ ∂gaussianMeasure m =
      c * ∫ x in ball (0 : EuclideanSpace ℝ (Fin m)) R, g ‖x‖ := by
    rw [gaussianMeasure_eq_withDensity, restrict_withDensity measurableSet_ball,
      integral_withDensity_eq_integral_toReal_smul
        (measurable_gaussianDensityReal m).ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_ball fun x _ ↦ ?_
    rw [ENNReal.toReal_ofReal (gaussianDensityReal_pos m x).le, smul_eq_mul,
      gaussianDensityReal_def]
    dsimp only [c, g]
    ring
  rw [hdens, ← integral_indicator measurableSet_ball]
  have hind : (ball (0 : EuclideanSpace ℝ (Fin m)) R).indicator
        (fun x : EuclideanSpace ℝ (Fin m) ↦ g ‖x‖) =
      fun x : EuclideanSpace ℝ (Fin m) ↦ (Iio R).indicator g ‖x‖ := by
    ext x
    by_cases hx : ‖x‖ < R <;> simp [hx]
  rw [hind, integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin m)))
      ((Iio R).indicator g),
    nsmul_eq_mul, smul_eq_mul, ← mul_assoc _ _ (∫ y in Ioi (0 : ℝ), _),
    ← Measure.toSphere_real_apply_univ, hfin]
  have hrad : ∫ r in Ioi (0 : ℝ), r ^ (m - 1) • (Iio R).indicator g r =
      ∫ r in (0 : ℝ)..R, f r * r ^ (m - 1) * Real.exp (-r ^ 2 / 2) := by
    have hcongr : ∀ r ∈ Ioi (0 : ℝ),
        r ^ (m - 1) • (Iio R).indicator g r =
          (Iio R).indicator (fun s ↦ f s * s ^ (m - 1) * Real.exp (-s ^ 2 / 2)) r := by
      intro r _
      by_cases hrR : r < R
      · simp only [mem_Iio, hrR, indicator_of_mem, smul_eq_mul, g]
        ring
      · simp [mem_Iio, hrR]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio,
      intervalIntegral.integral_of_le hR, integral_Ioc_eq_integral_Ioo]
  rw [hrad, mul_assoc]

/-- Polar-coordinate integral representation of `(gaussianMeasure m (ball 0 R)).toReal` for
$1 \le m$ and $0 \le R$. -/
theorem gaussianMeasure_ball_eq_integral (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 ≤ R) :
    (gaussianMeasure m (ball (0 : EuclideanSpace ℝ (Fin m)) R)).toReal =
      (2 * Real.pi) ^ (-(m : ℝ) / 2) *
        (volume : Measure (EuclideanSpace ℝ (Fin m))).toSphere.real Set.univ *
        ∫ r in (0 : ℝ)..R, r ^ (m - 1) * Real.exp (-r ^ 2 / 2) := by
  have h := setIntegral_radial_ball_eq_const_mul m hm hR (fun _ ↦ (1 : ℝ))
  simp only [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, one_mul] at h
  exact h

private lemma sphere_const_pos (m : ℕ) (hm : 1 ≤ m) :
    0 < (2 * Real.pi) ^ (-(m : ℝ) / 2) *
      (volume : Measure (EuclideanSpace ℝ (Fin m))).toSphere.real Set.univ := by
  have := nontrivial_euclideanSpace_of_le hm
  rw [Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin]
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hball_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin m))).real (ball 0 1) := by
    rw [Measure.real_def]
    exact ENNReal.toReal_pos
      (isOpen_ball.measure_pos (volume : Measure (EuclideanSpace ℝ (Fin m)))
        (nonempty_ball.2 zero_lt_one)).ne' measure_ball_lt_top.ne
  positivity

/-- The function $R \mapsto \gamma_m(B_R)$ (as a real number) is globally continuous on
$\mathbb{R}$ for $1 \le m$. -/
theorem continuous_gaussianMeasure_ball_toReal (m : ℕ) (hm : 1 ≤ m) :
    Continuous
      (fun R : ℝ ↦ (gaussianMeasure m (ball (0 : EuclideanSpace ℝ (Fin m)) R)).toReal) := by
  let w : ℝ → ℝ := fun r ↦ r ^ (m - 1) * Real.exp (-r ^ 2 / 2)
  have hw : Continuous w :=
    (continuous_pow (m - 1)).mul (Real.continuous_exp.comp ((continuous_pow 2).neg.div_const 2))
  let F : ℝ → ℝ := fun R ↦
    (2 * Real.pi) ^ (-(m : ℝ) / 2) *
      (volume : Measure (EuclideanSpace ℝ (Fin m))).toSphere.real Set.univ *
      ∫ r in (0 : ℝ)..R, w r
  have hF : Continuous F :=
    continuous_const.mul (continuous_iff_continuousAt.2 fun R ↦
      (hw.integral_hasStrictDerivAt 0 R).hasDerivAt.continuousAt)
  have hright : ContinuousOn
      (fun R : ℝ ↦ (gaussianMeasure m (ball (0 : EuclideanSpace ℝ (Fin m)) R)).toReal) (Ici 0) :=
    hF.continuousOn.congr fun R (hR : 0 ≤ R) ↦ gaussianMeasure_ball_eq_integral m hm hR
  have hleft : ContinuousOn
      (fun R : ℝ ↦ (gaussianMeasure m (ball (0 : EuclideanSpace ℝ (Fin m)) R)).toReal) (Iic 0) :=
    (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Iic 0)).congr
      fun R (hR : R ≤ 0) ↦ by rw [ball_eq_empty.2 hR, measure_empty, ENNReal.toReal_zero]
  have huniv := hleft.union_of_isClosed hright isClosed_Iic isClosed_Ici
  rw [Iic_union_Ici] at huniv
  exact continuousOn_univ.1 huniv

/-- Continuity of $R \mapsto \gamma_m(B_R)$ on $[0, \infty)$ for $1 \le m$. -/
theorem continuousOn_gaussianMeasure_ball_toReal (m : ℕ) (hm : 1 ≤ m) :
    ContinuousOn
      (fun R : ℝ ↦ (gaussianMeasure m (ball (0 : EuclideanSpace ℝ (Fin m)) R)).toReal) (Ici 0) :=
  (continuous_gaussianMeasure_ball_toReal m hm).continuousOn

/-- Strict monotonicity of $R \mapsto \gamma_m(B_R)$ on $[0, \infty)$ for $1 \le m$. -/
theorem strictMonoOn_gaussianMeasure_ball_toReal (m : ℕ) (hm : 1 ≤ m) :
    StrictMonoOn
      (fun R : ℝ ↦ (gaussianMeasure m (ball (0 : EuclideanSpace ℝ (Fin m)) R)).toReal) (Ici 0) := by
  let c : ℝ := (2 * Real.pi) ^ (-(m : ℝ) / 2) *
    (volume : Measure (EuclideanSpace ℝ (Fin m))).toSphere.real Set.univ
  have hc_pos : 0 < c := sphere_const_pos m hm
  let w : ℝ → ℝ := fun r ↦ r ^ (m - 1) * Real.exp (-r ^ 2 / 2)
  have hw : Continuous w :=
    (continuous_pow (m - 1)).mul (Real.continuous_exp.comp ((continuous_pow 2).neg.div_const 2))
  let F : ℝ → ℝ := fun R ↦ c * ∫ r in (0 : ℝ)..R, w r
  have hF_mono : StrictMonoOn F (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (continuous_const.mul (continuous_iff_continuousAt.2 fun R ↦
        (hw.integral_hasStrictDerivAt 0 R).hasDerivAt.continuousAt)).continuousOn ?_
    intro R hR
    rw [interior_Ici, mem_Ioi] at hR
    rw [((hw.integral_hasStrictDerivAt 0 R).hasDerivAt.const_mul c).deriv]
    exact mul_pos hc_pos (mul_pos (pow_pos hR (m - 1)) (Real.exp_pos _))
  intro a ha b hb hab
  dsimp only
  rw [gaussianMeasure_ball_eq_integral m hm ha, gaussianMeasure_ball_eq_integral m hm hb]
  exact hF_mono ha hb hab

/-- Every centered ball of positive radius has strictly positive Gaussian measure. -/
theorem gaussianMeasure_ball_pos (m : ℕ) {R : ℝ} (hR : 0 < R) :
    0 < gaussianMeasure m (ball (0 : EuclideanSpace ℝ (Fin m)) R) :=
  isOpen_ball.measure_pos (gaussianMeasure m) (nonempty_ball.2 hR)

/-- Real-valued positivity `(gaussianMeasure m (ball 0 R)).toReal > 0` for $R > 0$. -/
theorem gaussianMeasure_ball_toReal_pos (m : ℕ) {R : ℝ} (hR : 0 < R) :
    0 < (gaussianMeasure m (ball (0 : EuclideanSpace ℝ (Fin m)) R)).toReal :=
  ENNReal.toReal_pos (gaussianMeasure_ball_pos m hR).ne' (measure_ne_top _ _)

/-- Every centered ball in $\mathbb{R}^m$ ($1 \le m$) has Gaussian measure strictly less than
`1`. -/
theorem gaussianMeasure_ball_lt_one {m : ℕ} (hm : 1 ≤ m) (R : ℝ) :
    gaussianMeasure m (ball (0 : EuclideanSpace ℝ (Fin m)) R) < 1 := by
  rcases le_or_gt R 0 with hR | hR
  · rw [ball_eq_empty.2 hR, measure_empty]
    exact zero_lt_one
  · let e₀ : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single ⟨0, by omega⟩ 1
    have hx₀ : (R + 1) • e₀ ∈ (closedBall (0 : EuclideanSpace ℝ (Fin m)) R)ᶜ := by
      rw [mem_compl_iff, mem_closedBall_zero_iff, not_le, norm_smul]
      have hpos : 0 < R + 1 := by linarith
      have he₀ : ‖e₀‖ = 1 := by simp [e₀]
      rw [he₀, mul_one, Real.norm_of_nonneg hpos.le]
      linarith
    have hc_pos : 0 < gaussianMeasure m (ball (0 : EuclideanSpace ℝ (Fin m)) R)ᶜ :=
      (isClosed_closedBall.isOpen_compl.measure_pos (gaussianMeasure m) ⟨(R + 1) • e₀, hx₀⟩
        ).trans_le (measure_mono (compl_subset_compl.2 ball_subset_closedBall))
    have hsum : gaussianMeasure m (ball (0 : EuclideanSpace ℝ (Fin m)) R) +
        gaussianMeasure m (ball (0 : EuclideanSpace ℝ (Fin m)) R)ᶜ = 1 := by
      rw [measure_add_measure_compl measurableSet_ball, measure_univ]
    have hle_one : gaussianMeasure m (ball (0 : EuclideanSpace ℝ (Fin m)) R) ≤ 1 := by
      rw [← measure_univ (μ := gaussianMeasure m)]
      exact measure_mono (subset_univ _)
    refine lt_of_le_of_ne hle_one fun h1 ↦ hc_pos.ne' ?_
    rw [h1] at hsum
    exact (ENNReal.add_right_inj ENNReal.one_ne_top).1 (hsum.trans (add_zero 1).symm)

/-- Real-valued strict upper bound `(gaussianMeasure m (ball 0 R)).toReal < 1` for $1 \le m$. -/
theorem gaussianMeasure_ball_toReal_lt_one {m : ℕ} (hm : 1 ≤ m) (R : ℝ) :
    (gaussianMeasure m (ball (0 : EuclideanSpace ℝ (Fin m)) R)).toReal < 1 := by
  rw [← ENNReal.toReal_one]
  exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.one_ne_top).2
    (gaussianMeasure_ball_lt_one hm R)

/-- As $R \to +\infty$, `(gaussianMeasure m (ball 0 R)).toReal` tends to `1`. -/
theorem tendsto_gaussianMeasure_ball_toReal_atTop (m : ℕ) :
    Tendsto (fun R : ℝ ↦ (gaussianMeasure m (ball (0 : EuclideanSpace ℝ (Fin m)) R)).toReal)
      atTop (𝓝 1) := by
  have hunion : (⋃ n : ℕ, ball (0 : EuclideanSpace ℝ (Fin m)) (n : ℝ)) = Set.univ :=
    eq_univ_of_forall fun x ↦
      let ⟨n, hn⟩ := exists_nat_gt ‖x‖
      mem_iUnion.2 ⟨n, mem_ball_zero_iff.2 hn⟩
  have hseq_enn : Tendsto (fun n : ℕ ↦ gaussianMeasure m
      (ball (0 : EuclideanSpace ℝ (Fin m)) (n : ℝ))) atTop (𝓝 1) := by
    have h1 := tendsto_measure_iUnion_atTop (μ := gaussianMeasure m)
      (s := fun n : ℕ ↦ ball (0 : EuclideanSpace ℝ (Fin m)) (n : ℝ))
      (fun a b hab ↦ ball_subset_ball (Nat.cast_le.2 hab))
    rwa [hunion, measure_univ] at h1
  have hseq : Tendsto (fun n : ℕ ↦ (gaussianMeasure m
      (ball (0 : EuclideanSpace ℝ (Fin m)) (n : ℝ))).toReal) atTop (𝓝 1) := by
    simpa only [Function.comp_def, ENNReal.toReal_one] using
      (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hseq_enn
  rw [Metric.tendsto_atTop] at hseq ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hseq ε hε
  refine ⟨(N : ℝ), fun R hR ↦ ?_⟩
  have hRN : (gaussianMeasure m (ball (0 : EuclideanSpace ℝ (Fin m)) (N : ℝ))).toReal ≤
      (gaussianMeasure m (ball (0 : EuclideanSpace ℝ (Fin m)) R)).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (ball_subset_ball hR))
  have hle1 : (gaussianMeasure m (ball (0 : EuclideanSpace ℝ (Fin m)) R)).toReal ≤ 1 := by
    have hle : gaussianMeasure m (ball (0 : EuclideanSpace ℝ (Fin m)) R) ≤
        gaussianMeasure m Set.univ := measure_mono (subset_univ _)
    rw [measure_univ] at hle
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hle
  have hdN := hN N le_rfl
  rw [Real.dist_eq, abs_lt] at hdN ⊢
  exact ⟨by linarith, by linarith⟩

/-- For any subset $\Omega \subseteq \mathbb{R}^m$ ($1 \le m$) with
$0 < \gamma_m(\Omega) < 1$, there exists a unique radius $R > 0$ such that
$\gamma_m(B_R) = \gamma_m(\Omega)$. -/
theorem existsUnique_ball_radius_gaussianMeasure_eq {m : ℕ} (hm : 1 ≤ m)
    {Ω : Set (EuclideanSpace ℝ (Fin m))}
    (hpos : 0 < gaussianMeasure m Ω) (hlt : gaussianMeasure m Ω < 1) :
    ∃! R : ℝ, 0 < R ∧
      gaussianMeasure m (ball (0 : EuclideanSpace ℝ (Fin m)) R) = gaussianMeasure m Ω := by
  let φ : ℝ → ℝ :=
    fun R ↦ (gaussianMeasure m (ball (0 : EuclideanSpace ℝ (Fin m)) R)).toReal
  let v : ℝ := (gaussianMeasure m Ω).toReal
  have hv_pos : 0 < v := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  have hv_lt : v < 1 := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.one_ne_top).2 hlt
  have hφ0 : φ 0 = 0 := by
    dsimp only [φ]
    rw [ball_zero, measure_empty, ENNReal.toReal_zero]
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.1
    ((tendsto_gaussianMeasure_ball_toReal_atTop m).eventually (Ioi_mem_nhds hv_lt))
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hv_lt_M : v < φ M := hM₀ M (le_max_left _ _)
  obtain ⟨R, hR_mem, hφR⟩ := intermediate_value_Icc hM_pos.le
    (continuous_gaussianMeasure_ball_toReal m hm).continuousOn
    ⟨by linarith [hφ0], hv_lt_M.le⟩
  have hR_pos : 0 < R := by
    rcases eq_or_lt_of_le hR_mem.1 with rfl | hposR
    · linarith
    · exact hposR
  have hR_eq : gaussianMeasure m (ball (0 : EuclideanSpace ℝ (Fin m)) R) = gaussianMeasure m Ω :=
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 hφR
  refine ⟨R, ⟨hR_pos, hR_eq⟩, fun R' ⟨hR'_pos, hR'_eq⟩ ↦ ?_⟩
  have hφR' : φ R' = φ R := by
    dsimp only [φ]
    rw [hR'_eq, hR_eq]
  exact (strictMonoOn_gaussianMeasure_ball_toReal m hm).injOn hR'_pos.le hR_pos.le hφR'

/-- Specialization of `existsUnique_ball_radius_gaussianMeasure_eq` to a nonempty open set
$\Omega \subseteq \mathbb{R}^m$ ($1 \le m$) with $\gamma_m(\Omega) < 1$. -/
theorem existsUnique_ball_radius_gaussianMeasure_eq_of_nonempty {m : ℕ} (hm : 1 ≤ m)
    {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin m))).Nonempty)
    (hlt : gaussianMeasure m (Ω : Set (EuclideanSpace ℝ (Fin m))) < 1) :
    ∃! R : ℝ, 0 < R ∧
      gaussianMeasure m (ball (0 : EuclideanSpace ℝ (Fin m)) R) =
        gaussianMeasure m (Ω : Set (EuclideanSpace ℝ (Fin m))) :=
  existsUnique_ball_radius_gaussianMeasure_eq hm
    (Ω.isOpen.measure_pos (gaussianMeasure m) hne) hlt

end BallGaussianMeasure

/-! ### 2. Gaussian Symmetrization Monotonicity and Bounded Integrability Helpers -/

section GaussianSymmetrization

/-- Any continuous bounded function on `ℝ^m` is integrable under `gaussianMeasure m`. -/
theorem integrable_of_continuous_bounded {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : Continuous f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    Integrable f (gaussianMeasure m) :=
  (MemLp.of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)).integrable le_rfl

/-- Any continuous bounded function on `ℝ^m` is integrable on every subset `s` under
`gaussianMeasure m`. -/
theorem integrableOn_of_continuous_bounded {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : Continuous f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C)
    (s : Set (EuclideanSpace ℝ (Fin m))) :
    IntegrableOn f s (gaussianMeasure m) :=
  (integrable_of_continuous_bounded hf hC).integrableOn

/-- If $h : \mathbb{R} \to \mathbb{R}$ is continuous and bounded on $[0, \infty)$, then
$x \mapsto h(\|x\|)$ is integrable on all of $\mathbb{R}^m$ under `gaussianMeasure m`. -/
theorem integrable_comp_norm_of_continuousOn_bounded {m : ℕ} {h : ℝ → ℝ}
    (hh : ContinuousOn h (Ici 0)) {C : ℝ} (hC : ∀ r : ℝ, 0 ≤ r → |h r| ≤ C) :
    Integrable (fun x : EuclideanSpace ℝ (Fin m) ↦ h ‖x‖) (gaussianMeasure m) :=
  integrable_of_continuous_bounded
    (hh.comp_continuous continuous_norm fun x ↦ norm_nonneg x)
    fun x ↦ Real.norm_eq_abs _ ▸ hC ‖x‖ (norm_nonneg x)

/-- If $h : \mathbb{R} \to \mathbb{R}$ is continuous and bounded on $[0, \infty)$, then
$x \mapsto h(\|x\|)$ is integrable on every subset `s` under `gaussianMeasure m`. -/
theorem integrableOn_comp_norm_of_continuousOn_bounded {m : ℕ} {h : ℝ → ℝ}
    (hh : ContinuousOn h (Ici 0)) {C : ℝ} (hC : ∀ r : ℝ, 0 ≤ r → |h r| ≤ C)
    (s : Set (EuclideanSpace ℝ (Fin m))) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin m) ↦ h ‖x‖) s (gaussianMeasure m) :=
  (integrable_comp_norm_of_continuousOn_bounded hh hC).integrableOn

/-- Integrability of $x \mapsto G(\|x\|)^2$ on any subset of $\mathbb{R}^m$ under
`gaussianMeasure m`. -/
theorem integrableOn_radialExtension_sq (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    (s : Set (EuclideanSpace ℝ (Fin m))) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin m) ↦ radialExtension m hm hR ‖x‖ ^ 2) s
      (gaussianMeasure m) := by
  have hcont : Continuous (fun r : ℝ ↦ radialExtension m hm hR r ^ 2) :=
    (contDiff_one_radialExtension m hm hR).continuous.pow 2
  refine integrableOn_comp_norm_of_continuousOn_bounded hcont.continuousOn
    (C := radialBallEigenfun m hm hR R ^ 2) (fun r hr ↦ ?_) s
  rw [abs_of_nonneg (sq_nonneg _)]
  have hle : radialExtension m hm hR r ≤ radialBallEigenfun m hm hR R := by
    rcases le_or_gt r R with hrR | hrR
    · rw [radialExtension_of_le m hm hR hrR]
      exact (strictMonoOn_radialBallEigenfun m hm hR).monotoneOn ⟨hr, hrR⟩ ⟨hR.le, le_rfl⟩ hrR
    · rw [radialExtension_of_gt m hm hR hrR]
  exact pow_le_pow_left₀ (radialExtension_nonneg m hm hR hr) hle 2

/-- Integrability of $x \mapsto Y_{\mathrm{ext}}(\|x\|)^2$ on any subset of $\mathbb{R}^m$ under
`gaussianMeasure m`. -/
theorem integrableOn_radialDivExtension_sq (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    (s : Set (EuclideanSpace ℝ (Fin m))) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin m) ↦ radialDivExtension m hm hR ‖x‖ ^ 2) s
      (gaussianMeasure m) := by
  have hcont : Continuous (fun r : ℝ ↦ radialDivExtension m hm hR r ^ 2) :=
    (contDiff_one_radialDivExtension m hm hR).continuous.pow 2
  refine integrableOn_comp_norm_of_continuousOn_bounded hcont.continuousOn
    (C := 1) (fun r hr ↦ ?_) s
  rw [abs_of_nonneg (sq_nonneg _)]
  simpa using pow_le_pow_left₀ (radialDivExtension_pos m hm hR hr).le
    (radialDivExtension_le_one m hm hR hr) 2

private lemma integrableOn_ball_comp_norm_of_antitoneOn {m : ℕ} {R : ℝ} {h : ℝ → ℝ}
    (hh : AntitoneOn h (Ici 0)) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin m) ↦ h ‖x‖)
      (ball (0 : EuclideanSpace ℝ (Fin m)) R) (gaussianMeasure m) := by
  rcases le_or_gt R 0 with hR0 | hRpos
  · rw [ball_eq_empty.2 hR0]
    exact integrableOn_empty
  · let hClamp : ℝ → ℝ := fun r ↦ h (max 0 r)
    have hhClamp_anti : Antitone hClamp := fun a b hab ↦
      hh (le_max_left 0 a) (le_max_left 0 b) (max_le_max_left 0 hab)
    have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin m) ↦ h ‖x‖) := by
      have heq : (fun x : EuclideanSpace ℝ (Fin m) ↦ h ‖x‖) =
          fun x ↦ hClamp ‖x‖ := by
        ext x
        dsimp only [hClamp]
        rw [max_eq_right (norm_nonneg x)]
      rw [heq]
      exact hhClamp_anti.measurable.comp continuous_norm.measurable
    let M : ℝ := max |h 0| |h R|
    refine Integrable.mono' (integrableOn_const (C := M)
      (measure_ne_top (gaussianMeasure m) _)) hmeas.aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_ball]
    filter_upwards with x hx
    rw [mem_ball_zero_iff] at hx
    have hlow : h R ≤ h ‖x‖ := hh (norm_nonneg x) hRpos.le hx.le
    have hhigh : h ‖x‖ ≤ h 0 := hh le_rfl (norm_nonneg x) (norm_nonneg x)
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_, ?_⟩
    · have h1 : -M ≤ -|h R| := neg_le_neg (le_max_right |h 0| |h R|)
      have h2 : -|h R| ≤ h R := neg_abs_le (h R)
      linarith
    · have h1 : h 0 ≤ |h 0| := le_abs_self (h 0)
      have h2 : |h 0| ≤ M := le_max_left |h 0| |h R|
      linarith

/-- Gaussian symmetrization inequality for nonincreasing radial profiles: if $B_R$ is the
centered ball with $\gamma_m(B_R) = \gamma_m(\Omega)$ and $h$ is antitone on $[0, \infty)$, then
$\int_\Omega h(\|x\|)\,d\gamma_m \le \int_{B_R} h(\|x\|)\,d\gamma_m$. -/
theorem gaussian_symmetrization_antitone {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin m))} (hΩ : MeasurableSet Ω)
    {R : ℝ} (hR : 0 ≤ R)
    (hvol : gaussianMeasure m (ball (0 : EuclideanSpace ℝ (Fin m)) R) = gaussianMeasure m Ω)
    {h : ℝ → ℝ} (hh : AntitoneOn h (Ici 0))
    (hintΩ : IntegrableOn (fun x ↦ h ‖x‖) Ω (gaussianMeasure m)) :
    ∫ x in Ω, h ‖x‖ ∂gaussianMeasure m ≤
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin m)) R, h ‖x‖ ∂gaussianMeasure m := by
  let B : Set (EuclideanSpace ℝ (Fin m)) := ball 0 R
  let μ := gaussianMeasure m
  have hintB : IntegrableOn (fun x ↦ h ‖x‖) B μ := integrableOn_ball_comp_norm_of_antitoneOn hh
  have hB : MeasurableSet B := measurableSet_ball
  have hdiff_eq : μ (Ω \ B) = μ (B \ Ω) := by
    have h1 := measure_inter_add_sdiff Ω hB (μ := μ)
    have h2 := measure_inter_add_sdiff B hΩ (μ := μ)
    rw [inter_comm B Ω, hvol] at h2
    exact (ENNReal.add_right_inj (measure_ne_top μ _)).1 (h1.trans h2.symm)
  have hle_out : ∫ x in Ω \ B, h ‖x‖ ∂μ ≤ (μ (Ω \ B)).toReal * h R := by
    have hmono := setIntegral_mono_on (hintΩ.mono_set sdiff_subset)
      (integrableOn_const (C := h R) (measure_ne_top μ _)) (hΩ.diff hB) fun x hx ↦
        hh hR (norm_nonneg x) (not_lt.1 (by simpa only [B, mem_ball_zero_iff] using hx.2))
    rwa [setIntegral_const, Measure.real_def, smul_eq_mul] at hmono
  have hge_in : (μ (B \ Ω)).toReal * h R ≤ ∫ x in B \ Ω, h ‖x‖ ∂μ := by
    have hmono := setIntegral_mono_on (integrableOn_const (C := h R) (measure_ne_top μ _))
      (hintB.mono_set sdiff_subset) (hB.diff hΩ) fun x hx ↦
        hh (norm_nonneg x) hR (by simpa only [B, mem_ball_zero_iff] using hx.1 : ‖x‖ < R).le
    rwa [setIntegral_const, Measure.real_def, smul_eq_mul] at hmono
  have hsplitΩ : ∫ x in Ω, h ‖x‖ ∂μ =
      (∫ x in Ω ∩ B, h ‖x‖ ∂μ) + ∫ x in Ω \ B, h ‖x‖ ∂μ := by
    conv_lhs => rw [← inter_union_sdiff Ω B]
    exact setIntegral_union disjoint_sdiff_inter.symm (hΩ.diff hB)
      (hintΩ.mono_set inter_subset_left) (hintΩ.mono_set sdiff_subset)
  have hsplitB : ∫ x in B, h ‖x‖ ∂μ =
      (∫ x in Ω ∩ B, h ‖x‖ ∂μ) + ∫ x in B \ Ω, h ‖x‖ ∂μ := by
    have hunion : (Ω ∩ B) ∪ (B \ Ω) = B := inter_comm Ω B ▸ inter_union_sdiff B Ω
    conv_lhs => rw [← hunion]
    exact setIntegral_union (inter_comm Ω B ▸ disjoint_sdiff_inter.symm) (hB.diff hΩ)
      (hintB.mono_set inter_subset_right) (hintB.mono_set sdiff_subset)
  rw [hsplitΩ, hsplitB]
  rw [hdiff_eq] at hle_out
  linarith

/-- Gaussian symmetrization inequality for nondecreasing radial profiles: if $B_R$ is the
centered ball with $\gamma_m(B_R) = \gamma_m(\Omega)$ and $h$ is monotone on $[0, \infty)$, then
$\int_{B_R} h(\|x\|)\,d\gamma_m \le \int_\Omega h(\|x\|)\,d\gamma_m$. -/
theorem gaussian_symmetrization_monotone {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin m))} (hΩ : MeasurableSet Ω)
    {R : ℝ} (hR : 0 ≤ R)
    (hvol : gaussianMeasure m (ball (0 : EuclideanSpace ℝ (Fin m)) R) = gaussianMeasure m Ω)
    {h : ℝ → ℝ} (hh : MonotoneOn h (Ici 0))
    (hintΩ : IntegrableOn (fun x ↦ h ‖x‖) Ω (gaussianMeasure m)) :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin m)) R, h ‖x‖ ∂gaussianMeasure m ≤
      ∫ x in Ω, h ‖x‖ ∂gaussianMeasure m := by
  have hneg := gaussian_symmetrization_antitone hΩ hR hvol hh.neg hintΩ.neg
  simp only [integral_neg, neg_le_neg_iff] at hneg
  exact hneg

end GaussianSymmetrization

/-! ### 3. Coordinate-Square Spherical Symmetry and Radial-Derivative Comparison -/

section SphericalSymmetryAndComparison

private lemma abs_coord_mul_div_norm_sq_le_one {m : ℕ} (x : EuclideanSpace ℝ (Fin m))
    (i j : Fin m) :
    |x i * x j / ‖x‖ ^ 2| ≤ 1 := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hx)
    have hxi : |x i| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
    have hxj : |x j| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x j
    rw [abs_div, abs_mul, abs_of_pos hpos, div_le_one hpos, sq]
    exact mul_le_mul hxi hxj (abs_nonneg _) (norm_nonneg x)

private lemma integrableOn_radial_mul_coord_prod {m : ℕ} {s : Set (EuclideanSpace ℝ (Fin m))}
    {f : ℝ → ℝ}
    (hf : IntegrableOn (fun x : EuclideanSpace ℝ (Fin m) ↦ f ‖x‖) s (gaussianMeasure m))
    (i j : Fin m) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin m) ↦ f ‖x‖ * (x i * x j / ‖x‖ ^ 2)) s
      (gaussianMeasure m) := by
  have hmeas_coord : Measurable (fun x : EuclideanSpace ℝ (Fin m) ↦ x i * x j / ‖x‖ ^ 2) :=
    (((EuclideanSpace.proj i).continuous.measurable.mul
      (EuclideanSpace.proj j).continuous.measurable).div
      (continuous_norm.measurable.pow_const 2))
  refine hf.norm.mono' (hf.aestronglyMeasurable.mul hmeas_coord.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left (abs_coord_mul_div_norm_sq_le_one x i j) (abs_nonneg _)

private lemma preimage_ball_linearIsometryEquiv {m : ℕ}
    (T : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) (R : ℝ) :
    T ⁻¹' ball (0 : EuclideanSpace ℝ (Fin m)) R = ball (0 : EuclideanSpace ℝ (Fin m)) R := by
  ext x
  simp

/-- Coordinate-square spherical symmetry on `ball 0 R`: for any $1 \le m$, $f : \mathbb{R} \to
\mathbb{R}$ with $x \mapsto f(\|x\|)$ integrable on `ball 0 R`, and coordinate index `i : Fin m`,
$$\int_{B_R} f(\|x\|) \frac{x_i^2}{\|x\|^2}\,d\gamma_m =
  \frac{1}{m} \int_{B_R} f(\|x\|)\,d\gamma_m.$$ -/
theorem setIntegral_radial_mul_coord_sq_div_norm_sq_ball (m : ℕ) (hm : 1 ≤ m) {R : ℝ}
    {f : ℝ → ℝ}
    (hf : IntegrableOn (fun x : EuclideanSpace ℝ (Fin m) ↦ f ‖x‖)
      (ball (0 : EuclideanSpace ℝ (Fin m)) R) (gaussianMeasure m))
    (i : Fin m) :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin m)) R,
        f ‖x‖ * ((x i) ^ 2 / ‖x‖ ^ 2) ∂gaussianMeasure m =
      (1 / (m : ℝ)) *
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin m)) R, f ‖x‖ ∂gaussianMeasure m := by
  let B : Set (EuclideanSpace ℝ (Fin m)) := ball 0 R
  let μ := gaussianMeasure m
  have hswap : ∀ j : Fin m,
      ∫ x in B, f ‖x‖ * ((x j) ^ 2 / ‖x‖ ^ 2) ∂μ =
        ∫ x in B, f ‖x‖ * ((x i) ^ 2 / ‖x‖ ^ 2) ∂μ := by
    intro j
    rw [← setIntegral_gaussian_comp_linearIsometryEquiv (coordSwapEquiv m i j) measurableSet_ball
      (preimage_ball_linearIsometryEquiv (coordSwapEquiv m i j) R)]
    exact setIntegral_congr_fun measurableSet_ball fun x _ ↦ by simp [Equiv.swap_apply_right]
  have hsum : ∑ j : Fin m, ∫ x in B, f ‖x‖ * ((x j) ^ 2 / ‖x‖ ^ 2) ∂μ =
      (m : ℝ) * ∫ x in B, f ‖x‖ * ((x i) ^ 2 / ‖x‖ ^ 2) ∂μ := by simp [hswap]
  have hint : ∀ j : Fin m,
      IntegrableOn (fun x : EuclideanSpace ℝ (Fin m) ↦ f ‖x‖ * ((x j) ^ 2 / ‖x‖ ^ 2)) B μ :=
    fun j ↦ by simpa only [sq] using integrableOn_radial_mul_coord_prod hf j j
  have hsum_int : ∑ j : Fin m, ∫ x in B, f ‖x‖ * ((x j) ^ 2 / ‖x‖ ^ 2) ∂μ =
      ∫ x in B, f ‖x‖ ∂μ := by
    rw [← integral_finsetSum Finset.univ fun j _ ↦ hint j]
    have hae_ne : ∀ᵐ x ∂μ.restrict B, x ≠ 0 :=
      ae_restrict_of_ae (compl_mem_ae_iff.2 (gaussianMeasure_singleton_eq_zero hm 0))
    refine integral_congr_ae ?_
    filter_upwards [hae_ne] with x hx
    have hnorm_sq : ∑ j : Fin m, (x j) ^ 2 = ‖x‖ ^ 2 := by
      simpa only [EuclideanSpace.inner_basisFun_real, EuclideanSpace.basisFun_inner,
        real_inner_self_eq_norm_sq, sq] using
        (EuclideanSpace.basisFun (Fin m) ℝ).sum_inner_mul_inner x x
    rw [← Finset.mul_sum, ← Finset.sum_div, hnorm_sq,
      div_self (pow_ne_zero 2 (norm_ne_zero_iff.2 hx)), mul_one]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [eq_comm, one_div, inv_mul_eq_iff_eq_mul₀ hm_ne, ← hsum, hsum_int]

/-- Directional-square spherical symmetry on `ball 0 R` for an arbitrary vector
$a \in \mathbb{R}^m$. -/
theorem setIntegral_radial_mul_inner_sq_div_norm_sq_ball (m : ℕ) (hm : 1 ≤ m) {R : ℝ}
    {f : ℝ → ℝ} (hf : IntegrableOn (fun x : EuclideanSpace ℝ (Fin m) ↦ f ‖x‖)
      (ball (0 : EuclideanSpace ℝ (Fin m)) R) (gaussianMeasure m))
    (a : EuclideanSpace ℝ (Fin m)) :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin m)) R,
        f ‖x‖ * (⟪a, x⟫_ℝ ^ 2 / ‖x‖ ^ 2) ∂gaussianMeasure m =
      (‖a‖ ^ 2 / (m : ℝ)) *
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin m)) R, f ‖x‖ ∂gaussianMeasure m := by
  let B : Set (EuclideanSpace ℝ (Fin m)) := ball 0 R
  let μ := gaussianMeasure m
  have hoff : ∀ j k : Fin m, j ≠ k →
      ∫ x in B, f ‖x‖ * (x j * x k / ‖x‖ ^ 2) ∂μ = 0 := by
    intro j k hjk
    have heq := setIntegral_gaussian_comp_linearIsometryEquiv (coordNegEquiv m j)
      measurableSet_ball (preimage_ball_linearIsometryEquiv (coordNegEquiv m j) R)
      (fun x ↦ f ‖x‖ * (x j * x k / ‖x‖ ^ 2))
    have hneg : ∫ x in B,
          (fun y ↦ f ‖y‖ * (y j * y k / ‖y‖ ^ 2)) (coordNegEquiv m j x) ∂μ =
        -(∫ x in B, f ‖x‖ * (x j * x k / ‖x‖ ^ 2) ∂μ) := by
      rw [← integral_neg]
      refine setIntegral_congr_fun measurableSet_ball fun x _ ↦ ?_
      dsimp only
      have hj1 : coordNegEquiv m j x j = -x j := by simp
      have hk1 : coordNegEquiv m j x k = x k := by
        rw [coordNegEquiv_apply]; exact ite_eq_right_iff.mpr fun h ↦ (hjk h.symm).elim
      rw [LinearIsometryEquiv.norm_map, hj1, hk1]
      ring
    linarith
  have hpoint : ∀ x : EuclideanSpace ℝ (Fin m),
      f ‖x‖ * (⟪a, x⟫_ℝ ^ 2 / ‖x‖ ^ 2) =
        ∑ j : Fin m, ∑ k : Fin m, (a j * a k) * (f ‖x‖ * (x j * x k / ‖x‖ ^ 2)) := by
    intro x
    have hinner : ⟪a, x⟫_ℝ = ∑ j : Fin m, a j * x j := by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hinner, sq, Finset.sum_mul_sum, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [hpoint]
  rw [integral_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum Finset.univ fun k _ ↦
    (integrableOn_radial_mul_coord_prod hf j k).const_mul (a j * a k)]
  have hrow : ∀ j : Fin m,
      (∫ x in B, ∑ k : Fin m, (a j * a k) * (f ‖x‖ * (x j * x k / ‖x‖ ^ 2)) ∂μ) =
        a j ^ 2 * ((1 / (m : ℝ)) * ∫ x in B, f ‖x‖ ∂μ) := by
    intro j
    rw [integral_finsetSum Finset.univ fun k _ ↦
      (integrableOn_radial_mul_coord_prod hf j k).const_mul (a j * a k), Finset.sum_eq_single j]
    · rw [integral_const_mul, ← sq (a j)]
      have hjj : (fun x : EuclideanSpace ℝ (Fin m) ↦ f ‖x‖ * (x j * x j / ‖x‖ ^ 2)) =
          fun x ↦ f ‖x‖ * ((x j) ^ 2 / ‖x‖ ^ 2) := funext fun x ↦ by rw [sq (x j)]
      rw [hjj, setIntegral_radial_mul_coord_sq_div_norm_sq_ball m hm hf j]
    · intro k _ hkj; rw [integral_const_mul, hoff j k hkj.symm, mul_zero]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  rw [Finset.sum_congr rfl fun j _ ↦ hrow j, ← Finset.sum_mul]
  have ha_sq : ∑ j : Fin m, a j ^ 2 = ‖a‖ ^ 2 := by
    simpa only [EuclideanSpace.inner_basisFun_real, EuclideanSpace.basisFun_inner,
      real_inner_self_eq_norm_sq, sq] using
      (EuclideanSpace.basisFun (Fin m) ℝ).sum_inner_mul_inner a a
  rw [ha_sq]
  ring

/-- `radialExtensionDeriv m hm hR r = 0` for all $r \ge R$ (including $r = R$). -/
theorem radialExtensionDeriv_eq_zero_of_le (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    {r : ℝ} (hr : R ≤ r) :
    radialExtensionDeriv m hm hR r = 0 := by
  rcases eq_or_lt_of_le hr with rfl | hgt
  · rw [radialExtensionDeriv_of_le m hm hR le_rfl, deriv_radialBallEigenfun_right]
  · exact radialExtensionDeriv_of_gt m hm hR hgt

/-- `radialExtensionDeriv m hm hR` is continuous on $\mathbb{R}$. -/
theorem continuous_radialExtensionDeriv (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) :
    Continuous (radialExtensionDeriv m hm hR) := by
  have heq : radialExtensionDeriv m hm hR = deriv (radialExtension m hm hR) :=
    funext fun r ↦ (hasDerivAt_radialExtension m hm hR r).deriv.symm
  rw [heq]
  exact (contDiff_one_iff_deriv.1 (contDiff_one_radialExtension m hm hR)).2

/-- Global integrability of $x \mapsto G'(\|x\|)^2$ under `gaussianMeasure m`. -/
theorem integrable_radialExtensionDeriv_sq (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) :
    Integrable (fun x : EuclideanSpace ℝ (Fin m) ↦ radialExtensionDeriv m hm hR ‖x‖ ^ 2)
      (gaussianMeasure m) := by
  have hcont : Continuous (fun r : ℝ ↦ radialExtensionDeriv m hm hR r ^ 2) :=
    (continuous_radialExtensionDeriv m hm hR).pow 2
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine integrable_comp_norm_of_continuousOn_bounded hcont.continuousOn
    (C := max C 0) fun r hr ↦ ?_
  rcases le_or_gt r R with hrR | hrR
  · have h1 := hC r ⟨hr, hrR⟩
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (le_max_left _ _)
  · rw [radialExtensionDeriv_of_gt m hm hR hrR, zero_pow two_ne_zero, abs_zero]
    exact le_max_right _ _

/-- Integrability of $x \mapsto G'(\|x\|)^2$ on any subset of $\mathbb{R}^m$ under
`gaussianMeasure m`. -/
theorem integrableOn_radialExtensionDeriv_sq (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    (s : Set (EuclideanSpace ℝ (Fin m))) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin m) ↦ radialExtensionDeriv m hm hR ‖x‖ ^ 2) s
      (gaussianMeasure m) :=
  (integrable_radialExtensionDeriv_sq m hm hR).integrableOn

/-- Radial-derivative directional upper bound on any measurable set $s \subseteq \mathbb{R}^m$:
$$\int_s G'(\|x\|)^2 \frac{\langle a, x \rangle^2}{\|x\|^2}\,d\gamma_m \le
  \frac{\|a\|^2}{m} \int_{B_R} G'(\|x\|)^2\,d\gamma_m.$$ -/
theorem setIntegral_radialExtensionDeriv_sq_inner_le (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    {s : Set (EuclideanSpace ℝ (Fin m))} (hs : MeasurableSet s)
    (a : EuclideanSpace ℝ (Fin m)) :
    ∫ x in s, radialExtensionDeriv m hm hR ‖x‖ ^ 2 * (⟪a, x⟫_ℝ ^ 2 / ‖x‖ ^ 2)
        ∂gaussianMeasure m ≤
      (‖a‖ ^ 2 / (m : ℝ)) *
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin m)) R,
          radialExtensionDeriv m hm hR ‖x‖ ^ 2 ∂gaussianMeasure m := by
  let B : Set (EuclideanSpace ℝ (Fin m)) := ball 0 R
  let μ := gaussianMeasure m
  let φ : EuclideanSpace ℝ (Fin m) → ℝ :=
    fun x ↦ radialExtensionDeriv m hm hR ‖x‖ ^ 2 * (⟪a, x⟫_ℝ ^ 2 / ‖x‖ ^ 2)
  have hφ_int : Integrable φ μ := by
    have hG_int : Integrable (fun x : EuclideanSpace ℝ (Fin m) ↦
        radialExtensionDeriv m hm hR ‖x‖ ^ 2 * ‖a‖ ^ 2) μ :=
      (integrable_radialExtensionDeriv_sq m hm hR).mul_const (‖a‖ ^ 2)
    have hmeas : Measurable φ :=
      (((continuous_radialExtensionDeriv m hm hR).comp continuous_norm).pow 2).measurable.mul
        ((((innerSL ℝ a).continuous.pow 2).measurable).div
          (continuous_norm.measurable.pow_const 2))
    refine hG_int.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    dsimp only [φ]
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) (sq_nonneg _)))]
    by_cases hx : x = 0
    · subst hx
      simp only [inner_zero_right, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        norm_zero, div_zero, mul_zero]
      positivity
    · have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hx)
      have hcs : ⟪a, x⟫_ℝ ^ 2 ≤ ‖a‖ ^ 2 * ‖x‖ ^ 2 := by
        have h2 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm a x) 2
        rwa [sq_abs, mul_pow] at h2
      exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hpos).2 hcs) (sq_nonneg _)
  rw [← setIntegral_radial_mul_inner_sq_div_norm_sq_ball m hm
    (f := fun r ↦ radialExtensionDeriv m hm hR r ^ 2)
    (integrableOn_radialExtensionDeriv_sq m hm hR B) a]
  rw [← integral_indicator hs, ← integral_indicator measurableSet_ball]
  refine integral_mono (hφ_int.indicator hs) (hφ_int.indicator measurableSet_ball) fun x ↦ ?_
  by_cases hxB : x ∈ B
  · rw [indicator_of_mem hxB]
    by_cases hxs : x ∈ s
    · rw [indicator_of_mem hxs]
    · rw [indicator_of_notMem hxs]
      exact mul_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) (sq_nonneg _))
  · rw [indicator_of_notMem hxB]
    have hxR : R ≤ ‖x‖ := not_lt.1 (by simpa only [B, mem_ball_zero_iff] using hxB)
    have h0 : φ x = 0 := by
      dsimp only [φ]
      rw [radialExtensionDeriv_eq_zero_of_le m hm hR hxR, zero_pow two_ne_zero, zero_mul]
    by_cases hxs : x ∈ s
    · rw [indicator_of_mem hxs]
      exact h0.le
    · rw [indicator_of_notMem hxs]

/-- Coordinate radial-derivative upper bound on any open domain $\Omega \subseteq \mathbb{R}^m$. -/
theorem setIntegral_radialExtensionDeriv_sq_coord_le (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    (Ω : Opens (EuclideanSpace ℝ (Fin m))) (i : Fin m) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin m))),
        radialExtensionDeriv m hm hR ‖x‖ ^ 2 *
          (⟪EuclideanSpace.single i (1 : ℝ), x⟫_ℝ ^ 2 / ‖x‖ ^ 2) ∂gaussianMeasure m ≤
      (1 / (m : ℝ)) *
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin m)) R,
          radialExtensionDeriv m hm hR ‖x‖ ^ 2 ∂gaussianMeasure m := by
  have h := setIntegral_radialExtensionDeriv_sq_inner_le m hm hR Ω.isOpen.measurableSet
    (EuclideanSpace.single i (1 : ℝ))
  have hnorm : ‖EuclideanSpace.single i (1 : ℝ)‖ ^ 2 = 1 := by simp
  rwa [hnorm] at h

/-- If the sum over an orthonormal basis `b` of the directional radial-derivative integrals on
$\Omega$ attains the ball integral $\int_{B_R} G'(\|x\|)^2\,d\gamma_m$, then
$\gamma_m(B_R \setminus \Omega) = 0$. -/
theorem gaussianMeasure_ball_diff_eq_zero_of_orthonormalBasis_sum_eq (m : ℕ) (hm : 1 ≤ m)
    {R : ℝ} (hR : 0 < R) (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)))
    (hsum : ∑ i : Fin m,
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin m))),
          radialExtensionDeriv m hm hR ‖x‖ ^ 2 * (⟪b i, x⟫_ℝ ^ 2 / ‖x‖ ^ 2)
            ∂gaussianMeasure m) =
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin m)) R,
        radialExtensionDeriv m hm hR ‖x‖ ^ 2 ∂gaussianMeasure m) :
    gaussianMeasure m
      (ball (0 : EuclideanSpace ℝ (Fin m)) R \ (Ω : Set (EuclideanSpace ℝ (Fin m)))) = 0 := by
  let U : Set (EuclideanSpace ℝ (Fin m)) := Ω
  let B : Set (EuclideanSpace ℝ (Fin m)) := ball 0 R
  let μ := gaussianMeasure m
  let G2 : EuclideanSpace ℝ (Fin m) → ℝ := fun x ↦ radialExtensionDeriv m hm hR ‖x‖ ^ 2
  have hU : MeasurableSet U := Ω.isOpen.measurableSet
  have hB : MeasurableSet B := measurableSet_ball
  have hint_term : ∀ i : Fin m,
      IntegrableOn (fun x ↦ G2 x * (⟪b i, x⟫_ℝ ^ 2 / ‖x‖ ^ 2)) U μ := by
    intro i
    have hG := integrableOn_radialExtensionDeriv_sq m hm hR U
    have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin m) ↦
        G2 x * (⟪b i, x⟫_ℝ ^ 2 / ‖x‖ ^ 2)) :=
      (((continuous_radialExtensionDeriv m hm hR).comp continuous_norm).pow 2).measurable.mul
        ((((innerSL ℝ (b i)).continuous.pow 2).measurable).div
          (continuous_norm.measurable.pow_const 2))
    refine hG.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) (sq_nonneg _)))]
    by_cases hx : x = 0
    · subst hx
      simp only [inner_zero_right, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        norm_zero, div_zero, mul_zero]
      positivity
    · have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hx)
      have hcs : ⟪b i, x⟫_ℝ ^ 2 ≤ ‖x‖ ^ 2 := by
        have h1 := abs_real_inner_le_norm (b i) x
        rw [b.orthonormal.1 i, one_mul] at h1
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
      exact mul_le_of_le_one_right (sq_nonneg _) ((div_le_one hpos).2 hcs)
  have hlhs_eq : (∑ i : Fin m, ∫ x in U, G2 x * (⟪b i, x⟫_ℝ ^ 2 / ‖x‖ ^ 2) ∂μ) =
      ∫ x in U ∩ B, G2 x ∂μ := by
    rw [← integral_finsetSum Finset.univ fun i _ ↦ hint_term i]
    have hae_ne : ∀ᵐ x ∂μ.restrict U, x ≠ 0 :=
      ae_restrict_of_ae (compl_mem_ae_iff.2 (gaussianMeasure_singleton_eq_zero hm 0))
    have hcongrU : ∫ x in U, (∑ i : Fin m, G2 x * (⟪b i, x⟫_ℝ ^ 2 / ‖x‖ ^ 2)) ∂μ =
        ∫ x in U, G2 x ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hae_ne] with x hx
      have hparseval : ∑ i : Fin m, ⟪b i, x⟫_ℝ ^ 2 = ‖x‖ ^ 2 := by
        have hp := b.sum_inner_mul_inner x x
        rw [real_inner_self_eq_norm_sq] at hp
        rw [← hp]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm x (b i), sq]
      rw [← Finset.mul_sum, ← Finset.sum_div, hparseval,
        div_self (pow_ne_zero 2 (norm_ne_zero_iff.2 hx)), mul_one]
    rw [hcongrU]
    conv_lhs => rw [← inter_union_sdiff U B]
    rw [setIntegral_union disjoint_sdiff_inter.symm (hU.diff hB)
      (integrableOn_radialExtensionDeriv_sq m hm hR (U ∩ B))
      (integrableOn_radialExtensionDeriv_sq m hm hR (U \ B))]
    have hzero_out : ∫ x in U \ B, G2 x ∂μ = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      have hxR : R ≤ ‖x‖ := not_lt.1 (by simpa only [B, mem_ball_zero_iff] using hx.2)
      dsimp only [G2]
      rw [radialExtensionDeriv_eq_zero_of_le m hm hR hxR, zero_pow two_ne_zero]
    rw [hzero_out, add_zero]
  have hrhs_eq : ∫ x in B, G2 x ∂μ =
      (∫ x in U ∩ B, G2 x ∂μ) + ∫ x in B \ U, G2 x ∂μ := by
    have hunion : (U ∩ B) ∪ (B \ U) = B := inter_comm U B ▸ inter_union_sdiff B U
    conv_lhs => rw [← hunion]
    exact setIntegral_union (inter_comm U B ▸ disjoint_sdiff_inter.symm) (hB.diff hU)
      (integrableOn_radialExtensionDeriv_sq m hm hR (U ∩ B))
      (integrableOn_radialExtensionDeriv_sq m hm hR (B \ U))
  have hdiff_int_zero : ∫ x in B \ U, G2 x ∂μ = 0 := by
    change (∑ i : Fin m, ∫ x in U, G2 x * (⟪b i, x⟫_ℝ ^ 2 / ‖x‖ ^ 2) ∂μ) =
      ∫ x in B, G2 x ∂μ at hsum
    linarith
  have hae_zero : G2 =ᵐ[μ.restrict (B \ U)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
      (integrableOn_radialExtensionDeriv_sq m hm hR (B \ U))).1 hdiff_int_zero
  have hae_imp : ∀ᵐ x ∂μ, x ∈ B \ U → G2 x = 0 :=
    (ae_restrict_iff' (hB.diff hU)).1 hae_zero
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [hae_imp] with x hx hmem
  have hxR : ‖x‖ < R := by simpa only [B, mem_ball_zero_iff] using hmem.1
  have hpos : 0 < radialExtensionDeriv m hm hR ‖x‖ := by
    rw [radialExtensionDeriv_of_le m hm hR hxR.le]
    exact deriv_radialBallEigenfun_pos m hm hR ⟨norm_nonneg x, hxR⟩
  exact (sq_pos_of_pos hpos).ne' (hx hmem)

/-- Standard-coordinate specialization: if the sum over `i : Fin m` of the coordinate
radial-derivative integrals on $\Omega$ equals $\int_{B_R} G'(\|x\|)^2\,d\gamma_m$, then
$\gamma_m(B_R \setminus \Omega) = 0$. -/
theorem gaussianMeasure_ball_diff_eq_zero_of_sum_eq (m : ℕ) (hm : 1 ≤ m)
    {R : ℝ} (hR : 0 < R) (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (hsum : ∑ i : Fin m,
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin m))),
          radialExtensionDeriv m hm hR ‖x‖ ^ 2 *
            (⟪EuclideanSpace.single i (1 : ℝ), x⟫_ℝ ^ 2 / ‖x‖ ^ 2)
            ∂gaussianMeasure m) =
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin m)) R,
        radialExtensionDeriv m hm hR ‖x‖ ^ 2 ∂gaussianMeasure m) :
    gaussianMeasure m
      (ball (0 : EuclideanSpace ℝ (Fin m)) R \ (Ω : Set (EuclideanSpace ℝ (Fin m)))) = 0 := by
  refine gaussianMeasure_ball_diff_eq_zero_of_orthonormalBasis_sum_eq m hm hR Ω
    (EuclideanSpace.basisFun (Fin m) ℝ) ?_
  simpa only [EuclideanSpace.basisFun_apply] using hsum

end SphericalSymmetryAndComparison

/-! ### 4. Equality-Case Topological Rigidity on Lipschitz Domains -/

section EqualityRigidity

/-- Equality-case rigidity: if $\Omega \subseteq \mathbb{R}^m$ ($1 \le m$) is a Lipschitz domain
with $\gamma_m(\Omega) = \gamma_m(B_R)$ ($R > 0$) and $\gamma_m(B_R \setminus \Omega) = 0$, then
$\Omega = B_R$ as sets. -/
theorem eq_ball_of_gaussianMeasure_eq_of_diff_eq_zero {m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (hLip : (Ω : Set (EuclideanSpace ℝ (Fin m))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin (m - 1))))
    (hvol : gaussianMeasure m (Ω : Set (EuclideanSpace ℝ (Fin m))) =
      gaussianMeasure m (ball (0 : EuclideanSpace ℝ (Fin m)) R))
    (hdiff : gaussianMeasure m
      (ball (0 : EuclideanSpace ℝ (Fin m)) R \ (Ω : Set (EuclideanSpace ℝ (Fin m)))) = 0) :
    (Ω : Set (EuclideanSpace ℝ (Fin m))) = ball (0 : EuclideanSpace ℝ (Fin m)) R := by
  have := nontrivial_euclideanSpace_of_le hm
  let U : Set (EuclideanSpace ℝ (Fin m)) := Ω
  let B : Set (EuclideanSpace ℝ (Fin m)) := ball 0 R
  let μ := gaussianMeasure m
  have hB : MeasurableSet B := measurableSet_ball
  have hdiff_out : μ (U \ B) = 0 := by
    have h1 := measure_inter_add_sdiff U hB (μ := μ)
    have h2 := measure_inter_add_sdiff B Ω.isOpen.measurableSet (μ := μ)
    rw [inter_comm B U, hdiff, add_zero, ← hvol] at h2
    have h3 : μ (U ∩ B) + μ (U \ B) = μ (U ∩ B) + 0 := by rw [h1, ← h2, add_zero]
    exact (ENNReal.add_right_inj (measure_ne_top μ _)).1 h3
  have hU_sub_B : U ⊆ B := by
    have hempty1 : U \ closedBall (0 : EuclideanSpace ℝ (Fin m)) R = ∅ := by
      by_contra hne
      exact ((Ω.isOpen.sdiff isClosed_closedBall).measure_pos μ
        (nonempty_iff_ne_empty.2 hne)).ne'
        (measure_mono_null (sdiff_subset_sdiff_right ball_subset_closedBall) hdiff_out)
    have hsub_int := interior_maximal (sdiff_eq_empty.1 hempty1) Ω.isOpen
    rwa [interior_closedBall (0 : EuclideanSpace ℝ (Fin m)) hR.ne'] at hsub_int
  have hB_sub_U : B ⊆ U := by
    have hempty2 : B \ closure U = ∅ := by
      by_contra hne
      exact ((isOpen_ball.sdiff isClosed_closure).measure_pos μ
        (nonempty_iff_ne_empty.2 hne)).ne'
        (measure_mono_null (sdiff_subset_sdiff_right subset_closure) hdiff)
    have hsub_int := interior_maximal (sdiff_eq_empty.1 hempty2) isOpen_ball
    rwa [interior_closure_eq_of_isLipschitzDomain hm Ω hLip] at hsub_int
  exact subset_antisymm hU_sub_B hB_sub_U

end EqualityRigidity

end Papers.arxiv_2503_15813

end
