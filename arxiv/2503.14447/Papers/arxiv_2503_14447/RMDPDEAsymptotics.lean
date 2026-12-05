module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. Felipe, M. Jaenada, P. Miranda, L. Pardo, "Robust tests for log-logistic models based on
minimum density power divergence estimators", arXiv:2503.14447 (v1),
https://arxiv.org/abs/2503.14447. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2503_14447.RMDPDEConsistency

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Restricted MDPDE Bahadur Linearizations and Asymptotic Normality

This module builds on `RMDPDEConsistency` to establish the Bahadur linearizations and asymptotic
normality (Section 4.2, Property 2 of `TestWaldLL.tex`) for
composite-null restricted minimum density power divergence estimators $\tilde{\theta}_{n,\tau}$:

1. **RMDPDE Bahadur representation**:
   $\sqrt{n}(\tilde{\theta}_{n,\tau} - \theta_0) - P_\tau(\theta_0)\sqrt{n} U_{n,\tau}(\theta_0)
   \to_P 0$.
2. **Restricted score Bahadur representation**:
   $\sqrt{n} U_{n,\tau}(\tilde{\theta}_{n,\tau}) -
   M(\theta_0) Q_\tau(\theta_0)^T \sqrt{n} U_{n,\tau}(\theta_0) \to_P 0$.
3. **Asymptotic normality**:
   $\sqrt{n}(\tilde{\theta}_{n,\tau} - \theta_0) \to_d \mathcal{N}(0,
   \Sigma_\tau^{\mathrm{RMDPDE}}(\theta_0))$ for both general empirical maximizers and the
   concrete Borel-measurable estimator `rmdpdeOn`.

## Main declarations

- **Bahadur representations & asymptotic normality**:
  `tendsto_bahadur_rmdpde_of_isEmpiricalMaximizerOn`,
  `tendsto_bahadur_restricted_score_of_isEmpiricalMaximizerOn`,
  `tendsto_bahadur_restricted_score_rmdpdeOn`,
  `tendstoInDistribution_rmdpde_of_isEmpiricalMaximizerOn`,
  `tendstoInDistribution_rmdpdeOn`.

## Source correspondence

* `TestWaldLL.tex` (`arXiv:2503.14447v1`, Section 4.2,
  lines 895–930, Property 2): Bahadur linearization and asymptotic normality of the
  composite-null restricted MDPDE $\tilde{\theta}_\tau$.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_14447

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology Matrix NNReal RealInnerProductSpace

private lemma measurable_indicator_of_continuousOn_open {E F : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [TopologicalSpace F] [MeasurableSpace F]
    [BorelSpace F] [Zero F] {S : Set E} (hS : IsOpen S) {f : E → F}
    (hf : ContinuousOn f S) :
    Measurable (S.indicator f) := by
  classical
  refine measurable_of_isOpen fun U hU ↦ ?_
  have hpre : (S.indicator f) ⁻¹' U = (S ∩ f ⁻¹' U) ∪ (if (0 : F) ∈ U then Sᶜ else ∅) := by
    ext x
    by_cases hx : x ∈ S
    · simp [hx]
    · by_cases h0 : (0 : F) ∈ U <;> simp [hx, h0]
  rw [hpre]
  have h1 : IsOpen (S ∩ f ⁻¹' U) := (continuousOn_open_iff hS).mp hf U hU
  refine h1.measurableSet.union ?_
  split_ifs
  · exact hS.measurableSet.compl
  · exact MeasurableSet.empty

private lemma measurable_PMat_indicator {α₀ β₀ τ r₀ r₁ : ℝ} {r : ℕ} (hτ : 0 ≤ τ)
    {M : ℝ → ℝ → Matrix (Fin 2) (Fin r) ℝ}
    (hM_cont : ContinuousOn (fun p : ℝ × ℝ ↦ M p.1 p.2) logLogisticParamSpace)
    (hBdom : ∀ θ ∈ Metric.closedBall (!₂[α₀, β₀] : EuclideanSpace ℝ (Fin 2)) r₀,
      0 < θ 0 ∧ 0 < θ 1 ∧ dpdMomentCondition (θ 1) τ ∧ 0 < β₀ + τ * (θ 1 - 1))
    (hr₁_r₀ : r₁ ≤ r₀)
    (hMinj_ball : ∀ θ, dist θ (!₂[α₀, β₀] : EuclideanSpace ℝ (Fin 2)) < r₁ →
      Function.Injective (M (θ 0) (θ 1)).mulVec) :
    Measurable ((Metric.ball (!₂[α₀, β₀] : EuclideanSpace ℝ (Fin 2)) r₁).indicator
      (fun θ ↦ PMat τ (θ 0) (θ 1) (M (θ 0) (θ 1)))) := by
  refine measurable_indicator_of_continuousOn_open Metric.isOpen_ball fun θ hθ ↦ ?_
  have hθ_r₀ : θ ∈ Metric.ball (!₂[α₀, β₀] : EuclideanSpace ℝ (Fin 2)) r₀ :=
    Metric.ball_subset_ball hr₁_r₀ hθ
  have hdom := hBdom θ (Metric.ball_subset_closedBall hθ_r₀)
  exact (continuousAt_PMat_vec hτ hM_cont hdom.1 hdom.2.1 hdom.2.2.1
    (hMinj_ball θ (Metric.mem_ball.mp hθ))).continuousWithinAt

private lemma ae_eventually_PMat_guard_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α₀ β₀ τ r₀ r₁ : ℝ} {r : ℕ} (hτ : 0 ≤ τ) (hr₁ : 0 < r₁) (hr₁_r₀ : r₁ ≤ r₀)
    {K U : Set (EuclideanSpace ℝ (Fin 2))} (hUK : U ⊆ K) (hUopen : IsOpen U)
    (hθ₀U : (!₂[α₀, β₀] : EuclideanSpace ℝ (Fin 2)) ∈ U)
    (hBdom : ∀ θ ∈ Metric.closedBall (!₂[α₀, β₀] : EuclideanSpace ℝ (Fin 2)) r₀,
      0 < θ 0 ∧ 0 < θ 1 ∧ dpdMomentCondition (θ 1) τ ∧ 0 < β₀ + τ * (θ 1 - 1))
    {m : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin r)}
    {M : ℝ → ℝ → Matrix (Fin 2) (Fin r) ℝ}
    (hm_fderiv : ∀ θ, 0 < θ 0 → 0 < θ 1 →
      HasFDerivAt m (LinearMap.toContinuousLinearMap (M (θ 0) (θ 1)).transpose.toEuclideanLin) θ)
    (hM_cont : ContinuousOn (fun p : ℝ × ℝ ↦ M p.1 p.2) logLogisticParamSpace)
    (hMinj_ball : ∀ θ, dist θ (!₂[α₀, β₀] : EuclideanSpace ℝ (Fin 2)) < r₁ →
      Function.Injective (M (θ 0) (θ 1)).mulVec)
    {X : ℕ → Ω → ℝ}
    (hX : ∀ k, HasLaw (X k) (TauCeti.Probability.logLogisticMeasure α₀ β₀) P)
    {θ_tilde : ℕ → Ω → EuclideanSpace ℝ (Fin 2)}
    (hae_conv : ∀ᵐ ω ∂P, Tendsto (fun n ↦ θ_tilde n ω) atTop (𝓝 !₂[α₀, β₀]))
    (hmax : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      IsEmpiricalMaximizerOn (K ∩ {θ | m θ = 0})
        (fun θ ↦ llEmpiricalDPDObjective τ (θ 0) (θ 1) (fun i : Fin n ↦ X (i : ℕ) ω))
        (θ_tilde n ω)) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      ((Metric.ball (!₂[α₀, β₀] : EuclideanSpace ℝ (Fin 2)) r₁).indicator
          (fun θ ↦ PMat τ (θ 0) (θ 1) (M (θ 0) (θ 1))) (θ_tilde n ω)).toEuclideanLin
        (Set.indicator {p : EuclideanSpace ℝ (Fin 2) × (Fin n → ℝ) |
            p.1 ∈ Metric.ball (!₂[α₀, β₀] : EuclideanSpace ℝ (Fin 2)) r₀ ∧
              ∀ i : Fin n, 0 < p.2 i}
          (fun p ↦ √(n : ℝ) • dpdScoreAvgVec τ (p.1 0) (p.1 1) p.2)
          (θ_tilde n ω, fun i : Fin n ↦ X (i : ℕ) ω)) = 0 := by
  have hV_nhds : U ∩ Metric.ball (!₂[α₀, β₀] : EuclideanSpace ℝ (Fin 2)) r₁ ∈
      𝓝 (!₂[α₀, β₀] : EuclideanSpace ℝ (Fin 2)) :=
    (hUopen.inter Metric.isOpen_ball).mem_nhds ⟨hθ₀U, Metric.mem_ball_self hr₁⟩
  filter_upwards [ae_all_pos_of_hasLaw_logLogistic hX, hae_conv, hmax] with ω hpos hconv hm
  filter_upwards [eventually_gt_atTop 0, hconv.eventually hV_nhds, hm] with n hn hθV hmn
  have hθ_r₀ : θ_tilde n ω ∈ Metric.ball (!₂[α₀, β₀] : EuclideanSpace ℝ (Fin 2)) r₀ :=
    Metric.ball_subset_ball hr₁_r₀ hθV.2
  have hdom := hBdom (θ_tilde n ω) (Metric.ball_subset_closedBall hθ_r₀)
  have hK_nhds : K ∈ 𝓝 (θ_tilde n ω) := mem_of_superset (hUopen.mem_nhds hθV.1) hUK
  have hm_strict := hasStrictFDerivAt_of_fderiv_paramSpace hm_fderiv hM_cont
    (θ := θ_tilde n ω) hdom.1 hdom.2.1
  have hfermat := (PMat_toEuclideanLin_dpdScoreAvgVec_eq_zero_of_interior_rmdpde hτ hn
    (fun i ↦ hpos i) hK_nhds hdom.1 hdom.2.1 hdom.2.2.1 hm_strict
    (hMinj_ball (θ_tilde n ω) (Metric.mem_ball.mp hθV.2)) hmn).1
  have hmemS : (θ_tilde n ω, fun i : Fin n ↦ X (i : ℕ) ω) ∈
      {p : EuclideanSpace ℝ (Fin 2) × (Fin n → ℝ) |
        p.1 ∈ Metric.ball (!₂[α₀, β₀] : EuclideanSpace ℝ (Fin 2)) r₀ ∧
          ∀ i : Fin n, 0 < p.2 i} :=
    ⟨hθ_r₀, fun i ↦ hpos _⟩
  rw [Set.indicator_of_mem hθV.2, Set.indicator_of_mem hmemS, map_smul, hfermat, smul_zero]

private lemma aemeasurable_matrix_toEuclideanLin_apply {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m n : ℕ} {A : Ω → Matrix (Fin m) (Fin n) ℝ}
    {v : Ω → EuclideanSpace ℝ (Fin n)} (hA : AEMeasurable A P) (hv : AEMeasurable v P) :
    AEMeasurable (fun ω ↦ (A ω).toEuclideanLin (v ω)) P := by
  have heq : (fun ω ↦ (A ω).toEuclideanLin (v ω)) =
      fun ω ↦ WithLp.toLp 2 (fun i : Fin m ↦ ∑ j : Fin n, A ω i j * v ω j) := by
    ext ω i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [heq]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).measurable.comp_aemeasurable
    (aemeasurable_pi_iff.mpr fun i ↦ ?_)
  refine Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦ ?_
  have hM : Measurable (fun B : Matrix (Fin m) (Fin n) ℝ ↦ B i j) :=
    (measurable_pi_apply j).comp (measurable_pi_apply i)
  have hAij : AEMeasurable (fun ω ↦ A ω i j) P := hM.comp_aemeasurable hA
  have hvj : AEMeasurable (fun ω ↦ v ω j) P :=
    (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j).measurable.comp_aemeasurable hv
  exact hAij.mul hvj

private lemma aemeasurable_PMat_guarded_score_vec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α₀ β₀ τ r₀ r₁ : ℝ} {r : ℕ} (hτ : 0 ≤ τ)
    {M : ℝ → ℝ → Matrix (Fin 2) (Fin r) ℝ}
    (hM_cont : ContinuousOn (fun p : ℝ × ℝ ↦ M p.1 p.2) logLogisticParamSpace)
    (hBdom : ∀ θ ∈ Metric.closedBall (!₂[α₀, β₀] : EuclideanSpace ℝ (Fin 2)) r₀,
      0 < θ 0 ∧ 0 < θ 1 ∧ dpdMomentCondition (θ 1) τ ∧ 0 < β₀ + τ * (θ 1 - 1))
    (hr₁_r₀ : r₁ ≤ r₀)
    (hMinj_ball : ∀ θ, dist θ (!₂[α₀, β₀] : EuclideanSpace ℝ (Fin 2)) < r₁ →
      Function.Injective (M (θ 0) (θ 1)).mulVec)
    {n : ℕ} {X : ℕ → Ω → ℝ}
    (hX : ∀ k, HasLaw (X k) (TauCeti.Probability.logLogisticMeasure α₀ β₀) P)
    {θ_hat : Ω → EuclideanSpace ℝ (Fin 2)} (hθ_meas : AEMeasurable θ_hat P) :
    AEMeasurable (fun ω ↦
      ((Metric.ball (!₂[α₀, β₀] : EuclideanSpace ℝ (Fin 2)) r₁).indicator
          (fun θ ↦ PMat τ (θ 0) (θ 1) (M (θ 0) (θ 1))) (θ_hat ω)).toEuclideanLin
        (Set.indicator {p : EuclideanSpace ℝ (Fin 2) × (Fin n → ℝ) |
            p.1 ∈ Metric.ball (!₂[α₀, β₀] : EuclideanSpace ℝ (Fin 2)) r₀ ∧
              ∀ i : Fin n, 0 < p.2 i}
          (fun p ↦ √(n : ℝ) • dpdScoreAvgVec τ (p.1 0) (p.1 1) p.2)
          (θ_hat ω, fun i : Fin n ↦ X (i : ℕ) ω))) P :=
  aemeasurable_matrix_toEuclideanLin_apply
    ((measurable_PMat_indicator hτ hM_cont hBdom hr₁_r₀ hMinj_ball).comp_aemeasurable hθ_meas)
    (aemeasurable_guarded_score_vec (n := n) hτ hBdom hX hθ_meas)

private lemma tendsto_sqrt_smul_PMat_score_zero_of_interior_rmdpde {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α₀ β₀ τ : ℝ} {r : ℕ}
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hτ : 0 ≤ τ) (hmom : dpdMomentCondition β₀ τ)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hKint : K ∈ 𝓝 (!₂[α₀, β₀] : EuclideanSpace ℝ (Fin 2)))
    {m : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin r)}
    {M : ℝ → ℝ → Matrix (Fin 2) (Fin r) ℝ}
    (hm_fderiv : ∀ θ, 0 < θ 0 → 0 < θ 1 →
      HasFDerivAt m (LinearMap.toContinuousLinearMap (M (θ 0) (θ 1)).transpose.toEuclideanLin) θ)
    (hM_cont : ContinuousOn (fun p : ℝ × ℝ ↦ M p.1 p.2) logLogisticParamSpace)
    (hM_inj : Function.Injective (M α₀ β₀).mulVec)
    {X : ℕ → Ω → ℝ}
    (hX : ∀ k, HasLaw (X k) (TauCeti.Probability.logLogisticMeasure α₀ β₀) P)
    {θ_tilde : ℕ → Ω → EuclideanSpace ℝ (Fin 2)}
    (hθ_meas : ∀ n, AEMeasurable (θ_tilde n) P)
    (hae_conv : ∀ᵐ ω ∂P, Tendsto (fun n ↦ θ_tilde n ω) atTop (𝓝 !₂[α₀, β₀]))
    (hmax : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      IsEmpiricalMaximizerOn (K ∩ {θ | m θ = 0})
        (fun θ ↦ llEmpiricalDPDObjective τ (θ 0) (θ 1) (fun i : Fin n ↦ X (i : ℕ) ω))
        (θ_tilde n ω))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤
      ‖(PMat τ (θ_tilde n ω 0) (θ_tilde n ω 1) (M (θ_tilde n ω 0) (θ_tilde n ω 1))).toEuclideanLin
        (√(n : ℝ) • dpdScoreAvgVec τ (θ_tilde n ω 0) (θ_tilde n ω 1)
          (fun i : Fin n ↦ X (i : ℕ) ω))‖})
      atTop (𝓝 0) := by
  obtain ⟨r₀, hr₀, _, _, hBdom, _⟩ := exists_ball_logLogistic_regularity hα₀ hβ₀ hτ hmom
  have hM_at0 : ContinuousAt (fun p : ℝ × ℝ ↦ M p.1 p.2) (α₀, β₀) :=
    hM_cont.continuousAt (isOpen_logLogisticParamSpace.mem_nhds
      ((mem_logLogisticParamSpace_iff _).mpr ⟨hα₀, hβ₀⟩))
  obtain ⟨rM, hrM, hMinj_ball⟩ := Metric.eventually_nhds_iff_ball.mp
    (eventually_injective_mulVec_of_continuousAt hM_at0 hM_inj)
  set r₁ : ℝ := min r₀ rM
  have hr₁ : 0 < r₁ := lt_min hr₀ hrM
  obtain ⟨U, hUK, hUopen, hθ₀U⟩ := mem_nhds_iff.mp hKint
  have hMinj_r₁ : ∀ θ, dist θ (!₂[α₀, β₀] : EuclideanSpace ℝ (Fin 2)) < r₁ →
      Function.Injective (M (θ 0) (θ 1)).mulVec :=
    fun θ hθ ↦ hMinj_ball θ (hθ.trans_le (min_le_right _ _))
  let Y : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun n ω ↦
    ((Metric.ball (!₂[α₀, β₀] : EuclideanSpace ℝ (Fin 2)) r₁).indicator
        (fun θ ↦ PMat τ (θ 0) (θ 1) (M (θ 0) (θ 1))) (θ_tilde n ω)).toEuclideanLin
      (Set.indicator {p : EuclideanSpace ℝ (Fin 2) × (Fin n → ℝ) |
          p.1 ∈ Metric.ball (!₂[α₀, β₀] : EuclideanSpace ℝ (Fin 2)) r₀ ∧
            ∀ i : Fin n, 0 < p.2 i}
        (fun p ↦ √(n : ℝ) • dpdScoreAvgVec τ (p.1 0) (p.1 1) p.2)
        (θ_tilde n ω, fun i : Fin n ↦ X (i : ℕ) ω))
  have hY_meas : ∀ n, AEMeasurable (Y n) P := fun n ↦
    aemeasurable_PMat_guarded_score_vec hτ hM_cont hBdom (min_le_left _ _) hMinj_r₁ hX
      (hθ_meas n)
  have hY_ae_zero : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, Y n ω = 0 :=
    ae_eventually_PMat_guard_zero hτ hr₁ (min_le_left _ _) hUK hUopen hθ₀U
      hBdom hm_fderiv hM_cont hMinj_r₁ hX hae_conv hmax
  have hY_lim := tendsto_measureReal_of_ae_eventually_eq_zero hY_meas hY_ae_zero hε
  have hcons := tendsto_measureReal_norm_sub_ge_of_ae_tendsto hθ_meas hae_conv hr₁
  have hGc : P {ω | ∀ k : ℕ, 0 < X k ω}ᶜ = 0 := ae_iff.mp (ae_all_pos_of_hasLaw_logLogistic hX)
  refine tendsto_measureReal_le_union_ae hGc
    (B := fun n ↦ {ω | r₁ ≤ ‖θ_tilde n ω - !₂[α₀, β₀]‖} ∪ {ω | ε ≤ ‖Y n ω‖})
    (Eventually.of_forall fun n ω ⟨hω, hpos⟩ ↦ ?_) ?_
  · by_cases hball : r₁ ≤ ‖θ_tilde n ω - !₂[α₀, β₀]‖
    · exact Or.inl hball
    · right
      have hθ_r₁ : θ_tilde n ω ∈ Metric.ball (!₂[α₀, β₀] : EuclideanSpace ℝ (Fin 2)) r₁ := by
        rw [Metric.mem_ball, dist_eq_norm]; exact lt_of_not_ge hball
      have hθ_r₀ : θ_tilde n ω ∈ Metric.ball (!₂[α₀, β₀] : EuclideanSpace ℝ (Fin 2)) r₀ :=
        Metric.ball_subset_ball (min_le_left _ _) hθ_r₁
      have hmemS : (θ_tilde n ω, fun i : Fin n ↦ X (i : ℕ) ω) ∈
          {p : EuclideanSpace ℝ (Fin 2) × (Fin n → ℝ) |
            p.1 ∈ Metric.ball (!₂[α₀, β₀] : EuclideanSpace ℝ (Fin 2)) r₀ ∧
              ∀ i : Fin n, 0 < p.2 i} :=
        ⟨hθ_r₀, fun i ↦ hpos _⟩
      have hYeq : Y n ω =
          (PMat τ (θ_tilde n ω 0) (θ_tilde n ω 1)
            (M (θ_tilde n ω 0) (θ_tilde n ω 1))).toEuclideanLin
            (√(n : ℝ) • dpdScoreAvgVec τ (θ_tilde n ω 0) (θ_tilde n ω 1)
              (fun i : Fin n ↦ X (i : ℕ) ω)) := by
        dsimp only [Y]
        rw [Set.indicator_of_mem hθ_r₁, Set.indicator_of_mem hmemS]
      change ε ≤ ‖Y n ω‖
      rwa [hYeq]
  · refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_union_le _ _) ?_
    simpa only [add_zero] using hcons.add hY_lim

private lemma tendsto_sqrt_smul_constraint_zero_of_rmdpde {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α₀ β₀ τ : ℝ} {r : ℕ}
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hτ : 0 ≤ τ) (hmom : dpdMomentCondition β₀ τ)
    {m : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin r)}
    {M : ℝ → ℝ → Matrix (Fin 2) (Fin r) ℝ}
    (hm_fderiv : ∀ θ, 0 < θ 0 → 0 < θ 1 →
      HasFDerivAt m (LinearMap.toContinuousLinearMap (M (θ 0) (θ 1)).transpose.toEuclideanLin) θ)
    {K : Set (EuclideanSpace ℝ (Fin 2))} {X : ℕ → Ω → ℝ}
    {θ_tilde : ℕ → Ω → EuclideanSpace ℝ (Fin 2)}
    (hθ_meas : ∀ n, AEMeasurable (θ_tilde n) P)
    (hae_conv : ∀ᵐ ω ∂P, Tendsto (fun n ↦ θ_tilde n ω) atTop (𝓝 !₂[α₀, β₀]))
    (hmax : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      IsEmpiricalMaximizerOn (K ∩ {θ | m θ = 0})
        (fun θ ↦ llEmpiricalDPDObjective τ (θ 0) (θ 1) (fun i : Fin n ↦ X (i : ℕ) ω))
        (θ_tilde n ω))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ ‖√(n : ℝ) • m (θ_tilde n ω)‖}) atTop (𝓝 0) := by
  let θ₀ : EuclideanSpace ℝ (Fin 2) := !₂[α₀, β₀]
  obtain ⟨r₀, hr₀, _, _, hBdom, _⟩ := exists_ball_logLogistic_regularity hα₀ hβ₀ hτ hmom
  have hm_cont : ContinuousOn m (Metric.ball θ₀ r₀) := fun θ hθ ↦ by
    have hdom := hBdom θ (Metric.ball_subset_closedBall hθ)
    exact (hm_fderiv θ hdom.1 hdom.2.1).continuousAt.continuousWithinAt
  let m_fn : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin r) :=
    (Metric.ball θ₀ r₀).indicator m
  have hm_meas : Measurable m_fn :=
    measurable_indicator_of_continuousOn_open Metric.isOpen_ball hm_cont
  let Y : ℕ → Ω → EuclideanSpace ℝ (Fin r) := fun n ω ↦ √(n : ℝ) • m_fn (θ_tilde n ω)
  have hY_meas : ∀ n, AEMeasurable (Y n) P := fun n ↦
    (measurable_const_smul (√(n : ℝ))).comp_aemeasurable (hm_meas.comp_aemeasurable (hθ_meas n))
  have hY_ae : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, Y n ω = 0 := by
    filter_upwards [hae_conv, hmax] with ω hconv hm
    filter_upwards [hconv.eventually (Metric.ball_mem_nhds θ₀ hr₀), hm] with n hball hmn
    dsimp only [Y, m_fn]
    rw [Set.indicator_of_mem hball, hmn.1.2, smul_zero]
  have hY_lim := tendsto_measureReal_of_ae_eventually_eq_zero hY_meas hY_ae hε
  have hcons := tendsto_measureReal_norm_sub_ge_of_ae_tendsto hθ_meas hae_conv hr₀
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
    (by simpa using hcons.add hY_lim)
  have hsub : {ω | ε ≤ ‖√(n : ℝ) • m (θ_tilde n ω)‖} ⊆
      {ω | r₀ ≤ ‖θ_tilde n ω - θ₀‖} ∪ {ω | ε ≤ ‖Y n ω‖} := fun ω hω ↦ by
    by_cases hball : r₀ ≤ ‖θ_tilde n ω - θ₀‖
    · exact Or.inl hball
    · right
      have hmem : θ_tilde n ω ∈ Metric.ball θ₀ r₀ := by
        rw [Metric.mem_ball, dist_eq_norm]; exact lt_of_not_ge hball
      have hYeq : Y n ω = √(n : ℝ) • m (θ_tilde n ω) := by
        dsimp only [Y, m_fn]; rw [Set.indicator_of_mem hmem]
      simpa only [Set.mem_ofPred_eq, hYeq] using hω
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

private lemma measureReal_iUnion_fin_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {k : ℕ} (hk : 0 < k) {S : Set Ω} {A : Fin k → Set Ω} {η : ℝ}
    (hsub : S ⊆ ⋃ j : Fin k, A j) (hA : ∀ j : Fin k, P.real (A j) < η / (k : ℝ)) :
    P.real S < η := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  calc P.real S ≤ P.real (⋃ j : Fin k, A j) := measureReal_mono hsub
    _ ≤ ∑ j : Fin k, P.real (A j) := measureReal_iUnion_fintype_le A
    _ < ∑ _j : Fin k, (η / (k : ℝ)) :=
        Finset.sum_lt_sum_of_nonempty ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun j _ ↦ hA j
    _ = η := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          div_eq_mul_inv, mul_left_comm, mul_inv_cancel₀ hk_pos.ne', mul_one]

private lemma rmdpde_asymptotics_setup {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α₀ β₀ τ : ℝ} {r : ℕ}
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hτ : 0 ≤ τ) (hmom : dpdMomentCondition β₀ (2 * τ))
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    (hKdom : ∀ θ ∈ K, 0 < θ 0 ∧ 0 < θ 1 ∧ dpdMomentCondition (θ 1) τ ∧ 0 < β₀ + τ * (θ 1 - 1))
    (hKint : K ∈ 𝓝 (!₂[α₀, β₀] : EuclideanSpace ℝ (Fin 2)))
    {m : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin r)}
    {M : ℝ → ℝ → Matrix (Fin 2) (Fin r) ℝ}
    (hnull : m !₂[α₀, β₀] = 0)
    (hm_fderiv : ∀ θ, 0 < θ 0 → 0 < θ 1 →
      HasFDerivAt m (LinearMap.toContinuousLinearMap (M (θ 0) (θ 1)).transpose.toEuclideanLin) θ)
    (hM_cont : ContinuousOn (fun p : ℝ × ℝ ↦ M p.1 p.2) logLogisticParamSpace)
    (hM_inj : Function.Injective (M α₀ β₀).mulVec)
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (TauCeti.Probability.logLogisticMeasure α₀ β₀) P)
    {θ_tilde : ℕ → Ω → EuclideanSpace ℝ (Fin 2)}
    (hθ_meas : ∀ n, AEMeasurable (θ_tilde n) P)
    (hmax : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      IsEmpiricalMaximizerOn (K ∩ {θ | m θ = 0})
        (fun θ ↦ llEmpiricalDPDObjective τ (θ 0) (θ 1) (fun i : Fin n ↦ X (i : ℕ) ω))
        (θ_tilde n ω)) :
    dpdMomentCondition β₀ τ ∧
      (∀ᵐ ω ∂P, Tendsto (fun n ↦ θ_tilde n ω) atTop (𝓝 !₂[α₀, β₀])) ∧
      (∀ δ > 0, Tendsto (fun n ↦ P.real {ω | δ ≤ ‖θ_tilde n ω - !₂[α₀, β₀]‖}) atTop (𝓝 0)) ∧
      HasFDerivAt (llPopScore τ α₀ β₀) (Matrix.toEuclideanCLM (𝕜 := ℝ) (-JMat τ α₀ β₀))
        !₂[α₀, β₀] ∧
      HasStrictFDerivAt m (LinearMap.toContinuousLinearMap (M α₀ β₀).transpose.toEuclideanLin)
        !₂[α₀, β₀] ∧
      ContinuousAt (fun θ : EuclideanSpace ℝ (Fin 2) ↦
        Matrix.toEuclideanCLM (𝕜 := ℝ) (PMat τ (θ 0) (θ 1) (M (θ 0) (θ 1)))) !₂[α₀, β₀] := by
  have hmom1 := dpdMomentCondition_of_le hβ₀ hτ (by linarith) hmom
  have hmem₀ : (!₂[α₀, β₀] : EuclideanSpace ℝ (Fin 2)) ∈ K := mem_of_mem_nhds hKint
  have hm_cont : ContinuousOn m K := fun θ hθ ↦
    (hm_fderiv θ (hKdom θ hθ).1 (hKdom θ hθ).2.1).continuousAt.continuousWithinAt
  have hae_conv := ae_tendsto_rmdpde_of_isEmpiricalMaximizerOn hα₀ hβ₀ hτ hK hm_cont hKdom hmem₀
    hnull hindep hX hmax
  have hcons : ∀ δ > 0, Tendsto (fun n ↦ P.real {ω | δ ≤ ‖θ_tilde n ω - !₂[α₀, β₀]‖})
      atTop (𝓝 0) :=
    fun _ hδ ↦ tendsto_measureReal_norm_sub_ge_of_ae_tendsto hθ_meas hae_conv hδ
  obtain ⟨r₀, hr₀, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpop_fderiv, _, hpop_at_self⟩ :=
    exists_ball_logLogistic_regularity hα₀ hβ₀ hτ hmom1
  have hΨ_deriv : HasFDerivAt (llPopScore τ α₀ β₀)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (-JMat τ α₀ β₀)) !₂[α₀, β₀] := by
    rw [← hpop_at_self]
    exact hpop_fderiv !₂[α₀, β₀] (Metric.mem_closedBall_self hr₀.le)
  have hm_strict := hasStrictFDerivAt_of_fderiv_paramSpace hm_fderiv hM_cont
    (θ := !₂[α₀, β₀]) (by simpa using hα₀) (by simpa using hβ₀)
  have hP_op_cont : ContinuousAt (fun θ : EuclideanSpace ℝ (Fin 2) ↦
      Matrix.toEuclideanCLM (𝕜 := ℝ) (PMat τ (θ 0) (θ 1) (M (θ 0) (θ 1)))) !₂[α₀, β₀] :=
    Matrix.continuous_toEuclideanCLM.continuousAt.comp
      (continuousAt_PMat_vec hτ hM_cont hα₀ hβ₀ hmom1 hM_inj)
  exact ⟨hmom1, hae_conv, hcons, hΨ_deriv, hm_strict, hP_op_cont⟩

private lemma exists_eventually_sqrt_mul_norm_sub_gt_lt_of_rmdpde {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α₀ β₀ τ : ℝ} {r : ℕ}
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hτ : 0 ≤ τ) (hmom : dpdMomentCondition β₀ (2 * τ))
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    (hKdom : ∀ θ ∈ K, 0 < θ 0 ∧ 0 < θ 1 ∧ dpdMomentCondition (θ 1) τ ∧ 0 < β₀ + τ * (θ 1 - 1))
    (hKint : K ∈ 𝓝 (!₂[α₀, β₀] : EuclideanSpace ℝ (Fin 2)))
    {m : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin r)}
    {M : ℝ → ℝ → Matrix (Fin 2) (Fin r) ℝ}
    (hnull : m !₂[α₀, β₀] = 0)
    (hm_fderiv : ∀ θ, 0 < θ 0 → 0 < θ 1 →
      HasFDerivAt m (LinearMap.toContinuousLinearMap (M (θ 0) (θ 1)).transpose.toEuclideanLin) θ)
    (hM_cont : ContinuousOn (fun p : ℝ × ℝ ↦ M p.1 p.2) logLogisticParamSpace)
    (hM_inj : Function.Injective (M α₀ β₀).mulVec)
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (TauCeti.Probability.logLogisticMeasure α₀ β₀) P)
    {θ_tilde : ℕ → Ω → EuclideanSpace ℝ (Fin 2)}
    (hθ_meas : ∀ n, AEMeasurable (θ_tilde n) P)
    (hmax : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      IsEmpiricalMaximizerOn (K ∩ {θ | m θ = 0})
        (fun θ ↦ llEmpiricalDPDObjective τ (θ 0) (θ 1) (fun i : Fin n ↦ X (i : ℕ) ω))
        (θ_tilde n ω))
    {η : ℝ} (hη : 0 < η) :
    ∃ M_b : ℝ, 1 ≤ M_b ∧ ∀ᶠ n : ℕ in atTop,
      P.real {ω | M_b < √(n : ℝ) * ‖θ_tilde n ω - !₂[α₀, β₀]‖} < η := by
  let θ₀ : EuclideanSpace ℝ (Fin 2) := !₂[α₀, β₀]
  obtain ⟨hmom1, hae_conv, hcons, hΨ_deriv, hm_strict, hP_op_cont⟩ :=
    rmdpde_asymptotics_setup hα₀ hβ₀ hτ hmom hK hKdom hKint hnull hm_fderiv hM_cont hM_inj
      hindep hX hθ_meas hmax
  let P₀_op := Matrix.toEuclideanCLM (𝕜 := ℝ) (PMat τ α₀ β₀ (M α₀ β₀))
  let Q₀_op := LinearMap.toContinuousLinearMap (QMat τ α₀ β₀ (M α₀ β₀)).toEuclideanLin
  let J₀_op := Matrix.toEuclideanCLM (𝕜 := ℝ) (JMat τ α₀ β₀)
  let cP : ℝ := ‖P₀_op‖ + 1
  let cQ : ℝ := ‖Q₀_op‖ + 1
  let cJ : ℝ := ‖J₀_op‖ + 1
  let α : ℝ := min (1 / (8 * cP)) (1 / (8 * cQ))
  have hα_pos : 0 < α := lt_min (by positivity) (by positivity)
  let ηP : ℝ := min (1 / 2) (1 / (8 * (cJ + 2 * α)))
  have hηP_pos : 0 < ηP := lt_min (by positivity) (by positivity)
  have hη6 : 0 < η / 6 := by positivity
  have hZlaw : HasLaw (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (multivariateGaussian 0 (KMat τ α₀ β₀)) (multivariateGaussian 0 (KMat τ α₀ β₀)) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hCLT := tendstoInDistribution_sqrt_smul_dpdScoreAvgVec hα₀ hβ₀ hτ hmom hindep hX hZlaw
  obtain ⟨Ku, _, hev_Ku⟩ := hCLT.exists_eventually_measureReal_norm_ge_lt hη6
  obtain ⟨δΨ, hδΨ_pos, hδΨ⟩ := Metric.eventually_nhds_iff.mp (hΨ_deriv.isLittleO.bound hα_pos)
  obtain ⟨δm, hδm_pos, hδm⟩ :=
    Metric.eventually_nhds_iff.mp (hm_strict.hasFDerivAt.isLittleO.bound hα_pos)
  obtain ⟨δP, hδP_pos, hδP⟩ := Metric.continuousAt_iff.mp hP_op_cont ηP hηP_pos
  let δ : ℝ := min (min δΨ δm) δP
  have hδ_pos : 0 < δ := lt_min (lt_min hδΨ_pos hδm_pos) hδP_pos
  have hP_score := tendsto_sqrt_smul_PMat_score_zero_of_interior_rmdpde hα₀ hβ₀ hτ hmom1 hKint
    hm_fderiv hM_cont hM_inj hX hθ_meas hae_conv hmax zero_lt_one
  have hm_zero := tendsto_sqrt_smul_constraint_zero_of_rmdpde hα₀ hβ₀ hτ hmom1 hm_fderiv
    hθ_meas hae_conv hmax zero_lt_one
  have heq_cont := tendsto_dpdScoreAvgVec_equicontinuity hα₀ hβ₀ hτ hmom1 hindep hX hcons hα_pos
  let M_b : ℝ := max 1 (2 * (cP * Ku + 1 / 8 + 1 + (1 / 2) * (Ku + α) + cQ))
  refine ⟨M_b, le_max_left _ _, ?_⟩
  filter_upwards [hev_Ku, (hcons δ hδ_pos).eventually (gt_mem_nhds hη6),
    hP_score.eventually (gt_mem_nhds hη6), hm_zero.eventually (gt_mem_nhds hη6),
    heq_cont.eventually (gt_mem_nhds hη6), eventually_gt_atTop 0]
    with n hnK hnθ hnP hnm hneq hn_pos
  let ΔΨ : Ω → EuclideanSpace ℝ (Fin 2) := fun ω ↦
    (dpdScoreAvgVec τ (θ_tilde n ω 0) (θ_tilde n ω 1) (fun i : Fin n ↦ X (i : ℕ) ω) -
      llPopScore τ α₀ β₀ (θ_tilde n ω)) -
    (dpdScoreAvgVec τ α₀ β₀ (fun i : Fin n ↦ X (i : ℕ) ω) - llPopScore τ α₀ β₀ θ₀)
  let A : Fin 6 → Set Ω := fun j ↦ match j with
    | 0 => {ω | Ku ≤ ‖√(n : ℝ) • dpdScoreAvgVec τ α₀ β₀ (fun i : Fin n ↦ X (i : ℕ) ω)‖}
    | 1 => {ω | δ ≤ ‖θ_tilde n ω - θ₀‖}
    | 2 => {ω | 1 ≤ ‖(PMat τ (θ_tilde n ω 0) (θ_tilde n ω 1)
        (M (θ_tilde n ω 0) (θ_tilde n ω 1))).toEuclideanLin
          (√(n : ℝ) • dpdScoreAvgVec τ (θ_tilde n ω 0) (θ_tilde n ω 1)
            (fun i : Fin n ↦ X (i : ℕ) ω))‖}
    | 3 => {ω | 1 ≤ ‖√(n : ℝ) • m (θ_tilde n ω)‖}
    | 4 => {ω | α * ((√(n : ℝ))⁻¹ + ‖θ_tilde n ω - θ₀‖) ≤ ‖ΔΨ ω‖}
    | 5 => ∅
  refine measureReal_iUnion_fin_lt (by norm_num : 0 < 6) (A := A) (fun ω hω ↦ ?_) fun j ↦ ?_
  · simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hω ⊢
    by_contra! hnot
    have h0 : ‖√(n : ℝ) • dpdScoreAvgVec τ α₀ β₀ (fun i : Fin n ↦ X (i : ℕ) ω)‖ < Ku :=
      lt_of_not_ge fun hle ↦ hnot 0 hle
    have h1 : ‖θ_tilde n ω - θ₀‖ < δ := lt_of_not_ge fun hle ↦ hnot 1 hle
    have h2 : ‖(PMat τ (θ_tilde n ω 0) (θ_tilde n ω 1)
        (M (θ_tilde n ω 0) (θ_tilde n ω 1))).toEuclideanLin
          (√(n : ℝ) • dpdScoreAvgVec τ (θ_tilde n ω 0) (θ_tilde n ω 1)
            (fun i : Fin n ↦ X (i : ℕ) ω))‖ < 1 := lt_of_not_ge fun hle ↦ hnot 2 hle
    have h3 : ‖√(n : ℝ) • m (θ_tilde n ω)‖ < 1 := lt_of_not_ge fun hle ↦ hnot 3 hle
    have h4 : ‖ΔΨ ω‖ < α * ((√(n : ℝ))⁻¹ + ‖θ_tilde n ω - θ₀‖) :=
      lt_of_not_ge fun hle ↦ hnot 4 hle
    have hs_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)
    let θ := θ_tilde n ω
    let s := √(n : ℝ)
    let x := s * ‖θ - θ₀‖
    have hx_nn : 0 ≤ x := mul_nonneg hs_pos.le (norm_nonneg _)
    have hRΨ : ‖llPopScore τ α₀ β₀ θ - (-(JMat τ α₀ β₀).toEuclideanLin (θ - θ₀))‖ ≤
        α * ‖θ - θ₀‖ := by
      have hd : dist θ θ₀ < δΨ := (dist_eq_norm θ θ₀).symm ▸
        h1.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      have h := hδΨ hd
      rw [llPopScore_self hα₀ hβ₀ hτ hmom1, sub_zero, map_neg, neg_apply,
        Matrix.toEuclideanCLM_apply] at h
      exact h
    have hRm : ‖m θ - m θ₀ -
        LinearMap.toContinuousLinearMap (M α₀ β₀).transpose.toEuclideanLin (θ - θ₀)‖ ≤
        α * ‖θ - θ₀‖ := by
      have hd : dist θ θ₀ < δm := (dist_eq_norm θ θ₀).symm ▸
        h1.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      dsimp only [θ₀] at hd
      simpa only [θ₀] using hδm hd
    have hPdiff : ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
        (PMat τ α₀ β₀ (M α₀ β₀) - PMat τ (θ 0) (θ 1) (M (θ 0) (θ 1)))‖ ≤ ηP := by
      have hd : dist θ θ₀ < δP := (dist_eq_norm θ θ₀).symm ▸ h1.trans_le (min_le_right _ _)
      rw [map_sub, norm_sub_rev, ← dist_eq_norm]
      exact (hδP hd).le
    have hΔ : s * ‖ΔΨ ω‖ ≤ α * (1 + x) := by
      calc s * ‖ΔΨ ω‖ ≤ s * (α * (s⁻¹ + ‖θ - θ₀‖)) := mul_le_mul_of_nonneg_left h4.le hs_pos.le
        _ = α * (s * s⁻¹ + x) := by dsimp [x]; ring
        _ = α * (1 + x) := by rw [mul_inv_cancel₀ hs_pos.ne']
    have hres_bd := norm_bahadur_residual_le (M := M) (α := α) (ηP := ηP) (Ku := Ku)
      (cP := cP) (cQ := cQ) (cJ := cJ) (bP := 1) (bm := 1)
      hα₀ hβ₀ hτ hmom1 hnull hs_pos θ
      (dpdScoreAvgVec τ (θ 0) (θ 1) (fun i : Fin n ↦ X (i : ℕ) ω))
      (dpdScoreAvgVec τ α₀ β₀ (fun i : Fin n ↦ X (i : ℕ) ω))
      hηP_pos.le (by positivity) (by positivity)
      (le_add_of_nonneg_right zero_le_one) (le_add_of_nonneg_right zero_le_one)
      (le_add_of_nonneg_right zero_le_one) hRΨ hRm hPdiff hΔ h0.le h2.le h3.le
    have hcPα : cP * α ≤ 1 / 8 := by
      calc cP * α ≤ cP * (1 / (8 * cP)) :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
        _ = 1 / 8 := by field_simp [(by positivity : 0 < cP).ne']
    have hcQα : cQ * α ≤ 1 / 8 := by
      calc cQ * α ≤ cQ * (1 / (8 * cQ)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ = 1 / 8 := by field_simp [(by positivity : 0 < cQ).ne']
    have hηP_cJ : ηP * (cJ + 2 * α) ≤ 1 / 8 := by
      calc ηP * (cJ + 2 * α) ≤ (1 / (8 * (cJ + 2 * α))) * (cJ + 2 * α) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = 1 / 8 := by field_simp [(by positivity : 0 < cJ + 2 * α).ne']
    have hηP_half : ηP ≤ 1 / 2 := min_le_left _ _
    have h1_op : ‖P₀_op (s • dpdScoreAvgVec τ α₀ β₀ (fun i : Fin n ↦ X (i : ℕ) ω))‖ ≤ cP * Ku :=
      (P₀_op.le_opNorm _).trans (mul_le_mul (le_add_of_nonneg_right zero_le_one) h0.le
        (norm_nonneg _) (by positivity))
    have htri : x ≤ ‖s • (θ - θ₀) - (PMat τ α₀ β₀ (M α₀ β₀)).toEuclideanLin
          (s • dpdScoreAvgVec τ α₀ β₀ (fun i : Fin n ↦ X (i : ℕ) ω))‖ +
        ‖P₀_op (s • dpdScoreAvgVec τ α₀ β₀ (fun i : Fin n ↦ X (i : ℕ) ω))‖ := by
      have hid : s • (θ - θ₀) =
          (s • (θ - θ₀) - (PMat τ α₀ β₀ (M α₀ β₀)).toEuclideanLin
            (s • dpdScoreAvgVec τ α₀ β₀ (fun i : Fin n ↦ X (i : ℕ) ω))) +
          P₀_op (s • dpdScoreAvgVec τ α₀ β₀ (fun i : Fin n ↦ X (i : ℕ) ω)) := by
        rw [Matrix.toEuclideanCLM_apply]; abel
      rw [show x = ‖s • (θ - θ₀)‖ by rw [norm_smul, Real.norm_of_nonneg hs_pos.le]]
      conv_lhs => rw [hid]
      exact norm_add_le _ _
    have hx_le : x ≤ 2 * (cP * Ku + 1 / 8 + 1 + (1 / 2) * (Ku + α) + cQ) := by
      nlinarith [mul_le_mul_of_nonneg_right hcPα hx_nn,
        mul_le_mul_of_nonneg_right hcPα (by positivity : 0 ≤ 1 + x),
        mul_le_mul_of_nonneg_right hηP_half (by positivity : 0 ≤ Ku + α),
        mul_le_mul_of_nonneg_right hηP_cJ hx_nn,
        mul_le_mul_of_nonneg_right hcQα hx_nn]
    exact not_le_of_gt hω (hx_le.trans (le_max_right _ _))
  · fin_cases j
    · exact hnK
    · exact hnθ
    · exact hnP
    · exact hnm
    · exact hneq
    · simpa only [A, measureReal_empty, Nat.cast_ofNat] using hη6

/-- **Composite-Null RMDPDE Bahadur Representation**: any a.e.-measurable compact-domain
restricted empirical maximizer `θ_tilde n` on `K ∩ {θ | m θ = 0}` with `K ∈ 𝓝 !₂[α₀, β₀]` and
`m !₂[α₀, β₀] = 0` satisfies
`√n • (θ_tilde n - θ₀) - (PMat τ α₀ β₀ (M α₀ β₀)).toEuclideanLin (√n • U_{n,τ}(α₀, β₀)) →_P 0`.
-/
theorem tendsto_bahadur_rmdpde_of_isEmpiricalMaximizerOn {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α₀ β₀ τ : ℝ} {r : ℕ}
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hτ : 0 ≤ τ) (hmom : dpdMomentCondition β₀ (2 * τ))
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    (hKdom : ∀ θ ∈ K, 0 < θ 0 ∧ 0 < θ 1 ∧ dpdMomentCondition (θ 1) τ ∧ 0 < β₀ + τ * (θ 1 - 1))
    (hKint : K ∈ 𝓝 (!₂[α₀, β₀] : EuclideanSpace ℝ (Fin 2)))
    {m : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin r)}
    {M : ℝ → ℝ → Matrix (Fin 2) (Fin r) ℝ}
    (hnull : m !₂[α₀, β₀] = 0)
    (hm_fderiv : ∀ θ, 0 < θ 0 → 0 < θ 1 →
      HasFDerivAt m (LinearMap.toContinuousLinearMap (M (θ 0) (θ 1)).transpose.toEuclideanLin) θ)
    (hM_cont : ContinuousOn (fun p : ℝ × ℝ ↦ M p.1 p.2) logLogisticParamSpace)
    (hM_inj : Function.Injective (M α₀ β₀).mulVec)
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (TauCeti.Probability.logLogisticMeasure α₀ β₀) P)
    {θ_tilde : ℕ → Ω → EuclideanSpace ℝ (Fin 2)}
    (hθ_meas : ∀ n, AEMeasurable (θ_tilde n) P)
    (hmax : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      IsEmpiricalMaximizerOn (K ∩ {θ | m θ = 0})
        (fun θ ↦ llEmpiricalDPDObjective τ (θ 0) (θ 1) (fun i : Fin n ↦ X (i : ℕ) ω))
        (θ_tilde n ω))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤
      ‖√(n : ℝ) • (θ_tilde n ω - !₂[α₀, β₀]) -
        (PMat τ α₀ β₀ (M α₀ β₀)).toEuclideanLin
          (√(n : ℝ) • dpdScoreAvgVec τ α₀ β₀ (fun i : Fin n ↦ X (i : ℕ) ω))‖})
      atTop (𝓝 0) := by
  let θ₀ : EuclideanSpace ℝ (Fin 2) := !₂[α₀, β₀]
  obtain ⟨hmom1, hae_conv, hcons, hΨ_deriv, hm_strict, hP_op_cont⟩ :=
    rmdpde_asymptotics_setup hα₀ hβ₀ hτ hmom hK hKdom hKint hnull hm_fderiv hM_cont hM_inj
      hindep hX hθ_meas hmax
  let P₀_op := Matrix.toEuclideanCLM (𝕜 := ℝ) (PMat τ α₀ β₀ (M α₀ β₀))
  let Q₀_op := LinearMap.toContinuousLinearMap (QMat τ α₀ β₀ (M α₀ β₀)).toEuclideanLin
  let J₀_op := Matrix.toEuclideanCLM (𝕜 := ℝ) (JMat τ α₀ β₀)
  let cP : ℝ := ‖P₀_op‖ + 1
  let cQ : ℝ := ‖Q₀_op‖ + 1
  let cJ : ℝ := ‖J₀_op‖ + 1
  rw [Metric.tendsto_nhds]
  intro η hη
  have hη7 : 0 < η / 7 := by positivity
  obtain ⟨Mb, _, hev_Mb⟩ := exists_eventually_sqrt_mul_norm_sub_gt_lt_of_rmdpde
    hα₀ hβ₀ hτ hmom hK hKdom hKint hnull hm_fderiv hM_cont hM_inj hindep hX hθ_meas hmax hη7
  have hZlaw : HasLaw (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (multivariateGaussian 0 (KMat τ α₀ β₀)) (multivariateGaussian 0 (KMat τ α₀ β₀)) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hCLT := tendstoInDistribution_sqrt_smul_dpdScoreAvgVec hα₀ hβ₀ hτ hmom hindep hX hZlaw
  obtain ⟨Ku, _, hev_Ku⟩ := hCLT.exists_eventually_measureReal_norm_ge_lt hη7
  let α : ℝ := min (ε / (8 * cP * (1 + Mb))) (ε / (8 * cQ * Mb))
  have hα_pos : 0 < α := lt_min (by positivity) (by positivity)
  let ηP : ℝ := ε / (8 * (Ku + α + (cJ + 2 * α) * Mb))
  have hηP_pos : 0 < ηP := by positivity
  obtain ⟨δΨ, hδΨ_pos, hδΨ⟩ := Metric.eventually_nhds_iff.mp (hΨ_deriv.isLittleO.bound hα_pos)
  obtain ⟨δm, hδm_pos, hδm⟩ :=
    Metric.eventually_nhds_iff.mp (hm_strict.hasFDerivAt.isLittleO.bound hα_pos)
  obtain ⟨δP, hδP_pos, hδP⟩ := Metric.continuousAt_iff.mp hP_op_cont ηP hηP_pos
  let δ : ℝ := min (min δΨ δm) δP
  have hδ_pos : 0 < δ := lt_min (lt_min hδΨ_pos hδm_pos) hδP_pos
  have hP_score := tendsto_sqrt_smul_PMat_score_zero_of_interior_rmdpde hα₀ hβ₀ hτ hmom1 hKint
    hm_fderiv hM_cont hM_inj hX hθ_meas hae_conv hmax (ε := ε / 8) (by positivity)
  have hm_zero := tendsto_sqrt_smul_constraint_zero_of_rmdpde hα₀ hβ₀ hτ hmom1 hm_fderiv
    hθ_meas hae_conv hmax (ε := ε / (8 * cQ)) (div_pos hε (mul_pos (by norm_num) (by positivity)))
  have heq_cont := tendsto_dpdScoreAvgVec_equicontinuity hα₀ hβ₀ hτ hmom1 hindep hX hcons hα_pos
  filter_upwards [hev_Mb, hev_Ku, (hcons δ hδ_pos).eventually (gt_mem_nhds hη7),
    hP_score.eventually (gt_mem_nhds hη7), hm_zero.eventually (gt_mem_nhds hη7),
    heq_cont.eventually (gt_mem_nhds hη7), eventually_gt_atTop 0]
    with n hnM hnK hnθ hnP hnm hneq hn_pos
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  let ΔΨ : Ω → EuclideanSpace ℝ (Fin 2) := fun ω ↦
    (dpdScoreAvgVec τ (θ_tilde n ω 0) (θ_tilde n ω 1) (fun i : Fin n ↦ X (i : ℕ) ω) -
      llPopScore τ α₀ β₀ (θ_tilde n ω)) -
    (dpdScoreAvgVec τ α₀ β₀ (fun i : Fin n ↦ X (i : ℕ) ω) - llPopScore τ α₀ β₀ θ₀)
  let A : Fin 7 → Set Ω := fun j ↦ match j with
    | 0 => {ω | Mb < √(n : ℝ) * ‖θ_tilde n ω - θ₀‖}
    | 1 => {ω | Ku ≤ ‖√(n : ℝ) • dpdScoreAvgVec τ α₀ β₀ (fun i : Fin n ↦ X (i : ℕ) ω)‖}
    | 2 => {ω | δ ≤ ‖θ_tilde n ω - θ₀‖}
    | 3 => {ω | ε / 8 ≤ ‖(PMat τ (θ_tilde n ω 0) (θ_tilde n ω 1)
        (M (θ_tilde n ω 0) (θ_tilde n ω 1))).toEuclideanLin
          (√(n : ℝ) • dpdScoreAvgVec τ (θ_tilde n ω 0) (θ_tilde n ω 1)
            (fun i : Fin n ↦ X (i : ℕ) ω))‖}
    | 4 => {ω | ε / (8 * cQ) ≤ ‖√(n : ℝ) • m (θ_tilde n ω)‖}
    | 5 => {ω | α * ((√(n : ℝ))⁻¹ + ‖θ_tilde n ω - θ₀‖) ≤ ‖ΔΨ ω‖}
    | 6 => ∅
  refine measureReal_iUnion_fin_lt (by norm_num : 0 < 7) (A := A) (fun ω hω ↦ ?_) fun j ↦ ?_
  · simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hω ⊢
    by_contra! hnot
    have hM : √(n : ℝ) * ‖θ_tilde n ω - θ₀‖ ≤ Mb := le_of_not_gt fun hgt ↦ hnot 0 hgt
    have h0 : ‖√(n : ℝ) • dpdScoreAvgVec τ α₀ β₀ (fun i : Fin n ↦ X (i : ℕ) ω)‖ < Ku :=
      lt_of_not_ge fun hle ↦ hnot 1 hle
    have h1 : ‖θ_tilde n ω - θ₀‖ < δ := lt_of_not_ge fun hle ↦ hnot 2 hle
    have h2 : ‖(PMat τ (θ_tilde n ω 0) (θ_tilde n ω 1)
        (M (θ_tilde n ω 0) (θ_tilde n ω 1))).toEuclideanLin
          (√(n : ℝ) • dpdScoreAvgVec τ (θ_tilde n ω 0) (θ_tilde n ω 1)
            (fun i : Fin n ↦ X (i : ℕ) ω))‖ < ε / 8 := lt_of_not_ge fun hle ↦ hnot 3 hle
    have h3 : ‖√(n : ℝ) • m (θ_tilde n ω)‖ < ε / (8 * cQ) := lt_of_not_ge fun hle ↦ hnot 4 hle
    have h4 : ‖ΔΨ ω‖ < α * ((√(n : ℝ))⁻¹ + ‖θ_tilde n ω - θ₀‖) :=
      lt_of_not_ge fun hle ↦ hnot 5 hle
    have hs_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)
    let θ := θ_tilde n ω
    let s := √(n : ℝ)
    let x := s * ‖θ - θ₀‖
    have hRΨ : ‖llPopScore τ α₀ β₀ θ - (-(JMat τ α₀ β₀).toEuclideanLin (θ - θ₀))‖ ≤
        α * ‖θ - θ₀‖ := by
      have hd : dist θ θ₀ < δΨ := (dist_eq_norm θ θ₀).symm ▸
        h1.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      have h := hδΨ hd
      rw [llPopScore_self hα₀ hβ₀ hτ hmom1, sub_zero, map_neg, neg_apply,
        Matrix.toEuclideanCLM_apply] at h
      exact h
    have hRm : ‖m θ - m θ₀ -
        LinearMap.toContinuousLinearMap (M α₀ β₀).transpose.toEuclideanLin (θ - θ₀)‖ ≤
        α * ‖θ - θ₀‖ := by
      have hd : dist θ θ₀ < δm := (dist_eq_norm θ θ₀).symm ▸
        h1.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      dsimp only [θ₀] at hd
      simpa only [θ₀] using hδm hd
    have hPdiff : ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
        (PMat τ α₀ β₀ (M α₀ β₀) - PMat τ (θ 0) (θ 1) (M (θ 0) (θ 1)))‖ ≤ ηP := by
      have hd : dist θ θ₀ < δP := (dist_eq_norm θ θ₀).symm ▸ h1.trans_le (min_le_right _ _)
      rw [map_sub, norm_sub_rev, ← dist_eq_norm]
      exact (hδP hd).le
    have hΔ : s * ‖ΔΨ ω‖ ≤ α * (1 + x) := by
      calc s * ‖ΔΨ ω‖ ≤ s * (α * (s⁻¹ + ‖θ - θ₀‖)) := mul_le_mul_of_nonneg_left h4.le hs_pos.le
        _ = α * (s * s⁻¹ + x) := by dsimp [x]; ring
        _ = α * (1 + x) := by rw [mul_inv_cancel₀ hs_pos.ne']
    have hres_bd := norm_bahadur_residual_le (M := M) (α := α) (ηP := ηP) (Ku := Ku)
      (cP := cP) (cQ := cQ) (cJ := cJ) (bP := ε / 8) (bm := ε / (8 * cQ))
      hα₀ hβ₀ hτ hmom1 hnull hs_pos θ
      (dpdScoreAvgVec τ (θ 0) (θ 1) (fun i : Fin n ↦ X (i : ℕ) ω))
      (dpdScoreAvgVec τ α₀ β₀ (fun i : Fin n ↦ X (i : ℕ) ω))
      hηP_pos.le (by positivity) (by positivity)
      (le_add_of_nonneg_right zero_le_one) (le_add_of_nonneg_right zero_le_one)
      (le_add_of_nonneg_right zero_le_one) hRΨ hRm hPdiff hΔ h0.le h2.le h3.le
    have hcP_pos : 0 < cP := by positivity
    have hcQ_pos : 0 < cQ := by positivity
    have h1_bd : cP * (α * x) ≤ ε / 8 := by
      have : α ≤ ε / (8 * cP * (1 + Mb)) := min_le_left _ _
      calc cP * (α * x) ≤ cP * (α * (1 + Mb)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith [hM]) hα_pos.le)
              hcP_pos.le
        _ = cP * (1 + Mb) * α := by ring
        _ ≤ cP * (1 + Mb) * (ε / (8 * cP * (1 + Mb))) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = ε / 8 := by field_simp [hcP_pos.ne', (by positivity : 0 < 1 + Mb).ne']
    have h2_bd : cP * (α * (1 + x)) ≤ ε / 8 := by
      have : α ≤ ε / (8 * cP * (1 + Mb)) := min_le_left _ _
      calc cP * (α * (1 + x)) ≤ cP * (α * (1 + Mb)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith [hM]) hα_pos.le)
              hcP_pos.le
        _ = cP * (1 + Mb) * α := by ring
        _ ≤ cP * (1 + Mb) * (ε / (8 * cP * (1 + Mb))) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = ε / 8 := by field_simp [hcP_pos.ne', (by positivity : 0 < 1 + Mb).ne']
    have h4_bd : ηP * (Ku + α + (cJ + 2 * α) * x) ≤ ε / 8 := by
      have hx : x ≤ Mb := hM
      have hD : (0 : ℝ) < Ku + α + (cJ + 2 * α) * Mb := by positivity
      have hcJ_pos : 0 ≤ cJ + 2 * α := by positivity
      calc ηP * (Ku + α + (cJ + 2 * α) * x) ≤ ηP * (Ku + α + (cJ + 2 * α) * Mb) :=
            mul_le_mul_of_nonneg_left
              (add_le_add le_rfl (mul_le_mul_of_nonneg_left hx hcJ_pos)) hηP_pos.le
        _ = ε / 8 := by
            dsimp [ηP]
            rw [← div_div, div_mul_cancel₀ _ hD.ne']
    have h5_bd : cQ * (ε / (8 * cQ)) = ε / 8 := by field_simp [hcQ_pos.ne']
    have h6_bd : cQ * (α * x) ≤ ε / 8 := by
      have : α ≤ ε / (8 * cQ * Mb) := min_le_right _ _
      calc cQ * (α * x) ≤ cQ * (α * Mb) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM hα_pos.le) hcQ_pos.le
        _ = cQ * Mb * α := by ring
        _ ≤ cQ * Mb * (ε / (8 * cQ * Mb)) := mul_le_mul_of_nonneg_left this (by positivity)
        _ = ε / 8 := by field_simp [hcQ_pos.ne', (by positivity : 0 < Mb).ne']
    exact not_le_of_gt (by linarith : ‖s • (θ - θ₀) - (PMat τ α₀ β₀ (M α₀ β₀)).toEuclideanLin
      (s • dpdScoreAvgVec τ α₀ β₀ (fun i : Fin n ↦ X (i : ℕ) ω))‖ < ε) hω
  · fin_cases j
    · exact hnM
    · exact hnK
    · exact hnθ
    · exact hnP
    · exact hnm
    · exact hneq
    · simpa only [A, measureReal_empty, Nat.cast_ofNat] using hη7

/-- **Restricted Score Bahadur Representation**: under the composite null `m !₂[α₀, β₀] = 0`,
the scaled score evaluated at any consistent interior RMDPDE `θ_tilde n` satisfies
`√n • U_{n,τ}(θ_tilde n) - (M₀ * (QMat τ α₀ β₀ M₀)ᵀ).toEuclideanLin (√n • U_{n,τ}(α₀, β₀)) →_P 0`.
-/
theorem tendsto_bahadur_restricted_score_of_isEmpiricalMaximizerOn {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {α₀ β₀ τ : ℝ} {r : ℕ}
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hτ : 0 ≤ τ) (hmom : dpdMomentCondition β₀ (2 * τ))
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    (hKdom : ∀ θ ∈ K, 0 < θ 0 ∧ 0 < θ 1 ∧ dpdMomentCondition (θ 1) τ ∧ 0 < β₀ + τ * (θ 1 - 1))
    (hKint : K ∈ 𝓝 (!₂[α₀, β₀] : EuclideanSpace ℝ (Fin 2)))
    {m : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin r)}
    {M : ℝ → ℝ → Matrix (Fin 2) (Fin r) ℝ}
    (hnull : m !₂[α₀, β₀] = 0)
    (hm_fderiv : ∀ θ, 0 < θ 0 → 0 < θ 1 →
      HasFDerivAt m (LinearMap.toContinuousLinearMap (M (θ 0) (θ 1)).transpose.toEuclideanLin) θ)
    (hM_cont : ContinuousOn (fun p : ℝ × ℝ ↦ M p.1 p.2) logLogisticParamSpace)
    (hM_inj : Function.Injective (M α₀ β₀).mulVec)
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (TauCeti.Probability.logLogisticMeasure α₀ β₀) P)
    {θ_tilde : ℕ → Ω → EuclideanSpace ℝ (Fin 2)}
    (hθ_meas : ∀ n, AEMeasurable (θ_tilde n) P)
    (hmax : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      IsEmpiricalMaximizerOn (K ∩ {θ | m θ = 0})
        (fun θ ↦ llEmpiricalDPDObjective τ (θ 0) (θ 1) (fun i : Fin n ↦ X (i : ℕ) ω))
        (θ_tilde n ω))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤
      ‖√(n : ℝ) • dpdScoreAvgVec τ (θ_tilde n ω 0) (θ_tilde n ω 1)
          (fun i : Fin n ↦ X (i : ℕ) ω) -
        (M α₀ β₀ * (QMat τ α₀ β₀ (M α₀ β₀)).transpose).toEuclideanLin
          (√(n : ℝ) • dpdScoreAvgVec τ α₀ β₀ (fun i : Fin n ↦ X (i : ℕ) ω))‖})
      atTop (𝓝 0) := by
  let θ₀ : EuclideanSpace ℝ (Fin 2) := !₂[α₀, β₀]
  obtain ⟨hmom1, _, hcons, hΨ_deriv, _, _⟩ :=
    rmdpde_asymptotics_setup hα₀ hβ₀ hτ hmom hK hKdom hKint hnull hm_fderiv hM_cont hM_inj
      hindep hX hθ_meas hmax
  let J₀_op : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) (JMat τ α₀ β₀)
  let cJ : ℝ := ‖J₀_op‖ + 1
  have hproj_id : 1 - JMat τ α₀ β₀ * PMat τ α₀ β₀ (M α₀ β₀) =
      M α₀ β₀ * (QMat τ α₀ β₀ (M α₀ β₀)).transpose := by
    have hres := PMat_mul_JMat_add_QMat_mul_M_transpose hα₀ hβ₀ hτ hmom1 (M α₀ β₀)
    have ht := congrArg Matrix.transpose hres
    simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_one, (isSymm_JMat τ α₀ β₀).eq,
      (isSymm_PMat τ α₀ β₀ (M α₀ β₀)).eq] at ht
    exact sub_eq_of_eq_add' ht.symm
  rw [Metric.tendsto_nhds]
  intro η hη
  have hη5 : 0 < η / 5 := by positivity
  obtain ⟨Mb, _, hev_Mb⟩ := exists_eventually_sqrt_mul_norm_sub_gt_lt_of_rmdpde
    hα₀ hβ₀ hτ hmom hK hKdom hKint hnull hm_fderiv hM_cont hM_inj hindep hX hθ_meas hmax hη5
  let α : ℝ := ε / (4 * (1 + Mb))
  have hα_pos : 0 < α := by positivity
  obtain ⟨δΨ, hδΨ_pos, hδΨ⟩ := Metric.eventually_nhds_iff.mp (hΨ_deriv.isLittleO.bound hα_pos)
  have heq_cont := tendsto_dpdScoreAvgVec_equicontinuity hα₀ hβ₀ hτ hmom1 hindep hX hcons hα_pos
  have hbah := tendsto_bahadur_rmdpde_of_isEmpiricalMaximizerOn hα₀ hβ₀ hτ hmom hK hKdom hKint
    hnull hm_fderiv hM_cont hM_inj hindep hX hθ_meas hmax (ε := ε / (4 * cJ)) (by positivity)
  filter_upwards [hev_Mb, (hcons δΨ hδΨ_pos).eventually (gt_mem_nhds hη5),
    heq_cont.eventually (gt_mem_nhds hη5), hbah.eventually (gt_mem_nhds hη5),
    eventually_gt_atTop 0] with n hnM hnθ hneq hnbah hn_pos
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  let ΔΨ : Ω → EuclideanSpace ℝ (Fin 2) := fun ω ↦
    (dpdScoreAvgVec τ (θ_tilde n ω 0) (θ_tilde n ω 1) (fun i : Fin n ↦ X (i : ℕ) ω) -
      llPopScore τ α₀ β₀ (θ_tilde n ω)) -
    (dpdScoreAvgVec τ α₀ β₀ (fun i : Fin n ↦ X (i : ℕ) ω) - llPopScore τ α₀ β₀ θ₀)
  let A : Fin 5 → Set Ω := fun j ↦ match j with
    | 0 => {ω | Mb < √(n : ℝ) * ‖θ_tilde n ω - θ₀‖}
    | 1 => {ω | δΨ ≤ ‖θ_tilde n ω - θ₀‖}
    | 2 => {ω | α * ((√(n : ℝ))⁻¹ + ‖θ_tilde n ω - θ₀‖) ≤ ‖ΔΨ ω‖}
    | 3 => {ω | ε / (4 * cJ) ≤ ‖√(n : ℝ) • (θ_tilde n ω - θ₀) -
        (PMat τ α₀ β₀ (M α₀ β₀)).toEuclideanLin
          (√(n : ℝ) • dpdScoreAvgVec τ α₀ β₀ (fun i : Fin n ↦ X (i : ℕ) ω))‖}
    | 4 => ∅
  refine measureReal_iUnion_fin_lt (by norm_num : 0 < 5) (A := A) (fun ω hω ↦ ?_) fun j ↦ ?_
  · simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hω ⊢
    by_contra! hnot
    have hM : √(n : ℝ) * ‖θ_tilde n ω - θ₀‖ ≤ Mb := le_of_not_gt fun hgt ↦ hnot 0 hgt
    have h1 : ‖θ_tilde n ω - θ₀‖ < δΨ := lt_of_not_ge fun hle ↦ hnot 1 hle
    have h2 : ‖ΔΨ ω‖ < α * ((√(n : ℝ))⁻¹ + ‖θ_tilde n ω - θ₀‖) :=
      lt_of_not_ge fun hle ↦ hnot 2 hle
    have hs_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)
    let θ := θ_tilde n ω
    let s := √(n : ℝ)
    let U₀ := dpdScoreAvgVec τ α₀ β₀ (fun i : Fin n ↦ X (i : ℕ) ω)
    let U_θ := dpdScoreAvgVec τ (θ 0) (θ 1) (fun i : Fin n ↦ X (i : ℕ) ω)
    let E_bah := s • (θ - θ₀) - (PMat τ α₀ β₀ (M α₀ β₀)).toEuclideanLin (s • U₀)
    have h3 : ‖E_bah‖ < ε / (4 * cJ) := lt_of_not_ge fun hle ↦ hnot 3 hle
    let R_Ψ := llPopScore τ α₀ β₀ θ - (-(JMat τ α₀ β₀).toEuclideanLin (θ - θ₀))
    have hRΨ_le : ‖R_Ψ‖ ≤ α * ‖θ - θ₀‖ := by
      have hd : dist θ θ₀ < δΨ := (dist_eq_norm θ θ₀).symm ▸ h1
      have h := hδΨ hd
      rw [llPopScore_self hα₀ hβ₀ hτ hmom1, sub_zero, map_neg, neg_apply,
        Matrix.toEuclideanCLM_apply] at h
      exact h
    obtain ⟨_, hU_sc⟩ := rmdpde_master_identities (M := M) hα₀ hβ₀ hτ hmom1 hnull s θ U_θ U₀
    have hid_score : s • U_θ -
          (M α₀ β₀ * (QMat τ α₀ β₀ (M α₀ β₀)).transpose).toEuclideanLin (s • U₀) =
        -(JMat τ α₀ β₀).toEuclideanLin E_bah + s • R_Ψ + s • ΔΨ ω := by
      have hMQ : (M α₀ β₀ * (QMat τ α₀ β₀ (M α₀ β₀)).transpose).toEuclideanLin (s • U₀) =
          s • U₀ - (JMat τ α₀ β₀).toEuclideanLin
            ((PMat τ α₀ β₀ (M α₀ β₀)).toEuclideanLin (s • U₀)) := by
        rw [← hproj_id, toEuclideanLin_sub, toEuclideanLin_one]
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
      have hJ_E : (JMat τ α₀ β₀).toEuclideanLin E_bah =
          (JMat τ α₀ β₀).toEuclideanLin (s • (θ - θ₀)) -
            (JMat τ α₀ β₀).toEuclideanLin ((PMat τ α₀ β₀ (M α₀ β₀)).toEuclideanLin (s • U₀)) := by
        dsimp only [E_bah]; rw [map_sub]
      rw [hU_sc, hMQ, hJ_E]
      abel
    have h1_bd : ‖-(JMat τ α₀ β₀).toEuclideanLin E_bah‖ ≤ ε / 4 := by
      rw [norm_neg, ← Matrix.toEuclideanCLM_apply]
      calc ‖J₀_op E_bah‖ ≤ ‖J₀_op‖ * ‖E_bah‖ := J₀_op.le_opNorm _
        _ ≤ cJ * (ε / (4 * cJ)) := mul_le_mul (le_add_of_nonneg_right zero_le_one) h3.le
            (norm_nonneg _) (by positivity)
        _ = ε / 4 := by field_simp [(by positivity : 0 < cJ).ne']
    have h2_bd : ‖s • R_Ψ‖ ≤ ε / 4 := by
      rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
      calc s * ‖R_Ψ‖ ≤ s * (α * ‖θ - θ₀‖) := mul_le_mul_of_nonneg_left hRΨ_le hs_pos.le
        _ = α * (s * ‖θ - θ₀‖) := by ring
        _ ≤ α * (1 + Mb) := mul_le_mul_of_nonneg_left (by linarith [hM]) hα_pos.le
        _ = ε / 4 := by dsimp [α]; field_simp [(by positivity : 0 < 1 + Mb).ne']
    have h3_bd : ‖s • ΔΨ ω‖ ≤ ε / 4 := by
      rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
      calc s * ‖ΔΨ ω‖ ≤ s * (α * (s⁻¹ + ‖θ - θ₀‖)) :=
            mul_le_mul_of_nonneg_left h2.le hs_pos.le
        _ = α * (s * s⁻¹ + s * ‖θ - θ₀‖) := by ring
        _ = α * (1 + s * ‖θ - θ₀‖) := by rw [mul_inv_cancel₀ hs_pos.ne']
        _ ≤ α * (1 + Mb) := mul_le_mul_of_nonneg_left (by linarith [hM]) hα_pos.le
        _ = ε / 4 := by dsimp [α]; field_simp [(by positivity : 0 < 1 + Mb).ne']
    have htot : ‖s • U_θ -
          (M α₀ β₀ * (QMat τ α₀ β₀ (M α₀ β₀)).transpose).toEuclideanLin (s • U₀)‖ < ε := by
      rw [hid_score]
      have htri : ‖-(JMat τ α₀ β₀).toEuclideanLin E_bah + s • R_Ψ + s • ΔΨ ω‖ ≤
          ‖-(JMat τ α₀ β₀).toEuclideanLin E_bah‖ + ‖s • R_Ψ‖ + ‖s • ΔΨ ω‖ := by
        linarith [norm_add_le (-(JMat τ α₀ β₀).toEuclideanLin E_bah + s • R_Ψ) (s • ΔΨ ω),
          norm_add_le (-(JMat τ α₀ β₀).toEuclideanLin E_bah) (s • R_Ψ)]
      linarith
    exact not_le_of_gt htot hω
  · fin_cases j
    · exact hnM
    · exact hnθ
    · exact hneq
    · exact hnbah
    · simpa only [A, measureReal_empty, Nat.cast_ofNat] using hη5

/-- **Restricted Score Bahadur Representation for the Concrete Borel-Measurable RMDPDE `rmdpdeOn`**.
-/
theorem tendsto_bahadur_restricted_score_rmdpdeOn {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α₀ β₀ τ : ℝ} {r : ℕ}
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hτ : 0 ≤ τ) (hmom : dpdMomentCondition β₀ (2 * τ))
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    (hKdom : ∀ θ ∈ K, 0 < θ 0 ∧ 0 < θ 1 ∧ dpdMomentCondition (θ 1) τ ∧ 0 < β₀ + τ * (θ 1 - 1))
    (hKint : K ∈ 𝓝 (!₂[α₀, β₀] : EuclideanSpace ℝ (Fin 2)))
    {m : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin r)}
    {M : ℝ → ℝ → Matrix (Fin 2) (Fin r) ℝ}
    (hnull : m !₂[α₀, β₀] = 0)
    (hm_fderiv : ∀ θ, 0 < θ 0 → 0 < θ 1 →
      HasFDerivAt m (LinearMap.toContinuousLinearMap (M (θ 0) (θ 1)).transpose.toEuclideanLin) θ)
    (hM_cont : ContinuousOn (fun p : ℝ × ℝ ↦ M p.1 p.2) logLogisticParamSpace)
    (hM_inj : Function.Injective (M α₀ β₀).mulVec)
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (TauCeti.Probability.logLogisticMeasure α₀ β₀) P)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤
      ‖√(n : ℝ) • dpdScoreAvgVec τ
          (rmdpdeOn τ K m (fun i : Fin n ↦ X (i : ℕ) ω) 0)
          (rmdpdeOn τ K m (fun i : Fin n ↦ X (i : ℕ) ω) 1)
          (fun i : Fin n ↦ X (i : ℕ) ω) -
        (M α₀ β₀ * (QMat τ α₀ β₀ (M α₀ β₀)).transpose).toEuclideanLin
          (√(n : ℝ) • dpdScoreAvgVec τ α₀ β₀ (fun i : Fin n ↦ X (i : ℕ) ω))‖})
      atTop (𝓝 0) := by
  have hmem₀ : (!₂[α₀, β₀] : EuclideanSpace ℝ (Fin 2)) ∈ K := mem_of_mem_nhds hKint
  have hm_cont : ContinuousOn m K := fun θ hθ ↦
    (hm_fderiv θ (hKdom θ hθ).1 (hKdom θ hθ).2.1).continuousAt.continuousWithinAt
  have hKdom' : K ⊆ {θ | 0 < θ 0 ∧ 0 < θ 1 ∧ dpdMomentCondition (θ 1) τ} :=
    fun θ hθ ↦ ⟨(hKdom θ hθ).1, (hKdom θ hθ).2.1, (hKdom θ hθ).2.2.1⟩
  refine tendsto_bahadur_restricted_score_of_isEmpiricalMaximizerOn hα₀ hβ₀ hτ hmom hK hKdom hKint
    hnull hm_fderiv hM_cont hM_inj hindep hX
    (fun _ ↦ (measurable_rmdpdeOn hτ ⟨_, hmem₀, hnull⟩ hK hm_cont hKdom'
      (fun i ↦ hX_meas (i : ℕ))).aemeasurable) ?_ hε
  filter_upwards [ae_all_pos_of_hasLaw_logLogistic hX] with ω hpos
  exact Eventually.of_forall fun n ↦
    isEmpiricalMaximizerOn_rmdpdeOn hτ ⟨_, hmem₀, hnull⟩ hK hm_cont hKdom' (fun i ↦ hpos i)

/-- **Asymptotic Normality of Composite-Null RMDPDEs (Section 4.2, Property 2)**:
any a.e.-measurable compact-domain restricted empirical maximizer `θ_tilde n` on
`K ∩ {θ | m θ = 0}` with `K ∈ 𝓝 !₂[α₀, β₀]` and `m !₂[α₀, β₀] = 0` satisfies
`√n • (θ_tilde n - !₂[α₀, β₀]) →_d N(0, sigmaRMDPDEMat τ α₀ β₀ (M α₀ β₀))`. -/
theorem tendstoInDistribution_rmdpde_of_isEmpiricalMaximizerOn {Ω Ω' : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {α₀ β₀ τ : ℝ} {r : ℕ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hτ : 0 ≤ τ)
    (hmom : dpdMomentCondition β₀ (2 * τ))
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    (hKdom : ∀ θ ∈ K, 0 < θ 0 ∧ 0 < θ 1 ∧ dpdMomentCondition (θ 1) τ ∧ 0 < β₀ + τ * (θ 1 - 1))
    (hKint : K ∈ 𝓝 (!₂[α₀, β₀] : EuclideanSpace ℝ (Fin 2)))
    {m : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin r)}
    {M : ℝ → ℝ → Matrix (Fin 2) (Fin r) ℝ}
    (hnull : m !₂[α₀, β₀] = 0)
    (hm_fderiv : ∀ θ, 0 < θ 0 → 0 < θ 1 →
      HasFDerivAt m (LinearMap.toContinuousLinearMap (M (θ 0) (θ 1)).transpose.toEuclideanLin) θ)
    (hM_cont : ContinuousOn (fun p : ℝ × ℝ ↦ M p.1 p.2) logLogisticParamSpace)
    (hM_inj : Function.Injective (M α₀ β₀).mulVec)
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (TauCeti.Probability.logLogisticMeasure α₀ β₀) P)
    {θ_tilde : ℕ → Ω → EuclideanSpace ℝ (Fin 2)}
    (hθ_meas : ∀ n, AEMeasurable (θ_tilde n) P)
    (hmax : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      IsEmpiricalMaximizerOn (K ∩ {θ | m θ = 0})
        (fun θ ↦ llEmpiricalDPDObjective τ (θ 0) (θ 1) (fun i : Fin n ↦ X (i : ℕ) ω))
        (θ_tilde n ω))
    {W : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hW : HasLaw W (multivariateGaussian 0 (sigmaRMDPDEMat τ α₀ β₀ (M α₀ β₀))) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (θ_tilde n ω - !₂[α₀, β₀]))
      atTop W (fun _ ↦ P) P' := by
  let P₀ := PMat τ α₀ β₀ (M α₀ β₀)
  let Z : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
  have hZ : HasLaw Z (multivariateGaussian 0 (KMat τ α₀ β₀))
      (multivariateGaussian 0 (KMat τ α₀ β₀)) := ⟨aemeasurable_id, Measure.map_id⟩
  have hCLT := tendstoInDistribution_sqrt_smul_dpdScoreAvgVec hα₀ hβ₀ hτ hmom hindep hX hZ
  let L_P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ P₀.toEuclideanLin x
  have hLP_cont : Continuous L_P :=
    (LinearMap.toContinuousLinearMap P₀.toEuclideanLin).continuous
  have hP_CLT := hCLT.continuous_comp hLP_cont
  have hKpsd := (posDef_KMat hα₀ hβ₀ hτ hmom).posSemidef
  have hmap_eq : (multivariateGaussian 0 (KMat τ α₀ β₀)).map (L_P ∘ Z) =
      multivariateGaussian 0 (sigmaRMDPDEMat τ α₀ β₀ (M α₀ β₀)) := by
    have haff := TauCeti.Probability.map_affine_multivariateGaussian 0 hKpsd P₀ 0
    have hfun : (L_P ∘ Z) = fun x : EuclideanSpace ℝ (Fin 2) ↦ P₀.toEuclideanLin x + 0 := by
      ext x i; simp [L_P, Z]
    rw [hfun, haff, map_zero, add_zero, (isSymm_PMat τ α₀ β₀ (M α₀ β₀)).eq, sigmaRMDPDEMat_def]
  have hLPZ_law : HasLaw (L_P ∘ Z)
      (multivariateGaussian 0 (sigmaRMDPDEMat τ α₀ β₀ (M α₀ β₀)))
      (multivariateGaussian 0 (KMat τ α₀ β₀)) :=
    ⟨(hLP_cont.comp continuous_id).aemeasurable, hmap_eq⟩
  have hW_lim := tendstoInDistribution_congr_law hP_CLT hLPZ_law.aemeasurable hW.aemeasurable
    (hLPZ_law.map_eq.trans hW.map_eq.symm)
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hW_lim
    (fun n ↦ (measurable_const_smul (√(n : ℝ))).comp_aemeasurable
      ((hθ_meas n).sub_const !₂[α₀, β₀]))
    fun ε hε ↦ (tendsto_bahadur_rmdpde_of_isEmpiricalMaximizerOn hα₀ hβ₀ hτ hmom hK hKdom hKint
      hnull hm_fderiv hM_cont hM_inj hindep hX hθ_meas hmax hε).congr fun n ↦ ?_
  simp only [Function.comp_apply, dist_eq_norm, L_P, P₀]

/-- **Asymptotic Normality of the Concrete Borel-Measurable RMDPDE `rmdpdeOn`** under standard Lean
axioms. -/
theorem tendstoInDistribution_rmdpdeOn {Ω Ω' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {α₀ β₀ τ : ℝ} {r : ℕ}
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hτ : 0 ≤ τ) (hmom : dpdMomentCondition β₀ (2 * τ))
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    (hKdom : ∀ θ ∈ K, 0 < θ 0 ∧ 0 < θ 1 ∧ dpdMomentCondition (θ 1) τ ∧ 0 < β₀ + τ * (θ 1 - 1))
    (hKint : K ∈ 𝓝 (!₂[α₀, β₀] : EuclideanSpace ℝ (Fin 2)))
    {m : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin r)}
    {M : ℝ → ℝ → Matrix (Fin 2) (Fin r) ℝ}
    (hnull : m !₂[α₀, β₀] = 0)
    (hm_fderiv : ∀ θ, 0 < θ 0 → 0 < θ 1 →
      HasFDerivAt m (LinearMap.toContinuousLinearMap (M (θ 0) (θ 1)).transpose.toEuclideanLin) θ)
    (hM_cont : ContinuousOn (fun p : ℝ × ℝ ↦ M p.1 p.2) logLogisticParamSpace)
    (hM_inj : Function.Injective (M α₀ β₀).mulVec)
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (TauCeti.Probability.logLogisticMeasure α₀ β₀) P)
    {W : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hW : HasLaw W (multivariateGaussian 0 (sigmaRMDPDEMat τ α₀ β₀ (M α₀ β₀))) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) • (rmdpdeOn τ K m (fun i : Fin n ↦ X (i : ℕ) ω) - !₂[α₀, β₀]))
      atTop W (fun _ ↦ P) P' := by
  have hmem₀ : (!₂[α₀, β₀] : EuclideanSpace ℝ (Fin 2)) ∈ K := mem_of_mem_nhds hKint
  have hm_cont : ContinuousOn m K := fun θ hθ ↦
    (hm_fderiv θ (hKdom θ hθ).1 (hKdom θ hθ).2.1).continuousAt.continuousWithinAt
  have hKdom' : K ⊆ {θ | 0 < θ 0 ∧ 0 < θ 1 ∧ dpdMomentCondition (θ 1) τ} :=
    fun θ hθ ↦ ⟨(hKdom θ hθ).1, (hKdom θ hθ).2.1, (hKdom θ hθ).2.2.1⟩
  refine tendstoInDistribution_rmdpde_of_isEmpiricalMaximizerOn hα₀ hβ₀ hτ hmom hK hKdom hKint
    hnull hm_fderiv hM_cont hM_inj hindep hX
    (fun _ ↦ (measurable_rmdpdeOn hτ ⟨_, hmem₀, hnull⟩ hK hm_cont hKdom'
      (fun i ↦ hX_meas (i : ℕ))).aemeasurable) ?_ hW
  filter_upwards [ae_all_pos_of_hasLaw_logLogistic hX] with ω hpos
  exact Eventually.of_forall fun n ↦
    isEmpiricalMaximizerOn_rmdpdeOn hτ ⟨_, hmem₀, hnull⟩ hK hm_cont hKdom' (fun i ↦ hpos i)

end Papers.arxiv_2503_14447

end
