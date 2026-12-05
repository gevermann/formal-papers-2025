module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrico Biffis, Cristina Di Girolami,
   Salvatore Federico, Fausto Gozzi, "High risk aversion Merton's problem without transversality
   conditions", arXiv:2508.02596, https://arxiv.org/abs/2508.02596. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_02596.DPP

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic

/-!
# HJB Supersolution Property (`arXiv:2508.02596`, Proposition 3.3)

Formalizes the classical HJB supersolution half of Proposition 3.3 (`\label{SolvesHJB}`) in
Subsection 3.3 (`\label{sec:HJB}`): via the Dynamic Programming Principle (`\eqref{DPP}`), the
value function `valueReal ℱ W P p` satisfies
$$\mathcal{H}_{\max}(x, V'(x), V''(x)) \le \rho V(x) \qquad \forall x > 0.$$
The proof applies `\eqref{DPP}` (`dynamicProgrammingPrinciple`) to the locally optimal proportional
feedback strategy $c_s = (c_{\max}(V'(x))/x) X_s$,
$\pi_s = (\pi_{\max}(V'(x), V''(x))/x) X_s$ up to the exit time
$\tau^h = \inf\{s \ge 0 : |X_s - x| \ge \varepsilon\} \wedge h$ and evaluates the discounted Itô
identity on $[0, \tau^h]$.

## Main declarations

* `Papers.«arxiv-2508.02596».valueFunction_hjb_supersolution`

## Source correspondence

* `2025-07-31_FINAL2.tex` (`arXiv:2508.02596`, Subsection 3.3,
  Proposition 3.3 `\label{SolvesHJB}`, supersolution assertion):
  `valueFunction_hjb_supersolution`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2508_02596

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Proposition 3.3 (`\label{SolvesHJB}`, supersolution part)**: `valueReal ℱ W P p` is a
classical supersolution of `\eqref{HJB3}` on `(0, ∞)`. -/
theorem valueFunction_hjb_supersolution {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) [ℱ.IsComplete P]
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hWp : IsStronglyPredictable ℱ W)
    (p : MertonParams) :
    IsHJBSupersolution p.r p.lam p.ρ p.γ (valueReal ℱ W P p) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let a : ℝ := valueConstant ℱ W P p
  have ha : 0 < a := valueConstant_pos hW hcW hWp p
  let V : ℝ → ℝ := valueReal ℱ W P p
  refine ⟨contDiffOn_powerValueReal p.hγ, fun x hx ↦ ?_⟩
  let p₁ : ℝ := deriv V x
  let p₂ : ℝ := deriv (deriv V) x
  have hp₁ : 0 < p₁ := by
    change 0 < deriv (powerValueReal p.γ a) x
    rw [deriv_powerValueReal p.hγ hx]
    exact mul_pos ha (Real.rpow_pos_of_pos hx _)
  have hp₂ : p₂ < 0 := by
    change deriv (deriv (powerValueReal p.γ a)) x < 0
    rw [deriv_deriv_powerValueReal p.hγ hx]
    have hpos : 0 < a * p.γ * x ^ (-p.γ - 1) :=
      mul_pos (mul_pos ha (by linarith [p.hγ])) (Real.rpow_pos_of_pos hx _)
    linarith
  refine ⟨hp₁, hp₂, ?_⟩
  by_contra hnot
  push Not at hnot
  let δ : ℝ := (hamiltonianMax p.r p.lam p.γ x p₁ p₂ - p.ρ * V x) / 2
  have hδ : 0 < δ := by
    dsimp only [δ, p₁, p₂]
    linarith [hnot]
  let c₀ : ℝ := optimalConsumptionFeedback p.γ p₁ / x
  have hc₀ : 0 < c₀ := div_pos (optimalConsumptionFeedback_pos hp₁) hx
  let π₀ : ℝ := optimalPortfolioFeedback p.σ p.lam p₁ p₂ / x
  let g : ℝ → ℝ := fun y ↦
    hamiltonianCV p.r p.σ p.lam p.γ y (deriv V y) (deriv (deriv V) y) (c₀ * y) (π₀ * y) -
      p.ρ * V y
  have hV_c2 : ContDiffOn ℝ 2 V (Ioi 0) := contDiffOn_powerValueReal p.hγ
  have hV_meas : Measurable V :=
    (measurable_const.mul (measurable_id.pow_const (1 - p.γ))).div_const (1 - p.γ)
  have hg_cont : ContinuousAt g x := by
    have hV_at : ContinuousAt V x := hV_c2.continuousOn.continuousAt (Ioi_mem_nhds hx)
    have hd1_at : ContinuousAt (deriv V) x :=
      (hV_c2.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)).continuousAt (Ioi_mem_nhds hx)
    have hd2_at : ContinuousAt (deriv (deriv V)) x := by
      have hc1 : ContDiffOn ℝ 1 (deriv V) (Ioi 0) := by
        rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by rfl,
          contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi] at hV_c2
        exact hV_c2.2.2
      exact (hc1.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)).continuousAt
        (Ioi_mem_nhds hx)
    have hc_at : ContinuousAt (fun y : ℝ ↦ c₀ * y) x := continuousAt_const.mul continuousAt_id
    have hrpow_at : ContinuousAt (fun y : ℝ ↦ (c₀ * y) ^ (1 - p.γ)) x :=
      (Real.continuousAt_rpow_const (c₀ * x) (1 - p.γ)
        (Or.inl (mul_pos hc₀ hx).ne')).comp hc_at
    dsimp only [g]
    simp only [hamiltonianCV_def]
    fun_prop
  have hgx : g x = 2 * δ := by
    dsimp only [g, δ]
    have hc_mul : c₀ * x = optimalConsumptionFeedback p.γ p₁ := div_mul_cancel₀ _ hx.ne'
    have hπ_mul : π₀ * x = optimalPortfolioFeedback p.σ p.lam p₁ p₂ := div_mul_cancel₀ _ hx.ne'
    rw [hc_mul, hπ_mul,
      hamiltonianCV_eq_hamiltonianMax_at_feedback p.r p.σ p.lam p.γ x p₁ p₂ p.hσ p.hγ hp₁ hp₂]
    ring
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp hg_cont δ hδ
  let ε : ℝ := min (r / 2) (x / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hr_pos) (half_pos hx)
  have hε_lt_x : ε < x := by
    have : ε ≤ x / 2 := min_le_right _ _
    linarith
  have hg_ball : ∀ y ∈ Icc (x - ε) (x + ε),
      δ ≤ hamiltonianCV p.r p.σ p.lam p.γ y (deriv V y) (deriv (deriv V) y)
        (c₀ * y) (π₀ * y) - p.ρ * V y := by
    intro y hy
    have hdist : dist y x < r := by
      have habs : |y - x| ≤ ε := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
      rw [Real.dist_eq]
      have : ε ≤ r / 2 := min_le_left _ _
      linarith
    have hdist_g := hr hdist
    rw [Real.dist_eq, hgx, abs_lt] at hdist_g
    dsimp only [g] at hdist_g
    linarith [hdist_g.1]
  let X := proportionalWealth p.r p.σ p.lam x c₀ π₀ W
  let c : ℝ≥0 → Ω → ℝ := fun t ω ↦ c₀ * X t ω
  let π : ℝ≥0 → Ω → ℝ := fun t ω ↦ π₀ * X t ω
  have hX_proc := proportionalWealth_isWealthProcess hW hcW hWp p.r p.σ p.lam x c₀ π₀
  have hX_pos : ∀ t ω, 0 < X t ω := proportionalWealth_pos hx p.r p.σ p.lam c₀ π₀ W
  have hadm : IsAdmissible ℱ W P p.r p.σ p.lam x c π :=
    proportionalStrategy_isAdmissible hW hcW hWp p.r p.σ p.lam hx.le hc₀.le π₀
  let h : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  have hh0 : 0 < h := by
    change (0 : ℝ) < 1 / 2
    norm_num
  let Xcont := contMod X x
  let τ : Ω → WithTop ℝ≥0 := exitTimeBall Xcont x ε h
  have hτ_st : IsStoppingTime ℱ τ :=
    exitTimeBall_isStoppingTime
      (contMod_adapted (fun t ↦ (hX_proc.2.isStronglyPredictable_X.stronglyAdapted t).measurable)
        hX_proc.2.ae_continuous_X x)
      (contMod_continuous X x) x ε h
  have hτ_le : ∀ ω, τ ω ≤ (h : WithTop ℝ≥0) := exitTimeBall_le_horizon Xcont x ε h
  have hdpp_le : valueDisutility ℱ W P p.r p.σ p.lam p.ρ p.γ x ≤
      ∫⁻ ω,
        ((∫⁻ s in stoppingHorizonSet (τ ω),
          ENNReal.ofReal (Real.exp (-p.ρ * (s : ℝ))) * crraNegDisutility p.γ (c s ω) ∂nnvolume) +
        ENNReal.ofReal (Real.exp (-p.ρ * ((τ ω).untopA : ℝ))) *
          valueDisutility ℱ W P p.r p.σ p.lam p.ρ p.γ (stoppedValue X τ ω)) ∂P := by
    rw [dynamicProgrammingPrinciple hW hcW hWp p hx hh0
      (fun _ _ _ ↦ τ) (fun _ _ _ _ _ _ _ ↦ ⟨hτ_st, hτ_le⟩)]
    exact iInf_le_of_le c (iInf_le_of_le π (iInf_le_of_le X
      (iInf_le_of_le hadm.1 (iInf_le_of_le hadm.2.1
        (iInf_le_of_le hX_proc (iInf_le _ (.of_forall fun ω t ↦ (hX_pos t ω).le)))))))
  have hX_mem : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ τ ω → X s ω ∈ Icc (x - ε) (x + ε) := by
    filter_upwards [contMod_ae_eq hX_proc.2.ae_continuous_X x, hX_proc.1] with ω hmod h0 s hs
    have hXcont0 : Xcont 0 ω = x := by dsimp only [Xcont]; rw [hmod 0, h0]
    have hmem := exitTimeBall_mem_Icc (contMod_continuous X x ω) hXcont0 hε_pos hh0 hs
    rwa [hmod s] at hmem
  have hτ_pos : ∀ᵐ ω ∂P, 0 < ((τ ω).untopA : ℝ) := by
    filter_upwards [contMod_ae_eq hX_proc.2.ae_continuous_X x, hX_proc.1] with ω hmod h0
    have hXcont0 : Xcont 0 ω = x := by dsimp only [Xcont]; rw [hmod 0, h0]
    have hpos := exitTimeBall_pos (contMod_continuous X x ω) hXcont0 hε_pos hh0
    have hfin : τ ω ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (hτ_le ω) (WithTop.coe_lt_top h))
    have hcoe : (((τ ω).untopA : ℝ≥0) : WithTop ℝ≥0) = τ ω := by
      rw [WithTop.untopA_eq_untop hfin, WithTop.coe_untop]
    change 0 < τ ω at hpos
    rw [← hcoe, WithTop.coe_pos] at hpos
    exact NNReal.coe_pos.mpr hpos
  obtain ⟨H, hH_bi, hito⟩ := ito_stopped_discount_identity hε_lt_x hX_proc hadm.2.1
    hτ_st hτ_le hV_c2 hV_meas hX_mem
  obtain ⟨hH_int, hH_zero⟩ := integrable_and_integral_localItoIntegral_eq_zero hW hcW hH_bi h
  let F₁ : Ω → ℝ := fun ω ↦ ∫ s in stoppingHorizonSet (τ ω),
    Real.exp (-p.ρ * (s : ℝ)) * ((c s ω) ^ (1 - p.γ) / (p.γ - 1)) ∂nnvolume
  let F₂ : Ω → ℝ := fun ω ↦ Real.exp (-p.ρ * ((τ ω).untopA : ℝ)) * (-V (stoppedValue X τ ω))
  let D_sup : Ω → ℝ := fun ω ↦ ∫ s in stoppingHorizonSet (τ ω),
    Real.exp (-p.ρ * (s : ℝ)) *
      (hamiltonianCV p.r p.σ p.lam p.γ (X s ω) (deriv V (X s ω)) (deriv (deriv V) (X s ω))
        (c s ω) (π s ω) - p.ρ * V (X s ω)) ∂nnvolume
  have hγ1 : 0 < p.γ - 1 := by linarith [p.hγ]
  have h1γ : 1 - p.γ ≠ 0 := by linarith [p.hγ]
  have hX_meas : Measurable (Function.uncurry X) :=
    (hX_proc.2.isStronglyPredictable_X.mono ℱ.predictable_le_prod).measurable
  have huntop_meas : Measurable (fun ω ↦ (τ ω).untopA) :=
    measurable_untopA_of_isStoppingTime hτ_st hτ_le
  have hm_set : MeasurableSet {p_pair : ℝ≥0 × Ω | (p_pair.1 : WithTop ℝ≥0) ≤ τ p_pair.2} :=
    measurableSet_le (WithTop.measurable_coe.comp measurable_fst)
      (hτ_st.measurable'.comp measurable_snd)
  have hF₁_meas : StronglyMeasurable F₁ := by
    have heq : F₁ = fun ω ↦ ∫ s in Ioc 0 h,
        {p_pair : ℝ≥0 × Ω | (p_pair.1 : WithTop ℝ≥0) ≤ τ p_pair.2}.indicator
          (fun p_pair ↦ Real.exp (-p.ρ * (p_pair.1 : ℝ)) *
            ((c₀ * X p_pair.1 p_pair.2) ^ (1 - p.γ) / (p.γ - 1))) (s, ω) ∂nnvolume := by
      ext ω
      have hsub : stoppingHorizonSet (τ ω) ⊆ Ioc 0 h := fun s hs ↦
        ⟨WithTop.coe_pos.mp hs.1, WithTop.coe_le_coe.mp (hs.2.trans (hτ_le ω))⟩
      dsimp only [F₁]
      rw [← integral_indicator measurableSet_Ioc,
        ← integral_indicator (measurableSet_stoppingHorizonSet (τ ω))]
      refine integral_congr_ae (.of_forall fun s ↦ ?_)
      by_cases hs0 : 0 < s
      · by_cases hsτ : (s : WithTop ℝ≥0) ≤ τ ω
        · have hm1 : s ∈ stoppingHorizonSet (τ ω) := ⟨WithTop.coe_pos.mpr hs0, hsτ⟩
          have hm2 : s ∈ Ioc 0 h := hsub hm1
          rw [Set.indicator_of_mem hm2, Set.indicator_of_mem hm1, Set.indicator_of_mem hsτ]
        · have hm1 : s ∉ stoppingHorizonSet (τ ω) := fun hm ↦ hsτ hm.2
          rw [Set.indicator_of_notMem hm1]
          by_cases hm2 : s ∈ Ioc 0 h
          · rw [Set.indicator_of_mem hm2, Set.indicator_of_notMem hsτ]
          · rw [Set.indicator_of_notMem hm2]
      · have hs_eq0 : s = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hs0)
        subst hs_eq0
        have h0_not : (0 : ℝ≥0) ∉ Ioc 0 h := by simp
        have h0_not_stop : (0 : ℝ≥0) ∉ stoppingHorizonSet (τ ω) :=
          fun hm ↦ lt_irrefl (0 : WithTop ℝ≥0) hm.1
        rw [Set.indicator_of_notMem h0_not_stop, Set.indicator_of_notMem h0_not]
    rw [heq]
    have hm_fn : Measurable (fun p_pair : ℝ≥0 × Ω ↦
        Real.exp (-p.ρ * (p_pair.1 : ℝ)) *
          ((c₀ * X p_pair.1 p_pair.2) ^ (1 - p.γ) / (p.γ - 1))) :=
      ((Real.measurable_exp.comp (measurable_const.mul
        (NNReal.continuous_coe.measurable.comp measurable_fst))).mul
        (((measurable_const.mul hX_meas).pow_const (1 - p.γ)).div_const (p.γ - 1)))
    exact (hm_fn.indicator hm_set).stronglyMeasurable.integral_prod_left'
  have hF₂_meas : StronglyMeasurable F₂ := by
    have hstop_meas : Measurable (stoppedValue X τ) :=
      hX_meas.comp (huntop_meas.prodMk measurable_id)
    exact ((Real.measurable_exp.comp (measurable_const.mul
      (NNReal.continuous_coe.measurable.comp huntop_meas))).mul
      (hV_meas.neg.comp hstop_meas)).stronglyMeasurable
  let M₁ : ℝ := Real.exp (|p.ρ| * (h : ℝ)) * ((c₀ * (x - ε)) ^ (1 - p.γ) / (p.γ - 1))
  let M₂ : ℝ := Real.exp (|p.ρ| * (h : ℝ)) * (-V (x - ε))
  have hM₁_nn : 0 ≤ M₁ := by
    have : 0 ≤ c₀ * (x - ε) := mul_nonneg hc₀.le (by linarith)
    positivity
  have hM₂_nn : 0 ≤ M₂ :=
    mul_nonneg (Real.exp_pos _).le (neg_nonneg.mpr (valueReal_neg hW hcW hWp p (by linarith)).le)
  have hint_c_on : ∀ {ω : Ω},
      (∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ τ ω → X s ω ∈ Icc (x - ε) (x + ε)) →
      IntegrableOn (fun s : ℝ≥0 ↦ Real.exp (-p.ρ * (s : ℝ)) *
        ((c s ω) ^ (1 - p.γ) / (p.γ - 1))) (stoppingHorizonSet (τ ω)) nnvolume := by
    intro ω hω
    have hfin_m : nnvolume (stoppingHorizonSet (τ ω)) < ⊤ := by
      rw [nnvolume_stoppingHorizonSet_eq ω (hτ_le ω)]; exact ENNReal.ofReal_lt_top
    refine Measure.integrableOn_of_bounded (M := M₁) hfin_m.ne
      (((Real.measurable_exp.comp (measurable_const.mul NNReal.continuous_coe.measurable)).mul
        (((measurable_const.mul (hX_meas.comp (measurable_id.prodMk measurable_const))).pow_const
          (1 - p.γ)).div_const (p.γ - 1))).aestronglyMeasurable)
      ((ae_restrict_mem (measurableSet_stoppingHorizonSet (τ ω))).mono fun s hs ↦ ?_)
    have hs_h : (s : ℝ) ≤ (h : ℝ) :=
      NNReal.coe_le_coe.mpr (WithTop.coe_le_coe.mp (hs.2.trans (hτ_le ω)))
    have hexp : Real.exp (-p.ρ * (s : ℝ)) ≤ Real.exp (|p.ρ| * (h : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      calc -p.ρ * (s : ℝ) ≤ |-p.ρ| * (s : ℝ) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) s.coe_nonneg
        _ = |p.ρ| * (s : ℝ) := by rw [abs_neg]
        _ ≤ |p.ρ| * (h : ℝ) := mul_le_mul_of_nonneg_left hs_h (abs_nonneg _)
    have hrpow : (c s ω) ^ (1 - p.γ) ≤ (c₀ * (x - ε)) ^ (1 - p.γ) :=
      Real.rpow_le_rpow_of_nonpos (mul_pos hc₀ (by linarith))
        (mul_le_mul_of_nonneg_left (hω s hs.2).1 hc₀.le) (by linarith [p.hγ])
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le
      (div_nonneg (Real.rpow_nonneg (mul_nonneg hc₀.le (hX_pos s ω).le) _) hγ1.le))]
    exact mul_le_mul hexp (div_le_div_of_nonneg_right hrpow hγ1.le)
      (div_nonneg (Real.rpow_nonneg (mul_nonneg hc₀.le (hX_pos s ω).le) _) hγ1.le)
      (Real.exp_pos _).le
  have hF₁_int : Integrable F₁ P := by
    refine Integrable.of_bound hF₁_meas.aestronglyMeasurable (M₁ * (h : ℝ)) ?_
    filter_upwards [hX_mem] with ω hω
    have hnn : 0 ≤ F₁ ω := integral_nonneg fun s ↦ mul_nonneg (Real.exp_pos _).le
      (div_nonneg (Real.rpow_nonneg (mul_nonneg hc₀.le (hX_pos s ω).le) _) hγ1.le)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hfin_m : nnvolume (stoppingHorizonSet (τ ω)) < ⊤ := by
      rw [nnvolume_stoppingHorizonSet_eq ω (hτ_le ω)]; exact ENNReal.ofReal_lt_top
    calc F₁ ω ≤ ∫ _ in stoppingHorizonSet (τ ω), M₁ ∂nnvolume :=
          setIntegral_mono_on (hint_c_on hω) (integrableOn_const hfin_m.ne)
            (measurableSet_stoppingHorizonSet (τ ω)) fun s hs ↦ by
              have hs_h : (s : ℝ) ≤ (h : ℝ) :=
                NNReal.coe_le_coe.mpr (WithTop.coe_le_coe.mp (hs.2.trans (hτ_le ω)))
              have hexp : Real.exp (-p.ρ * (s : ℝ)) ≤ Real.exp (|p.ρ| * (h : ℝ)) := by
                refine Real.exp_le_exp.mpr ?_
                calc -p.ρ * (s : ℝ) ≤ |-p.ρ| * (s : ℝ) :=
                      mul_le_mul_of_nonneg_right (le_abs_self _) s.coe_nonneg
                  _ = |p.ρ| * (s : ℝ) := by rw [abs_neg]
                  _ ≤ |p.ρ| * (h : ℝ) := mul_le_mul_of_nonneg_left hs_h (abs_nonneg _)
              have hrpow : (c s ω) ^ (1 - p.γ) ≤ (c₀ * (x - ε)) ^ (1 - p.γ) :=
                Real.rpow_le_rpow_of_nonpos (mul_pos hc₀ (by linarith))
                  (mul_le_mul_of_nonneg_left (hω s hs.2).1 hc₀.le) (by linarith [p.hγ])
              exact mul_le_mul hexp (div_le_div_of_nonneg_right hrpow hγ1.le)
                (div_nonneg (Real.rpow_nonneg (mul_nonneg hc₀.le (hX_pos s ω).le) _) hγ1.le)
                (Real.exp_pos _).le
      _ = M₁ * nnvolume.real (stoppingHorizonSet (τ ω)) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ M₁ * (h : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ hM₁_nn
          rw [Measure.real, nnvolume_stoppingHorizonSet_eq ω (hτ_le ω),
            ENNReal.toReal_ofReal (NNReal.coe_nonneg _)]
          have hfin : τ ω ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (hτ_le ω) (WithTop.coe_lt_top h))
          have h1 : (((τ ω).untopA : ℝ≥0) : WithTop ℝ≥0) ≤ (h : WithTop ℝ≥0) := by
            rw [WithTop.untopA_eq_untop hfin, WithTop.coe_untop]; exact hτ_le ω
          exact NNReal.coe_le_coe.mpr (WithTop.coe_le_coe.mp h1)
  have hF₂_int : Integrable F₂ P := by
    refine Integrable.of_bound hF₂_meas.aestronglyMeasurable M₂ ?_
    filter_upwards [hX_mem] with ω hω
    have hfin : τ ω ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (hτ_le ω) (WithTop.coe_lt_top h))
    have hle_self : (((τ ω).untopA : ℝ≥0) : WithTop ℝ≥0) ≤ τ ω := by
      rw [WithTop.untopA_eq_untop hfin, WithTop.coe_untop]
    have hmem_stop : stoppedValue X τ ω ∈ Icc (x - ε) (x + ε) := hω (τ ω).untopA hle_self
    have hV_nonpos : V (stoppedValue X τ ω) ≤ 0 :=
      (valueReal_neg hW hcW hWp p (lt_of_lt_of_le (sub_pos.mpr hε_lt_x) hmem_stop.1)).le
    have hnn : 0 ≤ F₂ ω := mul_nonneg (Real.exp_pos _).le (neg_nonneg.mpr hV_nonpos)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have huntop_h : ((τ ω).untopA : ℝ) ≤ (h : ℝ) :=
      NNReal.coe_le_coe.mpr (WithTop.coe_le_coe.mp (hle_self.trans (hτ_le ω)))
    have hexp : Real.exp (-p.ρ * ((τ ω).untopA : ℝ)) ≤ Real.exp (|p.ρ| * (h : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      calc -p.ρ * ((τ ω).untopA : ℝ) ≤ |-p.ρ| * ((τ ω).untopA : ℝ) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (NNReal.coe_nonneg _)
        _ = |p.ρ| * ((τ ω).untopA : ℝ) := by rw [abs_neg]
        _ ≤ |p.ρ| * (h : ℝ) := mul_le_mul_of_nonneg_left huntop_h (abs_nonneg _)
    have hV_le : -V (stoppedValue X τ ω) ≤ -V (x - ε) := by
      change -(a * (stoppedValue X τ ω) ^ (1 - p.γ) / (1 - p.γ)) ≤
        -(a * (x - ε) ^ (1 - p.γ) / (1 - p.γ))
      have hrpow : (stoppedValue X τ ω) ^ (1 - p.γ) ≤ (x - ε) ^ (1 - p.γ) :=
        Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hε_lt_x) hmem_stop.1 (by linarith [p.hγ])
      have hdiv : a * (stoppedValue X τ ω) ^ (1 - p.γ) / (p.γ - 1) ≤
          a * (x - ε) ^ (1 - p.γ) / (p.γ - 1) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow ha.le) hγ1.le
      have heq1 : -(a * (stoppedValue X τ ω) ^ (1 - p.γ) / (1 - p.γ)) =
          a * (stoppedValue X τ ω) ^ (1 - p.γ) / (p.γ - 1) := by field_simp [h1γ, hγ1.ne']; ring
      have heq2 : -(a * (x - ε) ^ (1 - p.γ) / (1 - p.γ)) =
          a * (x - ε) ^ (1 - p.γ) / (p.γ - 1) := by field_simp [h1γ, hγ1.ne']; ring
      linarith
    exact mul_le_mul hexp hV_le (neg_nonneg.mpr hV_nonpos) (Real.exp_pos _).le
  have h_real_dpp : -V x ≤ ∫ ω, (F₁ ω + F₂ ω) ∂P := by
    have hsum_nn : ∀ ω, 0 ≤ F₁ ω + F₂ ω := fun ω ↦ by
      have h1 : 0 ≤ F₁ ω := integral_nonneg fun s ↦ mul_nonneg (Real.exp_pos _).le
        (div_nonneg (Real.rpow_nonneg (mul_nonneg hc₀.le (hX_pos s ω).le) _) hγ1.le)
      have h2 : 0 ≤ F₂ ω := mul_nonneg (Real.exp_pos _).le
        (neg_nonneg.mpr (valueReal_neg hW hcW hWp p (hX_pos (τ ω).untopA ω)).le)
      linarith
    have hae_enn : (fun ω ↦
          (∫⁻ s in stoppingHorizonSet (τ ω),
            ENNReal.ofReal (Real.exp (-p.ρ * (s : ℝ))) * crraNegDisutility p.γ (c s ω) ∂nnvolume) +
          ENNReal.ofReal (Real.exp (-p.ρ * ((τ ω).untopA : ℝ))) *
            valueDisutility ℱ W P p.r p.σ p.lam p.ρ p.γ (stoppedValue X τ ω)) =ᵐ[P]
        fun ω ↦ ENNReal.ofReal (F₁ ω + F₂ ω) := by
      filter_upwards [hX_mem] with ω hω
      have h1_eq : (∫⁻ s in stoppingHorizonSet (τ ω),
            ENNReal.ofReal (Real.exp (-p.ρ * (s : ℝ))) * crraNegDisutility p.γ (c s ω) ∂nnvolume) =
          ENNReal.ofReal (F₁ ω) := by
        rw [ofReal_integral_eq_lintegral_ofReal (hint_c_on hω) (.of_forall fun s ↦
          mul_nonneg (Real.exp_pos _).le
            (div_nonneg (Real.rpow_nonneg (mul_nonneg hc₀.le (hX_pos s ω).le) _) hγ1.le))]
        refine setLIntegral_congr_fun (measurableSet_stoppingHorizonSet (τ ω)) fun s _ ↦ ?_
        rw [crraNegDisutility_of_pos (mul_pos hc₀ (hX_pos s ω)),
          ENNReal.ofReal_mul (Real.exp_pos _).le]
      have h2_eq : ENNReal.ofReal (Real.exp (-p.ρ * ((τ ω).untopA : ℝ))) *
            valueDisutility ℱ W P p.r p.σ p.lam p.ρ p.γ (stoppedValue X τ ω) =
          ENNReal.ofReal (F₂ ω) := by
        change ENNReal.ofReal (Real.exp (-p.ρ * ((τ ω).untopA : ℝ))) *
            valueDisutility ℱ W P p.r p.σ p.lam p.ρ p.γ (X (τ ω).untopA ω) = _
        rw [valueDisutility_eq_ofReal_power hW hcW hWp p (hX_pos (τ ω).untopA ω),
          ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        congr 1
        dsimp only [F₂, V, stoppedValue]
        rw [valueReal_def, powerValueReal_def]
        field_simp [h1γ, hγ1.ne']
        ring
      have hF1_nn : 0 ≤ F₁ ω := integral_nonneg fun s ↦ mul_nonneg (Real.exp_pos _).le
        (div_nonneg (Real.rpow_nonneg (mul_nonneg hc₀.le (hX_pos s ω).le) _) hγ1.le)
      have hF2_nn : 0 ≤ F₂ ω := mul_nonneg (Real.exp_pos _).le
        (neg_nonneg.mpr (valueReal_neg hW hcW hWp p (hX_pos (τ ω).untopA ω)).le)
      rw [h1_eq, h2_eq, ← ENNReal.ofReal_add hF1_nn hF2_nn]
    have hV_enn : valueDisutility ℱ W P p.r p.σ p.lam p.ρ p.γ x = ENNReal.ofReal (-V x) := by
      rw [valueDisutility_eq_ofReal_power hW hcW hWp p hx]
      congr 1
      dsimp only [V]
      rw [valueReal_def, powerValueReal_def]
      field_simp [h1γ, hγ1.ne']
      ring
    have hsum_int : Integrable (fun ω ↦ F₁ ω + F₂ ω) P := hF₁_int.add hF₂_int
    rw [hV_enn, lintegral_congr_ae hae_enn,
      ← ofReal_integral_eq_lintegral_ofReal hsum_int (.of_forall hsum_nn)] at hdpp_le
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hsum_nn)).mp hdpp_le
  have hae_ito : (fun ω ↦ F₁ ω + F₂ ω + V x + hW.localItoIntegral H h ω) =ᵐ[P]
      fun ω ↦ -D_sup ω := by
    filter_upwards [hito, hX_mem] with ω hω_ito hω_mem
    have hfin_m : nnvolume (stoppingHorizonSet (τ ω)) < ⊤ := by
      rw [nnvolume_stoppingHorizonSet_eq ω (hτ_le ω)]; exact ENNReal.ofReal_lt_top
    have hint2 : IntegrableOn (fun s : ℝ≥0 ↦ Real.exp (-p.ρ * (s : ℝ)) *
        (-p.ρ * V (X s ω) +
          (deriv V (X s ω) * (p.r * X s ω + p.σ * p.lam * π s ω - c s ω) +
            (1 / 2) * deriv (deriv V) (X s ω) * (p.σ * π s ω) ^ 2)))
        (stoppingHorizonSet (τ ω)) nnvolume := by
      have hsub : Icc (x - ε) (x + ε) ⊆ Ioi 0 :=
        fun _ hy ↦ lt_of_lt_of_le (sub_pos.mpr hε_lt_x) hy.1
      have hcont_fn : ContinuousOn (fun y : ℝ ↦
          -p.ρ * V y + (deriv V y * (p.r * y + p.σ * p.lam * (π₀ * y) - c₀ * y) +
            (1 / 2) * deriv (deriv V) y * (p.σ * (π₀ * y)) ^ 2)) (Icc (x - ε) (x + ε)) := by
        have hc0 : ContinuousOn V (Icc (x - ε) (x + ε)) := hV_c2.continuousOn.mono hsub
        have hc1 : ContinuousOn (deriv V) (Icc (x - ε) (x + ε)) :=
          (hV_c2.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)).mono hsub
        have hc2 : ContinuousOn (deriv (deriv V)) (Icc (x - ε) (x + ε)) := by
          have hc1' : ContDiffOn ℝ 1 (deriv V) (Ioi 0) := by
            rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by rfl,
              contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi] at hV_c2
            exact hV_c2.2.2
          exact (hc1'.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)).mono hsub
        fun_prop
      obtain ⟨C₃, hC₃⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_fn
      have hm_X : Measurable (fun s : ℝ≥0 ↦ X s ω) :=
        hX_meas.comp (measurable_id.prodMk measurable_const)
      have haesm : AEStronglyMeasurable (fun s : ℝ≥0 ↦ Real.exp (-p.ρ * (s : ℝ)) *
          (-p.ρ * V (X s ω) +
            (deriv V (X s ω) * (p.r * X s ω + p.σ * p.lam * π s ω - c s ω) +
              (1 / 2) * deriv (deriv V) (X s ω) * (p.σ * π s ω) ^ 2))) nnvolume := by
        have hm1 : Measurable (fun s : ℝ≥0 ↦ Real.exp (-p.ρ * (s : ℝ))) :=
          Real.measurable_exp.comp (measurable_const.mul NNReal.continuous_coe.measurable)
        have hm2 : Measurable (fun s : ℝ≥0 ↦ V (X s ω)) := hV_meas.comp hm_X
        have hm3 : Measurable (fun s : ℝ≥0 ↦ deriv V (X s ω)) :=
          (measurable_deriv V).comp hm_X
        have hm4 : Measurable (fun s : ℝ≥0 ↦ deriv (deriv V) (X s ω)) :=
          (measurable_deriv (deriv V)).comp hm_X
        have hm_c : Measurable (fun s : ℝ≥0 ↦ c s ω) := measurable_const.mul hm_X
        have hm_π : Measurable (fun s : ℝ≥0 ↦ π s ω) := measurable_const.mul hm_X
        fun_prop
      refine Measure.integrableOn_of_bounded (M := Real.exp (|p.ρ| * (h : ℝ)) * max C₃ 0)
        hfin_m.ne haesm
        ((ae_restrict_mem (measurableSet_stoppingHorizonSet (τ ω))).mono fun s hs ↦ ?_)
      have hs_h : (s : ℝ) ≤ (h : ℝ) :=
        NNReal.coe_le_coe.mpr (WithTop.coe_le_coe.mp (hs.2.trans (hτ_le ω)))
      have hexp : Real.exp (-p.ρ * (s : ℝ)) ≤ Real.exp (|p.ρ| * (h : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        calc -p.ρ * (s : ℝ) ≤ |-p.ρ| * (s : ℝ) :=
              mul_le_mul_of_nonneg_right (le_abs_self _) s.coe_nonneg
          _ = |p.ρ| * (s : ℝ) := by rw [abs_neg]
          _ ≤ |p.ρ| * (h : ℝ) := mul_le_mul_of_nonneg_left hs_h (abs_nonneg _)
      have hb : ‖-p.ρ * V (X s ω) +
          (deriv V (X s ω) * (p.r * X s ω + p.σ * p.lam * π s ω - c s ω) +
            (1 / 2) * deriv (deriv V) (X s ω) * (p.σ * π s ω) ^ 2)‖ ≤ max C₃ 0 :=
        (hC₃ (X s ω) (hω_mem s hs.2)).trans (le_max_left _ _)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul hexp hb (abs_nonneg _) (Real.exp_pos _).le
    have hsum_int : (∫ s in stoppingHorizonSet (τ ω),
          Real.exp (-p.ρ * (s : ℝ)) * ((c s ω) ^ (1 - p.γ) / (p.γ - 1)) ∂nnvolume) -
        (∫ s in stoppingHorizonSet (τ ω),
          Real.exp (-p.ρ * (s : ℝ)) *
            (-p.ρ * V (X s ω) +
              (deriv V (X s ω) * (p.r * X s ω + p.σ * p.lam * π s ω - c s ω) +
                (1 / 2) * deriv (deriv V) (X s ω) * (p.σ * π s ω) ^ 2)) ∂nnvolume) =
        -D_sup ω := by
      rw [← integral_sub (hint_c_on hω_mem) hint2, ← integral_neg]
      refine setIntegral_congr_fun (measurableSet_stoppingHorizonSet (τ ω)) fun s _ ↦ ?_
      rw [hamiltonianCV_def]
      field_simp [h1γ, hγ1.ne']
      ring
    have h1 : F₁ ω + F₂ ω + V x + hW.localItoIntegral H h ω =
        (∫ s in stoppingHorizonSet (τ ω),
          Real.exp (-p.ρ * (s : ℝ)) * ((c s ω) ^ (1 - p.γ) / (p.γ - 1)) ∂nnvolume) -
        (∫ s in stoppingHorizonSet (τ ω),
          Real.exp (-p.ρ * (s : ℝ)) *
            (-p.ρ * V (X s ω) +
              (deriv V (X s ω) * (p.r * X s ω + p.σ * p.lam * π s ω - c s ω) +
                (1 / 2) * deriv (deriv V) (X s ω) * (p.σ * π s ω) ^ 2)) ∂nnvolume) := by
      dsimp only [F₁, F₂]
      change (∫ s in stoppingHorizonSet (τ ω),
            Real.exp (-p.ρ * (s : ℝ)) * ((c s ω) ^ (1 - p.γ) / (p.γ - 1)) ∂nnvolume) +
          Real.exp (-p.ρ * ↑(τ ω).untopA) *
            -V (stoppedValue (proportionalWealth p.r p.σ p.lam x c₀ π₀ W) τ ω) +
          V x + hW.localItoIntegral H h ω = _
      rw [mul_neg, hω_ito]
      ring
    exact h1.trans hsum_int
  have hD_int : Integrable (fun ω ↦ -D_sup ω) P :=
    (((hF₁_int.add hF₂_int).add (integrable_const (V x))).add hH_int).congr hae_ito
  have hD_le_zero : ∫ ω, D_sup ω ∂P ≤ 0 := by
    have heq := integral_congr_ae hae_ito
    have h12 : Integrable (fun ω ↦ F₁ ω + F₂ ω) P := hF₁_int.add hF₂_int
    have h123 : Integrable (fun ω ↦ F₁ ω + F₂ ω + V x) P := h12.add (integrable_const (V x))
    rw [integral_add h123 hH_int, hH_zero, add_zero,
      integral_add h12 (integrable_const (V x)), integral_const, probReal_univ, one_smul,
      integral_neg] at heq
    linarith [h_real_dpp]
  have huntop_int : Integrable (fun ω ↦ ((τ ω).untopA : ℝ)) P := by
    refine Integrable.of_bound
      (NNReal.continuous_coe.measurable.comp huntop_meas).aestronglyMeasurable (h : ℝ) ?_
    refine .of_forall fun ω ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
    have hfin : τ ω ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (hτ_le ω) (WithTop.coe_lt_top h))
    have h1 : (((τ ω).untopA : ℝ≥0) : WithTop ℝ≥0) ≤ (h : WithTop ℝ≥0) := by
      rw [WithTop.untopA_eq_untop hfin, WithTop.coe_untop]; exact hτ_le ω
    exact NNReal.coe_le_coe.mpr (WithTop.coe_le_coe.mp h1)
  let c_lb : ℝ := δ * Real.exp (-|p.ρ| * (h : ℝ))
  have hc_lb_pos : 0 < c_lb := mul_pos hδ (Real.exp_pos _)
  have hD_ge : ∀ᵐ ω ∂P, c_lb * ((τ ω).untopA : ℝ) ≤ D_sup ω := by
    filter_upwards [hX_mem] with ω hω
    have hfin_m : nnvolume (stoppingHorizonSet (τ ω)) < ⊤ := by
      rw [nnvolume_stoppingHorizonSet_eq ω (hτ_le ω)]; exact ENNReal.ofReal_lt_top
    have hint_D : IntegrableOn (fun s : ℝ≥0 ↦ Real.exp (-p.ρ * (s : ℝ)) *
        (hamiltonianCV p.r p.σ p.lam p.γ (X s ω) (deriv V (X s ω)) (deriv (deriv V) (X s ω))
          (c s ω) (π s ω) - p.ρ * V (X s ω)))
        (stoppingHorizonSet (τ ω)) nnvolume := by
      have hsub : Icc (x - ε) (x + ε) ⊆ Ioi 0 :=
        fun _ hy ↦ lt_of_lt_of_le (sub_pos.mpr hε_lt_x) hy.1
      have hcont_fn : ContinuousOn (fun y : ℝ ↦
          hamiltonianCV p.r p.σ p.lam p.γ y (deriv V y) (deriv (deriv V) y)
            (c₀ * y) (π₀ * y) - p.ρ * V y) (Icc (x - ε) (x + ε)) := by
        have hc0 : ContinuousOn V (Icc (x - ε) (x + ε)) := hV_c2.continuousOn.mono hsub
        have hc1 : ContinuousOn (deriv V) (Icc (x - ε) (x + ε)) :=
          (hV_c2.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)).mono hsub
        have hc2 : ContinuousOn (deriv (deriv V)) (Icc (x - ε) (x + ε)) := by
          have hc1' : ContDiffOn ℝ 1 (deriv V) (Ioi 0) := by
            rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by rfl,
              contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi] at hV_c2
            exact hV_c2.2.2
          exact (hc1'.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)).mono hsub
        have hrpow_on : ContinuousOn (fun y : ℝ ↦ (c₀ * y) ^ (1 - p.γ)) (Icc (x - ε) (x + ε)) :=
          fun y hy ↦ (Real.continuousAt_rpow_const (c₀ * y) (1 - p.γ)
            (Or.inl (mul_pos hc₀ (hsub hy)).ne')).comp
            (continuousAt_const.mul continuousAt_id) |>.continuousWithinAt
        simp only [hamiltonianCV_def]
        fun_prop
      obtain ⟨C₄, hC₄⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_fn
      have hm_X : Measurable (fun s : ℝ≥0 ↦ X s ω) :=
        hX_meas.comp (measurable_id.prodMk measurable_const)
      have haesm : AEStronglyMeasurable (fun s : ℝ≥0 ↦ Real.exp (-p.ρ * (s : ℝ)) *
          (hamiltonianCV p.r p.σ p.lam p.γ (X s ω) (deriv V (X s ω)) (deriv (deriv V) (X s ω))
            (c s ω) (π s ω) - p.ρ * V (X s ω))) nnvolume := by
        have hm1 : Measurable (fun s : ℝ≥0 ↦ Real.exp (-p.ρ * (s : ℝ))) :=
          Real.measurable_exp.comp (measurable_const.mul NNReal.continuous_coe.measurable)
        have hm2 : Measurable (fun s : ℝ≥0 ↦ V (X s ω)) := hV_meas.comp hm_X
        have hm3 : Measurable (fun s : ℝ≥0 ↦ deriv V (X s ω)) :=
          (measurable_deriv V).comp hm_X
        have hm4 : Measurable (fun s : ℝ≥0 ↦ deriv (deriv V) (X s ω)) :=
          (measurable_deriv (deriv V)).comp hm_X
        have hm_c : Measurable (fun s : ℝ≥0 ↦ c s ω) := measurable_const.mul hm_X
        have hm_π : Measurable (fun s : ℝ≥0 ↦ π s ω) := measurable_const.mul hm_X
        simp only [hamiltonianCV_def]
        fun_prop
      refine Measure.integrableOn_of_bounded (M := Real.exp (|p.ρ| * (h : ℝ)) * max C₄ 0)
        hfin_m.ne haesm
        ((ae_restrict_mem (measurableSet_stoppingHorizonSet (τ ω))).mono fun s hs ↦ ?_)
      have hs_h : (s : ℝ) ≤ (h : ℝ) :=
        NNReal.coe_le_coe.mpr (WithTop.coe_le_coe.mp (hs.2.trans (hτ_le ω)))
      have hexp : Real.exp (-p.ρ * (s : ℝ)) ≤ Real.exp (|p.ρ| * (h : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        calc -p.ρ * (s : ℝ) ≤ |-p.ρ| * (s : ℝ) :=
              mul_le_mul_of_nonneg_right (le_abs_self _) s.coe_nonneg
          _ = |p.ρ| * (s : ℝ) := by rw [abs_neg]
          _ ≤ |p.ρ| * (h : ℝ) := mul_le_mul_of_nonneg_left hs_h (abs_nonneg _)
      have hb : ‖hamiltonianCV p.r p.σ p.lam p.γ (X s ω) (deriv V (X s ω))
          (deriv (deriv V) (X s ω)) (c s ω) (π s ω) - p.ρ * V (X s ω)‖ ≤ max C₄ 0 :=
        (hC₄ (X s ω) (hω s hs.2)).trans (le_max_left _ _)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul hexp hb (abs_nonneg _) (Real.exp_pos _).le
    calc c_lb * ((τ ω).untopA : ℝ)
        = c_lb * nnvolume.real (stoppingHorizonSet (τ ω)) := by
          rw [Measure.real, nnvolume_stoppingHorizonSet_eq ω (hτ_le ω),
            ENNReal.toReal_ofReal (NNReal.coe_nonneg _)]
      _ = ∫ _ in stoppingHorizonSet (τ ω), c_lb ∂nnvolume := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ D_sup ω := by
          refine setIntegral_mono_on (integrableOn_const hfin_m.ne) hint_D
            (measurableSet_stoppingHorizonSet (τ ω)) fun s hs ↦ ?_
          have hs_h : (s : ℝ) ≤ (h : ℝ) :=
            NNReal.coe_le_coe.mpr (WithTop.coe_le_coe.mp (hs.2.trans (hτ_le ω)))
          have hexp : Real.exp (-|p.ρ| * (h : ℝ)) ≤ Real.exp (-p.ρ * (s : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            have hle1 : -|p.ρ| * (h : ℝ) ≤ -|p.ρ| * (s : ℝ) :=
              mul_le_mul_of_nonpos_left hs_h (neg_nonpos.mpr (abs_nonneg _))
            have hle2 : -|p.ρ| * (s : ℝ) ≤ -p.ρ * (s : ℝ) :=
              mul_le_mul_of_nonneg_right (neg_le_neg (le_abs_self p.ρ)) s.coe_nonneg
            linarith
          have hg_s := hg_ball (X s ω) (hω s hs.2)
          dsimp only [c_lb, c, π]
          calc δ * Real.exp (-|p.ρ| * (h : ℝ))
              ≤ δ * Real.exp (-p.ρ * (s : ℝ)) := mul_le_mul_of_nonneg_left hexp hδ.le
            _ = Real.exp (-p.ρ * (s : ℝ)) * δ := mul_comm _ _
            _ ≤ Real.exp (-p.ρ * (s : ℝ)) *
                  (hamiltonianCV p.r p.σ p.lam p.γ (X s ω) (deriv V (X s ω))
                    (deriv (deriv V) (X s ω)) (c₀ * X s ω) (π₀ * X s ω) - p.ρ * V (X s ω)) :=
                mul_le_mul_of_nonneg_left hg_s (Real.exp_pos _).le
  have hint_pos : 0 < ∫ ω, ((τ ω).untopA : ℝ) ∂P :=
    (integral_pos_iff_support_of_nonneg_ae (.of_forall fun _ ↦ NNReal.coe_nonneg _)
      huntop_int).mpr (by
      have hsupp : Function.support (fun ω ↦ ((τ ω).untopA : ℝ)) =ᵐ[P] Set.univ := by
        rw [Filter.eventuallyEqSet_univ]
        filter_upwards [hτ_pos] with ω hω
        simp only [Function.support, Set.mem_ofPred_eq, ne_eq, NNReal.coe_eq_zero]
        exact (NNReal.coe_pos.mp hω).ne'
      rw [measure_congr hsupp, measure_univ]
      exact zero_lt_one)
  have hD_pos : 0 < ∫ ω, D_sup ω ∂P := by
    have hD_int' : Integrable D_sup P := by simpa using hD_int.neg
    calc 0 < c_lb * ∫ ω, ((τ ω).untopA : ℝ) ∂P := mul_pos hc_lb_pos hint_pos
      _ = ∫ ω, c_lb * ((τ ω).untopA : ℝ) ∂P := (integral_const_mul _ _).symm
      _ ≤ ∫ ω, D_sup ω ∂P := integral_mono_ae (huntop_int.const_mul c_lb) hD_int' hD_ge
  linarith

end Papers.arxiv_2508_02596
