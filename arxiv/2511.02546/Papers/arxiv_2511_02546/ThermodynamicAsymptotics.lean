module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. H. Naghizadeh Ardabili, Omid Yahyayi
   Monem, Morteza Nattagh Najafi, Hosein Mohammadzadeh, "Haldane-Inspired Generalized
   Statistics", arXiv:2511.02546 (v1), https://arxiv.org/abs/2511.02546v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_02546.ThermodynamicLowTemp

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Crossover Fugacity and Hyperbosonic Curvature Divergence

Formalizes the continuity of thermodynamic curvature, existence of the crossover fugacity $z^*$
for $0 < \alpha < 1/2$, and hyperbosonic ($\alpha < 0$) curvature divergence as $z \to
z_c(\alpha)^-$
($\gamma \to \gamma_c(\alpha)^+$) for $1 < D/\sigma \le 3/2$ in Sections 6–8 of M. H. Naghizadeh
Ardabili, Omid Yahyayi Monem, M. Nattagh Najafi, and H. Mohammadzadeh, *Haldane-Inspired
Generalized Statistics* (`arXiv:2511.02546v1`, `BPT.tex:413,447,472,537-551`).

## Main declarations

* `continuousOn_curvature_gamma`, `exists_crossoverFugacity_of_pos_lt_half`: continuity of $R$
  and existence of a crossover fugacity $z^* > 0$ for $0 < \alpha < 1/2$ and all $D/\sigma > 0$.
* `hyperbosonicCriticalGamma`, `hyperbosonicCriticalMoment`,
  `tendsto_wOfPhi_hyperbosonicCriticalGamma`,
  `tendsto_momentIntegral_hyperbosonicCriticalGamma`: critical hyperbosonic chemical potential
  $\gamma_c(\alpha)$ and convergence of $w_0$ and moment integrals as
  $\gamma \to \gamma_c(\alpha)^+$.
* `tendsto_metricGGG_hyperbosonic_atBot`, `hyperbosonic_curvature_tendsto_atTop_gamma`,
  `hyperbosonic_curvature_tendsto_atTop_z`: divergence $g_{\gamma\gamma,\gamma} \to -\infty$ and
  $R \to +\infty$ as $\gamma \to \gamma_c(\alpha)^+$ ($z \to z_c(\alpha)^-$) for $\alpha < 0$ and
  $1 < D/\sigma \le 3/2$.
-/

public section

namespace Papers.arxiv_2511_02546

open MeasureTheory Filter Set Topology

/-! ## Section 2: Continuity and Crossover Fugacity $z^*$ ($0 < \alpha < 1/2$, $D/\sigma > 0$) -/

/-- The thermodynamic curvature $\gamma \mapsto R(\alpha, \beta, e^{-\gamma})$ is continuous on
`{γ | inPhiDomain alpha γ}` for all $D/\sigma > 0$ and $\beta > 0$. -/
theorem continuousOn_curvature_gamma {D sigma alpha beta : ℝ} (hDs : 0 < D / sigma)
    (hbeta : 0 < beta) :
    ContinuousOn (fun γ : ℝ ↦
        alphaThermodynamicCurvature D sigma alpha beta (Real.exp (-γ)) (wOfPhi alpha γ))
      {γ | inPhiDomain alpha γ} := by
  set s : ℝ := D / sigma
  have hs_pos : 0 < s := hDs
  have hG_pos : 0 < Real.Gamma s := Real.Gamma_pos_of_pos hs_pos
  have hcM1 := (contDiffOn_momentIntegral (alpha := alpha) (p := s) (by linarith)).continuousOn
  have hcM0 := (contDiffOn_momentIntegral (alpha := alpha) (p := s - 1) (by linarith)).continuousOn
  have hcJ0 :=
    (contDiffOn_negDerivMomentIntegral (alpha := alpha) (p := s - 1) (by linarith)).continuousOn
  have hcK0 :=
    (contDiffOn_secondDerivMomentIntegral (alpha := alpha) (p := s - 1) (by linarith)).continuousOn
  let g11 : ℝ → ℝ := fun γ ↦ (s + 1) / Real.Gamma s * momentIntegral alpha s γ
  let g12 : ℝ → ℝ := fun γ ↦ s / Real.Gamma s * momentIntegral alpha (s - 1) γ
  let g22 : ℝ → ℝ := fun γ ↦ (Real.Gamma s)⁻¹ * negDerivMomentIntegral alpha (s - 1) γ
  let g111 : ℝ → ℝ := fun γ ↦ -(s + 1) * (s + 2) / Real.Gamma s * momentIntegral alpha s γ
  let g112 : ℝ → ℝ := fun γ ↦ -s * (s + 1) / Real.Gamma s * momentIntegral alpha (s - 1) γ
  let g122 : ℝ → ℝ := fun γ ↦ -s / Real.Gamma s * negDerivMomentIntegral alpha (s - 1) γ
  let g222 : ℝ → ℝ := fun γ ↦ (Real.Gamma s)⁻¹ * secondDerivMomentIntegral alpha (s - 1) γ
  have hcont : ContinuousOn (fun γ : ℝ ↦ beta ^ s *
      (-((g11 γ * (g112 γ * g222 γ - g122 γ * g122 γ) -
        g12 γ * (g111 γ * g222 γ - g122 γ * g112 γ) +
        g22 γ * (g111 γ * g122 γ - g112 γ * g112 γ))) /
        (2 * (g11 γ * g22 γ - g12 γ ^ 2) ^ 2))) {γ | inPhiDomain alpha γ} := by
    refine continuousOn_const.mul (ContinuousOn.div ?_ ?_ fun γ hγ ↦ ?_)
    · exact (((((hcM1.const_mul _).mul (((hcM0.const_mul _).mul (hcK0.const_mul _)).sub
        ((hcJ0.const_mul _).mul (hcJ0.const_mul _)))).sub
        ((hcM0.const_mul _).mul (((hcM1.const_mul _).mul (hcK0.const_mul _)).sub
        ((hcJ0.const_mul _).mul (hcM0.const_mul _))))).add
        ((hcJ0.const_mul _).mul (((hcM1.const_mul _).mul (hcJ0.const_mul _)).sub
        ((hcM0.const_mul _).mul (hcM0.const_mul _)))))).neg
    · exact (((hcM1.const_mul _).mul (hcJ0.const_mul _)).sub
        ((hcM0.const_mul _).pow 2)).pow 2 |>.const_mul 2
    · obtain ⟨_, hdet⟩ := sylvester_moment_det_pos hs_pos hγ
      have hdet_eq : g11 γ * g22 γ - g12 γ ^ 2 =
          ((s + 1) * momentIntegral alpha s γ * negDerivMomentIntegral alpha (s - 1) γ -
            s ^ 2 * momentIntegral alpha (s - 1) γ ^ 2) / Real.Gamma s ^ 2 := by
        dsimp [g11, g12, g22]; ring
      have hpos : 0 < g11 γ * g22 γ - g12 γ ^ 2 := by rw [hdet_eq]; positivity
      exact mul_ne_zero two_ne_zero (pow_ne_zero 2 hpos.ne')
  refine hcont.congr fun γ hγ ↦ ?_
  rw [alphaThermodynamicCurvature_beta_scaling hbeta, alphaThermodynamicCurvature_def,
    RiemannianGeometry.janyszekMrugalaFormula_def, metricBB_eq_momentIntegral hγ,
    metricBG_eq_momentIntegral hγ, metricGG_eq_negDerivMomentIntegral hγ,
    metricBBB_eq_momentIntegral hγ, metricBBG_eq_momentIntegral hγ,
    metricBGG_eq_negDerivMomentIntegral hγ, metricGGG_eq_secondDerivMomentIntegral hγ]
  simp only [Real.one_rpow, mul_one]
  rfl

/-- For any $0 < \alpha < 1/2$, $D/\sigma > 0$, and $\beta > 0$, there exists a crossover fugacity
$z^* > 0$ at which the thermodynamic curvature vanishes (`BPT.tex:413,447`, Figs. 3–5). -/
theorem exists_crossoverFugacity_of_pos_lt_half {D sigma alpha beta : ℝ} (ha0 : 0 < alpha)
    (ha1 : alpha < 1 / 2) (hDs : 0 < D / sigma) (hbeta : 0 < beta) :
    ∃ zStar > 0,
      alphaThermodynamicCurvature D sigma alpha beta zStar
        (wOfPhi alpha (-Real.log zStar)) = 0 := by
  obtain ⟨γ_neg, _, _, hR_neg⟩ :=
    curvature_neg_neg_gamma (D := D) (sigma := sigma) ha0 (by linarith) hDs
  obtain ⟨γ_pos, _, _, hR_pos⟩ :=
    curvature_pos_large_gamma (D := D) (sigma := sigma) ha0.le ha1 hDs
  have hγ_le : γ_neg ≤ γ_pos := by linarith
  let R : ℝ → ℝ := fun γ ↦
    alphaThermodynamicCurvature D sigma alpha 1 (Real.exp (-γ)) (wOfPhi alpha γ)
  have hcont : ContinuousOn R (Icc γ_neg γ_pos) :=
    (continuousOn_curvature_gamma hDs zero_lt_one).mono fun _ _ ↦
      Or.inl ⟨ha0, by linarith⟩
  obtain ⟨γStar, _, hR_zero⟩ := intermediate_value_Icc hγ_le hcont ⟨hR_neg.le, hR_pos.le⟩
  refine ⟨Real.exp (-γStar), Real.exp_pos _, ?_⟩
  rw [alphaThermodynamicCurvature_beta_scaling hbeta, Real.log_exp, neg_neg]
  dsimp [R] at hR_zero; rw [hR_zero, mul_zero]

/-! ## Section 3: Hyperbosonic Divergence ($\alpha < 0$, $1 < D/\sigma \le 3/2$) -/

/-- Critical chemical potential parameter $\gamma_c(\alpha) = -\log z_c(\alpha)$ for $\alpha < 0$,
where $z_c(\alpha) = (2 - 2\alpha)^{\alpha - 1}(-2\alpha)^{-\alpha}$ (`BPT.tex:472`). -/
@[expose] noncomputable def hyperbosonicCriticalGamma (alpha : ℝ) : ℝ :=
  -Real.log ((2 - 2 * alpha) ^ (alpha - 1) * (-2 * alpha) ^ (-alpha))

theorem hyperbosonicCriticalGamma_def (alpha : ℝ) :
    hyperbosonicCriticalGamma alpha =
      -Real.log ((2 - 2 * alpha) ^ (alpha - 1) * (-2 * alpha) ^ (-alpha)) := rfl

/-- Critical moment integral $M_p^c(\alpha) = \int_0^\infty n(\alpha, E + \gamma_c(\alpha)) E^p\,dE$
at the hyperbosonic boundary $\gamma_c(\alpha)$. -/
@[expose] noncomputable def hyperbosonicCriticalMoment (alpha p : ℝ) : ℝ :=
  ∫ E in Ioi (0 : ℝ), nOfPhi alpha (E + hyperbosonicCriticalGamma alpha) * E ^ p

theorem hyperbosonicCriticalMoment_def (alpha p : ℝ) :
    hyperbosonicCriticalMoment alpha p =
      ∫ E in Ioi (0 : ℝ), nOfPhi alpha (E + hyperbosonicCriticalGamma alpha) * E ^ p := rfl

private theorem phiAlpha_hyperbosonicCritical {alpha : ℝ} (ha : alpha < 0) :
    phiAlpha alpha (1 - 2 * alpha) = hyperbosonicCriticalGamma alpha := by
  have h2a : 0 < 2 - 2 * alpha := by linarith
  have hn2a : 0 < -2 * alpha := by linarith
  rw [phiAlpha_def, hyperbosonicCriticalGamma_def,
    show 1 - 2 * alpha + 1 = 2 - 2 * alpha by ring,
    show 1 - 2 * alpha - 1 = -2 * alpha by ring,
    Real.log_mul (Real.rpow_pos_of_pos h2a _).ne' (Real.rpow_pos_of_pos hn2a _).ne',
    Real.log_rpow h2a, Real.log_rpow hn2a]
  ring

private theorem mem_inPhiDomain_of_gt_critical {alpha y : ℝ} (ha : alpha < 0)
    (hy : hyperbosonicCriticalGamma alpha < y) : inPhiDomain alpha y :=
  Or.inr (Or.inr ⟨ha, by rwa [hyperbosonicCriticalGamma_def] at hy⟩)

/-- As $\gamma \to \gamma_c(\alpha)^+$, $w(\alpha, \gamma) \to 1 - 2\alpha$ (`BPT.tex:472`). -/
theorem tendsto_wOfPhi_hyperbosonicCriticalGamma {alpha : ℝ} (ha : alpha < 0) :
    Tendsto (wOfPhi alpha) (𝓝[>] hyperbosonicCriticalGamma alpha) (𝓝 (1 - 2 * alpha)) := by
  let γ_c : ℝ := hyperbosonicCriticalGamma alpha
  let w_c : ℝ := 1 - 2 * alpha
  have hwc_lb : wLowerBound alpha = w_c := by
    rw [wLowerBound_def, ite_eq_right_iff.mpr fun h ↦ (ha.ne h).elim, max_eq_right (by linarith)]
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let y₁ : ℝ := phiAlpha alpha (w_c + ε)
  have hy₁_gt : γ_c < y₁ := by
    have hcont : ContinuousOn (phiAlpha alpha) (Icc w_c (w_c + ε)) := by
      refine ContinuousOn.add
        (continuousOn_const.mul (ContinuousOn.log (continuous_id.add continuous_const).continuousOn
          fun w hw ↦ by dsimp; linarith [hw.1]))
        (continuousOn_const.mul (ContinuousOn.log (continuous_id.sub continuous_const).continuousOn
          fun w hw ↦ by dsimp; linarith [hw.1]))
    have hderiv : ∀ w ∈ Ioo w_c (w_c + ε), HasDerivAt (phiAlpha alpha)
        ((w + 2 * alpha - 1) / (w ^ 2 - 1)) w := fun w hw ↦ by
      have hw_lb : wLowerBound alpha < w := by rw [hwc_lb]; exact hw.1
      simpa [ite_eq_right_iff.mpr fun h ↦ (ha.ne h).elim] using hasDerivAt_phiAlpha hw_lb
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (phiAlpha alpha)
      (fun w ↦ (w + 2 * alpha - 1) / (w ^ 2 - 1)) (by linarith : w_c < w_c + ε) hcont hderiv
    have hc_pos : 0 < (c + 2 * alpha - 1) / (c ^ 2 - 1) := by
      have h1 : 0 < c + 2 * alpha - 1 := by dsimp [w_c] at hc; linarith [hc.1]
      have h2 : 0 < c ^ 2 - 1 := by dsimp [w_c] at hc; nlinarith [hc.1]
      exact div_pos h1 h2
    have hdiff : 0 < y₁ - γ_c := by
      dsimp [y₁, γ_c, w_c]
      rw [← phiAlpha_hyperbosonicCritical ha]
      rw [eq_div_iff (by linarith)] at hslope
      dsimp [w_c] at hslope
      nlinarith [hslope]
    linarith
  refine ⟨y₁ - γ_c, by linarith, fun γ hγ hdist ↦ ?_⟩
  have hγ_gt : γ_c < γ := mem_Ioi.mp hγ
  have hγ_lt : γ < y₁ := by linarith [(abs_lt.mp hdist).2]
  have hdom_γ : inPhiDomain alpha γ := mem_inPhiDomain_of_gt_critical ha hγ_gt
  have hdom_y₁ : inPhiDomain alpha y₁ := mem_inPhiDomain_of_gt_critical ha hy₁_gt
  have hw_gt : w_c < wOfPhi alpha γ := by rw [← hwc_lb]; exact wOfPhi_gt hdom_γ
  have hw_lt : wOfPhi alpha γ < w_c + ε := by
    calc wOfPhi alpha γ < wOfPhi alpha y₁ := wOfPhi_strictMonoOn alpha hdom_γ hdom_y₁ hγ_lt
      _ = w_c + ε := wOfPhi_phiAlpha (by linarith) (by rw [hwc_lb]; linarith)
  rw [Real.dist_eq, abs_of_pos (by linarith)]
  linarith

/-- For any $\alpha < 0$ and $p > -1$, the moment integral `momentIntegral alpha p γ` converges to
`hyperbosonicCriticalMoment alpha p` as $\gamma \to \gamma_c(\alpha)^+$. -/
theorem tendsto_momentIntegral_hyperbosonicCriticalGamma {alpha p : ℝ} (ha : alpha < 0)
    (hp : -1 < p) :
    Tendsto (momentIntegral alpha p) (𝓝[>] hyperbosonicCriticalGamma alpha)
      (𝓝 (hyperbosonicCriticalMoment alpha p)) := by
  let γ_c : ℝ := hyperbosonicCriticalGamma alpha
  have hdom_top : inPhiDomain alpha (γ_c + 1) := mem_inPhiDomain_of_gt_critical ha (by linarith)
  obtain ⟨C, _, hC_bd⟩ := nOfPhi_le_exp_neg hdom_top
  let bound : ℝ → ℝ := fun E ↦ (if E ≤ 1 then (1 : ℝ) else C * Real.exp (-(E + γ_c))) * E ^ p
  have hbound_int : IntegrableOn bound (Ioi 0) := by
    have hi1 : IntegrableOn (fun E : ℝ ↦ (1 : ℝ) * E ^ p) (Ioc 0 1) := by
      simpa using (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp
        (intervalIntegral.intervalIntegrable_rpow' hp)
    have hi2 : IntegrableOn (fun E : ℝ ↦ (C * Real.exp (-γ_c)) * (E ^ p * Real.exp (-E)))
        (Ioi 1) :=
      ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (by linarith : 0 < p + 1)
        zero_lt_one).mono_set (Ioi_subset_Ioi (by norm_num))).congr_fun
        (fun E _ ↦ by rw [add_sub_cancel_right, one_mul]) measurableSet_Ioi |>.const_mul _
    rw [← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1)]
    refine (hi1.congr_fun (fun E hE ↦ by
        dsimp [bound]; rw [ite_eq_left_iff.mpr fun h ↦ (h (mem_Ioc.mp hE).2).elim])
      measurableSet_Ioc).union (hi2.congr_fun (fun E hE ↦ by
        dsimp [bound]
        rw [ite_eq_right_iff.mpr fun h ↦ by linarith [mem_Ioi.mp hE],
          show -(E + γ_c) = -γ_c + -E by ring, Real.exp_add]; ring) measurableSet_Ioi)
  rw [show momentIntegral alpha p = fun γ ↦ ∫ E in Ioi (0 : ℝ), nOfPhi alpha (E + γ) * E ^ p by
    ext γ; exact momentIntegral_def alpha p γ, hyperbosonicCriticalMoment_def]
  refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
  · filter_upwards [eventually_mem_nhdsWithin,
      (nhdsWithin_le_nhds (eventually_lt_nhds (by linarith : γ_c < γ_c + 1)))] with γ hγ_gt _
    exact (integrableOn_momentIntegral hp
      (mem_inPhiDomain_of_gt_critical ha (mem_Ioi.mp hγ_gt))).aestronglyMeasurable
  · filter_upwards [eventually_mem_nhdsWithin,
      nhdsWithin_le_nhds (eventually_lt_nhds (by linarith : γ_c < γ_c + 1))] with γ hγ_gt hγ_lt
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun E hE ↦ ?_
    have hE_pos : 0 < E := mem_Ioi.mp hE
    have hdom_E : inPhiDomain alpha (E + γ) :=
      mem_inPhiDomain_of_gt_critical ha (by linarith [mem_Ioi.mp hγ_gt])
    have hn_pos : 0 < nOfPhi alpha (E + γ) := nOfPhi_pos hdom_E
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hn_pos.le (Real.rpow_nonneg hE_pos.le p))]
    by_cases hE1 : E ≤ 1
    · dsimp [bound]; rw [ite_eq_left_iff.mpr fun h ↦ (h hE1).elim, one_mul]
      exact mul_le_of_le_one_left (Real.rpow_nonneg hE_pos.le p)
        (nOfPhi_lt_one ha.ne hdom_E).le
    · dsimp [bound]; rw [ite_eq_right_iff.mpr fun h ↦ (hE1 h).elim]
      have hC_ge : nOfPhi alpha (E + γ) ≤ C * Real.exp (-(E + γ)) :=
        hC_bd (E + γ) (by linarith [mem_Ioi.mp hγ_gt])
      have hexp_le : Real.exp (-(E + γ)) ≤ Real.exp (-(E + γ_c)) :=
        Real.exp_le_exp.mpr (by linarith [mem_Ioi.mp hγ_gt])
      gcongr; exact hC_ge.trans (mul_le_mul_of_nonneg_left hexp_le (by
        have := nOfPhi_pos hdom_top; linarith [hC_bd (γ_c + 1) le_rfl, Real.exp_pos (-(γ_c + 1))]))
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun E hE ↦ ?_
    have hdom_Ec : inPhiDomain alpha (E + γ_c) :=
      mem_inPhiDomain_of_gt_critical ha (by linarith [mem_Ioi.mp hE])
    have hc : ContinuousAt (fun γ ↦ nOfPhi alpha (E + γ)) γ_c :=
      ((continuousOn_nOfPhi alpha).continuousAt ((isOpen_inPhiDomain alpha).mem_nhds
        hdom_Ec)).comp (continuousAt_const.add continuousAt_id)
    exact (hc.tendsto.mono_left nhdsWithin_le_nhds).mul_const (E ^ p)

private theorem integrableOn_hyperbosonicCriticalMoment {alpha p : ℝ} (ha : alpha < 0)
    (hp : -1 < p) :
    IntegrableOn (fun E : ℝ ↦ nOfPhi alpha (E + hyperbosonicCriticalGamma alpha) * E ^ p)
      (Ioi 0) := by
  let γ_c : ℝ := hyperbosonicCriticalGamma alpha
  have hdom_top : inPhiDomain alpha (γ_c + 1) := mem_inPhiDomain_of_gt_critical ha (by linarith)
  obtain ⟨C, _, hC_bd⟩ := nOfPhi_le_exp_neg hdom_top
  have hi1 : IntegrableOn (fun E : ℝ ↦ (1 : ℝ) * E ^ p) (Ioc 0 1) := by
    simpa using (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp
      (intervalIntegral.intervalIntegrable_rpow' hp)
  have hi2 : IntegrableOn (fun E : ℝ ↦ (C * Real.exp (-γ_c)) * (E ^ p * Real.exp (-E)))
      (Ioi 1) :=
    ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (by linarith : 0 < p + 1)
      zero_lt_one).mono_set (Ioi_subset_Ioi (by norm_num))).congr_fun
      (fun E _ ↦ by rw [add_sub_cancel_right, one_mul]) measurableSet_Ioi |>.const_mul _
  have hcont : ContinuousOn (fun E : ℝ ↦ nOfPhi alpha (E + γ_c) * E ^ p) (Ioi 0) := by
    refine ContinuousOn.mul (fun E hE ↦ ?_) (fun E hE ↦
      (Real.continuousAt_rpow_const E p (Or.inl (mem_Ioi.mp hE).ne')).continuousWithinAt)
    have hdom_Ec : inPhiDomain alpha (E + γ_c) :=
      mem_inPhiDomain_of_gt_critical ha (by linarith [mem_Ioi.mp hE])
    exact ((continuousOn_nOfPhi alpha).continuousAt ((isOpen_inPhiDomain alpha).mem_nhds
      hdom_Ec)).comp_of_eq (continuousAt_id.add continuousAt_const) rfl |>.continuousWithinAt
  have h1 : IntegrableOn (fun E : ℝ ↦ nOfPhi alpha (E + γ_c) * E ^ p) (Ioc 0 1) :=
    hi1.mono' ((hcont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun E hE ↦ by
        have hdom_E : inPhiDomain alpha (E + γ_c) :=
          mem_inPhiDomain_of_gt_critical ha (by linarith [hE.1])
        rw [Real.norm_of_nonneg (mul_nonneg (nOfPhi_pos hdom_E).le (Real.rpow_nonneg hE.1.le p)),
          one_mul]
        exact mul_le_of_le_one_left (Real.rpow_nonneg hE.1.le p) (nOfPhi_lt_one ha.ne hdom_E).le)
  have h2 : IntegrableOn (fun E : ℝ ↦ nOfPhi alpha (E + γ_c) * E ^ p) (Ioi 1) :=
    hi2.mono' ((hcont.mono (Ioi_subset_Ioi (by norm_num))).aestronglyMeasurable measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun E hE ↦ by
        have hE_gt : 1 < E := mem_Ioi.mp hE
        have hdom_E : inPhiDomain alpha (E + γ_c) :=
          mem_inPhiDomain_of_gt_critical ha (by linarith)
        rw [Real.norm_of_nonneg (mul_nonneg (nOfPhi_pos hdom_E).le
          (Real.rpow_nonneg (by linarith) p))]
        calc nOfPhi alpha (E + γ_c) * E ^ p
            ≤ (C * Real.exp (-(E + γ_c))) * E ^ p :=
              mul_le_mul_of_nonneg_right (hC_bd (E + γ_c) (by linarith))
                (Real.rpow_nonneg (by linarith) p)
          _ = (C * Real.exp (-γ_c)) * (E ^ p * Real.exp (-E)) := by
              rw [show -(E + γ_c) = -γ_c + -E by ring, Real.exp_add]; ring)
  rw [← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1)]
  exact h1.union h2

private theorem tendsto_setIntegral_Ioi_hyperbosonicCritical {alpha p : ℝ} (ha : alpha < 0)
    (hp : -1 < p) :
    Tendsto (fun δ : ℝ ↦ ∫ E in Ioi δ, nOfPhi alpha (E + hyperbosonicCriticalGamma alpha) * E ^ p)
      (𝓝[>] 0) (𝓝 (hyperbosonicCriticalMoment alpha p)) := by
  let γ_c : ℝ := hyperbosonicCriticalGamma alpha
  let f : ℝ → ℝ := fun E ↦ nOfPhi alpha (E + γ_c) * E ^ p
  have hf_int : IntegrableOn f (Ioi 0) := integrableOn_hyperbosonicCriticalMoment ha hp
  have hf_int_univ : Integrable ((Ioi (0 : ℝ)).indicator f) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr hf_int
  have hcongr : ∀ δ : ℝ,
      (∫ E : ℝ, (Ioi δ).indicator f E) = ∫ E in Ioi δ, f E := fun δ ↦
    integral_indicator measurableSet_Ioi
  rw [hyperbosonicCriticalMoment_def, ← integral_indicator measurableSet_Ioi]
  have ht := tendsto_integral_filter_of_dominated_convergence
    (l := 𝓝[>] (0 : ℝ))
    (F := fun δ : ℝ ↦ (Ioi δ).indicator f) (f := (Ioi (0 : ℝ)).indicator f)
    (fun E ↦ ‖(Ioi (0 : ℝ)).indicator f E‖) ?_ ?_ hf_int_univ.norm ?_
  · exact ht.congr (fun δ ↦ hcongr δ)
  · filter_upwards [eventually_mem_nhdsWithin] with δ hδ
    exact ((integrable_indicator_iff measurableSet_Ioi).mpr
      (hf_int.mono_set (Ioi_subset_Ioi (mem_Ioi.mp hδ).le))).1
  · filter_upwards [eventually_mem_nhdsWithin] with δ hδ
    refine Eventually.of_forall fun E ↦ ?_
    by_cases hEδ : δ < E
    · rw [indicator_of_mem (mem_Ioi.mpr hEδ), indicator_of_mem (mem_Ioi.mpr (lt_trans hδ hEδ))]
    · rw [indicator_of_notMem hEδ, norm_zero]; exact norm_nonneg _
  · refine Eventually.of_forall fun E ↦ ?_
    by_cases hE0 : 0 < E
    · have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < E :=
        nhdsWithin_le_nhds (eventually_lt_nhds hE0)
      rw [indicator_of_mem (mem_Ioi.mpr hE0)]
      exact tendsto_const_nhds.congr' (hev.mono fun δ hδ ↦ (indicator_of_mem hδ f).symm)
    · have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ¬ δ < E :=
        eventually_mem_nhdsWithin.mono fun δ hδ hlt ↦ hE0 (lt_trans hδ hlt)
      rw [indicator_of_notMem hE0]
      exact tendsto_const_nhds.congr' (hev.mono fun δ hδ ↦ (indicator_of_notMem hδ f).symm)

private theorem hyperbosonicCritical_ibp_trunc {alpha q δ : ℝ} (ha : alpha < 0) (hq : 0 < q)
    (hδ : 0 < δ) :
    ∫ E in Ioi δ, (-deriv (nOfPhi alpha) (E + hyperbosonicCriticalGamma alpha)) * E ^ q =
      nOfPhi alpha (δ + hyperbosonicCriticalGamma alpha) * δ ^ q +
        q * ∫ E in Ioi δ, nOfPhi alpha (E + hyperbosonicCriticalGamma alpha) * E ^ (q - 1) := by
  let γ_c : ℝ := hyperbosonicCriticalGamma alpha
  have hdom_δ : inPhiDomain alpha (δ + γ_c) := mem_inPhiDomain_of_gt_critical ha (by linarith)
  let u : ℝ → ℝ := fun E ↦ -nOfPhi alpha (E + γ_c)
  let u' : ℝ → ℝ := fun E ↦ -deriv (nOfPhi alpha) (E + γ_c)
  let v : ℝ → ℝ := fun E ↦ E ^ q
  let v' : ℝ → ℝ := fun E ↦ q * E ^ (q - 1)
  have hu : ∀ E ∈ Ioi δ, HasDerivAt u (u' E) E := fun E hE ↦ by
    have hdom_E : inPhiDomain alpha (E + γ_c) :=
      mem_inPhiDomain_of_gt_critical ha (by linarith [mem_Ioi.mp hE])
    have hcomp := (hasDerivAt_nOfPhi hdom_E).comp E ((hasDerivAt_id E).add_const γ_c)
    rw [mul_one, ← (hasDerivAt_nOfPhi hdom_E).deriv] at hcomp
    exact hcomp.neg
  have hv : ∀ E ∈ Ioi δ, HasDerivAt v (v' E) E := fun E hE ↦
    Real.hasDerivAt_rpow_const (Or.inl (by linarith [mem_Ioi.mp hE]))
  have huv' : IntegrableOn (u * v') (Ioi δ) := by
    have hi : IntegrableOn (fun E : ℝ ↦ nOfPhi alpha (E + γ_c) * E ^ (q - 1)) (Ioi δ) :=
      (integrableOn_hyperbosonicCriticalMoment ha (by linarith : -1 < q - 1)).mono_set
        (Ioi_subset_Ioi hδ.le)
    exact IntegrableOn.congr_fun (hi.const_mul (-q))
      (fun E _ ↦ by dsimp [u, v']; ring) measurableSet_Ioi
  have hu'v : IntegrableOn (u' * v) (Ioi δ) := by
    obtain ⟨C, _, hC_bd⟩ := norm_iteratedDeriv_nOfPhi_le hdom_δ 1
    have hi_exp : IntegrableOn (fun E : ℝ ↦ (C * Real.exp (-γ_c)) * (E ^ q * Real.exp (-E)))
        (Ioi δ) :=
      ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (by linarith : 0 < q + 1)
        zero_lt_one).mono_set (Ioi_subset_Ioi hδ.le)).congr_fun
        (fun E _ ↦ by rw [add_sub_cancel_right, one_mul]) measurableSet_Ioi |>.const_mul _
    have hcont : ContinuousOn (u' * v) (Ioi δ) := by
      refine ContinuousOn.mul (fun E hE ↦ ?_) (fun E hE ↦ ?_)
      · have hdom_E : inPhiDomain alpha (E + γ_c) :=
          mem_inPhiDomain_of_gt_critical ha (by linarith [mem_Ioi.mp hE])
        have hc : ContinuousAt (deriv (nOfPhi alpha)) (E + γ_c) := by
          simpa [iteratedDeriv_one] using
            (contDiffOn_iteratedDeriv_nOfPhi alpha 1).continuousOn.continuousAt
              ((isOpen_inPhiDomain alpha).mem_nhds hdom_E)
        exact (hc.neg.comp_of_eq (continuousAt_id.add continuousAt_const) rfl).continuousWithinAt
      · exact (Real.continuousAt_rpow_const E q
          (Or.inl (by linarith [mem_Ioi.mp hE]))).continuousWithinAt
    refine hi_exp.mono' (hcont.aestronglyMeasurable measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun E hE ↦ ?_)
    have hE_gt : δ < E := mem_Ioi.mp hE
    have h1 : ‖deriv (nOfPhi alpha) (E + γ_c)‖ ≤ C * Real.exp (-(E + γ_c)) := by
      simpa [iteratedDeriv_one] using hC_bd (E + γ_c) (by linarith)
    rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_nonneg (Real.rpow_nonneg (by linarith) q)]
    rw [Real.norm_eq_abs] at h1
    calc |deriv (nOfPhi alpha) (E + γ_c)| * E ^ q
        ≤ (C * Real.exp (-(E + γ_c))) * E ^ q :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (by linarith) q)
      _ = (C * Real.exp (-γ_c)) * (E ^ q * Real.exp (-E)) := by
          rw [show -(E + γ_c) = -γ_c + -E by ring, Real.exp_add]; ring
  have hzero : Tendsto (u * v) (𝓝[>] δ) (𝓝 (-nOfPhi alpha (δ + γ_c) * δ ^ q)) := by
    have hu0 : ContinuousAt u δ := by
      have hc : ContinuousAt (nOfPhi alpha) (δ + γ_c) :=
        (continuousOn_nOfPhi alpha).continuousAt ((isOpen_inPhiDomain alpha).mem_nhds hdom_δ)
      exact (hc.comp_of_eq (continuousAt_id.add continuousAt_const) rfl).neg
    have hv0 : ContinuousAt v δ := Real.continuousAt_rpow_const δ q (Or.inl hδ.ne')
    exact (hu0.mul hv0).tendsto.mono_left nhdsWithin_le_nhds
  have hinf : Tendsto (u * v) atTop (𝓝 0) := by
    obtain ⟨C, _, hC_bd⟩ := nOfPhi_le_exp_neg hdom_δ
    have hbd : ∀ᶠ E in atTop,
        ‖(u * v) E‖ ≤ (C * Real.exp (-γ_c)) * (E ^ q * Real.exp (-E)) := by
      filter_upwards [eventually_ge_atTop δ] with E hE
      have hE_pos : 0 < E := lt_of_lt_of_le hδ hE
      have hdom_E : inPhiDomain alpha (E + γ_c) :=
        mem_inPhiDomain_of_gt_critical ha (by linarith)
      rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_neg,
        abs_of_pos (nOfPhi_pos hdom_E), abs_of_pos (Real.rpow_pos_of_pos hE_pos q)]
      calc nOfPhi alpha (E + γ_c) * E ^ q
          ≤ (C * Real.exp (-(E + γ_c))) * E ^ q :=
            mul_le_mul_of_nonneg_right (hC_bd (E + γ_c) (by linarith))
              (Real.rpow_pos_of_pos hE_pos q).le
        _ = (C * Real.exp (-γ_c)) * (E ^ q * Real.exp (-E)) := by
            rw [show -(E + γ_c) = -γ_c + -E by ring, Real.exp_add]; ring
    exact squeeze_zero_norm' hbd
      (by simpa [mul_zero] using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero q 1
        zero_lt_one).const_mul (C * Real.exp (-γ_c)))
  have hibp := integral_Ioi_mul_deriv_eq_deriv_mul hu hv huv' hu'v hzero hinf
  have h1 : (∫ E in Ioi δ, (-deriv (nOfPhi alpha) (E + γ_c)) * E ^ q) =
      ∫ E in Ioi δ, u' E * v E :=
    setIntegral_congr_fun measurableSet_Ioi fun E _ ↦ rfl
  have h2 : (∫ E in Ioi δ, u E * v' E) =
      -q * ∫ E in Ioi δ, nOfPhi alpha (E + γ_c) * E ^ (q - 1) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun E _ ↦ by dsimp [u, v']; ring
  linarith

private theorem hyperbosonicCritical_det2_pos {alpha s : ℝ} (ha : alpha < 0) (hs : 1 < s) :
    0 < hyperbosonicCriticalMoment alpha s ∧
      0 < hyperbosonicCriticalMoment alpha (s - 1) ∧
      0 < hyperbosonicCriticalMoment alpha (s - 2) ∧
      0 < (s + 1) * hyperbosonicCriticalMoment alpha s *
          ((s - 1) * hyperbosonicCriticalMoment alpha (s - 2)) -
        s ^ 2 * hyperbosonicCriticalMoment alpha (s - 1) ^ 2 := by
  let γ_c : ℝ := hyperbosonicCriticalGamma alpha
  have hpos_m : ∀ {p : ℝ}, -1 < p → 0 < hyperbosonicCriticalMoment alpha p := fun {p} hp ↦ by
    have hm1 : 0 < momentIntegral alpha p (γ_c + 1) :=
      momentIntegral_pos hp (mem_inPhiDomain_of_gt_critical ha (by linarith))
    have hle : ∀ᶠ γ in 𝓝[>] γ_c, momentIntegral alpha p (γ_c + 1) ≤ momentIntegral alpha p γ := by
      filter_upwards [eventually_mem_nhdsWithin,
        nhdsWithin_le_nhds (eventually_lt_nhds (by linarith : γ_c < γ_c + 1))] with γ hγ_gt hγ_lt
      rw [momentIntegral_def, momentIntegral_def]
      refine setIntegral_mono_on
        (integrableOn_momentIntegral hp (mem_inPhiDomain_of_gt_critical ha (by linarith)))
        (integrableOn_momentIntegral hp (mem_inPhiDomain_of_gt_critical ha (mem_Ioi.mp hγ_gt)))
        measurableSet_Ioi fun E hE ↦ ?_
      have hE_pos : 0 < E := mem_Ioi.mp hE
      exact mul_le_mul_of_nonneg_right
        ((nOfPhi_strictAntiOn alpha).antitoneOn
          (mem_inPhiDomain_of_gt_critical ha (by linarith [mem_Ioi.mp hγ_gt]))
          (mem_inPhiDomain_of_gt_critical ha (by linarith)) (by linarith))
        (Real.rpow_nonneg hE_pos.le p)
    exact hm1.trans_le (ge_of_tendsto (tendsto_momentIntegral_hyperbosonicCriticalGamma ha hp) hle)
  have hMs := hpos_m (by linarith : -1 < s)
  have hMsm1 := hpos_m (by linarith : -1 < s - 1)
  have hMsm2 := hpos_m (by linarith : -1 < s - 2)
  refine ⟨hMs, hMsm1, hMsm2, ?_⟩
  let M2 : ℝ := hyperbosonicCriticalMoment alpha s
  let M1 : ℝ := hyperbosonicCriticalMoment alpha (s - 1)
  let M0 : ℝ := hyperbosonicCriticalMoment alpha (s - 2)
  let c : ℝ := s * M1 / ((s - 1) * M0)
  let w : ℝ → ℝ := fun E ↦ -deriv (nOfPhi alpha) (E + γ_c)
  let g : ℝ → ℝ := fun E ↦ (E - c) ^ 2 * w E * E ^ (s - 1)
  have hw_cont_on : ∀ δ : ℝ, 0 < δ → ContinuousOn w (Ioi δ) := fun δ hδ E hE ↦ by
    have hdom_E : inPhiDomain alpha (E + γ_c) :=
      mem_inPhiDomain_of_gt_critical ha (by linarith [mem_Ioi.mp hE])
    have hc : ContinuousAt (deriv (nOfPhi alpha)) (E + γ_c) := by
      simpa [iteratedDeriv_one] using
        (contDiffOn_iteratedDeriv_nOfPhi alpha 1).continuousOn.continuousAt
          ((isOpen_inPhiDomain alpha).mem_nhds hdom_E)
    exact (hc.neg.comp_of_eq (continuousAt_id.add continuousAt_const) rfl).continuousWithinAt
  have hg_cont_on : ∀ δ : ℝ, 0 < δ → ContinuousOn g (Ioi δ) := fun δ hδ ↦
    (((continuous_id.sub continuous_const).pow 2).continuousOn.mul (hw_cont_on δ hδ)).mul
      (ContinuousOn.rpow_const continuousOn_id fun E hE ↦ Or.inl (by linarith [mem_Ioi.mp hE]))
  let η : ℝ := ∫ E in Ioc 1 3, g E
  have hη_pos : 0 < η := by
    dsimp [η]
    rw [← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 3)]
    refine intervalIntegral.integral_pos (by norm_num)
      ((hg_cont_on (1 / 2) (by norm_num)).mono fun E hE ↦ mem_Ioi.mpr (by linarith [hE.1]))
      (fun E hE ↦ mul_nonneg (mul_nonneg (sq_nonneg _)
        (negDeriv_nOfPhi_pos (mem_inPhiDomain_of_gt_critical ha (by linarith [hE.1]))).le)
        (Real.rpow_nonneg (by linarith [hE.1]) _)) ?_
    obtain ⟨E₀, hE₀_mem, hE₀_ne⟩ : ∃ E₀ ∈ Icc (1 : ℝ) 3, E₀ ≠ c := by
      by_cases hc2 : (2 : ℝ) = c
      · exact ⟨5 / 2, ⟨by norm_num, by norm_num⟩, by linarith⟩
      · exact ⟨2, ⟨by norm_num, by norm_num⟩, hc2⟩
    refine ⟨E₀, hE₀_mem, mul_pos (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hE₀_ne))
      (negDeriv_nOfPhi_pos (mem_inPhiDomain_of_gt_critical ha (by linarith [hE₀_mem.1]))))
      (Real.rpow_pos_of_pos (by linarith [hE₀_mem.1]) _)⟩
  have hw_int : ∀ {q δ : ℝ}, 0 < q → 0 < δ → IntegrableOn (fun E : ℝ ↦ w E * E ^ q) (Ioi δ) := by
    intro q δ hq hδ
    have hdom_δ : inPhiDomain alpha (δ + γ_c) := mem_inPhiDomain_of_gt_critical ha (by linarith)
    obtain ⟨C, _, hC_bd⟩ := norm_iteratedDeriv_nOfPhi_le hdom_δ 1
    have hi_exp : IntegrableOn (fun E : ℝ ↦ (C * Real.exp (-γ_c)) * (E ^ q * Real.exp (-E)))
        (Ioi δ) :=
      ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (by linarith : 0 < q + 1)
        zero_lt_one).mono_set (Ioi_subset_Ioi hδ.le)).congr_fun
        (fun E _ ↦ by rw [add_sub_cancel_right, one_mul]) measurableSet_Ioi |>.const_mul _
    have hcont : ContinuousOn (fun E : ℝ ↦ w E * E ^ q) (Ioi δ) :=
      (hw_cont_on δ hδ).mul (ContinuousOn.rpow_const continuousOn_id
        fun E hE ↦ Or.inl (by linarith [mem_Ioi.mp hE]))
    refine hi_exp.mono' (hcont.aestronglyMeasurable measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun E hE ↦ ?_)
    have hE_gt : δ < E := mem_Ioi.mp hE
    have h1 : ‖deriv (nOfPhi alpha) (E + γ_c)‖ ≤ C * Real.exp (-(E + γ_c)) := by
      simpa [iteratedDeriv_one] using hC_bd (E + γ_c) (by linarith)
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (Real.rpow_nonneg (by linarith) q)]
    rw [Real.norm_eq_abs] at h1
    calc |deriv (nOfPhi alpha) (E + γ_c)| * E ^ q
        ≤ (C * Real.exp (-(E + γ_c))) * E ^ q :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (by linarith) q)
      _ = (C * Real.exp (-γ_c)) * (E ^ q * Real.exp (-E)) := by
          rw [show -(E + γ_c) = -γ_c + -E by ring, Real.exp_add]; ring
  let I_trunc : ℝ → ℝ → ℝ := fun q δ ↦ ∫ E in Ioi δ, w E * E ^ q
  have hη_le : ∀ δ ∈ Ioo (0 : ℝ) 1,
      η ≤ I_trunc (s + 1) δ - 2 * c * I_trunc s δ + c ^ 2 * I_trunc (s - 1) δ := by
    intro δ hδ
    have h0 : IntegrableOn (fun E : ℝ ↦ w E * E ^ (s - 1)) (Ioi δ) :=
      hw_int (by linarith) hδ.1
    have h1 : IntegrableOn (fun E : ℝ ↦ w E * E ^ s) (Ioi δ) :=
      hw_int (by linarith) hδ.1
    have h2 : IntegrableOn (fun E : ℝ ↦ w E * E ^ (s + 1)) (Ioi δ) :=
      hw_int (by linarith) hδ.1
    have hg_eq : ∀ E ∈ Ioi δ, g E =
        (w E * E ^ (s + 1) + (-2 * c) * (w E * E ^ s)) + c ^ 2 * (w E * E ^ (s - 1)) := by
      intro E hE
      have hE_pos : 0 < E := lt_trans hδ.1 (mem_Ioi.mp hE)
      have hEs : E ^ s = E ^ (s - 1) * E := by
        rw [← Real.rpow_add_one hE_pos.ne', sub_add_cancel]
      have hEs1 : E ^ (s + 1) = E ^ (s - 1) * E ^ 2 := by
        rw [← Real.rpow_natCast E 2, ← Real.rpow_add hE_pos]; congr 1; ring
      dsimp [g]; rw [hEs, hEs1]; ring
    have hg_int : IntegrableOn g (Ioi δ) :=
      ((h2.add (h1.const_mul (-2 * c))).add (h0.const_mul (c ^ 2))).congr_fun
        (fun E hE ↦ (hg_eq E hE).symm) measurableSet_Ioi
    have hsub : Ioc (1 : ℝ) 3 ⊆ Ioi δ := fun E hE ↦ mem_Ioi.mpr (by linarith [hE.1, hδ.2])
    have hmono : η ≤ ∫ E in Ioi δ, g E :=
      setIntegral_mono_set hg_int
        (ae_restrict_of_forall_mem measurableSet_Ioi fun E hE ↦
          mul_nonneg (mul_nonneg (sq_nonneg _)
            (negDeriv_nOfPhi_pos (mem_inPhiDomain_of_gt_critical ha
              (by linarith [hδ.1, mem_Ioi.mp hE]))).le)
            (Real.rpow_nonneg (lt_trans hδ.1 (mem_Ioi.mp hE)).le _))
        (ae_of_all _ hsub)
    have hadd1 := integral_add (μ := volume.restrict (Ioi δ))
      (h2.add (h1.const_mul (-2 * c))) (h0.const_mul (c ^ 2))
    have hadd2 := integral_add (μ := volume.restrict (Ioi δ)) h2 (h1.const_mul (-2 * c))
    simp only [Pi.add_apply] at hadd1 hadd2
    have hval : ∫ E in Ioi δ, g E =
        I_trunc (s + 1) δ - 2 * c * I_trunc s δ + c ^ 2 * I_trunc (s - 1) δ := by
      calc ∫ E in Ioi δ, g E
          = ∫ E in Ioi δ,
              ((w E * E ^ (s + 1) + (-2 * c) * (w E * E ^ s)) + c ^ 2 * (w E * E ^ (s - 1))) :=
            setIntegral_congr_fun measurableSet_Ioi hg_eq
        _ = I_trunc (s + 1) δ + (-2 * c) * I_trunc s δ + c ^ 2 * I_trunc (s - 1) δ := by
            rw [hadd1, hadd2, integral_const_mul, integral_const_mul]
        _ = _ := by ring
    linarith
  have hI_tendsto : ∀ {q : ℝ}, 0 < q →
      Tendsto (I_trunc q) (𝓝[>] 0) (𝓝 (q * hyperbosonicCriticalMoment alpha (q - 1))) := by
    intro q hq
    have hev : I_trunc q =ᶠ[𝓝[>] 0] fun δ ↦ nOfPhi alpha (δ + γ_c) * δ ^ q +
        q * ∫ E in Ioi δ, nOfPhi alpha (E + γ_c) * E ^ (q - 1) :=
      eventually_mem_nhdsWithin.mono fun δ hδ ↦ hyperbosonicCritical_ibp_trunc ha hq hδ
    have hbnd : Tendsto (fun δ : ℝ ↦ nOfPhi alpha (δ + γ_c) * δ ^ q) (𝓝[>] 0) (𝓝 0) := by
      have hδ0 : Tendsto (fun δ : ℝ ↦ δ ^ q) (𝓝[>] 0) (𝓝 0) :=
        ((Real.continuousAt_rpow_const 0 q (Or.inr hq.le)).tendsto).mono_left nhdsWithin_le_nhds
        |>.trans_eq (by simp [Real.zero_rpow hq.ne'])
      refine squeeze_zero' (eventually_mem_nhdsWithin.mono fun δ hδ ↦
        mul_nonneg (nOfPhi_pos (mem_inPhiDomain_of_gt_critical ha
          (by linarith [mem_Ioi.mp hδ]))).le (Real.rpow_nonneg (mem_Ioi.mp hδ).le q))
        (eventually_mem_nhdsWithin.mono fun δ hδ ↦
          mul_le_of_le_one_left (Real.rpow_nonneg (mem_Ioi.mp hδ).le q)
            (nOfPhi_lt_one ha.ne (mem_inPhiDomain_of_gt_critical ha
              (by linarith [mem_Ioi.mp hδ]))).le)
        hδ0
    have hint := (tendsto_setIntegral_Ioi_hyperbosonicCritical ha (by linarith : -1 < q -
      1)).const_mul
      q
    have hsum := hbnd.add hint
    rw [zero_add] at hsum
    exact hsum.congr' (hev.mono fun δ h ↦ h.symm)
  have hlim_rhs : Tendsto
      (fun δ : ℝ ↦ I_trunc (s + 1) δ - 2 * c * I_trunc s δ + c ^ 2 * I_trunc (s - 1) δ)
      (𝓝[>] 0) (𝓝 ((s + 1) * M2 - 2 * c * (s * M1) + c ^ 2 * ((s - 1) * M0))) := by
    have t1 : Tendsto (I_trunc (s + 1)) (𝓝[>] 0) (𝓝 ((s + 1) * M2)) := by
      simpa [M2, add_sub_cancel_right] using hI_tendsto (by linarith : 0 < s + 1)
    have t2 := (hI_tendsto (by linarith : 0 < s)).const_mul (2 * c)
    have t3 : Tendsto (fun δ ↦ c ^ 2 * I_trunc (s - 1) δ) (𝓝[>] 0)
        (𝓝 (c ^ 2 * ((s - 1) * M0))) := by
      have ht := (hI_tendsto (by linarith : 0 < s - 1)).const_mul (c ^ 2)
      rwa [show s - 1 - 1 = s - 2 by ring] at ht
    exact (t1.sub t2).add t3
  have hev_le : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      η ≤ I_trunc (s + 1) δ - 2 * c * I_trunc s δ + c ^ 2 * I_trunc (s - 1) δ := by
    filter_upwards [eventually_mem_nhdsWithin,
      nhdsWithin_le_nhds (eventually_lt_nhds zero_lt_one)] with δ hδ0 hδ1
    exact hη_le δ ⟨hδ0, hδ1⟩
  have hquad_pos : 0 < (s + 1) * M2 - 2 * c * (s * M1) + c ^ 2 * ((s - 1) * M0) :=
    hη_pos.trans_le (ge_of_tendsto hlim_rhs hev_le)
  have hden_pos : 0 < (s - 1) * M0 := mul_pos (by linarith) hMsm2
  have hs1_ne : s - 1 ≠ 0 := by linarith
  have hM0_ne : M0 ≠ 0 := hMsm2.ne'
  have hmul : ((s - 1) * M0) * ((s + 1) * M2 - 2 * c * (s * M1) + c ^ 2 * ((s - 1) * M0)) =
      (s + 1) * M2 * ((s - 1) * M0) - s ^ 2 * M1 ^ 2 := by
    dsimp [c]
    field_simp [hs1_ne, hM0_ne]
    ring
  rw [← hmul]
  exact mul_pos hden_pos hquad_pos

private theorem hyperbosonic_poly_pos {alpha w : ℝ} (ha : alpha < 0) (hw : 1 - 2 * alpha ≤ w) :
    0 < w ^ 3 - 3 * w - 4 * alpha + 2 := by
  let w_c : ℝ := 1 - 2 * alpha
  have hwc_gt1 : 1 < w_c := by dsimp [w_c]; linarith
  have hwc_pos : 0 < w_c ^ 3 - 3 * w_c - 4 * alpha + 2 := by
    have hid : w_c ^ 3 - 3 * w_c - 4 * alpha + 2 = w_c * (w_c ^ 2 - 1) := by dsimp [w_c]; ring
    rw [hid]; exact mul_pos (by linarith) (by nlinarith)
  let P : ℝ → ℝ := fun u ↦ u ^ 3 - 3 * u - 4 * alpha + 2
  have hmono : MonotoneOn P (Ici w_c) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici w_c)
      ((((continuous_id.pow 3).sub (continuous_const.mul continuous_id)).sub
        continuous_const).add continuous_const).continuousOn
      ((((differentiable_id.pow 3).sub (differentiable_const _ |>.mul differentiable_id)).sub
        (differentiable_const _)).add (differentiable_const _)).differentiableOn
      fun u hu ↦ ?_
    rw [interior_Ici] at hu
    have hu1 : 1 < u := lt_trans hwc_gt1 (mem_Ioi.mp hu)
    have hd : HasDerivAt P (3 * (u ^ 2 - 1)) u := by
      refine (((((hasDerivAt_id u).pow 3).sub ((hasDerivAt_id u).const_mul 3)).sub_const
        (4 * alpha)).add_const 2).congr_deriv ?_
      dsimp; ring
    rw [hd.deriv]; nlinarith
  exact lt_of_lt_of_le hwc_pos (hmono self_mem_Ici (mem_Ici.mpr hw) hw)

private theorem integrableOn_metricGGG_integrand {alpha s γ : ℝ} (ha : alpha < 0) (hs : 1 < s)
    (hγ : hyperbosonicCriticalGamma alpha < γ) :
    IntegrableOn (fun w ↦
        ((w ^ 3 - 3 * w - 4 * alpha + 2) / (w ^ 3 * (w + 2 * alpha - 1) ^ 2)) *
          (Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * Real.exp (-γ))) ^ (s - 1))
      (Ioi (wOfPhi alpha γ)) := by
  let w0 : ℝ := wOfPhi alpha γ
  let z : ℝ := Real.exp (-γ)
  have hz : 0 < z := Real.exp_pos _
  have hdom : inPhiDomain alpha γ := mem_inPhiDomain_of_gt_critical ha hγ
  have hw_c : 1 - 2 * alpha < w0 := wOfPhi_pole_lt ha.ne hdom
  have hw0 : 1 < w0 := by linarith
  have heps0 : epsOfW alpha 1 z w0 = 0 := by
    have h1 : 0 < w0 + 1 := by linarith
    have h2 : 0 < w0 - 1 := by linarith
    have hp1 : 0 < (w0 + 1) ^ (1 - alpha) := Real.rpow_pos_of_pos h1 _
    have hp2 : 0 < (w0 - 1) ^ alpha := Real.rpow_pos_of_pos h2 _
    rw [epsOfW_def, inv_one, one_mul, Real.log_mul (mul_pos hp1 hp2).ne' hz.ne',
      Real.log_mul hp1.ne' hp2.ne', Real.log_rpow h1, Real.log_rpow h2, Real.log_exp]
    have hpe := phiAlpha_wOfPhi hdom
    rw [phiAlpha_def] at hpe
    linarith
  let L : ℝ → ℝ := fun w ↦ Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * z)
  let Rrat : ℝ → ℝ := fun w ↦ (w ^ 3 - 3 * w - 4 * alpha + 2) / (w ^ 3 * (w + 2 * alpha - 1) ^ 2)
  have hL_eq : L = epsOfW alpha 1 z := funext fun w ↦ by simp [L, epsOfW_def]
  have hL_mono : StrictMonoOn L (Ici w0) := by
    rw [hL_eq]
    exact (epsOfW_strictMonoOn_of_neg ha zero_lt_one hz).mono (Ici_subset_Ioi.mpr hw_c)
  have hL_pos : ∀ w : ℝ, w0 < w → 0 < L w := fun w hw ↦ by
    rw [← heps0, ← hL_eq]; exact hL_mono self_mem_Ici (mem_Ici.mpr hw.le) hw
  have hL_cont : ContinuousOn L (Ici w0) := by
    refine ContinuousOn.log (fun x hx ↦ ?_) fun x hx ↦ ?_
    · have hx1 : 1 < x := lt_of_lt_of_le hw0 (mem_Ici.mp hx)
      have ha1 : ContinuousAt (fun y : ℝ ↦ (y + 1) ^ (1 - alpha)) x :=
        (continuousAt_id.add continuousAt_const).rpow_const (Or.inl (by dsimp; linarith))
      have ha2 : ContinuousAt (fun y : ℝ ↦ (y - 1) ^ alpha) x :=
        (continuousAt_id.sub continuousAt_const).rpow_const (Or.inl (by dsimp; linarith))
      exact ((ha1.mul ha2).mul continuousAt_const).continuousWithinAt
    · have hx1 : 1 < x := lt_of_lt_of_le hw0 (mem_Ici.mp hx)
      exact (mul_pos (mul_pos (Real.rpow_pos_of_pos (by linarith) _)
        (Real.rpow_pos_of_pos (by linarith) _)) hz).ne'
  have hR_cont : ContinuousOn Rrat (Ici w0) := ContinuousOn.div
    ((((continuous_id.pow 3).sub (continuous_const.mul continuous_id)).sub
      continuous_const).add continuous_const).continuousOn
    ((continuous_id.pow 3).mul
      (((continuous_id.add continuous_const).sub continuous_const).pow 2)).continuousOn
    fun w hw ↦ mul_ne_zero (pow_ne_zero 3 (by dsimp; linarith [mem_Ici.mp hw]))
      (pow_ne_zero 2 (by dsimp; linarith [mem_Ici.mp hw]))
  have hf_cont : ContinuousOn (fun w ↦ Rrat w * (L w) ^ (s - 1)) (Ici w0) :=
    hR_cont.mul ((continuous_iff_continuousAt.mpr fun x ↦
      Real.continuousAt_rpow_const x (s - 1) (Or.inr (by linarith))).comp_continuousOn hL_cont)
  let M : ℝ := max (w0 + 1) (max 2 (2 * |2 * alpha - 1| + 2))
  have hw0_lt_M : w0 < M := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hM_ge2 : 2 ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hM_pole : 2 * |2 * alpha - 1| + 2 ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hint_Ioc : IntegrableOn (fun w ↦ Rrat w * (L w) ^ (s - 1)) (Ioc w0 M) :=
    (hf_cont.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  let CL : ℝ := 2 * |1 - alpha| + 2 * |alpha| + |Real.log z| / Real.log 2 + 1
  have hCL_pos : 0 < CL := by positivity
  let Crat : ℝ := 4 * (6 + 4 * |alpha|)
  obtain ⟨M1, hM1⟩ := Filter.eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop (s - 1) (by norm_num : (0 : ℝ) < 1 / 2)).bound zero_lt_one)
  let M2 : ℝ := max M M1
  have hM_le_M2 : M ≤ M2 := le_max_left _ _
  have hint_Ioc2 : IntegrableOn (fun w ↦ Rrat w * (L w) ^ (s - 1)) (Ioc M M2) :=
    (hf_cont.mono ((Icc_subset_Icc_left hw0_lt_M.le).trans
      Icc_subset_Ici_self)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hint_Ioi2 : IntegrableOn (fun w ↦ Rrat w * (L w) ^ (s - 1)) (Ioi M2) := by
    have hint_rpow : IntegrableOn (fun w : ℝ ↦ (Crat * CL ^ (s - 1)) * w ^ (-(3 : ℝ) / 2))
        (Ioi M2) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 : ℝ) / 2 < -1)
        (by linarith)).const_mul _
    refine hint_rpow.mono' ((hf_cont.mono (Ioi_subset_Ici (le_trans hw0_lt_M.le
      hM_le_M2))).aestronglyMeasurable measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun w hw ↦ ?_)
    have hw_gt_M : M < w := lt_of_le_of_lt hM_le_M2 hw
    have hw2 : 2 < w := lt_of_le_of_lt hM_ge2 hw_gt_M
    have hw_pos : 0 < w := by linarith
    have hwpole : w / 2 ≤ w + 2 * alpha - 1 := by
      linarith [neg_abs_le (2 * alpha - 1), le_trans hM_pole hw_gt_M.le]
    have hnum : |w ^ 3 - 3 * w - 4 * alpha + 2| ≤ (6 + 4 * |alpha|) * w ^ 3 := by
      have hw3 : w ≤ w ^ 3 := by nlinarith [show 1 ≤ w ^ 2 by nlinarith]
      have h1w : 1 ≤ w ^ 3 := by nlinarith
      have htri1 := abs_add_le (w ^ 3 - 3 * w - 4 * alpha) 2
      have htri2 := abs_sub (w ^ 3 - 3 * w) (4 * alpha)
      have htri3 := abs_sub (w ^ 3) (3 * w)
      have ha3 : |4 * alpha| ≤ 4 * |alpha| * w ^ 3 := by
        rw [abs_mul, abs_of_pos (by norm_num)]; nlinarith [abs_nonneg alpha]
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri1
      rw [abs_of_pos (by positivity : 0 < w ^ 3), abs_of_pos (by positivity : 0 < 3 * w)] at htri3
      linarith
    have hR_bd : |Rrat w| ≤ Crat * w ^ (-2 : ℝ) := by
      dsimp [Rrat]
      rw [abs_div, abs_of_pos (mul_pos (by positivity : 0 < w ^ 3) (sq_pos_of_pos (by linarith)))]
      calc |w ^ 3 - 3 * w - 4 * alpha + 2| / (w ^ 3 * (w + 2 * alpha - 1) ^ 2)
          ≤ ((6 + 4 * |alpha|) * w ^ 3) / (w ^ 3 * (w ^ 2 / 4)) :=
            div_le_div₀ (by positivity) hnum (by positivity)
              (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
        _ = Crat * w ^ (-2 : ℝ) := by
            rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hw_pos.le,
              Real.rpow_natCast]
            dsimp [Crat]; field_simp [hw_pos.ne']
    have hLw_le : L w ≤ CL * Real.log w := by
      have hw1 : 0 < w + 1 := by linarith
      have hwm1 : 0 < w - 1 := by linarith
      have hp1 : 0 < (w + 1) ^ (1 - alpha) := Real.rpow_pos_of_pos hw1 _
      have hp2 : 0 < (w - 1) ^ alpha := Real.rpow_pos_of_pos hwm1 _
      have hLw : L w = (1 - alpha) * Real.log (w + 1) + alpha * Real.log (w - 1) + Real.log z := by
        dsimp [L]
        rw [Real.log_mul (mul_pos hp1 hp2).ne' hz.ne', Real.log_mul hp1.ne' hp2.ne',
          Real.log_rpow hw1, Real.log_rpow hwm1]
      have h2log : Real.log (w + 1) ≤ 2 * Real.log w := by
        have hle := Real.log_le_log (by linarith) (by linarith : w + 1 ≤ 2 * w)
        rw [Real.log_mul (by norm_num) hw_pos.ne'] at hle
        linarith [Real.log_le_log (by norm_num) hw2.le]
      have h1 : (1 - alpha) * Real.log (w + 1) ≤ |1 - alpha| * (2 * Real.log w) :=
        (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.log_nonneg (by linarith))).trans
          (mul_le_mul_of_nonneg_left h2log (abs_nonneg _))
      have h2 : alpha * Real.log (w - 1) ≤ |alpha| * (2 * Real.log w) :=
        (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.log_nonneg (by linarith))).trans
          (mul_le_mul_of_nonneg_left ((Real.log_le_log hwm1 (by linarith)).trans h2log)
            (abs_nonneg _))
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have h3 : Real.log z ≤ (|Real.log z| / Real.log 2) * Real.log w := by
        have hone : 1 ≤ Real.log w / Real.log 2 :=
          (one_le_div hlog2).mpr (Real.log_le_log (by norm_num) hw2.le)
        calc Real.log z ≤ |Real.log z| * 1 := by rw [mul_one]; exact le_abs_self _
          _ ≤ |Real.log z| * (Real.log w / Real.log 2) :=
              mul_le_mul_of_nonneg_left hone (abs_nonneg _)
          _ = (|Real.log z| / Real.log 2) * Real.log w := by ring
      have hlog_pos : 0 < Real.log w := Real.log_pos (by linarith)
      rw [hLw]
      have hsum : |1 - alpha| * (2 * Real.log w) + |alpha| * (2 * Real.log w) +
          (|Real.log z| / Real.log 2) * Real.log w ≤ CL * Real.log w := by dsimp [CL]; nlinarith
      linarith
    have hLw_nn : 0 ≤ L w := (hL_pos w (lt_trans hw0_lt_M hw_gt_M)).le
    have hlog_nn : 0 ≤ Real.log w := Real.log_nonneg (by linarith)
    have hLw_p : (L w) ^ (s - 1) ≤ CL ^ (s - 1) * (Real.log w) ^ (s - 1) := by
      rw [← Real.mul_rpow hCL_pos.le hlog_nn]
      exact Real.rpow_le_rpow hLw_nn hLw_le (by linarith)
    have hlog_p : (Real.log w) ^ (s - 1) ≤ w ^ ((1 : ℝ) / 2) := by
      have hb := hM1 w (le_trans (le_max_right M M1) (mem_Ioi.mp hw).le)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog_nn _),
        Real.norm_of_nonneg (Real.rpow_nonneg hw_pos.le _), one_mul] at hb
      exact hb
    have hpow_combine : w ^ ((1 : ℝ) / 2) * w ^ (-2 : ℝ) = w ^ (-(3 : ℝ) / 2) := by
      rw [← Real.rpow_add hw_pos]; congr 1; ring
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hLw_nn _)]
    calc |Rrat w| * (L w) ^ (s - 1)
        ≤ (Crat * w ^ (-2 : ℝ)) * (CL ^ (s - 1) * w ^ ((1 : ℝ) / 2)) :=
          mul_le_mul hR_bd (hLw_p.trans (mul_le_mul_of_nonneg_left hlog_p
            (Real.rpow_nonneg hCL_pos.le _))) (Real.rpow_nonneg hLw_nn _) (by positivity)
      _ = (Crat * CL ^ (s - 1)) * (w ^ ((1 : ℝ) / 2) * w ^ (-2 : ℝ)) := by ring
      _ = (Crat * CL ^ (s - 1)) * w ^ (-(3 : ℝ) / 2) := by rw [hpow_combine]
  rw [← Set.Ioc_union_Ioi_eq_Ioi hw0_lt_M.le, ← Set.Ioc_union_Ioi_eq_Ioi hM_le_M2]
  exact hint_Ioc.union (hint_Ioc2.union hint_Ioi2)

/-- In the hyperbosonic regime ($\alpha < 0$, $1 < D/\sigma \le 3/2$), the third derivative
$g_{\gamma\gamma,\gamma}(\alpha, 1, e^{-\gamma})$ diverges to $-\infty$ as
$\gamma \to \gamma_c(\alpha)^+$ (`BPT.tex:547`). -/
theorem tendsto_metricGGG_hyperbosonic_atBot {D sigma alpha : ℝ} (ha : alpha < 0)
    (hDs : 1 < D / sigma) (hDs_le : D / sigma ≤ 3 / 2) :
    Tendsto (fun γ : ℝ ↦ metricGGG D sigma alpha 1 (Real.exp (-γ)) (wOfPhi alpha γ))
      (𝓝[>] hyperbosonicCriticalGamma alpha) atBot := by
  set s : ℝ := D / sigma
  let γ_c : ℝ := hyperbosonicCriticalGamma alpha
  let w_c : ℝ := 1 - 2 * alpha
  have hwc_gt1 : 1 < w_c := by dsimp [w_c]; linarith
  have hG_pos : 0 < Real.Gamma s := Real.Gamma_pos_of_pos (by linarith)
  have hwc2_pos : 0 < (w_c + 1) ^ 2 - 1 := by dsimp [w_c]; nlinarith
  let c2 : ℝ := 1 / (2 * ((w_c + 1) ^ 2 - 1))
  have hc2_pos : 0 < c2 := div_pos zero_lt_one (mul_pos two_pos hwc2_pos)
  let c1 : ℝ := (3 / 4) * c2
  have hc1_pos : 0 < c1 := mul_pos (by norm_num) hc2_pos
  have hlog_lb : ∀ {w0 w : ℝ}, w_c < w0 → w_c + 2 * (w0 - w_c) ≤ w → w ≤ w_c + 1 →
      c1 * (w - w_c) ^ 2 ≤ phiAlpha alpha w - phiAlpha alpha w0 := by
    intro w0 w hw0 hw2 hww1
    have hww0 : w0 ≤ w := by linarith
    let g : ℝ → ℝ := fun u ↦ phiAlpha alpha u - c2 * (u - w_c) ^ 2
    have hcont : ContinuousOn g (Icc w0 w) := by
      refine ContinuousOn.sub ?_
        (continuousOn_const.mul ((continuous_id.sub continuous_const).pow 2).continuousOn)
      exact ContinuousOn.add
        (continuousOn_const.mul (ContinuousOn.log (continuous_id.add continuous_const).continuousOn
          fun u hu ↦ by dsimp; linarith [hu.1]))
        (continuousOn_const.mul (ContinuousOn.log (continuous_id.sub continuous_const).continuousOn
          fun u hu ↦ by dsimp; linarith [hu.1]))
    have hdiff : DifferentiableOn ℝ g (Ioo w0 w) := fun u hu ↦ by
      have hd1 : HasDerivAt (phiAlpha alpha) (deriv (phiAlpha alpha) u) u :=
        (hasDerivAt_phiAlpha (by rw [wLowerBound_def, ite_eq_right_iff.mpr fun h ↦ (ha.ne h).elim,
          max_eq_right (by linarith)]; linarith [hu.1])).differentiableAt.hasDerivAt
      have hd2 : HasDerivAt (fun x : ℝ ↦ c2 * (x - w_c) ^ 2) (2 * c2 * (u - w_c)) u := by
        have hlin : HasDerivAt (fun x : ℝ ↦ x - w_c) 1 u := (hasDerivAt_id u).sub_const w_c
        simpa [mul_assoc, mul_comm, mul_left_comm] using (hlin.pow 2).const_mul c2
      exact (hd1.sub hd2).differentiableAt.differentiableWithinAt
    have hderiv_nonneg : ∀ u ∈ Ioo w0 w, (0 : ℝ) ≤ deriv g u := by
      intro u hu
      have hw_lb : wLowerBound alpha < u := by
        rw [wLowerBound_def, ite_eq_right_iff.mpr fun h ↦ (ha.ne h).elim,
          max_eq_right (by linarith)]
        linarith [hu.1]
      have hd1 := hasDerivAt_phiAlpha hw_lb
      have hd2 : HasDerivAt (fun x : ℝ ↦ c2 * (x - w_c) ^ 2) (2 * c2 * (u - w_c)) u := by
        have hlin : HasDerivAt (fun x : ℝ ↦ x - w_c) 1 u := (hasDerivAt_id u).sub_const w_c
        simpa [mul_assoc, mul_comm, mul_left_comm] using (hlin.pow 2).const_mul c2
      have hd_eq : deriv g u =
          (if alpha = 0 then (u + 1)⁻¹ else (u + 2 * alpha - 1) / (u ^ 2 - 1)) -
            2 * c2 * (u - w_c) := (hd1.sub hd2).deriv
      rw [hd_eq, ite_eq_right_iff.mpr fun h ↦ (ha.ne h).elim]
      have hnum_eq : u + 2 * alpha - 1 = u - w_c := by dsimp [w_c]; ring
      have hden_pos : 0 < u ^ 2 - 1 := by nlinarith [hu.1]
      have hden_le : u ^ 2 - 1 ≤ (w_c + 1) ^ 2 - 1 := by nlinarith [hu.1, hu.2]
      have hfrac : 2 * c2 ≤ 1 / (u ^ 2 - 1) := by
        have hc2_eq : 2 * c2 = 1 / ((w_c + 1) ^ 2 - 1) := by
          dsimp [c2]; field_simp [hwc2_pos.ne']
        rw [hc2_eq]
        exact one_div_le_one_div_of_le hden_pos hden_le
      have hu_wc : 0 ≤ u - w_c := by linarith [hu.1]
      rw [hnum_eq, div_eq_mul_one_div, mul_comm (2 * c2) (u - w_c), ← mul_sub]
      exact mul_nonneg hu_wc (sub_nonneg.mpr hfrac)
    have hmv := (convex_Icc w0 w).mul_sub_le_image_sub_of_le_deriv hcont
      (by simpa [interior_Icc] using hdiff) (by simpa [interior_Icc] using hderiv_nonneg)
      w0 (left_mem_Icc.mpr hww0) w (right_mem_Icc.mpr hww0) hww0
    have h_diff_sq : (3 / 4 : ℝ) * (w - w_c) ^ 2 ≤ (w - w_c) ^ 2 - (w0 - w_c) ^ 2 := by
      have hsq : 4 * (w0 - w_c) ^ 2 ≤ (w - w_c) ^ 2 := by nlinarith
      linarith
    have hg_le : c2 * ((w - w_c) ^ 2 - (w0 - w_c) ^ 2) ≤ phiAlpha alpha w - phiAlpha alpha w0 := by
      dsimp [g] at hmv
      linarith
    calc c1 * (w - w_c) ^ 2
        = c2 * ((3 / 4 : ℝ) * (w - w_c) ^ 2) := by dsimp [c1]; ring
      _ ≤ c2 * ((w - w_c) ^ 2 - (w0 - w_c) ^ 2) := mul_le_mul_of_nonneg_left h_diff_sq hc2_pos.le
      _ ≤ phiAlpha alpha w - phiAlpha alpha w0 := hg_le
  let P : ℝ → ℝ := fun w ↦ w ^ 3 - 3 * w - 4 * alpha + 2
  have hP_cont : ContinuousOn P (Icc w_c (w_c + 1)) :=
    ((((continuous_id.pow 3).sub (continuous_const.mul continuous_id)).sub
      continuous_const).add continuous_const).continuousOn
  obtain ⟨w_min, hw_min_mem, hw_min⟩ := isCompact_Icc.exists_isMinOn
    ⟨w_c, left_mem_Icc.mpr (by linarith)⟩ hP_cont
  let P_min : ℝ := P w_min
  have hP_min_pos : 0 < P_min := hyperbosonic_poly_pos ha hw_min_mem.1
  let K : ℝ := (P_min / (w_c + 1) ^ 3) * c1 ^ (s - 1)
  have hK_pos : 0 < K := by positivity
  have hw_lim : Tendsto (fun γ : ℝ ↦ wOfPhi alpha γ - w_c) (𝓝[>] γ_c) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have ht := (tendsto_wOfPhi_hyperbosonicCriticalGamma ha).sub_const w_c
      rwa [show 1 - 2 * alpha - w_c = 0 by dsimp [w_c]; ring] at ht
    · refine eventually_mem_nhdsWithin.mono fun γ hγ ↦ ?_
      have hdom := mem_inPhiDomain_of_gt_critical ha (mem_Ioi.mp hγ)
      have hw_gt := wOfPhi_pole_lt ha.ne hdom
      exact mem_Ioi.mpr (by dsimp [w_c]; linarith)
  have hlog_tendsto : Tendsto (fun γ : ℝ ↦ -Real.log (2 * (wOfPhi alpha γ - w_c)))
      (𝓝[>] γ_c) atTop := by
    have h2 : Tendsto (fun t : ℝ ↦ (2 : ℝ) * t) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (eventually_mem_nhdsWithin.mono fun t ht ↦ mem_Ioi.mpr (by linarith [mem_Ioi.mp ht]))
      have hc : ContinuousAt (fun t : ℝ ↦ (2 : ℝ) * t) 0 := continuousAt_const.mul continuousAt_id
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hlog_bot : Tendsto (fun γ : ℝ ↦ Real.log (2 * (wOfPhi alpha γ - w_c)))
        (𝓝[>] γ_c) atBot :=
      Real.tendsto_log_nhdsGT_zero.comp (h2.comp hw_lim)
    exact Filter.tendsto_neg_atBot_atTop.comp hlog_bot
  have hR_tendsto : Tendsto (fun γ : ℝ ↦
      -(1 : ℝ) / Real.Gamma s * (K * (-Real.log (2 * (wOfPhi alpha γ - w_c)))))
      (𝓝[>] γ_c) atBot :=
    (hlog_tendsto.const_mul_atTop hK_pos).const_mul_atTop_of_neg
      (div_neg_of_neg_of_pos (by norm_num) hG_pos)
  refine Filter.tendsto_atBot_mono' (𝓝[>] γ_c) ?_ hR_tendsto
  have hev_lt : ∀ᶠ γ in 𝓝[>] γ_c, wOfPhi alpha γ - w_c < 1 / 4 := by
    have ht := (tendsto_wOfPhi_hyperbosonicCriticalGamma ha).sub_const w_c
    rw [show 1 - 2 * alpha - w_c = 0 by dsimp [w_c]; ring] at ht
    exact ht.eventually (eventually_lt_nhds (by norm_num))
  filter_upwards [eventually_mem_nhdsWithin, hev_lt] with γ hγ_gt ht0_lt
  have hγ : γ_c < γ := mem_Ioi.mp hγ_gt
  have hdom : inPhiDomain alpha γ := mem_inPhiDomain_of_gt_critical ha hγ
  let w0 : ℝ := wOfPhi alpha γ
  let t0 : ℝ := w0 - w_c
  have hw0_pole : 1 - 2 * alpha < w0 := wOfPhi_pole_lt ha.ne hdom
  have hw0_wc : w_c < w0 := hw0_pole
  have ht0_pos : 0 < t0 := by dsimp [t0, w0, w_c]; linarith
  have hphi_w0 : phiAlpha alpha w0 = γ := phiAlpha_wOfPhi hdom
  have hint_full : IntegrableOn (fun w ↦
      ((w ^ 3 - 3 * w - 4 * alpha + 2) / (w ^ 3 * (w + 2 * alpha - 1) ^ 2)) *
        (Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * Real.exp (-γ))) ^ (s - 1))
      (Ioi w0) :=
    integrableOn_metricGGG_integrand ha hDs hγ
  have hsub1 : Ioc (w_c + 2 * t0) (w_c + 1) ⊆ Ioi w0 := fun w hw ↦
    mem_Ioi.mpr (by dsimp [t0] at hw; linarith [hw.1])
  have hint_sub : IntegrableOn (fun w ↦
      ((w ^ 3 - 3 * w - 4 * alpha + 2) / (w ^ 3 * (w + 2 * alpha - 1) ^ 2)) *
        (Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * Real.exp (-γ))) ^ (s - 1))
      (Ioc (w_c + 2 * t0) (w_c + 1)) :=
    hint_full.mono_set hsub1
  have hlog_eq : ∀ w : ℝ, 1 < w →
      Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * Real.exp (-γ)) =
        phiAlpha alpha w - phiAlpha alpha w0 := fun w hw ↦ by
    have h1 : 0 < w + 1 := by linarith
    have h2 : 0 < w - 1 := by linarith
    have hp1 : 0 < (w + 1) ^ (1 - alpha) := Real.rpow_pos_of_pos h1 _
    have hp2 : 0 < (w - 1) ^ alpha := Real.rpow_pos_of_pos h2 _
    rw [Real.log_mul (mul_pos hp1 hp2).ne' (Real.exp_pos _).ne',
      Real.log_mul hp1.ne' hp2.ne', Real.log_rpow h1, Real.log_rpow h2, Real.log_exp,
      phiAlpha_def, hphi_w0]
    ring
  have hint_nonneg : 0 ≤ᵐ[volume.restrict (Ioi w0)] fun w ↦
      ((w ^ 3 - 3 * w - 4 * alpha + 2) / (w ^ 3 * (w + 2 * alpha - 1) ^ 2)) *
        (Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * Real.exp (-γ))) ^ (s - 1) := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun w hw ↦ ?_
    have hw_gt : w0 < w := mem_Ioi.mp hw
    have hw_wc : w_c < w := lt_trans hw0_wc hw_gt
    have hw1 : 1 < w := lt_trans hwc_gt1 hw_wc
    have hP_pos : 0 < w ^ 3 - 3 * w - 4 * alpha + 2 := hyperbosonic_poly_pos ha hw_wc.le
    have hL_nn : 0 ≤ Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * Real.exp (-γ)) := by
      rw [hlog_eq w hw1]
      exact sub_nonneg.mpr ((phiAlpha_strictMonoOn (by linarith)).monotoneOn
        (by rw [wLowerBound_def, ite_eq_right_iff.mpr fun h ↦ (ha.ne h).elim,
          max_eq_right (by linarith)]; exact mem_Ioi.mpr hw0_wc)
        (by rw [wLowerBound_def, ite_eq_right_iff.mpr fun h ↦ (ha.ne h).elim,
          max_eq_right (by linarith)]; exact mem_Ioi.mpr hw_wc)
        hw_gt.le)
    exact mul_nonneg (div_nonneg hP_pos.le (mul_nonneg (by positivity) (sq_nonneg _)))
      (Real.rpow_nonneg hL_nn _)
  have hmono_set : (∫ w in Ioc (w_c + 2 * t0) (w_c + 1),
      ((w ^ 3 - 3 * w - 4 * alpha + 2) / (w ^ 3 * (w + 2 * alpha - 1) ^ 2)) *
        (Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * Real.exp (-γ))) ^ (s - 1)) ≤
      ∫ w in Ioi w0,
        ((w ^ 3 - 3 * w - 4 * alpha + 2) / (w ^ 3 * (w + 2 * alpha - 1) ^ 2)) *
          (Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * Real.exp (-γ))) ^ (s - 1) :=
    setIntegral_mono_set hint_full hint_nonneg (ae_of_all _ hsub1)
  have hint_inv : IntegrableOn (fun w : ℝ ↦ K * (w - w_c) ^ (-1 : ℝ))
      (Ioc (w_c + 2 * t0) (w_c + 1)) := by
    have hcont : ContinuousOn (fun w : ℝ ↦ K * (w - w_c)⁻¹)
        (Icc (w_c + 2 * t0) (w_c + 1)) :=
      continuousOn_const.mul
        (continuousOn_inv₀.comp (continuous_id.sub continuous_const).continuousOn
          fun w hw ↦ ne_of_gt (by linarith [hw.1]))
    exact (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
      (fun w _ ↦ by rw [Real.rpow_neg_one]) measurableSet_Ioc
  have hpt_lb : ∀ w ∈ Ioc (w_c + 2 * t0) (w_c + 1),
      K * (w - w_c) ^ (-1 : ℝ) ≤
        ((w ^ 3 - 3 * w - 4 * alpha + 2) / (w ^ 3 * (w + 2 * alpha - 1) ^ 2)) *
          (Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * Real.exp (-γ))) ^ (s - 1) := by
    intro w hw
    have hw_gt : w_c + 2 * t0 < w := hw.1
    have hw_le : w ≤ w_c + 1 := hw.2
    have hwt_pos : 0 < w - w_c := by linarith
    have hwt_le1 : w - w_c ≤ 1 := by linarith
    have hw1 : 1 < w := by linarith
    have hP_ge : P_min ≤ w ^ 3 - 3 * w - 4 * alpha + 2 :=
      hw_min ⟨by linarith, hw_le⟩
    have hw3_le : w ^ 3 ≤ (w_c + 1) ^ 3 := pow_le_pow_left₀ (by linarith) hw_le 3
    have hpole_eq : w + 2 * alpha - 1 = w - w_c := by dsimp [w_c]; ring
    have hrat_lb : (P_min / (w_c + 1) ^ 3) * (w - w_c) ^ (-2 : ℝ) ≤
        (w ^ 3 - 3 * w - 4 * alpha + 2) / (w ^ 3 * (w + 2 * alpha - 1) ^ 2) := by
      rw [hpole_eq, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hwt_pos.le,
        Real.rpow_natCast, ← div_eq_mul_inv, div_div]
      exact div_le_div₀ (hyperbosonic_poly_pos ha (by linarith)).le hP_ge
        (mul_pos (pow_pos (by linarith) 3) (sq_pos_of_pos hwt_pos))
        (mul_le_mul_of_nonneg_right hw3_le (sq_nonneg _))
    have hL_lb : c1 * (w - w_c) ^ 2 ≤
        Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * Real.exp (-γ)) := by
      rw [hlog_eq w hw1]
      exact hlog_lb hw0_wc hw_gt.le hw_le
    have hL_rpow_lb : c1 ^ (s - 1) * (w - w_c) ^ (2 * (s - 1)) ≤
        (Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * Real.exp (-γ))) ^ (s - 1) := by
      have h1 : (c1 * (w - w_c) ^ 2) ^ (s - 1) ≤
          (Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * Real.exp (-γ))) ^ (s - 1) :=
        Real.rpow_le_rpow (mul_nonneg hc1_pos.le (sq_nonneg _)) hL_lb (by linarith)
      rw [Real.mul_rpow hc1_pos.le (sq_nonneg _),
        show (w - w_c) ^ 2 = (w - w_c) ^ ((2 : ℕ) : ℝ) by norm_num,
        ← Real.rpow_mul hwt_pos.le] at h1
      simpa [mul_comm (2 : ℝ) (s - 1)] using h1
    have hpow_comb : (w - w_c) ^ (-2 : ℝ) * (w - w_c) ^ (2 * (s - 1)) =
        (w - w_c) ^ (2 * s - 4) := by
      rw [← Real.rpow_add hwt_pos]; congr 1; ring
    have hpow_ge : (w - w_c) ^ (-1 : ℝ) ≤ (w - w_c) ^ (2 * s - 4) :=
      Real.rpow_le_rpow_of_exponent_ge hwt_pos hwt_le1 (by linarith)
    have hpoly_nn : 0 ≤ w ^ 3 - 3 * w - 4 * alpha + 2 :=
      (hyperbosonic_poly_pos ha (by linarith)).le
    have hrat_nn : 0 ≤ (w ^ 3 - 3 * w - 4 * alpha + 2) / (w ^ 3 * (w + 2 * alpha - 1) ^ 2) :=
      div_nonneg hpoly_nn (by positivity)
    have hs1 : K * (w - w_c) ^ (-1 : ℝ) ≤ K * (w - w_c) ^ (2 * s - 4) :=
      mul_le_mul_of_nonneg_left hpow_ge hK_pos.le
    have hs2 : K * (w - w_c) ^ (2 * s - 4) =
        ((P_min / (w_c + 1) ^ 3) * (w - w_c) ^ (-2 : ℝ)) *
          (c1 ^ (s - 1) * (w - w_c) ^ (2 * (s - 1))) := by
      dsimp [K]; rw [← hpow_comb]; ring
    have hs3 := mul_le_mul_of_nonneg_right hrat_lb
      (mul_nonneg (Real.rpow_nonneg hc1_pos.le _) (Real.rpow_nonneg hwt_pos.le _) :
        0 ≤ c1 ^ (s - 1) * (w - w_c) ^ (2 * (s - 1)))
    have hs4 := mul_le_mul_of_nonneg_left hL_rpow_lb hrat_nn
    exact (hs1.trans_eq hs2).trans (hs3.trans hs4)
  have hmono_on := setIntegral_mono_on hint_inv hint_sub measurableSet_Ioc hpt_lb
  have hint_eval : ∫ w in Ioc (w_c + 2 * t0) (w_c + 1), K * (w - w_c) ^ (-1 : ℝ) =
      K * (-Real.log (2 * t0)) := by
    have hle : w_c + 2 * t0 ≤ w_c + 1 := by linarith
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hle]
    have hcongr : ∫ w in (w_c + 2 * t0)..(w_c + 1), (w - w_c) ^ (-1 : ℝ) =
        ∫ w in (w_c + 2 * t0)..(w_c + 1), (w - w_c)⁻¹ :=
      intervalIntegral.integral_congr fun w _ ↦ Real.rpow_neg_one _
    rw [hcongr, intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u⁻¹) w_c,
      add_sub_cancel_left, add_sub_cancel_left, integral_inv_of_pos (by linarith) zero_lt_one,
      one_div, Real.log_inv]
  have hI_lb : K * (-Real.log (2 * t0)) ≤
      ∫ w in Ioi w0,
        ((w ^ 3 - 3 * w - 4 * alpha + 2) / (w ^ 3 * (w + 2 * alpha - 1) ^ 2)) *
          (Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * Real.exp (-γ))) ^ (s - 1) := by
    linarith [hmono_on, hmono_set, hint_eval]
  rw [metricGGG_def, Real.one_rpow, mul_one]
  change -(1 : ℝ) / Real.Gamma s *
      (∫ w in Ioi w0,
        ((w ^ 3 - 3 * w - 4 * alpha + 2) / (w ^ 3 * (w + 2 * alpha - 1) ^ 2)) *
          (Real.log ((w + 1) ^ (1 - alpha) * (w - 1) ^ alpha * Real.exp (-γ))) ^ (s - 1)) ≤
    -(1 : ℝ) / Real.Gamma s * (K * (-Real.log (2 * t0)))
  have hpref_nonpos : -(1 : ℝ) / Real.Gamma s ≤ 0 :=
    (div_neg_of_neg_of_pos (by norm_num) hG_pos).le
  exact mul_le_mul_of_nonpos_left hI_lb hpref_nonpos

/-- In the hyperbosonic regime ($\alpha < 0$, $1 < D/\sigma \le 3/2$, $\beta > 0$), the
thermodynamic scalar curvature diverges to $+\infty$ as $\gamma \to \gamma_c(\alpha)^+$
(`BPT.tex:547`). -/
theorem hyperbosonic_curvature_tendsto_atTop_gamma {D sigma alpha beta : ℝ} (ha : alpha < 0)
    (hDs : 1 < D / sigma) (hDs_le : D / sigma ≤ 3 / 2) (hbeta : 0 < beta) :
    Tendsto (fun γ : ℝ ↦
        alphaThermodynamicCurvature D sigma alpha beta (Real.exp (-γ)) (wOfPhi alpha γ))
      (𝓝[>] hyperbosonicCriticalGamma alpha) atTop := by
  set s : ℝ := D / sigma
  let γ_c : ℝ := hyperbosonicCriticalGamma alpha
  have hs_pos : 0 < s := by linarith
  have hG_pos : 0 < Real.Gamma s := Real.Gamma_pos_of_pos hs_pos
  have hG_ne : Real.Gamma s ≠ 0 := hG_pos.ne'
  obtain ⟨hMs, hMsm1, hMsm2, hdet2⟩ := hyperbosonicCritical_det2_pos ha hDs
  let M2 : ℝ := hyperbosonicCriticalMoment alpha s
  let M1 : ℝ := hyperbosonicCriticalMoment alpha (s - 1)
  let M0 : ℝ := hyperbosonicCriticalMoment alpha (s - 2)
  have ht_M2 : Tendsto (momentIntegral alpha s) (𝓝[>] γ_c) (𝓝 M2) :=
    tendsto_momentIntegral_hyperbosonicCriticalGamma ha (by linarith)
  have ht_M1 : Tendsto (momentIntegral alpha (s - 1)) (𝓝[>] γ_c) (𝓝 M1) :=
    tendsto_momentIntegral_hyperbosonicCriticalGamma ha (by linarith)
  have ht_M0 : Tendsto (momentIntegral alpha (s - 2)) (𝓝[>] γ_c) (𝓝 M0) :=
    tendsto_momentIntegral_hyperbosonicCriticalGamma ha (by linarith)
  let g11 : ℝ → ℝ := fun γ ↦ (s + 1) / Real.Gamma s * momentIntegral alpha s γ
  let g12 : ℝ → ℝ := fun γ ↦ s / Real.Gamma s * momentIntegral alpha (s - 1) γ
  let g22 : ℝ → ℝ := fun γ ↦ (Real.Gamma s)⁻¹ * ((s - 1) * momentIntegral alpha (s - 2) γ)
  let g111 : ℝ → ℝ := fun γ ↦ -(s + 1) * (s + 2) / Real.Gamma s * momentIntegral alpha s γ
  let g112 : ℝ → ℝ := fun γ ↦ -s * (s + 1) / Real.Gamma s * momentIntegral alpha (s - 1) γ
  let g122 : ℝ → ℝ := fun γ ↦ -s / Real.Gamma s * ((s - 1) * momentIntegral alpha (s - 2) γ)
  let g222 : ℝ → ℝ := fun γ ↦ metricGGG D sigma alpha 1 (Real.exp (-γ)) (wOfPhi alpha γ)
  let L11 : ℝ := (s + 1) / Real.Gamma s * M2
  let L12 : ℝ := s / Real.Gamma s * M1
  let L22 : ℝ := (Real.Gamma s)⁻¹ * ((s - 1) * M0)
  let L111 : ℝ := -(s + 1) * (s + 2) / Real.Gamma s * M2
  let L112 : ℝ := -s * (s + 1) / Real.Gamma s * M1
  let L122 : ℝ := -s / Real.Gamma s * ((s - 1) * M0)
  have ht_11 : Tendsto g11 (𝓝[>] γ_c) (𝓝 L11) := ht_M2.const_mul _
  have ht_12 : Tendsto g12 (𝓝[>] γ_c) (𝓝 L12) := ht_M1.const_mul _
  have ht_22 : Tendsto g22 (𝓝[>] γ_c) (𝓝 L22) := (ht_M0.const_mul (s - 1)).const_mul _
  have ht_111 : Tendsto g111 (𝓝[>] γ_c) (𝓝 L111) := ht_M2.const_mul _
  have ht_112 : Tendsto g112 (𝓝[>] γ_c) (𝓝 L112) := ht_M1.const_mul _
  have ht_122 : Tendsto g122 (𝓝[>] γ_c) (𝓝 L122) := (ht_M0.const_mul (s - 1)).const_mul _
  let det2 : ℝ → ℝ := fun γ ↦ g11 γ * g22 γ - g12 γ ^ 2
  let Ldet2 : ℝ := L11 * L22 - L12 ^ 2
  have hLdet2_pos : 0 < Ldet2 := by
    have heq : Ldet2 =
        ((s + 1) * M2 * ((s - 1) * M0) - s ^ 2 * M1 ^ 2) / Real.Gamma s ^ 2 := by
      dsimp [Ldet2, L11, L22, L12]; ring
    rw [heq]; positivity
  have ht_det2 : Tendsto det2 (𝓝[>] γ_c) (𝓝 Ldet2) :=
    (ht_11.mul ht_22).sub (ht_12.pow 2)
  let Lcof : ℝ := L11 * L112 - L12 * L111
  have hLcof_pos : 0 < Lcof := by
    have heq : Lcof = s * (s + 1) * M2 * M1 / Real.Gamma s ^ 2 := by
      dsimp [Lcof, L11, L112, L12, L111]
      ring
    rw [heq]
    positivity
  let coefGGG : ℝ → ℝ := fun γ ↦ -(g11 γ * g112 γ - g12 γ * g111 γ) / (2 * det2 γ ^ 2)
  have ht_coefGGG : Tendsto coefGGG (𝓝[>] γ_c) (𝓝 (-Lcof / (2 * Ldet2 ^ 2))) := by
    have hnum : Tendsto (fun γ ↦ -(g11 γ * g112 γ - g12 γ * g111 γ)) (𝓝[>] γ_c) (𝓝 (-Lcof)) :=
      ((ht_11.mul ht_112).sub (ht_12.mul ht_111)).neg
    have hden : Tendsto (fun γ ↦ 2 * det2 γ ^ 2) (𝓝[>] γ_c) (𝓝 (2 * Ldet2 ^ 2)) :=
      (ht_det2.pow 2).const_mul 2
    exact hnum.div hden (by positivity)
  let rem : ℝ → ℝ := fun γ ↦
    -((g11 γ * (-g122 γ * g122 γ) - g12 γ * (-g122 γ * g112 γ) +
        g22 γ * (g111 γ * g122 γ - g112 γ * g112 γ))) / (2 * det2 γ ^ 2)
  let Lrem : ℝ :=
    -((L11 * (-L122 * L122) - L12 * (-L122 * L112) +
        L22 * (L111 * L122 - L112 * L112))) / (2 * Ldet2 ^ 2)
  have ht_rem : Tendsto rem (𝓝[>] γ_c) (𝓝 Lrem) := by
    have hnum : Tendsto (fun γ ↦
        -((g11 γ * (-g122 γ * g122 γ) - g12 γ * (-g122 γ * g112 γ) +
            g22 γ * (g111 γ * g122 γ - g112 γ * g112 γ))))
        (𝓝[>] γ_c)
        (𝓝 (-((L11 * (-L122 * L122) - L12 * (-L122 * L112) +
            L22 * (L111 * L122 - L112 * L112))))) :=
      (((ht_11.mul (ht_122.neg.mul ht_122)).sub
        (ht_12.mul (ht_122.neg.mul ht_112))).add
        (ht_22.mul ((ht_111.mul ht_122).sub (ht_112.mul ht_112)))).neg
    have hden : Tendsto (fun γ ↦ 2 * det2 γ ^ 2) (𝓝[>] γ_c) (𝓝 (2 * Ldet2 ^ 2)) :=
      (ht_det2.pow 2).const_mul 2
    exact hnum.div hden (by positivity)
  have ht_ggg_term : Tendsto (fun γ ↦ g222 γ * coefGGG γ) (𝓝[>] γ_c) atTop :=
    (tendsto_metricGGG_hyperbosonic_atBot (D := D) (sigma := sigma) ha hDs hDs_le).atBot_mul_neg
      (div_neg_of_neg_of_pos (neg_lt_zero.mpr hLcof_pos)
        (mul_pos two_pos (sq_pos_of_pos hLdet2_pos)))
      ht_coefGGG
  have ht_R1 : Tendsto (fun γ ↦
      alphaThermodynamicCurvature D sigma alpha 1 (Real.exp (-γ)) (wOfPhi alpha γ))
      (𝓝[>] γ_c) atTop := by
    have hev : (fun γ ↦
        alphaThermodynamicCurvature D sigma alpha 1 (Real.exp (-γ)) (wOfPhi alpha γ)) =ᶠ[
        𝓝[>] γ_c] fun γ ↦ g222 γ * coefGGG γ + rem γ := by
      filter_upwards [eventually_mem_nhdsWithin] with γ hγ_gt
      have hdom : inPhiDomain alpha γ := mem_inPhiDomain_of_gt_critical ha (mem_Ioi.mp hγ_gt)
      have hJ :
          negDerivMomentIntegral alpha (s - 1) γ =
            (s - 1) * momentIntegral alpha (s - 2) γ := by
        simpa only [show s - 1 - 1 = s - 2 by ring] using
          negDerivMomentIntegral_eq_mul_momentIntegral (by linarith : 0 < s - 1) hdom
      rw [alphaThermodynamicCurvature_def, RiemannianGeometry.janyszekMrugalaFormula_def,
        metricBB_eq_momentIntegral hdom, metricBG_eq_momentIntegral hdom,
        metricGG_eq_negDerivMomentIntegral hdom, metricBBB_eq_momentIntegral hdom,
        metricBBG_eq_momentIntegral hdom, metricBGG_eq_negDerivMomentIntegral hdom]
      simp only [Real.one_rpow, mul_one]
      rw [show (D / sigma) = s from rfl, hJ]
      dsimp only [g11, g12, g22, g111, g112, g122, g222, det2, coefGGG, rem]
      ring
    exact (ht_ggg_term.atTop_add ht_rem).congr' (hev.mono fun γ h ↦ h.symm)
  have ht_Rbeta : Tendsto (fun γ ↦
      beta ^ s * alphaThermodynamicCurvature D sigma alpha 1 (Real.exp (-γ)) (wOfPhi alpha γ))
      (𝓝[>] γ_c) atTop :=
    ht_R1.const_mul_atTop (Real.rpow_pos_of_pos hbeta s)
  exact ht_Rbeta.congr (fun γ ↦ (alphaThermodynamicCurvature_beta_scaling hbeta).symm)

/-- In the hyperbosonic regime ($\alpha < 0$, $1 < D/\sigma \le 3/2$, $\beta > 0$), the
thermodynamic scalar curvature diverges to $+\infty$ as the fugacity approaches the critical
value from below: $z \to z_c(\alpha)^-$ (`BPT.tex:547`). -/
theorem hyperbosonic_curvature_tendsto_atTop_z {D sigma alpha beta : ℝ} (ha : alpha < 0)
    (hDs : 1 < D / sigma) (hDs_le : D / sigma ≤ 3 / 2) (hbeta : 0 < beta) :
    let z_c : ℝ := (2 - 2 * alpha) ^ (alpha - 1) * (-2 * alpha) ^ (-alpha)
    Tendsto (fun z : ℝ ↦
        alphaThermodynamicCurvature D sigma alpha beta z (wOfPhi alpha (-Real.log z)))
      (𝓝[<] z_c) atTop := by
  intro z_c
  have hz_pos : 0 < z_c :=
    mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos (by linarith) _)
  have hlog_zc : -Real.log z_c = hyperbosonicCriticalGamma alpha := by
    rw [hyperbosonicCriticalGamma_def]
  have hneg_log : Tendsto (fun z : ℝ ↦ -Real.log z) (𝓝[<] z_c)
      (𝓝[>] hyperbosonicCriticalGamma alpha) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · rw [← hlog_zc]
      exact (Real.continuousAt_log hz_pos.ne').neg.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [eventually_mem_nhdsWithin,
        nhdsWithin_le_nhds (eventually_gt_nhds hz_pos)] with z hz_lt hz_pos'
      rw [mem_Ioi, ← hlog_zc, neg_lt_neg_iff]
      exact Real.log_lt_log hz_pos' (mem_Iio.mp hz_lt)
  have hcomp := (hyperbosonic_curvature_tendsto_atTop_gamma (D := D) (sigma := sigma)
    ha hDs hDs_le hbeta).comp hneg_log
  refine hcomp.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (eventually_gt_nhds hz_pos)] with z hz_pos'
  dsimp [Function.comp_def]
  rw [neg_neg, Real.exp_log hz_pos']

end Papers.arxiv_2511_02546
