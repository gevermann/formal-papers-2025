module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Cypres Verbeeck and Nikolaos Sfakianakis,
"Beyond Classical Diffusion: Fractional Derivatives in Transport and Stochastic Systems",
arXiv:2503.13096 (v1), https://arxiv.org/abs/2503.13096. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv-2503.13096/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Papers.arxiv_2503_13096.AnomalousLimit
public import Papers.arxiv_2503_13096.RenewalAndGreen

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Space-Time Weak Convergence Erratum and Sharp Lévy-Continuity Repairs

Formalizes Section 2.4.2 (`\label{LF}`, `\label{char}`, `ex_article.tex`, lines 686–700) of
Cypres Verbeeck and Nikolaos Sfakianakis, *"Beyond Classical Diffusion: Fractional Derivatives in
Transport and Stochastic Systems"* (`arXiv:2503.13096v1`), under standard Lean axioms:

1. **Infinite-mass counterexample**: `undampedSpaceTimeMeasure`,
   `lintegral_undamped_spaceTime_eq_top`, `not_isProbabilityMeasure_undamped_spaceTime`, and
   `not_isProbabilityMeasure_undamped_spaceFracGreenPDF`.
2. **Exponentially damped space-time Lévy-continuity repair**: `dampedSpaceTimeDensity`,
   `dampedSpaceTimeMeasure`, `isProbabilityMeasure_dampedSpaceTimeMeasure`,
   `dampedSpaceTimeProbMeasure`, `charFun_dampedSpaceTimeMeasure`, and
   `tendsto_dampedSpaceTimeProbMeasure`.
3. **Fixed-time spatial Lévy-continuity convergence**: `fourierLaplace_spaceFracGreenPDF`,
   `rescaledJumpMeasure`, `isProbabilityMeasure_rescaledJumpMeasure`, `ctrwPoissonProbMeasure`,
   `tendsto_rescaled_poissonCTRW_spaceFracGreen`, and `tendsto_pareto_poissonCTRW_spaceFracGreen`.

## Source correspondence

* `\label{LF}`, `\label{char}` (`ex_article.tex`, lines 686–700): all declarations above.

## Formalization notes

* Lines 691–699 (`\label{char}`) treat a spatially normalized evolution $p(x, t)$
  ($\int_{\mathbb{R}} p(x, t)\,\mathrm{d}x = 1$ for $t > 0$) as a probability density on
  $\mathbb{R} \times (0, \infty)$ to invoke Lévy's Continuity Theorem at $s = -\mathrm{i}\xi_1$.
  Its total mass is $\infty$ (`not_isProbabilityMeasure_undamped_spaceTime`); weak convergence
  holds under exponential damping $\lambda \mathrm{e}^{-\lambda t} p(x, t)$ on $\mathbb{R}^2$
  (`tendsto_dampedSpaceTimeProbMeasure`) or at fixed time $t \ge 0$ on $\mathbb{R}$
  (`tendsto_rescaled_poissonCTRW_spaceFracGreen`).
-/

public section

noncomputable section

namespace Papers.arxiv_2503_13096

open Complex Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace NNReal Nat Real Topology

section SpaceTimeWeakConvergence

/-- Undamped joint space-time measure $p(x, t)\,\mathrm{d}x\,\mathrm{d}t$ on
$\mathbb{R} \times (0, \infty)$. -/
def undampedSpaceTimeMeasure (p : ℝ → ℝ → ℝ) : Measure (ℝ × ℝ) :=
  (volume.prod (volume.restrict (Ioi 0))).withDensity fun q ↦ ENNReal.ofReal (p q.1 q.2)

lemma undampedSpaceTimeMeasure_def (p : ℝ → ℝ → ℝ) :
    undampedSpaceTimeMeasure p =
      (volume.prod (volume.restrict (Ioi 0))).withDensity fun q ↦ ENNReal.ofReal (p q.1 q.2) := by
  rfl

/-- Total mass of `undampedSpaceTimeMeasure p` equals $\top$ whenever $p(\cdot, t)$ is a
nonnegative spatial probability density for every $t > 0$. -/
theorem lintegral_undamped_spaceTime_eq_top {p : ℝ → ℝ → ℝ}
    (hp_meas : AEMeasurable (Function.uncurry p) (volume.prod (volume.restrict (Ioi 0))))
    (hp_nn : ∀ t > 0, ∀ x : ℝ, 0 ≤ p x t) (hp_norm : ∀ t > 0, ∫ x : ℝ, p x t = 1) :
    undampedSpaceTimeMeasure p univ = ⊤ := by
  rw [undampedSpaceTimeMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_prod_symm (fun q : ℝ × ℝ ↦ ENNReal.ofReal (p q.1 q.2)) hp_meas.ennreal_ofReal]
  have hslice : ∀ t ∈ Ioi (0 : ℝ), (∫⁻ x : ℝ, ENNReal.ofReal (p x t)) = 1 := fun t (ht : 0 < t) ↦ by
    have hint : Integrable (fun x ↦ p x t) volume := by
      by_contra hni; exact one_ne_zero ((hp_norm t ht).symm.trans (integral_undef hni))
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ (hp_nn t ht)), hp_norm t ht,
      ENNReal.ofReal_one]
  rw [setLIntegral_congr_fun measurableSet_Ioi hslice, lintegral_const, Measure.restrict_apply_univ,
    Real.volume_Ioi, one_mul]

/-- No spatially normalized evolution $p(x, t)$ ($\int_{\mathbb{R}} p(x, t)\,\mathrm{d}x = 1$ for
$t > 0$) defines an undamped probability measure on $\mathbb{R} \times (0, \infty)$. -/
theorem not_isProbabilityMeasure_undamped_spaceTime {p : ℝ → ℝ → ℝ}
    (hp_meas : AEMeasurable (Function.uncurry p) (volume.prod (volume.restrict (Ioi 0))))
    (hp_nn : ∀ t > 0, ∀ x : ℝ, 0 ≤ p x t) (hp_norm : ∀ t > 0, ∫ x : ℝ, p x t = 1) :
    ¬ IsProbabilityMeasure (undampedSpaceTimeMeasure p) := fun hprob ↦
  ENNReal.one_ne_top (hprob.measure_univ.symm.trans
    (lintegral_undamped_spaceTime_eq_top hp_meas hp_nn hp_norm))

/-- Spatial normalization $\int_{\mathbb{R}} G_{\alpha, 1}^0(x, t)\,\mathrm{d}x = 1$ of
`spaceFracGreenPDF` for $\alpha \in (0, 2]$ and $t > 0$. -/
theorem integral_spaceFracGreenPDF {α t : ℝ} (hα : α ∈ Ioc 0 2) (ht : 0 < t) :
    (∫ x : ℝ, spaceFracGreenPDF α x t) = 1 := by
  have h0 := angularFourier_spaceFracGreenPDF hα ht 0
  rw [angularFourier_def] at h0
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul, abs_zero,
    Real.zero_rpow hα.1.ne', integral_complex_ofReal] at h0
  exact Complex.ofReal_injective h0

/-- Concrete erratum counterexample: the undamped space-fractional Green density
`spaceFracGreenPDF α` ($\alpha \in (0, 2]$) is not a space-time probability measure. -/
theorem not_isProbabilityMeasure_undamped_spaceFracGreenPDF {α : ℝ} (hα : α ∈ Ioc 0 2) :
    ¬ IsProbabilityMeasure (undampedSpaceTimeMeasure (spaceFracGreenPDF α)) := by
  let g : ℝ × ℝ → ℝ := fun q ↦
    if 0 < q.2 then q.2 ^ (-(1 / α)) * symmetricLevyPDF α (q.1 / q.2 ^ (1 / α)) else 0
  have hg_meas : Measurable g := by
    have hc : Measurable (fun q : ℝ × ℝ ↦
        q.2 ^ (-(1 / α)) * symmetricLevyPDF α (q.1 / q.2 ^ (1 / α))) := by
      simp_rw [symmetricLevyPDF_def]
      exact (measurable_snd.pow_const _).mul ((TauCeti.Probability.continuous_stablePDFReal α 0 1
        0).measurable.comp (measurable_fst.div (measurable_snd.pow_const _)))
    exact Measurable.ite (measurableSet_lt measurable_const measurable_snd) hc measurable_const
  have hae : Function.uncurry (spaceFracGreenPDF α) =ᵐ[volume.prod (volume.restrict (Ioi 0))]
      g := by
    have hpos : ∀ᵐ q : ℝ × ℝ ∂volume.prod (volume.restrict (Ioi 0)), 0 < q.2 := by
      rw [ae_iff, show {q : ℝ × ℝ | ¬ 0 < q.2} = univ ×ˢ (Ioi (0 : ℝ))ᶜ by ext q; simp,
        Measure.prod_prod, Measure.restrict_apply measurableSet_Ioi.compl, compl_inter_self,
        measure_empty, mul_zero]
    filter_upwards [hpos] with q hq
    dsimp only [Function.uncurry, g]; rw [ite_eq_left hq, spaceFracGreenPDF_eq_scaling hα hq]
  exact not_isProbabilityMeasure_undamped_spaceTime (hg_meas.aemeasurable.congr hae.symm)
    (fun _ _ _ ↦ by
      rw [spaceFracGreenPDF_def]; exact TauCeti.Probability.stablePDFReal_nonneg _ _ _ _ _)
    (fun _ ht ↦ integral_spaceFracGreenPDF hα ht)

/-- Exponentially damped joint space-time density $\lambda \mathrm{e}^{-\lambda t} p(x, t)
\mathbf{1}_{t > 0}$ on `EuclideanSpace ℝ (Fin 2)`. -/
def dampedSpaceTimeDensity (lam : ℝ) (p : ℝ → ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if 0 < q 1 then lam * Real.exp (-lam * q 1) * p (q 0) (q 1) else 0

lemma dampedSpaceTimeDensity_def (lam : ℝ) (p : ℝ → ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    dampedSpaceTimeDensity lam p q =
      if 0 < q 1 then lam * Real.exp (-lam * q 1) * p (q 0) (q 1) else 0 := by rfl

/-- Exponentially damped space-time measure on `EuclideanSpace ℝ (Fin 2)`. -/
def dampedSpaceTimeMeasure (lam : ℝ) (p : ℝ → ℝ → ℝ) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  volume.withDensity fun q ↦ ENNReal.ofReal (dampedSpaceTimeDensity lam p q)

lemma dampedSpaceTimeMeasure_def (lam : ℝ) (p : ℝ → ℝ → ℝ) :
    dampedSpaceTimeMeasure lam p =
      volume.withDensity fun q ↦ ENNReal.ofReal (dampedSpaceTimeDensity lam p q) := by rfl

private def euclidTwoEquiv : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma measurePreserving_euclidTwoEquiv :
    MeasurePreserving euclidTwoEquiv volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

private lemma dampedSpaceTimeProd_props {lam : ℝ} (hlam : 0 < lam) {p : ℝ → ℝ → ℝ}
    (hp_meas : Measurable (Function.uncurry p)) (hp_nn : ∀ t > 0, ∀ x : ℝ, 0 ≤ p x t)
    (hp_norm : ∀ t > 0, ∫ x : ℝ, p x t = 1) :
    Measurable (fun z : ℝ × ℝ ↦ if 0 < z.2 then lam * Real.exp (-lam * z.2) * p z.1 z.2 else 0) ∧
      (∫⁻ z : ℝ × ℝ, ENNReal.ofReal
        (if 0 < z.2 then lam * Real.exp (-lam * z.2) * p z.1 z.2 else 0)) = 1 := by
  have hm : Measurable (fun z : ℝ × ℝ ↦
      if 0 < z.2 then lam * Real.exp (-lam * z.2) * p z.1 z.2 else 0) :=
    Measurable.ite (measurableSet_lt measurable_const measurable_snd)
      (((Real.continuous_exp.comp (continuous_const.mul continuous_snd)).measurable.const_mul
        lam).mul hp_meas) measurable_const
  refine ⟨hm, ?_⟩
  rw [Measure.volume_eq_prod, lintegral_prod_symm _ hm.ennreal_ofReal.aemeasurable]
  have hslice : ∀ t : ℝ, (∫⁻ x : ℝ, ENNReal.ofReal
      (if 0 < t then lam * Real.exp (-lam * t) * p x t else 0)) =
      Set.indicator (Ioi (0 : ℝ)) (fun t ↦ ENNReal.ofReal (lam * Real.exp (-lam * t))) t :=
    fun t ↦ by
      by_cases ht : t ∈ Ioi (0 : ℝ)
      · have hint : Integrable (fun x ↦ (lam * Real.exp (-lam * t)) * p x t) volume := by
          refine Integrable.const_mul ?_ _
          by_contra hni; exact one_ne_zero ((hp_norm t ht).symm.trans (integral_undef hni))
        simp_rw [ite_eq_left (show 0 < t from ht)]
        rw [Set.indicator_of_mem ht, ← ofReal_integral_eq_lintegral_ofReal hint
          (ae_of_all _ fun x ↦ mul_nonneg (mul_nonneg hlam.le (Real.exp_pos _).le)
            (hp_nn t ht x)), integral_const_mul, hp_norm t ht, mul_one]
      · have hnt : ¬ 0 < t := ht
        simp_rw [ite_eq_right hnt, ENNReal.ofReal_zero, lintegral_zero, Set.indicator_of_notMem ht]
  have hexp_int : IntegrableOn (fun t : ℝ ↦ lam * Real.exp (-lam * t)) (Ioi 0) volume :=
    IntegrableOn.congr_fun ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0).const_mul lam)
      (fun _ _ ↦ by simp [neg_mul]) measurableSet_Ioi
  simp_rw [hslice]; rw [lintegral_indicator measurableSet_Ioi,
    ← ofReal_integral_eq_lintegral_ofReal hexp_int (ae_of_all _ fun _ ↦ by positivity),
    integral_Ioi_exp_waiting hlam 0, mul_zero, Real.exp_zero, ENNReal.ofReal_one]

/-- For $\lambda > 0$ and a nonnegative measurable evolution $p$ with $\int_{\mathbb{R}} p(x, t)\,
\mathrm{d}x = 1$ ($t > 0$), `dampedSpaceTimeMeasure lam p` is a probability measure on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isProbabilityMeasure_dampedSpaceTimeMeasure {lam : ℝ} (hlam : 0 < lam) {p : ℝ → ℝ → ℝ}
    (hp_meas : Measurable (Function.uncurry p)) (hp_nn : ∀ t > 0, ∀ x : ℝ, 0 ≤ p x t)
    (hp_norm : ∀ t > 0, ∫ x : ℝ, p x t = 1) :
    IsProbabilityMeasure (dampedSpaceTimeMeasure lam p) where
  measure_univ := by
    let G : ℝ × ℝ → ℝ≥0∞ := fun z ↦
      ENNReal.ofReal (if 0 < z.2 then lam * Real.exp (-lam * z.2) * p z.1 z.2 else 0)
    have hcomp : (fun q : EuclideanSpace ℝ (Fin 2) ↦
        ENNReal.ofReal (dampedSpaceTimeDensity lam p q)) = fun q ↦ G (euclidTwoEquiv q) := rfl
    rw [dampedSpaceTimeMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      hcomp, measurePreserving_euclidTwoEquiv.lintegral_comp_emb
        euclidTwoEquiv.measurableEmbedding G]
    exact (dampedSpaceTimeProd_props hlam hp_meas hp_nn hp_norm).2

/-- Exponentially damped space-time `ProbabilityMeasure` on `EuclideanSpace ℝ (Fin 2)`. -/
def dampedSpaceTimeProbMeasure {lam : ℝ} (hlam : 0 < lam) {p : ℝ → ℝ → ℝ}
    (hp_meas : Measurable (Function.uncurry p)) (hp_nn : ∀ t > 0, ∀ x : ℝ, 0 ≤ p x t)
    (hp_norm : ∀ t > 0, ∫ x : ℝ, p x t = 1) :
    ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)) :=
  ⟨dampedSpaceTimeMeasure lam p,
    isProbabilityMeasure_dampedSpaceTimeMeasure hlam hp_meas hp_nn hp_norm⟩

/-- Characteristic function of `dampedSpaceTimeMeasure lam p` at $\xi \in \mathbb{R}^2$:
$\widehat{\mu_\lambda}(\xi) = \lambda\,\mathcal{L}[\mathcal{F}[p]](-\xi_0, \lambda - \mathrm{i}
\xi_1)$. -/
theorem charFun_dampedSpaceTimeMeasure {lam : ℝ} (hlam : 0 < lam) {p : ℝ → ℝ → ℝ}
    (hp_meas : Measurable (Function.uncurry p)) (hp_nn : ∀ t > 0, ∀ x : ℝ, 0 ≤ p x t)
    (hp_norm : ∀ t > 0, ∫ x : ℝ, p x t = 1) (ξ : EuclideanSpace ℝ (Fin 2)) :
    charFun (dampedSpaceTimeMeasure lam p) ξ =
      (lam : ℂ) * fourierLaplace p (-ξ 0) ((lam : ℂ) - Complex.I * (ξ 1 : ℂ)) := by
  obtain ⟨hm_prod, hlint1⟩ := dampedSpaceTimeProd_props hlam hp_meas hp_nn hp_norm
  have hd_meas : Measurable (dampedSpaceTimeDensity lam p) := hm_prod.comp euclidTwoEquiv.measurable
  have hd_nn : ∀ q, 0 ≤ dampedSpaceTimeDensity lam p q := fun q ↦ by
    dsimp only [dampedSpaceTimeDensity]; split_ifs with h
    · exact mul_nonneg (mul_nonneg hlam.le (Real.exp_pos _).le) (hp_nn (q 1) h (q 0))
    · exact le_rfl
  rw [charFun_apply, dampedSpaceTimeMeasure,
    integral_withDensity_eq_integral_toReal_smul hd_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  let H : ℝ × ℝ → ℂ := fun z ↦ if 0 < z.2 then
    (lam : ℂ) * Complex.exp (-((lam : ℂ) - Complex.I * (ξ 1 : ℂ)) * (z.2 : ℂ)) *
      (Complex.exp (-(Complex.I * ((-ξ 0 : ℝ) : ℂ) * (z.1 : ℂ))) * (p z.1 z.2 : ℂ)) else 0
  have hlhs : (∫ q : EuclideanSpace ℝ (Fin 2),
      (ENNReal.ofReal (dampedSpaceTimeDensity lam p q)).toReal •
        Complex.exp (⟪q, ξ⟫_ℝ * Complex.I)) = ∫ z : ℝ × ℝ, H z := by
    rw [← measurePreserving_euclidTwoEquiv.integral_comp euclidTwoEquiv.measurableEmbedding H]
    refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
    dsimp only; rw [ENNReal.toReal_ofReal (hd_nn q), Complex.real_smul]
    change (dampedSpaceTimeDensity lam p q : ℂ) * Complex.exp (⟪q, ξ⟫_ℝ * Complex.I) =
      H (q 0, q 1)
    dsimp only [dampedSpaceTimeDensity, H]
    by_cases ht : 0 < q 1
    · rw [ite_eq_left ht, ite_eq_left ht, show ⟪q, ξ⟫_ℝ = q 0 * ξ 0 + q 1 * ξ 1 by
        rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm],
        Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_exp]
      have hexp : Complex.exp (((-lam * q 1 : ℝ) : ℂ)) *
          Complex.exp (((q 0 * ξ 0 + q 1 * ξ 1 : ℝ) : ℂ) * Complex.I) =
          Complex.exp (-((lam : ℂ) - Complex.I * (ξ 1 : ℂ)) * (q 1 : ℂ)) *
            Complex.exp (-(Complex.I * ((-ξ 0 : ℝ) : ℂ) * (q 0 : ℂ))) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      linear_combination (lam : ℂ) * (p (q 0) (q 1) : ℂ) * hexp
    · rw [ite_eq_right ht, ite_eq_right ht, Complex.ofReal_zero, zero_mul]
  have hd_int : Integrable (fun z : ℝ × ℝ ↦
      if 0 < z.2 then lam * Real.exp (-lam * z.2) * p z.1 z.2 else 0) volume := by
    refine ⟨hm_prod.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    refine (lintegral_mono fun z ↦ ?_).trans_lt (hlint1.trans_lt ENNReal.one_lt_top)
    have hz_nn : 0 ≤ if 0 < z.2 then lam * Real.exp (-lam * z.2) * p z.1 z.2 else 0 := by
      split_ifs with h
      · exact mul_nonneg (mul_nonneg hlam.le (Real.exp_pos _).le) (hp_nn z.2 h z.1)
      · exact le_rfl
    rw [Real.eNorm_eq_ofReal hz_nn]
  have hH_int : Integrable H (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    refine hd_int.mono' ?_ (ae_of_all _ fun z ↦ ?_)
    · exact (Measurable.ite (measurableSet_lt measurable_const measurable_snd)
        (((Continuous.measurable (by fun_prop)).mul ((Continuous.measurable (by fun_prop)).mul
          (Complex.continuous_ofReal.measurable.comp hp_meas))))
          measurable_const).aestronglyMeasurable
    · dsimp only [H]; by_cases ht : 0 < z.2
      · rw [ite_eq_left ht, ite_eq_left ht, norm_mul, norm_mul, norm_mul,
          Complex.norm_of_nonneg hlam.le, Complex.norm_exp, Complex.norm_exp, Complex.norm_real,
          Real.norm_of_nonneg (hp_nn z.2 ht z.1)]
        have hre1 : (-((lam : ℂ) - Complex.I * (ξ 1 : ℂ)) * (z.2 : ℂ)).re = -lam * z.2 := by
          simp [Complex.mul_re]
        have hre2 : (-(Complex.I * ((-ξ 0 : ℝ) : ℂ) * (z.1 : ℂ))).re = 0 := by simp [Complex.mul_re]
        rw [hre1, hre2, Real.exp_zero, one_mul]
      · simp [ite_eq_right ht]
  rw [hlhs, Measure.volume_eq_prod, integral_prod _ hH_int, integral_integral_swap hH_int,
    fourierLaplace_def, PaleyWiener.oneSidedLaplace_def]
  have hind : (fun t : ℝ ↦ ∫ x : ℝ, H (x, t)) = Set.indicator (Ioi (0 : ℝ))
      (fun t ↦ (lam : ℂ) * (Complex.exp (-((lam : ℂ) - Complex.I * (ξ 1 : ℂ)) * (t : ℂ)) *
        angularFourier (fun x ↦ (p x t : ℂ)) (-ξ 0))) := by
    ext t; by_cases ht : t ∈ Ioi (0 : ℝ)
    · rw [Set.indicator_of_mem ht]; dsimp only [H]
      simp_rw [ite_eq_left (show 0 < t from ht), integral_const_mul,
        ← angularFourier_def, mul_assoc]
    · have hnt : ¬ 0 < t := ht
      rw [Set.indicator_of_notMem ht]; dsimp only [H]; simp_rw [ite_eq_right hnt, integral_zero]
  rw [hind, integral_indicator measurableSet_Ioi, integral_const_mul]

/-- Sharp space-time Lévy-continuity theorem: for $\lambda > 0$, pointwise convergence of
`fourierLaplace` on $\{\mathrm{Re}(s) > 0\}$ implies weak convergence of
`dampedSpaceTimeProbMeasure` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem tendsto_dampedSpaceTimeProbMeasure {lam : ℝ} (hlam : 0 < lam) {p : ℕ → ℝ → ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (hp_meas : ∀ n, Measurable (Function.uncurry (p n)))
    (hp_nn : ∀ n, ∀ t > 0, ∀ x : ℝ, 0 ≤ p n x t)
    (hp_norm : ∀ n, ∀ t > 0, ∫ x : ℝ, p n x t = 1)
    (hu_meas : Measurable (Function.uncurry u)) (hu_nn : ∀ t > 0, ∀ x : ℝ, 0 ≤ u x t)
    (hu_norm : ∀ t > 0, ∫ x : ℝ, u x t = 1)
    (hFL : ∀ k : ℝ, ∀ s : ℂ, 0 < s.re →
      Tendsto (fun n ↦ fourierLaplace (p n) k s) atTop (𝓝 (fourierLaplace u k s))) :
    Tendsto (fun n ↦ dampedSpaceTimeProbMeasure hlam (hp_meas n) (hp_nn n) (hp_norm n)) atTop
      (𝓝 (dampedSpaceTimeProbMeasure hlam hu_meas hu_nn hu_norm)) := by
  refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun ξ ↦ ?_
  change Tendsto (fun n ↦ charFun (dampedSpaceTimeMeasure lam (p n)) ξ) atTop
    (𝓝 (charFun (dampedSpaceTimeMeasure lam u) ξ))
  have h1 : ∀ n, charFun (dampedSpaceTimeMeasure lam (p n)) ξ =
      (lam : ℂ) * fourierLaplace (p n) (-ξ 0) ((lam : ℂ) - Complex.I * (ξ 1 : ℂ)) :=
    fun n ↦ charFun_dampedSpaceTimeMeasure hlam (hp_meas n) (hp_nn n) (hp_norm n) ξ
  simp_rw [h1, charFun_dampedSpaceTimeMeasure hlam hu_meas hu_nn hu_norm ξ]
  have hs : 0 < ((lam : ℂ) - Complex.I * (ξ 1 : ℂ)).re := by simp [hlam]
  exact (tendsto_const_nhds (x := (lam : ℂ))).mul (hFL (-ξ 0) _ hs)

/-- Fourier–Laplace transform $(s + |k|^\alpha)^{-1}$ of `spaceFracGreenPDF α` for
$\alpha \in (0, 2]$ and $\mathrm{Re}(s) > 0$. -/
theorem fourierLaplace_spaceFracGreenPDF {α : ℝ} (hα : α ∈ Ioc 0 2) (k : ℝ) {s : ℂ}
    (hs : 0 < s.re) :
    fourierLaplace (spaceFracGreenPDF α) k s = (s + ((|k| ^ α : ℝ) : ℂ))⁻¹ := by
  have hre : 0 < (s + ((|k| ^ α : ℝ) : ℂ)).re := by
    simp only [Complex.add_re, Complex.ofReal_re]
    linarith [Real.rpow_nonneg (abs_nonneg k) α]
  rw [← MeasureTheory.oneSidedLaplace_const_one hre, fourierLaplace_def,
    PaleyWiener.oneSidedLaplace_def, PaleyWiener.oneSidedLaplace_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  rw [angularFourier_spaceFracGreenPDF hα ht k, mul_one, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- Single rescaled jump probability measure $w_h(x)\,\mathrm{d}x$ on $\mathbb{R}$. -/
def rescaledJumpMeasure (h : ℝ) (w : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (rescaledJumpPDF h w x)

lemma rescaledJumpMeasure_def (h : ℝ) (w : ℝ → ℝ) :
    rescaledJumpMeasure h w =
      volume.withDensity fun x ↦ ENNReal.ofReal (rescaledJumpPDF h w x) := by rfl

/-- `IsProbabilityMeasure` constructor for `rescaledJumpMeasure h w`. -/
theorem isProbabilityMeasure_rescaledJumpMeasure {h : ℝ} (hh : 0 < h) {w : ℝ → ℝ}
    (hw_nn : ∀ x, 0 ≤ w x) (hw_int : Integrable w volume) (hw_norm : ∫ x : ℝ, w x = 1) :
    IsProbabilityMeasure (rescaledJumpMeasure h w) where
  measure_univ := by
    have hr_int := integrable_rescaledJumpPDF hh hw_int
    have hr_nn : ∀ x, 0 ≤ rescaledJumpPDF h w x := fun x ↦ by
      rw [rescaledJumpPDF_def]; exact div_nonneg (hw_nn _) hh.le
    rw [rescaledJumpMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hr_int (ae_of_all _ hr_nn),
      integral_rescaledJumpPDF hh w, hw_norm, ENNReal.ofReal_one]

private lemma charFun_rescaledJumpMeasure {h : ℝ} (hh : 0 < h) {w : ℝ → ℝ}
    (hw_meas : Measurable w) (hw_nn : ∀ x, 0 ≤ w x) (k : ℝ) :
    charFun (rescaledJumpMeasure h w) k = angularFourier (fun x ↦ (w x : ℂ)) (h * (-k)) := by
  have hr_meas : Measurable (rescaledJumpPDF h w) := by
    rw [show rescaledJumpPDF h w = fun x ↦ w (x / h) / h from funext (rescaledJumpPDF_def h w)]
    exact (hw_meas.comp (measurable_id'.div_const h)).div_const h
  rw [charFun_apply_real, rescaledJumpMeasure,
    integral_withDensity_eq_integral_toReal_smul hr_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), ← angularFourier_rescaledJumpPDF hh w (-k),
    angularFourier_def]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (by rw [rescaledJumpPDF_def]; exact div_nonneg (hw_nn _) hh.le),
    Complex.real_smul, mul_comm]
  congr 1; push_cast; ring_nf

/-- Rescaled Poisson-waiting CTRW spatial `ProbabilityMeasure` on $\mathbb{R}$ at time $t$
under anomalous scaling $r = c_2 h^\alpha$. -/
def ctrwPoissonProbMeasure (α b t : ℝ) {h : ℝ} (hh : 0 < h) {w : ℝ → ℝ} (hw_nn : ∀ x, 0 ≤ w x)
    (hw_int : Integrable w volume) (hw_norm : ∫ x : ℝ, w x = 1) : ProbabilityMeasure ℝ :=
  let _ := isProbabilityMeasure_rescaledJumpMeasure hh hw_nn hw_int hw_norm
  ⟨ctrwSeriesMeasure (poissonJumpProb (powerLawFourierConst b α * h ^ α)⁻¹ t)
    (rescaledJumpMeasure h w),
    isProbabilityMeasure_ctrwSeriesMeasure
      (poissonJumpProb_nonneg _ _) (hasSum_poissonJumpProb _ _)⟩

/-- Fixed-time spatial weak convergence via Lévy's Continuity Theorem: for $\alpha \in (0, 2)$,
any heavy-tailed symmetric jump PDF $w$ with $x^{1 + \alpha} w(x) \to b > 0$, any positive scale
sequence $h_n \to 0$, and any $t \ge 0$, `ctrwPoissonProbMeasure` converges weakly in
`ProbabilityMeasure ℝ` to `TauCeti.Probability.stableMeasure α 0 (Real.toNNReal (t ^ (1 / α))) 0`.
-/
theorem tendsto_rescaled_poissonCTRW_spaceFracGreen {α b t : ℝ} {w : ℝ → ℝ} {h : ℕ → ℝ}
    (hα : α ∈ Ioo 0 2) (hb : 0 < b) (ht : 0 ≤ t) (hw_meas : Measurable w)
    (hw_nn : ∀ x, 0 ≤ w x) (hw_even : ∀ x, w (-x) = w x) (hw_int : Integrable w volume)
    (hw_norm : ∫ x : ℝ, w x = 1)
    (hw_tail : Tendsto (fun x : ℝ ↦ x ^ (1 + α) * w x) atTop (𝓝 b))
    (hh_pos : ∀ n, 0 < h n) (hh_lim : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n ↦ ctrwPoissonProbMeasure α b t (hh_pos n) hw_nn hw_int hw_norm) atTop
      (𝓝 ⟨TauCeti.Probability.stableMeasure α 0 (Real.toNNReal (t ^ (1 / α))) 0,
        TauCeti.Probability.isProbabilityMeasure_stableMeasure ⟨hα.1, hα.2.le⟩ (by simp) _ 0⟩) := by
  have hc₂ : 0 < powerLawFourierConst b α := powerLawFourierConst_pos hb hα
  have hh_gt : Tendsto h atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hh_lim, Filter.Eventually.of_forall hh_pos⟩
  refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun ξ ↦ ?_
  have hα_oc : α ∈ Ioc 0 2 := ⟨hα.1, hα.2.le⟩
  change Tendsto (fun n ↦ charFun (ctrwSeriesMeasure
      (poissonJumpProb (powerLawFourierConst b α * (h n) ^ α)⁻¹ t)
      (rescaledJumpMeasure (h n) w)) ξ) atTop
    (𝓝 (charFun (TauCeti.Probability.stableMeasure α 0 (Real.toNNReal (t ^ (1 / α))) 0) ξ))
  rw [charFun_spaceFracGreenMeasure hα_oc ht ξ]
  have hF_lim := ((tendsto_one_sub_angularFourier_powerLaw hα hw_even hw_int hw_norm hw_tail
    (-ξ)).comp hh_gt).div_const (powerLawFourierConst b α : ℂ)
  rw [abs_neg, Complex.ofReal_mul,
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hc₂.ne')] at hF_lim
  have hexp_lim : Tendsto (fun n ↦ Complex.exp (-((t : ℂ) *
      (((1 - angularFourier (fun x ↦ (w x : ℂ)) (h n * -ξ)) / (((h n) ^ α : ℝ) : ℂ)) /
        (powerLawFourierConst b α : ℂ))))) atTop
      (𝓝 (Complex.exp (-((t * |ξ| ^ α : ℝ) : ℂ)))) := by
    have ht1 := ((tendsto_const_nhds (x := (t : ℂ))).mul hF_lim).neg
    rw [← Complex.ofReal_mul] at ht1
    exact Complex.continuous_exp.continuousAt.tendsto.comp ht1
  refine hexp_lim.congr fun n ↦ ?_
  have := isProbabilityMeasure_rescaledJumpMeasure (hh_pos n) hw_nn hw_int hw_norm
  have hr_nn : 0 ≤ (powerLawFourierConst b α * (h n) ^ α)⁻¹ :=
    inv_nonneg.mpr (mul_nonneg hc₂.le (Real.rpow_nonneg (hh_pos n).le α))
  rw [charFun_ctrwSeriesMeasure_poissonJumpProb hr_nn ht _ ξ,
    charFun_rescaledJumpMeasure (hh_pos n) hw_meas hw_nn ξ]
  congr 1
  have hc_ne : (powerLawFourierConst b α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₂.ne'
  have hh_ne : (((h n) ^ α : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (hh_pos n) α).ne'
  push_cast; field_simp [hc_ne, hh_ne]; ring

/-- Concrete Pareto instantiation of `tendsto_rescaled_poissonCTRW_spaceFracGreen` along
$h_n = (n + 1)^{-1}$. -/
theorem tendsto_pareto_poissonCTRW_spaceFracGreen {α t : ℝ} (hα : α ∈ Ioo 0 2) (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ ↦ ctrwPoissonProbMeasure α (α / 2) t
      (inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1))
      (w := paretoJumpPDF α) (paretoJumpPDF_nonneg hα.1.le)
      (integrable_paretoJumpPDF hα.1) (integral_paretoJumpPDF hα.1)) atTop
      (𝓝 ⟨TauCeti.Probability.stableMeasure α 0 (Real.toNNReal (t ^ (1 / α))) 0,
        TauCeti.Probability.isProbabilityMeasure_stableMeasure ⟨hα.1, hα.2.le⟩ (by simp) _ 0⟩) :=
  tendsto_rescaled_poissonCTRW_spaceFracGreen hα (half_pos hα.1) ht
    (by
      rw [show paretoJumpPDF α = fun x ↦ α / 2 * (1 + |x|) ^ (-(1 + α)) from
        funext (paretoJumpPDF_def α)]
      fun_prop)
    (paretoJumpPDF_nonneg hα.1.le) (paretoJumpPDF_even α) (integrable_paretoJumpPDF hα.1)
    (integral_paretoJumpPDF hα.1) (tendsto_rpow_mul_paretoJumpPDF α)
    (fun _ ↦ inv_pos.mpr (by positivity))
    ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))

end SpaceTimeWeakConvergence

end Papers.arxiv_2503_13096
