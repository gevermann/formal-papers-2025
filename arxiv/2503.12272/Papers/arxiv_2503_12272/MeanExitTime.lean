module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Ryznar, "On the mean exit time from
   a ball for a symmetric stable process", arXiv:2503.12272, https://arxiv.org/abs/2503.12272v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_12272/README.md.
-/

public import PaperLib.Probability.LevyProcess.PolarStableMeasure
public import PaperLib.Probability.LevyProcess.SymmetricStable
public import Papers.arxiv_2503_12272.DirectionalOperator

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Mean Exit Time from a Ball for a Symmetric Stable Process

Complete Lean 4 formalization of Theorem 1.1 of Michał Ryznar,
*"On the mean exit time from a ball for a symmetric stable process"* (`arXiv:2503.12272v1`):
for every $d$-dimensional symmetric $\alpha$-stable Lévy process $X = (X_t)_{t \ge 0}$ of index
$\alpha \in (0, 2)$ with Lévy measure $\nu$, every radius $r > 0$, and every starting point
$x \in \mathbb{R}^d$, the first exit time $\tau_{B_r}^x = \inf\{t > 0 : \|x + X_t\| \ge r\}$ from
the open Euclidean ball $B_r = \{z \in \mathbb{R}^d : \|z\| < r\}$ is almost surely finite and
integrable with exact expectation
$$\mathbb{E}^x\bigl[\tau_{B_r}^X\bigr]
  = \frac{\kappa_\alpha}{\nu(B_1^c)}\,(r^2 - \|x\|^2)_+^{\alpha / 2},
  \qquad \kappa_\alpha = \frac{1}{\Gamma(1 - \alpha / 2)\,\Gamma(1 + \alpha / 2)}.$$

## Main declarations

* `Papers.arxiv_2503_12272.symJumpGenerator_ballProfile_of_polar`
* `Papers.arxiv_2503_12272.mean_exit_time_ball_of_polar_triplet`
* `Papers.arxiv_2503_12272.mean_exit_time_ball`
* `Papers.arxiv_2503_12272.mean_exit_time_ball_compl_closedBall`
* `Papers.arxiv_2503_12272.mean_exit_time_unit_ball`
* `Papers.arxiv_2503_12272.mean_exit_time_three_halves_unit_ball_origin`

## Source correspondence

* `main.tex` (`arXiv:2503.12272v1`):
  * Section 2, generator evaluation $\mathcal{K}_\nu S_1(x) = -\frac{1}{2}|\mu|$ on $B_1$:
    `Papers.arxiv_2503_12272.symJumpGenerator_ballProfile_of_polar`.
  * Section 1 & Section 2, Theorem 1.1:
    `Papers.arxiv_2503_12272.mean_exit_time_ball`,
    `Papers.arxiv_2503_12272.mean_exit_time_ball_compl_closedBall`,
    `Papers.arxiv_2503_12272.mean_exit_time_unit_ball`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2503_12272

/-! ### Symmetric generator evaluation on the radial ball profile -/

section PolarGeneratorEvaluation

private lemma integrable_symmDiff_ballProfile_line {d : ℕ} {α r : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2)
    (hr : 0 < r) (v : EuclideanSpace ℝ (Fin d)) {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ < r) :
    Integrable (fun w : ℝ ↦
      (ballProfile α r (x + w • v) + ballProfile α r (x - w • v) - 2 * ballProfile α r x) /
        |w| ^ (1 + α)) volume := by
  let ρ : ℝ := (‖x‖ + r) / 2
  have hρr : ρ < r := by dsimp only [ρ]; linarith
  have hxρ : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ := by
    rw [Metric.mem_closedBall, dist_zero_right]; dsimp only [ρ]; linarith [norm_nonneg x]
  obtain ⟨C, hC0, hC⟩ := exists_abs_symJumpDiff_le_of_contDiffOn_ball (d := d)
    (M := stableProfileConst α * r ^ α) hρr
    (fun y ↦ by
      rw [abs_of_nonneg (ballProfile_nonneg hα₀ hα₂)]
      exact ballProfile_le hα₀ hα₂ hr.le)
    (contDiffOn_ballProfile hr)
  let C' : ℝ := C * max 1 (‖v‖ ^ 2)
  have hbound : ∀ w : ℝ,
      |(ballProfile α r (x + w • v) + ballProfile α r (x - w • v) - 2 * ballProfile α r x) /
        |w| ^ (1 + α)| ≤ C' * min 1 (|w| ^ 2) * |w| ^ (-(1 + α)) := fun w ↦ by
    have hnum := (hC x hxρ (w • v)).1
    have hmin_le : min (1 : ℝ) (‖w • v‖ ^ 2) ≤ max 1 (‖v‖ ^ 2) * min 1 (|w| ^ 2) := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow]
      by_cases hw : |w| ≤ 1
      · have hw2 : |w| ^ 2 ≤ 1 := by nlinarith [abs_nonneg w]
        rw [min_eq_right hw2]
        exact (min_le_right _ _).trans
          (by nlinarith [le_max_right (1 : ℝ) (‖v‖ ^ 2), sq_nonneg |w|])
      · push Not at hw
        have hw2 : 1 ≤ |w| ^ 2 := by nlinarith [abs_nonneg w]
        rw [min_eq_left hw2, mul_one]
        exact (min_le_left _ _).trans (le_max_left _ _)
    rw [abs_div, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg w) _), div_eq_mul_inv,
      ← Real.rpow_neg (abs_nonneg w)]
    have h1 : |ballProfile α r (x + w • v) + ballProfile α r (x - w • v) - 2 * ballProfile α r x| ≤
        C' * min 1 (|w| ^ 2) := by
      calc |ballProfile α r (x + w • v) + ballProfile α r (x - w • v) - 2 * ballProfile α r x|
            ≤ C * min 1 (‖w • v‖ ^ 2) := hnum
        _ ≤ C * (max 1 (‖v‖ ^ 2) * min 1 (|w| ^ 2)) :=
            mul_le_mul_of_nonneg_left hmin_le hC0
        _ = C' * min 1 (|w| ^ 2) := by dsimp only [C']; ring
    exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (abs_nonneg w) _)
  have hmeas : Measurable (fun w : ℝ ↦
      (ballProfile α r (x + w • v) + ballProfile α r (x - w • v) - 2 * ballProfile α r x) /
        |w| ^ (1 + α)) := by
    have hc := continuous_ballProfile (d := d) hα₀ r
    exact (((hc.comp (continuous_const.add (continuous_id.smul continuous_const))).add
      (hc.comp (continuous_const.sub (continuous_id.smul continuous_const)))).sub
      continuous_const).measurable.div
      (continuous_abs.rpow_const (fun _ ↦ Or.inr (by positivity))).measurable
  have hdom_meas : Measurable (fun w : ℝ ↦ C' * min 1 (|w| ^ 2) * |w| ^ (-(1 + α))) :=
    ((measurable_const.mul (measurable_const.min (continuous_abs.measurable.pow_const 2))).mul
      (continuous_abs.measurable.pow_const (-(1 + α))))
  have hdom_split : Integrable (fun w : ℝ ↦ C' * min 1 (|w| ^ 2) * |w| ^ (-(1 + α))) volume := by
    have h1 : IntegrableOn (fun w : ℝ ↦ C' * min 1 (|w| ^ 2) * |w| ^ (-(1 + α)))
        {w : ℝ | 1 < |w|} volume := by
      have hint_gt : IntegrableOn (fun w : ℝ ↦ w ^ (-(1 + α))) (Ioi (1 : ℝ)) volume :=
        integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
      have hint_abs :
          IntegrableOn (fun w : ℝ ↦ C' * |w| ^ (-(1 + α))) {w : ℝ | 1 < |w|} volume := by
        rw [show {w : ℝ | 1 < |w|} = Iio (-1 : ℝ) ∪ Ioi (1 : ℝ) by
          ext w; simp only [Set.mem_ofPred_eq, mem_union, mem_Iio, mem_Ioi]
          rcases lt_or_ge w 0 with hw | hw
          · rw [abs_of_neg hw]
            exact ⟨fun h ↦ Or.inl (by linarith), fun h ↦ by rcases h with h | h <;> linarith⟩
          · rw [abs_of_nonneg hw]; exact ⟨Or.inr, fun h ↦ by rcases h with h | h <;> linarith⟩]
        have hpos_c : IntegrableOn (fun w : ℝ ↦ C' * |w| ^ (-(1 + α))) (Ioi (1 : ℝ)) volume :=
          IntegrableOn.congr_fun (Integrable.const_mul hint_gt C')
            (fun _ hw ↦ by simp [abs_of_pos (zero_lt_one.trans hw)]) measurableSet_Ioi
        refine IntegrableOn.union ?_ hpos_c
        let m : MeasurableEmbedding fun y : ℝ ↦ -y := (Homeomorph.neg ℝ).measurableEmbedding
        nth_rw 1 [← Measure.map_neg_eq_self (volume : Measure ℝ)]
        rw [m.integrableOn_map_iff]
        simpa [Function.comp_def, neg_preimage, neg_Iio, abs_neg] using hpos_c
      refine hint_abs.mono' hdom_meas.aestronglyMeasurable ?_
      filter_upwards [MeasureTheory.ae_restrict_mem
        (measurableSet_lt measurable_const measurable_norm)] with w hw
      have hw1 : 1 ≤ |w| ^ 2 := by nlinarith [show (1 : ℝ) < |w| from hw]
      have hC'0 : 0 ≤ C' := mul_nonneg hC0 (le_trans zero_le_one (le_max_left _ _))
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hC'0
        (le_min zero_le_one (sq_nonneg _))) (Real.rpow_nonneg (abs_nonneg w) _)),
        min_eq_left hw1, mul_one]
    have h2 : IntegrableOn (fun w : ℝ ↦ C' * min 1 (|w| ^ 2) * |w| ^ (-(1 + α)))
        {w : ℝ | 1 < |w|}ᶜ volume := by
      rw [show {w : ℝ | 1 < |w|}ᶜ = Icc (-1 : ℝ) 1 by ext w; simp [not_lt, abs_le]]
      have hint_01 : IntegrableOn (fun w : ℝ ↦ w ^ (1 - α)) (Ioc (0 : ℝ) 1) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
          (intervalIntegral.intervalIntegrable_rpow' (by linarith))
      have hint_pos01 : IntegrableOn (fun w : ℝ ↦ C' * |w| ^ (1 - α)) (Icc (0 : ℝ) 1) volume := by
        rw [IntegrableOn, ← Measure.restrict_congr_set Ioc_ae_eq_Icc]
        refine IntegrableOn.congr_fun (Integrable.const_mul hint_01 C') (fun w hw ↦ ?_)
          measurableSet_Ioc
        simp [abs_of_pos hw.1]
      have hint_neg01 : IntegrableOn (fun w : ℝ ↦ C' * |w| ^ (1 - α)) (Icc (-1 : ℝ) 0) volume := by
        let m : MeasurableEmbedding fun y : ℝ ↦ -y := (Homeomorph.neg ℝ).measurableEmbedding
        nth_rw 1 [← Measure.map_neg_eq_self (volume : Measure ℝ)]
        rw [m.integrableOn_map_iff]
        have hpre : (fun y : ℝ ↦ -y) ⁻¹' Icc (-1 : ℝ) 0 = Icc (0 : ℝ) 1 := by
          ext y; simp only [mem_preimage, mem_Icc]
          constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
        rw [hpre]
        refine hint_pos01.congr_fun (fun w _ ↦ ?_) measurableSet_Icc
        simp [abs_neg]
      have hcc_eq : Icc (-1 : ℝ) 1 = Icc (-1 : ℝ) 0 ∪ Icc (0 : ℝ) 1 := by
        ext y; simp only [mem_Icc, mem_union]
        constructor
        · rintro ⟨h1, h2⟩
          rcases le_total y 0 with hy | hy
          · exact Or.inl ⟨h1, hy⟩
          · exact Or.inr ⟨hy, h2⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩
      have hint_abs_01 : IntegrableOn (fun w : ℝ ↦ C' * |w| ^ (1 - α)) (Icc (-1 : ℝ) 1) volume := by
        rw [hcc_eq]; exact hint_neg01.union hint_pos01
      have hC'0 : 0 ≤ C' := mul_nonneg hC0 (le_trans zero_le_one (le_max_left _ _))
      refine hint_abs_01.mono' hdom_meas.aestronglyMeasurable ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with w hw
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hC'0
        (le_min zero_le_one (sq_nonneg _))) (Real.rpow_nonneg (abs_nonneg w) _))]
      by_cases hw0 : w = 0
      · subst hw0
        simp only [abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          min_eq_right zero_le_one, mul_zero, zero_mul]
        exact mul_nonneg hC'0 (Real.rpow_nonneg le_rfl _)
      · have hwa : 0 < |w| := abs_pos.mpr hw0
        have hw2 : |w| ^ 2 ≤ 1 := by
          have habs1 : |w| ≤ 1 := abs_le.mpr ⟨hw.1, hw.2⟩
          nlinarith
        rw [min_eq_right hw2, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hC'0
        calc |w| ^ 2 * |w| ^ (-(1 + α))
              = |w| ^ (2 : ℝ) * |w| ^ (-(1 + α)) := by norm_cast
          _ = |w| ^ (2 + -(1 + α)) := (Real.rpow_add hwa 2 (-(1 + α))).symm
          _ ≤ |w| ^ (1 - α) := by ring_nf; exact le_rfl
    rw [← integrableOn_univ, ← Set.union_compl_self {w : ℝ | 1 < |w|}]
    exact h1.union h2
  exact hdom_split.mono' hmeas.aestronglyMeasurable (ae_of_all _ hbound)

private lemma sigmaFinite_radialPowerMeasure_aux {α : ℝ} (hα₀ : 0 < α) :
    SigmaFinite (radialPowerMeasure α) := by
  refine ⟨⟨⟨fun n : ℕ ↦ Iic (0 : ℝ) ∪ Ici (((n : ℝ) + 1)⁻¹), fun _ ↦ trivial, ?_, ?_⟩⟩⟩
  · intro n
    refine lt_of_le_of_lt (measure_union_le _ _) (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
    · rw [radialPowerMeasure_def, withDensity_apply _ measurableSet_Iic,
        setLIntegral_congr_fun measurableSet_Iic (g := fun _ ↦ 0)
          (fun r (hr : r ≤ 0) ↦ by simp [not_lt.mpr hr]),
        lintegral_zero]
      exact ENNReal.zero_lt_top
    · rw [radialPowerMeasure_def, withDensity_apply _ measurableSet_Ici]
      let ε : ℝ := ((n : ℝ) + 1)⁻¹
      have hε : 0 < ε := by dsimp only [ε]; positivity
      have hint : IntegrableOn (fun r : ℝ ↦ r ^ (-(1 + α))) (Ioi ε) volume :=
        integrableOn_Ioi_rpow_of_lt (by linarith) hε
      have hlint_eq : ∫⁻ r in Ici ε,
          (Ioi (0 : ℝ)).indicator (fun r ↦ ENNReal.ofReal (r ^ (-(1 + α)))) r =
          ∫⁻ r in Ioi ε, ENNReal.ofReal (r ^ (-(1 + α))) := by
        rw [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
        refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
        simp [hε.trans hr]
      rw [hlint_eq]
      have hfin := hint.hasFiniteIntegral
      refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioi fun r _ ↦ ?_) hfin
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  · ext r; simp only [mem_iUnion, mem_union, mem_Iic, mem_Ici, mem_univ, iff_true]
    rcases le_or_gt r 0 with hr | hr
    · exact ⟨0, Or.inl hr⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
      exact ⟨n, Or.inr (by simpa [one_div] using hn.le)⟩

/-- **Generator evaluation on the radial ball profile**: for $\alpha \in (0, 2)$, $r > 0$, and any
finite antipodally symmetric spherical spectral measure $\mu$ on $\mathcal{S} \subset \mathbb{R}^d$,
the symmetric pure-jump generator of $\nu_{\alpha, \mu}$ applied to $S_r(x)$ equals the constant
$-\frac{1}{2}\mu(\mathcal{S})$ on the open ball $B_r(0)$. -/
theorem symJumpGenerator_ballProfile_of_polar {d : ℕ} {α r : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2)
    (hr : 0 < r) (μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    [IsFiniteMeasure μ]
    (hμ_sym : μ.map (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ -z) = μ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ < r) :
    symJumpGenerator (polarStableLevyMeasure α μ) (ballProfile α r) x =
      -((1 / 2 : ℝ) * μ.real Set.univ) := by
  have hν_levy : IsLevyMeasure (polarStableLevyMeasure α μ) :=
    isLevyMeasure_polarStableLevyMeasure hα₀ hα₂ μ
  have hint_ν : Integrable
      (fun y : EuclideanSpace ℝ (Fin d) ↦
        ballProfile α r (x + y) + ballProfile α r (x - y) - 2 * ballProfile α r x)
      (polarStableLevyMeasure α μ) :=
    integrable_symJumpDiff_of_contDiffAt hν_levy (continuous_ballProfile hα₀ r).measurable
      (fun y ↦ by
        rw [abs_of_nonneg (ballProfile_nonneg hα₀ hα₂)]
        exact ballProfile_le hα₀ hα₂ hr.le)
      ((contDiffOn_ballProfile hr).contDiffAt
        (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx)))
  rw [symJumpGenerator_apply, integral_polarStableLevyMeasure_of_symm hα₀ μ hμ_sym hint_ν]
  have hray : ∀ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      (∫ w : ℝ,
        (ballProfile α r (x + w • (z : EuclideanSpace ℝ (Fin d))) +
          ballProfile α r (x - w • (z : EuclideanSpace ℝ (Fin d))) -
          2 * ballProfile α r x) * |w| ^ (-(1 + α))) = -2 := by
    intro z
    have hz_norm : ‖(z : EuclideanSpace ℝ (Fin d))‖ = 1 := by simp
    have hpv_ball := hasDirJumpPVAt_ballProfile hα₀ hα₂ hr (z : EuclideanSpace ℝ (Fin d)) hx
    have hsym_int : Integrable (fun w : ℝ ↦
        (ballProfile α r (x + w • (z : EuclideanSpace ℝ (Fin d))) +
          ballProfile α r (x - w • (z : EuclideanSpace ℝ (Fin d))) -
          2 * ballProfile α r x) / |w| ^ (1 + α)) volume :=
      integrable_symmDiff_ballProfile_line hα₀ hα₂ hr (z : EuclideanSpace ℝ (Fin d)) hx
    have hpv_half := (hasDirJumpPVAt_of_integrableOn_symmDiff hpv_ball.1 hsym_int).1
    have hdir_eq : (1 / 2 : ℝ) *
        ∫ w : ℝ, (ballProfile α r (x + w • (z : EuclideanSpace ℝ (Fin d))) +
          ballProfile α r (x - w • (z : EuclideanSpace ℝ (Fin d))) -
          2 * ballProfile α r x) / |w| ^ (1 + α) = -1 := by
      rw [← hpv_half.dirJumpOp_eq, hpv_ball.dirJumpOp_eq, hz_norm, Real.one_rpow]
    have hrew : (∫ w : ℝ,
        (ballProfile α r (x + w • (z : EuclideanSpace ℝ (Fin d))) +
          ballProfile α r (x - w • (z : EuclideanSpace ℝ (Fin d))) -
          2 * ballProfile α r x) * |w| ^ (-(1 + α))) =
        ∫ w : ℝ, (ballProfile α r (x + w • (z : EuclideanSpace ℝ (Fin d))) +
          ballProfile α r (x - w • (z : EuclideanSpace ℝ (Fin d))) -
          2 * ballProfile α r x) / |w| ^ (1 + α) := by
      refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
      dsimp only; rw [Real.rpow_neg (abs_nonneg w), div_eq_mul_inv]
    rw [hrew]; linarith
  simp_rw [hray]
  rw [integral_const, smul_eq_mul]
  ring

end PolarGeneratorEvaluation

/-! ### Mean exit time from a Euclidean ball (Theorem 1.1) -/

section MainTheorem

/-- **Mean exit time from a ball for a polar symmetric $\alpha$-stable Lévy process**:
given a càdlàg Lévy process $X$ on $\mathbb{R}^d$ governed by the driftless pure-jump Lévy
triplet $\tau = (0, 0, \nu_{\alpha, \mu})$ with nonzero finite antipodally symmetric spectral
measure $\mu$, the exit time $\tau_{B_r}^x$ is almost surely finite and integrable with
$\mathbb{E}^x[\tau_{B_r}^X] = \frac{\kappa_\alpha}{\nu(B_1^c)} (r^2 - \|x\|^2)_+^{\alpha / 2}$. -/
theorem mean_exit_time_ball_of_polar_triplet {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsLevyProcess P X)
    {τ : LevyTriplet d} (hdrift : τ.drift = 0) (hcov : τ.cov = 0)
    (hlaw : ∀ s : ℝ≥0, P.map (X s) = levyKhintchineSemigroup τ s)
    {α r : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) (hr : 0 < r)
    (μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) [IsFiniteMeasure μ]
    (hμ_sym : μ.map (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ -z) = μ)
    (hμ_pos : 0 < μ.real Set.univ)
    (hν_eq : τ.levyMeasure = polarStableLevyMeasure α μ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (∀ᵐ ω ∂P, openBallExitTime r X x ω < ⊤) ∧
      Integrable (fun ω ↦ (openBallExitTime r X x ω).toReal) P ∧
      ∫ ω, (openBallExitTime r X x ω).toReal ∂P =
        (stableExitKappa α /
          τ.levyMeasure.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ) *
          (max (r ^ 2 - ‖x‖ ^ 2) 0) ^ (α / 2) := by
  have hsym : τ.levyMeasure.map Neg.neg = τ.levyMeasure := by
    rw [hν_eq]
    let negS : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 →
        Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := fun z ↦ -z
    have hnegS_meas : Measurable negS := by fun_prop
    have hprod_map : ((μ.prod (radialPowerMeasure α)).map (Prod.map negS id)) =
        μ.prod (radialPowerMeasure α) := by
      have : SigmaFinite (radialPowerMeasure α) := sigmaFinite_radialPowerMeasure_aux hα₀
      rw [← Measure.map_prod_map μ (radialPowerMeasure α) hnegS_meas measurable_id,
        Measure.map_id, hμ_sym]
    rw [polarStableLevyMeasure_def]
    calc (((μ.prod (radialPowerMeasure α)).map
          (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ℝ ↦
            p.2 • (p.1 : EuclideanSpace ℝ (Fin d)))).map Neg.neg)
        = (μ.prod (radialPowerMeasure α)).map
            (Neg.neg ∘ fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ℝ ↦
              p.2 • (p.1 : EuclideanSpace ℝ (Fin d))) :=
          Measure.map_map measurable_neg (by fun_prop)
      _ = (μ.prod (radialPowerMeasure α)).map
            ((fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ℝ ↦
              p.2 • (p.1 : EuclideanSpace ℝ (Fin d))) ∘ Prod.map negS id) := by
          congr 1; ext ⟨z, w⟩; simp [negS, smul_neg]
      _ = ((μ.prod (radialPowerMeasure α)).map (Prod.map negS id)).map
            (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ℝ ↦
              p.2 • (p.1 : EuclideanSpace ℝ (Fin d))) :=
          (Measure.map_map (by fun_prop) (hnegS_meas.prodMap measurable_id)).symm
      _ = (μ.prod (radialPowerMeasure α)).map
            (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ℝ ↦
              p.2 • (p.1 : EuclideanSpace ℝ (Fin d))) := by
          rw [hprod_map]
  set c : ℝ := (1 / 2 : ℝ) * μ.real Set.univ
  have hc : 0 < c := by dsimp only [c]; positivity
  have hgen : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
      symJumpGenerator τ.levyMeasure (ballProfile α r) y = -c := by
    intro y hy
    rw [hν_eq]
    exact symJumpGenerator_ballProfile_of_polar hα₀ hα₂ hr μ hμ_sym (mem_ball_zero_iff.mp hy)
  have hf_uc : UniformContinuous (ballProfile (d := d) α r) :=
    uniformContinuous_ballProfile hα₀ hr
  have hM : ∀ y, |ballProfile (d := d) α r y| ≤ stableProfileConst α * r ^ α := fun y ↦ by
    rw [abs_of_nonneg (ballProfile_nonneg hα₀ hα₂)]
    exact ballProfile_le hα₀ hα₂ hr.le
  have hf_nn : ∀ y, 0 ≤ ballProfile (d := d) α r y := fun _ ↦ ballProfile_nonneg hα₀ hα₂
  have hf_ext : ∀ z, r ≤ ‖z‖ → ballProfile (d := d) α r z = 0 := fun z hz ↦
    ballProfile_eq_zero_of_le_norm hα₀ hr.le hz
  have hf_c2 : ContDiffOn ℝ 2 (ballProfile (d := d) α r) (Metric.ball 0 r) :=
    contDiffOn_ballProfile hr
  refine ⟨ae_openBallExitTime_lt_top hX hdrift hcov hsym hlaw hr hc x hf_uc hM hf_nn hf_ext
      hf_c2 hgen,
    integrable_toReal_openBallExitTime hX hdrift hcov hsym hlaw hr hc x hf_uc hM hf_nn hf_ext
      hf_c2 hgen,
    ?_⟩
  rw [integral_toReal_openBallExitTime_eq hX hdrift hcov hsym hlaw hr hc x hf_uc hM hf_nn hf_ext
    hf_c2 hgen]
  have hcompl_eq : (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ =
      {y : EuclideanSpace ℝ (Fin d) | 1 ≤ ‖y‖} := by
    ext y; simp [Metric.mem_ball, dist_zero_right]
  have hν_mass : τ.levyMeasure.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ =
      μ.real Set.univ / α := by
    rw [hcompl_eq, hν_eq]
    exact polarStableLevyMeasure_real_compl_closedBall_one hα₀ μ
  rw [ballProfile_apply, hν_mass, ← two_mul_stableProfileConst_div_eq_stableExitKappa hα₀]
  dsimp only [c]
  have hμ_ne : μ.real Set.univ ≠ 0 := hμ_pos.ne'
  field_simp [hα₀.ne', hμ_ne]

/-- **Theorem 1.1**: for any $d$-dimensional symmetric $\alpha$-stable Lévy
process $X = (X_t)_{t \ge 0}$ ($\alpha \in (0, 2)$) with canonical Lévy measure $\nu$, every
radius $r > 0$, and every $x \in \mathbb{R}^d$, the open-ball exit time
$\tau_{B_r}^X = \inf\{t > 0 : \|x + X_t\| \ge r\}$ is almost surely finite and integrable with
$$\mathbb{E}^x\bigl[\tau_{B_r}^X\bigr]
  = \frac{\kappa_\alpha}{\nu(B_1^c)}\,(r^2 - \|x\|^2)_+^{\alpha / 2}.$$ -/
theorem mean_exit_time_ball {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α : ℝ} (hX : IsSymAlphaStableProcess P X α)
    {r : ℝ} (hr : 0 < r) (x : EuclideanSpace ℝ (Fin d)) :
    ∃ (τ : LevyTriplet d),
      (∀ s : ℝ≥0, P.map (X s) = levyKhintchineSemigroup τ s) ∧
      0 < τ.levyMeasure.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ ∧
      (∀ᵐ ω ∂P, openBallExitTime r X x ω < ⊤) ∧
      Integrable (fun ω ↦ (openBallExitTime r X x ω).toReal) P ∧
      ∫ ω, (openBallExitTime r X x ω).toReal ∂P =
        (stableExitKappa α /
          τ.levyMeasure.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ) *
          (max (r ^ 2 - ‖x‖ ^ 2) 0) ^ (α / 2) := by
  obtain ⟨τ, μ, hμ_fin, hlaw, hdrift, hcov, _, hμ_sym, hν_eq, hμ_pos, hν_closed, _⟩ :=
    hX.existsUnique_polar_spectral
  have hcompl_eq : (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ =
      {y : EuclideanSpace ℝ (Fin d) | 1 ≤ ‖y‖} := by
    ext y; simp [Metric.mem_ball, dist_zero_right]
  have hν_pos : 0 < τ.levyMeasure.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ := by
    rw [hcompl_eq, hν_closed]; exact div_pos hμ_pos hX.alpha_pos
  obtain ⟨hae, hint, heq⟩ := mean_exit_time_ball_of_polar_triplet hX.isLevyProcess hdrift hcov hlaw
    hX.alpha_pos hX.alpha_lt_two hr μ hμ_sym hμ_pos hν_eq x
  exact ⟨τ, hlaw, hν_pos, hae, hint, heq⟩

/-- Equivalent form of Theorem 1.1 written with the closed unit ball
complement $(\overline{B}_1)^c = \{y \in \mathbb{R}^d : \|y\| > 1\}$, matching
$\nu(\{y : \|y\| > 1\}) = \nu(\{y : \|y\| \ge 1\}) = \mu(\mathcal{S}) / \alpha$. -/
theorem mean_exit_time_ball_compl_closedBall {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α : ℝ}
    (hX : IsSymAlphaStableProcess P X α) {r : ℝ} (hr : 0 < r)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∃ (τ : LevyTriplet d),
      (∀ s : ℝ≥0, P.map (X s) = levyKhintchineSemigroup τ s) ∧
      0 < τ.levyMeasure.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ ∧
      ∫ ω, (openBallExitTime r X x ω).toReal ∂P =
        (stableExitKappa α /
          τ.levyMeasure.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ) *
          (max (r ^ 2 - ‖x‖ ^ 2) 0) ^ (α / 2) := by
  obtain ⟨τ, μ, hμ_fin, hlaw, hdrift, hcov, _, hμ_sym, hν_eq, hμ_pos, hν_closed, hν_open⟩ :=
    hX.existsUnique_polar_spectral
  obtain ⟨_, _, heq⟩ := mean_exit_time_ball_of_polar_triplet hX.isLevyProcess hdrift hcov hlaw
    hX.alpha_pos hX.alpha_lt_two hr μ hμ_sym hμ_pos hν_eq x
  have hcompl_ball : (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ =
      {y : EuclideanSpace ℝ (Fin d) | 1 ≤ ‖y‖} := by
    ext y; simp [Metric.mem_ball, dist_zero_right]
  have hcompl_cball : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ =
      {y : EuclideanSpace ℝ (Fin d) | 1 < ‖y‖} := by
    ext y; simp [Metric.mem_closedBall, dist_zero_right]
  have hsame : τ.levyMeasure.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ =
      τ.levyMeasure.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ := by
    rw [hcompl_cball, hcompl_ball, hν_open, hν_closed]
  have hpos : 0 < τ.levyMeasure.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ := by
    rw [hcompl_cball, hν_open]; exact div_pos hμ_pos hX.alpha_pos
  exact ⟨τ, hlaw, hpos, hsame ▸ heq⟩

/-- Unit-ball specialization ($r = 1$) of Theorem 1.1:
$\mathbb{E}^x[\tau_{B_1}^X] = \frac{\kappa_\alpha}{\nu(B_1^c)} (1 - \|x\|^2)_+^{\alpha / 2}$. -/
theorem mean_exit_time_unit_ball {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α : ℝ} (hX : IsSymAlphaStableProcess P X α)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∃ (τ : LevyTriplet d),
      (∀ s : ℝ≥0, P.map (X s) = levyKhintchineSemigroup τ s) ∧
      ∫ ω, (openBallExitTime 1 X x ω).toReal ∂P =
        (stableExitKappa α /
          τ.levyMeasure.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ) *
          (max (1 - ‖x‖ ^ 2) 0) ^ (α / 2) := by
  obtain ⟨τ, hlaw, _, _, _, heq⟩ := mean_exit_time_ball hX zero_lt_one x
  refine ⟨τ, hlaw, ?_⟩
  simpa only [one_pow] using heq

/-! ### Non-vacuity instantiation on a symmetric (3/2)-stable process -/

/-- Concrete non-vacuity instantiation of Theorem 1.1 (`mean_exit_time_ball`): for the 1D
symmetric $(3 / 2)$-stable Lévy process constructed from independent spectrally positive
$(3 / 2)$-stable processes (`isSymAlphaStableProcess_three_halves`), the mean exit time from the
unit ball starting at the origin equals $\kappa_{3/2} / \nu(B_1^c) > 0$. -/
theorem mean_exit_time_three_halves_unit_ball_origin :
    let P₀ := strictlyAlphaStableLaw (3 / 2) 1
    let X₀ : ℝ → Measure (ℝ × ℝ) × Measure (ℝ × ℝ) → EuclideanSpace ℝ (Fin 1) :=
      fun t ω ↦ EuclideanSpace.single (0 : Fin 1)
        (strictlyAlphaStablePosProcess (3 / 2) 1 t ω.1 -
          strictlyAlphaStablePosProcess (3 / 2) 1 t ω.2)
    ∃ (τ : LevyTriplet 1),
      (∀ s : ℝ≥0, (P₀.prod P₀).map (X₀ s) = levyKhintchineSemigroup τ s) ∧
      0 < ∫ ω, (openBallExitTime 1 X₀ 0 ω).toReal ∂(P₀.prod P₀) ∧
      ∫ ω, (openBallExitTime 1 X₀ 0 ω).toReal ∂(P₀.prod P₀) =
        stableExitKappa (3 / 2) /
          τ.levyMeasure.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1)ᶜ := by
  intro P₀ X₀
  obtain ⟨τ, hlaw, hν_pos, _, _, heq⟩ :=
    mean_exit_time_ball isSymAlphaStableProcess_three_halves zero_lt_one
      (0 : EuclideanSpace ℝ (Fin 1))
  have hval : ∫ ω, (openBallExitTime 1 X₀ 0 ω).toReal ∂(P₀.prod P₀) =
      stableExitKappa (3 / 2) /
        τ.levyMeasure.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1)ᶜ := by
    simpa [P₀, X₀] using heq
  refine ⟨τ, hlaw, ?_, hval⟩
  rw [hval]
  exact div_pos (stableExitKappa_pos (by norm_num) (by norm_num)) hν_pos

end MainTheorem

end Papers.arxiv_2503_12272
