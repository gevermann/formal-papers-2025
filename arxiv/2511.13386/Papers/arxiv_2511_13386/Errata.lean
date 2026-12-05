module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tino Laidin, "A space-time hybrid parareal
   method for kinetic equations in the diffusive scaling", arXiv:2511.13386,
   https://arxiv.org/abs/2511.13386. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_13386.ContinuousModel
public import Papers.arxiv_2511_13386.DiscreteSchemes
public import Papers.arxiv_2511_13386.MultiscaleParareal

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Source Discrepancies and Compiling Counterexamples

This module isolates four mathematical discrepancies in the compiled source
`SpaceTimeHybrid.tex` (`arXiv:2511.13386`) and proves compiling
counterexamples on genuine carriers for each item:
1. **Gaussian exponent sign in Equation (2) (`SpaceTimeHybrid.tex`, line 152)**:
   the source writes $\mathcal{M}(v) = (2\pi)^{-d_v/2} \exp(|v|^2/2)$ instead of
   $\exp(-|v|^2/2)$. For every $d_v \ge 1$, the un-negated Gaussian is not Lebesgue integrable
   on $\mathbb{R}^{d_v}$ and its Bochner integral equals $0 \ne 1$.
2. **Swapped threshold symbols $\delta_0$ and $\eta_0$ in Section 2.3 (`SpaceTimeHybrid.tex`,
   lines 364-371)**: relative to Section 2.2 (lines 254-255), lines 364-371 reverse $\delta_0$
   (macroscopic remainder threshold) and $\eta_0$ (perturbation norm threshold).
3. **Iteration index in Algorithm 1, line 14 (`SpaceTimeHybrid.tex`, line 454)**:
   the source writes $\rho^{n,k+1} \gets \mathcal{S}^0(\rho^{n-1,k}) + \Delta^{n,k}$ instead of
   $\mathcal{S}^0(\rho^{n-1,k+1}) + \Delta^{n,k}$ (line 407), causing the coarse predictor to
   cancel identically with $-\mathcal{S}^0(\rho^{n-1,k})$ inside $\Delta^{n,k}$.
4. **Ceiling instead of floor in optimal iteration bound (`SpaceTimeHybrid.tex`, Section 4,
   line 516)**: the source writes $k_{\mathrm{opt}} \le \lceil R_{\mathrm{opt}} \rceil$ rather
   than $\lfloor R_{\mathrm{opt}} \rfloor$, which fails whenever
   $R_{\mathrm{opt}} \notin \mathbb{Z}$ and $k = \lceil R_{\mathrm{opt}} \rceil$.

## Main declarations

- `unnegatedGaussian`, `unnegatedGaussian_not_integrable`, `integral_unnegatedGaussian_ne_one`:
  counterexample to unit normalization for the positive-exponent Gaussian in Equation (2).
- `swappedThresholds_counterexample`: counterexample showing the threshold swap in Section 2.3
  misclassifies a fluid cell as remaining fluid when $|\mathcal{R}| > \delta_0$.
- `literalAlgo1Iter_ne_multiscaleKineticParareal`: concrete linear-propagator counterexample
  distinguishing Algorithm 1 line 14 from the standard parareal recurrence.
- `ceil_optimalIterRatio_violates_speedup`: concrete timing counterexample showing
  $k \le \lceil R_{\mathrm{opt}} \rceil$ does not imply
  $T_{\mathrm{Parareal}} \le N_g T_{\mathrm{HMM}}$.

## Source correspondence

- Section 1, Equation (2) (`SpaceTimeHybrid.tex`, line 152): `unnegatedGaussian_not_integrable`,
  `integral_unnegatedGaussian_ne_one`.
- Section 2.3 indicator update (`SpaceTimeHybrid.tex`, lines 364–371):
  `swappedThresholds_counterexample`.
- Section 3.3, Algorithm 1 line 14 (`SpaceTimeHybrid.tex`, line 454):
  `literalAlgo1Iter_ne_multiscaleKineticParareal`.
- Section 4 optimal iteration bound (`SpaceTimeHybrid.tex`, line 516):
  `ceil_optimalIterRatio_violates_speedup`.
-/

@[expose] public section

namespace Papers.arxiv_2511_13386

open MeasureTheory

section ErrataCounterexamples

/-- Literal un-negated Gaussian expression $(2\pi)^{-d/2} \exp(\|v\|^2 / 2)$ written in
Equation (2) of `SpaceTimeHybrid.tex` (line 152). -/
noncomputable def unnegatedGaussian (d : ℕ) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 : ℝ) / (2 * Real.pi) ^ ((d : ℝ) / 2) * Real.exp (‖v‖ ^ 2 / 2)

/-- For every dimension $d \ge 1$, `unnegatedGaussian d` is bounded below by the positive constant
$(2\pi)^{-d/2}$ on all of $\mathbb{R}^d$ and therefore is not Lebesgue integrable. -/
theorem unnegatedGaussian_not_integrable {d : ℕ} (hd : 1 ≤ d) :
    ¬ Integrable (unnegatedGaussian d) := by
  intro hint
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hpi : 0 < 2 * Real.pi := by positivity
  have hc_pos : 0 < (1 : ℝ) / (2 * Real.pi) ^ ((d : ℝ) / 2) := by positivity
  have hle : ∀ v : EuclideanSpace ℝ (Fin d),
      (1 : ℝ) / (2 * Real.pi) ^ ((d : ℝ) / 2) ≤ unnegatedGaussian d v := by
    intro v
    unfold unnegatedGaussian
    have hexp : 1 ≤ Real.exp (‖v‖ ^ 2 / 2) := Real.one_le_exp (by positivity)
    nlinarith
  have hconst_int :
      Integrable (fun _ : EuclideanSpace ℝ (Fin d) ↦
        (1 : ℝ) / (2 * Real.pi) ^ ((d : ℝ) / 2)) :=
    hint.mono' aestronglyMeasurable_const
      (Filter.Eventually.of_forall fun v ↦ by
        rw [Real.norm_of_nonneg hc_pos.le]
        exact hle v)
  rw [integrable_const_iff] at hconst_int
  rcases hconst_int with hzero | hfin
  · exact hc_pos.ne' hzero
  · have hb_pos : 0 < (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal :=
      ENNReal.toReal_pos
        (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)).ne'
        measure_ball_lt_top.ne
    have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d :=
      finrank_euclideanSpace_fin
    obtain ⟨n, hn⟩ := exists_nat_gt ((volume (Set.univ : Set (EuclideanSpace ℝ (Fin d)))).toReal /
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal)
    have hr_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hball_eq :
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((n : ℝ) + 1)) =
          ENNReal.ofReal (((n : ℝ) + 1) ^ d) *
            volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
      rw [Measure.addHaar_ball volume (0 : EuclideanSpace ℝ (Fin d)) hr_pos.le, hfinrank]
    have hball_le :
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((n : ℝ) + 1))).toReal ≤
          (volume (Set.univ : Set (EuclideanSpace ℝ (Fin d)))).toReal :=
      ENNReal.toReal_mono (measure_ne_top volume Set.univ) (measure_mono (Set.subset_univ _))
    rw [hball_eq, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hball_le
    have hpow_ge : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ d := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
      simpa using pow_le_pow_right₀ h1 hd
    have hdiv : (volume (Set.univ : Set (EuclideanSpace ℝ (Fin d)))).toReal /
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal < (n : ℝ) + 1 := by
      linarith
    rw [div_lt_iff₀ hb_pos] at hdiv
    nlinarith

/-- Consequently, in every dimension $d \ge 1$, the Bochner integral of `unnegatedGaussian d` on
$\mathbb{R}^d$ defaults to $0 \ne 1$, violating unit normalization and Equation (4). -/
theorem integral_unnegatedGaussian_ne_one {d : ℕ} (hd : 1 ≤ d) :
    (∫ v : EuclideanSpace ℝ (Fin d), unnegatedGaussian d v) ≠ 1 := by
  rw [integral_undef (unnegatedGaussian_not_integrable hd)]
  norm_num

/-- Counterexample to the swapped thresholds $\delta_0 \leftrightarrow \eta_0$ in Section 2.3
(`SpaceTimeHybrid.tex`, lines 364-371): with $\delta_0 = 10^{-5}$ (macroscopic remainder
threshold) and $\eta_0 = 10^{-2}$ (perturbation threshold), a fluid cell with
$|\mathcal{R}| = 10^{-3}$ and $\|g_\pm\|_2 = 0$ switches to `.kinetic` under Section 2.2
(lines 254-255), whereas the swapped rule of Section 2.3 leaves it in `.fluid`. -/
theorem swappedThresholds_counterexample :
    let δ₀ : ℝ := 1e-5
    let η₀ : ℝ := 1e-2
    let absRem : ℝ := 1e-3
    updateDomainRegime δ₀ η₀ .fluid absRem 0 0 = .kinetic ∧
      updateDomainRegime η₀ δ₀ .fluid absRem 0 0 = .fluid := by
  dsimp only
  constructor
  · rw [updateDomainRegime_def]
    simp only [ite_eq_left_iff, reduceCtorEq, imp_false]
    norm_num
  · rw [updateDomainRegime_def]
    simp only [ite_eq_right_iff, reduceCtorEq, imp_false, not_lt]
    norm_num

/-- Counterexample distinguishing `literalAlgo1Iter` (`Algorithm 1`, line 454) from
`multiscaleKineticParareal` (`Section 3.1`, line 407): with scalar linear propagators
$G(\rho) = 2\rho$ and $F(\rho, g) = 3\rho$ on $N_x = 1$ and $\rho_0 = 1$, at outer iteration
$k = 0$ ($k + 1 = 1$) and time node $n = 2$, `literalAlgo1Iter` produces $6$, whereas
`multiscaleKineticParareal` produces $8$. -/
theorem literalAlgo1Iter_ne_multiscaleKineticParareal :
    let G : ℕ → MacroDensity 1 → MacroDensity 1 := fun _ ρ i ↦ 2 * ρ i
    let F : ℕ → KineticMicroMacroState 1 1 → KineticMicroMacroState 1 1 :=
      fun _ s ↦ (fun i ↦ 3 * s.1 i, s.2)
    let lift : ℕ → MacroDensity 1 → (ZMod 1 → VelIdx 1 → ℝ) := fun _ _ _ _ ↦ 0
    let ρ₀ : MacroDensity 1 := fun _ ↦ 1
    literalAlgo1Iter G F lift ρ₀ 1 2 0 = 6 ∧
      multiscaleKineticParareal G F lift ρ₀ 1 2 0 = 8 := by
  dsimp only
  constructor
  · rw [literalAlgo1Iter_succ_succ, literalAlgo1Iter_zero, seqTraj_succ, seqTraj_zero]
    norm_num
  · rw [multiscaleKineticParareal_def, NumericalAnalysis.multiscalePararealIter_succ,
      NumericalAnalysis.multiscalePararealIter_zero,
      pararealStep_succ, pararealStep_succ,
      pararealStep_zero, NumericalAnalysis.multiscaleFineProp_apply,
      NumericalAnalysis.multiscaleFineProp_apply,
      seqTraj_succ, seqTraj_zero]
    norm_num

/-- Counterexample to the ceiling bound $k_{\mathrm{opt}} \le \lceil R_{\mathrm{opt}} \rceil$
in Section 4 (`SpaceTimeHybrid.tex`, line 516): for $N_g = 2$, $N_p = 2$, $T_{\mathrm{Fluid}} = 1$,
$T_{\mathrm{Lift}} = 1$, and $T_{\mathrm{HMM}} = 4$, we have $R_{\mathrm{opt}} = 7/8$, so
$k = 1$ satisfies $(k : \mathbb{Z}) \le \lceil R_{\mathrm{opt}} \rceil = 1$, yet
$T_{\mathrm{Parareal}}(k = 1) = 9 > 8 = N_g T_{\mathrm{HMM}}$. -/
theorem ceil_optimalIterRatio_violates_speedup :
    (1 : ℤ) ≤ ⌈pararealOptimalIterRatio 2 2 1 1 4⌉ ∧
      (2 : ℝ) * 4 < pararealIdealRuntime 2 2 1 1 1 4 := by
  have hratio : pararealOptimalIterRatio 2 2 1 1 4 = 7 / 8 := by
    rw [pararealOptimalIterRatio_def]
    norm_num
  have hrun : pararealIdealRuntime 2 2 1 1 1 4 = 9 := by
    rw [pararealIdealRuntime_def]
    norm_num
  constructor
  · rw [hratio]
    have hpos : (0 : ℝ) < 7 / 8 := by norm_num
    exact Int.one_le_ceil_iff.mpr hpos
  · rw [hrun]
    norm_num

end ErrataCounterexamples

end Papers.arxiv_2511_13386
