module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kumar Utkarsh, Daniel M. Abrams,
   "Information Criteria Fail for Dynamical Systems: Sampling Rate and Dimension Dependence",
   arXiv:2511.14931 (v1), https://arxiv.org/abs/2511.14931. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_14931.GaussianAIC
public import Papers.arxiv_2511_14931.SignalVariance

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Multi-Dimensional Exponential Decay Scaling and Crossovers

Formalization under standard Lean axioms of the multi-dimensional AIC model-selection analysis
for $N$-dimensional independent exponential relaxation $x_i(t) = x_i(0)e^{-\lambda t} + \eta_i$
from Section III and Appendix B of `arXiv:2511.14931v1`.

We establish:
1. Per-channel signal mean `channelSignalMean` and empirical variance `channelSignalVariance` on
   arbitrary sample times $t : \mathrm{Fin}\,M \to \mathbb{R}$, quadratic amplitude scaling,
   uniform initial-condition universality, and the stochastic expectation bridge to `dimDeltaAIC`.
2. **Case 1 (Fixed data per dimension, $M$ and $\Delta t$ constant)**: exact critical dimension
   `critDimFixedM`, sharp positivity and sign-change characterizations for `dimDeltaAIC`, and
   continuous-variance specialization via `signalVarianceG`.
3. **Case 2 (Fixed total effort, $M N = C$ and $\Delta t$ constant)**: bridge from `dimDeltaAIC`
   to `dimDeltaAICFixedTotal`, peak gain `case2PeakGain` and mode dimension `case2PeakDim`, sharp
   three-regime positive-root classification (supercritical two-crossover null-decay-null reversal,
   critical single tangent root, and subcritical no-root regime), non-vacuity on the middle-panel
   parameters of the dimension-dependence figure, high-$N$ and repaired low-$N$ asymptotics, and
   formal counterexamples for three statement discrepancies in Case 2.
4. **Case 3 (Combinatorial scaling, $M / N = C$ and $\Delta t$ constant)**: bridge to
   `dimDeltaAICCombinatorial`, implicit square-root crossover equation, unconditional existence and
   uniqueness of the positive crossover `critDimCombinatorial`, strict monotonicity of AIC
   selection across $(0, \infty)$, and unique positive root of the large-$N$ implicit equation.

## Main declarations

- `Papers.arxiv_2511_14931.channelSignalMean`,
  `Papers.arxiv_2511_14931.channelSignalVariance`,
  `Papers.arxiv_2511_14931.channelSignalVariance_eq_sq_mul`,
  `Papers.arxiv_2511_14931.channelSignalVariance_uniform`,
  `Papers.arxiv_2511_14931.expected_profileAIC_diff_uniform_decay`: multi-dimensional signal
  variance and uniform-IC bridge to `dimDeltaAIC`.
- `Papers.arxiv_2511_14931.critDimFixedM`,
  `Papers.arxiv_2511_14931.dimDeltaAIC_eq_zero_iff_fixedM`,
  `Papers.arxiv_2511_14931.dimDeltaAIC_lt_zero_iff_fixedM`,
  `Papers.arxiv_2511_14931.dimDeltaAIC_pos_iff_fixedM`: Case 1 critical dimension and exact
  model-selection characterization.
- `Papers.arxiv_2511_14931.dimDeltaAICFixedTotal`,
  `Papers.arxiv_2511_14931.case2PeakGain`,
  `Papers.arxiv_2511_14931.case2PeakDim`,
  `Papers.arxiv_2511_14931.case2_supercritical_existsUnique`,
  `Papers.arxiv_2511_14931.case2_critical_root_set`,
  `Papers.arxiv_2511_14931.case2_subcritical_pos`,
  `Papers.arxiv_2511_14931.fig3_case2_supercritical`: Case 2 exact three-regime classification
  and figure parameter witness.
- `Papers.arxiv_2511_14931.critDimFixedTotalHigh`,
  `Papers.arxiv_2511_14931.critDimFixedTotalLow`,
  `Papers.arxiv_2511_14931.tendsto_critDimFixedTotalLow_atTop`: Case 2 high-$N$ and repaired
  low-$N$ asymptotic crossover formulas.
- `Papers.arxiv_2511_14931.erratum_section3_case2_counterexample`,
  `Papers.arxiv_2511_14931.erratum_appendixB_lowN_counterexample`,
  `Papers.arxiv_2511_14931.erratum_case2_subcritical_no_roots`: compiling counterexamples for the
  three Case 2 source discrepancies.
- `Papers.arxiv_2511_14931.dimDeltaAICCombinatorial`,
  `Papers.arxiv_2511_14931.existsUnique_pos_root_dimDeltaAICCombinatorial`,
  `Papers.arxiv_2511_14931.critDimCombinatorial`,
  `Papers.arxiv_2511_14931.existsUnique_case3_largeN_implicit_root`: Case 3 unique crossover and
  large-$N$ implicit root existence/uniqueness.

## Source correspondence

From `Utkarsh.tex` (`arXiv:2511.14931v1`):

- Section III `\label{sec:dimdep}`, unnumbered $S_i$ definition and Eq. `\label{eq:dAIC_general}`,
  `\label{fig:dim_dependence_fixeddt}` (lines 153--195): `channelSignalMean`,
  `channelSignalVariance`, `channelSignalVariance_uniform`,
  `expected_profileAIC_diff_uniform_decay`, Case 1--3 formulas, and `fig3_case2_supercritical`.
- Appendix B `\label{app:dimdep}` (lines 308--362): `critDimFixedM`, `dimDeltaAICFixedTotal`,
  `critDimFixedTotalHigh`, `critDimFixedTotalLow`, `dimDeltaAICCombinatorial`,
  `critDimCombinatorial`, and `existsUnique_case3_largeN_implicit_root`.

## Formalization Notes

Three statement discrepancies in `arXiv:2511.14931v1` Section III item 2 and Appendix B Case 2:

1. **Section III item 2 (line 188)**: the stated fixed-point equation
   $N = 2 / [C \ln(1 + S/\sigma^2)]$ leaves $N$ on the left-hand side after substituting $M N = C$;
   setting $\Delta\mathrm{AIC} = 0$ instead forces $2 / [C \ln(1 + S(N)/\sigma^2)] = 1$, which is
   violated at every root on the figure's Case 2 parameters $(1250, 2, 1, 1/10, 8)$ since
   $\Delta\mathrm{AIC}(1) > 0$ (`erratum_section3_case2_counterexample`).
2. **Appendix B Case 2 low-$N$ asymptotic (line 335)**: substituting $g(\alpha) \approx 1/(2\alpha)$
   with $\alpha = \lambda C \Delta t / N$ yields $g(\alpha) \approx N / (2\lambda C \Delta t)$,
   giving $\ln(1 + x_0^2 N / (2\lambda C \Delta t \sigma^2)) = 2/C$ and the repaired crossover
   $N_{\mathrm{crit}}^{(\mathrm{low})} = (2\lambda C \Delta t \sigma^2 / x_0^2)(e^{2/C} - 1)$
   (`critDimFixedTotalLow`), rather than the line-335 formula omitting $N$ inside the logarithm
   (`erratum_appendixB_lowN_counterexample`).
3. **Section III item 2 and Appendix B Case 2 (lines 188 and 347)**: two positive solutions exist
   if and only if the supercritical threshold $2 < C \ln(1 + x_0^2 g(\alpha_*)/\sigma^2)$ holds;
   positive parameters below this threshold admit zero positive crossovers
   (`erratum_case2_subcritical_no_roots`).
-/

public section

namespace Papers.arxiv_2511_14931

/-! ### 1. Multi-Dimensional Channel Variance and Uniform-IC Universality -/

section ChannelVariance

/-- Sample mean $\mu^{\mathrm{(signal)}}_i = M^{-1} \sum_{j=0}^{M-1} x_i(0) e^{-\lambda t_j}$ of
channel `i` over arbitrary sample times `t : Fin M → ℝ`. -/
noncomputable def channelSignalMean {N M : ℕ} (xInit : Fin N → ℝ) (lam : ℝ) (t : Fin M → ℝ)
    (i : Fin N) : ℝ :=
  Statistics.sampleMean (fun j : Fin M ↦ decayTrajectory (xInit i) lam (t j))

/-- Unfolding identity for `channelSignalMean`. -/
lemma channelSignalMean_def {N M : ℕ} (xInit : Fin N → ℝ) (lam : ℝ) (t : Fin M → ℝ)
    (i : Fin N) :
    channelSignalMean xInit lam t i =
      Statistics.sampleMean (fun j : Fin M ↦ decayTrajectory (xInit i) lam (t j)) := by
  rfl

/-- Signal variance $S_i = M^{-1} \sum_{j=0}^{M-1} (x_i(0) e^{-\lambda t_j} -
\mu^{\mathrm{(signal)}}_i)^2$ of channel `i` over arbitrary sample times `t : Fin M → ℝ`. -/
noncomputable def channelSignalVariance {N M : ℕ} (xInit : Fin N → ℝ) (lam : ℝ) (t : Fin M → ℝ)
    (i : Fin N) : ℝ :=
  empiricalVariance (fun j : Fin M ↦ decayTrajectory (xInit i) lam (t j))

/-- Unfolding identity for `channelSignalVariance`. -/
lemma channelSignalVariance_def {N M : ℕ} (xInit : Fin N → ℝ) (lam : ℝ) (t : Fin M → ℝ)
    (i : Fin N) :
    channelSignalVariance xInit lam t i =
      empiricalVariance (fun j : Fin M ↦ decayTrajectory (xInit i) lam (t j)) := by
  rfl

/-- Explicit finite-sum expansion of `channelSignalVariance`. -/
theorem channelSignalVariance_eq_explicit {N M : ℕ} (xInit : Fin N → ℝ) (lam : ℝ)
    (t : Fin M → ℝ) (i : Fin N) :
    channelSignalVariance xInit lam t i =
      (M : ℝ)⁻¹ *
        ∑ j : Fin M,
          (xInit i * Real.exp (-lam * t j) - channelSignalMean xInit lam t i) ^ 2 := by
  rw [channelSignalVariance_def, empiricalVariance_def, Statistics.totalSumSquares_def,
    Fintype.card_fin, div_eq_inv_mul, channelSignalMean_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [decayTrajectory_def]

/-- Amplitude scaling of `channelSignalMean`. -/
lemma channelSignalMean_eq_mul {N M : ℕ} (xInit : Fin N → ℝ) (lam : ℝ) (t : Fin M → ℝ)
    (i : Fin N) :
    channelSignalMean xInit lam t i =
      xInit i * Statistics.sampleMean (fun j : Fin M ↦ Real.exp (-lam * t j)) := by
  have hsmul : (fun j : Fin M ↦ decayTrajectory (xInit i) lam (t j)) =
      xInit i • (fun j : Fin M ↦ Real.exp (-lam * t j)) := by
    ext j; rw [decayTrajectory_def]; rfl
  rw [channelSignalMean_def, hsmul, Statistics.sampleMean_smul]

/-- Quadratic amplitude scaling of per-channel signal variance:
$S_i = x_i(0)^2 \mathrm{Var}[e^{-\lambda t_j}]$. -/
theorem channelSignalVariance_eq_sq_mul {N M : ℕ} (xInit : Fin N → ℝ) (lam : ℝ) (t : Fin M → ℝ)
    (i : Fin N) :
    channelSignalVariance xInit lam t i =
      (xInit i) ^ 2 * empiricalVariance (fun j : Fin M ↦ Real.exp (-lam * t j)) := by
  have hsmul : (fun j : Fin M ↦ decayTrajectory (xInit i) lam (t j)) =
      xInit i • (fun j : Fin M ↦ Real.exp (-lam * t j)) := by
    ext j; rw [decayTrajectory_def]; rfl
  rw [channelSignalVariance_def, hsmul, empiricalVariance_smul]

/-- Uniform initial-condition universality: when $x_i(0) = x_0$ for all channels $i$, every
channel shares the common signal variance $S = x_0^2 \mathrm{Var}[e^{-\lambda t_j}]$. -/
theorem channelSignalVariance_uniform {N M : ℕ} {xInit : Fin N → ℝ} {x₀ : ℝ}
    (huni : ∀ i, xInit i = x₀) (lam : ℝ) (t : Fin M → ℝ) (i : Fin N) :
    channelSignalVariance xInit lam t i =
      x₀ ^ 2 * empiricalVariance (fun j : Fin M ↦ Real.exp (-lam * t j)) := by
  rw [channelSignalVariance_eq_sq_mul, huni i]

/-- Specialization of `channelSignalVariance_uniform` to uniform sampling $t_j = j / f$. -/
lemma channelSignalVariance_uniform_sampledDecay {N M : ℕ} {xInit : Fin N → ℝ} {x₀ : ℝ}
    (huni : ∀ i, xInit i = x₀) (lam f : ℝ) (i : Fin N) :
    channelSignalVariance xInit lam (fun j : Fin M ↦ (j : ℝ) / f) i =
      empiricalVariance (sampledDecay M x₀ lam f) := by
  rw [channelSignalVariance_uniform huni, empiricalVariance_sampledDecay]
  congr 1
  refine congrArg empiricalVariance ?_
  ext j
  rw [sampledDecay_apply, one_mul, mul_div_assoc]

/-- Across $N > 0$ channels with uniform initial conditions $x_i(0) = x_0$, arbitrary sample
times $t : \mathrm{Fin}\,M \to \mathbb{R}$ ($M > 0$), and marginal Gaussian observation noise
$\eta_{i,j} \sim \mathcal{N}(\mu, \sigma^2)$ ($\sigma > 0$), substituting expected residual sums
of squares into the profile AIC difference yields
`dimDeltaAIC N M (x₀ ^ 2 * empiricalVariance (fun j ↦ exp (-lam * t j))) σ`. -/
theorem expected_profileAIC_diff_uniform_decay
    {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure P]
    {N M : ℕ} (hN : 0 < N) (hM : 0 < M) {xInit : Fin N → ℝ} {x₀ : ℝ}
    (huni : ∀ i, xInit i = x₀) (lam : ℝ) (t : Fin M → ℝ)
    {η : Fin N × Fin M → Ω → ℝ} {μ σ : ℝ} (hσ : 0 < σ)
    (hη : ∀ p, ProbabilityTheory.HasLaw (η p)
      (ProbabilityTheory.gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    let s : Fin N × Fin M → ℝ := fun p ↦ decayTrajectory (xInit p.1) lam (t p.2)
    2 * ((3 : ℝ) - 2) -
        (N * M : ℝ) *
          Real.log
            ((∫ ω, Statistics.residualSumSquares (fun p ↦ s p + η p ω)
                (fun _ ↦ Statistics.sampleMean s + μ) ∂P) /
              (∫ ω, Statistics.residualSumSquares (fun p ↦ s p + η p ω)
                (fun p ↦ s p + μ) ∂P)) =
      dimDeltaAIC (N : ℝ) (M : ℝ)
        (x₀ ^ 2 * empiricalVariance (fun j : Fin M ↦ Real.exp (-lam * t j))) σ := by
  let s₀ : Fin M → ℝ := fun j ↦ decayTrajectory x₀ lam (t j)
  have hs_eq : (fun p : Fin N × Fin M ↦ decayTrajectory (xInit p.1) lam (t p.2)) =
      fun p : Fin N × Fin M ↦ s₀ p.2 := by
    ext p; dsimp only [s₀]; rw [huni p.1]
  have hvar : empiricalVariance s₀ =
      x₀ ^ 2 * empiricalVariance (fun j : Fin M ↦ Real.exp (-lam * t j)) := by
    have hs₀_smul : s₀ = x₀ • (fun j : Fin M ↦ Real.exp (-lam * t j)) := by
      ext j; dsimp only [s₀]; rw [decayTrajectory_def]; rfl
    rw [hs₀_smul, empiricalVariance_smul]
  intro s
  have hs_def : s = fun p : Fin N × Fin M ↦ s₀ p.2 := hs_eq
  rw [hs_def, expected_profileAIC_diff_eq_dimDeltaAIC hN hM s₀ hσ hη, hvar]

end ChannelVariance

/-! ### 2. Case 1: Fixed Data Per Dimension (`M` and `dt` constant) -/

section Case1FixedM

/-- Critical dimension $N_{\mathrm{crit}}^{(M)} = \frac{2}{M \ln(1 + S / \sigma^2)}$ for Case 1
(fixed sample count $M$ per dimension and fixed sampling interval $\Delta t$). -/
noncomputable def critDimFixedM (M S σ : ℝ) : ℝ :=
  2 / (M * Real.log (1 + S / σ ^ 2))

/-- Unfolding identity for `critDimFixedM`. -/
lemma critDimFixedM_def (M S σ : ℝ) :
    critDimFixedM M S σ = 2 / (M * Real.log (1 + S / σ ^ 2)) := by
  rfl

private lemma case1_denom_pos {M S σ : ℝ} (hM : 0 < M) (hS : 0 < S) (hσ : 0 < σ) :
    0 < M * Real.log (1 + S / σ ^ 2) := by
  have hratio : 0 < S / σ ^ 2 := div_pos hS (sq_pos_of_pos hσ)
  exact mul_pos hM (Real.log_pos (by linarith))

/-- Strict positivity of `critDimFixedM` for `0 < M`, `0 < S`, and `0 < σ`. -/
theorem critDimFixedM_pos {M S σ : ℝ} (hM : 0 < M) (hS : 0 < S) (hσ : 0 < σ) :
    0 < critDimFixedM M S σ := by
  rw [critDimFixedM_def]
  exact div_pos two_pos (case1_denom_pos hM hS hσ)

/-- Exact root characterization for Case 1: `dimDeltaAIC N M S σ = 0 ↔ N = critDimFixedM M S σ`
for `0 < M`, `0 < S`, and `0 < σ`. -/
theorem dimDeltaAIC_eq_zero_iff_fixedM (N : ℝ) {M S σ : ℝ}
    (hM : 0 < M) (hS : 0 < S) (hσ : 0 < σ) :
    dimDeltaAIC N M S σ = 0 ↔ N = critDimFixedM M S σ := by
  have hden : 0 < M * Real.log (1 + S / σ ^ 2) := case1_denom_pos hM hS hσ
  rw [dimDeltaAIC_def, critDimFixedM_def, mul_assoc, sub_eq_zero, eq_comm, eq_div_iff hden.ne']

/-- Above the Case 1 critical dimension, `dimDeltaAIC N M S σ < 0` (decay model favored):
`dimDeltaAIC N M S σ < 0 ↔ critDimFixedM M S σ < N`. -/
theorem dimDeltaAIC_lt_zero_iff_fixedM (N : ℝ) {M S σ : ℝ}
    (hM : 0 < M) (hS : 0 < S) (hσ : 0 < σ) :
    dimDeltaAIC N M S σ < 0 ↔ critDimFixedM M S σ < N := by
  have hden : 0 < M * Real.log (1 + S / σ ^ 2) := case1_denom_pos hM hS hσ
  rw [dimDeltaAIC_def, critDimFixedM_def, mul_assoc, sub_lt_zero, div_lt_iff₀ hden]

/-- Below the Case 1 critical dimension, `0 < dimDeltaAIC N M S σ` (pure-noise model favored):
`0 < dimDeltaAIC N M S σ ↔ N < critDimFixedM M S σ`. -/
theorem dimDeltaAIC_pos_iff_fixedM (N : ℝ) {M S σ : ℝ}
    (hM : 0 < M) (hS : 0 < S) (hσ : 0 < σ) :
    0 < dimDeltaAIC N M S σ ↔ N < critDimFixedM M S σ := by
  have hden : 0 < M * Real.log (1 + S / σ ^ 2) := case1_denom_pos hM hS hσ
  rw [dimDeltaAIC_def, critDimFixedM_def, mul_assoc, sub_pos, lt_div_iff₀ hden]

/-- Strict positivity of the Case 1 continuous-window signal variance
$S = x_0^2 g(\lambda M \Delta t)$ whenever $x_0 \neq 0$, $\lambda > 0$, $M > 0$, and
$\Delta t > 0$. -/
lemma case1SignalVariance_pos {x₀ lam M dt : ℝ}
    (hx₀ : x₀ ≠ 0) (hlam : 0 < lam) (hM : 0 < M) (hdt : 0 < dt) :
    0 < x₀ ^ 2 * signalVarianceG (lam * M * dt) :=
  mul_pos (sq_pos_of_ne_zero hx₀) (signalVarianceG_pos (mul_pos (mul_pos hlam hM) hdt))

/-- Continuous-variance positivity of `critDimFixedM` with $S = x_0^2 g(\lambda M \Delta t)$. -/
theorem critDimFixedM_continuous_pos {x₀ lam M dt σ : ℝ}
    (hx₀ : x₀ ≠ 0) (hlam : 0 < lam) (hM : 0 < M) (hdt : 0 < dt) (hσ : 0 < σ) :
    0 < critDimFixedM M (x₀ ^ 2 * signalVarianceG (lam * M * dt)) σ :=
  critDimFixedM_pos hM (case1SignalVariance_pos hx₀ hlam hM hdt) hσ

/-- Continuous-variance Case 1 root characterization with $S = x_0^2 g(\lambda M \Delta t)$. -/
theorem dimDeltaAIC_eq_zero_iff_fixedM_continuous (N : ℝ) {x₀ lam M dt σ : ℝ}
    (hx₀ : x₀ ≠ 0) (hlam : 0 < lam) (hM : 0 < M) (hdt : 0 < dt) (hσ : 0 < σ) :
    dimDeltaAIC N M (x₀ ^ 2 * signalVarianceG (lam * M * dt)) σ = 0 ↔
      N = critDimFixedM M (x₀ ^ 2 * signalVarianceG (lam * M * dt)) σ :=
  dimDeltaAIC_eq_zero_iff_fixedM N hM (case1SignalVariance_pos hx₀ hlam hM hdt) hσ

/-- Continuous-variance Case 1 decay-selection characterization with
$S = x_0^2 g(\lambda M \Delta t)$. -/
theorem dimDeltaAIC_lt_zero_iff_fixedM_continuous (N : ℝ) {x₀ lam M dt σ : ℝ}
    (hx₀ : x₀ ≠ 0) (hlam : 0 < lam) (hM : 0 < M) (hdt : 0 < dt) (hσ : 0 < σ) :
    dimDeltaAIC N M (x₀ ^ 2 * signalVarianceG (lam * M * dt)) σ < 0 ↔
      critDimFixedM M (x₀ ^ 2 * signalVarianceG (lam * M * dt)) σ < N :=
  dimDeltaAIC_lt_zero_iff_fixedM N hM (case1SignalVariance_pos hx₀ hlam hM hdt) hσ

/-- Continuous-variance Case 1 noise-selection characterization with
$S = x_0^2 g(\lambda M \Delta t)$. -/
theorem dimDeltaAIC_pos_iff_fixedM_continuous (N : ℝ) {x₀ lam M dt σ : ℝ}
    (hx₀ : x₀ ≠ 0) (hlam : 0 < lam) (hM : 0 < M) (hdt : 0 < dt) (hσ : 0 < σ) :
    0 < dimDeltaAIC N M (x₀ ^ 2 * signalVarianceG (lam * M * dt)) σ ↔
      N < critDimFixedM M (x₀ ^ 2 * signalVarianceG (lam * M * dt)) σ :=
  dimDeltaAIC_pos_iff_fixedM N hM (case1SignalVariance_pos hx₀ hlam hM hdt) hσ

end Case1FixedM

/-! ### 3. Case 2: Fixed Total Effort (`M * N = C` and `dt` constant) -/

section Case2FixedTotal

/-- Case 2 profile AIC difference under fixed total data $M N = C$ and fixed sampling interval
$\Delta t$:
$\Delta\mathrm{AIC}(N) = 2 - C \ln\!\bigl(1 + x_0^2 g(\lambda C \Delta t / N) / \sigma^2\bigr)$. -/
noncomputable def dimDeltaAICFixedTotal (C x₀ lam dt σ N : ℝ) : ℝ :=
  2 - C * Real.log (1 + x₀ ^ 2 * signalVarianceG (lam * C * dt / N) / σ ^ 2)

/-- Unfolding identity for `dimDeltaAICFixedTotal`. -/
lemma dimDeltaAICFixedTotal_def (C x₀ lam dt σ N : ℝ) :
    dimDeltaAICFixedTotal C x₀ lam dt σ N =
      2 - C * Real.log (1 + x₀ ^ 2 * signalVarianceG (lam * C * dt / N) / σ ^ 2) := by
  rfl

/-- Bridge identity connecting `dimDeltaAIC` at $M = C / N$ ($N \neq 0$) to
`dimDeltaAICFixedTotal`. -/
lemma dimDeltaAIC_eq_dimDeltaAICFixedTotal (C x₀ lam dt σ : ℝ) {N : ℝ} (hN : N ≠ 0) :
    dimDeltaAIC N (C / N) (x₀ ^ 2 * signalVarianceG (lam * (C / N) * dt)) σ =
      dimDeltaAICFixedTotal C x₀ lam dt σ N := by
  rw [dimDeltaAIC_def, dimDeltaAICFixedTotal_def, mul_div_cancel₀ C hN]
  have harg : lam * (C / N) * dt = lam * C * dt / N := by ring
  rw [harg]

/-- Maximum log-likelihood evidence gain in Case 2 across all $N > 0$, attained at
$g(\alpha_*) = \mathrm{signalVarianceGMax}$:
$G_{\max} = C \ln(1 + x_0^2 g(\alpha_*) / \sigma^2)$. -/
noncomputable def case2PeakGain (C x₀ σ : ℝ) : ℝ :=
  C * Real.log (1 + x₀ ^ 2 * signalVarianceGMax / σ ^ 2)

/-- Unfolding identity for `case2PeakGain`. -/
lemma case2PeakGain_def (C x₀ σ : ℝ) :
    case2PeakGain C x₀ σ = C * Real.log (1 + x₀ ^ 2 * signalVarianceGMax / σ ^ 2) := by
  rfl

/-- Strict positivity of `case2PeakGain` for `0 < C`, `x₀ ≠ 0`, and `0 < σ`. -/
lemma case2PeakGain_pos {C x₀ σ : ℝ} (hC : 0 < C) (hx₀ : x₀ ≠ 0) (hσ : 0 < σ) :
    0 < case2PeakGain C x₀ σ := by
  have hgmax : 0 < signalVarianceGMax := by linarith [signalVarianceGMax_gt_three_fiftieths]
  have hpos : 0 < x₀ ^ 2 * signalVarianceGMax / σ ^ 2 :=
    div_pos (mul_pos (sq_pos_of_ne_zero hx₀) hgmax) (sq_pos_of_pos hσ)
  rw [case2PeakGain_def]
  exact mul_pos hC (Real.log_pos (by linarith))

/-- Mode dimension $N_* = \lambda C \Delta t / \alpha_*$ at which `dimDeltaAICFixedTotal` attains
its unique global minimum on $(0, \infty)$. -/
noncomputable def case2PeakDim (C lam dt : ℝ) : ℝ :=
  lam * C * dt / signalVarianceGPeak

/-- Unfolding identity for `case2PeakDim`. -/
lemma case2PeakDim_def (C lam dt : ℝ) :
    case2PeakDim C lam dt = lam * C * dt / signalVarianceGPeak := by
  rfl

/-- Strict positivity of `case2PeakDim` for `0 < C`, `0 < lam`, and `0 < dt`. -/
lemma case2PeakDim_pos {C lam dt : ℝ} (hC : 0 < C) (hlam : 0 < lam) (hdt : 0 < dt) :
    0 < case2PeakDim C lam dt := by
  rw [case2PeakDim_def]
  exact div_pos (mul_pos (mul_pos hlam hC) hdt) signalVarianceGPeak_pos

/-- Evaluation of `dimDeltaAICFixedTotal` at the mode dimension `case2PeakDim C lam dt`. -/
lemma dimDeltaAICFixedTotal_at_peakDim {C lam dt : ℝ} (hC : 0 < C) (hlam : 0 < lam)
    (hdt : 0 < dt) (x₀ σ : ℝ) :
    dimDeltaAICFixedTotal C x₀ lam dt σ (case2PeakDim C lam dt) =
      2 - case2PeakGain C x₀ σ := by
  have hnum : lam * C * dt ≠ 0 := (mul_pos (mul_pos hlam hC) hdt).ne'
  have hpeak : signalVarianceGPeak ≠ 0 := signalVarianceGPeak_pos.ne'
  rw [dimDeltaAICFixedTotal_def, case2PeakDim_def, case2PeakGain_def, signalVarianceGMax_def]
  rw [show lam * C * dt / (lam * C * dt / signalVarianceGPeak) = signalVarianceGPeak by
    field_simp [hnum, hpeak]]

private lemma dimDeltaAICFixedTotal_lt_of_g_lt {C x₀ lam dt σ N₁ N₂ : ℝ}
    (hC : 0 < C) (hx₀ : x₀ ≠ 0) (hσ : 0 < σ)
    (hg_nonneg : 0 ≤ signalVarianceG (lam * C * dt / N₂))
    (hg_lt : signalVarianceG (lam * C * dt / N₂) < signalVarianceG (lam * C * dt / N₁)) :
    dimDeltaAICFixedTotal C x₀ lam dt σ N₁ < dimDeltaAICFixedTotal C x₀ lam dt σ N₂ := by
  have harg_pos : 0 < 1 + x₀ ^ 2 * signalVarianceG (lam * C * dt / N₂) / σ ^ 2 := by positivity
  have hcoef : 0 < x₀ ^ 2 / σ ^ 2 := div_pos (sq_pos_of_ne_zero hx₀) (sq_pos_of_pos hσ)
  have hmul : x₀ ^ 2 * signalVarianceG (lam * C * dt / N₂) / σ ^ 2 <
      x₀ ^ 2 * signalVarianceG (lam * C * dt / N₁) / σ ^ 2 := by
    simpa [mul_div_assoc, div_mul_eq_mul_div] using mul_lt_mul_of_pos_left hg_lt hcoef
  have hlog : Real.log (1 + x₀ ^ 2 * signalVarianceG (lam * C * dt / N₂) / σ ^ 2) <
      Real.log (1 + x₀ ^ 2 * signalVarianceG (lam * C * dt / N₁) / σ ^ 2) :=
    Real.log_lt_log harg_pos (by linarith)
  rw [dimDeltaAICFixedTotal_def, dimDeltaAICFixedTotal_def]
  linarith [mul_lt_mul_of_pos_left hlog hC]

/-- `dimDeltaAICFixedTotal` is strictly decreasing on `(0, case2PeakDim C lam dt]`. -/
theorem strictAntiOn_dimDeltaAICFixedTotal_Ioc {C x₀ lam dt σ : ℝ}
    (hC : 0 < C) (hx₀ : x₀ ≠ 0) (hlam : 0 < lam) (hdt : 0 < dt) (hσ : 0 < σ) :
    StrictAntiOn (dimDeltaAICFixedTotal C x₀ lam dt σ) (Set.Ioc 0 (case2PeakDim C lam dt)) := by
  intro N₁ hN₁ N₂ hN₂ hlt
  have hnum_pos : 0 < lam * C * dt := mul_pos (mul_pos hlam hC) hdt
  have hα_lt : lam * C * dt / N₂ < lam * C * dt / N₁ :=
    div_lt_div_of_pos_left hnum_pos hN₁.1 hlt
  have hpeak_le : signalVarianceGPeak ≤ lam * C * dt / N₂ := by
    have hN₂_le := hN₂.2
    rw [case2PeakDim_def] at hN₂_le
    rw [le_div_iff₀ hN₂.1]
    calc
      signalVarianceGPeak * N₂ ≤ signalVarianceGPeak * (lam * C * dt / signalVarianceGPeak) :=
        mul_le_mul_of_nonneg_left hN₂_le signalVarianceGPeak_pos.le
      _ = lam * C * dt := mul_div_cancel₀ _ signalVarianceGPeak_pos.ne'
  have hg_lt := strictAntiOn_signalVarianceG_Ici (Set.mem_Ici.mpr hpeak_le)
    (Set.mem_Ici.mpr (hpeak_le.trans hα_lt.le)) hα_lt
  exact dimDeltaAICFixedTotal_lt_of_g_lt hC hx₀ hσ
    (signalVarianceG_nonneg (div_nonneg hnum_pos.le hN₁.1.le)) hg_lt

/-- `dimDeltaAICFixedTotal` is strictly increasing on `[case2PeakDim C lam dt, ∞)`. -/
theorem strictMonoOn_dimDeltaAICFixedTotal_Ici {C x₀ lam dt σ : ℝ}
    (hC : 0 < C) (hx₀ : x₀ ≠ 0) (hlam : 0 < lam) (hdt : 0 < dt) (hσ : 0 < σ) :
    StrictMonoOn (dimDeltaAICFixedTotal C x₀ lam dt σ) (Set.Ici (case2PeakDim C lam dt)) := by
  intro N₁ hN₁ N₂ hN₂ hlt
  have hN₁_pos : 0 < N₁ := (case2PeakDim_pos hC hlam hdt).trans_le hN₁
  have hN₂_pos : 0 < N₂ := hN₁_pos.trans hlt
  have hnum_pos : 0 < lam * C * dt := mul_pos (mul_pos hlam hC) hdt
  have hα_lt : lam * C * dt / N₂ < lam * C * dt / N₁ :=
    div_lt_div_of_pos_left hnum_pos hN₁_pos hlt
  have hα₂_nonneg : 0 ≤ lam * C * dt / N₂ := div_nonneg hnum_pos.le hN₂_pos.le
  have hα₁_le : lam * C * dt / N₁ ≤ signalVarianceGPeak := by
    have hN₁_ge : case2PeakDim C lam dt ≤ N₁ := hN₁
    rw [case2PeakDim_def] at hN₁_ge
    rw [div_le_iff₀ hN₁_pos]
    calc
      lam * C * dt = signalVarianceGPeak * (lam * C * dt / signalVarianceGPeak) :=
        (mul_div_cancel₀ _ signalVarianceGPeak_pos.ne').symm
      _ ≤ signalVarianceGPeak * N₁ := mul_le_mul_of_nonneg_left hN₁_ge signalVarianceGPeak_pos.le
  have hg_lt := strictMonoOn_signalVarianceG_Icc ⟨hα₂_nonneg, hα_lt.le.trans hα₁_le⟩
    ⟨hα₂_nonneg.trans hα_lt.le, hα₁_le⟩ hα_lt
  exact dimDeltaAICFixedTotal_lt_of_g_lt hC hx₀ hσ (signalVarianceG_nonneg hα₂_nonneg) hg_lt

/-- Strict global minimum property on `(0, ∞)`: `dimDeltaAICFixedTotal` achieves a strict global
minimum at `case2PeakDim C lam dt`. -/
lemma dimDeltaAICFixedTotal_peakDim_lt {C x₀ lam dt σ N : ℝ}
    (hC : 0 < C) (hx₀ : x₀ ≠ 0) (hlam : 0 < lam) (hdt : 0 < dt) (hσ : 0 < σ)
    (hN : 0 < N) (hne : N ≠ case2PeakDim C lam dt) :
    dimDeltaAICFixedTotal C x₀ lam dt σ (case2PeakDim C lam dt) <
      dimDeltaAICFixedTotal C x₀ lam dt σ N := by
  have hpeak_pos : 0 < case2PeakDim C lam dt := case2PeakDim_pos hC hlam hdt
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact strictAntiOn_dimDeltaAICFixedTotal_Ioc hC hx₀ hlam hdt hσ
      ⟨hN, hlt.le⟩ ⟨hpeak_pos, le_rfl⟩ hlt
  · exact strictMonoOn_dimDeltaAICFixedTotal_Ici hC hx₀ hlam hdt hσ
      (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hgt.le) hgt

private lemma continuousOn_dimDeltaAICFixedTotal (C x₀ lam dt σ : ℝ)
    (hC : 0 < C) (hlam : 0 < lam) (hdt : 0 < dt) (hσ : 0 < σ) :
    ContinuousOn (dimDeltaAICFixedTotal C x₀ lam dt σ) (Set.Ioi 0) := by
  have hrew : dimDeltaAICFixedTotal C x₀ lam dt σ =
      fun N ↦ 2 - C * Real.log (1 + x₀ ^ 2 * signalVarianceG (lam * C * dt / N) / σ ^ 2) := by
    ext N; exact dimDeltaAICFixedTotal_def C x₀ lam dt σ N
  rw [hrew]
  refine ContinuousOn.sub continuousOn_const (ContinuousOn.mul continuousOn_const ?_)
  refine ContinuousOn.log ?_ ?_
  · refine ContinuousOn.add continuousOn_const (ContinuousOn.div ?_ continuousOn_const ?_)
    · exact ContinuousOn.mul continuousOn_const (continuous_signalVarianceG.comp_continuousOn
        (ContinuousOn.div continuousOn_const continuousOn_id fun _ hN ↦ ne_of_gt hN))
    · exact fun _ _ ↦ pow_ne_zero 2 hσ.ne'
  · intro N hN
    have hgn : 0 ≤ signalVarianceG (lam * C * dt / N) :=
      signalVarianceG_nonneg (div_nonneg (mul_pos (mul_pos hlam hC) hdt).le (le_of_lt hN))
    positivity

private lemma tendsto_dimDeltaAICFixedTotal_of_tendsto_g {F : Filter ℝ} (C x₀ lam dt σ : ℝ)
    (hg : Filter.Tendsto (fun N : ℝ ↦ signalVarianceG (lam * C * dt / N)) F (nhds 0)) :
    Filter.Tendsto (dimDeltaAICFixedTotal C x₀ lam dt σ) F (nhds 2) := by
  have hinner : Filter.Tendsto
      (fun N : ℝ ↦ 1 + x₀ ^ 2 * signalVarianceG (lam * C * dt / N) / σ ^ 2) F (nhds 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add
      (((tendsto_const_nhds (x := x₀ ^ 2)).mul hg).div_const (σ ^ 2))
    rwa [mul_zero, zero_div, add_zero] at h
  have hlog : Filter.Tendsto
      (fun N : ℝ ↦ Real.log (1 + x₀ ^ 2 * signalVarianceG (lam * C * dt / N) / σ ^ 2))
      F (nhds 0) := by
    have h := (Real.continuousAt_log one_ne_zero).tendsto.comp hinner
    change Filter.Tendsto
      (fun N : ℝ ↦ Real.log (1 + x₀ ^ 2 * signalVarianceG (lam * C * dt / N) / σ ^ 2))
      F (nhds (Real.log 1)) at h
    rwa [Real.log_one] at h
  have hsub := (tendsto_const_nhds (x := (2 : ℝ))).sub ((tendsto_const_nhds (x := C)).mul hlog)
  rw [mul_zero, sub_zero] at hsub
  exact hsub.congr fun N ↦ (dimDeltaAICFixedTotal_def C x₀ lam dt σ N).symm

/-- As $N \to 0^+$, `dimDeltaAICFixedTotal C x₀ lam dt σ N → 2`. -/
theorem tendsto_dimDeltaAICFixedTotal_nhdsGT_zero {C x₀ lam dt σ : ℝ}
    (hC : 0 < C) (hlam : 0 < lam) (hdt : 0 < dt) :
    Filter.Tendsto (dimDeltaAICFixedTotal C x₀ lam dt σ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) := by
  have hnum : 0 < lam * C * dt := mul_pos (mul_pos hlam hC) hdt
  have harg : Filter.Tendsto (fun N : ℝ ↦ lam * C * dt / N)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
    (Filter.Tendsto.const_mul_atTop hnum tendsto_inv_nhdsGT_zero).congr
      fun N ↦ (div_eq_mul_inv (lam * C * dt) N).symm
  exact tendsto_dimDeltaAICFixedTotal_of_tendsto_g C x₀ lam dt σ
    (tendsto_signalVarianceG_atTop.comp harg)

/-- As $N \to +\infty$, `dimDeltaAICFixedTotal C x₀ lam dt σ N → 2`. -/
theorem tendsto_dimDeltaAICFixedTotal_atTop (C x₀ lam dt σ : ℝ) :
    Filter.Tendsto (dimDeltaAICFixedTotal C x₀ lam dt σ) Filter.atTop (nhds 2) := by
  have harg : Filter.Tendsto (fun N : ℝ ↦ lam * C * dt / N) Filter.atTop (nhds 0) := by
    have h := ((tendsto_const_nhds (x := lam * C * dt)).mul tendsto_inv_atTop_zero).congr
      fun N ↦ (div_eq_mul_inv (lam * C * dt) N).symm
    rwa [mul_zero] at h
  have hg : Filter.Tendsto (fun N : ℝ ↦ signalVarianceG (lam * C * dt / N))
      Filter.atTop (nhds 0) := by
    have h := (continuous_signalVarianceG.continuousAt (x := 0)).tendsto.comp harg
    change Filter.Tendsto (fun N : ℝ ↦ signalVarianceG (lam * C * dt / N))
      Filter.atTop (nhds (signalVarianceG 0)) at h
    rwa [signalVarianceG_zero] at h
  exact tendsto_dimDeltaAICFixedTotal_of_tendsto_g C x₀ lam dt σ hg

/-- **Case 2 Supercritical Regime (`2 < case2PeakGain C x₀ σ`)**: there exist unique positive
crossover dimensions `Nlow < case2PeakDim C lam dt < Nhigh` such that the positive zero set of
`dimDeltaAICFixedTotal` is `{Nlow, Nhigh}`, the decay model is favored strictly inside
`(Nlow, Nhigh)`, and pure noise is favored both below `Nlow` and above `Nhigh`. -/
theorem case2_supercritical_existsUnique {C x₀ lam dt σ : ℝ}
    (hC : 0 < C) (hx₀ : x₀ ≠ 0) (hlam : 0 < lam) (hdt : 0 < dt) (hσ : 0 < σ)
    (hsup : 2 < case2PeakGain C x₀ σ) :
    ∃! p : ℝ × ℝ,
      0 < p.1 ∧ p.1 < case2PeakDim C lam dt ∧ case2PeakDim C lam dt < p.2 ∧
      {N : ℝ | 0 < N ∧ dimDeltaAICFixedTotal C x₀ lam dt σ N = 0} = {p.1, p.2} ∧
      (∀ {N : ℝ}, 0 < N →
        (dimDeltaAICFixedTotal C x₀ lam dt σ N < 0 ↔ N ∈ Set.Ioo p.1 p.2)) ∧
      (∀ {N : ℝ}, 0 < N →
        (0 < dimDeltaAICFixedTotal C x₀ lam dt σ N ↔ N < p.1 ∨ p.2 < N)) := by
  let F := dimDeltaAICFixedTotal C x₀ lam dt σ
  let Nstar := case2PeakDim C lam dt
  have hNstar_pos : 0 < Nstar := case2PeakDim_pos hC hlam hdt
  have hFstar_neg : F Nstar < 0 := by
    dsimp only [F, Nstar]; rw [dimDeltaAICFixedTotal_at_peakDim hC hlam hdt]; linarith
  have hcont := continuousOn_dimDeltaAICFixedTotal C x₀ lam dt σ hC hlam hdt hσ
  have hanti := strictAntiOn_dimDeltaAICFixedTotal_Ioc hC hx₀ hlam hdt hσ
  have hmono := strictMonoOn_dimDeltaAICFixedTotal_Ici hC hx₀ hlam hdt hσ
  have ht0 := tendsto_dimDeltaAICFixedTotal_nhdsGT_zero (x₀ := x₀) (σ := σ) hC hlam hdt
  have hev0 : ∀ᶠ N in nhdsWithin 0 (Set.Ioi 0), 1 < F N ∧ N < Nstar :=
    (ht0.eventually (eventually_gt_nhds (by norm_num : (1 : ℝ) < 2))).and
      (nhdsWithin_le_nhds (eventually_lt_nhds hNstar_pos))
  obtain ⟨Na, hNa_gt, hFa_gt, hNa_lt⟩ : ∃ Na, 0 < Na ∧ 1 < F Na ∧ Na < Nstar := by
    obtain ⟨δ, hδ_pos, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hev0
    let Na := min (δ / 2) (Nstar / 2)
    have hNa_pos : 0 < Na := lt_min (half_pos hδ_pos) (half_pos hNstar_pos)
    have hNa_ball : Na ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hNa_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
    exact ⟨Na, hNa_pos, hsub ⟨hNa_ball, hNa_pos⟩⟩
  obtain ⟨Nlow, hNlow_mem, hFNlow⟩ := intermediate_value_Icc' hNa_lt.le
    (hcont.mono (fun _ hx ↦ hNa_gt.trans_le hx.1)) ⟨hFstar_neg.le, by linarith⟩
  have hNlow_pos : 0 < Nlow := hNa_gt.trans_le hNlow_mem.1
  have hNlow_lt : Nlow < Nstar :=
    lt_of_le_of_ne hNlow_mem.2 fun heq ↦ hFstar_neg.ne (heq ▸ hFNlow)
  have htat := tendsto_dimDeltaAICFixedTotal_atTop C x₀ lam dt σ
  obtain ⟨Nb, hFb_gt, hNb_gt⟩ : ∃ Nb, 1 < F Nb ∧ Nstar < Nb :=
    ((htat.eventually (eventually_gt_nhds (by norm_num : (1 : ℝ) < 2))).and
      (Filter.eventually_gt_atTop Nstar)).exists
  obtain ⟨Nhigh, hNhigh_mem, hFNhigh⟩ := intermediate_value_Icc hNb_gt.le
    (hcont.mono (fun _ hx ↦ hNstar_pos.trans_le hx.1)) ⟨hFstar_neg.le, by linarith⟩
  have hNstar_lt : Nstar < Nhigh :=
    lt_of_le_of_ne hNhigh_mem.1 fun heq ↦ hFstar_neg.ne (heq.symm ▸ hFNhigh)
  have hlt_low : ∀ {N : ℝ}, 0 < N → N < Nlow → 0 < F N := fun hN hlt ↦
    hFNlow ▸ hanti ⟨hN, hlt.le.trans hNlow_lt.le⟩ ⟨hNlow_pos, hNlow_lt.le⟩ hlt
  have hneg_Ioo : ∀ {N : ℝ}, N ∈ Set.Ioo Nlow Nhigh → F N < 0 := by
    intro N hN
    by_cases hle : N ≤ Nstar
    · exact hFNlow ▸ hanti ⟨hNlow_pos, hNlow_lt.le⟩ ⟨hNlow_pos.trans hN.1, hle⟩ hN.1
    · push Not at hle
      exact hFNhigh ▸ hmono (Set.mem_Ici.mpr hle.le) (Set.mem_Ici.mpr hNstar_lt.le) hN.2
  have hgt_high : ∀ {N : ℝ}, Nhigh < N → 0 < F N := fun hlt ↦
    hFNhigh ▸ hmono (Set.mem_Ici.mpr hNstar_lt.le)
      (Set.mem_Ici.mpr (hNstar_lt.le.trans hlt.le)) hlt
  have hroot_set : {N : ℝ | 0 < N ∧ F N = 0} = {Nlow, Nhigh} := by
    ext N
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hN_pos, hFN⟩ ↦ ?_, ?_⟩
    · rcases lt_trichotomy N Nlow with h1 | rfl | h1
      · exact absurd hFN (hlt_low hN_pos h1).ne'
      · exact Or.inl rfl
      · rcases lt_trichotomy N Nhigh with h2 | rfl | h2
        · exact absurd hFN (hneg_Ioo ⟨h1, h2⟩).ne
        · exact Or.inr rfl
        · exact absurd hFN (hgt_high h2).ne'
    · rintro (rfl | rfl)
      · exact ⟨hNlow_pos, hFNlow⟩
      · exact ⟨hNstar_pos.trans hNstar_lt, hFNhigh⟩
  have hneg_iff : ∀ {N : ℝ}, 0 < N → (F N < 0 ↔ N ∈ Set.Ioo Nlow Nhigh) := by
    intro N hN_pos
    refine ⟨fun hFN ↦ ?_, hneg_Ioo⟩
    rcases lt_trichotomy N Nlow with h1 | rfl | h1
    · exact absurd (hlt_low hN_pos h1) (not_lt.mpr hFN.le)
    · exact absurd hFN (by linarith)
    · rcases lt_trichotomy N Nhigh with h2 | rfl | h2
      · exact ⟨h1, h2⟩
      · exact absurd hFN (by linarith)
      · exact absurd (hgt_high h2) (not_lt.mpr hFN.le)
  have hpos_iff : ∀ {N : ℝ}, 0 < N → (0 < F N ↔ N < Nlow ∨ Nhigh < N) := by
    intro N hN_pos
    refine ⟨fun hFN ↦ ?_, fun h ↦ h.elim (hlt_low hN_pos) hgt_high⟩
    rcases lt_trichotomy N Nlow with h1 | rfl | h1
    · exact Or.inl h1
    · exact absurd hFN (by linarith)
    · rcases lt_trichotomy N Nhigh with h2 | rfl | h2
      · exact absurd (hneg_Ioo ⟨h1, h2⟩) (not_lt.mpr hFN.le)
      · exact absurd hFN (by linarith)
      · exact Or.inr h2
  refine ⟨(Nlow, Nhigh), ⟨hNlow_pos, hNlow_lt, hNstar_lt, hroot_set, hneg_iff, hpos_iff⟩, ?_⟩
  rintro ⟨N₁, N₂⟩ ⟨_, hN₁_lt, _, hset2, _, _⟩
  have heq_sets : ({N₁, N₂} : Set ℝ) = {Nlow, Nhigh} := hset2.symm.trans hroot_set
  have h1_mem : N₁ ∈ ({Nlow, Nhigh} : Set ℝ) := by rw [← heq_sets]; simp
  have h2_mem : N₂ ∈ ({Nlow, Nhigh} : Set ℝ) := by rw [← heq_sets]; simp
  have hhigh_mem : Nhigh ∈ ({N₁, N₂} : Set ℝ) := by rw [heq_sets]; simp
  rcases h1_mem with rfl | rfl <;> rcases h2_mem with rfl | rfl
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_self] at hhigh_mem
    linarith
  · rfl
  · exact absurd hN₁_lt (not_lt.mpr hNstar_lt.le)
  · exact absurd hN₁_lt (not_lt.mpr hNstar_lt.le)

/-- **Case 2 Critical Regime (`case2PeakGain C x₀ σ = 2`)**: `case2PeakDim C lam dt` is the unique
positive root of `dimDeltaAICFixedTotal`, and `dimDeltaAICFixedTotal` is strictly positive
everywhere else on `(0, ∞)`. -/
theorem case2_critical_root_set {C x₀ lam dt σ : ℝ}
    (hC : 0 < C) (hx₀ : x₀ ≠ 0) (hlam : 0 < lam) (hdt : 0 < dt) (hσ : 0 < σ)
    (hcrit : case2PeakGain C x₀ σ = 2) :
    {N : ℝ | 0 < N ∧ dimDeltaAICFixedTotal C x₀ lam dt σ N = 0} = {case2PeakDim C lam dt} := by
  have hpeak_pos : 0 < case2PeakDim C lam dt := case2PeakDim_pos hC hlam hdt
  have hzero : dimDeltaAICFixedTotal C x₀ lam dt σ (case2PeakDim C lam dt) = 0 := by
    rw [dimDeltaAICFixedTotal_at_peakDim hC hlam hdt, hcrit, sub_self]
  ext N
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hN_pos, hFN⟩
    by_contra hne
    have hlt := dimDeltaAICFixedTotal_peakDim_lt hC hx₀ hlam hdt hσ hN_pos hne
    linarith
  · rintro rfl
    exact ⟨hpeak_pos, hzero⟩

/-- Away from `case2PeakDim C lam dt`, `dimDeltaAICFixedTotal` is strictly positive in the
critical regime. -/
theorem case2_critical_pos_of_ne {C x₀ lam dt σ N : ℝ}
    (hC : 0 < C) (hx₀ : x₀ ≠ 0) (hlam : 0 < lam) (hdt : 0 < dt) (hσ : 0 < σ)
    (hcrit : case2PeakGain C x₀ σ = 2) (hN : 0 < N) (hne : N ≠ case2PeakDim C lam dt) :
    0 < dimDeltaAICFixedTotal C x₀ lam dt σ N := by
  have hlt := dimDeltaAICFixedTotal_peakDim_lt hC hx₀ hlam hdt hσ hN hne
  rw [dimDeltaAICFixedTotal_at_peakDim hC hlam hdt, hcrit, sub_self] at hlt
  exact hlt

/-- **Case 2 Subcritical Regime (`case2PeakGain C x₀ σ < 2`)**: `dimDeltaAICFixedTotal` is
strictly positive for every `N > 0` (the pure-noise model is always favored). -/
theorem case2_subcritical_pos {C x₀ lam dt σ : ℝ}
    (hC : 0 < C) (hx₀ : x₀ ≠ 0) (hlam : 0 < lam) (hdt : 0 < dt) (hσ : 0 < σ)
    (hsub : case2PeakGain C x₀ σ < 2) :
    ∀ {N : ℝ}, 0 < N → 0 < dimDeltaAICFixedTotal C x₀ lam dt σ N := by
  intro N hN
  have hpeak : 0 < dimDeltaAICFixedTotal C x₀ lam dt σ (case2PeakDim C lam dt) := by
    rw [dimDeltaAICFixedTotal_at_peakDim hC hlam hdt]; linarith
  by_cases hne : N = case2PeakDim C lam dt
  · simpa [hne] using hpeak
  · exact hpeak.trans (dimDeltaAICFixedTotal_peakDim_lt hC hx₀ hlam hdt hσ hN hne)

/-- In the subcritical Case 2 regime, the positive root set of `dimDeltaAICFixedTotal` is empty. -/
theorem case2_subcritical_root_set {C x₀ lam dt σ : ℝ}
    (hC : 0 < C) (hx₀ : x₀ ≠ 0) (hlam : 0 < lam) (hdt : 0 < dt) (hσ : 0 < σ)
    (hsub : case2PeakGain C x₀ σ < 2) :
    {N : ℝ | 0 < N ∧ dimDeltaAICFixedTotal C x₀ lam dt σ N = 0} = ∅ := by
  ext N
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hN, hzero⟩
  exact (case2_subcritical_pos hC hx₀ hlam hdt hσ hsub hN).ne' hzero

/-- Non-vacuity witness on the middle-panel Case 2 parameters ($C = 1250$, $x_0 = 2$,
$\sigma = 8$): the peak evidence gain exceeds $2$. -/
theorem fig3_case2_supercritical : 2 < case2PeakGain 1250 2 8 := by
  have hgmax : (3 : ℝ) / 50 < signalVarianceGMax := signalVarianceGMax_gt_three_fiftieths
  have harg : (803 : ℝ) / 800 < 1 + (2 : ℝ) ^ 2 * signalVarianceGMax / (8 : ℝ) ^ 2 := by
    linarith
  have hexp_le : Real.exp (3 / 803) ≤ 803 / 800 := by
    have h1 : (800 : ℝ) / 803 ≤ Real.exp (-3 / 803) := by
      have ha := Real.add_one_le_exp (-3 / 803)
      linarith
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 800 / 803) h1
    rw [← Real.exp_neg] at hinv
    simpa [show -(-3 / 803 : ℝ) = 3 / 803 by norm_num, inv_div] using hinv
  have hlog_ge : (3 : ℝ) / 803 ≤ Real.log (803 / 800) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hexp_le
  have hlog_lt := Real.log_lt_log (by norm_num) harg
  rw [case2PeakGain_def]
  nlinarith

/-- Intended-domain corollary: on the full middle-panel parameters
$(C, x_0, \lambda, \Delta t, \sigma) = (1250, 2, 1, 1/10, 8)$, Case 2 exhibits a unique pair of
distinct positive crossovers `0 < Nlow < case2PeakDim 1250 1 (1/10) < Nhigh` with the
null-to-decay-to-null reversal. -/
theorem fig3_case2_two_crossovers :
    ∃! p : ℝ × ℝ,
      0 < p.1 ∧ p.1 < case2PeakDim 1250 1 (1 / 10) ∧
      case2PeakDim 1250 1 (1 / 10) < p.2 ∧
      {N : ℝ | 0 < N ∧ dimDeltaAICFixedTotal 1250 2 1 (1 / 10) 8 N = 0} = {p.1, p.2} ∧
      (∀ {N : ℝ}, 0 < N →
        (dimDeltaAICFixedTotal 1250 2 1 (1 / 10) 8 N < 0 ↔ N ∈ Set.Ioo p.1 p.2)) ∧
      (∀ {N : ℝ}, 0 < N →
        (0 < dimDeltaAICFixedTotal 1250 2 1 (1 / 10) 8 N ↔ N < p.1 ∨ p.2 < N)) :=
  case2_supercritical_existsUnique (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) fig3_case2_supercritical

/-! #### Case 2 High-N and Repaired Low-N Asymptotics -/

/-- Case 2 high-$N$ asymptotic crossover formula obtained from $g(\alpha) \approx \alpha^2 / 12$
and $\ln(1 + u) \approx u$, using `|x₀|` for sign generality. -/
noncomputable def critDimFixedTotalHigh (C x₀ lam dt σ : ℝ) : ℝ :=
  (lam * C * dt * |x₀| / (2 * Real.sqrt 6 * σ)) * Real.sqrt C

/-- Unfolding identity for `critDimFixedTotalHigh`. -/
lemma critDimFixedTotalHigh_def (C x₀ lam dt σ : ℝ) :
    critDimFixedTotalHigh C x₀ lam dt σ =
      (lam * C * dt * |x₀| / (2 * Real.sqrt 6 * σ)) * Real.sqrt C := by
  rfl

/-- For `0 < x₀`, `critDimFixedTotalHigh` reduces verbatim to the Appendix B expression
$\frac{\lambda C \Delta t \, x_0}{2 \sqrt{6} \sigma} \sqrt{C}$. -/
lemma critDimFixedTotalHigh_of_pos (C : ℝ) {x₀ : ℝ} (hx₀ : 0 < x₀) (lam dt σ : ℝ) :
    critDimFixedTotalHigh C x₀ lam dt σ =
      (lam * C * dt * x₀ / (2 * Real.sqrt 6 * σ)) * Real.sqrt C := by
  rw [critDimFixedTotalHigh_def, abs_of_pos hx₀]

/-- Strict positivity of `critDimFixedTotalHigh` for positive parameters and `x₀ ≠ 0`. -/
lemma critDimFixedTotalHigh_pos {C x₀ lam dt σ : ℝ}
    (hC : 0 < C) (hx₀ : x₀ ≠ 0) (hlam : 0 < lam) (hdt : 0 < dt) (hσ : 0 < σ) :
    0 < critDimFixedTotalHigh C x₀ lam dt σ := by
  rw [critDimFixedTotalHigh_def]
  have habs : 0 < |x₀| := abs_pos.mpr hx₀
  have hsqrt6 : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrtC : 0 < Real.sqrt C := Real.sqrt_pos.mpr hC
  positivity

/-- Exact positive root characterization of the Case 2 high-$N$ asymptotic equation
$2 - \frac{C x_0^2 (\lambda C \Delta t)^2}{12 \sigma^2 N^2} = 0$. -/
theorem case2_highN_asymptotic_eq_zero_iff {C x₀ lam dt σ N : ℝ}
    (hC : 0 < C) (hx₀ : x₀ ≠ 0) (hlam : 0 < lam) (hdt : 0 < dt) (hσ : 0 < σ) (hN : 0 < N) :
    2 - C * x₀ ^ 2 * (lam * C * dt) ^ 2 / (12 * σ ^ 2 * N ^ 2) = 0 ↔
      N = critDimFixedTotalHigh C x₀ lam dt σ := by
  have hhigh_pos := critDimFixedTotalHigh_pos hC hx₀ hlam hdt hσ
  have hhigh_sq : (critDimFixedTotalHigh C x₀ lam dt σ) ^ 2 =
      C * x₀ ^ 2 * (lam * C * dt) ^ 2 / (24 * σ ^ 2) := by
    rw [critDimFixedTotalHigh_def]
    simp only [mul_pow, div_pow, sq_abs, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6),
      Real.sq_sqrt hC.le]
    field_simp [hσ.ne']
    ring
  have hden : 12 * σ ^ 2 * N ^ 2 ≠ 0 := by positivity
  constructor
  · intro hzero
    have hnum : C * x₀ ^ 2 * (lam * C * dt) ^ 2 = 2 * (12 * σ ^ 2 * N ^ 2) :=
      (div_eq_iff hden).mp (by linarith)
    have hsq_eq : N ^ 2 = (critDimFixedTotalHigh C x₀ lam dt σ) ^ 2 := by
      rw [hhigh_sq]; field_simp [hσ.ne']; linarith
    have habs : |N| = |critDimFixedTotalHigh C x₀ lam dt σ| := by
      simpa [Real.sqrt_sq_eq_abs] using congrArg Real.sqrt hsq_eq
    rwa [abs_of_pos hN, abs_of_pos hhigh_pos] at habs
  · intro hEq
    rw [hEq]
    have hnum : C * x₀ ^ 2 * (lam * C * dt) ^ 2 =
        24 * σ ^ 2 * (critDimFixedTotalHigh C x₀ lam dt σ) ^ 2 := by
      rw [hhigh_sq]; field_simp [hσ.ne']
    rw [hnum]
    have hdiv : 24 * σ ^ 2 * (critDimFixedTotalHigh C x₀ lam dt σ) ^ 2 /
        (12 * σ ^ 2 * (critDimFixedTotalHigh C x₀ lam dt σ) ^ 2) = 2 := by
      field_simp [hσ.ne', hhigh_pos.ne']
      norm_num
    linarith

/-- Repaired Case 2 low-$N$ asymptotic crossover formula obtained by substituting
$g(\alpha) \approx 1 / (2\alpha)$ with $\alpha = \lambda C \Delta t / N$ into
$2 - C \ln(1 + x_0^2 g(\alpha) / \sigma^2) = 0$. -/
noncomputable def critDimFixedTotalLow (C x₀ lam dt σ : ℝ) : ℝ :=
  (2 * lam * C * dt * σ ^ 2 / x₀ ^ 2) * (Real.exp (2 / C) - 1)

/-- Unfolding identity for `critDimFixedTotalLow`. -/
lemma critDimFixedTotalLow_def (C x₀ lam dt σ : ℝ) :
    critDimFixedTotalLow C x₀ lam dt σ =
      (2 * lam * C * dt * σ ^ 2 / x₀ ^ 2) * (Real.exp (2 / C) - 1) := by
  rfl

/-- Strict positivity of `critDimFixedTotalLow` for positive parameters and `x₀ ≠ 0`. -/
lemma critDimFixedTotalLow_pos {C x₀ lam dt σ : ℝ}
    (hC : 0 < C) (hx₀ : x₀ ≠ 0) (hlam : 0 < lam) (hdt : 0 < dt) (hσ : 0 < σ) :
    0 < critDimFixedTotalLow C x₀ lam dt σ := by
  rw [critDimFixedTotalLow_def]
  have hexp : 1 < Real.exp (2 / C) := Real.one_lt_exp_iff.mpr (div_pos two_pos hC)
  exact mul_pos (div_pos (by positivity) (sq_pos_of_ne_zero hx₀)) (sub_pos.mpr hexp)

/-- Exact positive root characterization of the repaired Case 2 low-$N$ asymptotic equation
$2 - C \ln(1 + x_0^2 N / (2\lambda C \Delta t \sigma^2)) = 0$ for `0 < N` (guarding against
negative arguments to `Real.log`). -/
theorem case2_lowN_asymptotic_eq_zero_iff {C x₀ lam dt σ N : ℝ}
    (hC : 0 < C) (hx₀ : x₀ ≠ 0) (hlam : 0 < lam) (hdt : 0 < dt) (hσ : 0 < σ) (hN : 0 < N) :
    2 - C * Real.log (1 + x₀ ^ 2 * N / (2 * lam * C * dt * σ ^ 2)) = 0 ↔
      N = critDimFixedTotalLow C x₀ lam dt σ := by
  have hden_pos : 0 < 2 * lam * C * dt * σ ^ 2 := by positivity
  have harg_pos : 0 < 1 + x₀ ^ 2 * N / (2 * lam * C * dt * σ ^ 2) := by positivity
  constructor
  · intro hzero
    have hlog : Real.log (1 + x₀ ^ 2 * N / (2 * lam * C * dt * σ ^ 2)) = 2 / C :=
      (eq_div_iff hC.ne').mpr (by linarith)
    have hexp : 1 + x₀ ^ 2 * N / (2 * lam * C * dt * σ ^ 2) = Real.exp (2 / C) := by
      simpa [Real.exp_log harg_pos] using congrArg Real.exp hlog
    rw [critDimFixedTotalLow_def]
    have hratio : x₀ ^ 2 * N / (2 * lam * C * dt * σ ^ 2) = Real.exp (2 / C) - 1 := by linarith
    field_simp [hx₀, hden_pos.ne']
    field_simp [hden_pos.ne'] at hratio
    linarith
  · intro hEq
    rw [hEq, critDimFixedTotalLow_def]
    have hcancel : 1 + x₀ ^ 2 * ((2 * lam * C * dt * σ ^ 2 / x₀ ^ 2) *
        (Real.exp (2 / C) - 1)) / (2 * lam * C * dt * σ ^ 2) = Real.exp (2 / C) := by
      field_simp [hx₀, hden_pos.ne']; ring
    rw [hcancel, Real.log_exp]
    field_simp [hC.ne']
    ring

/-- Large-$C$ limit of the repaired Case 2 low-$N$ asymptotic crossover for $x_0 \neq 0$:
$\lim_{C \to \infty} N_{\mathrm{crit}}^{(\mathrm{low})}(C) =
\frac{4\lambda \Delta t \sigma^2}{x_0^2}$. -/
theorem tendsto_critDimFixedTotalLow_atTop {x₀ : ℝ} (hx₀ : x₀ ≠ 0) (lam dt σ : ℝ) :
    Filter.Tendsto (fun C ↦ critDimFixedTotalLow C x₀ lam dt σ)
      Filter.atTop (nhds (4 * lam * dt * σ ^ 2 / x₀ ^ 2)) := by
  have hslope0 : Filter.Tendsto (fun t : ℝ ↦ (Real.exp t - 1) / t)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
    have hd : Filter.Tendsto (slope Real.exp 0) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
      simpa [Real.exp_zero] using hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_exp 0)
    refine hd.congr fun t ↦ ?_
    simp [slope, Real.exp_zero, smul_eq_mul, div_eq_inv_mul]
  have ht : Filter.Tendsto (fun C : ℝ ↦ 2 / C) Filter.atTop (nhdsWithin 0 {(0 : ℝ)}ᶜ) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hinv : Filter.Tendsto (fun C : ℝ ↦ 2 * C⁻¹) Filter.atTop (nhds 0) := by
        simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_inv_atTop_zero
      exact hinv.congr fun C ↦ (div_eq_mul_inv 2 C).symm
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with C hC
      simp only [Set.mem_compl_singleton_iff]
      exact (div_pos two_pos hC).ne'
  have hprod : Filter.Tendsto
      (fun C : ℝ ↦ (4 * lam * dt * σ ^ 2 / x₀ ^ 2) * ((Real.exp (2 / C) - 1) / (2 / C)))
      Filter.atTop (nhds (4 * lam * dt * σ ^ 2 / x₀ ^ 2)) := by
    simpa using tendsto_const_nhds.mul (hslope0.comp ht)
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with C hC
  rw [critDimFixedTotalLow_def]
  field_simp [hC.ne', hx₀]
  ring

/-! #### Source Discrepancy Counterexamples for Case 2 -/

/-- Any root of `dimDeltaAICFixedTotal` forces
$2 / [C \ln(1 + x_0^2 g(\lambda C \Delta t / N) / \sigma^2)] = 1$, rather than $N$. -/
theorem erratum_case2_fixedPoint_eq_one {C x₀ lam dt σ N : ℝ}
    (hzero : dimDeltaAICFixedTotal C x₀ lam dt σ N = 0) :
    2 / (C * Real.log (1 + x₀ ^ 2 * signalVarianceG (lam * C * dt / N) / σ ^ 2)) = 1 := by
  rw [dimDeltaAICFixedTotal_def, sub_eq_zero] at hzero
  rw [← hzero, div_self two_ne_zero]

/-- On the middle-panel Case 2 parameters $(1250, 2, 1, 1/10, 8)$, evaluating at $N = 1$ gives
strictly positive $\Delta\mathrm{AIC}(1) > 0$. -/
theorem fig3_case2_at_one_pos : 0 < dimDeltaAICFixedTotal 1250 2 1 (1 / 10) 8 1 := by
  have hg : signalVarianceG (1 * 1250 * (1 / 10) / 1) < 1 / 250 := by
    have hlt := signalVarianceG_lt_inv_two_mul (by norm_num : (0 : ℝ) < 125)
    rw [show (1 * 1250 * (1 / 10) / 1 : ℝ) = 125 by norm_num]
    linarith
  have hpos : 0 < 1 + (2 : ℝ) ^ 2 * signalVarianceG (1 * 1250 * (1 / 10) / 1) / (8 : ℝ) ^ 2 := by
    have hgn : 0 ≤ signalVarianceG (1 * 1250 * (1 / 10) / 1) :=
      signalVarianceG_nonneg (by norm_num)
    positivity
  have hlog : Real.log (1 + (2 : ℝ) ^ 2 * signalVarianceG (1 * 1250 * (1 / 10) / 1) / (8 : ℝ) ^ 2) <
      1 / 4000 := by
    linarith [Real.log_le_sub_one_of_pos hpos]
  rw [dimDeltaAICFixedTotal_def]
  linarith

/-- **Erratum 1 Counterexample (Section III item 2)**: on the middle-panel Case 2 parameters
$(1250, 2, 1, 1/10, 8)$, positive roots exist (in fact two of them), and every root $N$
violates $N = 2 / [C \ln(1 + S(N) / \sigma^2)]$. -/
theorem erratum_section3_case2_counterexample :
    (∃ N : ℝ, 0 < N ∧ dimDeltaAICFixedTotal 1250 2 1 (1 / 10) 8 N = 0) ∧
      ∀ {N : ℝ}, dimDeltaAICFixedTotal 1250 2 1 (1 / 10) 8 N = 0 →
        N ≠ 2 / (1250 * Real.log
          (1 + 2 ^ 2 * signalVarianceG (1 * 1250 * (1 / 10) / N) / 8 ^ 2)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨p, hp, _⟩ := fig3_case2_two_crossovers
    refine ⟨p.1, hp.1, ?_⟩
    have hmem : p.1 ∈ ({p.1, p.2} : Set ℝ) := by simp
    rw [← hp.2.2.2.1] at hmem
    exact hmem.2
  · intro N hzero heq
    have hN1 : N = 1 := heq.trans (erratum_case2_fixedPoint_eq_one hzero)
    rw [hN1] at hzero
    exact fig3_case2_at_one_pos.ne' hzero

/-- **Erratum 2 Counterexample (Appendix B low-$N$ formula)**: on the explicit positive parameters
$(C, x_0, \lambda, \Delta t, \sigma) = (10, 4, 1, 1, 1)$, the stated formula
$N_{\mathrm{B4}} = 2 / [C \ln(1 + x_0^2 / (2\lambda C \Delta t \sigma^2))]$ strictly exceeds the
repaired crossover `critDimFixedTotalLow 10 4 1 1 1` and fails to satisfy the asymptotic zero
equation. -/
theorem erratum_appendixB_lowN_counterexample :
    let N_B4 : ℝ := 2 / (10 * Real.log (1 + 4 ^ 2 / (2 * 1 * 10 * 1 * 1 ^ 2)))
    0 < N_B4 ∧ N_B4 ≠ critDimFixedTotalLow 10 4 1 1 1 ∧
      2 - 10 * Real.log (1 + 4 ^ 2 * N_B4 / (2 * 1 * 10 * 1 * 1 ^ 2)) ≠ 0 := by
  intro N_B4
  have harg_eq : (1 + (4 : ℝ) ^ 2 / (2 * 1 * 10 * 1 * 1 ^ 2) : ℝ) = 9 / 5 := by norm_num
  have hlog_pos : 0 < Real.log (9 / 5) := Real.log_pos (by norm_num)
  have hN_pos : 0 < N_B4 := by dsimp only [N_B4]; rw [harg_eq]; positivity
  have hlog_lt : Real.log ((9 : ℝ) / 5) < 7 / 10 := by
    have hlt2 := Real.log_lt_log (by norm_num : (0 : ℝ) < 9 / 5) (by norm_num : (9 : ℝ) / 5 < 2)
    linarith [Real.log_two_lt_d9]
  have hN_gt : (2 : ℝ) / 7 < N_B4 := by
    dsimp only [N_B4]; rw [harg_eq, lt_div_iff₀ (mul_pos (by norm_num) hlog_pos)]; nlinarith
  have hexp_lt : Real.exp (2 / 10) < 49 / 40 := by
    have hpow_lt : Real.exp (2 / 10) ^ 5 < (49 / 40 : ℝ) ^ 5 := by
      rw [← Real.exp_nat_mul, show ((5 : ℕ) : ℝ) * (2 / 10) = 1 by norm_num]
      linarith [Real.exp_one_lt_d9, show (2.7182818286 : ℝ) < (49 / 40 : ℝ) ^ 5 by norm_num]
    exact lt_of_pow_lt_pow_left₀ 5 (by norm_num) hpow_lt
  have hcrit_lt : critDimFixedTotalLow 10 4 1 1 1 < 9 / 32 := by
    rw [critDimFixedTotalLow_def]; linarith
  have hne : N_B4 ≠ critDimFixedTotalLow 10 4 1 1 1 := by linarith
  refine ⟨hN_pos, hne, fun hzero ↦ hne ?_⟩
  exact (case2_lowN_asymptotic_eq_zero_iff (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hN_pos).mp hzero

/-- **Erratum 3 Counterexample (Subcritical Case 2 parameters)**: on the positive parameters
$(C, x_0, \lambda, \Delta t, \sigma) = (100, 2, 1, 1/10, 8)$, the peak evidence gain is strictly
below $2$, so `dimDeltaAICFixedTotal` stays strictly positive for all $N > 0$ and admits zero
positive solutions. -/
theorem erratum_case2_subcritical_no_roots :
    case2PeakGain 100 2 8 < 2 ∧
      (∀ {N : ℝ}, 0 < N → 0 < dimDeltaAICFixedTotal 100 2 1 (1 / 10) 8 N) ∧
      {N : ℝ | 0 < N ∧ dimDeltaAICFixedTotal 100 2 1 (1 / 10) 8 N = 0} = ∅ := by
  have hgmax_lt : signalVarianceGMax < 1 / 8 := signalVarianceGMax_lt_one_eighth
  have hgmax_pos : 0 < signalVarianceGMax := by linarith [signalVarianceGMax_gt_three_fiftieths]
  have harg_pos : 0 < 1 + (2 : ℝ) ^ 2 * signalVarianceGMax / (8 : ℝ) ^ 2 := by positivity
  have hlog_lt : Real.log (1 + (2 : ℝ) ^ 2 * signalVarianceGMax / (8 : ℝ) ^ 2) < 1 / 128 := by
    linarith [Real.log_le_sub_one_of_pos harg_pos]
  have hgain : case2PeakGain 100 2 8 < 2 := by rw [case2PeakGain_def]; linarith
  exact ⟨hgain,
    case2_subcritical_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hgain,
    case2_subcritical_root_set (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hgain⟩

end Case2FixedTotal

/-! ### 4. Case 3: Combinatorial Scaling (`M / N = C` and `dt` constant) -/

section Case3Combinatorial

/-- Case 3 profile AIC difference under combinatorial scaling $M = C N$ and fixed sampling
interval $\Delta t$:
$\Delta\mathrm{AIC}(N) = 2 - C N^2 \ln(1 + x_0^2 g(\lambda C N \Delta t) / \sigma^2)$. -/
noncomputable def dimDeltaAICCombinatorial (C x₀ lam dt σ N : ℝ) : ℝ :=
  2 - C * N ^ 2 * Real.log (1 + x₀ ^ 2 * signalVarianceG (lam * C * N * dt) / σ ^ 2)

/-- Unfolding identity for `dimDeltaAICCombinatorial`. -/
lemma dimDeltaAICCombinatorial_def (C x₀ lam dt σ N : ℝ) :
    dimDeltaAICCombinatorial C x₀ lam dt σ N =
      2 - C * N ^ 2 * Real.log (1 + x₀ ^ 2 * signalVarianceG (lam * C * N * dt) / σ ^ 2) := by
  rfl

/-- Bridge identity connecting `dimDeltaAIC` at $M = C N$ to `dimDeltaAICCombinatorial`. -/
lemma dimDeltaAIC_eq_dimDeltaAICCombinatorial (C x₀ lam dt σ N : ℝ) :
    dimDeltaAIC N (C * N) (x₀ ^ 2 * signalVarianceG (lam * (C * N) * dt)) σ =
      dimDeltaAICCombinatorial C x₀ lam dt σ N := by
  rw [dimDeltaAIC_def, dimDeltaAICCombinatorial_def]
  rw [show N * (C * N) = C * N ^ 2 by ring, show lam * (C * N) * dt = lam * C * N * dt by ring]

/-- Implicit square-root crossover characterization for Case 3: for `0 < N`,
`dimDeltaAICCombinatorial C x₀ lam dt σ N = 0` holds if and only if
$N = \sqrt{2 / [C \ln(1 + x_0^2 g(\lambda C N \Delta t) / \sigma^2)]}$. -/
theorem dimDeltaAICCombinatorial_eq_zero_iff_sqrt {C x₀ lam dt σ N : ℝ}
    (hC : 0 < C) (hx₀ : x₀ ≠ 0) (hlam : 0 < lam) (hdt : 0 < dt) (hσ : 0 < σ) (hN : 0 < N) :
    dimDeltaAICCombinatorial C x₀ lam dt σ N = 0 ↔
      N = Real.sqrt
        (2 / (C * Real.log (1 + x₀ ^ 2 * signalVarianceG (lam * C * N * dt) / σ ^ 2))) := by
  let K : ℝ := C * Real.log (1 + x₀ ^ 2 * signalVarianceG (lam * C * N * dt) / σ ^ 2)
  have hg := signalVarianceG_pos (mul_pos (mul_pos (mul_pos hlam hC) hN) hdt)
  have hK : 0 < K := mul_pos hC (Real.log_pos (by
    have hpos : 0 < x₀ ^ 2 * signalVarianceG (lam * C * N * dt) / σ ^ 2 :=
      div_pos (mul_pos (sq_pos_of_ne_zero hx₀) hg) (sq_pos_of_pos hσ)
    linarith))
  have hF : dimDeltaAICCombinatorial C x₀ lam dt σ N = 2 - N ^ 2 * K := by
    rw [dimDeltaAICCombinatorial_def]; dsimp only [K]; ring
  rw [hF]
  change 2 - N ^ 2 * K = 0 ↔ N = Real.sqrt (2 / K)
  constructor
  · intro hzero
    have hsq : N ^ 2 = 2 / K := (eq_div_iff hK.ne').mpr (by linarith)
    rw [← hsq, Real.sqrt_sq hN.le]
  · intro hsqrt
    have hmul : N ^ 2 * K = 2 :=
      (eq_div_iff hK.ne').mp (by rw [hsqrt, Real.sq_sqrt (div_nonneg two_pos.le hK.le)])
    linarith

private lemma dimDeltaAICCombinatorial_eq_rescaled (C x₀ lam dt σ N : ℝ)
    (hlam : 0 < lam) (hC : 0 < C) (hdt : 0 < dt) :
    dimDeltaAICCombinatorial C x₀ lam dt σ N =
      2 - (C / (lam * C * dt) ^ 2) *
        (((lam * C * dt) * N) ^ 2 *
          Real.log (1 + (x₀ ^ 2 / σ ^ 2) * signalVarianceG ((lam * C * dt) * N))) := by
  have ha : lam * C * dt ≠ 0 := (mul_pos (mul_pos hlam hC) hdt).ne'
  rw [dimDeltaAICCombinatorial_def]
  have h1 : C * N ^ 2 = (C / (lam * C * dt) ^ 2) * ((lam * C * dt) * N) ^ 2 := by
    field_simp [ha]
  have h2 : x₀ ^ 2 * signalVarianceG (lam * C * N * dt) / σ ^ 2 =
      (x₀ ^ 2 / σ ^ 2) * signalVarianceG ((lam * C * dt) * N) := by
    rw [show lam * C * N * dt = (lam * C * dt) * N by ring]
    ring
  rw [h1, h2]
  ring

/-- Strict antitonicity of `dimDeltaAICCombinatorial` on `(0, ∞)`. -/
theorem strictAntiOn_dimDeltaAICCombinatorial {C x₀ lam dt σ : ℝ}
    (hC : 0 < C) (hx₀ : x₀ ≠ 0) (hlam : 0 < lam) (hdt : 0 < dt) (hσ : 0 < σ) :
    StrictAntiOn (dimDeltaAICCombinatorial C x₀ lam dt σ) (Set.Ioi 0) := by
  have ha : 0 < lam * C * dt := mul_pos (mul_pos hlam hC) hdt
  have hr : 0 < x₀ ^ 2 / σ ^ 2 := div_pos (sq_pos_of_ne_zero hx₀) (sq_pos_of_pos hσ)
  intro N₁ hN₁ N₂ hN₂ hlt
  rw [dimDeltaAICCombinatorial_eq_rescaled C x₀ lam dt σ N₁ hlam hC hdt,
    dimDeltaAICCombinatorial_eq_rescaled C x₀ lam dt σ N₂ hlam hC hdt]
  have hmono := strictMonoOn_sq_mul_log_one_add_signalVarianceG hr
    (mul_pos ha hN₁) (mul_pos ha hN₂) (mul_lt_mul_of_pos_left hlt ha)
  have hcoef : 0 < C / (lam * C * dt) ^ 2 := div_pos hC (sq_pos_of_pos ha)
  linarith [mul_lt_mul_of_pos_left hmono hcoef]

private lemma continuousOn_dimDeltaAICCombinatorial (C x₀ lam dt σ : ℝ)
    (hC : 0 < C) (hlam : 0 < lam) (hdt : 0 < dt) (hσ : 0 < σ) :
    ContinuousOn (dimDeltaAICCombinatorial C x₀ lam dt σ) (Set.Ici 0) := by
  have hrew : dimDeltaAICCombinatorial C x₀ lam dt σ = fun N ↦
      2 - C * N ^ 2 * Real.log (1 + x₀ ^ 2 * signalVarianceG (lam * C * N * dt) / σ ^ 2) := by
    ext N; exact dimDeltaAICCombinatorial_def C x₀ lam dt σ N
  rw [hrew]
  refine ContinuousOn.sub continuousOn_const
    (ContinuousOn.mul (ContinuousOn.mul continuousOn_const (continuous_id.pow 2).continuousOn) ?_)
  refine ContinuousOn.log ?_ ?_
  · refine ContinuousOn.add continuousOn_const (ContinuousOn.div ?_ continuousOn_const ?_)
    · exact ContinuousOn.mul continuousOn_const (continuous_signalVarianceG.comp_continuousOn
        ((continuousOn_const.mul continuousOn_id).mul continuousOn_const))
    · exact fun _ _ ↦ pow_ne_zero 2 hσ.ne'
  · intro N hN
    have hgn : 0 ≤ signalVarianceG (lam * C * N * dt) :=
      signalVarianceG_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hlam.le hC.le) hN) hdt.le)
    positivity

/-- Unconditional existence and uniqueness of a single positive crossover dimension for Case 3
($M / N = C$ constant) for all positive parameters and `x₀ ≠ 0`. -/
theorem existsUnique_pos_root_dimDeltaAICCombinatorial {C x₀ lam dt σ : ℝ}
    (hC : 0 < C) (hx₀ : x₀ ≠ 0) (hlam : 0 < lam) (hdt : 0 < dt) (hσ : 0 < σ) :
    ∃! N : ℝ, 0 < N ∧ dimDeltaAICCombinatorial C x₀ lam dt σ N = 0 := by
  have ha : 0 < lam * C * dt := mul_pos (mul_pos hlam hC) hdt
  have hr : 0 < x₀ ^ 2 / σ ^ 2 := div_pos (sq_pos_of_ne_zero hx₀) (sq_pos_of_pos hσ)
  have hcoef : 0 < C / (lam * C * dt) ^ 2 := div_pos hC (sq_pos_of_pos ha)
  have hF0 : dimDeltaAICCombinatorial C x₀ lam dt σ 0 = 2 := by
    rw [dimDeltaAICCombinatorial_def]; simp
  have hlim_phi : Filter.Tendsto
      (fun N : ℝ ↦ ((lam * C * dt) * N) ^ 2 *
        Real.log (1 + (x₀ ^ 2 / σ ^ 2) * signalVarianceG ((lam * C * dt) * N)))
      Filter.atTop Filter.atTop :=
    (tendsto_sq_mul_log_one_add_signalVarianceG_atTop hr).comp
      (Filter.tendsto_id.const_mul_atTop ha)
  obtain ⟨N₁, hN₁_pos, hphi⟩ : ∃ N₁, 0 < N₁ ∧
      2 / (C / (lam * C * dt) ^ 2) <
        ((lam * C * dt) * N₁) ^ 2 *
          Real.log (1 + (x₀ ^ 2 / σ ^ 2) * signalVarianceG ((lam * C * dt) * N₁)) :=
    ((Filter.eventually_gt_atTop (0 : ℝ)).and
      (hlim_phi.eventually (Filter.eventually_gt_atTop (2 / (C / (lam * C * dt) ^ 2))))).exists
  have hFN₁ : dimDeltaAICCombinatorial C x₀ lam dt σ N₁ < 0 := by
    rw [dimDeltaAICCombinatorial_eq_rescaled C x₀ lam dt σ N₁ hlam hC hdt]
    have hmul := mul_lt_mul_of_pos_left hphi hcoef
    rw [mul_div_cancel₀ _ hcoef.ne'] at hmul
    linarith
  have hcont : ContinuousOn (dimDeltaAICCombinatorial C x₀ lam dt σ) (Set.Icc 0 N₁) :=
    (continuousOn_dimDeltaAICCombinatorial C x₀ lam dt σ hC hlam hdt hσ).mono
      Set.Icc_subset_Ici_self
  have h0_mem : (0 : ℝ) ∈ Set.Icc (dimDeltaAICCombinatorial C x₀ lam dt σ N₁)
      (dimDeltaAICCombinatorial C x₀ lam dt σ 0) := ⟨hFN₁.le, by linarith⟩
  obtain ⟨Nstar, hNstar_mem, hFNstar⟩ :=
    intermediate_value_Icc' hN₁_pos.le hcont h0_mem
  have hNstar_pos : 0 < Nstar := lt_of_le_of_ne hNstar_mem.1 fun heq ↦ by
    rw [← heq, hF0] at hFNstar; norm_num at hFNstar
  refine ⟨Nstar, ⟨hNstar_pos, hFNstar⟩, fun N ⟨hN_pos, hFN⟩ ↦ ?_⟩
  have hanti := strictAntiOn_dimDeltaAICCombinatorial hC hx₀ hlam hdt hσ
  rcases lt_trichotomy N Nstar with hlt | rfl | hgt
  · exact absurd (hanti hN_pos hNstar_pos hlt) (by linarith)
  · rfl
  · exact absurd (hanti hNstar_pos hN_pos hgt) (by linarith)

private lemma exists_critDimCombinatorial_witness (C x₀ lam dt σ : ℝ) :
    ∃ N : ℝ, (0 < C → x₀ ≠ 0 → 0 < lam → 0 < dt → 0 < σ →
      0 < N ∧ dimDeltaAICCombinatorial C x₀ lam dt σ N = 0) := by
  by_cases hC : 0 < C <;> by_cases hx₀ : x₀ ≠ 0 <;> by_cases hlam : 0 < lam <;>
    by_cases hdt : 0 < dt <;> by_cases hσ : 0 < σ
  · obtain ⟨N, hN, _⟩ := existsUnique_pos_root_dimDeltaAICCombinatorial hC hx₀ hlam hdt hσ
    exact ⟨N, fun _ _ _ _ _ ↦ hN⟩
  all_goals exact ⟨0, fun hC' hx₀' hlam' hdt' hσ' ↦ by contradiction⟩

/-- Unique positive crossover dimension $N_{\mathrm{crit}}^{(M/N)}$ for Case 3 ($M / N = C$
constant). -/
noncomputable def critDimCombinatorial (C x₀ lam dt σ : ℝ) : ℝ :=
  Classical.choose (exists_critDimCombinatorial_witness C x₀ lam dt σ)

/-- Defining specification of `critDimCombinatorial`: for all `0 < C`, `x₀ ≠ 0`, `0 < lam`,
`0 < dt`, and `0 < σ`, `0 < critDimCombinatorial C x₀ lam dt σ` and
`dimDeltaAICCombinatorial C x₀ lam dt σ (critDimCombinatorial C x₀ lam dt σ) = 0`. -/
theorem critDimCombinatorial_spec {C x₀ lam dt σ : ℝ}
    (hC : 0 < C) (hx₀ : x₀ ≠ 0) (hlam : 0 < lam) (hdt : 0 < dt) (hσ : 0 < σ) :
    0 < critDimCombinatorial C x₀ lam dt σ ∧
      dimDeltaAICCombinatorial C x₀ lam dt σ (critDimCombinatorial C x₀ lam dt σ) = 0 :=
  Classical.choose_spec (exists_critDimCombinatorial_witness C x₀ lam dt σ) hC hx₀ hlam hdt hσ

/-- Strict positivity of `critDimCombinatorial`. -/
theorem critDimCombinatorial_pos {C x₀ lam dt σ : ℝ}
    (hC : 0 < C) (hx₀ : x₀ ≠ 0) (hlam : 0 < lam) (hdt : 0 < dt) (hσ : 0 < σ) :
    0 < critDimCombinatorial C x₀ lam dt σ :=
  (critDimCombinatorial_spec hC hx₀ hlam hdt hσ).1

/-- Zero property of `dimDeltaAICCombinatorial` at `critDimCombinatorial`. -/
theorem dimDeltaAICCombinatorial_critDimCombinatorial {C x₀ lam dt σ : ℝ}
    (hC : 0 < C) (hx₀ : x₀ ≠ 0) (hlam : 0 < lam) (hdt : 0 < dt) (hσ : 0 < σ) :
    dimDeltaAICCombinatorial C x₀ lam dt σ (critDimCombinatorial C x₀ lam dt σ) = 0 :=
  (critDimCombinatorial_spec hC hx₀ hlam hdt hσ).2

/-- Uniqueness identification of `critDimCombinatorial`: any positive root equals
`critDimCombinatorial C x₀ lam dt σ`. -/
theorem eq_critDimCombinatorial_of_eq_zero {C x₀ lam dt σ N : ℝ}
    (hC : 0 < C) (hx₀ : x₀ ≠ 0) (hlam : 0 < lam) (hdt : 0 < dt) (hσ : 0 < σ)
    (hN : 0 < N) (hzero : dimDeltaAICCombinatorial C x₀ lam dt σ N = 0) :
    N = critDimCombinatorial C x₀ lam dt σ := by
  obtain ⟨_, _, huniq⟩ := existsUnique_pos_root_dimDeltaAICCombinatorial hC hx₀ hlam hdt hσ
  exact (huniq N ⟨hN, hzero⟩).trans
    (huniq (critDimCombinatorial C x₀ lam dt σ)
      (critDimCombinatorial_spec hC hx₀ hlam hdt hσ)).symm

/-- Above `critDimCombinatorial`, `dimDeltaAICCombinatorial` is strictly negative (decay favored):
`dimDeltaAICCombinatorial C x₀ lam dt σ N < 0 ↔ critDimCombinatorial C x₀ lam dt σ < N` for `0 < N`.
-/
theorem dimDeltaAICCombinatorial_lt_zero_iff {C x₀ lam dt σ N : ℝ}
    (hC : 0 < C) (hx₀ : x₀ ≠ 0) (hlam : 0 < lam) (hdt : 0 < dt) (hσ : 0 < σ) (hN : 0 < N) :
    dimDeltaAICCombinatorial C x₀ lam dt σ N < 0 ↔
      critDimCombinatorial C x₀ lam dt σ < N := by
  have hspec := critDimCombinatorial_spec hC hx₀ hlam hdt hσ
  have hanti := strictAntiOn_dimDeltaAICCombinatorial hC hx₀ hlam hdt hσ
  refine ⟨fun hlt ↦ ?_, fun hgt ↦ hspec.2 ▸ hanti hspec.1 hN hgt⟩
  rcases lt_trichotomy N (critDimCombinatorial C x₀ lam dt σ) with h1 | h1 | h1
  · have := hanti hN hspec.1 h1; linarith
  · rw [h1, hspec.2] at hlt; exact absurd hlt (lt_irrefl 0)
  · exact h1

/-- Below `critDimCombinatorial`, `dimDeltaAICCombinatorial` is strictly positive (pure noise
favored): `0 < dimDeltaAICCombinatorial C x₀ lam dt σ N ↔ N < critDimCombinatorial C x₀ lam dt σ`
for `0 < N`. -/
theorem dimDeltaAICCombinatorial_pos_iff {C x₀ lam dt σ N : ℝ}
    (hC : 0 < C) (hx₀ : x₀ ≠ 0) (hlam : 0 < lam) (hdt : 0 < dt) (hσ : 0 < σ) (hN : 0 < N) :
    0 < dimDeltaAICCombinatorial C x₀ lam dt σ N ↔
      N < critDimCombinatorial C x₀ lam dt σ := by
  have hspec := critDimCombinatorial_spec hC hx₀ hlam hdt hσ
  have hanti := strictAntiOn_dimDeltaAICCombinatorial hC hx₀ hlam hdt hσ
  refine ⟨fun hpos ↦ ?_, fun hlt ↦ hspec.2 ▸ hanti hN hspec.1 hlt⟩
  rcases lt_trichotomy N (critDimCombinatorial C x₀ lam dt σ) with h1 | h1 | h1
  · exact h1
  · rw [h1, hspec.2] at hpos; exact absurd hpos (lt_irrefl 0)
  · have := hanti hspec.1 hN h1; linarith

private lemma strictAntiOn_log_one_add_div_pos :
    StrictAntiOn (fun t : ℝ ↦ Real.log (1 + t) / t) (Set.Ioi 0) := by
  have hderiv : ∀ t : ℝ, 0 < t →
      HasDerivAt (fun s : ℝ ↦ Real.log (1 + s) / s)
        (((1 + t)⁻¹ * t - Real.log (1 + t) * 1) / t ^ 2) t := fun t ht ↦ by
    have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 + t)⁻¹ t := by
      simpa using ((hasDerivAt_id' t).const_add (1 : ℝ)).log (by linarith)
    exact hlog.div (hasDerivAt_id' t) ht.ne'
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt) fun t ht ↦ ?_
  rw [interior_Ioi, Set.mem_Ioi] at ht
  rw [(hderiv t ht).deriv]
  have h1t_pos : 0 < 1 + t := by linarith
  have hlog_pos : 0 < Real.log (1 + t) := Real.log_pos (by linarith)
  have hexp : -Real.log (1 + t) + 1 < (1 + t)⁻¹ := calc
    -Real.log (1 + t) + 1 < Real.exp (-Real.log (1 + t)) :=
      Real.add_one_lt_exp (neg_ne_zero.mpr hlog_pos.ne')
    _ = (1 + t)⁻¹ := by rw [Real.exp_neg, Real.exp_log h1t_pos]
  have h1 : (1 + t)⁻¹ * t = 1 - (1 + t)⁻¹ := by
    have hne : 1 + t ≠ 0 := h1t_pos.ne'; field_simp; ring
  exact div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos ht)

private lemma strictMonoOn_mul_log_one_add_div {b : ℝ} (hb : 0 < b) :
    StrictMonoOn (fun N : ℝ ↦ N * Real.log (1 + b / N)) (Set.Ioi 0) := by
  intro N₁ hN₁ N₂ hN₂ hlt
  have hanti := strictAntiOn_log_one_add_div_pos
    (div_pos hb hN₂) (div_pos hb hN₁) (div_lt_div_of_pos_left hb hN₁ hlt)
  have heq₁ : b * (Real.log (1 + b / N₁) / (b / N₁)) = N₁ * Real.log (1 + b / N₁) := by
    field_simp [hb.ne', hN₁.ne']
  have heq₂ : b * (Real.log (1 + b / N₂) / (b / N₂)) = N₂ * Real.log (1 + b / N₂) := by
    field_simp [hb.ne', hN₂.ne']
  dsimp only
  rw [← heq₁, ← heq₂]
  exact mul_lt_mul_of_pos_left hanti hb

private lemma strictMonoOn_sq_mul_log_one_add_div {b : ℝ} (hb : 0 < b) :
    StrictMonoOn (fun N : ℝ ↦ N ^ 2 * Real.log (1 + b / N)) (Set.Ioi 0) := by
  intro N₁ hN₁ N₂ hN₂ hlt
  have hK₁_pos : 0 < N₁ * Real.log (1 + b / N₁) :=
    mul_pos hN₁ (Real.log_pos (by linarith [div_pos hb hN₁]))
  have hK_lt := strictMonoOn_mul_log_one_add_div hb hN₁ hN₂ hlt
  calc
    N₁ ^ 2 * Real.log (1 + b / N₁) = N₁ * (N₁ * Real.log (1 + b / N₁)) := by ring
    _ < N₂ * (N₂ * Real.log (1 + b / N₂)) := mul_lt_mul'' hlt hK_lt hN₁.le hK₁_pos.le
    _ = N₂ ^ 2 * Real.log (1 + b / N₂) := by ring

/-- Unconditional existence and uniqueness of a positive solution to the Case 3 large-$N$
implicit crossover equation
$N = \sqrt{2 / [C \ln(1 + x_0^2 / (2\lambda C N \Delta t \sigma^2))]}$. -/
theorem existsUnique_case3_largeN_implicit_root {C x₀ lam dt σ : ℝ}
    (hC : 0 < C) (hx₀ : x₀ ≠ 0) (hlam : 0 < lam) (hdt : 0 < dt) (hσ : 0 < σ) :
    ∃! N : ℝ, 0 < N ∧
      N = Real.sqrt (2 / (C * Real.log (1 + x₀ ^ 2 / (2 * lam * C * N * dt * σ ^ 2)))) := by
  let b : ℝ := x₀ ^ 2 / (2 * lam * C * dt * σ ^ 2)
  have hb : 0 < b := div_pos (sq_pos_of_ne_zero hx₀) (by positivity)
  have hb_eq : ∀ N : ℝ, x₀ ^ 2 / (2 * lam * C * N * dt * σ ^ 2) = b / N := fun N ↦ by
    dsimp only [b]; ring
  let ψ : ℝ → ℝ := fun N ↦ C * (N ^ 2 * Real.log (1 + b / N))
  have hψ_mono : StrictMonoOn ψ (Set.Ioi 0) := fun N₁ hN₁ N₂ hN₂ hlt ↦
    mul_lt_mul_of_pos_left (strictMonoOn_sq_mul_log_one_add_div hb hN₁ hN₂ hlt) hC
  have hψ_iff : ∀ {N : ℝ}, 0 < N →
      (N = Real.sqrt (2 / (C * Real.log (1 + x₀ ^ 2 / (2 * lam * C * N * dt * σ ^ 2)))) ↔
        ψ N = 2) := by
    intro N hN
    rw [hb_eq N]
    have hK_pos : 0 < C * Real.log (1 + b / N) :=
      mul_pos hC (Real.log_pos (by linarith [div_pos hb hN]))
    refine ⟨fun hsqrt ↦ ?_, fun hψ_eq ↦ ?_⟩
    · have hsq : N ^ 2 = 2 / (C * Real.log (1 + b / N)) := by
        calc
          N ^ 2 = (Real.sqrt (2 / (C * Real.log (1 + b / N)))) ^ 2 := by rw [← hsqrt]
          _ = 2 / (C * Real.log (1 + b / N)) := Real.sq_sqrt (div_nonneg two_pos.le hK_pos.le)
      have hmul := (eq_div_iff hK_pos.ne').mp hsq
      dsimp only [ψ]; linarith
    · have hmul : N ^ 2 * (C * Real.log (1 + b / N)) = 2 := by dsimp only [ψ] at hψ_eq; linarith
      rw [← (eq_div_iff hK_pos.ne').mpr hmul, Real.sqrt_sq hN.le]
  let Na : ℝ := 1 / (C * b)
  have hNa_pos : 0 < Na := div_pos one_pos (mul_pos hC hb)
  have hψa_le : ψ Na ≤ 1 := by
    have hlog_le : Real.log (1 + b / Na) ≤ b / Na := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + b / Na)]
    calc
      ψ Na = C * (Na ^ 2 * Real.log (1 + b / Na)) := rfl
      _ ≤ C * (Na ^ 2 * (b / Na)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_le (sq_nonneg Na)) hC.le
      _ = C * b * Na := by field_simp [hNa_pos.ne']
      _ = 1 := by dsimp only [Na]; field_simp [hC.ne', hb.ne']
  have hlog1b_pos : 0 < Real.log (1 + b) := Real.log_pos (by linarith)
  let Nb : ℝ := max 1 (3 / (C * Real.log (1 + b)))
  have hNb_ge1 : 1 ≤ Nb := le_max_left _ _
  have hNb_pos : 0 < Nb := lt_of_lt_of_le one_pos hNb_ge1
  have hψb_ge : 3 ≤ ψ Nb := by
    have hmono1 : 1 * Real.log (1 + b / 1) ≤ Nb * Real.log (1 + b / Nb) := by
      rcases eq_or_lt_of_le hNb_ge1 with h1eq | hlt1
      · rw [← h1eq]
      · exact (strictMonoOn_mul_log_one_add_div hb
          (Set.mem_Ioi.mpr one_pos) (Set.mem_Ioi.mpr hNb_pos) hlt1).le
    rw [one_mul, div_one] at hmono1
    calc
      (3 : ℝ) = C * (3 / (C * Real.log (1 + b))) * Real.log (1 + b) := by
        field_simp [hC.ne', hlog1b_pos.ne']
      _ ≤ C * Nb * Real.log (1 + b) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hC.le) hlog1b_pos.le
      _ ≤ C * Nb * (Nb * Real.log (1 + b / Nb)) :=
        mul_le_mul_of_nonneg_left hmono1 (mul_pos hC hNb_pos).le
      _ = ψ Nb := by dsimp only [ψ]; ring
  have hNa_lt_Nb : Na < Nb := by
    by_contra hle; push Not at hle
    linarith [hψ_mono.monotoneOn hNb_pos hNa_pos hle]
  have hcont_ψ : ContinuousOn ψ (Set.Icc Na Nb) := by
    dsimp only [ψ]
    refine ContinuousOn.mul continuousOn_const
      (ContinuousOn.mul (continuous_id.pow 2).continuousOn ?_)
    refine ContinuousOn.log (ContinuousOn.add continuousOn_const
      (ContinuousOn.div continuousOn_const continuousOn_id
        fun _ hN ↦ (hNa_pos.trans_le hN.1).ne')) ?_
    intro N hN
    have hN_pos : 0 < N := hNa_pos.trans_le hN.1
    positivity
  have h2_mem : (2 : ℝ) ∈ Set.Icc (ψ Na) (ψ Nb) := ⟨by linarith, by linarith⟩
  obtain ⟨Nstar, hNstar_mem, hψNstar⟩ :=
    intermediate_value_Icc hNa_lt_Nb.le hcont_ψ h2_mem
  have hNstar_pos : 0 < Nstar := hNa_pos.trans_le hNstar_mem.1
  refine ⟨Nstar, ⟨hNstar_pos, (hψ_iff hNstar_pos).mpr hψNstar⟩, fun N ⟨hN_pos, hEq⟩ ↦ ?_⟩
  have hψN := (hψ_iff hN_pos).mp hEq
  rcases lt_trichotomy N Nstar with hlt | rfl | hgt
  · exact absurd (hψ_mono hN_pos hNstar_pos hlt) (by linarith)
  · rfl
  · exact absurd (hψ_mono hNstar_pos hN_pos hgt) (by linarith)

end Case3Combinatorial

end Papers.arxiv_2511_14931

end
