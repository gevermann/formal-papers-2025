module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Badolle, Arthur Theuer, Zhou Fang,
   Ankit Gupta, Mustafa Khammash, "Interpretable Neural Approximation of Stochastic Reaction
   Dynamics with Guaranteed Reliability", arXiv:2512.06294 (v1),
   https://arxiv.org/abs/2512.06294. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_06294.SpectralNetwork
public import Papers.arxiv_2512_06294.VarianceTraining
public import Papers.arxiv_2512_06294.InhomogeneousDegradation

import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Steady-State, Variance, and TAVC Deep Learning/Monte Carlo Estimators

Formalization of the steady-state, finite-time variance, and Time Average Variance Constant
(TAVC) Deep Learning/Monte Carlo (DLMC) estimators under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_06294.ergodicMeanCV`, `ergodicMeanCV_eq_add_ergodicAverage`,
  `PoissonSDNet.generator_evalReal_eq`, `ergodicMeanCV_tendsto`,
  `ergodicMeanCV_exact_of_poisson`, `variance_ergodicMeanCV_exact_of_poisson`: EM with DeepCV
  estimator, P-SDnet generator formula, asymptotic exactness, and finite-time zero variance.
* `Papers.arxiv_2512_06294.deepIPA`, `deepIPACV`, `deepIPA_exact_unbiased`,
  `deepIPACV_unbiased_of_uHat_exact`, `deepIPACV_exact_zero_variance`: DeepIPA and DeepIPA with
  DeepCV variance estimators, unbiasedness, and pathwise zero variance.
* `Papers.arxiv_2512_06294.tavcFormula`, `tavc_eq`, `deepTAVC`, `deepTAVC_eq_ergodicAverage`,
  `deepTAVC_tendsto`: TAVC generator-adjoint representation and DeepTAVC ergodic estimator.
* `Papers.arxiv_2512_06294.deepIPA_pureDegradation_witness`,
  `stationary_pureDegradation_witness`: joint non-vacuity witnesses on `pureDegradationNetwork`.

## Source correspondence

* `main_out.tex` (`arXiv:2512.06294v1`):
  Main results (lines 432–494), Supplementary Section 5.2 (lines 1648–1745), and
  Appendix A.3 (lines 2357–2384).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_06294

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators

/-! ### 1. Ergodic Mean with Deep Control Variates (EM with DeepCV) -/

section ErgodicMeanCV

/-- Ergodic Mean with Deep Control Variates (EM with DeepCV) finite-time estimator
`ℰ^{CV}(f, t) = t⁻¹ ∫_0^t [f + 𝔸 fHat](X(s)) ds` (`eq:poisson_cv`). -/
noncomputable def ergodicMeanCV {N M : ℕ} (net : StochasticReactionNetwork N M)
    (f fHat : (Fin N → ℕ) → ℝ) (X : ℝ → (Fin N → ℕ)) (t : ℝ) : ℝ :=
  t⁻¹ * ∫ s in (0 : ℝ)..t, (f (X s) + net.generator fHat (X s))

/-- Definitional expansion of `ergodicMeanCV` as a function of time `t`. -/
theorem ergodicMeanCV_def {N M : ℕ} (net : StochasticReactionNetwork N M)
    (f fHat : (Fin N → ℕ) → ℝ) (X : ℝ → (Fin N → ℕ)) :
    ergodicMeanCV net f fHat X =
      fun t ↦ t⁻¹ * ∫ s in (0 : ℝ)..t, (f (X s) + net.generator fHat (X s)) := by rfl

/-- Pointwise evaluation rule for `ergodicMeanCV`. -/
@[simp]
theorem ergodicMeanCV_apply {N M : ℕ} (net : StochasticReactionNetwork N M)
    (f fHat : (Fin N → ℕ) → ℝ) (X : ℝ → (Fin N → ℕ)) (t : ℝ) :
    ergodicMeanCV net f fHat X t =
      t⁻¹ * ∫ s in (0 : ℝ)..t, (f (X s) + net.generator fHat (X s)) := by rfl

/-- Decomposition of `ergodicMeanCV` into the classical ergodic average of `f` and the shadow
ergodic average of `𝔸 fHat` along any orderly RTC trajectory for `t ≥ 0`. -/
theorem ergodicMeanCV_eq_add_ergodicAverage {N M : ℕ} {net : StochasticReactionNetwork N M}
    {x₀ : Fin N → ℕ} {X : ℝ → (Fin N → ℕ)} {R : Fin M → ℝ → ℕ}
    (htraj : IsReactionTrajectory net x₀ X R) {t : ℝ} (ht : 0 ≤ t)
    (f fHat : (Fin N → ℕ) → ℝ) :
    ergodicMeanCV net f fHat X t =
      ergodicAverage (fun s (_ : Unit) ↦ X s) f t () +
        ergodicAverage (fun s (_ : Unit) ↦ X s) (net.generator fHat) t () := by
  have hf_ii : IntervalIntegrable (fun s ↦ f (X s)) volume 0 t :=
    (htraj.toOn t).intervalIntegrable_comp_state le_rfl ht le_rfl
      (φ := fun y _ ↦ f y) fun _ ↦ continuousOn_const.intervalIntegrable
  have hg_ii : IntervalIntegrable (fun s ↦ net.generator fHat (X s)) volume 0 t :=
    (htraj.toOn t).intervalIntegrable_comp_state le_rfl ht le_rfl
      (φ := fun y _ ↦ net.generator fHat y) fun _ ↦ continuousOn_const.intervalIntegrable
  rw [ergodicMeanCV_apply, intervalIntegral.integral_add hf_ii hg_ii, mul_add,
    ergodicAverage_apply, ergodicAverage_apply]

/-- Real-valued generator formula on a P-SDnet (`eq:operator_on_poisson`, line 1657):
`𝔸 F̂_η(x) = ∑_k λ_k(x) (∑_ℓ (γ̂_ℓ / σ̂_ℓ) Δ_{ζ_k} φ̂_ℓ(x)).re`. -/
theorem PoissonSDNet.generator_evalReal_eq {N M r : ℕ} (net : StochasticReactionNetwork N M)
    (psd : PoissonSDNet N r) (x : Fin N → ℕ) :
    net.generator psd.evalReal x =
      ∑ k : Fin M, net.propensity k x *
        (∑ ℓ : Fin r,
          (psd.gamma ℓ / psd.sigma ℓ) * shiftDiff (net.stoich k) (psd.phi ℓ) x).re := by
  have hreal : (fun z ↦ (psd.eval z).re) = psd.evalReal :=
    funext fun z ↦ (psd.evalReal_def z).symm
  rw [← hreal, ← net.complexGenerator_re, psd.complexGenerator_eval net x, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Large-time asymptotic exactness of EM with DeepCV (`line 467`, `eq:first_part_shadow`,
`eq:second_part_shadow`): under ergodic convergence of `f` to `uStat`, ergodic convergence of the
shadow function `𝔸 fHat` to `⟨𝔸 fHat, π⟩`, and stationarity `ℚ π = 0`, `⟨𝔸 fHat, π⟩ = 0` and
`ergodicMeanCV net f fHat X t → uStat` as `t → ∞`. -/
theorem ergodicMeanCV_tendsto {N M : ℕ} {net : StochasticReactionNetwork N M}
    {x₀ : Fin N → ℕ} {X : ℝ → (Fin N → ℕ)} {R : Fin M → ℝ → ℕ}
    (htraj : IsReactionTrajectory net x₀ X R) (π : (Fin N → ℕ) → ℝ)
    (hstat : net.forwardOperator π = 0) (f fHat : (Fin N → ℕ) → ℝ) (uStat : ℝ)
    (h_post : ∀ k : Fin M, Summable fun x ↦ net.propensity k x * fHat (net.jumpTarget k x) * π x)
    (h_pre : ∀ k : Fin M, Summable fun x ↦ net.propensity k x * fHat x * π x)
    (h_erg_f : Tendsto (fun t ↦ ergodicAverage (fun s (_ : Unit) ↦ X s) f t ()) atTop (𝓝 uStat))
    (h_erg_g : Tendsto (fun t ↦ ergodicAverage (fun s (_ : Unit) ↦ X s) (net.generator fHat) t ())
      atTop (𝓝 (l2Pairing (net.generator fHat) π))) :
    Tendsto (fun t ↦ ergodicMeanCV net f fHat X t) atTop (𝓝 uStat) := by
  have hzero : l2Pairing (net.generator fHat) π = 0 :=
    net.l2Pairing_generator_eq_zero_of_stationary hstat h_post h_pre
  rw [hzero] at h_erg_g
  have hsum : Tendsto (fun t ↦
      ergodicAverage (fun s (_ : Unit) ↦ X s) f t () +
        ergodicAverage (fun s (_ : Unit) ↦ X s) (net.generator fHat) t ())
      atTop (𝓝 uStat) := by
    simpa only [add_zero] using h_erg_f.add h_erg_g
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact (ergodicMeanCV_eq_add_ergodicAverage htraj ht f fHat).symm

/-- Exact finite-time recovery (`eq:1674`): if `fHat` solves the Poisson equation
`𝔸 fHat = uStat - f`, then `ergodicMeanCV net f fHat X t = uStat` identically for every path `X`
and every `t ≠ 0`. -/
theorem ergodicMeanCV_exact_of_poisson {N M : ℕ} (net : StochasticReactionNetwork N M)
    (uStat : ℝ) (f fHat : (Fin N → ℕ) → ℝ) (hp : IsPoissonSolution net uStat f fHat)
    (X : ℝ → (Fin N → ℕ)) {t : ℝ} (ht : t ≠ 0) :
    ergodicMeanCV net f fHat X t = uStat := by
  rw [isPoissonSolution_iff] at hp
  have hconst : (fun s : ℝ ↦ f (X s) + net.generator fHat (X s)) = fun _ ↦ uStat :=
    funext fun s ↦ by rw [hp (X s)]; ring
  rw [ergodicMeanCV_apply, hconst, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ ht, one_mul]

/-- Zero finite-time variance of EM with DeepCV (`eq:1674`, line 1677) under any probability
measure `μ` whenever `fHat` is an exact solution to the Poisson equation `𝔸 fHat = uStat - f`. -/
theorem variance_ergodicMeanCV_exact_of_poisson {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (net : StochasticReactionNetwork N M) (uStat : ℝ) (f fHat : (Fin N → ℕ) → ℝ)
    (hp : IsPoissonSolution net uStat f fHat) (X : ℝ → Ω → (Fin N → ℕ))
    {t : ℝ} (ht : t ≠ 0) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ProbabilityTheory.variance (fun ω ↦ ergodicMeanCV net f fHat (X · ω) t) μ = 0 := by
  have hae : (fun ω ↦ ergodicMeanCV net f fHat (X · ω) t) =ᵐ[μ] fun _ ↦ uStat :=
    Filter.Eventually.of_forall fun ω ↦ ergodicMeanCV_exact_of_poisson net uStat f fHat hp
      (X · ω) ht
  rw [ProbabilityTheory.variance_congr hae, ProbabilityTheory.variance_eq_sub (memLp_const uStat)]
  simp [probReal_univ]

end ErgodicMeanCV

/-! ### 2. DeepIPA and DeepIPA with Deep Control Variates -/

section DeepIPAAndDeepIPACV

/-- Deep Integral Path Algorithm (DeepIPA) pathwise variance estimator (`eq:1699`, line 1702):
`∑_k ∫_0^t λ_k(X(s)) (Δ_{ζ_k} uHat(X(s), f, t - s))² ds`. -/
noncomputable def deepIPA {N M : ℕ} (net : StochasticReactionNetwork N M)
    (uHat : (Fin N → ℕ) → ((Fin N → ℕ) → ℝ) → ℝ → ℝ)
    (f : (Fin N → ℕ) → ℝ) (X : ℝ → (Fin N → ℕ)) (t : ℝ) : ℝ :=
  ∑ k : Fin M, ∫ s in (0 : ℝ)..t,
    net.propensity k (X s) * (shiftDiff (net.stoich k) (fun z ↦ uHat z f (t - s)) (X s)) ^ 2

/-- Definitional expansion of `deepIPA` as a function of time `t`. -/
theorem deepIPA_def {N M : ℕ} (net : StochasticReactionNetwork N M)
    (uHat : (Fin N → ℕ) → ((Fin N → ℕ) → ℝ) → ℝ → ℝ)
    (f : (Fin N → ℕ) → ℝ) (X : ℝ → (Fin N → ℕ)) :
    deepIPA net uHat f X = fun t ↦ ∑ k : Fin M, ∫ s in (0 : ℝ)..t,
      net.propensity k (X s) *
        (shiftDiff (net.stoich k) (fun z ↦ uHat z f (t - s)) (X s)) ^ 2 := by rfl

/-- Pointwise evaluation rule for `deepIPA`. -/
@[simp]
theorem deepIPA_apply {N M : ℕ} (net : StochasticReactionNetwork N M)
    (uHat : (Fin N → ℕ) → ((Fin N → ℕ) → ℝ) → ℝ → ℝ)
    (f : (Fin N → ℕ) → ℝ) (X : ℝ → (Fin N → ℕ)) (t : ℝ) :
    deepIPA net uHat f X t = ∑ k : Fin M, ∫ s in (0 : ℝ)..t,
      net.propensity k (X s) *
        (shiftDiff (net.stoich k) (fun z ↦ uHat z f (t - s)) (X s)) ^ 2 := by rfl

/-- DeepIPA with Deep Control Variates (`line 1702`, `eq:fc_int_var`):
`deepIPA(uHat, f, X, t) - rho * ∑_k ∫_0^t Δ_{ζ_k} wHat(X(s⁻), f, t - s) dR̃_k(s)`. -/
noncomputable def deepIPACV {N M : ℕ} (net : StochasticReactionNetwork N M)
    (uHat wHat : (Fin N → ℕ) → ((Fin N → ℕ) → ℝ) → ℝ → ℝ)
    (f : (Fin N → ℕ) → ℝ) (x₀ : Fin N → ℕ) (X : ℝ → (Fin N → ℕ)) (R : Fin M → ℝ → ℕ)
    (rho t : ℝ) : ℝ :=
  deepIPA net uHat f X t -
    rho * ∑ k : Fin M, compensatedIntegral (R k) (fun s ↦ net.propensity k (X s))
      (fun s ↦ shiftDiff (net.stoich k) (fun z ↦ wHat z f (t - s))
        (rtcPreJumpState net x₀ R s)) 0 t

/-- Definitional expansion of `deepIPACV` as a function of time `t`. -/
theorem deepIPACV_def {N M : ℕ} (net : StochasticReactionNetwork N M)
    (uHat wHat : (Fin N → ℕ) → ((Fin N → ℕ) → ℝ) → ℝ → ℝ)
    (f : (Fin N → ℕ) → ℝ) (x₀ : Fin N → ℕ) (X : ℝ → (Fin N → ℕ)) (R : Fin M → ℝ → ℕ)
    (rho : ℝ) :
    deepIPACV net uHat wHat f x₀ X R rho = fun t ↦
      deepIPA net uHat f X t -
        rho * ∑ k : Fin M, compensatedIntegral (R k) (fun s ↦ net.propensity k (X s))
          (fun s ↦ shiftDiff (net.stoich k) (fun z ↦ wHat z f (t - s))
            (rtcPreJumpState net x₀ R s)) 0 t := by rfl

/-- Pointwise evaluation rule for `deepIPACV`. -/
@[simp]
theorem deepIPACV_apply {N M : ℕ} (net : StochasticReactionNetwork N M)
    (uHat wHat : (Fin N → ℕ) → ((Fin N → ℕ) → ℝ) → ℝ → ℝ)
    (f : (Fin N → ℕ) → ℝ) (x₀ : Fin N → ℕ) (X : ℝ → (Fin N → ℕ)) (R : Fin M → ℝ → ℕ)
    (rho t : ℝ) :
    deepIPACV net uHat wHat f x₀ X R rho t =
      deepIPA net uHat f X t -
        rho * ∑ k : Fin M, compensatedIntegral (R k) (fun s ↦ net.propensity k (X s))
          (fun s ↦ shiftDiff (net.stoich k) (fun z ↦ wHat z f (t - s))
            (rtcPreJumpState net x₀ R s)) 0 t := by rfl

private lemma expectedOutput_nonpos {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsReactionProcess net P X R) (y : Fin N → ℕ) (f : (Fin N → ℕ) → ℝ)
    {τ : ℝ} (hτ : τ ≤ 0) :
    expectedOutput P X y f τ = f y := by
  have : IsProbabilityMeasure (P y) := hproc.isProbabilityMeasure y
  have hae : (fun ω ↦ f (X τ ω)) =ᵐ[P y] fun _ ↦ f y :=
    (hproc.ae_trajectory y).mono fun ω hω ↦ congr_arg f (hω.state_nonpos τ hτ)
  rw [expectedOutput_apply, integral_congr_ae hae, integral_const, probReal_univ, one_smul]

private lemma continuous_expectedOutput {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsReactionProcess net P X R) {f : (Fin N → ℕ) → ℝ}
    (hf : ∃ B : ℝ, ∀ z, |f z| ≤ B) (y : Fin N → ℕ) :
    Continuous (fun τ ↦ expectedOutput P X y f τ) := by
  have hIic : ContinuousOn (fun τ ↦ expectedOutput P X y f τ) (Set.Iic 0) :=
    continuousOn_const.congr fun τ hτ ↦ expectedOutput_nonpos hproc y f hτ
  have hIci : ContinuousOn (fun τ ↦ expectedOutput P X y f τ) (Set.Ici 0) := fun τ hτ ↦
    (hproc.hasDerivWithinAt_expectedOutput f hf y τ hτ).continuousWithinAt
  rw [← continuousOn_univ, ← Set.Iic_union_Ici (a := (0 : ℝ))]
  exact hIic.union_of_isClosed hIci isClosed_Iic isClosed_Ici

private lemma abs_expectedOutput_le {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsReactionProcess net P X R) {f : (Fin N → ℕ) → ℝ}
    {B : ℝ} (hB : ∀ z, |f z| ≤ B) (y : Fin N → ℕ) (τ : ℝ) :
    |expectedOutput P X y f τ| ≤ B := by
  have : IsProbabilityMeasure (P y) := hproc.isProbabilityMeasure y
  rw [expectedOutput_apply]
  refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) (integrable_const B)
    (Filter.Eventually.of_forall fun ω ↦ hB _)).trans_eq ?_)
  rw [integral_const, probReal_univ, one_smul]

private lemma continuous_varianceOutput {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsReactionProcess net P X R) {f : (Fin N → ℕ) → ℝ}
    (hf : ∃ B : ℝ, ∀ z, |f z| ≤ B) (y : Fin N → ℕ) :
    Continuous (fun τ ↦ varianceOutput P X y f τ) := by
  obtain ⟨B, hB⟩ := hf
  have hf2 : ∃ B' : ℝ, ∀ z, |f z ^ 2| ≤ B' :=
    ⟨B ^ 2, fun z ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hB z) 2⟩
  have heq : (fun τ ↦ varianceOutput P X y f τ) =
      fun τ ↦ expectedOutput P X y (fun z ↦ f z ^ 2) τ - expectedOutput P X y f τ ^ 2 :=
    funext fun τ ↦ hproc.varianceOutput_eq_sub_expectedOutput_sq ⟨B, hB⟩ y τ
  rw [heq]
  exact (continuous_expectedOutput hproc hf2 y).sub
    ((continuous_expectedOutput hproc ⟨B, hB⟩ y).pow 2)

private lemma abs_varianceOutput_le {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsReactionProcess net P X R) {f : (Fin N → ℕ) → ℝ}
    {B : ℝ} (hB : ∀ z, |f z| ≤ B) (y : Fin N → ℕ) (τ : ℝ) :
    |varianceOutput P X y f τ| ≤ 2 * B ^ 2 := by
  have hB2 : ∀ z, |f z ^ 2| ≤ B ^ 2 := fun z ↦ by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hB z) 2
  rw [hproc.varianceOutput_eq_sub_expectedOutput_sq ⟨B, hB⟩ y τ]
  have h1sq := pow_le_pow_left₀ (abs_nonneg _) (abs_expectedOutput_le hproc hB y τ) 2
  have h2 := abs_expectedOutput_le hproc hB2 y τ
  exact (abs_sub _ _).trans (by rw [abs_pow]; linarith)

private lemma integrable_deepIPA_exact {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsReactionProcess net P X R) (x : Fin N → ℕ) {t : ℝ} (ht : 0 ≤ t)
    {f : (Fin N → ℕ) → ℝ} (hf : ∃ B : ℝ, ∀ y, |f y| ≤ B) :
    Integrable (fun ω ↦ deepIPA net (expectedOutput P X) f (X · ω) t) (P x) := by
  have : IsProbabilityMeasure (P x) := hproc.isProbabilityMeasure x
  obtain ⟨B, hB⟩ := hf
  let term (k : Fin M) (ω : Ω) : ℝ :=
    compensatedIntegral (R k · ω) (fun s ↦ net.propensity k (X s ω))
      (fun s ↦ shiftDiff (net.stoich k) (fun y ↦ varianceOutput P X y f (t - s))
        (rtcPreJumpState net x (R · · ω) s)) 0 t
  have h0_ae : (fun ω ↦ varianceOutput P X (X 0 ω) f (t - 0)) =ᵐ[P x]
      fun _ ↦ varianceOutput P X x f t :=
    (hproc.ae_trajectory x).mono fun ω htraj ↦ by
      dsimp only; rw [htraj.state_nonpos 0 le_rfl, sub_zero]
  have h0_int : Integrable (fun ω ↦ varianceOutput P X (X 0 ω) f (t - 0)) (P x) :=
    (integrable_const (varianceOutput P X x f t)).congr h0_ae.symm
  have hcomp_int : ∀ k : Fin M, Integrable (term k) (P x) := fun k ↦
    (hproc.integrable_and_integral_compensated_of_continuousOn x k le_rfl ht
      (fun y s ↦ shiftDiff (net.stoich k) (fun z ↦ varianceOutput P X z f (t - s)) y)
      (fun y ↦ by
        simp only [shiftDiff_apply]
        have hcont : ∀ z, ContinuousOn (fun s ↦ varianceOutput P X z f (t - s)) (Set.Icc 0 t) :=
          fun z ↦ ((continuous_varianceOutput hproc ⟨B, hB⟩ z).comp
            (continuous_const.sub continuous_id)).continuousOn
        exact (hcont _).fun_sub (hcont y))
      ⟨4 * B ^ 2, fun y s _ ↦ by
        rw [shiftDiff_apply]
        have ha := abs_varianceOutput_le hproc hB (displaceState y (net.stoich k)) (t - s)
        have hb := abs_varianceOutput_le hproc hB y (t - s)
        exact (abs_sub _ _).trans (by linarith)⟩).1
  have hsum_int := MeasureTheory.integrable_finsetSum Finset.univ fun k _ ↦ hcomp_int k
  have hae : (fun ω ↦ deepIPA net (expectedOutput P X) f (X · ω) t) =ᵐ[P x]
      fun ω ↦ varianceOutput P X (X 0 ω) f (t - 0) + ∑ k : Fin M, term k ω := by
    filter_upwards [hproc.pathwise_fc_var x le_rfl ht ⟨B, hB⟩] with ω hω
    simpa only [deepIPA_apply] using hω
  exact (h0_int.add hsum_int).congr hae.symm

/-- Exact unbiasedness of `deepIPA` when `uHat = expectedOutput P X` (`eq:variance_int_rep`,
`eq:1699`): `𝔼_x[deepIPA] = 𝒲(x, f, t)` for any bounded observable `f` and `t ≥ 0`. -/
theorem deepIPA_exact_unbiased {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsReactionProcess net P X R) (x : Fin N → ℕ) {t : ℝ} (ht : 0 ≤ t)
    {f : (Fin N → ℕ) → ℝ} (hf : ∃ B : ℝ, ∀ y, |f y| ≤ B) :
    ∫ ω, deepIPA net (expectedOutput P X) f (X · ω) t ∂(P x) = varianceOutput P X x f t := by
  simp_rw [deepIPA_apply]
  exact (hproc.varianceOutput_eq_expected_integral x ht hf).symm

/-- Exact unbiasedness of `deepIPACV` for any `rho : ℝ` and any bounded time-measurable
variance surrogate `wHat · f` whenever `uHat = expectedOutput P X` (`line 1702`). -/
theorem deepIPACV_unbiased_of_uHat_exact {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsReactionProcess net P X R) (x : Fin N → ℕ) {t : ℝ} (ht : 0 ≤ t)
    {f : (Fin N → ℕ) → ℝ} (hf : ∃ B : ℝ, ∀ y, |f y| ≤ B)
    (wHat : (Fin N → ℕ) → ((Fin N → ℕ) → ℝ) → ℝ → ℝ)
    (hw_meas : ∀ y, Measurable (fun τ ↦ wHat y f τ))
    (hw_bdd : ∃ Bw : ℝ, ∀ y, ∀ τ ∈ Set.Icc 0 t, |wHat y f τ| ≤ Bw) (rho : ℝ) :
    ∫ ω, deepIPACV net (expectedOutput P X) wHat f x (X · ω) (R · · ω) rho t ∂(P x) =
      varianceOutput P X x f t := by
  obtain ⟨Bw, hBw⟩ := hw_bdd
  let term (k : Fin M) (ω : Ω) : ℝ :=
    compensatedIntegral (R k · ω) (fun s ↦ net.propensity k (X s ω))
      (fun s ↦ shiftDiff (net.stoich k) (fun z ↦ wHat z f (t - s))
        (rtcPreJumpState net x (R · · ω) s)) 0 t
  have hcomp : ∀ k : Fin M, Integrable (term k) (P x) ∧ ∫ ω, term k ω ∂(P x) = 0 := fun k ↦ by
    let Φ (y : Fin N → ℕ) (s : ℝ) : ℝ := shiftDiff (net.stoich k) (fun z ↦ wHat z f (t - s)) y
    have hΦ_meas : ∀ y, Measurable (Φ y) := fun y ↦ by
      simp only [Φ, shiftDiff_apply]
      exact ((hw_meas _).comp (measurable_const.sub measurable_id)).fun_sub
        ((hw_meas y).comp (measurable_const.sub measurable_id))
    have hΦ_bdd : ∃ B' : ℝ, ∀ y, ∀ s ∈ Set.Icc 0 t, |Φ y s| ≤ B' := ⟨2 * Bw, fun y s hs ↦ by
      dsimp only [Φ]; rw [shiftDiff_apply]
      have hts : t - s ∈ Set.Icc 0 t := ⟨sub_nonneg.mpr hs.2, sub_le_self t hs.1⟩
      have h1 := hBw (displaceState y (net.stoich k)) (t - s) hts
      have h2 := hBw y (t - s) hts
      exact (abs_sub _ _).trans (by linarith)⟩
    exact ⟨hproc.integrable_compensatedIntegral_state x k le_rfl ht Φ hΦ_meas hΦ_bdd,
      hproc.integral_compensated_state_eq_zero x k le_rfl ht Φ hΦ_meas hΦ_bdd⟩
  have hsum_int : Integrable (fun ω ↦ rho * ∑ k : Fin M, term k ω) (P x) :=
    (MeasureTheory.integrable_finsetSum Finset.univ fun k _ ↦ (hcomp k).1).const_mul rho
  have hcv_zero : (∫ ω, rho * ∑ k : Fin M, term k ω ∂(P x)) = 0 := by
    rw [integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦ (hcomp k).1]
    simp_rw [fun k ↦ (hcomp k).2, Finset.sum_const_zero, mul_zero]
  simp_rw [deepIPACV_apply]
  rw [integral_sub (integrable_deepIPA_exact hproc x ht hf) hsum_int,
    deepIPA_exact_unbiased hproc x ht hf, hcv_zero, sub_zero]

/-- Exact pathwise recovery and zero variance (`eq:fc_int_var`) for `deepIPACV` when
`uHat = expectedOutput P X`, `wHat = varianceOutput P X`, and `rho = 1`. -/
theorem deepIPACV_exact_zero_variance {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsReactionProcess net P X R) (x : Fin N → ℕ) {t : ℝ} (ht : 0 ≤ t)
    {f : (Fin N → ℕ) → ℝ} (hf : ∃ B : ℝ, ∀ y, |f y| ≤ B) :
    ((fun ω ↦ deepIPACV net (expectedOutput P X) (varianceOutput P X) f x
        (X · ω) (R · · ω) 1 t) =ᵐ[P x] fun _ ↦ varianceOutput P X x f t) ∧
      ProbabilityTheory.variance (fun ω ↦ deepIPACV net (expectedOutput P X)
        (varianceOutput P X) f x (X · ω) (R · · ω) 1 t) (P x) = 0 := by
  have : IsProbabilityMeasure (P x) := hproc.isProbabilityMeasure x
  have hae : (fun ω ↦ deepIPACV net (expectedOutput P X) (varianceOutput P X) f x
        (X · ω) (R · · ω) 1 t) =ᵐ[P x] fun _ ↦ varianceOutput P X x f t := by
    filter_upwards [hproc.ae_trajectory x, hproc.pathwise_fc_var x le_rfl ht hf]
      with ω htraj hvar
    rw [deepIPACV_apply, deepIPA_apply, one_mul, hvar, htraj.state_nonpos 0 le_rfl, sub_zero,
      add_sub_cancel_right]
  refine ⟨hae, ?_⟩
  rw [ProbabilityTheory.variance_congr hae,
    ProbabilityTheory.variance_eq_sub (memLp_const (varianceOutput P X x f t))]
  simp [probReal_univ]

end DeepIPAAndDeepIPACV

/-! ### 3. Time Average Variance Constant (TAVC) and DeepTAVC -/

section TimeAverageVarianceConstant

/-- Time Average Variance Constant (TAVC) integral formula (`eq:tavc`, line 1735):
`⟨∑_k λ_k(·) (Δ_{ζ_k} F)², π⟩`. -/
noncomputable def tavcFormula {N M : ℕ} (net : StochasticReactionNetwork N M)
    (F π : (Fin N → ℕ) → ℝ) : ℝ :=
  l2Pairing (fun x ↦ ∑ k : Fin M, net.propensity k x * (shiftDiff (net.stoich k) F x) ^ 2) π

/-- Definitional expansion of `tavcFormula`. -/
theorem tavcFormula_def {N M : ℕ} (net : StochasticReactionNetwork N M)
    (F π : (Fin N → ℕ) → ℝ) :
    tavcFormula net F π =
      l2Pairing (fun x ↦ ∑ k : Fin M, net.propensity k x * (shiftDiff (net.stoich k) F x) ^ 2)
        π := by rfl

/-- Pointwise evaluation rule for `tavcFormula`. -/
@[simp]
theorem tavcFormula_apply {N M : ℕ} (net : StochasticReactionNetwork N M)
    (F π : (Fin N → ℕ) → ℝ) :
    tavcFormula net F π =
      l2Pairing (fun x ↦ ∑ k : Fin M, net.propensity k x * (shiftDiff (net.stoich k) F x) ^ 2)
        π := by rfl

/-- Proof of `eq:tavc` (Appendix A.3, lines 2359–2384): combining the generator carré du champ
product rule `𝔸(F²) = 2 F 𝔸F + ∑_k λ_k (Δ_{ζ_k} F)²` (`net.generator_sq`) with stationary
adjointness `⟨𝔸(F²), π⟩ = ⟨F², ℚπ⟩ = 0` yields `-2 ⟨F 𝔸F, π⟩ = tavcFormula net F π`. -/
theorem tavc_eq {N M : ℕ} (net : StochasticReactionNetwork N M) (F π : (Fin N → ℕ) → ℝ)
    (hstat : net.forwardOperator π = 0)
    (h_post_sq : ∀ k : Fin M,
      Summable fun x ↦ net.propensity k x * F (net.jumpTarget k x) ^ 2 * π x)
    (h_pre_sq : ∀ k : Fin M, Summable fun x ↦ net.propensity k x * F x ^ 2 * π x)
    (h_cross : ∀ k : Fin M,
      Summable fun x ↦ net.propensity k x * F (net.jumpTarget k x) * F x * π x) :
    -2 * l2Pairing (fun x ↦ F x * net.generator F x) π = tavcFormula net F π := by
  have hzero : l2Pairing (net.generator (fun y ↦ F y ^ 2)) π = 0 :=
    net.l2Pairing_generator_eq_zero_of_stationary hstat h_post_sq h_pre_sq
  have hsum_gen : Summable fun x ↦ F x * net.generator F x * π x := by
    have heq : (fun x ↦ F x * net.generator F x * π x) = fun x ↦ ∑ k : Fin M,
        (net.propensity k x * F (net.jumpTarget k x) * F x * π x -
          net.propensity k x * F x ^ 2 * π x) := by
      ext x; rw [StochasticReactionNetwork.generator_apply, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [shiftDiff_apply, ← StochasticReactionNetwork.jumpTarget_apply]; ring
    rw [heq]; exact summable_sum fun k _ ↦ (h_cross k).sub (h_pre_sq k)
  have hsum_tavc : Summable fun x ↦
      (∑ k : Fin M, net.propensity k x * (shiftDiff (net.stoich k) F x) ^ 2) * π x := by
    have heq : (fun x ↦
          (∑ k : Fin M, net.propensity k x * (shiftDiff (net.stoich k) F x) ^ 2) * π x) =
        fun x ↦ ∑ k : Fin M,
          (net.propensity k x * F (net.jumpTarget k x) ^ 2 * π x -
            2 * (net.propensity k x * F (net.jumpTarget k x) * F x * π x) +
            net.propensity k x * F x ^ 2 * π x) := by
      ext x; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [shiftDiff_apply, ← StochasticReactionNetwork.jumpTarget_apply]; ring
    rw [heq]
    exact summable_sum fun k _ ↦ ((h_post_sq k).sub ((h_cross k).mul_left 2)).add (h_pre_sq k)
  have hsplit : (fun x ↦ net.generator (fun y ↦ F y ^ 2) x * π x) =
      fun x ↦ 2 * (F x * net.generator F x * π x) +
        (∑ k : Fin M, net.propensity k x * (shiftDiff (net.stoich k) F x) ^ 2) * π x := by
    ext x; rw [net.generator_sq F x]; ring
  rw [l2Pairing_def] at hzero
  rw [hsplit, (hsum_gen.mul_left 2).tsum_add hsum_tavc, tsum_mul_left] at hzero
  rw [tavcFormula_apply, l2Pairing_def, l2Pairing_def]; linarith

/-- Deep Time Average Variance Constant (DeepTAVC) finite-time ergodic estimator
`t⁻¹ ∫_0^t ∑_k λ_k(X(s)) (Δ_{ζ_k} fHat(X(s)))² ds` (`eq:tav_em`, line 1740). -/
noncomputable def deepTAVC {N M : ℕ} (net : StochasticReactionNetwork N M)
    (fHat : (Fin N → ℕ) → ℝ) (X : ℝ → (Fin N → ℕ)) (t : ℝ) : ℝ :=
  t⁻¹ * ∫ s in (0 : ℝ)..t,
    ∑ k : Fin M, net.propensity k (X s) * (shiftDiff (net.stoich k) fHat (X s)) ^ 2

/-- Definitional expansion of `deepTAVC` as a function of time `t`. -/
theorem deepTAVC_def {N M : ℕ} (net : StochasticReactionNetwork N M)
    (fHat : (Fin N → ℕ) → ℝ) (X : ℝ → (Fin N → ℕ)) :
    deepTAVC net fHat X = fun t ↦ t⁻¹ * ∫ s in (0 : ℝ)..t,
      ∑ k : Fin M, net.propensity k (X s) * (shiftDiff (net.stoich k) fHat (X s)) ^ 2 := by rfl

/-- Pointwise evaluation rule for `deepTAVC`. -/
@[simp]
theorem deepTAVC_apply {N M : ℕ} (net : StochasticReactionNetwork N M)
    (fHat : (Fin N → ℕ) → ℝ) (X : ℝ → (Fin N → ℕ)) (t : ℝ) :
    deepTAVC net fHat X t = t⁻¹ * ∫ s in (0 : ℝ)..t,
      ∑ k : Fin M, net.propensity k (X s) * (shiftDiff (net.stoich k) fHat (X s)) ^ 2 := by rfl

/-- Exact identification of `deepTAVC` as an `ergodicAverage` of the discrete carré du champ
observable `y ↦ ∑_k λ_k(y) (Δ_{ζ_k} fHat(y))²`. -/
theorem deepTAVC_eq_ergodicAverage {N M : ℕ} (net : StochasticReactionNetwork N M)
    (fHat : (Fin N → ℕ) → ℝ) (X : ℝ → (Fin N → ℕ)) (t : ℝ) :
    deepTAVC net fHat X t = ergodicAverage (fun s (_ : Unit) ↦ X s)
      (fun y ↦ ∑ k : Fin M, net.propensity k y * (shiftDiff (net.stoich k) fHat y) ^ 2) t () := by
  rw [deepTAVC_apply, ergodicAverage_apply]

/-- Convergence of `deepTAVC` to `tavcFormula net fHat π` whenever the ergodic theorem holds for
the discrete carré du champ observable (`eq:tavc`, `eq:tav_em`). -/
theorem deepTAVC_tendsto {N M : ℕ} (net : StochasticReactionNetwork N M)
    (fHat π : (Fin N → ℕ) → ℝ) (X : ℝ → (Fin N → ℕ))
    (h_erg : Tendsto (fun t ↦ ergodicAverage (fun s (_ : Unit) ↦ X s)
      (fun y ↦ ∑ k : Fin M, net.propensity k y * (shiftDiff (net.stoich k) fHat y) ^ 2) t ())
      atTop (𝓝 (tavcFormula net fHat π))) :
    Tendsto (fun t ↦ deepTAVC net fHat X t) atTop (𝓝 (tavcFormula net fHat π)) := by
  simpa only [deepTAVC_eq_ergodicAverage] using h_erg

end TimeAverageVarianceConstant

/-! ### 4. Joint Non-Degenerate Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Joint non-degenerate non-vacuity witness for `deepIPA_exact_unbiased`,
`deepIPACV_unbiased_of_uHat_exact`, and `deepIPACV_exact_zero_variance` on
`pureDegradationNetwork 1`, `doobTestObs`, `x = fun _ ↦ 2`, and `t = 1` with strictly positive
output variance `0 < 𝒲(x, doobTestObs, 1)`. -/
theorem deepIPA_pureDegradation_witness :
    let net := pureDegradationNetwork 1 zero_le_one
    let P := pureDegradationMeasure 1
    let X := pureDegradationState
    let R := pureDegradationCount
    let x : Fin 1 → ℕ := fun _ ↦ 2
    let t : ℝ := 1
    0 < varianceOutput P X x doobTestObs t ∧
      (∫ ω, deepIPA net (expectedOutput P X) doobTestObs (X · ω) t ∂(P x) =
        varianceOutput P X x doobTestObs t) ∧
      (∀ rho : ℝ, ∫ ω, deepIPACV net (expectedOutput P X) (varianceOutput P X)
          doobTestObs x (X · ω) (R · · ω) rho t ∂(P x) =
        varianceOutput P X x doobTestObs t) ∧
      ((fun ω ↦ deepIPACV net (expectedOutput P X) (varianceOutput P X)
          doobTestObs x (X · ω) (R · · ω) 1 t) =ᵐ[P x]
        fun _ ↦ varianceOutput P X x doobTestObs t) ∧
      ProbabilityTheory.variance (fun ω ↦ deepIPACV net (expectedOutput P X)
        (varianceOutput P X) doobTestObs x (X · ω) (R · · ω) 1 t) (P x) = 0 := by
  intro net P X R x t
  have hproc := isReactionProcess_pureDegradation zero_lt_one
  have hf_bdd : ∃ B : ℝ, ∀ y, |doobTestObs y| ≤ B :=
    ⟨1, fun y ↦ by rw [abs_of_pos (doobTestObs_pos y)]; exact doobTestObs_le_one y⟩
  have hvar_pos : 0 < varianceOutput P X x doobTestObs t := by
    have h1 : expectedOutput P X x doobTestObs t = (1 - (1 / 2 : ℝ) * Real.exp (-1)) ^ 2 := by
      simpa [P, X, x, t] using doobPureDeathExpectedOutput zero_lt_one x zero_le_one
    have h2 : expectedOutput P X x (fun z ↦ doobTestObs z ^ 2) t =
        (1 - (3 / 4 : ℝ) * Real.exp (-1)) ^ 2 := by
      rw [expectedOutput_pureDegradation zero_lt_one x _ zero_le_one]
      have hbin := add_pow ((1 / 4 : ℝ) * Real.exp (-(1 * 1))) (1 - Real.exp (-(1 * 1))) (x 0)
      have hsum_eq : (1 / 4 : ℝ) * Real.exp (-(1 * 1)) + (1 - Real.exp (-(1 * 1))) =
          1 - (3 / 4 : ℝ) * Real.exp (-1) := by ring
      dsimp only [x, t] at hbin ⊢; rw [hsum_eq] at hbin; rw [hbin]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [doobTestObs_apply, mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num; ring
    rw [hproc.varianceOutput_eq_sub_expectedOutput_sq hf_bdd x t, h1, h2]
    have hp_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
    have hp_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hfac :
        (1 - (3 / 4 : ℝ) * Real.exp (-1)) ^ 2 - ((1 - (1 / 2 : ℝ) * Real.exp (-1)) ^ 2) ^ 2 =
          ((1 / 4 : ℝ) * Real.exp (-1) * (1 - Real.exp (-1))) *
            (1 - (3 / 4 : ℝ) * Real.exp (-1) + (1 - (1 / 2 : ℝ) * Real.exp (-1)) ^ 2) := by
      ring
    rw [hfac]
    exact mul_pos (mul_pos (mul_pos (by norm_num) hp_pos) (sub_pos.mpr hp_lt))
      (by nlinarith [sq_nonneg (1 - (1 / 2 : ℝ) * Real.exp (-1))])
  have hw_meas : ∀ y, Measurable (fun τ ↦ varianceOutput P X y doobTestObs τ) := fun y ↦
    (continuous_varianceOutput hproc hf_bdd y).measurable
  have hw_bdd : ∃ Bw : ℝ, ∀ y, ∀ τ ∈ Set.Icc 0 t, |varianceOutput P X y doobTestObs τ| ≤ Bw :=
    ⟨2, fun y τ _ ↦ by
      have hle := abs_varianceOutput_le hproc (fun z ↦ by
        rw [abs_of_pos (doobTestObs_pos z)]; exact doobTestObs_le_one z) y τ
      dsimp only [P, X]; linarith⟩
  have hzero := deepIPACV_exact_zero_variance hproc x zero_le_one hf_bdd
  refine ⟨hvar_pos, deepIPA_exact_unbiased hproc x zero_le_one hf_bdd,
    fun rho ↦ deepIPACV_unbiased_of_uHat_exact hproc x zero_le_one hf_bdd
      (varianceOutput P X) hw_meas hw_bdd rho,
    hzero.1, hzero.2⟩

/-- Joint non-degenerate non-vacuity witness on `pureDegradationNetwork 1` for the absorbing
stationary distribution `π := Pi.single (fun _ ↦ 0) 1` and the non-constant exact Poisson
solution `F := (pureDegradationSecondMomentSDNet 1).toPoisson.evalReal`, verifying
`net.forwardOperator π = 0`, `ergodicMeanCV_exact_of_poisson`, and `tavc_eq` jointly. -/
theorem stationary_pureDegradation_witness :
    let net := pureDegradationNetwork 1 zero_le_one
    let π : (Fin 1 → ℕ) → ℝ := Pi.single (fun _ ↦ 0) (1 : ℝ)
    let f : (Fin 1 → ℕ) → ℝ := fun y ↦ (y 0 : ℝ) ^ 2
    let F : (Fin 1 → ℕ) → ℝ := (pureDegradationSecondMomentSDNet 1).toPoisson.evalReal
    π (fun _ ↦ 0) = 1 ∧
      net.forwardOperator π = 0 ∧
      F (fun _ ↦ 0) ≠ F (fun _ ↦ 1) ∧
      IsPoissonSolution net 0 f F ∧
      (∀ (X : ℝ → (Fin 1 → ℕ)) {t : ℝ}, t ≠ 0 → ergodicMeanCV net f F X t = 0) ∧
      (∀ (x₀ : Fin 1 → ℕ) {t : ℝ}, t ≠ 0 →
        ProbabilityTheory.variance
          (fun ω ↦ ergodicMeanCV net f F (pureDegradationState · ω) t)
          (pureDegradationMeasure 1 x₀) = 0) ∧
      (-2 * l2Pairing (fun x ↦ F x * net.generator F x) π = tavcFormula net F π) := by
  intro net π f F
  have hpi0 : π (fun _ ↦ 0) = 1 := by simp [π]
  have hstat : net.forwardOperator π = 0 := by
    ext y; rw [StochasticReactionNetwork.forwardOperator_apply, Fin.sum_univ_one, Pi.zero_apply]
    have hdisp_ne : displaceState y (-net.stoich 0) ≠ (fun _ ↦ 0) := fun heq ↦ by
      have h0 := congr_fun heq 0
      rw [displaceState_apply, Pi.neg_apply, pureDegradationNetwork_stoich_apply] at h0; omega
    have hpi_in : π (displaceState y (-net.stoich 0)) = 0 := by simp [π, hdisp_ne]
    have hterm_in : (if IsNonnegDisplaced y (-net.stoich 0) then
        net.propensity 0 (displaceState y (-net.stoich 0)) *
          π (displaceState y (-net.stoich 0)) else 0) = 0 := by split_ifs <;> simp [hpi_in]
    have hterm_out : net.propensity 0 y * π y = 0 := by
      by_cases hy : y = fun _ ↦ 0
      · subst hy; simp [net, pureDegradationNetwork_propensity]
      · simp [π, hy]
    rw [hterm_in, hterm_out, sub_zero]
  have hpoisson : IsPoissonSolution net 0 f F := by
    rw [isPoissonSolution_iff]; intro x; rw [zero_sub]
    exact (pureDegradation_poisson_secondMoment zero_lt_one x).2
  have hnonconst : F (fun _ ↦ 0) ≠ F (fun _ ↦ 1) := by
    intro heq
    have h1 := (pureDegradation_poisson_secondMoment zero_lt_one (fun _ ↦ 1)).2
    have hgen : (pureDegradationNetwork 1 zero_le_one).generator F (fun _ ↦ 1) =
        F (fun _ ↦ 0) - F (fun _ ↦ 1) := by
      rw [StochasticReactionNetwork.generator_apply, Fin.sum_univ_one,
        pureDegradationNetwork_propensity, shiftDiff_apply,
        ← StochasticReactionNetwork.jumpTarget_apply, pureDegradationNetwork_jumpTarget_apply]
      have h0 : (fun (_ : Fin 1) ↦ (1 : ℕ) - 1) = fun _ ↦ 0 := by ext; simp
      rw [h0]; simp
    have hval : (pureDegradationNetwork 1 zero_le_one).generator F (fun _ ↦ 1) = -1 := by
      simpa using h1
    rw [hgen, heq, sub_self] at hval; norm_num at hval
  have h_summ : ∀ (g : (Fin 1 → ℕ) → ℝ), Summable fun x ↦ g x * π x := fun g ↦
    summable_of_ne_finset_zero (s := {(fun _ ↦ 0 : Fin 1 → ℕ)}) fun x hx ↦ by
      rw [Finset.mem_singleton] at hx; simp [π, hx]
  refine ⟨hpi0, hstat, hnonconst, hpoisson,
    fun X t ht ↦ ergodicMeanCV_exact_of_poisson net 0 f F hpoisson X ht,
    fun x₀ t ht ↦ by
      have : IsProbabilityMeasure (pureDegradationMeasure 1 x₀) :=
        (isReactionProcess_pureDegradation zero_lt_one).isProbabilityMeasure x₀
      exact variance_ergodicMeanCV_exact_of_poisson net 0 f F hpoisson
        pureDegradationState ht (pureDegradationMeasure 1 x₀),
    tavc_eq net F π hstat (fun k ↦ h_summ _) (fun k ↦ h_summ _) (fun k ↦ h_summ _)⟩

end NonVacuityWitnesses

end Papers.arxiv_2512_06294
