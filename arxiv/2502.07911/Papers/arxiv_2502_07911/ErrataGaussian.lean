module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerardo Barrera, Michael A. Högele,
   Pauliina Ilmonen, Lauri Viitasaari, "Cut-off phenomenon and asymptotic mixing for
   multivariate general linear processes", arXiv:2502.07911, https://arxiv.org/abs/2502.07911v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2502_07911.Defs

import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Convolution
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Gaussian Profile Left-Tail and Iterated Ornstein–Uhlenbeck Discrepancy Counterexamples

This module constructs explicit, machine-checked Gaussian counterexamples under standard Lean
axioms on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers for the Wasserstein left-tail
and iterated Gaussian Ornstein–Uhlenbeck discrepancies in `arXiv:2502.07911v1`, verifying that each
standing hypothesis or sign convention in the formalization is mathematically necessary. Every
witness satisfies all surrounding non-degeneracy, Hurwitz-stability, centering, sample-path
continuity, and stationarity assumptions of the source text.

## Main declarations

- **Divergence at $-\infty$ of the left-tail Wasserstein cut-off profile**:
  `errata_thm3_5_left_tail_limit_not_one`.
- **Integration-by-parts sign convention and singular-covariance total-variation separation**:
  `errata_prop4_5_ibp_plus_sign_counterexample`, `singularIteratedDrift`,
  `singularIteratedDriver`, `singularIteratedLimitCov`, `singularIteratedNormal`,
  `errata_prop4_5_singular_cov_tv_counterexample`.

## Source correspondence

In `foup_arxiv.tex` (`arXiv:2502.07911v1`):
- Section 3.2, Theorem 3.5 (`\label{th:Wageneral}`, line 601):
  `errata_thm3_5_left_tail_limit_not_one`.
- Subsection 4.1 (line 649) and Subsection 4.5, Proposition 4.5 (lines 781–783, 792):
  `errata_prop4_5_ibp_plus_sign_counterexample`, `singularIteratedDrift`,
  `singularIteratedDriver`, `singularIteratedLimitCov`, `singularIteratedNormal`,
  `errata_prop4_5_singular_cov_tv_counterexample`.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_07911

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Matrix NNReal RealInnerProductSpace

/-! ### Shared Linear Drift and Gaussian Process Helpers -/

section SharedGaussianHelpers

private lemma hasDerivAt_toLp_fin {m : ℕ} {f : ℝ → Fin m → ℝ} {f' : Fin m → ℝ} {s : ℝ}
    (hf : ∀ k : Fin m, HasDerivAt (fun u ↦ f u k) (f' k) s) :
    HasDerivAt (fun u ↦ WithLp.toLp 2 (f u)) (WithLp.toLp 2 f') s :=
  ((EuclideanSpace.equiv (Fin m) ℝ).symm :
    (Fin m → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin m)).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_pi.mpr hf)

private lemma linearDriftFlow_diagonal {m : ℕ} (d : Fin m → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    linearDriftFlow (Matrix.diagonal d) t x =
      WithLp.toLp 2 fun k ↦ Real.exp (-d k * t) * x k := by
  let A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    -Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (Matrix.diagonal d)
  let h : ℝ → EuclideanSpace ℝ (Fin m) :=
    fun s ↦ WithLp.toLp 2 fun k ↦ Real.exp (-d k * s) * x k
  have hsol : ODE.IsLinearSol A 0 h := ODE.isLinearSol_iff.mpr fun s ↦ by
    rw [Pi.zero_apply, add_zero]
    have hA : A (h s) = WithLp.toLp 2 fun k ↦ -d k * (Real.exp (-d k * s) * x k) := by
      ext k; simp [A, h, Matrix.mulVec_diagonal]
    rw [hA]
    exact hasDerivAt_toLp_fin fun k ↦
      (((hasDerivAt_id' s).const_mul (-d k)).exp.mul_const (x k)).congr_deriv (by ring)
  have heq := ODE.eq_exp_smul_of_isLinearSol_zero hsol t 0
  have h0 : h 0 = x := by ext k; simp [h]
  rw [sub_zero, h0, smul_neg, ← neg_smul] at heq
  rw [linearDriftFlow_def]
  exact heq.symm

private lemma linearDriftFlow_one_fin_one (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    linearDriftFlow (1 : Matrix (Fin 1) (Fin 1) ℝ) t x = Real.exp (-t) • x := by
  have h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.diagonal (fun _ ↦ (1 : ℝ)) := by
    ext i j; fin_cases i; fin_cases j; simp
  rw [h1, linearDriftFlow_diagonal]
  ext i; fin_cases i; simp

private lemma rvWassersteinDist_one_shift_right {m : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin m))) [IsProbabilityMeasure P]
    (a : EuclideanSpace ℝ (Fin m)) :
    rvWassersteinDist 1 P (fun ω ↦ ω + a) P id = ‖a‖ := by
  rw [rvWassersteinDist_def, wassersteinDist_def, ENNReal.ofReal_one, Measure.map_id,
    TauCeti.wassersteinEDist_comm measurable_edist,
    TauCeti.wassersteinEDist_map_add_right_eq_enorm measurable_edist le_rfl P a]
  simp [eNorm_eq_nnNorm]

private lemma isGaussianProcess_apply_clm {Ω E T : Type*}
    [NormedAddCommGroup Ω] [NormedSpace ℝ Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (P : Measure Ω) [IsGaussian P] (L : T → Ω →L[ℝ] E) :
    IsGaussianProcess (fun t ω ↦ L t ω) P where
  hasGaussianLaw I := by
    let Φ : Ω →L[ℝ] (I → E) := ContinuousLinearMap.pi fun i : I ↦ L i.1
    have hlaw : @HasGaussianLaw Ω (I → E) _ _ _ (Pi.module I (fun _ ↦ E) ℝ) _
        (fun ω ↦ Φ ω) P :=
      (IsGaussian.hasGaussianLaw_id (μ := P)).map_of_measurable Φ Φ.measurable
    exact hlaw

end SharedGaussianHelpers

/-! ### 1. Divergence at $-\infty$ of the Left-Tail Wasserstein Cut-Off Profile -/

section WassersteinLeftTail

/-- For the canonical scalar Gaussian Ornstein–Uhlenbeck process ($\Lambda = 1$, $x = (1)$,
$\sigma \equiv 1$, $w \equiv 1$, $Z \sim \mathcal{N}(0, 1)$, $S_t = Z$), the $1$-Wasserstein
window discrepancy at shift $r \in \mathbb{R}$ equals $e^{-r}$ identically for every
$\varepsilon > 0$, so its lower limit as $\varepsilon \to 0^+$ diverges to $+\infty$ as
$r \to -\infty$ rather than converging to $1$. -/
theorem errata_thm3_5_left_tail_limit_not_one :
    let Λ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let σ : ℝ → ℝ := fun _ ↦ 1
    let P : Measure (EuclideanSpace ℝ (Fin 1)) := multivariateGaussian 0 1
    let Z : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := id
    let S : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ Z
    let X : ℝ → ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun ε t ω ↦ linearDriftFlow Λ t x + ε • S t ω
    let w : ℝ → ℝ := fun _ ↦ 1
    (-Λ).IsHurwitzStable ∧
    x ≠ 0 ∧
    IsAsymptoticCutoffScale σ ∧
    HasLinearProcessLaw Λ x P X P S ∧
    (∀ r : ℝ, ∀ ε > 0,
      rvWassersteinDist 1 P
        (fun ω ↦ (ε * σ (cutoffTime 1 1 σ ε + r * w ε))⁻¹ •
          X ε (cutoffTime 1 1 σ ε + r * w ε) ω) P Z = Real.exp (-r)) ∧
    (∀ r : ℝ,
      Filter.liminf (fun ε : ℝ ↦
        rvWassersteinDist 1 P
          (fun ω ↦ (ε * σ (cutoffTime 1 1 σ ε + r * w ε))⁻¹ •
            X ε (cutoffTime 1 1 σ ε + r * w ε) ω) P Z) (𝓝[>] (0 : ℝ)) = Real.exp (-r)) ∧
    Tendsto (fun r : ℝ ↦ Real.exp (-r)) atBot atTop ∧
    ¬ Tendsto (fun r : ℝ ↦ Real.exp (-r)) atBot (𝓝 1) := by
  intro Λ x σ P Z S X w
  have hx_ne : x ≠ 0 := by
    intro h0; have := congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) h0; simp [x] at this
  have hx_norm : ‖x‖ = 1 := by rw [PiLp.norm_eq_of_L2]; simp [x]
  have hσ_asymp : IsAsymptoticCutoffScale σ :=
    isAsymptoticCutoffScale_iff.mpr ⟨fun _ _ ↦ zero_lt_one,
      fun η hη ↦ ⟨1, zero_lt_one, 1, zero_lt_one, fun _ _ _ _ ↦ by simpa [σ] using hη⟩⟩
  have heval (r : ℝ) (ε : ℝ) (hε : 0 < ε) :
      rvWassersteinDist 1 P
        (fun ω ↦ (ε * σ (cutoffTime 1 1 σ ε + r * w ε))⁻¹ •
          X ε (cutoffTime 1 1 σ ε + r * w ε) ω) P Z = Real.exp (-r) := by
    have htcut : cutoffTime 1 1 σ ε + r * w ε = -Real.log ε + r := by
      simp [σ, w, cutoffTime_one_const_one, baseCutoffTime_def, Real.log_inv]
    have hfun : (fun ω ↦ (ε * σ (cutoffTime 1 1 σ ε + r * w ε))⁻¹ •
          X ε (cutoffTime 1 1 σ ε + r * w ε) ω) = fun ω ↦ ω + Real.exp (-r) • x := by
      ext ω i; fin_cases i
      rw [htcut]
      simp only [σ, X, S, Z, Λ, id_eq, mul_one, linearDriftFlow_one_fin_one,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [show -(-Real.log ε + r) = Real.log ε + (-r) by ring, Real.exp_add, Real.exp_log hε]
      field_simp [hε.ne']; ring
    rw [hfun, rvWassersteinDist_one_shift_right P (Real.exp (-r) • x), norm_smul,
      Real.norm_of_nonneg (Real.exp_pos (-r)).le, hx_norm, mul_one]
  have : NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  have hliminf (r : ℝ) : Filter.liminf (fun ε : ℝ ↦
      rvWassersteinDist 1 P
        (fun ω ↦ (ε * σ (cutoffTime 1 1 σ ε + r * w ε))⁻¹ •
          X ε (cutoffTime 1 1 σ ε + r * w ε) ω) P Z) (𝓝[>] (0 : ℝ)) = Real.exp (-r) := by
    have hev : (fun ε : ℝ ↦ rvWassersteinDist 1 P
        (fun ω ↦ (ε * σ (cutoffTime 1 1 σ ε + r * w ε))⁻¹ •
          X ε (cutoffTime 1 1 σ ε + r * w ε) ω) P Z) =ᶠ[𝓝[>] (0 : ℝ)]
        fun _ ↦ Real.exp (-r) := by
      filter_upwards [self_mem_nhdsWithin] with ε hε using heval r ε hε
    rw [Filter.liminf_congr hev, Filter.liminf_const]
  have hnot_one : ¬ Tendsto (fun r : ℝ ↦ Real.exp (-r)) atBot (𝓝 1) := fun h1 ↦ by
    obtain ⟨r, hlt, hle⟩ := ((h1.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 3 / 2))).and
      (eventually_le_atBot (-1 : ℝ))).exists
    have hge : (2 : ℝ) ≤ Real.exp (-r) :=
      (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1).trans
        (Real.exp_le_exp.mpr (by linarith))
    linarith
  exact ⟨Matrix.isHurwitzStable_neg_one, hx_ne, hσ_asymp,
    hasLinearProcessLaw_iff.mpr fun _ _ _ _ ↦ rfl, heval, hliminf,
    Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop, hnot_one⟩

end WassersteinLeftTail

/-! ### 2. Integration-by-Parts Sign Convention and Singular-Covariance Iterated Gaussian OU -/

section IteratedGaussianErrata

/-- For the time-constant centered stationary Gaussian driver $D_t(\omega) = \omega \sim
\mathcal{N}(0, 1)$ and Hurwitz-stable scalar drift $\Lambda = 1$, the pathwise stochastic
convolution $S_t$ vanishes identically (matching $D$'s zero increments), whereas the $+$-sign
integration-by-parts expression equals $2(1 - e^{-t})\omega$ and the $+$-sign covariance formula
gives $\Sigma_+ = 4$, whose Gaussian law $\mathcal{N}(0, 4)$ is at total variation distance $1$
from the law $\delta_0$ of $S_t$ for all $t \ge 0$. -/
theorem errata_prop4_5_ibp_plus_sign_counterexample :
    let Λ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let P : Measure (EuclideanSpace ℝ (Fin 1)) := multivariateGaussian 0 1
    let D : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ω ↦ ω
    (-Λ).IsHurwitzStable ∧
    IsGaussianProcess D P ∧
    (∀ t : ℝ, ∫ ω, D t ω ∂P = 0) ∧
    (∀ ω, Continuous (fun t : ℝ ↦ D t ω)) ∧
    (∀ h : ℝ, (fun t ω ↦ D (t + h) ω) = D) ∧
    (∀ t : ℝ, ∀ ω, pathwiseStochasticConv Λ D t ω = 0) ∧
    (∀ t : ℝ, ∀ ω,
      D t ω - linearDriftFlow Λ t (D 0 ω) +
        (∫ s in (0 : ℝ)..t,
          Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ) Λ (linearDriftFlow Λ (t - s) (D s ω))) =
        (2 * (1 - Real.exp (-t))) • ω) ∧
    (∀ t : ℝ, probTvDist (P.map (pathwiseStochasticConv Λ D t))
      (multivariateGaussian 0 ((4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) = 1) ∧
    ¬ Tendsto (fun t : ℝ ↦ probTvDist (P.map (pathwiseStochasticConv Λ D t))
      (multivariateGaussian 0 ((4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)))) atTop (𝓝 0) := by
  intro Λ P D
  have hGP : IsGaussianProcess D P :=
    isGaussianProcess_apply_clm P fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
  have hint_drift (t : ℝ) (ω : EuclideanSpace ℝ (Fin 1)) :
      (∫ s in (0 : ℝ)..t,
        Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ) Λ (linearDriftFlow Λ (t - s) (D s ω))) =
      (1 - Real.exp (-t)) • ω := by
    have hcongr : (fun s : ℝ ↦
        Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ) Λ (linearDriftFlow Λ (t - s) (D s ω))) =
        fun s : ℝ ↦ Real.exp (s - t) • ω := by
      funext s
      dsimp only [Λ, D]
      rw [linearDriftFlow_one_fin_one, map_one (Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ)),
        one_apply_eq_self, show -(t - s) = s - t by ring]
    rw [hcongr, intervalIntegral.integral_smul_const,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ (((hasDerivAt_id' s).sub_const t).exp).congr_deriv (by ring))
        ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (s - t)).intervalIntegrable 0 t),
      sub_self, zero_sub, Real.exp_zero]
  have hconv0 (t : ℝ) (ω : EuclideanSpace ℝ (Fin 1)) : pathwiseStochasticConv Λ D t ω = 0 := by
    rw [pathwiseStochasticConv_def, hint_drift]
    ext i; fin_cases i; simp [D, Λ, linearDriftFlow_one_fin_one]; ring
  have hplus (t : ℝ) (ω : EuclideanSpace ℝ (Fin 1)) :
      D t ω - linearDriftFlow Λ t (D 0 ω) +
        (∫ s in (0 : ℝ)..t,
          Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ) Λ (linearDriftFlow Λ (t - s) (D s ω))) =
        (2 * (1 - Real.exp (-t))) • ω := by
    rw [hint_drift]; ext i; fin_cases i; simp [D, Λ, linearDriftFlow_one_fin_one]; ring
  have htv1 (t : ℝ) : probTvDist (P.map (pathwiseStochasticConv Λ D t))
      (multivariateGaussian 0 ((4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) = 1 := by
    rw [show pathwiseStochasticConv Λ D t = fun _ ↦ 0 from funext (hconv0 t), Measure.map_const,
      measure_univ, one_smul, probTvDist_dirac_left]
    set Q := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1))
      ((4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
    have hpsd : ((4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef :=
      Matrix.PosSemidef.one.smul (by norm_num)
    have hmp := measurePreserving_eval_multivariateGaussian (μ := 0) hpsd (i := (0 : Fin 1))
    have hpre : (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) ⁻¹' {(0 : ℝ)} = {0} := by
      ext x; simp only [mem_preimage, mem_singleton_iff]
      exact ⟨fun h ↦ by ext i; fin_cases i; exact h, fun h ↦ by simp [h]⟩
    have hQ0 : Q {0} = 0 := by
      rw [← hpre, ← Measure.map_apply (by fun_prop) (measurableSet_singleton _), hmp.map_eq]
      exact gaussianReal_absolutelyContinuous 0 (by simp) Real.volume_singleton
    simp [measureReal_def, hQ0]
  refine ⟨Matrix.isHurwitzStable_neg_one, hGP, fun _ ↦ integral_id_multivariateGaussian,
    fun _ ↦ continuous_const, fun _ ↦ rfl, hconv0, hplus, htv1, ?_⟩
  simp_rw [htv1]
  exact fun h ↦ one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)

/-- Diagonal drift matrix $\Lambda = \mathrm{diag}(1, 2, 3)$ on $\mathbb{R}^3$ whose negation
$-\Lambda$ is Hurwitz stable with distinct eigenvalues $-1, -2, -3$. -/
def singularIteratedDrift : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![1, 2, 3]

theorem singularIteratedDrift_def :
    singularIteratedDrift = Matrix.diagonal ![1, 2, 3] := by rfl

/-- Centered, sample-continuous, stationary rank-$2$ Gaussian driver on $\mathbb{R}^3$ driven by
standard two-dimensional Gaussian $\omega \in \mathbb{R}^2$:
$D_t(\omega) = (\omega_0 \cos t + \omega_1 \sin t) (1, 1, 1)^\top$. -/
def singularIteratedDriver (t : ℝ) (ω : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  (ω 0 * Real.cos t + ω 1 * Real.sin t) • WithLp.toLp 2 ![1, 1, 1]

theorem singularIteratedDriver_def (t : ℝ) (ω : EuclideanSpace ℝ (Fin 2)) :
    singularIteratedDriver t ω =
      (ω 0 * Real.cos t + ω 1 * Real.sin t) • WithLp.toLp 2 ![1, 1, 1] := by rfl

@[simp, grind =]
theorem singularIteratedDriver_zero (ω : EuclideanSpace ℝ (Fin 2)) :
    singularIteratedDriver 0 ω = ω 0 • WithLp.toLp 2 ![1, 1, 1] := by
  simp [singularIteratedDriver]

/-- Rank-$2$ positive-semidefinite limiting covariance matrix $\Sigma \in \mathbb{R}^{3 \times 3}$
of `pathwiseStochasticConv singularIteratedDrift singularIteratedDriver t` as $t \to \infty$, with
entries $\Sigma_{j,k} = \frac{1 + (j + 1)(k + 1)}{((j + 1)^2 + 1)((k + 1)^2 + 1)}$. -/
def singularIteratedLimitCov : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun j k : Fin 3 ↦
    (1 + ((j : ℝ) + 1) * ((k : ℝ) + 1)) /
      ((((j : ℝ) + 1) ^ 2 + 1) * (((k : ℝ) + 1) ^ 2 + 1))

theorem singularIteratedLimitCov_def :
    singularIteratedLimitCov = Matrix.of fun j k : Fin 3 ↦
      (1 + ((j : ℝ) + 1) * ((k : ℝ) + 1)) /
        ((((j : ℝ) + 1) ^ 2 + 1) * (((k : ℝ) + 1) ^ 2 + 1)) := by rfl

@[simp, grind =]
theorem singularIteratedLimitCov_apply (j k : Fin 3) :
    singularIteratedLimitCov j k =
      (1 + ((j : ℝ) + 1) * ((k : ℝ) + 1)) /
        ((((j : ℝ) + 1) ^ 2 + 1) * (((k : ℝ) + 1) ^ 2 + 1)) := by rfl

/-- Non-zero normal vector $n = (1, -5, 5)^\top \in \mathbb{R}^3$ spanning the nullspace of
`singularIteratedLimitCov`. -/
def singularIteratedNormal : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1, -5, 5]

theorem singularIteratedNormal_def :
    singularIteratedNormal = WithLp.toLp 2 ![1, -5, 5] := by rfl

private def planarRotMatrix (h : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then Real.cos h else Real.sin h)
    else (if j = 0 then -Real.sin h else Real.cos h)

private def planarRot (h : ℝ) : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  have hmul (a b : ℝ) (hab : a = -b) : planarRotMatrix a * planarRotMatrix b = 1 := by
    subst hab; ext i j; fin_cases i <;> fin_cases j <;>
      simp [planarRotMatrix, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination Real.cos_sq_add_sin_sq b
    · ring
    · ring
    · linear_combination Real.sin_sq_add_cos_sq b
  { toLinearEquiv :=
      { toLinearMap := (planarRotMatrix h).toEuclideanLin
        invFun := (planarRotMatrix (-h)).toEuclideanLin
        left_inv := fun ω ↦ by
          simpa [Matrix.toLpLin_mul] using
            congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A.toEuclideanLin ω)
              (hmul (-h) h rfl)
        right_inv := fun ω ↦ by
          simpa [Matrix.toLpLin_mul] using
            congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A.toEuclideanLin ω)
              (hmul h (-h) (neg_neg h).symm) }
    norm_map' := fun ω ↦ by
      rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]; congr 1
      simp only [LinearEquiv.coe_mk, Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two, planarRotMatrix, Real.norm_eq_abs, sq_abs, Matrix.of_apply,
        ↓reduceIte, Fin.isValue, one_ne_zero]
      linear_combination (ω 0 ^ 2 + ω 1 ^ 2) * Real.cos_sq_add_sin_sq h }

private lemma pathwiseStochasticConv_singularIterated (t : ℝ) (ω : EuclideanSpace ℝ (Fin 2))
    (k : Fin 3) :
    let lam : ℝ := (k : ℝ) + 1
    pathwiseStochasticConv singularIteratedDrift singularIteratedDriver t ω k =
      ((Real.cos t - lam * Real.sin t - Real.exp (-lam * t)) / (lam ^ 2 + 1)) * ω 0 +
      ((lam * Real.cos t + Real.sin t - lam * Real.exp (-lam * t)) / (lam ^ 2 + 1)) * ω 1 := by
  intro lam
  have hlam_eq : ![1, 2, 3] k = lam := by fin_cases k <;> simp [lam] <;> norm_num
  have h1k : (![1, 1, 1] : Fin 3 → ℝ) k = 1 := by fin_cases k <;> rfl
  have hden_pos : 0 < lam ^ 2 + 1 := by positivity
  have hint_coord :
      (∫ s in (0 : ℝ)..t, Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) singularIteratedDrift
        (linearDriftFlow singularIteratedDrift (t - s) (singularIteratedDriver s ω))) k =
      ∫ s in (0 : ℝ)..t,
        lam * Real.exp (-lam * (t - s)) * (ω 0 * Real.cos s + ω 1 * Real.sin s) := by
    have hproj := (EuclideanSpace.proj (𝕜 := ℝ) k).intervalIntegral_comp_comm (μ := volume)
      (f := fun s : ℝ ↦ Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) singularIteratedDrift
        (linearDriftFlow singularIteratedDrift (t - s) (singularIteratedDriver s ω)))
      (((by fun_prop : Continuous fun s : ℝ ↦
        WithLp.toLp 2 fun j : Fin 3 ↦ (![1, 2, 3] j) *
          (Real.exp (-(![1, 2, 3] j) * (t - s)) *
            (ω 0 * Real.cos s + ω 1 * Real.sin s))).intervalIntegrable 0 t).congr fun s _ ↦ by
        ext j
        rw [show (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) singularIteratedDrift
            (linearDriftFlow singularIteratedDrift (t - s) (singularIteratedDriver s ω))).ofLp =
            singularIteratedDrift *ᵥ
              (linearDriftFlow singularIteratedDrift (t - s) (singularIteratedDriver s ω)).ofLp
          from Matrix.ofLp_toEuclideanCLM _ _]
        simp only [singularIteratedDrift_def, singularIteratedDriver_def, linearDriftFlow_diagonal,
          WithLp.ofLp_toLp, Matrix.mulVec_diagonal, PiLp.smul_apply, smul_eq_mul]
        fin_cases j <;> simp)
    change (EuclideanSpace.proj (𝕜 := ℝ) k)
        (∫ s in (0 : ℝ)..t, Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) singularIteratedDrift
          (linearDriftFlow singularIteratedDrift (t - s) (singularIteratedDriver s ω))) = _
    rw [← hproj]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    change ((Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) singularIteratedDrift
        (linearDriftFlow singularIteratedDrift (t - s) (singularIteratedDriver s ω)))).ofLp k = _
    rw [show (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) singularIteratedDrift
        (linearDriftFlow singularIteratedDrift (t - s) (singularIteratedDriver s ω))).ofLp =
        singularIteratedDrift *ᵥ
          (linearDriftFlow singularIteratedDrift (t - s) (singularIteratedDriver s ω)).ofLp
      from Matrix.ofLp_toEuclideanCLM _ _]
    simp [singularIteratedDrift_def, singularIteratedDriver_def, linearDriftFlow_diagonal,
      Matrix.mulVec_diagonal, hlam_eq, h1k]; ring
  let F : ℝ → ℝ := fun s ↦ (lam / (lam ^ 2 + 1)) * Real.exp (-lam * (t - s)) *
      (ω 0 * (lam * Real.cos s + Real.sin s) + ω 1 * (-Real.cos s + lam * Real.sin s))
  have hderiv (s : ℝ) (_ : s ∈ uIcc 0 t) :
      HasDerivAt F
        (lam * Real.exp (-lam * (t - s)) * (ω 0 * Real.cos s + ω 1 * Real.sin s)) s := by
    have hd_exp : HasDerivAt (fun u : ℝ ↦ Real.exp (-lam * (t - u)))
        (lam * Real.exp (-lam * (t - s))) s :=
      ((((hasDerivAt_id' s).const_sub t).const_mul (-lam)).exp).congr_deriv (by ring)
    have hd_trig : HasDerivAt
        (fun u : ℝ ↦
          ω 0 * (lam * Real.cos u + Real.sin u) + ω 1 * (-Real.cos u + lam * Real.sin u))
        (ω 0 * (-lam * Real.sin s + Real.cos s) + ω 1 * (Real.sin s + lam * Real.cos s)) s :=
      ((((Real.hasDerivAt_cos s).const_mul lam |>.add (Real.hasDerivAt_sin s)).const_mul (ω 0)).add
        (((Real.hasDerivAt_cos s).neg.add ((Real.hasDerivAt_sin s).const_mul lam)).const_mul
          (ω 1))).congr_deriv (by ring)
    exact ((hd_exp.const_mul (lam / (lam ^ 2 + 1))).mul hd_trig).congr_deriv
      (by dsimp only; field_simp [hden_pos.ne']; ring)
  have hint_eval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun s : ℝ ↦
      lam * Real.exp (-lam * (t - s)) * (ω 0 * Real.cos s + ω 1 * Real.sin s)).intervalIntegrable
        0 t)
  rw [pathwiseStochasticConv_def]
  change singularIteratedDriver t ω k -
      linearDriftFlow singularIteratedDrift t (singularIteratedDriver 0 ω) k -
      (∫ s in (0 : ℝ)..t, Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) singularIteratedDrift
        (linearDriftFlow singularIteratedDrift (t - s) (singularIteratedDriver s ω))) k = _
  rw [hint_coord, hint_eval]
  simp only [singularIteratedDriver_def, singularIteratedDrift_def, linearDriftFlow_diagonal,
    WithLp.ofLp_toLp, PiLp.smul_apply, smul_eq_mul, h1k, mul_one, Real.cos_zero, Real.sin_zero,
    add_zero, hlam_eq, F, sub_self, mul_zero, Real.exp_zero, sub_zero]
  field_simp [hden_pos.ne']; ring

/-- For the Hurwitz-stable diagonal drift $\Lambda = \mathrm{diag}(1, 2, 3)$ on $\mathbb{R}^3$ and
the centered, continuous, stationary Gaussian driver $D_t(\omega) = (\omega_0 \cos t + \omega_1
\sin t)(1, 1, 1)^\top$ under $\mathbb{P} = \mathcal{N}(0, I_2)$, the limiting covariance matrix
$\Sigma$ is positive semidefinite of rank $2$ (not positive definite) with null vector
$n = (1, -5, 5)^\top$: at every $t > 0$, $\mathcal{N}(0, \Sigma)$ assigns full mass $1$ to the
hyperplane $\{y \mid \langle n, y \rangle = 0\}$ while $\mathrm{Law}(S_t)$ assigns measure $0$ to
it, yielding $\mathrm{d}_{\mathrm{TV}}(\mathrm{Law}(S_t), \mathcal{N}(0, \Sigma)) = 1$ for all
$t > 0$. -/
theorem errata_prop4_5_singular_cov_tv_counterexample :
    let P : Measure (EuclideanSpace ℝ (Fin 2)) := stdGaussian (EuclideanSpace ℝ (Fin 2))
    (-singularIteratedDrift).IsHurwitzStable ∧
    IsGaussianProcess singularIteratedDriver P ∧
    (∀ t : ℝ, ∫ ω, singularIteratedDriver t ω ∂P = 0) ∧
    (∀ ω, Continuous (fun t : ℝ ↦ singularIteratedDriver t ω)) ∧
    (∀ h : ℝ, ∃ R : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2),
      MeasurePreserving R P P ∧
      ∀ t ω, singularIteratedDriver (t + h) ω = singularIteratedDriver t (R ω)) ∧
    singularIteratedLimitCov.PosSemidef ∧
    ¬ singularIteratedLimitCov.PosDef ∧
    singularIteratedLimitCov *ᵥ WithLp.ofLp singularIteratedNormal = 0 ∧
    (∀ t > 0,
      probTvDist
        (P.map (pathwiseStochasticConv singularIteratedDrift singularIteratedDriver t))
        (multivariateGaussian 0 singularIteratedLimitCov) = 1) ∧
    ¬ Tendsto (fun t : ℝ ↦
      probTvDist
        (P.map (pathwiseStochasticConv singularIteratedDrift singularIteratedDriver t))
        (multivariateGaussian 0 singularIteratedLimitCov)) atTop (𝓝 0) := by
  intro P
  have hHurwitz : (-singularIteratedDrift).IsHurwitzStable := by
    have hneg : -singularIteratedDrift = Matrix.diagonal ![-1, -2, -3] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [singularIteratedDrift_def]
    rw [hneg, Matrix.isHurwitzStable_diagonal_iff]; intro i; fin_cases i <;> norm_num
  let Ldrv (t : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ((Real.cos t • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) +
      (Real.sin t • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))).smulRight (WithLp.toLp 2 ![1, 1, 1])
  have hLdrv_eq (t : ℝ) (ω : EuclideanSpace ℝ (Fin 2)) :
      singularIteratedDriver t ω = Ldrv t ω := by
    ext k; simp [singularIteratedDriver_def, Ldrv, mul_comm]
  have hGP : IsGaussianProcess singularIteratedDriver P := by
    simpa only [← hLdrv_eq] using isGaussianProcess_apply_clm P Ldrv
  have hmean (t : ℝ) : ∫ ω, singularIteratedDriver t ω ∂P = 0 := by
    simp_rw [hLdrv_eq]
    change ∫ ω, Ldrv t (id ω) ∂P = 0
    rw [(Ldrv t).integral_comp_comm (IsGaussian.integrable_id (μ := P))]
    simp [P, integral_id_stdGaussian]
  have hstat (h : ℝ) : ∃ R : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2),
      MeasurePreserving R P P ∧
      ∀ t ω, singularIteratedDriver (t + h) ω = singularIteratedDriver t (R ω) :=
    ⟨planarRot h, ⟨(planarRot h).continuous.measurable, stdGaussian_map (planarRot h)⟩,
      fun t ω ↦ by
        rw [singularIteratedDriver_def, singularIteratedDriver_def]
        congr 1
        simp [planarRot, planarRotMatrix, Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec,
          dotProduct, Fin.sum_univ_two, Real.cos_add, Real.sin_add]; ring⟩
  let Bmat : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun j i ↦
    if i = 0 then 1 / (((j : ℝ) + 1) ^ 2 + 1) else ((j : ℝ) + 1) / (((j : ℝ) + 1) ^ 2 + 1)
  have hfac : singularIteratedLimitCov = Bmat * Bmatᵀ := by
    ext j k; fin_cases j <;> fin_cases k <;>
      simp only [singularIteratedLimitCov_apply, Bmat, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_two, Matrix.of_apply, ↓reduceIte, Fin.isValue, one_ne_zero] <;>
      norm_num
  have hpsd : singularIteratedLimitCov.PosSemidef := by
    rw [hfac, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_self_mul_conjTranspose Bmat
  have hnull : singularIteratedLimitCov *ᵥ WithLp.ofLp singularIteratedNormal = 0 := by
    ext j; fin_cases j <;>
      simp only [singularIteratedLimitCov_apply, singularIteratedNormal_def, WithLp.ofLp_toLp,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.zero_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Fin.isValue] <;>
      dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
        Nat.cast_ofNat] <;> norm_num
  have hnot_pd : ¬ singularIteratedLimitCov.PosDef := fun hpd ↦ by
    have hne : WithLp.ofLp singularIteratedNormal ≠ 0 := fun h0 ↦ by
      have := congrFun h0 0; simp [singularIteratedNormal_def] at this
    have hpos := hpd.dotProduct_mulVec_pos hne
    rw [star_trivial, hnull, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos
  have htv_one (t : ℝ) (ht : 0 < t) :
      probTvDist
        (P.map (pathwiseStochasticConv singularIteratedDrift singularIteratedDriver t))
        (multivariateGaussian 0 singularIteratedLimitCov) = 1 := by
    have hS_meas :
        Measurable (pathwiseStochasticConv singularIteratedDrift singularIteratedDriver t) := by
      rw [show pathwiseStochasticConv singularIteratedDrift singularIteratedDriver t =
          fun ω ↦ WithLp.toLp 2 fun k : Fin 3 ↦
            (((Real.cos t - ((k : ℝ) + 1) * Real.sin t - Real.exp (-((k : ℝ) + 1) * t)) /
              (((k : ℝ) + 1) ^ 2 + 1)) * ω 0 +
            ((((k : ℝ) + 1) * Real.cos t + Real.sin t -
              ((k : ℝ) + 1) * Real.exp (-((k : ℝ) + 1) * t)) /
              (((k : ℝ) + 1) ^ 2 + 1)) * ω 1) from by
        ext ω k; exact pathwiseStochasticConv_singularIterated t ω k]
      exact (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurable.comp
        (measurable_pi_iff.mpr fun _ ↦ by fun_prop)
    set μt := P.map (pathwiseStochasticConv singularIteratedDrift singularIteratedDriver t)
    set ν := multivariateGaussian 0 singularIteratedLimitCov
    have : IsProbabilityMeasure μt :=
      (Measure.isProbabilityMeasure_map_iff hS_meas.aemeasurable).mpr inferInstance
    let Hn : Set (EuclideanSpace ℝ (Fin 3)) := {y | ⟪singularIteratedNormal, y⟫ = 0}
    have hHn_meas : MeasurableSet Hn :=
      (isClosed_eq (continuous_const.inner continuous_id) continuous_const).measurableSet
    let Nmat : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of fun _ j ↦ singularIteratedNormal j
    have hHn_pre : Hn = Nmat.toEuclideanLin ⁻¹' {(0 : EuclideanSpace ℝ (Fin 1))} := by
      ext y; simp only [Hn, Set.mem_ofPred_eq, mem_preimage, mem_singleton_iff]
      have hNy : Nmat.toEuclideanLin y 0 = ⟪singularIteratedNormal, y⟫ := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        simp [Nmat, Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three, mul_comm]
      rw [← hNy]
      exact ⟨fun h ↦ by ext i; fin_cases i; exact h, fun h ↦ by simp [h]⟩
    have hNCov : Nmat * singularIteratedLimitCov * Nmatᵀ = 0 := by
      ext i j; fin_cases i; fin_cases j
      simp only [Nmat, singularIteratedLimitCov_apply, singularIteratedNormal_def,
        WithLp.ofLp_toLp, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Fin.sum_univ_three, Matrix.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Fin.isValue]
      dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
        Nat.cast_ofNat]
      norm_num
    have hν_Hn : ν.real Hn = 1 := by
      have hν_map : ν.map Nmat.toEuclideanLin = Measure.dirac 0 := by
        simpa [hNCov, TauCeti.Probability.multivariateGaussian_zero_right] using
          TauCeti.Probability.map_affine_multivariateGaussian
            (0 : EuclideanSpace ℝ (Fin 3)) hpsd Nmat 0
      rw [hHn_pre, ← map_measureReal_apply (by fun_prop) (measurableSet_singleton _), hν_map]
      simp [measureReal_def]
    let α : ℝ := -(1 / 2 : ℝ) * Real.exp (-t) * (1 - Real.exp (-t)) ^ 2
    let β : ℝ := -(1 / 2 : ℝ) * Real.exp (-t) + 2 * Real.exp (-2 * t) -
      (3 / 2 : ℝ) * Real.exp (-3 * t)
    have hα_ne : α ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (Real.exp_pos _).ne')
      (pow_ne_zero 2 (by linarith [Real.exp_lt_one_iff.mpr (show -t < 0 by linarith)]))
    let Mt : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then α else β
    let Vt : Matrix (Fin 1) (Fin 1) ℝ := Mt * Mtᵀ
    have hMt_law : P.map Mt.toEuclideanLin = multivariateGaussian 0 Vt := by
      rw [show P = multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) from
        multivariateGaussian_zero_one.symm]
      simpa [Vt] using TauCeti.Probability.map_affine_multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin 2)) Matrix.PosSemidef.one Mt 0
    have hVt_psd : Vt.PosSemidef := by
      dsimp only [Vt]
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact Matrix.posSemidef_self_mul_conjTranspose Mt
    have hVt_pos : 0 < Vt 0 0 := by
      rw [show Vt 0 0 = α ^ 2 + β ^ 2 from by
        simp [Vt, Mt, Matrix.mul_apply, Fin.sum_univ_two]; ring]
      exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hα_ne) (sq_nonneg β)
    have hmp0 := measurePreserving_eval_multivariateGaussian (μ := 0) hVt_psd (i := (0 : Fin 1))
    have hpre_ω : (pathwiseStochasticConv singularIteratedDrift singularIteratedDriver t) ⁻¹' Hn =
        ((fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) ∘ Mt.toEuclideanLin) ⁻¹' {(0 : ℝ)} := by
      ext ω
      simp only [Hn, mem_preimage, Set.mem_ofPred_eq, Function.comp_apply, mem_singleton_iff]
      have h0 := pathwiseStochasticConv_singularIterated t ω 0
      have h1 := pathwiseStochasticConv_singularIterated t ω 1
      have h2 := pathwiseStochasticConv_singularIterated t ω 2
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp only [singularIteratedNormal_def, WithLp.ofLp_toLp, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, RCLike.inner_apply,
        conj_trivial, Mt, Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Matrix.of_apply, ↓reduceIte, Fin.isValue, one_ne_zero]
      dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
        Nat.cast_ofNat, α, β] at h0 h1 h2 ⊢
      rw [h0, h1, h2]
      have he2' : Real.exp (-2 * t) = (Real.exp (-t)) ^ 2 := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      have he3' : Real.exp (-3 * t) = (Real.exp (-t)) ^ 3 := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      norm_num
      simp only [show -(2 * t) = -2 * t by ring, show -(3 * t) = -3 * t by ring, he2', he3']
      ring_nf
    have hnull_μ : μt Hn = 0 := by
      rw [Measure.map_apply hS_meas hHn_meas, hpre_ω, Set.preimage_comp,
        ← Measure.map_apply (f := Mt.toEuclideanLin) (by fun_prop)
          ((measurableSet_singleton _).preimage (by fun_prop)),
        hMt_law, ← Measure.map_apply (f := fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0)
          (by fun_prop) (measurableSet_singleton _), hmp0.map_eq]
      exact gaussianReal_absolutelyContinuous 0 (Real.toNNReal_pos.mpr hVt_pos).ne'
        Real.volume_singleton
    refine le_antisymm (probTvDist_le_one μt ν) ?_
    have hbd := abs_measureReal_sub_le_probTvDist μt ν hHn_meas
    rw [show μt.real Hn = 0 by simp [measureReal_def, hnull_μ], hν_Hn] at hbd
    norm_num at hbd; exact hbd
  refine ⟨hHurwitz, hGP, hmean, fun ω ↦ by simp_rw [singularIteratedDriver_def]; fun_prop,
    hstat, hpsd, hnot_pd, hnull, htv_one, fun hlim ↦ ?_⟩
  exact one_ne_zero (tendsto_nhds_unique
    (hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ htv_one t ht))
    tendsto_const_nhds).symm

end IteratedGaussianErrata

end Papers.arxiv_2502_07911

end
