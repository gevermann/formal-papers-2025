module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tadashi Wadayama, "Mutual Information Estimation
via Score-to-Fisher Bridge for Nonlinear Gaussian Noise Channels", arXiv:2510.05496 (v3),
https://arxiv.org/abs/2510.05496. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Probability.CentralLimitTheorem
public import Papers.arxiv_2510_05496.MMSEAndDSM

import Mathlib.Probability.StrongLaw
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Monte Carlo Fisher Estimation, Limit Theorems, and Noise-Conditional DSM

Formalization of finite-sample and asymptotic Monte Carlo Fisher information estimation, plug-in
score stability, and Scheme B noise-conditional denoising score matching for AWGN channels on
`EuclideanSpace ℝ (Fin n)`:

1. **Monte Carlo Fisher estimator and plug-in stability**:
   - Finite-sample (`mcFisherEstimator`) and sequence (`mcFisherEstimatorSeq`) Monte Carlo Fisher
     information estimators `N⁻¹ ∑ ‖s(y_i)‖²`.
   - Population plug-in Fisher information `plugInFisherInfo` and quantitative Fisher-divergence
     stability bound `|J_plug(s_θ) - J(Y_t)| ≤ 2 √(J(Y_t) D_F(s_θ ‖ s_{Y_t})) + D_F(s_θ ‖ s_{Y_t})`
     (`abs_plugInFisherInfo_sub_awgnFisherInfo_le`).
   - Exact finite-sample unbiasedness (`integral_mcFisherEstimator`) and `O(N⁻¹)` MSE decay
     (`integral_mcFisherEstimator_sub_sq`).
2. **Strong Law of Large Numbers and Central Limit Theorem**:
   - Almost sure consistency `tendsto_mcFisherEstimatorSeq_ae`: for pairwise-independent,
     identically distributed samples `Y_k ∼ μ_{Y_t}` (`t > 0`),
     `mcFisherEstimatorSeq (awgnScoreVec μX t) Y N ω → awgnFisherInfo μX t` almost surely,
     with unconditional integrability of `‖s_{Y_t}(Y_0)‖²`.
   - Asymptotic normality `tendstoInDistribution_mcFisherEstimatorSeq`: for i.i.d. samples
     `Y_k ∼ μ_{Y_t}` with finite variance `Var[‖s_{Y_t}(Y_0)‖²]`,
     `√N * (mcFisherEstimatorSeq (awgnScoreVec μX t) Y N - J(Y_t)) ⇒ N(0, Var[‖s_{Y_t}(Y_0)‖²])`.
3. **Noise-conditional denoising score matching (Scheme B)**:
   - Weighted noise-conditional objective `noiseConditionalDSMLoss` and Fisher divergence
     `noiseConditionalFisherDivergence`.
   - Weighted Vincent decomposition
     (`noiseConditionalDSMLoss_eq_noiseConditionalFisherDivergence_add`) and global optimality of
     `(y, t) ↦ awgnScoreVec μX t y` (`noiseConditionalDSMLoss_awgnScoreVec_le`).

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2510.05496».mcFisherEstimator`, `Papers.«arxiv-2510.05496».mcFisherEstimatorSeq`,
  `Papers.«arxiv-2510.05496».mcFisherEstimatorSeq_eq_mcFisherEstimator`,
  `Papers.«arxiv-2510.05496».plugInFisherInfo`,
  `Papers.«arxiv-2510.05496».plugInFisherInfo_awgnScoreVec`,
  `Papers.«arxiv-2510.05496».abs_plugInFisherInfo_sub_awgnFisherInfo_le`,
  `Papers.«arxiv-2510.05496».integral_mcFisherEstimator`,
  `Papers.«arxiv-2510.05496».integral_mcFisherEstimator_sub_sq`.
- `Papers.«arxiv-2510.05496».integrable_norm_awgnScoreVec_sq_comp`,
  `Papers.«arxiv-2510.05496».integral_norm_awgnScoreVec_sq_comp`,
  `Papers.«arxiv-2510.05496».tendsto_mcFisherEstimatorSeq_ae`,
  `Papers.«arxiv-2510.05496».tendstoInDistribution_mcFisherEstimatorSeq`.
- `Papers.«arxiv-2510.05496».noiseConditionalDSMLoss`,
  `Papers.«arxiv-2510.05496».noiseConditionalFisherDivergence`,
  `Papers.«arxiv-2510.05496».noiseConditionalFisherDivergence_awgnScoreVec`,
  `Papers.«arxiv-2510.05496».noiseConditionalDSMLoss_eq_noiseConditionalFisherDivergence_add`,
  `Papers.«arxiv-2510.05496».noiseConditionalDSMLoss_awgnScoreVec_le`.

## Source correspondence

- Section III-C (Estimation of Fisher Information): `mcFisherEstimator`, `mcFisherEstimatorSeq`,
  `plugInFisherInfo`, `plugInFisherInfo_awgnScoreVec`,
  `abs_plugInFisherInfo_sub_awgnFisherInfo_le`, `integral_mcFisherEstimator`,
  `integral_mcFisherEstimator_sub_sq`, `tendsto_mcFisherEstimatorSeq_ae`,
  `tendstoInDistribution_mcFisherEstimatorSeq`.
- Section IV-A, Equation (42) (Scheme B noise-conditional DSM): `noiseConditionalDSMLoss`,
  `noiseConditionalFisherDivergence`, `noiseConditionalFisherDivergence_awgnScoreVec`,
  `noiseConditionalDSMLoss_eq_noiseConditionalFisherDivergence_add`,
  `noiseConditionalDSMLoss_awgnScoreVec_le`.
-/

public section
noncomputable section

namespace Papers.arxiv_2510_05496

open Filter Function InformationTheory InnerProductSpace MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Monte Carlo Fisher Estimator and Plug-In Score Stability -/

section MonteCarloAndPlugInFisher

/-- Finite-sample Monte Carlo Fisher information estimator
`Ĵ_t = N⁻¹ ∑_{i=1}^N ‖s(y_i)‖²` from `N` channel output samples `y : Fin N → ℝ^n` and a score
vector field `s : ℝ^n → ℝ^n`. -/
def mcFisherEstimator {n N : ℕ}
    (s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (y : Fin N → EuclideanSpace ℝ (Fin n)) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, ‖s (y i)‖ ^ 2

theorem mcFisherEstimator_def {n N : ℕ}
    (s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    mcFisherEstimator (N := N) s = fun y ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖s (y i)‖ ^ 2 := by rfl

@[simp, grind =]
theorem mcFisherEstimator_apply {n N : ℕ}
    (s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (y : Fin N → EuclideanSpace ℝ (Fin n)) :
    mcFisherEstimator s y = (N : ℝ)⁻¹ * ∑ i : Fin N, ‖s (y i)‖ ^ 2 := by rfl

theorem mcFisherEstimator_nonneg {n N : ℕ}
    (s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (y : Fin N → EuclideanSpace ℝ (Fin n)) :
    0 ≤ mcFisherEstimator s y :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Sequence form of the Monte Carlo Fisher information estimator
`Ĵ_{t,N}(ω) = N⁻¹ ∑_{k < N} ‖s(Y_k(ω))‖²` evaluated along a sample sequence
`Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)`. -/
def mcFisherEstimatorSeq {Ω : Type*} {n : ℕ}
    (s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (N : ℕ) (ω : Ω) : ℝ :=
  (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, ‖s (Y k ω)‖ ^ 2

theorem mcFisherEstimatorSeq_def {Ω : Type*} {n : ℕ}
    (s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (N : ℕ) :
    mcFisherEstimatorSeq s Y N =
      fun ω ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, ‖s (Y k ω)‖ ^ 2 := by rfl

@[simp, grind =]
theorem mcFisherEstimatorSeq_apply {Ω : Type*} {n : ℕ}
    (s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (N : ℕ) (ω : Ω) :
    mcFisherEstimatorSeq s Y N ω =
      (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, ‖s (Y k ω)‖ ^ 2 := by rfl

theorem mcFisherEstimatorSeq_nonneg {Ω : Type*} {n : ℕ}
    (s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (N : ℕ) (ω : Ω) :
    0 ≤ mcFisherEstimatorSeq s Y N ω :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The `N`-sample prefix of `mcFisherEstimatorSeq` coincides with `mcFisherEstimator` on
`Fin N`. -/
theorem mcFisherEstimatorSeq_eq_mcFisherEstimator {Ω : Type*} {n : ℕ}
    (s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (N : ℕ) (ω : Ω) :
    mcFisherEstimatorSeq s Y N ω = mcFisherEstimator s (fun i : Fin N ↦ Y i ω) := by
  rw [mcFisherEstimatorSeq_apply, mcFisherEstimator_apply,
    Fin.sum_univ_eq_sum_range (fun k ↦ ‖s (Y k ω)‖ ^ 2)]

/-- Population plug-in Fisher information functional
`J_plug(s_θ) = E_{y ∼ p_{Y_t}}[‖s_θ(y)‖²] = ∫ y, p_{Y_t}(y) * ‖s_θ(y)‖²` evaluated at a learned
score vector field `s_θ : ℝ^n → ℝ^n`. -/
def plugInFisherInfo {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n))) (t : ℝ)
    (sθ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ y, awgnMarginalPDF μX t y * ‖sθ y‖ ^ 2

theorem plugInFisherInfo_def {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n))) (t : ℝ) :
    plugInFisherInfo μX t = fun sθ ↦ ∫ y, awgnMarginalPDF μX t y * ‖sθ y‖ ^ 2 := by rfl

@[simp, grind =]
theorem plugInFisherInfo_apply {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n))) (t : ℝ)
    (sθ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    plugInFisherInfo μX t sθ = ∫ y, awgnMarginalPDF μX t y * ‖sθ y‖ ^ 2 := by rfl

theorem plugInFisherInfo_nonneg {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n))) (t : ℝ)
    (sθ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    0 ≤ plugInFisherInfo μX t sθ :=
  integral_nonneg fun y ↦ mul_nonneg (awgnMarginalPDF_nonneg μX t y) (sq_nonneg _)

/-- At the true score `s_θ = awgnScoreVec μX t`, `plugInFisherInfo` recovers the exact Fisher
information `awgnFisherInfo μX t`. -/
theorem plugInFisherInfo_awgnScoreVec {n : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin n))) (t : ℝ) :
    plugInFisherInfo μX t (awgnScoreVec μX t) = awgnFisherInfo μX t := by
  rw [plugInFisherInfo_apply, awgnFisherInfo_eq_integral_norm_awgnScoreVec_sq]

/-- **Plug-in Fisher-divergence stability bound**:
for every Borel probability measure `μ_X` on `EuclideanSpace ℝ (Fin n)`, `t > 0`, and measurable
score model `s_θ : ℝ^n → ℝ^n` with finite Fisher divergence
`D_F(s_θ ‖ s_{Y_t}) = awgnFisherDivergence μX t sθ`,
`|J_plug(s_θ) - J(Y_t)| ≤ 2 √(J(Y_t) * D_F(s_θ ‖ s_{Y_t})) + D_F(s_θ ‖ s_{Y_t})`. -/
theorem abs_plugInFisherInfo_sub_awgnFisherInfo_le {n : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μX] {t : ℝ} (ht : 0 < t)
    {sθ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsθ : AEStronglyMeasurable sθ volume)
    (hF : Integrable (fun y ↦ ‖sθ y - awgnScoreVec μX t y‖ ^ 2 * awgnMarginalPDF μX t y) volume) :
    |plugInFisherInfo μX t sθ - awgnFisherInfo μX t| ≤
      2 * Real.sqrt (awgnFisherInfo μX t * awgnFisherDivergence μX t sθ) +
        awgnFisherDivergence μX t sθ := by
  set a : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y ↦ ‖awgnScoreVec μX t y‖ * Real.sqrt (awgnMarginalPDF μX t y)
  set b : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y ↦ ‖sθ y - awgnScoreVec μX t y‖ * Real.sqrt (awgnMarginalPDF μX t y)
  have ha_sq : (fun y ↦ a y ^ 2) =
      fun y ↦ awgnMarginalPDF μX t y * ‖awgnScoreVec μX t y‖ ^ 2 :=
    funext fun y ↦ by
      dsimp only [a]
      rw [mul_pow, Real.sq_sqrt (awgnMarginalPDF_nonneg μX t y), mul_comm]
  have hb_sq : (fun y ↦ b y ^ 2) =
      fun y ↦ ‖sθ y - awgnScoreVec μX t y‖ ^ 2 * awgnMarginalPDF μX t y :=
    funext fun y ↦ by
      dsimp only [b]
      rw [mul_pow, Real.sq_sqrt (awgnMarginalPDF_nonneg μX t y)]
  have ha_int : Integrable (fun y ↦ a y ^ 2) volume := by
    rw [ha_sq]
    exact integrable_awgnMarginalPDF_mul_norm_awgnScoreVec_sq μX ht
  have hb_int : Integrable (fun y ↦ b y ^ 2) volume := by
    rw [hb_sq]
    exact hF
  have ha_meas : AEStronglyMeasurable a volume :=
    ((continuous_awgnScoreVec μX ht).norm.mul
      (continuous_awgnMarginalPDF μX t).sqrt).aestronglyMeasurable
  have hb_meas : AEStronglyMeasurable b volume :=
    (hsθ.sub (continuous_awgnScoreVec μX ht).aestronglyMeasurable).norm.mul
      (continuous_awgnMarginalPDF μX t).sqrt.aestronglyMeasurable
  have ha_lp : MemLp a 2 volume := (memLp_two_iff_integrable_sq ha_meas).mpr ha_int
  have hb_lp : MemLp b 2 volume := (memLp_two_iff_integrable_sq hb_meas).mpr hb_int
  have hab_int : Integrable (fun y ↦ a y * b y) volume := ha_lp.integrable_mul hb_lp
  have hdom_int : Integrable (fun y ↦ 2 * (a y * b y) + b y ^ 2) volume :=
    (hab_int.const_mul 2).add hb_int
  have hpt_abs (y : EuclideanSpace ℝ (Fin n)) :
      |awgnMarginalPDF μX t y * ‖sθ y‖ ^ 2 -
          awgnMarginalPDF μX t y * ‖awgnScoreVec μX t y‖ ^ 2| ≤
        2 * (a y * b y) + b y ^ 2 := by
    set u := awgnScoreVec μX t y
    set v := sθ y - awgnScoreVec μX t y
    have hs_eq : sθ y = u + v := (add_sub_cancel u (sθ y)).symm
    have hnorm_diff : ‖sθ y‖ ^ 2 - ‖u‖ ^ 2 = 2 * ⟪u, v⟫ + ‖v‖ ^ 2 := by
      rw [hs_eq, norm_add_sq_real]
      ring
    have habs_diff : |‖sθ y‖ ^ 2 - ‖u‖ ^ 2| ≤ 2 * (‖u‖ * ‖v‖) + ‖v‖ ^ 2 := by
      rw [hnorm_diff]
      refine (abs_add_le (2 * ⟪u, v⟫) (‖v‖ ^ 2)).trans ?_
      rw [abs_mul, abs_of_pos two_pos, abs_of_nonneg (sq_nonneg ‖v‖)]
      gcongr
      exact abs_real_inner_le_norm u v
    have hp_nn : 0 ≤ awgnMarginalPDF μX t y := awgnMarginalPDF_nonneg μX t y
    have hab_eq : a y * b y = (‖u‖ * ‖v‖) * awgnMarginalPDF μX t y := by
      dsimp only [a, b, u, v]
      calc (‖u‖ * Real.sqrt (awgnMarginalPDF μX t y)) *
              (‖v‖ * Real.sqrt (awgnMarginalPDF μX t y))
          = (‖u‖ * ‖v‖) *
              (Real.sqrt (awgnMarginalPDF μX t y) * Real.sqrt (awgnMarginalPDF μX t y)) := by ring
        _ = (‖u‖ * ‖v‖) * awgnMarginalPDF μX t y := by
              rw [Real.mul_self_sqrt hp_nn]
    have hb2_eq : b y ^ 2 = ‖v‖ ^ 2 * awgnMarginalPDF μX t y := by
      dsimp only [b, v]
      rw [mul_pow, Real.sq_sqrt hp_nn]
    rw [← mul_sub, abs_mul, abs_of_nonneg hp_nn, hab_eq, hb2_eq]
    calc awgnMarginalPDF μX t y * |‖sθ y‖ ^ 2 - ‖u‖ ^ 2|
        ≤ awgnMarginalPDF μX t y * (2 * (‖u‖ * ‖v‖) + ‖v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left habs_diff hp_nn
      _ = 2 * (‖u‖ * ‖v‖ * awgnMarginalPDF μX t y) + ‖v‖ ^ 2 * awgnMarginalPDF μX t y := by ring
  have ha_int' : Integrable
      (fun y ↦ awgnMarginalPDF μX t y * ‖awgnScoreVec μX t y‖ ^ 2) volume :=
    integrable_awgnMarginalPDF_mul_norm_awgnScoreVec_sq μX ht
  have hsθ_int : Integrable (fun y ↦ awgnMarginalPDF μX t y * ‖sθ y‖ ^ 2) volume := by
    have hdiff_int : Integrable
        (fun y ↦ awgnMarginalPDF μX t y * ‖sθ y‖ ^ 2 -
          awgnMarginalPDF μX t y * ‖awgnScoreVec μX t y‖ ^ 2) volume :=
      hdom_int.mono'
        (((continuous_awgnMarginalPDF μX t).aestronglyMeasurable.mul
          (hsθ.norm.pow 2)).sub ha_int'.1)
        (ae_of_all _ fun y ↦ (Real.norm_eq_abs _).trans_le (hpt_abs y))
    exact (hdiff_int.add ha_int').congr (ae_of_all _ fun y ↦ sub_add_cancel _ _)
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq ha_lp hb_lp
  have hJ_eq : ∫ y, a y ^ 2 = awgnFisherInfo μX t := by
    rw [ha_sq, awgnFisherInfo_eq_integral_norm_awgnScoreVec_sq]
  have hD_eq : ∫ y, b y ^ 2 = awgnFisherDivergence μX t sθ := by
    rw [hb_sq, awgnFisherDivergence_apply]
  rw [hJ_eq, hD_eq] at hcs
  have hab_le : ∫ y, a y * b y ≤
      Real.sqrt (awgnFisherInfo μX t * awgnFisherDivergence μX t sθ) := by
    rw [← Real.sqrt_sq (integral_nonneg fun y ↦
      mul_nonneg (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
        (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)))]
    exact Real.sqrt_le_sqrt hcs
  have hsub_eq : plugInFisherInfo μX t sθ - awgnFisherInfo μX t =
      ∫ y, (awgnMarginalPDF μX t y * ‖sθ y‖ ^ 2 -
        awgnMarginalPDF μX t y * ‖awgnScoreVec μX t y‖ ^ 2) := by
    rw [plugInFisherInfo_apply, ← awgnFisherInfo_eq_integral_norm_awgnScoreVec_sq,
      ← integral_sub hsθ_int ha_int']
  rw [hsub_eq]
  refine (abs_integral_le_integral_abs.trans
    (integral_mono (hsθ_int.sub ha_int').abs hdom_int hpt_abs)).trans ?_
  rw [integral_add (hab_int.const_mul 2) hb_int, integral_const_mul, hD_eq]
  linarith

/-- **Unbiasedness of the Monte Carlo Fisher estimator**: for `N ≠ 0` and random draws
`Y : Fin N → Ω → EuclideanSpace ℝ (Fin n)` on a measure space `(Ω, P)` whose squared score norms
have common expectation `∫ ω, ‖s (Y i ω)‖² ∂P = J`,
`∫ ω, mcFisherEstimator s (fun i ↦ Y i ω) ∂P = J`. -/
theorem integral_mcFisherEstimator {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n N : ℕ} (hN : N ≠ 0)
    (s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Y : Fin N → Ω → EuclideanSpace ℝ (Fin n)) (J : ℝ)
    (hint : ∀ i : Fin N, Integrable (fun ω ↦ ‖s (Y i ω)‖ ^ 2) P)
    (hJ : ∀ i : Fin N, ∫ ω, ‖s (Y i ω)‖ ^ 2 ∂P = J) :
    ∫ ω, mcFisherEstimator s (fun i ↦ Y i ω) ∂P = J := by
  simp_rw [mcFisherEstimator_apply]
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hint i]
  simp_rw [hJ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hN) J

/-- **Exact `O(N⁻¹)` mean-square error decay of the Monte Carlo Fisher estimator**:
for `N ≠ 0` and draws `Y : Fin N → Ω → EuclideanSpace ℝ (Fin n)` on `(Ω, P)` whose centered squared
score norms `D_i(ω) = ‖s(Y_i(ω))‖² - J` belong to `L²(P)`, are pairwise orthogonal in `L²(P)`, and
have common variance `∫ ω, (‖s(Y_i(ω))‖² - J)² ∂P = σ²`,
`∫ ω, (mcFisherEstimator s (fun i ↦ Y i ω) - J)² ∂P = σ² / N`. -/
theorem integral_mcFisherEstimator_sub_sq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n N : ℕ} (hN : N ≠ 0)
    (s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Y : Fin N → Ω → EuclideanSpace ℝ (Fin n)) (J σ : ℝ)
    (hL2 : ∀ i : Fin N, MemLp (fun ω ↦ ‖s (Y i ω)‖ ^ 2 - J) 2 P)
    (horth : ∀ i j : Fin N, i ≠ j →
      ∫ ω, (‖s (Y i ω)‖ ^ 2 - J) * (‖s (Y j ω)‖ ^ 2 - J) ∂P = 0)
    (hvar : ∀ i : Fin N, ∫ ω, (‖s (Y i ω)‖ ^ 2 - J) ^ 2 ∂P = σ ^ 2) :
    ∫ ω, (mcFisherEstimator s (fun i ↦ Y i ω) - J) ^ 2 ∂P = σ ^ 2 / (N : ℝ) := by
  have hN_real : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  set D : Fin N → Ω → ℝ := fun i ω ↦ ‖s (Y i ω)‖ ^ 2 - J
  have hpt (ω : Ω) :
      (mcFisherEstimator s (fun i ↦ Y i ω) - J) ^ 2 =
        ((N : ℝ)⁻¹) ^ 2 * ∑ i : Fin N, ∑ j : Fin N, D i ω * D j ω := by
    have hsub : mcFisherEstimator s (fun i ↦ Y i ω) - J =
        (N : ℝ)⁻¹ * ∑ i : Fin N, D i ω := by
      rw [mcFisherEstimator_apply]
      dsimp only [D]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hN_real]
    rw [hsub, mul_pow, sq (∑ i : Fin N, D i ω), Finset.sum_mul_sum]
  have hD_mul (i j : Fin N) : Integrable (fun ω ↦ D i ω * D j ω) P :=
    (hL2 i).integrable_mul (hL2 j)
  simp_rw [hpt]
  rw [integral_const_mul,
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hD_mul i j]
  have hinner (i : Fin N) :
      ∫ ω, (∑ j : Fin N, D i ω * D j ω) ∂P = σ ^ 2 := by
    rw [integral_finsetSum _ fun j _ ↦ hD_mul i j,
      Finset.sum_eq_single i (fun j _ hji ↦ horth i j hji.symm)
        (fun hi ↦ absurd (Finset.mem_univ i) hi),
      ← hvar i]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ (sq (D i ω)).symm)
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hN_real]

end MonteCarloAndPlugInFisher

/-! ### 2. Strong Law of Large Numbers and Central Limit Theorem -/

section LimitTheorems

/-- For any random vector `Y` with law `awgnOutputMeasure μX t` (`t > 0`), the squared true score
norm `ω ↦ ‖awgnScoreVec μX t (Y ω)‖²` is unconditionally integrable under `P`. -/
theorem integrable_norm_awgnScoreVec_sq_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μX] {t : ℝ} (ht : 0 < t)
    {Y : Ω → EuclideanSpace ℝ (Fin n)} (hY : HasLaw Y (awgnOutputMeasure μX t) P) :
    Integrable (fun ω ↦ ‖awgnScoreVec μX t (Y ω)‖ ^ 2) P := by
  have hint_out : Integrable (fun y ↦ ‖awgnScoreVec μX t y‖ ^ 2) (awgnOutputMeasure μX t) := by
    rw [integrable_awgnOutputMeasure_iff μX t]
    exact (integrable_awgnMarginalPDF_mul_norm_awgnScoreVec_sq μX ht).congr
      (ae_of_all _ fun y ↦ mul_comm _ _)
  rw [← hY.map_eq] at hint_out
  exact hint_out.comp_aemeasurable hY.aemeasurable

/-- For any random vector `Y` with law `awgnOutputMeasure μX t` (`t > 0`), the expectation of
`‖awgnScoreVec μX t (Y ω)‖²` equals the Fisher information `awgnFisherInfo μX t`. -/
theorem integral_norm_awgnScoreVec_sq_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μX] {t : ℝ} (ht : 0 < t)
    {Y : Ω → EuclideanSpace ℝ (Fin n)} (hY : HasLaw Y (awgnOutputMeasure μX t) P) :
    ∫ ω, ‖awgnScoreVec μX t (Y ω)‖ ^ 2 ∂P = awgnFisherInfo μX t := by
  have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖awgnScoreVec μX t y‖ ^ 2) :=
    (continuous_awgnScoreVec μX ht).norm.pow 2
  calc ∫ ω, ‖awgnScoreVec μX t (Y ω)‖ ^ 2 ∂P
      = ∫ y, ‖awgnScoreVec μX t y‖ ^ 2 ∂(P.map Y) :=
        (integral_map hY.aemeasurable hcont.aestronglyMeasurable).symm
    _ = ∫ y, ‖awgnScoreVec μX t y‖ ^ 2 ∂(awgnOutputMeasure μX t) := by rw [hY.map_eq]
    _ = ∫ y, awgnMarginalPDF μX t y * ‖awgnScoreVec μX t y‖ ^ 2 := by
        simpa [smul_eq_mul] using
          integral_awgnOutputMeasure μX t (fun y ↦ ‖awgnScoreVec μX t y‖ ^ 2)
    _ = awgnFisherInfo μX t := awgnFisherInfo_eq_integral_norm_awgnScoreVec_sq μX t

/-- **Strong Law of Large Numbers for the Monte Carlo Fisher estimator**:
for pairwise-independent, identically distributed channel outputs `Y : ℕ → Ω → ℝ^n` with common
law `awgnOutputMeasure μX t` (`t > 0`), `mcFisherEstimatorSeq (awgnScoreVec μX t) Y N ω` converges
almost surely to `awgnFisherInfo μX t` as `N → ∞`. -/
theorem tendsto_mcFisherEstimatorSeq_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μX] {t : ℝ} (ht : 0 < t)
    {Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hY0 : HasLaw (Y 0) (awgnOutputMeasure μX t) P)
    (hindep : Pairwise ((· ⟂ᵢ[P] ·) on Y))
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) :
    ∀ᵐ ω ∂P, Filter.Tendsto (fun N : ℕ ↦ mcFisherEstimatorSeq (awgnScoreVec μX t) Y N ω)
      Filter.atTop (nhds (awgnFisherInfo μX t)) := by
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ‖awgnScoreVec μX t y‖ ^ 2
  have hf_meas : Measurable f := ((continuous_awgnScoreVec μX ht).norm.pow 2).measurable
  have hint : Integrable (fun ω ↦ f (Y 0 ω)) P :=
    integrable_norm_awgnScoreVec_sq_comp μX ht hY0
  have hindepX : Pairwise ((· ⟂ᵢ[P] ·) on fun i ω ↦ f (Y i ω)) :=
    fun _ _ hij ↦ (hindep hij).comp hf_meas hf_meas
  have hidentX : ∀ i, IdentDistrib (fun ω ↦ f (Y i ω)) (fun ω ↦ f (Y 0 ω)) P P :=
    fun i ↦ (hident i).comp hf_meas
  have hslln := ProbabilityTheory.strong_law_ae_real (fun i ω ↦ f (Y i ω)) hint hindepX hidentX
  have hmean : ∫ ω, f (Y 0 ω) ∂P = awgnFisherInfo μX t :=
    integral_norm_awgnScoreVec_sq_comp μX ht hY0
  filter_upwards [hslln] with ω hω
  rw [hmean] at hω
  refine hω.congr fun N ↦ ?_
  rw [mcFisherEstimatorSeq_apply, div_eq_inv_mul]

/-- **Central Limit Theorem for the Monte Carlo Fisher estimator**:
for independent, identically distributed channel outputs `Y : ℕ → Ω → ℝ^n` with common law
`awgnOutputMeasure μX t` (`t > 0`) and finite variance of `‖s_{Y_t}(Y_0)‖²`, the rescaled error
`√N * (mcFisherEstimatorSeq (awgnScoreVec μX t) Y N - awgnFisherInfo μX t)` converges in
distribution to `N(0, Var[‖s_{Y_t}(Y_0)‖²])`. -/
theorem tendstoInDistribution_mcFisherEstimatorSeq {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μX] {t : ℝ} (ht : 0 < t)
    {Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {G : Ω' → ℝ}
    (hY0 : HasLaw (Y 0) (awgnOutputMeasure μX t) P)
    (hindep : iIndepFun Y P)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    (hL2 : MemLp (fun ω ↦ ‖awgnScoreVec μX t (Y 0 ω)‖ ^ 2) 2 P)
    (hG : HasLaw G
      (gaussianReal 0 (Var[fun ω ↦ ‖awgnScoreVec μX t (Y 0 ω)‖ ^ 2; P]).toNNReal) P') :
    TendstoInDistribution
      (fun (N : ℕ) ω ↦
        Real.sqrt (N : ℝ) * (mcFisherEstimatorSeq (awgnScoreVec μX t) Y N ω - awgnFisherInfo μX t))
      Filter.atTop G (fun _ ↦ P) P' := by
  have hf_meas : Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖awgnScoreVec μX t y‖ ^ 2) :=
    ((continuous_awgnScoreVec μX ht).norm.pow 2).measurable
  have hindepX : iIndepFun (fun i ω ↦ ‖awgnScoreVec μX t (Y i ω)‖ ^ 2) P :=
    hindep.comp (fun _ y ↦ ‖awgnScoreVec μX t y‖ ^ 2) (fun _ ↦ hf_meas)
  have hidentX : ∀ i, IdentDistrib (fun ω ↦ ‖awgnScoreVec μX t (Y i ω)‖ ^ 2)
      (fun ω ↦ ‖awgnScoreVec μX t (Y 0 ω)‖ ^ 2) P P :=
    fun i ↦ (hident i).comp hf_meas
  have hmean : ∫ ω, ‖awgnScoreVec μX t (Y 0 ω)‖ ^ 2 ∂P = awgnFisherInfo μX t :=
    integral_norm_awgnScoreVec_sq_comp μX ht hY0
  have hclt :=
    ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum_sub
      (X := fun i ω ↦ ‖awgnScoreVec μX t (Y i ω)‖ ^ 2) hG hL2 hindepX hidentX
  have hfun :
      (fun (N : ℕ) ω ↦
        (Real.sqrt (N : ℝ))⁻¹ *
          (∑ k ∈ Finset.range N, ‖awgnScoreVec μX t (Y k ω)‖ ^ 2 -
            (N : ℝ) * ∫ ω', ‖awgnScoreVec μX t (Y 0 ω')‖ ^ 2 ∂P)) =
      fun (N : ℕ) ω ↦
        Real.sqrt (N : ℝ) *
          (mcFisherEstimatorSeq (awgnScoreVec μX t) Y N ω - awgnFisherInfo μX t) := by
    ext N ω
    rw [hmean, mcFisherEstimatorSeq_apply]
    rcases eq_or_ne N 0 with rfl | hN
    · simp
    · have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
      have hsq_ne : Real.sqrt (N : ℝ) ≠ 0 :=
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))).ne'
      field_simp [hsq_ne, hN_ne]
      rw [Real.sq_sqrt (Nat.cast_nonneg N)]
  exact hfun ▸ hclt

end LimitTheorems

/-! ### 3. Noise-Conditional Denoising Score Matching (Scheme B) -/

section NoiseConditionalDSM

/-- Noise-conditional denoising score matching (DSM) objective
`∫ t, lam t * dsmLoss μX t (fun y ↦ sθ y t) ∂μT` for a joint score model
`s_θ : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)` over a noise-level distribution
`μ_T : Measure ℝ` with weight function `lam : ℝ → ℝ`. -/
def noiseConditionalDSMLoss {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n)))
    (μT : Measure ℝ) (lam : ℝ → ℝ)
    (sθ : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ t, lam t * dsmLoss μX t (fun y ↦ sθ y t) ∂μT

theorem noiseConditionalDSMLoss_def {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n)))
    (μT : Measure ℝ) (lam : ℝ → ℝ) :
    noiseConditionalDSMLoss μX μT lam =
      fun sθ ↦ ∫ t, lam t * dsmLoss μX t (fun y ↦ sθ y t) ∂μT := by rfl

@[simp, grind =]
theorem noiseConditionalDSMLoss_apply {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n)))
    (μT : Measure ℝ) (lam : ℝ → ℝ)
    (sθ : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)) :
    noiseConditionalDSMLoss μX μT lam sθ =
      ∫ t, lam t * dsmLoss μX t (fun y ↦ sθ y t) ∂μT := by rfl

theorem noiseConditionalDSMLoss_nonneg {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n)))
    (μT : Measure ℝ) {lam : ℝ → ℝ} (hlam : ∀ t, 0 ≤ lam t)
    (sθ : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)) :
    0 ≤ noiseConditionalDSMLoss μX μT lam sθ :=
  integral_nonneg fun t ↦ mul_nonneg (hlam t) (dsmLoss_nonneg μX t fun y ↦ sθ y t)

/-- Noise-conditional weighted Fisher divergence
`∫ t, lam t * awgnFisherDivergence μX t (fun y ↦ sθ y t) ∂μT` between a noise-conditional score
model `s_θ(y, t)` and the true AWGN output score `awgnScoreVec μX t y`. -/
def noiseConditionalFisherDivergence {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n)))
    (μT : Measure ℝ) (lam : ℝ → ℝ)
    (sθ : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ t, lam t * awgnFisherDivergence μX t (fun y ↦ sθ y t) ∂μT

theorem noiseConditionalFisherDivergence_def {n : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin n))) (μT : Measure ℝ) (lam : ℝ → ℝ) :
    noiseConditionalFisherDivergence μX μT lam =
      fun sθ ↦ ∫ t, lam t * awgnFisherDivergence μX t (fun y ↦ sθ y t) ∂μT := by rfl

@[simp, grind =]
theorem noiseConditionalFisherDivergence_apply {n : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin n))) (μT : Measure ℝ) (lam : ℝ → ℝ)
    (sθ : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)) :
    noiseConditionalFisherDivergence μX μT lam sθ =
      ∫ t, lam t * awgnFisherDivergence μX t (fun y ↦ sθ y t) ∂μT := by rfl

theorem noiseConditionalFisherDivergence_nonneg {n : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin n))) (μT : Measure ℝ)
    {lam : ℝ → ℝ} (hlam : ∀ t, 0 ≤ lam t)
    (sθ : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)) :
    0 ≤ noiseConditionalFisherDivergence μX μT lam sθ :=
  integral_nonneg fun t ↦ mul_nonneg (hlam t) (awgnFisherDivergence_nonneg μX t fun y ↦ sθ y t)

/-- The noise-conditional Fisher divergence vanishes at the true noise-conditional AWGN score
`(y, t) ↦ awgnScoreVec μX t y`. -/
theorem noiseConditionalFisherDivergence_awgnScoreVec {n : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin n))) (μT : Measure ℝ) (lam : ℝ → ℝ) :
    noiseConditionalFisherDivergence μX μT lam (fun y t ↦ awgnScoreVec μX t y) = 0 := by
  rw [noiseConditionalFisherDivergence_apply]
  simp_rw [awgnFisherDivergence_self, mul_zero, integral_zero]

/-- **Noise-conditional Vincent decomposition**: the noise-conditional DSM objective decomposes into
the noise-conditional Fisher divergence to the true score plus the minimum value attained by the
true score `(y, t) ↦ awgnScoreVec μX t y`. -/
theorem noiseConditionalDSMLoss_eq_noiseConditionalFisherDivergence_add {n : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μX]
    (μT : Measure ℝ) (lam : ℝ → ℝ)
    (sθ : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (ht : ∀ᵐ t ∂μT, 0 < t)
    (hFy : ∀ᵐ t ∂μT, Integrable
      (fun y ↦ ‖sθ y t - awgnScoreVec μX t y‖ ^ 2 * awgnMarginalPDF μX t y) volume)
    (hFt : Integrable (fun t ↦ lam t * awgnFisherDivergence μX t (fun y ↦ sθ y t)) μT)
    (hMt : Integrable (fun t ↦ lam t * dsmLoss μX t (awgnScoreVec μX t)) μT) :
    noiseConditionalDSMLoss μX μT lam sθ =
      noiseConditionalFisherDivergence μX μT lam sθ +
        noiseConditionalDSMLoss μX μT lam (fun y t ↦ awgnScoreVec μX t y) := by
  rw [noiseConditionalDSMLoss_apply, noiseConditionalFisherDivergence_apply,
    noiseConditionalDSMLoss_apply, ← integral_add hFt hMt]
  refine integral_congr_ae ?_
  filter_upwards [ht, hFy] with t ht_pos hFy_t
  rw [dsmLoss_eq_awgnFisherDivergence_add_unconditional μX ht_pos (fun y ↦ sθ y t) hFy_t,
    dsmLoss_awgnScoreVec μX ht_pos, mul_add]

/-- Global optimality of the true noise-conditional score `(y, t) ↦ awgnScoreVec μX t y` for the
noise-conditional DSM loss `noiseConditionalDSMLoss`. -/
theorem noiseConditionalDSMLoss_awgnScoreVec_le {n : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μX]
    (μT : Measure ℝ) {lam : ℝ → ℝ} (hlam : ∀ t, 0 ≤ lam t)
    (sθ : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (ht : ∀ᵐ t ∂μT, 0 < t)
    (h_int_y : ∀ᵐ t ∂μT, Integrable (dsmPointwiseLoss μX t (fun y ↦ sθ y t)) volume)
    (h_int_t : Integrable (fun t ↦ lam t * dsmLoss μX t (fun y ↦ sθ y t)) μT) :
    noiseConditionalDSMLoss μX μT lam (fun y t ↦ awgnScoreVec μX t y) ≤
      noiseConditionalDSMLoss μX μT lam sθ := by
  rw [noiseConditionalDSMLoss_apply, noiseConditionalDSMLoss_apply]
  refine integral_mono_of_nonneg
    (ae_of_all _ fun t ↦ mul_nonneg (hlam t) (dsmLoss_nonneg μX t (awgnScoreVec μX t)))
    h_int_t ?_
  filter_upwards [ht, h_int_y] with t ht_pos hint_y
  refine mul_le_mul_of_nonneg_left ?_ (hlam t)
  rw [dsmLoss_apply, dsmLoss_apply]
  exact integral_mono_of_nonneg
    (ae_of_all _ fun y ↦ dsmPointwiseLoss_nonneg μX t (awgnScoreVec μX t) y)
    hint_y
    (ae_of_all _ fun y ↦ dsmPointwiseLoss_awgnScoreVec_le μX ht_pos (fun u ↦ sθ u t) y)

end NoiseConditionalDSM

end Papers.arxiv_2510_05496
