module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longyu Wu, Ji Shu, "Limiting behavior of
   inertial manifolds for stochastic differential equations driven by non-Gaussian Levy noise",
   arXiv:2511.18461 (v1), https://arxiv.org/abs/2511.18461. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5 of CC BY 4.0; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2511_18461.SpectralSetting

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Deterministic Backward Lyapunov–Perron Theory and Lipschitz Graph Manifolds

Formalizes the deterministic spectral-gap, weighted-space, backward Lyapunov–Perron fixed-point
theory, and Lipschitz graph map (Section 4, Steps 1–2 of Theorems 4.1–4.2) of Wu and Shu
(`arXiv:2511.18461v1`) for an arbitrary locally integrable scalar path
$z : \mathbb{R} \to \mathbb{R}$.
Measurability, Lemmas 4.1–4.2, forward asymptotic completeness (Step 3), and the conjugated manifold
(Step 4) are in `LyapunovPerronForward.lean`.

## Source correspondence

- `inertial_manifolds251010.tex` (`arXiv:2511.18461v1`):
  - Weighted space $\mathcal{C}_\beta^-$ (lines 453–464, 791–798): `lpWeight`, `BackCurveSpace`,
    `weightedBackNorm`.
  - Spectral gap `\label{3-4.2}` (lines 502–506): `HasSpectralGap`, `spectralBeta`,
    `lpContractionConst`, `exists_delta_spectralGap`.
  - Step 1 (`\label{3-4.1}`, `\label{3-4.3}`, `\label{3-4.15}`, lines 466–498, 519–550, 800–811):
    `lpOperator`, `contractingWith_lpOperator`, `lpFixedPoint`, `lpFixedPoint_eq`,
    `norm_lpFixedPointWeighted_sub_le`.
  - Step 2 (`\label{3-4.4}`, lines 551–577): `lpGraphMap`, `lpGraphMap_eq_integral`,
    `norm_lpGraphMap_sub_le_spectralBeta`, `lipschitzWith_lpGraphMap`.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace Papers.arxiv_2511_18461

/-! ### 1. Spectral Gap Condition `(3-4.2)` and Contraction Constants -/

section SpectralGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Spectral gap condition (`\label{3-4.2}`) with contraction parameter $\mu \in (0, 1)$ at
splitting index $N \ge 1$ (0-indexed: paper's $\lambda_N, \lambda_{N+1}$ are
`A.eig (N - 1), A.eig N`). -/
structure HasSpectralGap (A : DiscretePositiveOperator H) (σ L μ : ℝ) (N : ℕ) : Prop where
  /-- Splitting index is at least 1. -/
  N_pos : 1 ≤ N
  /-- Contraction factor lies strictly in `(0, 1)`. -/
  μ_mem : μ ∈ Set.Ioo (0 : ℝ) 1
  /-- Strict spectral separation `λ_N < λ_{N+1}`. -/
  eig_lt : A.eig (N - 1) < A.eig N
  /-- Spectral gap inequality `(3-4.2)`. -/
  gap_ge : A.eig N - A.eig (N - 1) ≥
    (2 * L / μ) * ((A.eig (N - 1)) ^ σ +
      σ ^ σ * Real.Gamma (1 - σ) * (A.eig N - A.eig (N - 1)) ^ σ + (A.eig N) ^ σ)

lemma hasSpectralGap_iff (A : DiscretePositiveOperator H) (σ L μ : ℝ) (N : ℕ) :
    HasSpectralGap A σ L μ N ↔
      1 ≤ N ∧ μ ∈ Set.Ioo (0 : ℝ) 1 ∧ A.eig (N - 1) < A.eig N ∧
        A.eig N - A.eig (N - 1) ≥
          (2 * L / μ) * ((A.eig (N - 1)) ^ σ +
            σ ^ σ * Real.Gamma (1 - σ) * (A.eig N - A.eig (N - 1)) ^ σ + (A.eig N) ^ σ) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Canonical spectral-gap exponent $\beta = \lambda_N + \frac{2}{\mu} L \lambda_N^\sigma$. -/
noncomputable def spectralBeta (A : DiscretePositiveOperator H) (σ L μ : ℝ) (N : ℕ) : ℝ :=
  A.eig (N - 1) + (2 / μ) * L * (A.eig (N - 1)) ^ σ

lemma spectralBeta_def (A : DiscretePositiveOperator H) (σ L μ : ℝ) (N : ℕ) :
    spectralBeta A σ L μ N = A.eig (N - 1) + (2 / μ) * L * (A.eig (N - 1)) ^ σ := by rfl

/-- High-mode part of the Lyapunov–Perron contraction constant at exponent $\beta$. -/
noncomputable def lpHighConst (A : DiscretePositiveOperator H) (σ L : ℝ) (N : ℕ) (β : ℝ) : ℝ :=
  L * (σ ^ σ * Real.Gamma (1 - σ) / (A.eig N - β) ^ (1 - σ) + (A.eig N) ^ σ / (A.eig N - β))

lemma lpHighConst_def (A : DiscretePositiveOperator H) (σ L : ℝ) (N : ℕ) (β : ℝ) :
    lpHighConst A σ L N β =
      L * (σ ^ σ * Real.Gamma (1 - σ) / (A.eig N - β) ^ (1 - σ) +
        (A.eig N) ^ σ / (A.eig N - β)) := by rfl

/-- Full Lyapunov–Perron contraction constant at exponent $\beta \in (\lambda_N, \lambda_{N+1})$. -/
noncomputable def lpContractionConst (A : DiscretePositiveOperator H) (σ L : ℝ) (N : ℕ)
    (β : ℝ) : ℝ :=
  L * ((A.eig (N - 1)) ^ σ / (β - A.eig (N - 1)) +
    σ ^ σ * Real.Gamma (1 - σ) / (A.eig N - β) ^ (1 - σ) + (A.eig N) ^ σ / (A.eig N - β))

lemma lpContractionConst_def (A : DiscretePositiveOperator H) (σ L : ℝ) (N : ℕ) (β : ℝ) :
    lpContractionConst A σ L N β =
      L * ((A.eig (N - 1)) ^ σ / (β - A.eig (N - 1)) +
        σ ^ σ * Real.Gamma (1 - σ) / (A.eig N - β) ^ (1 - σ) +
        (A.eig N) ^ σ / (A.eig N - β)) := by rfl

theorem lpContractionConst_eq_low_add_high (A : DiscretePositiveOperator H) (σ L : ℝ) (N : ℕ)
    (β : ℝ) :
    lpContractionConst A σ L N β =
      L * ((A.eig (N - 1)) ^ σ / (β - A.eig (N - 1))) + lpHighConst A σ L N β := by
  rw [lpContractionConst_def, lpHighConst_def]; ring

private lemma rpow_self_pos {σ : ℝ} (hσ0 : 0 ≤ σ) : 0 < σ ^ σ := by
  rcases eq_or_lt_of_le hσ0 with rfl | hpos
  · simp
  · exact Real.rpow_pos_of_pos hpos σ

theorem lpHighConst_nonneg (A : DiscretePositiveOperator H) {σ L : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1)
    (hL : 0 < L) (N : ℕ) {β : ℝ} (hβ : β < A.eig N) : 0 ≤ lpHighConst A σ L N β := by
  rw [lpHighConst_def]
  have h1 := sub_pos.mpr hβ; have h2 := Real.Gamma_pos_of_pos (sub_pos.mpr hσ1)
  have h3 := rpow_self_pos hσ0; have h4 := Real.rpow_pos_of_pos h1 (1 - σ)
  have h5 := Real.rpow_pos_of_pos (A.eig_pos N) σ; positivity

theorem lpContractionConst_nonneg (A : DiscretePositiveOperator H) {σ L : ℝ} (hσ0 : 0 ≤ σ)
    (hσ1 : σ < 1) (hL : 0 < L) (N : ℕ) {β : ℝ} (hβ : β ∈ Set.Ioo (A.eig (N - 1)) (A.eig N)) :
    0 ≤ lpContractionConst A σ L N β := by
  rw [lpContractionConst_eq_low_add_high]
  have h1 := sub_pos.mpr hβ.1; have h2 := Real.rpow_pos_of_pos (A.eig_pos (N - 1)) σ
  exact add_nonneg (by positivity) (lpHighConst_nonneg A hσ0 hσ1 hL N hβ.2)

theorem spectralBeta_mem_Ioo {A : DiscretePositiveOperator H} {σ L μ : ℝ} {N : ℕ}
    (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) (hL : 0 < L) (hgap : HasSpectralGap A σ L μ N) :
    spectralBeta A σ L μ N ∈ Set.Ioo (A.eig (N - 1)) (A.eig N) := by
  have hμ0 := hgap.μ_mem.1
  have h1 := Real.rpow_pos_of_pos (A.eig_pos (N - 1)) σ
  have h2 := Real.rpow_pos_of_pos (A.eig_pos N) σ
  have h3 := Real.Gamma_pos_of_pos (sub_pos.mpr hσ1); have h4 := rpow_self_pos hσ0
  have h5 := Real.rpow_pos_of_pos (sub_pos.mpr hgap.eig_lt) σ
  have hstep : 0 < (2 / μ) * L * (A.eig (N - 1)) ^ σ := by positivity
  have hrem : 0 < (2 * L / μ) *
      (σ ^ σ * Real.Gamma (1 - σ) * (A.eig N - A.eig (N - 1)) ^ σ + (A.eig N) ^ σ) := by positivity
  refine ⟨by rw [spectralBeta_def]; linarith, ?_⟩
  rw [spectralBeta_def, show (2 / μ) * L * (A.eig (N - 1)) ^ σ =
    (2 * L / μ) * (A.eig (N - 1)) ^ σ by ring]
  nlinarith [hgap.gap_ge]

theorem lpHighConst_spectralBeta_le {A : DiscretePositiveOperator H} {σ L μ : ℝ} {N : ℕ}
    (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) (hL : 0 < L) (hgap : HasSpectralGap A σ L μ N) :
    lpHighConst A σ L N (spectralBeta A σ L μ N) ≤ μ / 2 := by
  have hmem := spectralBeta_mem_Ioo hσ0 hσ1 hL hgap; have hμ0 := hgap.μ_mem.1
  set β := spectralBeta A σ L μ N; have hgap_β : 0 < A.eig N - β := sub_pos.mpr hmem.2
  have hrpow := Real.rpow_le_rpow hgap_β.le (show A.eig N - β ≤ A.eig N - A.eig (N - 1) by
    linarith [hmem.1]) hσ0
  have hrem : (2 * L / μ) *
      (σ ^ σ * Real.Gamma (1 - σ) * (A.eig N - A.eig (N - 1)) ^ σ + (A.eig N) ^ σ) ≤
      A.eig N - β := by
    have : β - A.eig (N - 1) = (2 * L / μ) * (A.eig (N - 1)) ^ σ := by
      simp only [β, spectralBeta_def]; ring
    linarith [hgap.gap_ge]
  have h1 : σ ^ σ * Real.Gamma (1 - σ) / (A.eig N - β) ^ (1 - σ) ≤
      σ ^ σ * Real.Gamma (1 - σ) * (A.eig N - A.eig (N - 1)) ^ σ / (A.eig N - β) := by
    rw [Real.rpow_sub hgap_β, Real.rpow_one, div_div_eq_mul_div]
    have hcoef : 0 ≤ σ ^ σ * Real.Gamma (1 - σ) :=
      mul_nonneg (rpow_self_pos hσ0).le (Real.Gamma_pos_of_pos (sub_pos.mpr hσ1)).le
    gcongr
  rw [lpHighConst_def]
  calc L * (σ ^ σ * Real.Gamma (1 - σ) / (A.eig N - β) ^ (1 - σ) + (A.eig N) ^ σ / (A.eig N - β))
      ≤ L * (σ ^ σ * Real.Gamma (1 - σ) * (A.eig N - A.eig (N - 1)) ^ σ / (A.eig N - β) +
          (A.eig N) ^ σ / (A.eig N - β)) := by gcongr
    _ = L * (σ ^ σ * Real.Gamma (1 - σ) * (A.eig N - A.eig (N - 1)) ^ σ + (A.eig N) ^ σ) /
          (A.eig N - β) := by ring
    _ ≤ μ / 2 := by
        rw [div_le_iff₀ hgap_β]
        have hmul := mul_le_mul_of_nonneg_left hrem (show 0 ≤ μ / 2 by positivity)
        have hsimpl : μ / 2 * ((2 * L / μ) *
            (σ ^ σ * Real.Gamma (1 - σ) * (A.eig N - A.eig (N - 1)) ^ σ + (A.eig N) ^ σ)) =
            L * (σ ^ σ * Real.Gamma (1 - σ) * (A.eig N - A.eig (N - 1)) ^ σ + (A.eig N) ^ σ) := by
          field_simp [hμ0.ne']
        linarith

theorem lpContractionConst_le_mu {A : DiscretePositiveOperator H} {σ L μ : ℝ} {N : ℕ}
    (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) (hL : 0 < L) (hgap : HasSpectralGap A σ L μ N) :
    lpContractionConst A σ L N (spectralBeta A σ L μ N) ≤ μ := by
  have hhigh := lpHighConst_spectralBeta_le hσ0 hσ1 hL hgap
  have hlamN_pos := Real.rpow_pos_of_pos (A.eig_pos (N - 1)) σ
  have hlow : L * ((A.eig (N - 1)) ^ σ / (spectralBeta A σ L μ N - A.eig (N - 1))) = μ / 2 := by
    rw [spectralBeta_def, add_sub_cancel_left]; field_simp [hgap.μ_mem.1.ne', hL.ne', hlamN_pos.ne']
  rw [lpContractionConst_eq_low_add_high, hlow]; linarith

/-- Uniform contraction margin on shifted weights $\beta - \theta$ ($\theta \in [0, 3\delta]$). -/
theorem exists_delta_spectralGap {A : DiscretePositiveOperator H} {σ L μ : ℝ} {N : ℕ}
    (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) (hL : 0 < L) (hgap : HasSpectralGap A σ L μ N) :
    ∃ δ > 0, ∃ μ' ∈ Set.Ioo μ 1,
      A.eig (N - 1) < spectralBeta A σ L μ N - 3 * δ ∧
      ∀ θ ∈ Set.Icc (0 : ℝ) (3 * δ),
        spectralBeta A σ L μ N - θ ∈ Set.Ioo (A.eig (N - 1)) (A.eig N) ∧
        lpContractionConst A σ L N (spectralBeta A σ L μ N - θ) ≤ μ' := by
  set β₀ := spectralBeta A σ L μ N
  have hmem := spectralBeta_mem_Ioo hσ0 hσ1 hL hgap
  have hle := lpContractionConst_le_mu hσ0 hσ1 hL hgap; have hμ1 := hgap.μ_mem.2
  have hμ'_mem : (μ + 1) / 2 ∈ Set.Ioo μ 1 := ⟨by linarith, by linarith⟩
  have hcont : ContinuousAt (lpContractionConst A σ L N) β₀ := by
    unfold lpContractionConst
    have h1 := (sub_pos.mpr hmem.1).ne'; have h2 := (sub_pos.mpr hmem.2).ne'
    have h3 := (Real.rpow_pos_of_pos (sub_pos.mpr hmem.2) (1 - σ)).ne'
    exact continuousAt_const.mul
      (((continuousAt_const.div (continuousAt_id.sub continuousAt_const) h1).add
        (continuousAt_const.div ((continuousAt_const.sub continuousAt_id).rpow
          continuousAt_const (Or.inl h2)) h3)).add
        (continuousAt_const.div (continuousAt_const.sub continuousAt_id) h2))
  obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem
    (hcont.eventually (Iio_mem_nhds (lt_of_le_of_lt hle hμ'_mem.1))) (Ioo_mem_nhds hmem.1 hmem.2))
  refine ⟨r / 4, by positivity, (μ + 1) / 2, hμ'_mem, ?_, fun θ hθ ↦ ?_⟩
  · exact (hr (by rw [Metric.mem_ball, Real.dist_eq,
      show β₀ - 3 * (r / 4) - β₀ = -(3 * (r / 4)) by ring, abs_neg,
      abs_of_pos (by positivity)]; linarith)).2.1
  · have hθ_ball : β₀ - θ ∈ Metric.ball β₀ r := by
      rw [Metric.mem_ball, Real.dist_eq, show β₀ - θ - β₀ = -θ by ring, abs_neg,
        abs_of_nonneg hθ.1]; linarith [hθ.2]
    exact ⟨(hr hθ_ball).2, (hr hθ_ball).1.le⟩

end SpectralGap

/-! ### 2. Kernel Integral Estimates -/

section KernelIntegrals

/-- High-mode smoothing kernel $r \mapsto ((\sigma / r)^\sigma + \lambda^\sigma) e^{-b r}$. -/
noncomputable def highKernel (σ lam b r : ℝ) : ℝ :=
  ((σ / r) ^ σ + lam ^ σ) * Real.exp (-b * r)

lemma highKernel_def (σ lam b r : ℝ) :
    highKernel σ lam b r = ((σ / r) ^ σ + lam ^ σ) * Real.exp (-b * r) := by rfl

private lemma highKernel_eqOn {σ lam b : ℝ} (hσ0 : 0 ≤ σ) :
    Set.EqOn (highKernel σ lam b)
      (fun r ↦ σ ^ σ * (r ^ ((1 - σ) - 1) * Real.exp (-(b * r))) + lam ^ σ * Real.exp (-b * r))
      (Set.Ioi (0 : ℝ)) := by
  intro r hr; have hr_pos : 0 < r := hr
  simp only [highKernel_def, add_mul]; congr 1
  rw [Real.div_rpow hσ0 hr_pos.le, div_eq_mul_inv, ← Real.rpow_neg hr_pos.le,
    show (1 - σ) - 1 = -σ by ring, neg_mul]; ring

theorem integrableOn_highKernel_Ioi {σ lam b : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) (hb : 0 < b) :
    IntegrableOn (highKernel σ lam b) (Set.Ioi (0 : ℝ)) volume :=
  IntegrableOn.congr_fun
    (((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (sub_pos.mpr hσ1) hb).const_mul (σ ^ σ)).add
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hb) 0).const_mul (lam ^ σ)))
    (fun _ hr ↦ (highKernel_eqOn hσ0 hr).symm) measurableSet_Ioi

theorem integral_highKernel_Ioi {σ lam b : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) (hb : 0 < b) :
    ∫ r in Set.Ioi (0 : ℝ), highKernel σ lam b r =
      σ ^ σ * Real.Gamma (1 - σ) / b ^ (1 - σ) + lam ^ σ / b := by
  have h1 := (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (sub_pos.mpr hσ1) hb).const_mul (σ ^ σ)
  have h2 := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hb) 0).const_mul (lam ^ σ)
  rw [setIntegral_congr_fun measurableSet_Ioi (highKernel_eqOn hσ0), integral_add h1 h2,
    integral_const_mul, integral_const_mul,
    Real.integral_rpow_mul_exp_neg_mul_Ioi (sub_pos.mpr hσ1) hb,
    integral_exp_mul_Ioi (neg_lt_zero.mpr hb) 0, one_div, Real.inv_rpow hb.le, mul_zero,
    Real.exp_zero]; ring

theorem integrableOn_highKernel_Iic {σ lam b : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) (hb : 0 < b)
    (t : ℝ) : IntegrableOn (fun s ↦ highKernel σ lam b (t - s)) (Set.Iic t) volume := by
  have hpre : (fun s : ℝ ↦ t - s) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio t := by ext s; simp
  refine (integrableOn_Iic_iff_integrableOn_Iio' (by simp)).mpr ?_
  simpa [hpre, Function.comp_def] using
    ((Measure.measurePreserving_sub_left volume t).integrableOn_comp_preimage
      (MeasurableEquiv.subLeft t).measurableEmbedding (s := Set.Ioi (0 : ℝ))
      (f := highKernel σ lam b)).mpr (integrableOn_highKernel_Ioi hσ0 hσ1 hb)

theorem integral_highKernel_Iic {σ lam b : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) (hb : 0 < b) (t : ℝ) :
    ∫ s in Set.Iic t, highKernel σ lam b (t - s) =
      σ ^ σ * Real.Gamma (1 - σ) / b ^ (1 - σ) + lam ^ σ / b := by
  rw [MeasureTheory.integral_Iic_eq_integral_Iio]
  have hpre : (fun s : ℝ ↦ t - s) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio t := by ext s; simp
  have hchg := (Measure.measurePreserving_sub_left volume t).setIntegral_preimage_emb
    (MeasurableEquiv.subLeft t).measurableEmbedding (highKernel σ lam b) (Set.Ioi (0 : ℝ))
  rw [hpre] at hchg; simpa [Function.comp_def] using hchg.trans (integral_highKernel_Ioi hσ0 hσ1 hb)

theorem integrableOn_exp_mul_sub_Ici {a : ℝ} (ha : 0 < a) (t : ℝ) :
    IntegrableOn (fun s ↦ Real.exp (a * (t - s))) (Set.Ici t) volume :=
  (integrableOn_Ici_iff_integrableOn_Ioi' (by simp)).mpr
    (IntegrableOn.congr_fun
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) t).const_mul (Real.exp (a * t)))
      (fun _ _ ↦ by rw [← Real.exp_add]; congr 1; ring) measurableSet_Ioi)

theorem integral_exp_mul_sub_Ici {a : ℝ} (ha : 0 < a) (t : ℝ) :
    ∫ s in Set.Ici t, Real.exp (a * (t - s)) = 1 / a := by
  rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
  have heq : Set.EqOn (fun s ↦ Real.exp (a * (t - s)))
      (fun s ↦ Real.exp (a * t) * Real.exp ((-a) * s)) (Set.Ioi t) :=
    fun s _ ↦ by dsimp only; rw [← Real.exp_add]; congr 1; ring
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
    integral_exp_mul_Ioi (neg_lt_zero.mpr ha) t,
    show Real.exp (a * t) * (-Real.exp (-a * t) / -a) =
      (Real.exp (a * t) * Real.exp (-a * t)) / a by ring,
    ← Real.exp_add, show a * t + -a * t = 0 by ring, Real.exp_zero]

theorem integral_exp_mul_sub_le {a t : ℝ} (ha : 0 < a) (ht : t ≤ 0) :
    ∫ s in t..(0 : ℝ), Real.exp (a * (t - s)) ≤ 1 / a := by
  rw [intervalIntegral.integral_of_le ht]
  exact (setIntegral_mono_set (integrableOn_exp_mul_sub_Ici ha t)
    (Eventually.of_forall fun _ ↦ Real.exp_nonneg _)
    (Eventually.of_forall fun _ (hs : _ ∈ Set.Ioc t 0) ↦ hs.1.le)).trans_eq
    (integral_exp_mul_sub_Ici ha t)

end KernelIntegrals

/-! ### 3. Weight `lpWeight`, Weighted Space $\mathcal{C}_\beta^-(z)$, and Weighted Drift -/

section WeightedSpaces

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem intervalIntegrable_of_locallyIntegrable {z : ℝ → ℝ}
    (hz : LocallyIntegrable z volume) (a b : ℝ) : IntervalIntegrable z volume a b :=
  intervalIntegrable_iff.mpr
    ((hz.integrableOn_isCompact isCompact_uIcc).mono_set Set.uIoc_subset_uIcc)

/-- Exponential path weight $w_{\beta, z}(t) = \exp(\beta t - \int_0^t z(r)\,dr)$. -/
noncomputable def lpWeight (β : ℝ) (z : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (β * t - ∫ r in (0 : ℝ)..t, z r)

lemma lpWeight_def (β : ℝ) (z : ℝ → ℝ) (t : ℝ) :
    lpWeight β z t = Real.exp (β * t - ∫ r in (0 : ℝ)..t, z r) := by rfl

@[simp] theorem lpWeight_zero (β : ℝ) (z : ℝ → ℝ) : lpWeight β z 0 = 1 := by simp [lpWeight_def]
theorem lpWeight_pos (β : ℝ) (z : ℝ → ℝ) (t : ℝ) : 0 < lpWeight β z t := Real.exp_pos _
theorem lpWeight_nonneg (β : ℝ) (z : ℝ → ℝ) (t : ℝ) : 0 ≤ lpWeight β z t := (lpWeight_pos β z t).le
theorem lpWeight_ne_zero (β : ℝ) (z : ℝ → ℝ) (t : ℝ) : lpWeight β z t ≠ 0 :=
  (lpWeight_pos β z t).ne'

theorem continuous_lpWeight (β : ℝ) {z : ℝ → ℝ} (hz : LocallyIntegrable z volume) :
    Continuous (lpWeight β z) :=
  ((continuous_const.mul continuous_id).sub
    (intervalIntegral.continuous_primitive
      (fun a b ↦ intervalIntegrable_of_locallyIntegrable hz a b) 0)).rexp

theorem lpWeight_mul_inv_mul_exp (β : ℝ) {z : ℝ → ℝ} (hz : LocallyIntegrable z volume) (s t : ℝ) :
    lpWeight β z t * (lpWeight β z s)⁻¹ * Real.exp (∫ r in s..t, z r) =
      Real.exp (β * (t - s)) := by
  rw [lpWeight_def, lpWeight_def, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_locallyIntegrable hz 0 s)
    (intervalIntegrable_of_locallyIntegrable hz s t)
  congr 1; linarith

theorem lpWeight_mul_exp (β : ℝ) {z : ℝ → ℝ} (hz : LocallyIntegrable z volume) (s t : ℝ) :
    lpWeight β z t * Real.exp (∫ r in s..t, z r) = Real.exp (β * (t - s)) * lpWeight β z s := by
  have hs := lpWeight_ne_zero β z s
  calc lpWeight β z t * Real.exp (∫ r in s..t, z r)
      = (lpWeight β z t * (lpWeight β z s)⁻¹ * Real.exp (∫ r in s..t, z r)) *
          lpWeight β z s := by field_simp [hs]
    _ = Real.exp (β * (t - s)) * lpWeight β z s := by rw [lpWeight_mul_inv_mul_exp β hz s t]

theorem inv_lpWeight_mul_exp_mul (β : ℝ) {z : ℝ → ℝ} (hz : LocallyIntegrable z volume) (s t : ℝ) :
    (lpWeight β z t)⁻¹ * Real.exp (β * (t - s)) * lpWeight β z s = Real.exp (∫ r in s..t, z r) := by
  rw [mul_assoc, ← lpWeight_mul_exp β hz s t, inv_mul_cancel_left₀ (lpWeight_ne_zero β z t)]

theorem lpWeight_shift (β : ℝ) {z : ℝ → ℝ} (hz : LocallyIntegrable z volume) (s t : ℝ) :
    lpWeight β (fun r ↦ z (r + s)) t =
      Real.exp (-β * s + ∫ r in (0 : ℝ)..s, z r) * lpWeight β z (t + s) := by
  rw [lpWeight_def, lpWeight_def, ← Real.exp_add]
  have hcomp : ∫ r in (0 : ℝ)..t, z (r + s) = ∫ r in s..(t + s), z r := by
    rw [intervalIntegral.integral_comp_add_right, zero_add]
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_locallyIntegrable hz 0 s)
    (intervalIntegrable_of_locallyIntegrable hz s (t + s))
  congr 1; linarith

/-- Backward weighted curve Banach space, represented as bounded continuous curves on
$(-\infty, 0]$. -/
abbrev BackCurveSpace (A : DiscretePositiveOperator H) (σ : ℝ) :=
  Set.Iic (0 : ℝ) →ᵇ FractionalPowerSpace A σ

/-- Unweighted curve $u(t) = w_{\beta, z}(t)^{-1} \psi(t)$ ($t \le 0$). -/
noncomputable def fromWeightedBack {A : DiscretePositiveOperator H} {σ : ℝ}
    (β : ℝ) (z : ℝ → ℝ) (ψ : BackCurveSpace A σ) (t : ℝ) : FractionalPowerSpace A σ :=
  if ht : t ≤ 0 then (lpWeight β z t)⁻¹ • ψ ⟨t, ht⟩ else 0

lemma fromWeightedBack_of_nonpos {A : DiscretePositiveOperator H} {σ : ℝ}
    (β : ℝ) (z : ℝ → ℝ) (ψ : BackCurveSpace A σ) {t : ℝ} (ht : t ≤ 0) :
    fromWeightedBack β z ψ t = (lpWeight β z t)⁻¹ • ψ ⟨t, ht⟩ := by simp [fromWeightedBack, ht]

@[simp] theorem fromWeightedBack_zero {A : DiscretePositiveOperator H} {σ : ℝ}
    (β : ℝ) (z : ℝ → ℝ) (ψ : BackCurveSpace A σ) :
    fromWeightedBack β z ψ 0 = ψ ⟨0, le_rfl⟩ := by simp [fromWeightedBack_of_nonpos]

theorem continuousOn_fromWeightedBack {A : DiscretePositiveOperator H} {σ : ℝ}
    (β : ℝ) {z : ℝ → ℝ} (hz : LocallyIntegrable z volume) (ψ : BackCurveSpace A σ) :
    ContinuousOn (fromWeightedBack β z ψ) (Set.Iic 0) := by
  rw [continuousOn_iff_continuous_domRestrict]
  convert (((continuous_lpWeight β hz).comp continuous_subtype_val).inv₀
    (fun t ↦ lpWeight_ne_zero β z t.1)).smul ψ.continuous using 1
  ext ⟨t, ht⟩; simp [fromWeightedBack_of_nonpos β z ψ ht]

theorem norm_fromWeightedBack_le {A : DiscretePositiveOperator H} {σ : ℝ}
    (β : ℝ) (z : ℝ → ℝ) (ψ : BackCurveSpace A σ) {t : ℝ} (ht : t ≤ 0) :
    ‖fromWeightedBack β z ψ t‖ ≤ (lpWeight β z t)⁻¹ * ‖ψ‖ := by
  rw [fromWeightedBack_of_nonpos β z ψ ht, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (lpWeight_pos β z t))]
  exact mul_le_mul_of_nonneg_left (ψ.norm_coe_le_norm ⟨t, ht⟩)
    (inv_nonneg.mpr (lpWeight_nonneg β z t))

/-- Convert an unweighted curve $u \in \mathcal{C}_\beta^-(z)$ into `BackCurveSpace A σ`. -/
noncomputable def toWeightedBack {A : DiscretePositiveOperator H} {σ : ℝ}
    (β : ℝ) {z : ℝ → ℝ} (hz : LocallyIntegrable z volume)
    (u : ℝ → FractionalPowerSpace A σ) (hu_cont : ContinuousOn u (Set.Iic 0))
    (hu_bdd : BddAbove ((fun t ↦ lpWeight β z t * ‖u t‖) '' Set.Iic (0 : ℝ))) :
    BackCurveSpace A σ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t : Set.Iic (0 : ℝ) ↦ lpWeight β z t.1 • u t.1)
    (((continuous_lpWeight β hz).comp continuous_subtype_val).smul
      (continuousOn_iff_continuous_domRestrict.mp hu_cont))
    (max (sSup ((fun t ↦ lpWeight β z t * ‖u t‖) '' Set.Iic (0 : ℝ))) 0)
    (fun t ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (lpWeight_pos β z t.1)]
      exact (le_csSup hu_bdd ⟨t.1, t.2, rfl⟩).trans (le_max_left _ _))

@[simp] theorem toWeightedBack_apply {A : DiscretePositiveOperator H} {σ : ℝ}
    (β : ℝ) {z : ℝ → ℝ} (hz : LocallyIntegrable z volume)
    (u : ℝ → FractionalPowerSpace A σ) (hu_cont : ContinuousOn u (Set.Iic 0))
    (hu_bdd : BddAbove ((fun t ↦ lpWeight β z t * ‖u t‖) '' Set.Iic (0 : ℝ)))
    (t : Set.Iic (0 : ℝ)) :
    toWeightedBack β hz u hu_cont hu_bdd t = lpWeight β z t.1 • u t.1 := by rfl

theorem fromWeightedBack_toWeightedBack {A : DiscretePositiveOperator H} {σ : ℝ}
    (β : ℝ) {z : ℝ → ℝ} (hz : LocallyIntegrable z volume)
    (u : ℝ → FractionalPowerSpace A σ) (hu_cont : ContinuousOn u (Set.Iic 0))
    (hu_bdd : BddAbove ((fun t ↦ lpWeight β z t * ‖u t‖) '' Set.Iic (0 : ℝ)))
    {t : ℝ} (ht : t ≤ 0) :
    fromWeightedBack β z (toWeightedBack β hz u hu_cont hu_bdd) t = u t := by
  rw [fromWeightedBack_of_nonpos β z _ ht, toWeightedBack_apply, smul_smul,
    inv_mul_cancel₀ (lpWeight_ne_zero β z t), one_smul]

/-- Paper's unweighted $\mathcal{C}_\beta^-(z)$ norm
$\|\varphi\|_{\mathcal{C}_\beta^-} = \sup_{t \le 0} w_{\beta, z}(t) \|\varphi(t)\|_\sigma$. -/
noncomputable def weightedBackNorm {A : DiscretePositiveOperator H} {σ : ℝ}
    (β : ℝ) (z : ℝ → ℝ) (φ : ℝ → FractionalPowerSpace A σ) : ℝ :=
  sSup ((fun t ↦ lpWeight β z t * ‖φ t‖) '' Set.Iic (0 : ℝ))

lemma weightedBackNorm_def {A : DiscretePositiveOperator H} {σ : ℝ}
    (β : ℝ) (z : ℝ → ℝ) (φ : ℝ → FractionalPowerSpace A σ) :
    weightedBackNorm β z φ = sSup ((fun t ↦ lpWeight β z t * ‖φ t‖) '' Set.Iic (0 : ℝ)) := by rfl

theorem weightedBackNorm_fromWeightedBack {A : DiscretePositiveOperator H} {σ : ℝ}
    (β : ℝ) (z : ℝ → ℝ) (ψ : BackCurveSpace A σ) :
    weightedBackNorm β z (fromWeightedBack β z ψ) = ‖ψ‖ := by
  have hval : ∀ {t : ℝ} (ht : t ≤ 0),
      lpWeight β z t * ‖fromWeightedBack β z ψ t‖ = ‖ψ ⟨t, ht⟩‖ := fun {t} ht ↦ by
    rw [fromWeightedBack_of_nonpos β z ψ ht, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (lpWeight_pos β z t)), ← mul_assoc,
      mul_inv_cancel₀ (lpWeight_ne_zero β z t), one_mul]
  have hbdd : BddAbove ((fun t ↦ lpWeight β z t * ‖fromWeightedBack β z ψ t‖) '' Set.Iic (0 : ℝ)) :=
    ⟨‖ψ‖, by rintro _ ⟨t, ht, rfl⟩; dsimp only; rw [hval ht]; exact ψ.norm_coe_le_norm ⟨t, ht⟩⟩
  refine le_antisymm (csSup_le ⟨_, 0, le_rfl, rfl⟩ ?_) ?_
  · rintro _ ⟨t, ht, rfl⟩; dsimp only; rw [hval ht]; exact ψ.norm_coe_le_norm ⟨t, ht⟩
  · rw [weightedBackNorm_def, BoundedContinuousFunction.norm_le (le_trans
      (mul_nonneg (lpWeight_nonneg β z 0) (norm_nonneg _)) (le_csSup hbdd ⟨0, le_rfl, rfl⟩))]
    intro ⟨t, ht⟩; rw [← hval ht]; exact le_csSup hbdd ⟨t, ht, rfl⟩

/-- Weighted nonlinearity $G_w(s, w) = w_{\beta, z}(s) G(s, w_{\beta, z}(s)^{-1} w)$. -/
noncomputable def weightedDrift {A : DiscretePositiveOperator H} {σ : ℝ}
    (β : ℝ) (z : ℝ → ℝ) (F : FractionalPowerSpace A σ → H) (s : ℝ)
    (w : FractionalPowerSpace A σ) : H :=
  lpWeight β z s • conjDrift z F s ((lpWeight β z s)⁻¹ • w)

lemma weightedDrift_def {A : DiscretePositiveOperator H} {σ : ℝ}
    (β : ℝ) (z : ℝ → ℝ) (F : FractionalPowerSpace A σ → H) (s : ℝ)
    (w : FractionalPowerSpace A σ) :
    weightedDrift β z F s w = lpWeight β z s • conjDrift z F s ((lpWeight β z s)⁻¹ • w) := by rfl

theorem weightedDrift_zero {A : DiscretePositiveOperator H} {σ L : ℝ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L)
    (β : ℝ) (z : ℝ → ℝ) (s : ℝ) : weightedDrift β z F s 0 = 0 := by
  simp [weightedDrift_def, (hF.conjDrift z s).map_zero]

theorem norm_weightedDrift_sub_le {A : DiscretePositiveOperator H} {σ L : ℝ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L)
    (β : ℝ) (z : ℝ → ℝ) (s : ℝ) (w₁ w₂ : FractionalPowerSpace A σ) :
    ‖weightedDrift β z F s w₁ - weightedDrift β z F s w₂‖ ≤ L * ‖w₁ - w₂‖ := by
  rw [weightedDrift_def, weightedDrift_def, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_pos (lpWeight_pos β z s)]
  calc lpWeight β z s *
        ‖conjDrift z F s ((lpWeight β z s)⁻¹ • w₁) - conjDrift z F s ((lpWeight β z s)⁻¹ • w₂)‖
      ≤ lpWeight β z s * (L * ‖(lpWeight β z s)⁻¹ • w₁ - (lpWeight β z s)⁻¹ • w₂‖) :=
        mul_le_mul_of_nonneg_left ((hF.conjDrift z s).lipschitz _ _) (lpWeight_nonneg β z s)
    _ = L * ‖w₁ - w₂‖ := by
        rw [← smul_sub, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr (lpWeight_pos β z s))]
        have hs := lpWeight_ne_zero β z s; field_simp [hs]

theorem norm_weightedDrift_le {A : DiscretePositiveOperator H} {σ L : ℝ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L)
    (β : ℝ) (z : ℝ → ℝ) (s : ℝ) (w : FractionalPowerSpace A σ) :
    ‖weightedDrift β z F s w‖ ≤ L * ‖w‖ := by
  simpa [weightedDrift_zero hF] using norm_weightedDrift_sub_le hF β z s w 0

end WeightedSpaces

/-! ### 4. Reusable Weighted Low-Mode and High-Mode Integral Operators -/

section IntegralOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma continuousAt_clm_uncurry {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {T : ℝ → E₁ →L[ℝ] E₂} {t₀ : ℝ} {v₀ : E₁} {M δ₀ : ℝ} (hM : 0 < M) (hδ₀ : 0 < δ₀)
    (hpt : ContinuousAt (fun t ↦ T t v₀) t₀) (hbdd : ∀ t, dist t t₀ < δ₀ → ‖T t‖ ≤ M) :
    ContinuousAt (fun p : ℝ × E₁ ↦ T p.1 p.2) (t₀, v₀) := by
  rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hpt (ε / 2) (half_pos hε)
  refine ⟨min (min δ₁ δ₀) (ε / (2 * M)), lt_min (lt_min hδ₁_pos hδ₀) (by positivity),
    fun ⟨t, v⟩ hdist ↦ ?_⟩
  have ht_d := (le_max_left (dist t t₀) (dist v v₀)).trans_lt (hdist.trans_le (min_le_left _ _))
  have hv_d := (le_max_right (dist t t₀) (dist v v₀)).trans_lt (hdist.trans_le (min_le_right _ _))
  have h1 : ‖T t (v - v₀)‖ < ε / 2 := by
    have hM_mul : M * ‖v - v₀‖ < ε / 2 := by
      rw [← dist_eq_norm]
      exact (mul_lt_mul_of_pos_left hv_d hM).trans_eq (by field_simp [hM.ne'])
    exact (ContinuousLinearMap.le_opNorm _ _).trans_lt
      ((mul_le_mul_of_nonneg_right (hbdd t (lt_of_lt_of_le ht_d (min_le_right _ _)))
        (norm_nonneg _)).trans_lt hM_mul)
  have h2 : ‖T t v₀ - T t₀ v₀‖ < ε / 2 := by
    simpa [dist_eq_norm] using hδ₁ (lt_of_lt_of_le ht_d (min_le_left _ _))
  rw [dist_eq_norm, show T t v - T t₀ v₀ = T t (v - v₀) + (T t v₀ - T t₀ v₀) by rw [map_sub]; abel]
  exact (norm_add_le _ _).trans_lt ((add_lt_add h1 h2).trans_eq (add_halves ε))

theorem norm_expNegALow_le (A : DiscretePositiveOperator H) (σ : ℝ) {N : ℕ}
    (hN : 1 ≤ N) (t : ℝ) : ‖expNegALow A σ N t‖ ≤ Real.exp (A.eig (N - 1) * |t|) := by
  by_cases ht : t ≤ 0
  · simpa [abs_of_nonpos ht, neg_mul] using norm_expNegALow_le_of_nonpos A σ hN ht
  · push Not at ht
    have heq : expNegALow A σ N t = (projP A σ N).comp (expNegAOnFrac A σ t) := by
      ext u : 1; exact (projP_expNegAOnFrac A σ N ht.le u).symm
    rw [heq]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (norm_projP_le_one A σ N) (norm_expNegAOnFrac_le A σ ht.le)
        (ContinuousLinearMap.opNorm_nonneg _) zero_le_one).trans ?_)
    rw [one_mul, Real.exp_le_exp, abs_of_pos ht]; nlinarith [A.eig_pos 0, A.eig_pos (N - 1)]

theorem continuous_expNegALow_uncurry (A : DiscretePositiveOperator H) (σ : ℝ) {N : ℕ}
    (hN : 1 ≤ N) :
    Continuous (fun p : ℝ × FractionalPowerSpace A σ ↦ expNegALow A σ N p.1 p.2) := by
  rw [continuous_iff_continuousAt]; rintro ⟨t₀, v₀⟩
  refine continuousAt_clm_uncurry (Real.exp_pos (A.eig (N - 1) * (|t₀| + 1))) zero_lt_one
    (continuous_expNegALow_apply A σ N v₀).continuousAt fun t ht ↦ ?_
  have habs : |t| ≤ |t₀| + 1 := by
    have : |t - t₀| < 1 := by simpa [Real.dist_eq] using ht
    linarith [abs_sub_abs_le_abs_sub t t₀]
  exact (norm_expNegALow_le A σ hN t).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs (A.eig_nonneg _)))

theorem continuous_expNegALowFromH_uncurry (A : DiscretePositiveOperator H) {σ : ℝ} {N : ℕ}
    (hN : 1 ≤ N) (hσ0 : 0 ≤ σ) : Continuous (fun p : ℝ × H ↦ expNegALowFromH A σ N p.1 p.2) := by
  rw [continuous_iff_continuousAt]; rintro ⟨t₀, y₀⟩
  refine continuousAt_clm_uncurry
    (mul_pos (Real.rpow_pos_of_pos (A.eig_pos (N - 1)) σ)
      (Real.exp_pos (A.eig (N - 1) * (|t₀| + 1))))
    zero_lt_one (continuous_expNegALowFromH_apply A σ N y₀).continuousAt fun t ht ↦ ?_
  have habs : |t| ≤ |t₀| + 1 := by
    have : |t - t₀| < 1 := by simpa [Real.dist_eq] using ht
    linarith [abs_sub_abs_le_abs_sub t t₀]
  exact (norm_expNegALowFromH_le A hN hσ0 t).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs (A.eig_nonneg _)))
    (Real.rpow_nonneg (A.eig_nonneg _) _))

theorem continuousOn_expNegAHighFromH_uncurry (A : DiscretePositiveOperator H) {σ : ℝ} (N : ℕ)
    (hσ0 : 0 ≤ σ) :
    ContinuousOn (fun p : ℝ × H ↦ expNegAHighFromH A σ N p.1 p.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
  rintro ⟨t₀, y₀⟩ ⟨ht₀, _⟩
  refine ContinuousAt.continuousWithinAt <| continuousAt_clm_uncurry
    (add_pos_of_nonneg_of_pos (Real.rpow_nonneg (div_nonneg hσ0 (half_pos ht₀).le) σ)
      (Real.rpow_pos_of_pos (A.eig_pos N) σ))
    (half_pos ht₀)
    ((continuousOn_expNegAHighFromH_apply A σ N y₀).continuousAt (Ioi_mem_nhds ht₀))
    fun t ht ↦ ?_
  have ht_gt : t₀ / 2 < t := by
    have h1 : |t - t₀| < t₀ / 2 := by simpa [Real.dist_eq] using ht
    linarith [(abs_lt.mp h1).1]
  have ht_pos : 0 < t := lt_trans (half_pos ht₀) ht_gt
  have hdiv : σ / t ≤ σ / (t₀ / 2) := by
    rcases eq_or_lt_of_le hσ0 with rfl | _
    · simp
    · exact div_le_div_of_nonneg_left hσ0 (half_pos ht₀) ht_gt.le
  calc ‖expNegAHighFromH A σ N t‖
      ≤ ((σ / t) ^ σ + (A.eig N) ^ σ) * Real.exp (-A.eig N * t) :=
        norm_expNegAHighFromH_le A N hσ0 ht_pos
    _ ≤ ((σ / t) ^ σ + (A.eig N) ^ σ) * 1 :=
        mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith [A.eig_pos N]))
          (add_nonneg (Real.rpow_nonneg (div_nonneg hσ0 ht_pos.le) _)
            (Real.rpow_nonneg (A.eig_nonneg N) _))
    _ = (σ / t) ^ σ + (A.eig N) ^ σ := mul_one _
    _ ≤ (σ / (t₀ / 2)) ^ σ + (A.eig N) ^ σ := by gcongr

theorem continuous_expNegAHighFromH_clamped (A : DiscretePositiveOperator H) {σ : ℝ} (N : ℕ)
    (hσ0 : 0 ≤ σ) {c : ℝ} (hc : 0 < c) :
    Continuous (fun p : ℝ × H ↦ expNegAHighFromH A σ N (max p.1 c) p.2) :=
  (continuousOn_expNegAHighFromH_uncurry A N hσ0).comp_continuous
    ((continuous_fst.max continuous_const).prodMk continuous_snd)
    fun p ↦ ⟨lt_of_lt_of_le hc (le_max_right p.1 c), trivial⟩

theorem aestronglyMeasurable_lowIntegrand (A : DiscretePositiveOperator H) {σ : ℝ} {N : ℕ}
    (hN : 1 ≤ N) (hσ0 : 0 ≤ σ) (β t : ℝ) {g : ℝ → H} {μ : Measure ℝ}
    (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable
      (fun s ↦ Real.exp (β * (t - s)) • expNegALowFromH A σ N (t - s) (g s)) μ :=
  ((continuous_const.mul (continuous_const.sub continuous_id)).rexp.aestronglyMeasurable).smul
    ((continuous_expNegALowFromH_uncurry A hN hσ0).comp_aestronglyMeasurable
      (((continuous_const (y := t)).sub continuous_id).aestronglyMeasurable.prodMk hg))

theorem aestronglyMeasurable_highIntegrand_Iic (A : DiscretePositiveOperator H) {σ : ℝ} (N : ℕ)
    (hσ0 : 0 ≤ σ) (β t : ℝ) {g : ℝ → H}
    (hg : AEStronglyMeasurable g (volume.restrict (Set.Iic t))) :
    AEStronglyMeasurable
      (fun s ↦ Real.exp (β * (t - s)) • expNegAHighFromH A σ N (t - s) (g s))
      (volume.restrict (Set.Iic t)) := by
  rw [← Measure.restrict_congr_set Iio_ae_eq_Iic]
  have hpair : AEStronglyMeasurable (fun s ↦ (t - s, g s)) (volume.restrict (Set.Iio t)) :=
    ((continuous_const.sub continuous_id).aestronglyMeasurable).prodMk
      (hg.mono_measure (Measure.restrict_mono Set.Iio_subset_Iic_self le_rfl))
  have hseq : ∀ n : ℕ, AEStronglyMeasurable
      (fun s ↦ expNegAHighFromH A σ N (max (t - s) (1 / ((n : ℝ) + 1))) (g s))
      (volume.restrict (Set.Iio t)) := fun n ↦
    (continuous_expNegAHighFromH_clamped A N hσ0 (by positivity)).comp_aestronglyMeasurable hpair
  have hlim : ∀ᵐ s ∂(volume.restrict (Set.Iio t)),
      Tendsto (fun n : ℕ ↦ expNegAHighFromH A σ N (max (t - s) (1 / ((n : ℝ) + 1))) (g s))
        atTop (𝓝 (expNegAHighFromH A σ N (t - s) (g s))) := by
    filter_upwards [ae_restrict_mem measurableSet_Iio] with s hs
    obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt (sub_pos.mpr hs)
    refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun n hn ↦ ?_
    rw [max_eq_left ((one_div_le_one_div_of_le (by positivity)
      (show (N₀ : ℝ) + 1 ≤ (n : ℝ) + 1 by exact_mod_cast Nat.add_le_add_right hn 1)).trans hN₀.le)]
  exact ((continuous_const.mul (continuous_const.sub continuous_id)).rexp.aestronglyMeasurable).smul
    (aestronglyMeasurable_of_tendsto_ae atTop hseq hlim)

theorem norm_lowIntegrand_le (A : DiscretePositiveOperator H) {σ : ℝ} {N : ℕ}
    (hN : 1 ≤ N) (hσ0 : 0 ≤ σ) (β : ℝ) {y : H} {M : ℝ} (hy : ‖y‖ ≤ M) {r : ℝ} (hr : r ≤ 0) :
    ‖Real.exp (β * r) • expNegALowFromH A σ N r y‖ ≤
      (M * (A.eig (N - 1)) ^ σ) * Real.exp ((β - A.eig (N - 1)) * r) := by
  have hpos := mul_nonneg (Real.rpow_nonneg (A.eig_nonneg (N - 1)) σ)
    (Real.exp_nonneg (-A.eig (N - 1) * r))
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (β * r) * ‖expNegALowFromH A σ N r y‖
      ≤ Real.exp (β * r) * (‖expNegALowFromH A σ N r‖ * ‖y‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (Real.exp_nonneg _)
    _ ≤ Real.exp (β * r) * (((A.eig (N - 1)) ^ σ * Real.exp (-A.eig (N - 1) * r)) * M) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (norm_expNegALowFromH_le_of_nonpos A hN hσ0 hr) hy
          (norm_nonneg _) hpos) (Real.exp_nonneg _)
    _ = (M * (A.eig (N - 1)) ^ σ) * Real.exp ((β - A.eig (N - 1)) * r) := by
        rw [show (β - A.eig (N - 1)) * r = β * r + (-A.eig (N - 1) * r) by ring, Real.exp_add]; ring

theorem norm_highIntegrand_le (A : DiscretePositiveOperator H) {σ : ℝ} (N : ℕ)
    (hσ0 : 0 ≤ σ) (β : ℝ) {y : H} {M : ℝ} (hy : ‖y‖ ≤ M) {r : ℝ} (hr : 0 < r) :
    ‖Real.exp (β * r) • expNegAHighFromH A σ N r y‖ ≤
      M * highKernel σ (A.eig N) (A.eig N - β) r := by
  have hpos := mul_nonneg (add_nonneg (Real.rpow_nonneg (div_nonneg hσ0 hr.le) σ)
    (Real.rpow_nonneg (A.eig_nonneg N) σ)) (Real.exp_nonneg (-A.eig N * r))
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (β * r) * ‖expNegAHighFromH A σ N r y‖
      ≤ Real.exp (β * r) * (‖expNegAHighFromH A σ N r‖ * ‖y‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (Real.exp_nonneg _)
    _ ≤ Real.exp (β * r) * ((((σ / r) ^ σ + (A.eig N) ^ σ) * Real.exp (-A.eig N * r)) * M) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (norm_expNegAHighFromH_le A N hσ0 hr) hy
          (norm_nonneg _) hpos) (Real.exp_nonneg _)
    _ = M * highKernel σ (A.eig N) (A.eig N - β) r := by
        rw [highKernel_def, show -(A.eig N - β) * r = β * r + (-A.eig N * r) by ring,
          Real.exp_add]; ring

/-- Backward low-mode integral $t \mapsto \int_0^t e^{\beta(t - s)} e^{-A(t - s)} P_N g(s)\,ds$. -/
noncomputable def lowModeBackIntegral (A : DiscretePositiveOperator H) (σ : ℝ) (N : ℕ) (β : ℝ)
    (g : ℝ → H) (t : ℝ) : FractionalPowerSpace A σ :=
  ∫ s in (0 : ℝ)..t, Real.exp (β * (t - s)) • expNegALowFromH A σ N (t - s) (g s)

lemma lowModeBackIntegral_def (A : DiscretePositiveOperator H) (σ : ℝ) (N : ℕ) (β : ℝ)
    (g : ℝ → H) (t : ℝ) :
    lowModeBackIntegral A σ N β g t =
      ∫ s in (0 : ℝ)..t, Real.exp (β * (t - s)) • expNegALowFromH A σ N (t - s) (g s) := by rfl

/-- High-mode integral $t \mapsto \int_{-\infty}^t e^{\beta(t - s)} e^{-A(t - s)} Q_N g(s)\,ds$. -/
noncomputable def highModeIntegral (A : DiscretePositiveOperator H) (σ : ℝ) (N : ℕ) (β : ℝ)
    (g : ℝ → H) (t : ℝ) : FractionalPowerSpace A σ :=
  ∫ s in Set.Iic t, Real.exp (β * (t - s)) • expNegAHighFromH A σ N (t - s) (g s)

lemma highModeIntegral_def (A : DiscretePositiveOperator H) (σ : ℝ) (N : ℕ) (β : ℝ)
    (g : ℝ → H) (t : ℝ) :
    highModeIntegral A σ N β g t =
      ∫ s in Set.Iic t, Real.exp (β * (t - s)) • expNegAHighFromH A σ N (t - s) (g s) := by rfl

theorem intervalIntegrable_lowIntegrand (A : DiscretePositiveOperator H) {σ : ℝ} {N : ℕ}
    (hN : 1 ≤ N) (hσ0 : 0 ≤ σ) (β t : ℝ) {g : ℝ → H} {M : ℝ}
    (hg_meas : AEStronglyMeasurable g volume) (hg_bdd : ∀ s, ‖g s‖ ≤ M) (a b : ℝ) :
    IntervalIntegrable (fun s ↦ Real.exp (β * (t - s)) • expNegALowFromH A σ N (t - s) (g s))
      volume a b := by
  have hmeas : AEStronglyMeasurable
      (fun s ↦ Real.exp (β * (t - s)) • expNegALowFromH A σ N (t - s) (g s))
      (volume.restrict (Set.uIoc a b)) :=
    aestronglyMeasurable_lowIntegrand A hN hσ0 β t (hg_meas.mono_measure Measure.restrict_le_self)
  refine (by fun_prop : Continuous fun s : ℝ ↦ Real.exp (β * (t - s)) *
    ((A.eig (N - 1)) ^ σ * Real.exp (A.eig (N - 1) * |t - s|)) * M).intervalIntegrable a b
    |>.mono_fun' hmeas (Eventually.of_forall fun s ↦ ?_)
  dsimp only
  have hpos := mul_nonneg (Real.rpow_nonneg (A.eig_nonneg (N - 1)) σ)
    (Real.exp_nonneg (A.eig (N - 1) * |t - s|))
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (β * (t - s)) * ‖expNegALowFromH A σ N (t - s) (g s)‖
      ≤ Real.exp (β * (t - s)) * (‖expNegALowFromH A σ N (t - s)‖ * ‖g s‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (Real.exp_nonneg _)
    _ ≤ Real.exp (β * (t - s)) *
          (((A.eig (N - 1)) ^ σ * Real.exp (A.eig (N - 1) * |t - s|)) * M) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (norm_expNegALowFromH_le A hN hσ0 _) (hg_bdd s)
          (norm_nonneg _) hpos) (Real.exp_nonneg _)
    _ = Real.exp (β * (t - s)) * ((A.eig (N - 1)) ^ σ * Real.exp (A.eig (N - 1) * |t - s|)) *
          M := by ring

theorem integrableOn_highIntegrand_Iic (A : DiscretePositiveOperator H) {σ : ℝ} (N : ℕ)
    (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) {β : ℝ} (hβ : β < A.eig N) (t : ℝ) {g : ℝ → H} {M : ℝ}
    (hg_meas : AEStronglyMeasurable g volume) (hg_bdd : ∀ s, ‖g s‖ ≤ M) :
    IntegrableOn (fun s ↦ Real.exp (β * (t - s)) • expNegAHighFromH A σ N (t - s) (g s))
      (Set.Iic t) volume := by
  refine ((integrableOn_highKernel_Iic (lam := A.eig N) hσ0 hσ1
      (sub_pos.mpr hβ) t).const_mul M).mono'
    (aestronglyMeasurable_highIntegrand_Iic A N hσ0 β t
      (hg_meas.mono_measure Measure.restrict_le_self)) ?_
  have hio : ∀ᵐ s ∂(volume.restrict (Set.Iic t)), s < t := by
    rw [← Measure.restrict_congr_set Iio_ae_eq_Iic]; exact ae_restrict_mem measurableSet_Iio
  filter_upwards [hio] with s hs; exact norm_highIntegrand_le A N hσ0 β (hg_bdd s) (sub_pos.mpr hs)

theorem norm_lowModeBackIntegral_le (A : DiscretePositiveOperator H) {σ : ℝ} {N : ℕ}
    (hN : 1 ≤ N) (hσ0 : 0 ≤ σ) {β : ℝ} (hβ : A.eig (N - 1) < β) {g : ℝ → H} {M : ℝ}
    (hg_meas : AEStronglyMeasurable g volume) (hg_bdd : ∀ s, ‖g s‖ ≤ M) {t : ℝ} (ht : t ≤ 0) :
    ‖lowModeBackIntegral A σ N β g t‖ ≤ M * (A.eig (N - 1)) ^ σ / (β - A.eig (N - 1)) := by
  have hM0 : 0 ≤ M := le_trans (norm_nonneg (g 0)) (hg_bdd 0)
  rw [lowModeBackIntegral_def, intervalIntegral.integral_symm t 0, norm_neg]
  calc ‖∫ s in t..(0 : ℝ), Real.exp (β * (t - s)) • expNegALowFromH A σ N (t - s) (g s)‖
      ≤ ∫ s in t..(0 : ℝ), ‖Real.exp (β * (t - s)) • expNegALowFromH A σ N (t - s) (g s)‖ :=
        intervalIntegral.norm_integral_le_integral_norm ht
    _ ≤ ∫ s in t..(0 : ℝ), (M * (A.eig (N - 1)) ^ σ) *
          Real.exp ((β - A.eig (N - 1)) * (t - s)) :=
        intervalIntegral.integral_mono_on ht
          (intervalIntegrable_lowIntegrand A hN hσ0 β t hg_meas hg_bdd t 0).norm
          ((by fun_prop : Continuous fun s ↦ (M * (A.eig (N - 1)) ^ σ) *
            Real.exp ((β - A.eig (N - 1)) * (t - s))).intervalIntegrable t 0)
          (fun s hs ↦ norm_lowIntegrand_le A hN hσ0 β (hg_bdd s) (sub_nonpos.mpr hs.1))
    _ = (M * (A.eig (N - 1)) ^ σ) * ∫ s in t..(0 : ℝ),
          Real.exp ((β - A.eig (N - 1)) * (t - s)) := intervalIntegral.integral_const_mul _ _
    _ ≤ (M * (A.eig (N - 1)) ^ σ) * (1 / (β - A.eig (N - 1))) :=
        mul_le_mul_of_nonneg_left (integral_exp_mul_sub_le (sub_pos.mpr hβ) ht)
          (mul_nonneg hM0 (Real.rpow_nonneg (A.eig_nonneg _) _))
    _ = M * (A.eig (N - 1)) ^ σ / (β - A.eig (N - 1)) := by ring

theorem norm_highModeIntegral_le (A : DiscretePositiveOperator H) {σ : ℝ} (N : ℕ)
    (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) {β : ℝ} (hβ : β < A.eig N) {g : ℝ → H} {M : ℝ}
    (hg_meas : AEStronglyMeasurable g volume) (hg_bdd : ∀ s, ‖g s‖ ≤ M) (t : ℝ) :
    ‖highModeIntegral A σ N β g t‖ ≤
      M * (σ ^ σ * Real.Gamma (1 - σ) / (A.eig N - β) ^ (1 - σ) +
        (A.eig N) ^ σ / (A.eig N - β)) := by
  rw [highModeIntegral_def]
  calc ‖∫ s in Set.Iic t, Real.exp (β * (t - s)) • expNegAHighFromH A σ N (t - s) (g s)‖
      ≤ ∫ s in Set.Iic t, ‖Real.exp (β * (t - s)) • expNegAHighFromH A σ N (t - s) (g s)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ s in Set.Iic t, M * highKernel σ (A.eig N) (A.eig N - β) (t - s) := by
        refine setIntegral_mono_ae_restrict
          (integrableOn_highIntegrand_Iic A N hσ0 hσ1 hβ t hg_meas hg_bdd).norm
          ((integrableOn_highKernel_Iic hσ0 hσ1 (sub_pos.mpr hβ) t).const_mul M) ?_
        have hio : ∀ᵐ s ∂(volume.restrict (Set.Iic t)), s < t := by
          rw [← Measure.restrict_congr_set Iio_ae_eq_Iic]; exact ae_restrict_mem measurableSet_Iio
        filter_upwards [hio] with s hs
        exact norm_highIntegrand_le A N hσ0 β (hg_bdd s) (sub_pos.mpr hs)
    _ = M * ∫ s in Set.Iic t, highKernel σ (A.eig N) (A.eig N - β) (t - s) :=
        integral_const_mul _ _
    _ = M * (σ ^ σ * Real.Gamma (1 - σ) / (A.eig N - β) ^ (1 - σ) +
          (A.eig N) ^ σ / (A.eig N - β)) := by
        rw [integral_highKernel_Iic hσ0 hσ1 (sub_pos.mpr hβ) t]

theorem continuous_lowModeBackIntegral (A : DiscretePositiveOperator H) {σ : ℝ} {N : ℕ}
    (hN : 1 ≤ N) (hσ0 : 0 ≤ σ) (β : ℝ) {g : ℝ → H} {M : ℝ}
    (hg_meas : AEStronglyMeasurable g volume) (hg_bdd : ∀ s, ‖g s‖ ≤ M) :
    Continuous (lowModeBackIntegral A σ N β g) := by
  let h : ℝ → FractionalPowerSpace A σ :=
    fun s ↦ Real.exp (-β * s) • expNegALowFromH A σ N (-s) (g s)
  have hh_int : ∀ a b, IntervalIntegrable h volume a b := fun a b ↦ by
    simpa [h, zero_sub, mul_neg] using
      intervalIntegrable_lowIntegrand A hN hσ0 β 0 hg_meas hg_bdd a b
  have heq : lowModeBackIntegral A σ N β g =
      fun t ↦ Real.exp (β * t) • expNegALow A σ N t (∫ s in (0 : ℝ)..t, h s) := by
    ext t : 1
    rw [lowModeBackIntegral_def, ← (expNegALow A σ N t).intervalIntegral_comp_comm (hh_int 0 t),
      ← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [h, map_smul, smul_smul, ← Real.exp_add, expNegALow_expNegALowFromH]
    rw [show β * t + -β * s = β * (t - s) by ring, show t + -s = t - s by ring]
  rw [heq]
  exact ((continuous_const.mul continuous_id).rexp).smul
    ((continuous_expNegALow_uncurry A σ hN).comp
      (continuous_id.prodMk (intervalIntegral.continuous_primitive hh_int 0)))

theorem continuous_highModeIntegral (A : DiscretePositiveOperator H) {σ : ℝ} (N : ℕ)
    (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) {β : ℝ} (hβ : β < A.eig N) {g : ℝ → H} {M : ℝ}
    (hg_meas : AEStronglyMeasurable g volume) (hg_bdd : ∀ s, ‖g s‖ ≤ M) :
    Continuous (highModeIntegral A σ N β g) := by
  rw [continuous_iff_continuousAt]; intro t₀; rw [Metric.continuousAt_iff]; intro ε hε
  let f_ind : ℝ → ℝ :=
    Set.indicator (Set.Ioi 0) (fun x ↦ M * highKernel σ (A.eig N) (A.eig N - β) x)
  have hf_int : Integrable f_ind volume := (integrable_indicator_iff measurableSet_Ioi).mpr
    ((integrableOn_highKernel_Ioi (lam := A.eig N) hσ0 hσ1 (sub_pos.mpr hβ)).const_mul M)
  have hprim := intervalIntegral.continuous_primitive (fun a b ↦ hf_int.intervalIntegrable) 0
  obtain ⟨r₀, hr₀_pos, hr₀⟩ :=
    Metric.continuousAt_iff.mp hprim.continuousAt (ε / 3) (by positivity)
  set η := r₀ / 3; have hη_pos : 0 < η := by positivity
  set a := t₀ - η; set v := highModeIntegral A σ N β g a
  have htail : ∀ u ∈ Set.Icc (0 : ℝ) (2 * η),
      ∫ x in Set.Ioc (0 : ℝ) u, M * highKernel σ (A.eig N) (A.eig N - β) x < ε / 3 := by
    intro u hu
    have hval := hr₀ (show dist u 0 < r₀ by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]; simp only [η] at hu; linarith [hu.2])
    rw [intervalIntegral.integral_same, Real.dist_eq, sub_zero,
      intervalIntegral.integral_of_le hu.1, setIntegral_congr_fun measurableSet_Ioc
        fun x hx ↦ Set.indicator_of_mem hx.1 _] at hval
    exact (le_abs_self _).trans_lt hval
  have hsplit_eq : ∀ t : ℝ, a < t → highModeIntegral A σ N β g t =
      Real.exp (β * (t - a)) • expNegAHigh A σ N (t - a) v +
      ∫ s in Set.Ioc a t, Real.exp (β * (t - s)) • expNegAHighFromH A σ N (t - s) (g s) := by
    intro t hat
    have ht_int := integrableOn_highIntegrand_Iic A N hσ0 hσ1 hβ t hg_meas hg_bdd
    have ha_int := integrableOn_highIntegrand_Iic A N hσ0 hσ1 hβ a hg_meas hg_bdd
    rw [highModeIntegral_def, ← Set.Iic_union_Ioc_eq_Iic hat.le,
      setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        (ht_int.mono_set (Set.Iic_subset_Iic.mpr hat.le))
        (ht_int.mono_set Set.Ioc_subset_Iic_self)]
    congr 1
    simp only [v, highModeIntegral_def]
    rw [← (expNegAHigh A σ N (t - a)).integral_comp_comm ha_int, ← integral_smul]
    have hio : ∀ᵐ s ∂(volume.restrict (Set.Iic a)), s < a := by
      rw [← Measure.restrict_congr_set Iio_ae_eq_Iic]; exact ae_restrict_mem measurableSet_Iio
    refine setIntegral_congr_ae measurableSet_Iic ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Iic).mp hio] with s hs hs_mem
    simp only [map_smul, smul_smul, ← Real.exp_add]
    rw [expNegAHigh_expNegAHighFromH A σ N (sub_nonneg.mpr hat.le) (sub_pos.mpr (hs hs_mem))]
    rw [show β * (t - a) + β * (a - s) = β * (t - s) by ring, show t - a + (a - s) = t - s by ring]
  have hrem_bound : ∀ t : ℝ, a ≤ t → t - a ≤ 2 * η →
      ‖∫ s in Set.Ioc a t, Real.exp (β * (t - s)) • expNegAHighFromH A σ N (t - s) (g s)‖ <
        ε / 3 := by
    intro t hat hta
    have ht_int := integrableOn_highIntegrand_Iic A N hσ0 hσ1 hβ t hg_meas hg_bdd
    have hdom_Ioc : IntegrableOn (fun s ↦ M * highKernel σ (A.eig N) (A.eig N - β) (t - s))
        (Set.Ioc a t) volume :=
      IntegrableOn.mono_set
        ((integrableOn_highKernel_Iic (lam := A.eig N) hσ0 hσ1 (sub_pos.mpr hβ) t).const_mul M)
        Set.Ioc_subset_Iic_self
    have hchg : ∫ s in Set.Ioc a t, M * highKernel σ (A.eig N) (A.eig N - β) (t - s) =
        ∫ x in Set.Ioc (0 : ℝ) (t - a), M * highKernel σ (A.eig N) (A.eig N - β) x := by
      rw [← intervalIntegral.integral_of_le hat,
        ← intervalIntegral.integral_of_le (sub_nonneg.mpr hat),
        intervalIntegral.integral_comp_sub_left
          (fun x ↦ M * highKernel σ (A.eig N) (A.eig N - β) x) t, sub_self]
    refine (norm_integral_le_integral_norm _).trans_lt ?_
    refine (setIntegral_mono_ae_restrict (ht_int.mono_set Set.Ioc_subset_Iic_self).norm hdom_Ioc ?_)
      |>.trans_lt (hchg.trans_lt (htail (t - a) ⟨sub_nonneg.mpr hat, hta⟩))
    have hio : ∀ᵐ s ∂(volume.restrict (Set.Ioc a t)), s < t := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact (ae_restrict_mem measurableSet_Ioo).mono fun _ hs ↦ hs.2
    filter_upwards [hio] with s hs
    exact norm_highIntegrand_le A N hσ0 β (hg_bdd s) (sub_pos.mpr hs)
  have hnn : Continuous (fun t : ℝ ↦ Real.exp (β * (t - a)) •
      expNegAHigh A σ N (Real.toNNReal (t - a) : ℝ) v) :=
    ((continuous_const.mul (continuous_id.sub continuous_const)).rexp).smul
      ((continuous_expNegAHigh_apply A σ N v).comp
        (continuous_real_toNNReal.comp (continuous_id.sub continuous_const)))
  have hmain_cont : ContinuousAt
      (fun t : ℝ ↦ Real.exp (β * (t - a)) • expNegAHigh A σ N (t - a) v) t₀ :=
    hnn.continuousAt.congr (by
      filter_upwards [Ioi_mem_nhds (show a < t₀ by simp [a, hη_pos])] with t (ht : a < t)
      rw [Real.coe_toNNReal _ (sub_nonneg.mpr ht.le)])
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hmain_cont (ε / 3) (by positivity)
  refine ⟨min δ₁ (η / 2), lt_min hδ₁_pos (by positivity), fun t ht ↦ ?_⟩
  have ht2 : |t - t₀| < η / 2 := by simpa [Real.dist_eq] using lt_of_lt_of_le ht (min_le_right _ _)
  have hat : a < t := by have := (abs_lt.mp ht2).1; simp only [a]; linarith
  have hta : t - a ≤ 2 * η := by have := (abs_lt.mp ht2).2; simp only [a]; linarith
  have hat₀ : a < t₀ := by simp [a, hη_pos]
  rw [dist_eq_norm, hsplit_eq t hat, hsplit_eq t₀ hat₀]
  have h1 : ‖Real.exp (β * (t - a)) • expNegAHigh A σ N (t - a) v -
      Real.exp (β * (t₀ - a)) • expNegAHigh A σ N (t₀ - a) v‖ < ε / 3 := by
    simpa [dist_eq_norm] using hδ₁ (lt_of_lt_of_le ht (min_le_left _ _))
  have hre : (Real.exp (β * (t - a)) • expNegAHigh A σ N (t - a) v +
        ∫ s in Set.Ioc a t, Real.exp (β * (t - s)) • expNegAHighFromH A σ N (t - s) (g s)) -
      (Real.exp (β * (t₀ - a)) • expNegAHigh A σ N (t₀ - a) v +
        ∫ s in Set.Ioc a t₀, Real.exp (β * (t₀ - s)) • expNegAHighFromH A σ N (t₀ - s) (g s)) =
      (Real.exp (β * (t - a)) • expNegAHigh A σ N (t - a) v -
        Real.exp (β * (t₀ - a)) • expNegAHigh A σ N (t₀ - a) v) +
      ((∫ s in Set.Ioc a t, Real.exp (β * (t - s)) • expNegAHighFromH A σ N (t - s) (g s)) -
        (∫ s in Set.Ioc a t₀,
          Real.exp (β * (t₀ - s)) • expNegAHighFromH A σ N (t₀ - s) (g s))) := by
    abel
  rw [hre]
  exact ((norm_add_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))).trans_lt
    ((add_lt_add h1 (add_lt_add (hrem_bound t hat.le hta)
      (hrem_bound t₀ hat₀.le (by simp [a]; linarith)))).trans_eq (by ring))

end IntegralOperators

/-! ### 5. Backward Lyapunov–Perron Operator $\mathcal{Y}$ and Fixed Point (Step 1) -/

section BackwardLyapunovPerron

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Clamped weighted drift $s \mapsto G_w(s, \psi(\min(s, 0)))$ on $\mathbb{R}$. -/
noncomputable def backWeightedDrift {A : DiscretePositiveOperator H} {σ : ℝ}
    (β : ℝ) (z : ℝ → ℝ) (F : FractionalPowerSpace A σ → H)
    (ψ : BackCurveSpace A σ) (s : ℝ) : H :=
  weightedDrift β z F s (ψ ⟨min s 0, min_le_right s 0⟩)

lemma backWeightedDrift_def {A : DiscretePositiveOperator H} {σ : ℝ}
    (β : ℝ) (z : ℝ → ℝ) (F : FractionalPowerSpace A σ → H)
    (ψ : BackCurveSpace A σ) (s : ℝ) :
    backWeightedDrift β z F ψ s = weightedDrift β z F s (ψ ⟨min s 0, min_le_right s 0⟩) := by rfl

lemma backWeightedDrift_of_nonpos {A : DiscretePositiveOperator H} {σ : ℝ}
    (β : ℝ) (z : ℝ → ℝ) (F : FractionalPowerSpace A σ → H)
    (ψ : BackCurveSpace A σ) {s : ℝ} (hs : s ≤ 0) :
    backWeightedDrift β z F ψ s = weightedDrift β z F s (ψ ⟨s, hs⟩) := by
  simp [backWeightedDrift, min_eq_left hs]

theorem aestronglyMeasurable_backWeightedDrift {A : DiscretePositiveOperator H} {σ L : ℝ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L)
    (β : ℝ) {z : ℝ → ℝ} (hz : LocallyIntegrable z volume) (ψ : BackCurveSpace A σ) :
    AEStronglyMeasurable (backWeightedDrift β z F ψ) volume := by
  have heq : backWeightedDrift β z F ψ = fun s ↦ lpWeight β z s •
      (Real.exp (-z s) • F (Real.exp (z s) • ((lpWeight β z s)⁻¹ •
        ψ ⟨min s 0, min_le_right s 0⟩))) := by
    ext s; simp [backWeightedDrift, weightedDrift_def, conjDrift_def]
  rw [heq]
  have hψ_cont : Continuous (fun s : ℝ ↦ ψ ⟨min s 0, min_le_right s 0⟩) :=
    ψ.continuous.comp (Continuous.subtype_mk (continuous_id.min continuous_const) _)
  have hw_cont := continuous_lpWeight β hz; have hz_m := hz.aestronglyMeasurable
  exact hw_cont.aestronglyMeasurable.smul
    ((Real.continuous_exp.comp_aestronglyMeasurable hz_m.neg).smul
      (hF.continuous.comp_aestronglyMeasurable
        ((Real.continuous_exp.comp_aestronglyMeasurable hz_m).smul
          (((hw_cont.inv₀ (lpWeight_ne_zero β z)).smul hψ_cont).aestronglyMeasurable))))

theorem norm_backWeightedDrift_le {A : DiscretePositiveOperator H} {σ L : ℝ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L)
    (β : ℝ) (z : ℝ → ℝ) (ψ : BackCurveSpace A σ) (s : ℝ) :
    ‖backWeightedDrift β z F ψ s‖ ≤ L * ‖ψ‖ :=
  (norm_weightedDrift_le hF β z s _).trans
    (mul_le_mul_of_nonneg_left (ψ.norm_coe_le_norm _) hF.L_pos.le)

theorem norm_backWeightedDrift_sub_le {A : DiscretePositiveOperator H} {σ L : ℝ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L)
    (β : ℝ) (z : ℝ → ℝ) (ψ₁ ψ₂ : BackCurveSpace A σ) (s : ℝ) :
    ‖backWeightedDrift β z F ψ₁ s - backWeightedDrift β z F ψ₂ s‖ ≤ L * ‖ψ₁ - ψ₂‖ :=
  (norm_weightedDrift_sub_le hF β z s _ _).trans
    (mul_le_mul_of_nonneg_left ((ψ₁ - ψ₂).norm_coe_le_norm _) hF.L_pos.le)

theorem norm_exp_mul_expNegALow_le (A : DiscretePositiveOperator H) {σ : ℝ} {N : ℕ}
    (hN : 1 ≤ N) {β : ℝ} (hβ : A.eig (N - 1) < β) {t : ℝ} (ht : t ≤ 0)
    (ξ : FractionalPowerSpace A σ) :
    ‖Real.exp (β * t) • expNegALow A σ N t ξ‖ ≤ ‖ξ‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (β * t) * ‖expNegALow A σ N t ξ‖
      ≤ Real.exp (β * t) * (‖expNegALow A σ N t‖ * ‖ξ‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (Real.exp_nonneg _)
    _ ≤ Real.exp (β * t) * (Real.exp (-A.eig (N - 1) * t) * ‖ξ‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (norm_expNegALow_le_of_nonpos A σ hN ht) (norm_nonneg _)) (Real.exp_nonneg _)
    _ = Real.exp ((β - A.eig (N - 1)) * t) * ‖ξ‖ := by
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ 1 * ‖ξ‖ := mul_le_mul_of_nonneg_right
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hβ).le ht))
        (norm_nonneg _)
    _ = ‖ξ‖ := one_mul _

section FixedParams
variable (A : DiscretePositiveOperator H) {σ L : ℝ} {N : ℕ}
  {F : FractionalPowerSpace A σ → H} {β : ℝ} {z : ℝ → ℝ}

/-- Backward Lyapunov–Perron operator $\mathcal{Y}(\cdot, z, \xi)$ on `BackCurveSpace A σ`. -/
noncomputable def lpOperator (hN : 1 ≤ N) (hF : IsNonlinearDrift A σ F L)
    (hz : LocallyIntegrable z volume) (hβ : β ∈ Set.Ioo (A.eig (N - 1)) (A.eig N))
    (ξ : FractionalPowerSpace A σ) (ψ : BackCurveSpace A σ) : BackCurveSpace A σ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t : Set.Iic (0 : ℝ) ↦
      Real.exp (β * t.1) • expNegALow A σ N t.1 ξ +
      lowModeBackIntegral A σ N β (backWeightedDrift β z F ψ) t.1 +
      highModeIntegral A σ N β (backWeightedDrift β z F ψ) t.1)
    ((((((continuous_const.mul continuous_id).rexp).smul
          (continuous_expNegALow_apply A σ N ξ)).add
        (continuous_lowModeBackIntegral A hN hF.σ_nonneg β
          (aestronglyMeasurable_backWeightedDrift hF β hz ψ)
          (norm_backWeightedDrift_le hF β z ψ))).add
      (continuous_highModeIntegral A N hF.σ_nonneg hF.σ_lt_one hβ.2
        (aestronglyMeasurable_backWeightedDrift hF β hz ψ)
        (norm_backWeightedDrift_le hF β z ψ))).comp continuous_subtype_val)
    (‖ξ‖ + lpContractionConst A σ L N β * ‖ψ‖)
    (fun ⟨t, ht⟩ ↦ by
      have hg_m := aestronglyMeasurable_backWeightedDrift hF β hz ψ
      have hg_b := norm_backWeightedDrift_le hF β z ψ
      have h1 := norm_exp_mul_expNegALow_le A hN hβ.1 ht ξ
      have h2 := norm_lowModeBackIntegral_le A hN hF.σ_nonneg hβ.1 hg_m hg_b ht
      have h3 := norm_highModeIntegral_le A N hF.σ_nonneg hF.σ_lt_one hβ.2 hg_m hg_b t
      have hsum : (L * ‖ψ‖) * (A.eig (N - 1)) ^ σ / (β - A.eig (N - 1)) +
          (L * ‖ψ‖) * (σ ^ σ * Real.Gamma (1 - σ) / (A.eig N - β) ^ (1 - σ) +
            (A.eig N) ^ σ / (A.eig N - β)) = lpContractionConst A σ L N β * ‖ψ‖ := by
        rw [lpContractionConst_def]; ring
      exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
        ((add_le_add (add_le_add h1 h2) h3).trans_eq (by linarith)))

@[simp] theorem lpOperator_apply (hN : 1 ≤ N) (hF : IsNonlinearDrift A σ F L)
    (hz : LocallyIntegrable z volume) (hβ : β ∈ Set.Ioo (A.eig (N - 1)) (A.eig N))
    (ξ : FractionalPowerSpace A σ) (ψ : BackCurveSpace A σ) (t : Set.Iic (0 : ℝ)) :
    lpOperator A hN hF hz hβ ξ ψ t =
      Real.exp (β * t.1) • expNegALow A σ N t.1 ξ +
      lowModeBackIntegral A σ N β (backWeightedDrift β z F ψ) t.1 +
      highModeIntegral A σ N β (backWeightedDrift β z F ψ) t.1 := by rfl

theorem dist_lpOperator_le (hN : 1 ≤ N) (hF : IsNonlinearDrift A σ F L)
    (hz : LocallyIntegrable z volume) (hβ : β ∈ Set.Ioo (A.eig (N - 1)) (A.eig N))
    (ξ₁ ξ₂ : FractionalPowerSpace A σ) (ψ₁ ψ₂ : BackCurveSpace A σ) :
    dist (lpOperator A hN hF hz hβ ξ₁ ψ₁) (lpOperator A hN hF hz hβ ξ₂ ψ₂) ≤
      ‖ξ₁ - ξ₂‖ + lpContractionConst A σ L N β * dist ψ₁ ψ₂ := by
  have hC_nn : 0 ≤ ‖ξ₁ - ξ₂‖ + lpContractionConst A σ L N β * dist ψ₁ ψ₂ :=
    add_nonneg (norm_nonneg _)
      (mul_nonneg (lpContractionConst_nonneg A hF.σ_nonneg hF.σ_lt_one hF.L_pos N hβ) dist_nonneg)
  rw [dist_eq_norm, BoundedContinuousFunction.norm_le hC_nn]; intro ⟨t, ht⟩
  let dg : ℝ → H := backWeightedDrift β z F ψ₁ - backWeightedDrift β z F ψ₂
  have hdg_m := (aestronglyMeasurable_backWeightedDrift hF β hz ψ₁).sub
    (aestronglyMeasurable_backWeightedDrift hF β hz ψ₂)
  have hdg_b : ∀ s, ‖dg s‖ ≤ L * ‖ψ₁ - ψ₂‖ := norm_backWeightedDrift_sub_le hF β z ψ₁ ψ₂
  have hlow_sub : lowModeBackIntegral A σ N β (backWeightedDrift β z F ψ₁) t -
      lowModeBackIntegral A σ N β (backWeightedDrift β z F ψ₂) t =
      lowModeBackIntegral A σ N β dg t := by
    rw [lowModeBackIntegral_def, lowModeBackIntegral_def, lowModeBackIntegral_def,
      ← intervalIntegral.integral_sub
        (intervalIntegrable_lowIntegrand A hN hF.σ_nonneg β t
          (aestronglyMeasurable_backWeightedDrift hF β hz ψ₁)
          (norm_backWeightedDrift_le hF β z ψ₁) 0 t)
        (intervalIntegrable_lowIntegrand A hN hF.σ_nonneg β t
          (aestronglyMeasurable_backWeightedDrift hF β hz ψ₂)
          (norm_backWeightedDrift_le hF β z ψ₂) 0 t)]
    exact intervalIntegral.integral_congr fun s _ ↦ by simp [dg, smul_sub]
  have hhigh_sub : highModeIntegral A σ N β (backWeightedDrift β z F ψ₁) t -
      highModeIntegral A σ N β (backWeightedDrift β z F ψ₂) t =
      highModeIntegral A σ N β dg t := by
    rw [highModeIntegral_def, highModeIntegral_def, highModeIntegral_def,
      ← integral_sub
        (integrableOn_highIntegrand_Iic A N hF.σ_nonneg hF.σ_lt_one hβ.2 t
          (aestronglyMeasurable_backWeightedDrift hF β hz ψ₁)
          (norm_backWeightedDrift_le hF β z ψ₁))
        (integrableOn_highIntegrand_Iic A N hF.σ_nonneg hF.σ_lt_one hβ.2 t
          (aestronglyMeasurable_backWeightedDrift hF β hz ψ₂)
          (norm_backWeightedDrift_le hF β z ψ₂))]
    exact setIntegral_congr_fun measurableSet_Iic fun s _ ↦ by simp [dg, smul_sub]
  have hdiff : (lpOperator A hN hF hz hβ ξ₁ ψ₁ - lpOperator A hN hF hz hβ ξ₂ ψ₂) ⟨t, ht⟩ =
      Real.exp (β * t) • expNegALow A σ N t (ξ₁ - ξ₂) +
      lowModeBackIntegral A σ N β dg t + highModeIntegral A σ N β dg t := by
    simp only [sub_apply, lpOperator_apply, ← hlow_sub, ← hhigh_sub, map_sub, smul_sub]; abel
  rw [hdiff, dist_eq_norm]
  have h1 := norm_exp_mul_expNegALow_le A hN hβ.1 ht (ξ₁ - ξ₂)
  have h2 := norm_lowModeBackIntegral_le A hN hF.σ_nonneg hβ.1 hdg_m hdg_b ht
  have h3 := norm_highModeIntegral_le A N hF.σ_nonneg hF.σ_lt_one hβ.2 hdg_m hdg_b t
  have hsum : (L * ‖ψ₁ - ψ₂‖) * (A.eig (N - 1)) ^ σ / (β - A.eig (N - 1)) +
      (L * ‖ψ₁ - ψ₂‖) * (σ ^ σ * Real.Gamma (1 - σ) / (A.eig N - β) ^ (1 - σ) +
        (A.eig N) ^ σ / (A.eig N - β)) = lpContractionConst A σ L N β * ‖ψ₁ - ψ₂‖ := by
    rw [lpContractionConst_def]; ring
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
    ((add_le_add (add_le_add h1 h2) h3).trans_eq (by linarith))

theorem contractingWith_lpOperator (hN : 1 ≤ N) (hF : IsNonlinearDrift A σ F L)
    (hz : LocallyIntegrable z volume) (hβ : β ∈ Set.Ioo (A.eig (N - 1)) (A.eig N))
    (hcontr : lpContractionConst A σ L N β < 1) (ξ : FractionalPowerSpace A σ) :
    ContractingWith
      ⟨lpContractionConst A σ L N β,
        lpContractionConst_nonneg A hF.σ_nonneg hF.σ_lt_one hF.L_pos N hβ⟩
      (lpOperator A hN hF hz hβ ξ) :=
  ⟨by exact_mod_cast hcontr, LipschitzWith.of_dist_le_mul fun ψ₁ ψ₂ ↦ by
    have h := dist_lpOperator_le A hN hF hz hβ ξ ξ ψ₁ ψ₂
    simp only [sub_self, norm_zero, zero_add] at h
    exact h⟩

theorem contractingWith_lpOperator_of_le {μ' : ℝ} (hN : 1 ≤ N) (hF : IsNonlinearDrift A σ F L)
    (hz : LocallyIntegrable z volume) (hβ : β ∈ Set.Ioo (A.eig (N - 1)) (A.eig N))
    (hμ'0 : 0 ≤ μ') (hμ'1 : μ' < 1) (hle : lpContractionConst A σ L N β ≤ μ')
    (ξ : FractionalPowerSpace A σ) :
    ContractingWith ⟨μ', hμ'0⟩ (lpOperator A hN hF hz hβ ξ) := by
  refine ⟨by exact_mod_cast hμ'1, LipschitzWith.of_dist_le_mul fun ψ₁ ψ₂ ↦ ?_⟩
  have h := dist_lpOperator_le A hN hF hz hβ ξ ξ ψ₁ ψ₂
  simp only [sub_self, norm_zero, zero_add] at h
  exact h.trans (mul_le_mul_of_nonneg_right hle dist_nonneg)

/-- Unique fixed point of `lpOperator` in weighted coordinates (`BackCurveSpace A σ`). -/
noncomputable def lpFixedPointWeighted (hN : 1 ≤ N) (hF : IsNonlinearDrift A σ F L)
    (hz : LocallyIntegrable z volume) (hβ : β ∈ Set.Ioo (A.eig (N - 1)) (A.eig N))
    (hcontr : lpContractionConst A σ L N β < 1) (ξ : FractionalPowerSpace A σ) :
    BackCurveSpace A σ :=
  (contractingWith_lpOperator A hN hF hz hβ hcontr ξ).fixedPoint _

/-- Unique fixed point $\bar{u}(\cdot, z, \xi) \in \mathcal{C}_\beta^-(z)$ (`\label{3-4.1}`). -/
noncomputable def lpFixedPoint (hN : 1 ≤ N) (hF : IsNonlinearDrift A σ F L)
    (hz : LocallyIntegrable z volume) (hβ : β ∈ Set.Ioo (A.eig (N - 1)) (A.eig N))
    (hcontr : lpContractionConst A σ L N β < 1) (ξ : FractionalPowerSpace A σ) (t : ℝ) :
    FractionalPowerSpace A σ :=
  fromWeightedBack β z (lpFixedPointWeighted A hN hF hz hβ hcontr ξ) t

lemma lpFixedPoint_def (hN : 1 ≤ N) (hF : IsNonlinearDrift A σ F L)
    (hz : LocallyIntegrable z volume) (hβ : β ∈ Set.Ioo (A.eig (N - 1)) (A.eig N))
    (hcontr : lpContractionConst A σ L N β < 1) (ξ : FractionalPowerSpace A σ) (t : ℝ) :
    lpFixedPoint A hN hF hz hβ hcontr ξ t =
      fromWeightedBack β z (lpFixedPointWeighted A hN hF hz hβ hcontr ξ) t := by rfl

theorem lpFixedPointWeighted_isFixedPt (hN : 1 ≤ N) (hF : IsNonlinearDrift A σ F L)
    (hz : LocallyIntegrable z volume) (hβ : β ∈ Set.Ioo (A.eig (N - 1)) (A.eig N))
    (hcontr : lpContractionConst A σ L N β < 1) (ξ : FractionalPowerSpace A σ) :
    lpOperator A hN hF hz hβ ξ (lpFixedPointWeighted A hN hF hz hβ hcontr ξ) =
      lpFixedPointWeighted A hN hF hz hβ hcontr ξ :=
  (contractingWith_lpOperator A hN hF hz hβ hcontr ξ).fixedPoint_isFixedPt

theorem lpFixedPointWeighted_unique (hN : 1 ≤ N) (hF : IsNonlinearDrift A σ F L)
    (hz : LocallyIntegrable z volume) (hβ : β ∈ Set.Ioo (A.eig (N - 1)) (A.eig N))
    (hcontr : lpContractionConst A σ L N β < 1) (ξ : FractionalPowerSpace A σ)
    {ψ : BackCurveSpace A σ} (hψ : lpOperator A hN hF hz hβ ξ ψ = ψ) :
    ψ = lpFixedPointWeighted A hN hF hz hβ hcontr ξ :=
  (contractingWith_lpOperator A hN hF hz hβ hcontr ξ).fixedPoint_unique hψ

theorem tendsto_iterate_lpFixedPointWeighted (hN : 1 ≤ N) (hF : IsNonlinearDrift A σ F L)
    (hz : LocallyIntegrable z volume) (hβ : β ∈ Set.Ioo (A.eig (N - 1)) (A.eig N))
    (hcontr : lpContractionConst A σ L N β < 1) (ξ : FractionalPowerSpace A σ)
    (ψ₀ : BackCurveSpace A σ) :
    Tendsto (fun n : ℕ ↦ (lpOperator A hN hF hz hβ ξ)^[n] ψ₀) atTop
      (𝓝 (lpFixedPointWeighted A hN hF hz hβ hcontr ξ)) :=
  (contractingWith_lpOperator A hN hF hz hβ hcontr ξ).tendsto_iterate_fixedPoint ψ₀

/-- Unweighted integral equation `(3-4.1)` satisfied by `lpFixedPoint` for all $t \le 0$. -/
theorem lpFixedPoint_eq (hN : 1 ≤ N) (hF : IsNonlinearDrift A σ F L)
    (hz : LocallyIntegrable z volume) (hβ : β ∈ Set.Ioo (A.eig (N - 1)) (A.eig N))
    (hcontr : lpContractionConst A σ L N β < 1) (ξ : FractionalPowerSpace A σ)
    {t : ℝ} (ht : t ≤ 0) :
    lpFixedPoint A hN hF hz hβ hcontr ξ t =
      Real.exp (∫ r in (0 : ℝ)..t, z r) • expNegALow A σ N t ξ +
      (∫ s in (0 : ℝ)..t, Real.exp (∫ r in s..t, z r) •
        expNegALowFromH A σ N (t - s)
          (conjDrift z F s (lpFixedPoint A hN hF hz hβ hcontr ξ s))) +
      (∫ s in Set.Iic t, Real.exp (∫ r in s..t, z r) •
        expNegAHighFromH A σ N (t - s)
          (conjDrift z F s (lpFixedPoint A hN hF hz hβ hcontr ξ s))) := by
  set ψ := lpFixedPointWeighted A hN hF hz hβ hcontr ξ
  have hfp := DFunLike.congr_fun (lpFixedPointWeighted_isFixedPt A hN hF hz hβ hcontr ξ) ⟨t, ht⟩
  rw [lpFixedPoint_def, fromWeightedBack_of_nonpos β z ψ ht, ← hfp, lpOperator_apply,
    smul_add, smul_add]; dsimp only
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · rw [smul_smul, lpWeight_def, ← Real.exp_neg, ← Real.exp_add]; congr 2; ring
  · rw [lowModeBackIntegral_def, ← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hs0 : s ≤ 0 := by rcases Set.mem_uIcc.mp hs with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
    rw [backWeightedDrift_of_nonpos β z F ψ hs0, weightedDrift_def, map_smul, smul_smul,
      smul_smul, inv_lpWeight_mul_exp_mul β hz s t, lpFixedPoint_def,
      fromWeightedBack_of_nonpos β z ψ hs0]
  · rw [highModeIntegral_def, ← integral_smul]
    refine setIntegral_congr_fun measurableSet_Iic fun s hs ↦ ?_
    have hs0 : s ≤ 0 := le_trans hs ht
    rw [backWeightedDrift_of_nonpos β z F ψ hs0, weightedDrift_def, map_smul, smul_smul,
      smul_smul, inv_lpWeight_mul_exp_mul β hz s t, lpFixedPoint_def,
      fromWeightedBack_of_nonpos β z ψ hs0]

theorem projP_lpFixedPoint_zero (hN : 1 ≤ N) (hF : IsNonlinearDrift A σ F L)
    (hz : LocallyIntegrable z volume) (hβ : β ∈ Set.Ioo (A.eig (N - 1)) (A.eig N))
    (hcontr : lpContractionConst A σ L N β < 1) (ξ : FractionalPowerSpace A σ) :
    projP A σ N (lpFixedPoint A hN hF hz hβ hcontr ξ 0) = projP A σ N ξ := by
  set ψ := lpFixedPointWeighted A hN hF hz hβ hcontr ξ
  have hfp := DFunLike.congr_fun (lpFixedPointWeighted_isFixedPt A hN hF hz hβ hcontr ξ) ⟨0, le_rfl⟩
  rw [lpFixedPoint_def, fromWeightedBack_zero, ← hfp, lpOperator_apply, lowModeBackIntegral_def,
    intervalIntegral.integral_same, add_zero, map_add, highModeIntegral_def,
    ← (projP A σ N).integral_comp_comm
      (integrableOn_highIntegrand_Iic A N hF.σ_nonneg hF.σ_lt_one hβ.2 0
        (aestronglyMeasurable_backWeightedDrift hF β hz ψ)
        (norm_backWeightedDrift_le hF β z ψ))]
  simp

/-- Step 1 Lipschitz bound (`\label{3-4.3}`) in weighted coordinates. -/
theorem norm_lpFixedPointWeighted_sub_le {μ' : ℝ} (hN : 1 ≤ N) (hF : IsNonlinearDrift A σ F L)
    (hz : LocallyIntegrable z volume) (hβ : β ∈ Set.Ioo (A.eig (N - 1)) (A.eig N))
    (hcontr : lpContractionConst A σ L N β < 1) (hle : lpContractionConst A σ L N β ≤ μ')
    (hμ'1 : μ' < 1) (ξ₁ ξ₂ : FractionalPowerSpace A σ) :
    ‖lpFixedPointWeighted A hN hF hz hβ hcontr ξ₁ -
      lpFixedPointWeighted A hN hF hz hβ hcontr ξ₂‖ ≤ (1 - μ')⁻¹ * ‖ξ₁ - ξ₂‖ := by
  set ψ₁ := lpFixedPointWeighted A hN hF hz hβ hcontr ξ₁
  set ψ₂ := lpFixedPointWeighted A hN hF hz hβ hcontr ξ₂
  have hfp₁ : lpOperator A hN hF hz hβ ξ₁ ψ₁ = ψ₁ :=
    lpFixedPointWeighted_isFixedPt A hN hF hz hβ hcontr ξ₁
  have hfp₂ : lpOperator A hN hF hz hβ ξ₂ ψ₂ = ψ₂ :=
    lpFixedPointWeighted_isFixedPt A hN hF hz hβ hcontr ξ₂
  have hdist : dist ψ₁ ψ₂ ≤ ‖ξ₁ - ξ₂‖ + lpContractionConst A σ L N β * dist ψ₁ ψ₂ := by
    conv_lhs => rw [← hfp₁, ← hfp₂]
    exact dist_lpOperator_le A hN hF hz hβ ξ₁ ξ₂ ψ₁ ψ₂
  rw [dist_eq_norm] at hdist
  have h1 : (1 - μ') * ‖ψ₁ - ψ₂‖ ≤ ‖ξ₁ - ξ₂‖ := by
    nlinarith [mul_le_mul_of_nonneg_right hle (norm_nonneg (ψ₁ - ψ₂))]
  have hpos : 0 < 1 - μ' := sub_pos.mpr hμ'1
  calc ‖ψ₁ - ψ₂‖ = (1 - μ')⁻¹ * ((1 - μ') * ‖ψ₁ - ψ₂‖) := by field_simp [hpos.ne']
    _ ≤ (1 - μ')⁻¹ * ‖ξ₁ - ξ₂‖ := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hpos.le)

/-- Uniqueness across shifted weights $\beta_1 \le \beta_2$. -/
theorem lpFixedPoint_eq_of_le_beta {β₁ β₂ : ℝ} (hN : 1 ≤ N) (hF : IsNonlinearDrift A σ F L)
    (hz : LocallyIntegrable z volume)
    (hβ₁ : β₁ ∈ Set.Ioo (A.eig (N - 1)) (A.eig N))
    (hβ₂ : β₂ ∈ Set.Ioo (A.eig (N - 1)) (A.eig N))
    (hcontr₁ : lpContractionConst A σ L N β₁ < 1)
    (hcontr₂ : lpContractionConst A σ L N β₂ < 1)
    (hβle : β₁ ≤ β₂) (ξ : FractionalPowerSpace A σ) {t : ℝ} (ht : t ≤ 0) :
    lpFixedPoint A hN hF hz hβ₁ hcontr₁ ξ t = lpFixedPoint A hN hF hz hβ₂ hcontr₂ ξ t := by
  set ψ₁ := lpFixedPointWeighted A hN hF hz hβ₁ hcontr₁ ξ
  let ψ₁₂ : BackCurveSpace A σ :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun t : Set.Iic (0 : ℝ) ↦ Real.exp ((β₂ - β₁) * t.1) • ψ₁ t)
      (((continuous_const.mul continuous_subtype_val).rexp).smul ψ₁.continuous)
      ‖ψ₁‖
      (fun ⟨s, hs⟩ ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact (mul_le_mul (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hβle) hs))
          (ψ₁.norm_coe_le_norm _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hratio : ∀ s : ℝ, lpWeight β₂ z s * (lpWeight β₁ z s)⁻¹ = Real.exp ((β₂ - β₁) * s) :=
    fun s ↦ by rw [lpWeight_def, lpWeight_def, ← Real.exp_neg, ← Real.exp_add]; congr 1; ring
  have hu_eq : ∀ {r : ℝ} (hr : r ≤ 0),
      (lpWeight β₂ z r)⁻¹ • ψ₁₂ ⟨r, hr⟩ = lpFixedPoint A hN hF hz hβ₁ hcontr₁ ξ r := by
    intro r hr; change (lpWeight β₂ z r)⁻¹ • (Real.exp ((β₂ - β₁) * r) • ψ₁ ⟨r, hr⟩) = _
    rw [lpFixedPoint_def, fromWeightedBack_of_nonpos β₁ z ψ₁ hr, smul_smul, ← hratio r,
      ← mul_assoc, inv_mul_cancel₀ (lpWeight_ne_zero β₂ z r), one_mul]
  have hfixed : lpOperator A hN hF hz hβ₂ ξ ψ₁₂ = ψ₁₂ := by
    ext ⟨s, hs⟩ : 1; have hs0 : s ≤ 0 := hs
    have hmul_eq : lpWeight β₂ z s • lpFixedPoint A hN hF hz hβ₁ hcontr₁ ξ s = ψ₁₂ ⟨s, hs⟩ := by
      rw [← hu_eq hs0, smul_smul, mul_inv_cancel₀ (lpWeight_ne_zero β₂ z s), one_smul]
    rw [← hmul_eq, lpFixedPoint_eq A hN hF hz hβ₁ hcontr₁ ξ hs0, smul_add, smul_add,
      lpOperator_apply]; dsimp only
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · rw [smul_smul, lpWeight_def, ← Real.exp_add]; congr 2; ring
    · rw [lowModeBackIntegral_def, ← intervalIntegral.integral_smul]
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      have hr0 : r ≤ 0 := by rcases Set.mem_uIcc.mp hr with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
      rw [backWeightedDrift_of_nonpos β₂ z F ψ₁₂ hr0, weightedDrift_def, hu_eq hr0, map_smul,
        smul_smul, smul_smul, lpWeight_mul_exp β₂ hz r s]
    · rw [highModeIntegral_def, ← integral_smul]
      refine setIntegral_congr_fun measurableSet_Iic fun r hr ↦ ?_
      have hr0 : r ≤ 0 := le_trans hr hs0
      rw [backWeightedDrift_of_nonpos β₂ z F ψ₁₂ hr0, weightedDrift_def, hu_eq hr0, map_smul,
        smul_smul, smul_smul, lpWeight_mul_exp β₂ hz r s]
  have hpt := DFunLike.congr_fun
    (lpFixedPointWeighted_unique A hN hF hz hβ₂ hcontr₂ ξ hfixed) ⟨t, ht⟩
  rw [← hu_eq ht, hpt, lpFixedPoint_def, fromWeightedBack_of_nonpos β₂ z _ ht]

end FixedParams

end BackwardLyapunovPerron

/-! ### 6. Lipschitz Graph Map $\psi(z, \xi)$ (Step 2) -/

section GraphMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (A : DiscretePositiveOperator H) {σ L : ℝ} {N : ℕ}
  {F : FractionalPowerSpace A σ → H} {β : ℝ} {z : ℝ → ℝ}

/-- Inertial manifold graph map $\psi(z, \xi) = Q_N \bar{u}(0, z, \xi)$ (Step 2). -/
noncomputable def lpGraphMap (hN : 1 ≤ N) (hF : IsNonlinearDrift A σ F L)
    (hz : LocallyIntegrable z volume) (hβ : β ∈ Set.Ioo (A.eig (N - 1)) (A.eig N))
    (hcontr : lpContractionConst A σ L N β < 1)
    (ξ : lowModeSubspace A σ N) : highModeSubspace A σ N :=
  projQSub A σ N (lpFixedPoint A hN hF hz hβ hcontr ξ.1 0)

lemma lpGraphMap_def (hN : 1 ≤ N) (hF : IsNonlinearDrift A σ F L)
    (hz : LocallyIntegrable z volume) (hβ : β ∈ Set.Ioo (A.eig (N - 1)) (A.eig N))
    (hcontr : lpContractionConst A σ L N β < 1) (ξ : lowModeSubspace A σ N) :
    lpGraphMap A hN hF hz hβ hcontr ξ =
      projQSub A σ N (lpFixedPoint A hN hF hz hβ hcontr ξ.1 0) := by rfl

theorem lpFixedPoint_zero_eq (hN : 1 ≤ N) (hF : IsNonlinearDrift A σ F L)
    (hz : LocallyIntegrable z volume) (hβ : β ∈ Set.Ioo (A.eig (N - 1)) (A.eig N))
    (hcontr : lpContractionConst A σ L N β < 1) (ξ : lowModeSubspace A σ N) :
    lpFixedPoint A hN hF hz hβ hcontr ξ.1 0 =
      (ξ : FractionalPowerSpace A σ) +
        (lpGraphMap A hN hF hz hβ hcontr ξ : FractionalPowerSpace A σ) := by
  have hP := projP_lpFixedPoint_zero A hN hF hz hβ hcontr ξ.1
  rw [mem_lowModeSubspace_iff.mp ξ.2] at hP
  have h := projP_add_projQ A σ N (lpFixedPoint A hN hF hz hβ hcontr ξ.1 0)
  rw [hP] at h; simpa [lpGraphMap_def] using h.symm

private lemma lpGraphMap_eq_highModeIntegral (hN : 1 ≤ N) (hF : IsNonlinearDrift A σ F L)
    (hz : LocallyIntegrable z volume) (hβ : β ∈ Set.Ioo (A.eig (N - 1)) (A.eig N))
    (hcontr : lpContractionConst A σ L N β < 1) (ξ : lowModeSubspace A σ N) :
    (lpGraphMap A hN hF hz hβ hcontr ξ : FractionalPowerSpace A σ) =
      highModeIntegral A σ N β
        (backWeightedDrift β z F (lpFixedPointWeighted A hN hF hz hβ hcontr ξ.1)) 0 := by
  set ψ := lpFixedPointWeighted A hN hF hz hβ hcontr ξ.1
  have hfp := DFunLike.congr_fun
    (lpFixedPointWeighted_isFixedPt A hN hF hz hβ hcontr ξ.1) ⟨0, le_rfl⟩
  rw [lpGraphMap_def, coe_projQSub, lpFixedPoint_def, fromWeightedBack_zero, ← hfp,
    lpOperator_apply, lowModeBackIntegral_def, intervalIntegral.integral_same, add_zero, map_add,
    map_smul, expNegALow_zero, projQ_projP, smul_zero, zero_add, highModeIntegral_def,
    ← (projQ A σ N).integral_comp_comm
      (integrableOn_highIntegrand_Iic A N hF.σ_nonneg hF.σ_lt_one hβ.2 0
        (aestronglyMeasurable_backWeightedDrift hF β hz ψ)
        (norm_backWeightedDrift_le hF β z ψ))]
  exact setIntegral_congr_fun measurableSet_Iic fun s _ ↦ by rw [map_smul, projQ_expNegAHighFromH]

/-- Integral representation of $\psi(z, \xi)$ (Step 2, lines 553 & 822). -/
theorem lpGraphMap_eq_integral (hN : 1 ≤ N) (hF : IsNonlinearDrift A σ F L)
    (hz : LocallyIntegrable z volume) (hβ : β ∈ Set.Ioo (A.eig (N - 1)) (A.eig N))
    (hcontr : lpContractionConst A σ L N β < 1) (ξ : lowModeSubspace A σ N) :
    (lpGraphMap A hN hF hz hβ hcontr ξ : FractionalPowerSpace A σ) =
      ∫ s in Set.Iic (0 : ℝ), Real.exp (∫ r in s..(0 : ℝ), z r) •
        expNegAHighFromH A σ N (-s)
          (conjDrift z F s (lpFixedPoint A hN hF hz hβ hcontr ξ.1 s)) := by
  rw [lpGraphMap_eq_highModeIntegral, highModeIntegral_def]
  refine setIntegral_congr_fun measurableSet_Iic fun s hs ↦ ?_
  rw [zero_sub, backWeightedDrift_of_nonpos β z F _ hs, weightedDrift_def, map_smul, smul_smul,
    lpFixedPoint_def, fromWeightedBack_of_nonpos β z _ hs]
  have hmul := lpWeight_mul_exp β hz s 0
  rw [lpWeight_zero, one_mul, zero_sub] at hmul; rw [← hmul]

theorem norm_lpGraphMap_sub_le (hN : 1 ≤ N) (hF : IsNonlinearDrift A σ F L)
    (hz : LocallyIntegrable z volume) (hβ : β ∈ Set.Ioo (A.eig (N - 1)) (A.eig N))
    (hcontr : lpContractionConst A σ L N β < 1) (ξ₁ ξ₂ : lowModeSubspace A σ N) :
    ‖lpGraphMap A hN hF hz hβ hcontr ξ₁ - lpGraphMap A hN hF hz hβ hcontr ξ₂‖ ≤
      lpHighConst A σ L N β * (1 - lpContractionConst A σ L N β)⁻¹ * ‖ξ₁ - ξ₂‖ := by
  set ψ₁ := lpFixedPointWeighted A hN hF hz hβ hcontr ξ₁.1
  set ψ₂ := lpFixedPointWeighted A hN hF hz hβ hcontr ξ₂.1
  let dg : ℝ → H := backWeightedDrift β z F ψ₁ - backWeightedDrift β z F ψ₂
  have hsub : (lpGraphMap A hN hF hz hβ hcontr ξ₁ : FractionalPowerSpace A σ) -
      (lpGraphMap A hN hF hz hβ hcontr ξ₂ : FractionalPowerSpace A σ) =
      highModeIntegral A σ N β dg 0 := by
    rw [lpGraphMap_eq_highModeIntegral, lpGraphMap_eq_highModeIntegral, highModeIntegral_def,
      highModeIntegral_def, highModeIntegral_def, ← integral_sub
        (integrableOn_highIntegrand_Iic A N hF.σ_nonneg hF.σ_lt_one hβ.2 0
          (aestronglyMeasurable_backWeightedDrift hF β hz ψ₁)
          (norm_backWeightedDrift_le hF β z ψ₁))
        (integrableOn_highIntegrand_Iic A N hF.σ_nonneg hF.σ_lt_one hβ.2 0
          (aestronglyMeasurable_backWeightedDrift hF β hz ψ₂)
          (norm_backWeightedDrift_le hF β z ψ₂))]
    exact setIntegral_congr_fun measurableSet_Iic fun s _ ↦ by simp [dg, smul_sub]
  have hstep : ‖highModeIntegral A σ N β dg 0‖ ≤ lpHighConst A σ L N β * ‖ψ₁ - ψ₂‖ := by
    have h := norm_highModeIntegral_le A N hF.σ_nonneg hF.σ_lt_one hβ.2
      ((aestronglyMeasurable_backWeightedDrift hF β hz ψ₁).sub
        (aestronglyMeasurable_backWeightedDrift hF β hz ψ₂))
      (norm_backWeightedDrift_sub_le hF β z ψ₁ ψ₂) 0
    rw [lpHighConst_def]; exact h.trans_eq (by ring)
  have hlip := norm_lpFixedPointWeighted_sub_le A hN hF hz hβ hcontr le_rfl hcontr ξ₁.1 ξ₂.1
  change ‖((lpGraphMap A hN hF hz hβ hcontr ξ₁ - lpGraphMap A hN hF hz hβ hcontr ξ₂ :
    highModeSubspace A σ N) : FractionalPowerSpace A σ)‖ ≤ _
  rw [Submodule.coe_sub, hsub]
  exact hstep.trans ((mul_le_mul_of_nonneg_left hlip
    (lpHighConst_nonneg A hF.σ_nonneg hF.σ_lt_one hF.L_pos N hβ.2)).trans_eq
    (by rw [← mul_assoc]; rfl))

/-- Step 2 Lipschitz bound (`\label{3-4.4}`) at $\beta = \mathrm{spectralBeta}$. -/
theorem norm_lpGraphMap_sub_le_spectralBeta {μ : ℝ} (hF : IsNonlinearDrift A σ F L)
    (hz : LocallyIntegrable z volume) (hgap : HasSpectralGap A σ L μ N)
    (ξ₁ ξ₂ : lowModeSubspace A σ N) :
    ‖lpGraphMap A hgap.N_pos hF hz (spectralBeta_mem_Ioo hF.σ_nonneg hF.σ_lt_one hF.L_pos hgap)
        (lt_of_le_of_lt (lpContractionConst_le_mu hF.σ_nonneg hF.σ_lt_one hF.L_pos hgap)
          hgap.μ_mem.2) ξ₁ -
      lpGraphMap A hgap.N_pos hF hz (spectralBeta_mem_Ioo hF.σ_nonneg hF.σ_lt_one hF.L_pos hgap)
        (lt_of_le_of_lt (lpContractionConst_le_mu hF.σ_nonneg hF.σ_lt_one hF.L_pos hgap)
          hgap.μ_mem.2) ξ₂‖ ≤ (μ / (2 * (1 - μ))) * ‖ξ₁ - ξ₂‖ := by
  have hmem := spectralBeta_mem_Ioo hF.σ_nonneg hF.σ_lt_one hF.L_pos hgap
  have hle := lpContractionConst_le_mu hF.σ_nonneg hF.σ_lt_one hF.L_pos hgap
  have hcontr := lt_of_le_of_lt hle hgap.μ_mem.2
  have hcoef : lpHighConst A σ L N (spectralBeta A σ L μ N) *
      (1 - lpContractionConst A σ L N (spectralBeta A σ L μ N))⁻¹ ≤ μ / (2 * (1 - μ)) :=
    (mul_le_mul (lpHighConst_spectralBeta_le hF.σ_nonneg hF.σ_lt_one hF.L_pos hgap)
      (inv_anti₀ (sub_pos.mpr hgap.μ_mem.2) (by linarith))
      (inv_nonneg.mpr (sub_pos.mpr hcontr).le) (by linarith [hgap.μ_mem.1])).trans_eq
      (by field_simp [(sub_pos.mpr hgap.μ_mem.2).ne'])
  exact (norm_lpGraphMap_sub_le A hgap.N_pos hF hz hmem hcontr ξ₁ ξ₂).trans
    (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _))

theorem lipschitzWith_lpGraphMap (hN : 1 ≤ N) (hF : IsNonlinearDrift A σ F L)
    (hz : LocallyIntegrable z volume) (hβ : β ∈ Set.Ioo (A.eig (N - 1)) (A.eig N))
    (hcontr : lpContractionConst A σ L N β < 1) :
    LipschitzWith ⟨lpHighConst A σ L N β * (1 - lpContractionConst A σ L N β)⁻¹,
        mul_nonneg (lpHighConst_nonneg A hF.σ_nonneg hF.σ_lt_one hF.L_pos N hβ.2)
          (inv_nonneg.mpr (sub_pos.mpr hcontr).le)⟩
      (lpGraphMap A hN hF hz hβ hcontr) :=
  LipschitzWith.of_dist_le_mul fun ξ₁ ξ₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm]; exact norm_lpGraphMap_sub_le A hN hF hz hβ hcontr ξ₁ ξ₂

end GraphMap
end Papers.arxiv_2511_18461
