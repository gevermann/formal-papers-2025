module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mitchell Scott, Tianshi Xu, Ziyuan Tang,
   Alexandra Pichette-Emmons, Qiang Ye, Yousef Saad, Yuanzhe Xi, "Design Criteria for SGD
   Preconditioners: Local Conditioning, Noise Floors, and Basin Stability", arXiv:2511.19716,
   https://arxiv.org/abs/2511.19716. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2511_19716.GlobalDescent

import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Probability.Independence.InfinitePi

/-!
# Global Preconditioned SGD Convergence, Euclidean Specializations, and Stochastic Witness

This module formalizes the global convergence theorems for preconditioned stochastic gradient
descent (PSGD) on `EuclideanSpace ℝ ι` under `M`-strong convexity, `M`-Lipschitz gradient
smoothness, mutually independent sampling, and `M⁻¹`-weighted stochastic gradient moment bounds,
together with the Euclidean (`M = 1`) specializations, the unbiased constant-variance corollaries,
and a concrete anisotropic `Fin 2` stochastic non-vacuity witness on an infinite product space:

1. **Global fixed-stepsize PSGD convergence**: linear contraction of the expected optimality gap to
   the preconditioned noise floor `α_bar * L * K / (2 * c * μ)`, factorization into the effective
   condition-number ratio `(L / c)` times the preconditioned noise level `K`, asymptotic convergence
   of the geometric upper bound, and eventual `ε`-neighborhood entry.
2. **Unbiased constant-variance corollaries and submaximal-rate counterexample**: specialization to
   unbiased stochastic gradients with uniform `M⁻¹`-weighted variance bound `K` for arbitrary
   `0 < α_bar ≤ 1 / L` and at the maximal stepsize `α_bar = 1 / L`, paired with a `Fin 1`
   counterexample refuting contraction at rate `1 - c / L` for submaximal `0 < α_bar < 1 / L`.
3. **Global diminishing-stepsize PSGD convergence and Euclidean (`M = 1`) specializations**:
   `O(1 / k)` expected optimality-gap decay under harmonic stepsizes `α_k = β / (γ + k)`, plus
   recovery of the classical Euclidean (`M = 1`) fixed- and diminishing-stepsize SGD bounds.
4. **Joint anisotropic stochastic non-vacuity witness**: a concrete `Fin 2` model with
   `M = diag(1, 4)`, quadratic objective `F(w) = (1 / 2) ‖w‖_M²`, non-stationary initial iterate
   `w₁ = e₀`, and genuine i.i.d. Rademacher gradient noise (`K = 1 > 0`) on `ℕ → Bool` under
   `Measure.infinitePi` of fair Bernoulli laws satisfying all hypotheses of both main theorems.

All declarations are proved in Lean with standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2511.19716».psgd_global_fixed_lr_gap_le`,
  `Papers.«arxiv-2511.19716».psgd_global_fixed_lr_floor_eq_cond_mul`,
  `Papers.«arxiv-2511.19716».psgd_global_fixed_lr_tendsto_floor`,
  `Papers.«arxiv-2511.19716».psgd_global_fixed_lr_eventually_le_floor_add`.
- `Papers.«arxiv-2511.19716».psgd_global_unbiased_const_var_gap_le`,
  `Papers.«arxiv-2511.19716».psgd_global_unbiased_max_lr_gap_le`,
  `Papers.«arxiv-2511.19716».not_psgd_global_unbiased_submaximal_lr_max_rate_counterexample`.
- `Papers.«arxiv-2511.19716».psgd_global_diminishing_lr_gap_le`.
- `Papers.«arxiv-2511.19716».sgd_euclidean_fixed_lr_gap_le`,
  `Papers.«arxiv-2511.19716».sgd_euclidean_fixed_lr_tendsto_floor`,
  `Papers.«arxiv-2511.19716».sgd_euclidean_diminishing_lr_gap_le`.
- `Papers.«arxiv-2511.19716».psgd_global_anisotropic_infinitePi_witness_fin_two`.

## Source correspondence

Read against `main.tex` (`arXiv:2511.19716`):
- `\label{1stmainthm}`, `\label{eqn:1stOptGap}` (lines 297–313, 1344–1371):
  `psgd_global_fixed_lr_gap_le`, `psgd_global_fixed_lr_tendsto_floor`,
  `psgd_global_fixed_lr_eventually_le_floor_add`.
- Condition-number times noise-level floor factorization (lines 141–144, 317–320):
  `psgd_global_fixed_lr_floor_eq_cond_mul`.
- Unlabelled Corollary after proof of `\label{1stmainthm}` (lines 1373–1375):
  `psgd_global_unbiased_const_var_gap_le`, `psgd_global_unbiased_max_lr_gap_le`,
  `not_psgd_global_unbiased_submaximal_lr_max_rate_counterexample`.
- `\label{2ndmainthm}`, `\label{eq:13}` (lines 342–349, 1377–1413):
  `psgd_global_diminishing_lr_gap_le`.
- `\label{eq:linear-noise-floor}`, `\label{thm:1}`, `\label{thm:2}` (lines 131–138, 1174–1201):
  `sgd_euclidean_fixed_lr_gap_le`, `sgd_euclidean_fixed_lr_tendsto_floor`,
  `sgd_euclidean_diminishing_lr_gap_le`.

## Formalization notes

- Unlabelled Corollary (lines 1373–1375): under unbiasedness (`μ = μ_G = 1`) and constant variance
  (`K_V = 0`, hence `K_G = 1`), the compiled text writes `K_G / (\hat{L} K_G)` for the stepsize
  cap `1 / \hat{L}`, retains `\mu` in the floor `\overline{\alpha} \hat{L} K / (2 \hat{c} \mu)`
  while substituting `\mu = 1` into the rate `\hat{c} / \hat{L}`, and states contraction at rate
  `\hat{c} / \hat{L}` for an arbitrary fixed learning rate bounded by `1 / \hat{L}`. Counterexample
  `not_psgd_global_unbiased_submaximal_lr_max_rate_counterexample` refutes contraction with factor
  `1 - \hat{c} / \hat{L}` for submaximal `0 < \overline{\alpha} < 1 / \hat{L}` on
  `EuclideanSpace ℝ (Fin 1)`, while `psgd_global_unbiased_const_var_gap_le` establishes contraction
  with factor `1 - \overline{\alpha} \hat{c}` to `\overline{\alpha} \hat{L} K / (2 \hat{c})` for
  all `0 < \overline{\alpha} \le 1 / \hat{L}` and `psgd_global_unbiased_max_lr_gap_le` establishes
  the maximal-stepsize factor `1 - \hat{c} / \hat{L}` and floor `K / (2 \hat{c})` at
  `\overline{\alpha} = 1 / \hat{L}`.
-/

public section

namespace Papers.arxiv_2511_19716

open Filter InnerProductSpace MeasureTheory ProbabilityTheory
open scoped MatrixOrder RealInnerProductSpace Topology

/-! ### Section 1: Global Fixed-Stepsize Preconditioned SGD Convergence -/

section FixedLearningRate

/-- Algebraic factorization of the fixed-stepsize PSGD noise floor into the stepsize-alignment
prefactor `α_bar / (2 * μ)`, the curvature condition-number ratio `L / c`, and the preconditioned
noise baseline `K`: for `0 < c` and `0 < μ`,
`α_bar * L * K / (2 * c * μ) = (α_bar / (2 * μ)) * (L / c) * K`. -/
theorem psgd_global_fixed_lr_floor_eq_cond_mul {α_bar c L μ K : ℝ}
    (hc : 0 < c) (hμ : 0 < μ) :
    α_bar * L * K / (2 * c * μ) = (α_bar / (2 * μ)) * (L / c) * K := by
  have hc_ne : c ≠ 0 := hc.ne'
  have h2μ_ne : 2 * μ ≠ 0 := mul_ne_zero two_ne_zero hμ.ne'
  have h2cμ_ne : 2 * c * μ ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hc_ne) hμ.ne'
  rw [div_eq_iff h2cμ_ne]
  calc α_bar * L * K
      = (α_bar / (2 * μ) * (2 * μ)) * (L / c * c) * K := by
          rw [div_mul_cancel₀ _ h2μ_ne, div_mul_cancel₀ _ hc_ne]
    _ = (α_bar / (2 * μ)) * (L / c) * K * (2 * c * μ) := by ring

variable {ι Ω Ξ : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] [MeasurableSpace Ξ]

/-- Global fixed-stepsize PSGD expected optimality-gap contraction: for
`0 < α_bar ≤ μ / (L * (KV + μG ^ 2))` and `k ≥ 1`,
`∫ ω, (F (w k ω) - hc.minVal hM) ∂P ≤ α_bar * L * K / (2 * c * μ) +`
`(1 - α_bar * c * μ) ^ (k - 1) * (F w₁ - hc.minVal hM - α_bar * L * K / (2 * c * μ))`. -/
theorem psgd_global_fixed_lr_gap_le [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Matrix ι ι ℝ} {c L μ μG K KV α_bar : ℝ} {F : EuclideanSpace ℝ ι → ℝ}
    {w₁ : EuclideanSpace ℝ ι} {g : EuclideanSpace ℝ ι → Ξ → EuclideanSpace ℝ ι} {ξ : ℕ → Ω → Ξ}
    (hM : M.PosDef) (hc : IsMStronglyConvex M c F) (hL : HasMLipschitzGrad M L F)
    (hξ_meas : ∀ j, Measurable (ξ j)) (hξ_indep : iIndepFun ξ P)
    (hmom : HasMMomentBounds P M F g ξ (psgdIterates M (fun _ ↦ α_bar) w₁ g ξ) μ μG K KV)
    (hα_pos : 0 < α_bar) (hα_le : α_bar ≤ μ / (L * (KV + μG ^ 2)))
    {k : ℕ} (hk : 1 ≤ k) :
    let w := psgdIterates M (fun _ ↦ α_bar) w₁ g ξ
    ∫ ω, (F (w k ω) - hc.minVal hM) ∂P ≤
      α_bar * L * K / (2 * c * μ) +
        (1 - α_bar * c * μ) ^ (k - 1) *
          (F w₁ - hc.minVal hM - α_bar * L * K / (2 * c * μ)) := by
  dsimp only
  set w := psgdIterates M (fun _ ↦ α_bar) w₁ g ξ
  rcases hasMMomentBounds_iff.mp hmom with ⟨hμ, hμG, _, hKV, _, _, _⟩
  have hL_pos : 0 < L := hL.pos
  have hc_pos : 0 < c := hc.pos
  have hcL : c ≤ L := hc.le_of_hasMLipschitzGrad hM hL
  have hKG_ge : μ ^ 2 ≤ KV + μG ^ 2 := by
    have hsq : μ ^ 2 ≤ μG ^ 2 := pow_le_pow_left₀ hμ.le hμG 2
    linarith
  have hKG_pos : 0 < KV + μG ^ 2 := (sq_pos_of_pos hμ).trans_le hKG_ge
  have hρ_pos : 0 < α_bar * c * μ := by positivity
  have hρ_le : α_bar * c * μ ≤ 1 := by
    calc α_bar * c * μ ≤ (μ / (L * (KV + μG ^ 2))) * c * μ := by gcongr
      _ = (c * μ ^ 2) / (L * (KV + μG ^ 2)) := by ring
      _ ≤ (L * (KV + μG ^ 2)) / (L * (KV + μG ^ 2)) :=
          div_le_div_of_nonneg_right (mul_le_mul hcL hKG_ge (sq_nonneg μ) hL_pos.le)
            (mul_pos hL_pos hKG_pos).le
      _ = 1 := div_self (mul_pos hL_pos hKG_pos).ne'
  have hx : ∀ j : ℕ, 1 ≤ j →
      ∫ ω, (F (w (j + 1) ω) - hc.minVal hM) ∂P ≤
        (1 - α_bar * c * μ) * ∫ ω, (F (w j ω) - hc.minVal hM) ∂P +
          (1 / 2) * α_bar ^ 2 * L * K :=
    fun j hj ↦ psgd_expected_gap_step_le hM hc hL hξ_meas hξ_indep hmom hj hα_pos.le hα_le
  have hrec := linear_recurrence_nat_le (x := fun j ↦ ∫ ω, (F (w j ω) - hc.minVal hM) ∂P)
    hρ_pos hρ_le hx hk
  have hw1 : ∫ ω, (F (w 1 ω) - hc.minVal hM) ∂P = F w₁ - hc.minVal hM := by
    simp [w, integral_const]
  have hfloor :
      ((1 / 2) * α_bar ^ 2 * L * K) / (α_bar * c * μ) = α_bar * L * K / (2 * c * μ) := by
    field_simp
  rwa [hw1, hfloor] at hrec

/-- Asymptotic convergence of the fixed-stepsize PSGD upper-bound sequence to the noise floor
`α_bar * L * K / (2 * c * μ)` as `k → ∞`. -/
theorem psgd_global_fixed_lr_tendsto_floor [Nonempty ι] {M : Matrix ι ι ℝ}
    {c L μ μG K KV α_bar : ℝ} {F : EuclideanSpace ℝ ι → ℝ} (w₁ : EuclideanSpace ℝ ι)
    (hM : M.PosDef) (hc : IsMStronglyConvex M c F) (hL : HasMLipschitzGrad M L F)
    (hμ : 0 < μ) (hμG : μ ≤ μG) (hKV : 0 ≤ KV)
    (hα_pos : 0 < α_bar) (hα_le : α_bar ≤ μ / (L * (KV + μG ^ 2))) :
    Tendsto (fun k : ℕ ↦ α_bar * L * K / (2 * c * μ) +
      (1 - α_bar * c * μ) ^ (k - 1) *
        (F w₁ - hc.minVal hM - α_bar * L * K / (2 * c * μ)))
      atTop (𝓝 (α_bar * L * K / (2 * c * μ))) := by
  have hL_pos := hL.pos
  have hc_pos := hc.pos
  have hcL := hc.le_of_hasMLipschitzGrad hM hL
  have hKG_ge : μ ^ 2 ≤ KV + μG ^ 2 := by nlinarith [pow_le_pow_left₀ hμ.le hμG 2]
  have hKG_pos : 0 < KV + μG ^ 2 := (sq_pos_of_pos hμ).trans_le hKG_ge
  have hρ_pos : 0 < α_bar * c * μ := by positivity
  have hρ_le : α_bar * c * μ ≤ 1 := by
    calc α_bar * c * μ ≤ (μ / (L * (KV + μG ^ 2))) * c * μ := by gcongr
      _ = (c * μ ^ 2) / (L * (KV + μG ^ 2)) := by ring
      _ ≤ (L * (KV + μG ^ 2)) / (L * (KV + μG ^ 2)) :=
          div_le_div_of_nonneg_right (mul_le_mul hcL hKG_ge (sq_nonneg μ) hL_pos.le)
            (mul_pos hL_pos hKG_pos).le
      _ = 1 := div_self (mul_pos hL_pos hKG_pos).ne'
  exact tendsto_linear_recurrence_bound hρ_pos hρ_le (α_bar * L * K / (2 * c * μ))
    (F w₁ - hc.minVal hM)

/-- Eventual `ε`-neighborhood bound of the fixed-stepsize PSGD expected optimality gap above the
noise floor `α_bar * L * K / (2 * c * μ)`. -/
theorem psgd_global_fixed_lr_eventually_le_floor_add [Nonempty ι] {P : Measure Ω}
    [IsProbabilityMeasure P] {M : Matrix ι ι ℝ} {c L μ μG K KV α_bar : ℝ}
    {F : EuclideanSpace ℝ ι → ℝ} {w₁ : EuclideanSpace ℝ ι}
    {g : EuclideanSpace ℝ ι → Ξ → EuclideanSpace ℝ ι} {ξ : ℕ → Ω → Ξ}
    (hM : M.PosDef) (hc : IsMStronglyConvex M c F) (hL : HasMLipschitzGrad M L F)
    (hξ_meas : ∀ j, Measurable (ξ j)) (hξ_indep : iIndepFun ξ P)
    (hmom : HasMMomentBounds P M F g ξ (psgdIterates M (fun _ ↦ α_bar) w₁ g ξ) μ μG K KV)
    (hα_pos : 0 < α_bar) (hα_le : α_bar ≤ μ / (L * (KV + μG ^ 2)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop,
      ∫ ω, (F (psgdIterates M (fun _ ↦ α_bar) w₁ g ξ k ω) - hc.minVal hM) ∂P ≤
        α_bar * L * K / (2 * c * μ) + ε := by
  rcases hasMMomentBounds_iff.mp hmom with ⟨hμ, hμG, _, hKV, _, _, _⟩
  have htend := psgd_global_fixed_lr_tendsto_floor (K := K) w₁ hM hc hL hμ hμG hKV hα_pos hα_le
  have hev_ub : ∀ᶠ k in atTop,
      α_bar * L * K / (2 * c * μ) + (1 - α_bar * c * μ) ^ (k - 1) *
        (F w₁ - hc.minVal hM - α_bar * L * K / (2 * c * μ)) ≤
      α_bar * L * K / (2 * c * μ) + ε :=
    (tendsto_order.1 htend).2 (α_bar * L * K / (2 * c * μ) + ε) (by linarith) |>.mono
      fun _ hk ↦ hk.le
  filter_upwards [eventually_ge_atTop 1, hev_ub] with k hk1 hle
  exact (psgd_global_fixed_lr_gap_le hM hc hL hξ_meas hξ_indep hmom hα_pos hα_le hk1).trans hle

/-- Unbiased constant-variance corollary of the fixed-stepsize PSGD theorem: when the stochastic
gradients along the iterate sequence are unbiased estimates of `gradient F` with `M⁻¹`-weighted
variance bounded by `K`, any fixed stepsize `0 < α_bar ≤ 1 / L` gives geometric contraction with
factor `1 - α_bar * c` to the noise floor `α_bar * L * K / (2 * c)`. -/
theorem psgd_global_unbiased_const_var_gap_le [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Matrix ι ι ℝ} {c L K α_bar : ℝ} {F : EuclideanSpace ℝ ι → ℝ} {w₁ : EuclideanSpace ℝ ι}
    {g : EuclideanSpace ℝ ι → Ξ → EuclideanSpace ℝ ι} {ξ : ℕ → Ω → Ξ}
    (hM : M.PosDef) (hc : IsMStronglyConvex M c F) (hL : HasMLipschitzGrad M L F)
    (hg_meas : Measurable (Function.uncurry g)) (hξ_meas : ∀ j, Measurable (ξ j))
    (hξ_indep : iIndepFun ξ P)
    (hmem : ∀ k : ℕ, 1 ≤ k → ∀ ω : Ω,
      MemLp (fun ω' ↦ g (psgdIterates M (fun _ ↦ α_bar) w₁ g ξ k ω) (ξ k ω')) 2 P)
    (hunbiased : ∀ k : ℕ, 1 ≤ k → ∀ ω : Ω,
      ∫ ω', g (psgdIterates M (fun _ ↦ α_bar) w₁ g ξ k ω) (ξ k ω') ∂P =
        gradient F (psgdIterates M (fun _ ↦ α_bar) w₁ g ξ k ω))
    (hvar : ∀ k : ℕ, 1 ≤ k → ∀ ω : Ω,
      weightedVariance P M⁻¹
        (fun ω' ↦ g (psgdIterates M (fun _ ↦ α_bar) w₁ g ξ k ω) (ξ k ω')) ≤ K)
    (hα_pos : 0 < α_bar) (hα_le : α_bar ≤ 1 / L) {k : ℕ} (hk : 1 ≤ k) :
    let w := psgdIterates M (fun _ ↦ α_bar) w₁ g ξ
    ∫ ω, (F (w k ω) - hc.minVal hM) ∂P ≤
      α_bar * L * K / (2 * c) +
        (1 - α_bar * c) ^ (k - 1) * (F w₁ - hc.minVal hM - α_bar * L * K / (2 * c)) := by
  have hΩ : Nonempty Ω := by
    by_contra! hempty
    have huniv : P Set.univ = 1 := measure_univ
    rw [Set.univ_eq_empty_iff.mpr hempty, measure_empty] at huniv
    exact zero_ne_one huniv
  obtain ⟨ω₀⟩ := hΩ
  have hK : 0 ≤ K :=
    (weightedVariance_nonneg hM.inv.posSemidef (hmem 1 le_rfl ω₀)).trans (hvar 1 le_rfl ω₀)
  have hmom : HasMMomentBounds P M F g ξ (psgdIterates M (fun _ ↦ α_bar) w₁ g ξ) 1 1 K 0 :=
    hasMMomentBounds_iff.mpr ⟨zero_lt_one, le_rfl, hK, le_rfl, hg_meas, hmem, fun j hj ω ↦ by
      refine ⟨?_, ?_, ?_⟩
      · rw [hunbiased j hj ω, weightedInner_self_eq_weightedNorm_sq hM.inv.posSemidef, one_mul]
      · rw [hunbiased j hj ω, one_mul]
      · simpa only [zero_mul, add_zero] using hvar j hj ω⟩
  have hα_le' : α_bar ≤ 1 / (L * (0 + 1 ^ 2)) := by simpa using hα_le
  simpa using psgd_global_fixed_lr_gap_le hM hc hL hξ_meas hξ_indep hmom hα_pos hα_le' hk

/-- Maximal-stepsize unbiased constant-variance specialization at `α_bar = 1 / L`: geometric
contraction with factor `1 - c / L` to the noise floor `K / (2 * c)`. -/
theorem psgd_global_unbiased_max_lr_gap_le [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Matrix ι ι ℝ} {c L K : ℝ} {F : EuclideanSpace ℝ ι → ℝ} {w₁ : EuclideanSpace ℝ ι}
    {g : EuclideanSpace ℝ ι → Ξ → EuclideanSpace ℝ ι} {ξ : ℕ → Ω → Ξ}
    (hM : M.PosDef) (hc : IsMStronglyConvex M c F) (hL : HasMLipschitzGrad M L F)
    (hg_meas : Measurable (Function.uncurry g)) (hξ_meas : ∀ j, Measurable (ξ j))
    (hξ_indep : iIndepFun ξ P)
    (hmem : ∀ k : ℕ, 1 ≤ k → ∀ ω : Ω,
      MemLp (fun ω' ↦ g (psgdIterates M (fun _ ↦ 1 / L) w₁ g ξ k ω) (ξ k ω')) 2 P)
    (hunbiased : ∀ k : ℕ, 1 ≤ k → ∀ ω : Ω,
      ∫ ω', g (psgdIterates M (fun _ ↦ 1 / L) w₁ g ξ k ω) (ξ k ω') ∂P =
        gradient F (psgdIterates M (fun _ ↦ 1 / L) w₁ g ξ k ω))
    (hvar : ∀ k : ℕ, 1 ≤ k → ∀ ω : Ω,
      weightedVariance P M⁻¹
        (fun ω' ↦ g (psgdIterates M (fun _ ↦ 1 / L) w₁ g ξ k ω) (ξ k ω')) ≤ K)
    {k : ℕ} (hk : 1 ≤ k) :
    let w := psgdIterates M (fun _ ↦ 1 / L) w₁ g ξ
    ∫ ω, (F (w k ω) - hc.minVal hM) ∂P ≤
      K / (2 * c) +
        (1 - c / L) ^ (k - 1) * (F w₁ - hc.minVal hM - K / (2 * c)) := by
  have h := psgd_global_unbiased_const_var_gap_le (w₁ := w₁) hM hc hL hg_meas hξ_meas hξ_indep
    hmem hunbiased hvar (one_div_pos.mpr hL.pos) le_rfl hk
  have h1 : (1 / L) * L * K / (2 * c) = K / (2 * c) := by
    have hL_ne : L ≠ 0 := hL.pos.ne'
    field_simp
  have h2 : (1 / L) * c = c / L := by ring
  simpa only [h1, h2] using h

end FixedLearningRate

/-! ### Section 2: Counterexample for Submaximal Learning Rate in the Unbiased Corollary -/

section CorollaryCounterexample

/-- Counterexample showing that for a strictly submaximal fixed learning rate `0 < α_bar < 1 / L`,
unbiased zero-variance PSGD does not contract with the maximal-stepsize factor `1 - c / L`: on
`EuclideanSpace ℝ (Fin 1)` with `M = 1`, `F(w) = (1 / 2) ‖w‖ ^ 2` (`c = L = 1`), deterministic
unbiased `g(w, _) = gradient F w` (`K = 0`), `w₁ = single 0 1`, and `α_bar = 1 / 2 ≤ 1 / L`, at
step `k = 2` the optimality gap is `1 / 8` whereas the `1 - c / L` bound evaluates to `0`. -/
theorem not_psgd_global_unbiased_submaximal_lr_max_rate_counterexample :
    let M : Matrix (Fin 1) (Fin 1) ℝ := 1
    let F : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2
    let g : EuclideanSpace ℝ (Fin 1) → Unit → EuclideanSpace ℝ (Fin 1) := fun w _ ↦ gradient F w
    let ξ : ℕ → Unit → Unit := fun _ _ ↦ ()
    let P : Measure Unit := Measure.dirac ()
    let w₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let α_bar : ℝ := 1 / 2
    ∃ (hc : IsMStronglyConvex M 1 F),
      HasMLipschitzGrad M 1 F ∧
      0 < α_bar ∧ α_bar ≤ 1 / (1 : ℝ) ∧
      (∀ k : ℕ, 1 ≤ k → ∀ ω : Unit,
        ∫ ω', g (psgdIterates M (fun _ ↦ α_bar) w₁ g ξ k ω) (ξ k ω') ∂P =
          gradient F (psgdIterates M (fun _ ↦ α_bar) w₁ g ξ k ω)) ∧
      (∀ k : ℕ, 1 ≤ k → ∀ ω : Unit,
        weightedVariance P M⁻¹
          (fun ω' ↦ g (psgdIterates M (fun _ ↦ α_bar) w₁ g ξ k ω) (ξ k ω')) ≤ 0) ∧
      ¬ (∫ ω, (F (psgdIterates M (fun _ ↦ α_bar) w₁ g ξ 2 ω) - hc.minVal Matrix.PosDef.one) ∂P ≤
          α_bar * 1 * 0 / (2 * 1) +
            (1 - (1 : ℝ) / 1) ^ (2 - 1) *
              (F w₁ - hc.minVal Matrix.PosDef.one - α_bar * 1 * 0 / (2 * 1))) := by
  dsimp only
  set M : Matrix (Fin 1) (Fin 1) ℝ := 1
  set F : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2
  set g : EuclideanSpace ℝ (Fin 1) → Unit → EuclideanSpace ℝ (Fin 1) := fun w _ ↦ gradient F w
  set ξ : ℕ → Unit → Unit := fun _ _ ↦ ()
  set P : Measure Unit := Measure.dirac ()
  set w₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hF_eq : F = fun w ↦ (1 : ℝ) / 2 * ‖w‖ ^ 2 + 0 := funext fun w ↦ by simp only [F]; ring
  have hF_diff : Differentiable ℝ F :=
    ((contDiff_norm_sq ℝ (E := EuclideanSpace ℝ (Fin 1)) (n := (2 : WithTop ℕ∞))).differentiable
      (by norm_num)).const_mul (1 / 2)
  have hF_grad : ∀ w, gradient F w = w := fun w ↦ by
    rw [hF_eq, TauCeti.gradient_mul_norm_sq_add, one_smul]
  have hc : IsMStronglyConvex M 1 F := isMStronglyConvex_one_iff.mpr ⟨zero_lt_one, hF_diff,
    fun x y ↦ by
      rw [hF_grad x, inner_sub_right, real_inner_self_eq_norm_sq]
      simp only [F]
      linarith [norm_sub_sq_real y x, real_inner_comm x y]⟩
  have hL : HasMLipschitzGrad M 1 F := hasMLipschitzGrad_one_iff.mpr ⟨zero_lt_one, hF_diff,
    fun x y ↦ by rw [hF_grad x, hF_grad y, one_mul]⟩
  have hmin0 : hc.minVal Matrix.PosDef.one = 0 := by
    have h0 : (0 : EuclideanSpace ℝ (Fin 1)) = hc.minimizer Matrix.PosDef.one :=
      hc.minimizer_unique Matrix.PosDef.one fun y _ ↦ by simp [F]
    rw [IsMStronglyConvex.minVal_def, ← h0]
    simp [F]
  refine ⟨hc, hL, by norm_num, by norm_num, fun k _ ω ↦ by simp [P, g], fun k _ ω ↦ ?_,
    fun hbad ↦ ?_⟩
  · simp [weightedVariance_def, P, g]
  · have hw2 : psgdIterates M (fun _ ↦ (1 / 2 : ℝ)) w₁ g ξ 2 () = (1 / 2 : ℝ) • w₁ := by
      rw [psgdIterates_succ M _ w₁ g ξ le_rfl (), psgdIterates_one, psgdStep_one]
      simp only [g, hF_grad]
      module
    have hw1_norm : ‖w₁‖ = 1 := by simp [w₁, PiLp.norm_single]
    rw [integral_dirac, hw2, hmin0] at hbad
    simp only [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), hw1_norm] at hbad
    norm_num at hbad

end CorollaryCounterexample

/-! ### Section 3: Diminishing Stepsizes and Euclidean (`M = 1`) Specializations -/

section DiminishingAndEuclidean

variable {ι Ω Ξ : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] [MeasurableSpace Ξ]

/-- Global diminishing-stepsize PSGD expected optimality-gap decay: with
`α j = β / (γ + j)`, `1 / (c * μ) < β`, `0 < γ`, and `β / (γ + 1) ≤ μ / (L * (KV + μG ^ 2))`,
for every `k ≥ 1`,
`∫ ω, (F (w k ω) - hc.minVal hM) ∂P ≤`
`max (β ^ 2 * L * K / (2 * (β * c * μ - 1))) ((γ + 1) * (F w₁ - hc.minVal hM)) / (γ + k)`. -/
theorem psgd_global_diminishing_lr_gap_le [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Matrix ι ι ℝ} {c L μ μG K KV β γ : ℝ} {F : EuclideanSpace ℝ ι → ℝ}
    {w₁ : EuclideanSpace ℝ ι} {g : EuclideanSpace ℝ ι → Ξ → EuclideanSpace ℝ ι} {ξ : ℕ → Ω → Ξ}
    (hM : M.PosDef) (hc : IsMStronglyConvex M c F) (hL : HasMLipschitzGrad M L F)
    (hξ_meas : ∀ j, Measurable (ξ j)) (hξ_indep : iIndepFun ξ P)
    (hmom : HasMMomentBounds P M F g ξ
      (psgdIterates M (fun j ↦ β / (γ + (j : ℝ))) w₁ g ξ) μ μG K KV)
    (hβ : 1 / (c * μ) < β) (hγ : 0 < γ) (hα₁ : β / (γ + 1) ≤ μ / (L * (KV + μG ^ 2)))
    {k : ℕ} (hk : 1 ≤ k) :
    let w := psgdIterates M (fun j ↦ β / (γ + (j : ℝ))) w₁ g ξ
    ∫ ω, (F (w k ω) - hc.minVal hM) ∂P ≤
      max (β ^ 2 * L * K / (2 * (β * c * μ - 1))) ((γ + 1) * (F w₁ - hc.minVal hM)) /
        (γ + (k : ℝ)) := by
  dsimp only
  set α : ℕ → ℝ := fun j ↦ β / (γ + (j : ℝ))
  set w := psgdIterates M α w₁ g ξ
  rcases hasMMomentBounds_iff.mp hmom with ⟨hμ, hμG, hK, hKV, _, _, _⟩
  have hL_pos := hL.pos
  have hc_pos := hc.pos
  have hcL := hc.le_of_hasMLipschitzGrad hM hL
  have hKG_ge : μ ^ 2 ≤ KV + μG ^ 2 := by nlinarith [pow_le_pow_left₀ hμ.le hμG 2]
  have hKG_pos : 0 < KV + μG ^ 2 := (sq_pos_of_pos hμ).trans_le hKG_ge
  have hcμ_pos : 0 < c * μ := mul_pos hc_pos hμ
  have hβ_pos : 0 < β := (one_div_pos.mpr hcμ_pos).trans hβ
  have ha_gt : 1 < β * c * μ := by
    have hmul := mul_lt_mul_of_pos_right hβ hcμ_pos
    rw [one_div_mul_cancel hcμ_pos.ne'] at hmul
    linarith
  have hα_le (j : ℕ) (hj : 1 ≤ j) : α j ≤ μ / (L * (KV + μG ^ 2)) := by
    have h_den : γ + 1 ≤ γ + (j : ℝ) := by gcongr; exact_mod_cast hj
    exact (div_le_div_of_nonneg_left hβ_pos.le (by linarith) h_den).trans hα₁
  have hα_nn (j : ℕ) (_ : 1 ≤ j) : 0 ≤ α j :=
    div_nonneg hβ_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have hnonneg (j : ℕ) (hj : 1 ≤ j) : 0 ≤ 1 - (β * c * μ) / (γ + (j : ℝ)) := by
    have h_le := hα_le j hj
    have hprod : (β * c * μ) / (γ + (j : ℝ)) = α j * c * μ := by ring
    rw [hprod]
    calc (0 : ℝ) ≤ 1 - (L * (KV + μG ^ 2)) / (L * (KV + μG ^ 2)) := by
            rw [div_self (mul_pos hL_pos hKG_pos).ne', sub_self]
      _ ≤ 1 - (c * μ ^ 2) / (L * (KV + μG ^ 2)) :=
            sub_le_sub_left (div_le_div_of_nonneg_right
              (mul_le_mul hcL hKG_ge (sq_nonneg μ) hL_pos.le) (mul_pos hL_pos hKG_pos).le) 1
      _ = 1 - (μ / (L * (KV + μG ^ 2))) * c * μ := by ring
      _ ≤ 1 - α j * c * μ := by gcongr
  have hx (j : ℕ) (hj : 1 ≤ j) :
      ∫ ω, (F (w (j + 1) ω) - hc.minVal hM) ∂P ≤
        (1 - (β * c * μ) / (γ + (j : ℝ))) * ∫ ω, (F (w j ω) - hc.minVal hM) ∂P +
          ((1 / 2) * β ^ 2 * L * K) / (γ + (j : ℝ)) ^ 2 := by
    have hstep := psgd_expected_gap_step_le hM hc hL hξ_meas hξ_indep hmom hj
      (hα_nn j hj) (hα_le j hj)
    have heq1 : α j * c * μ = (β * c * μ) / (γ + (j : ℝ)) := by ring
    have heq2 : (1 / 2) * α j ^ 2 * L * K = ((1 / 2) * β ^ 2 * L * K) / (γ + (j : ℝ)) ^ 2 := by
      dsimp only [α]; field_simp
    rwa [heq1, heq2] at hstep
  have hb_nn : 0 ≤ (1 / 2) * β ^ 2 * L * K := by positivity
  have hrec := harmonic_recurrence_nat_le (x := fun j ↦ ∫ ω, (F (w j ω) - hc.minVal hM) ∂P)
    hγ ha_gt hb_nn hnonneg hx hk
  have hw1 : ∫ ω, (F (w 1 ω) - hc.minVal hM) ∂P = F w₁ - hc.minVal hM := by
    simp [w, integral_const]
  have hnum : ((1 / 2) * β ^ 2 * L * K) / (β * c * μ - 1) =
      β ^ 2 * L * K / (2 * (β * c * μ - 1)) := by
    have hne : β * c * μ - 1 ≠ 0 := sub_ne_zero.mpr ha_gt.ne'
    field_simp
  rwa [hw1, hnum] at hrec

/-- Euclidean (`M = 1`) fixed-stepsize SGD expected optimality-gap contraction. -/
theorem sgd_euclidean_fixed_lr_gap_le [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {c L μ μG K KV α_bar : ℝ} {F : EuclideanSpace ℝ ι → ℝ} {w₁ : EuclideanSpace ℝ ι}
    {g : EuclideanSpace ℝ ι → Ξ → EuclideanSpace ℝ ι} {ξ : ℕ → Ω → Ξ}
    (hc : IsMStronglyConvex (1 : Matrix ι ι ℝ) c F)
    (hL : HasMLipschitzGrad (1 : Matrix ι ι ℝ) L F)
    (hξ_meas : ∀ j, Measurable (ξ j)) (hξ_indep : iIndepFun ξ P)
    (hmom : HasMMomentBounds P (1 : Matrix ι ι ℝ) F g ξ
      (psgdIterates (1 : Matrix ι ι ℝ) (fun _ ↦ α_bar) w₁ g ξ) μ μG K KV)
    (hα_pos : 0 < α_bar) (hα_le : α_bar ≤ μ / (L * (KV + μG ^ 2)))
    {k : ℕ} (hk : 1 ≤ k) :
    let w := psgdIterates (1 : Matrix ι ι ℝ) (fun _ ↦ α_bar) w₁ g ξ
    ∫ ω, (F (w k ω) - hc.minVal Matrix.PosDef.one) ∂P ≤
      α_bar * L * K / (2 * c * μ) +
        (1 - α_bar * c * μ) ^ (k - 1) *
          (F w₁ - hc.minVal Matrix.PosDef.one - α_bar * L * K / (2 * c * μ)) :=
  psgd_global_fixed_lr_gap_le Matrix.PosDef.one hc hL hξ_meas hξ_indep hmom hα_pos hα_le hk

/-- Asymptotic convergence of the Euclidean (`M = 1`) fixed-stepsize SGD upper-bound sequence to
the noise floor `α_bar * L * K / (2 * c * μ)`. -/
theorem sgd_euclidean_fixed_lr_tendsto_floor [Nonempty ι] {c L μ μG K KV α_bar : ℝ}
    {F : EuclideanSpace ℝ ι → ℝ} (w₁ : EuclideanSpace ℝ ι)
    (hc : IsMStronglyConvex (1 : Matrix ι ι ℝ) c F)
    (hL : HasMLipschitzGrad (1 : Matrix ι ι ℝ) L F)
    (hμ : 0 < μ) (hμG : μ ≤ μG) (hKV : 0 ≤ KV)
    (hα_pos : 0 < α_bar) (hα_le : α_bar ≤ μ / (L * (KV + μG ^ 2))) :
    Tendsto (fun k : ℕ ↦ α_bar * L * K / (2 * c * μ) +
      (1 - α_bar * c * μ) ^ (k - 1) *
        (F w₁ - hc.minVal Matrix.PosDef.one - α_bar * L * K / (2 * c * μ)))
      atTop (𝓝 (α_bar * L * K / (2 * c * μ))) :=
  psgd_global_fixed_lr_tendsto_floor w₁ Matrix.PosDef.one hc hL hμ hμG hKV hα_pos hα_le

/-- Euclidean (`M = 1`) diminishing-stepsize SGD expected optimality-gap decay. -/
theorem sgd_euclidean_diminishing_lr_gap_le [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {c L μ μG K KV β γ : ℝ} {F : EuclideanSpace ℝ ι → ℝ} {w₁ : EuclideanSpace ℝ ι}
    {g : EuclideanSpace ℝ ι → Ξ → EuclideanSpace ℝ ι} {ξ : ℕ → Ω → Ξ}
    (hc : IsMStronglyConvex (1 : Matrix ι ι ℝ) c F)
    (hL : HasMLipschitzGrad (1 : Matrix ι ι ℝ) L F)
    (hξ_meas : ∀ j, Measurable (ξ j)) (hξ_indep : iIndepFun ξ P)
    (hmom : HasMMomentBounds P (1 : Matrix ι ι ℝ) F g ξ
      (psgdIterates (1 : Matrix ι ι ℝ) (fun j ↦ β / (γ + (j : ℝ))) w₁ g ξ) μ μG K KV)
    (hβ : 1 / (c * μ) < β) (hγ : 0 < γ) (hα₁ : β / (γ + 1) ≤ μ / (L * (KV + μG ^ 2)))
    {k : ℕ} (hk : 1 ≤ k) :
    let w := psgdIterates (1 : Matrix ι ι ℝ) (fun j ↦ β / (γ + (j : ℝ))) w₁ g ξ
    ∫ ω, (F (w k ω) - hc.minVal Matrix.PosDef.one) ∂P ≤
      max (β ^ 2 * L * K / (2 * (β * c * μ - 1)))
          ((γ + 1) * (F w₁ - hc.minVal Matrix.PosDef.one)) / (γ + (k : ℝ)) :=
  psgd_global_diminishing_lr_gap_le Matrix.PosDef.one hc hL hξ_meas hξ_indep hmom hβ hγ hα₁ hk

end DiminishingAndEuclidean

/-! ### Section 4: Joint Anisotropic Stochastic Non-Vacuity Witness on `Fin 2` -/

section NonVacuityWitness

private lemma gradient_half_weightedNorm_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) (w : EuclideanSpace ℝ ι) :
    gradient (fun x ↦ (1 / 2 : ℝ) * Matrix.weightedNorm M x ^ 2) w = M.toEuclideanLin w := by
  let A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := Matrix.toEuclideanCLM (𝕜 := ℝ) M
  have hfn : (fun x ↦ (1 / 2 : ℝ) * Matrix.weightedNorm M x ^ 2) =
      fun x ↦ (1 / 2 : ℝ) * ⟪x, A x⟫_ℝ := funext fun x ↦ by
    rw [Matrix.weightedNorm_sq_of_posSemidef hM.posSemidef, Matrix.toEuclideanCLM_apply]
  have hadj (x u : EuclideanSpace ℝ ι) : ⟪x, A u⟫_ℝ = ⟪A x, u⟫_ℝ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, Matrix.adjoint_toEuclideanCLM, hM.isHermitian.eq]
  have hfd_inner : HasFDerivAt (fun x ↦ ⟪x, A x⟫_ℝ)
      ((2 : ℝ) • toDual ℝ (EuclideanSpace ℝ ι) (A w)) w := by
    refine (HasFDerivAt.inner ℝ (hasFDerivAt_id w) A.hasFDerivAt).congr_fderiv <|
      ContinuousLinearMap.ext fun u ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, id_eq, smul_apply, toDual_apply_apply,
      smul_eq_mul]
    rw [hadj w u, real_inner_comm u (A w)]
    ring
  have hfd : HasFDerivAt (fun x ↦ (1 / 2 : ℝ) * ⟪x, A x⟫_ℝ)
      (toDual ℝ (EuclideanSpace ℝ ι) (A w)) w :=
    (hfd_inner.const_mul (1 / 2 : ℝ)).congr_fderiv <| ContinuousLinearMap.ext fun u ↦ by
      simp only [smul_apply, toDual_apply_apply, smul_eq_mul]; ring
  rw [hfn, (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient, Matrix.toEuclideanCLM_apply]

/-- Joint intended-domain non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` with anisotropic
preconditioner `M = diag(1, 4)`, objective `F(w) = (1 / 2) ‖w‖_M²`, non-stationary initial iterate
`w₁ = single 0 1`, and i.i.d. Rademacher stochastic gradient noise on `ℕ → Bool` under
`Measure.infinitePi` of fair Bernoulli laws (`K = 1 > 0`), simultaneously satisfying all hypotheses
of `psgd_global_fixed_lr_gap_le` (`α_bar = 1 / 2`) and `psgd_global_diminishing_lr_gap_le`
(`β = 2`, `γ = 1`) and exhibiting their concrete finite-step expected optimality-gap bounds. -/
theorem psgd_global_anisotropic_infinitePi_witness_fin_two :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
    let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ (1 / 2 : ℝ) * Matrix.weightedNorm M w ^ 2
    let w₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let v₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let P : Measure (ℕ → Bool) :=
      Measure.infinitePi (fun _ : ℕ ↦ bernoulliMeasure true false ⟨1 / 2, by norm_num⟩)
    let ξ : ℕ → (ℕ → Bool) → Bool := fun k ω ↦ ω k
    let g : EuclideanSpace ℝ (Fin 2) → Bool → EuclideanSpace ℝ (Fin 2) :=
      fun w b ↦ gradient F w + (if b then v₀ else -v₀)
    Nontrivial (Fin 2) ∧ M 0 0 ≠ M 1 1 ∧
      ∃ (hM : M.PosDef) (hc : IsMStronglyConvex M 1 F),
        HasMLipschitzGrad M 1 F ∧ IsProbabilityMeasure P ∧
        (∀ j, Measurable (ξ j)) ∧ iIndepFun ξ P ∧
        0 < (1 : ℝ) ∧ F w₁ - hc.minVal hM = 1 / 2 ∧
        (∀ k : ℕ, 1 ≤ k → ∀ x : EuclideanSpace ℝ (Fin 2),
          weightedVariance P M⁻¹ (fun ω' ↦ g x (ξ k ω')) = 1) ∧
        HasMMomentBounds P M F g ξ (psgdIterates M (fun _ ↦ 1 / 2) w₁ g ξ) 1 1 1 0 ∧
        HasMMomentBounds P M F g ξ
          (psgdIterates M (fun j ↦ 2 / (1 + (j : ℝ))) w₁ g ξ) 1 1 1 0 ∧
        (∀ k : ℕ, 1 ≤ k →
          ∫ ω, (F (psgdIterates M (fun _ ↦ 1 / 2) w₁ g ξ k ω) - hc.minVal hM) ∂P ≤
            1 / 4 + (1 / 2 : ℝ) ^ (k - 1) * (1 / 4)) ∧
        (∀ k : ℕ, 1 ≤ k →
          ∫ ω, (F (psgdIterates M (fun j ↦ 2 / (1 + (j : ℝ))) w₁ g ξ k ω) - hc.minVal hM) ∂P ≤
            2 / (1 + (k : ℝ))) := by
  dsimp only
  set M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
  set F : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ (1 / 2 : ℝ) * Matrix.weightedNorm M w ^ 2
  set w₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  set v₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let μ₀ : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num⟩
  set P : Measure (ℕ → Bool) := Measure.infinitePi (fun _ : ℕ ↦ μ₀)
  set ξ : ℕ → (ℕ → Bool) → Bool := fun k ω ↦ ω k
  let η : Bool → EuclideanSpace ℝ (Fin 2) := fun b ↦ if b then v₀ else -v₀
  set g : EuclideanSpace ℝ (Fin 2) → Bool → EuclideanSpace ℝ (Fin 2) := fun w b ↦ gradient F w + η b
  obtain ⟨hnt, hM, _, hc, hL⟩ := anisotropic_quadratic_global_witness_fin_two
  have hM_aniso : M 0 0 ≠ M 1 1 := by simp [M]
  have hξ_meas : ∀ j, Measurable (ξ j) := fun j ↦ measurable_pi_apply j
  have hξ_indep : iIndepFun ξ P := TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ μ₀)
  have hgrad_eq : gradient F = Matrix.toEuclideanCLM (𝕜 := ℝ) M := funext fun w ↦ by
    rw [gradient_half_weightedNorm_sq hM w, Matrix.toEuclideanCLM_apply]
  have hg_meas : Measurable (Function.uncurry g) := by
    have hgrad_meas : Measurable (gradient F) := by
      rw [hgrad_eq]; exact (Matrix.toEuclideanCLM (𝕜 := ℝ) M).continuous.measurable
    exact (hgrad_meas.comp measurable_fst).add ((measurable_of_countable η).comp measurable_snd)
  have hmem : ∀ k : ℕ, 1 ≤ k → ∀ x : EuclideanSpace ℝ (Fin 2),
      MemLp (fun ω' ↦ g x (ξ k ω')) 2 P := fun k _ x ↦ by
    refine MemLp.of_bound
      ((hg_meas.comp (measurable_const.prodMk (hξ_meas k))).aestronglyMeasurable)
      (‖gradient F x‖ + ‖v₀‖) (Filter.Eventually.of_forall fun ω' ↦ ?_)
    have hη_norm : ‖η (ξ k ω')‖ = ‖v₀‖ := by dsimp only [η]; split_ifs <;> simp
    exact (norm_add_le (gradient F x) (η (ξ k ω'))).trans_eq (by rw [hη_norm])
  have hη_int_zero (k : ℕ) : ∫ ω', η (ξ k ω') ∂P = 0 := by
    have hmap : P.map (ξ k) = μ₀ := Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ₀) k
    rw [← integral_map (hξ_meas k).aemeasurable (measurable_of_countable η).aestronglyMeasurable,
      hmap, integral_bernoulliMeasure true false ⟨1 / 2, by norm_num⟩ η]
    dsimp only [η]; simp only [↓reduceIte, Bool.false_eq_true]; module
  have hunbiased (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
      ∫ ω', g x (ξ k ω') ∂P = gradient F x := by
    have hη_int : Integrable (fun ω' ↦ η (ξ k ω')) P := by
      refine Integrable.of_bound ((measurable_of_countable η).comp (hξ_meas k)).aestronglyMeasurable
        ‖v₀‖ (Filter.Eventually.of_forall fun ω' ↦ ?_)
      dsimp only [η]; split_ifs <;> simp
    simp only [g]
    rw [integral_add (integrable_const (gradient F x)) hη_int, integral_const, probReal_univ,
      one_smul, hη_int_zero k, add_zero]
  have hMinv : M⁻¹ = Matrix.diagonal ![1, 1 / 4] := Matrix.inv_eq_right_inv <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M]
  have hv₀_wn : Matrix.weightedNorm M⁻¹ v₀ ^ 2 = 1 := by
    rw [Matrix.weightedNorm_sq_of_posSemidef hM.inv.posSemidef, hMinv]
    simp [v₀, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hvar_eq : ∀ k : ℕ, 1 ≤ k → ∀ x : EuclideanSpace ℝ (Fin 2),
      weightedVariance P M⁻¹ (fun ω' ↦ g x (ξ k ω')) = 1 := fun k hk x ↦ by
    rw [weightedVariance_eq_integral_sub_mean hM.inv.posSemidef (hmem k hk x)]
    have hcongr : (fun ω' : ℕ → Bool ↦
        Matrix.weightedNorm M⁻¹ (g x (ξ k ω') - ∫ ω'', g x (ξ k ω'') ∂P) ^ 2) = fun _ ↦ (1 : ℝ) :=
      funext fun ω' ↦ by
        rw [hunbiased k x, show g x (ξ k ω') - gradient F x = η (ξ k ω') from
          add_sub_cancel_left _ _]
        dsimp only [η]
        split_ifs
        · exact hv₀_wn
        · rw [Matrix.weightedNorm_neg, hv₀_wn]
    rw [hcongr, integral_const, smul_eq_mul, probReal_univ, one_mul]
  have hmom_of (w : ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin 2)) :
      HasMMomentBounds P M F g ξ w 1 1 1 0 :=
    HasMMomentBounds.of_forall w zero_lt_one le_rfl zero_le_one le_rfl hg_meas hmem
      (fun k _ x ↦ by
        rw [hunbiased k x, weightedInner_self_eq_weightedNorm_sq hM.inv.posSemidef, one_mul])
      (fun k _ x ↦ by rw [hunbiased k x, one_mul])
      (fun k hk x ↦ by rw [hvar_eq k hk x]; linarith)
  have hmin0 : hc.minVal hM = 0 := by
    have h0 : (0 : EuclideanSpace ℝ (Fin 2)) = hc.minimizer hM :=
      hc.minimizer_unique hM fun y _ ↦ by
        change (1 / 2 : ℝ) * Matrix.weightedNorm M 0 ^ 2 ≤
          (1 / 2 : ℝ) * Matrix.weightedNorm M y ^ 2
        rw [Matrix.weightedNorm_zero, zero_pow two_ne_zero, mul_zero]; positivity
    rw [IsMStronglyConvex.minVal_def, ← h0]
    change (1 / 2 : ℝ) * Matrix.weightedNorm M 0 ^ 2 = 0
    rw [Matrix.weightedNorm_zero, zero_pow two_ne_zero, mul_zero]
  have hw₁_val : F w₁ = 1 / 2 := by
    dsimp only [F]
    rw [Matrix.weightedNorm_sq_of_posSemidef hM.posSemidef]
    simp [w₁, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hgap₁ : F w₁ - hc.minVal hM = 1 / 2 := by rw [hw₁_val, hmin0, sub_zero]
  have hmom_fix := hmom_of (psgdIterates M (fun _ ↦ 1 / 2) w₁ g ξ)
  have hmom_dim := hmom_of (psgdIterates M (fun j ↦ 2 / (1 + (j : ℝ))) w₁ g ξ)
  refine ⟨hnt, hM_aniso, hM, hc, hL, inferInstance, hξ_meas, hξ_indep, zero_lt_one, hgap₁,
    hvar_eq, hmom_fix, hmom_dim, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · have h := psgd_global_fixed_lr_gap_le hM hc hL hξ_meas hξ_indep hmom_fix
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1 / (1 * (0 + 1 ^ 2))) hk
    rw [hgap₁] at h; exact h.trans_eq (by norm_num)
  · have h := psgd_global_diminishing_lr_gap_le hM hc hL hξ_meas hξ_indep hmom_dim
      (by norm_num : 1 / (1 * 1 : ℝ) < 2) zero_lt_one
      (by norm_num : (2 : ℝ) / (1 + 1) ≤ 1 / (1 * (0 + 1 ^ 2))) hk
    rw [hgap₁] at h; exact h.trans_eq (by norm_num)

end NonVacuityWitness

end Papers.arxiv_2511_19716
