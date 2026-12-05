module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Oikonomou and Nicolas Loizou,
   "Safeguarded Stochastic Polyak Step Sizes for Non-smooth Optimization: Robust Performance
   Without Small (Sub)Gradients", arXiv:2512.02342v3 (2026-06-02 revision),
   https://arxiv.org/abs/2512.02342. Original paper copyright (c) 2025-2026 Dimitris Oikonomou
   and Nicolas Loizou, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Papers.arxiv_2512_02342.Defs
public import Papers.arxiv_2512_02342.Preliminaries

import PaperLib.Optimization.FirstOrder.PolyakStepsize
import Mathlib.Analysis.Calculus.FDeriv.Norm

/-!
# Safeguarded Iterate Moving Average (Momentum): Cesàro and Last-Iterate Convergence

This module formalizes the stochastic convergence guarantees for the Iterate Moving Average (IMA)
method equipped with the safeguarded Polyak step size `imaSpsSafeStepsize` from Dimitris Oikonomou
and Nicolas Loizou, *"Safeguarded Stochastic Polyak Step Sizes for Non-smooth Optimization: Robust
Performance Without Small (Sub)Gradients"*, `arXiv:2512.02342v3` (2026-06-02 revision):

1. **One-step IMA Lyapunov decrease and expected positive-part average bound**: the momentum
   composite optimality-and-Bregman quantity `imaDelta`, its equivalence with the directional
   inner-product form via the three-point Bregman identity, the deterministic one-step bound on
   `‖z^{t+1} - x^*‖ ^ 2 - ‖z^t - x^*‖ ^ 2`, the expected one-step squared positive-part inequality,
   and the `O(1 / √T + σ²)` bound on the positive part of `(1 / T) ∑_{t=0}^{T-1} 𝔼[Δ_t]`.
2. **Exact momentum telescoping identity**: `sum_one_add_lam_sub_eq` and `sum_imaDelta_eq`,
   retaining the initial boundary term `- λ_0 [f(x^0) - f(x^*)]`.
3. **Cesàro + Bregman convergence under nonincreasing momentum**: the repaired `O(1 / √T + σ²)`
   Cesàro-average plus Bregman-divergence bounds under `Antitone lam` (adding
   `λ_0 [f(x^0) - f(x^*)] / T`), under `AntitoneOn lam (Set.Ioi 0)` with `0 ≤ lam t` (adding
   `λ_1 [f(x^0) - f(x^*)] / T`), reduction to the momentum-free bound when `λ = 0`, and global
   subgradient selection on `EuclideanSpace ℝ (Fin d)`.
4. **Standing-assumption-compliant counterexamples for the omitted boundary term**: explicit
   non-interpolated `1`-Lipschitz non-differentiable convex examples on
   `EuclideanSpace ℝ (Fin 2)` showing that omitting the `O(1 / T)` initial-gap term violates the
   printed Cesàro inequality for `λ_t = 9`, for `(λ_0, λ_1, …) = (0, 9, 9, …)`, and for strictly
   decreasing `λ_t = 18 / (t + 1)`.
5. **Last-iterate convergence**: the exact printed `O(1 / √T + σ²)` last-iterate plus Bregman-sum
   guarantee for `λ_t = t`, its direct last-iterate corollary, and its `EuclideanSpace ℝ (Fin d)`
   selection wrapper.

## Main declarations

- **Conditional-expectation subgradient**:
  `Papers.arxiv_2512_02342.subgradBregmanDiv_empiricalRisk_avgSubgrad_nonneg`.
- **IMA composite quantity & Lyapunov analysis**: `Papers.arxiv_2512_02342.imaDelta`,
  `Papers.arxiv_2512_02342.imaDelta_def`, `Papers.arxiv_2512_02342.imaDelta_zero_lam`,
  `Papers.arxiv_2512_02342.imaDelta_self_prev`,
  `Papers.arxiv_2512_02342.imaDelta_eq_sub_add_inner`,
  `Papers.arxiv_2512_02342.norm_imaPathZ_succ_sub_sq_sub_le`,
  `Papers.arxiv_2512_02342.integral_posPart_imaDelta_sq_le`,
  `Papers.arxiv_2512_02342.posPart_avg_integral_imaDelta_le`.
- **Telescoping identities**: `Papers.arxiv_2512_02342.sum_one_add_lam_sub_eq`,
  `Papers.arxiv_2512_02342.sum_imaDelta_eq`.
- **Cesàro + Bregman convergence (repaired)**:
  `Papers.arxiv_2512_02342.integral_empiricalRisk_imaIterX_cesaro_add_bregman_le`,
  `Papers.arxiv_2512_02342.integral_empiricalRisk_imaIterX_cesaro_le_of_lam_eq_zero`,
  `Papers.arxiv_2512_02342.exists_subgrad_euclidean_imaIterX_cesaro_add_bregman_le`, and
`Papers.arxiv_2512_02342.integral_empiricalRisk_imaIterX_cesaro_add_bregman_le_of_antitoneOn_pos`.
- **Boundary-term counterexamples**:
  `Papers.arxiv_2512_02342.not_printed_thm_ima_M_lip_const_lam`,
  `Papers.arxiv_2512_02342.not_printed_thm_ima_M_lip_pos_subseq`,
  `Papers.arxiv_2512_02342.not_printed_thm_ima_M_lip_strictAnti`.
- **Last-iterate convergence**:
  `Papers.arxiv_2512_02342.integral_empiricalRisk_imaIterX_last_add_bregman_le`,
  `Papers.arxiv_2512_02342.integral_empiricalRisk_imaIterX_last_le`,
  `Papers.arxiv_2512_02342.exists_subgrad_euclidean_imaIterX_last_add_bregman_le`.

## Source correspondence

`main.tex` (`arXiv:2512.02342v3`, 2026-06-02 revision):
- `\label{rem:subgradient}` (Section 3.2, lines 351–362):
  `Papers.arxiv_2512_02342.avgSubgrad_mem_hilbertSubdiff`,
  `Papers.arxiv_2512_02342.subgradBregmanDiv_empiricalRisk_avgSubgrad_nonneg`.
- `\label{eq:ima-proof-1}` (Appendix B.3.2, lines 666–743): `Papers.arxiv_2512_02342.imaDelta`,
  `Papers.arxiv_2512_02342.imaDelta_eq_sub_add_inner`,
  `Papers.arxiv_2512_02342.norm_imaPathZ_succ_sub_sq_sub_le`,
  `Papers.arxiv_2512_02342.integral_posPart_imaDelta_sq_le`,
  `Papers.arxiv_2512_02342.posPart_avg_integral_imaDelta_le`.
- `\label{eq:ima-proof-2}` (Appendix B.3.2, lines 744–753):
  `Papers.arxiv_2512_02342.sum_one_add_lam_sub_eq`,
  `Papers.arxiv_2512_02342.sum_imaDelta_eq`.
- `\label{thm:ima-M-lip}` (Section 3.2, lines 363–371 & Appendix B.3.2, lines 654–771):
  `Papers.arxiv_2512_02342.integral_empiricalRisk_imaIterX_cesaro_add_bregman_le`,
  `Papers.arxiv_2512_02342.integral_empiricalRisk_imaIterX_cesaro_le_of_lam_eq_zero`,
  `Papers.arxiv_2512_02342.exists_subgrad_euclidean_imaIterX_cesaro_add_bregman_le`,
  `Papers.arxiv_2512_02342.not_printed_thm_ima_M_lip_const_lam`,
  `Papers.arxiv_2512_02342.not_printed_thm_ima_M_lip_pos_subseq`,
  `Papers.arxiv_2512_02342.not_printed_thm_ima_M_lip_strictAnti`, and
`Papers.arxiv_2512_02342.integral_empiricalRisk_imaIterX_cesaro_add_bregman_le_of_antitoneOn_pos`.
- `\label{thm:ima-M-lip-last}` (Section 3.2, lines 375–383 & Appendix B.3.3, lines 773–811):
  `Papers.arxiv_2512_02342.integral_empiricalRisk_imaIterX_last_add_bregman_le`,
  `Papers.arxiv_2512_02342.integral_empiricalRisk_imaIterX_last_le`,
  `Papers.arxiv_2512_02342.exists_subgrad_euclidean_imaIterX_last_add_bregman_le`.

## Formalization notes

- **Section 3.2, `\label{thm:ima-M-lip}` (lines 363–371) and Appendix B.3.2,
  `\label{eq:ima-proof-2}` (lines 744–753) — initial boundary term in IMA telescoping**:
  In `arXiv:2512.02342v3` (2026-06-02 revision), rearranging
  `∑_{t=0}^{T-1} [(1 + λ_t) a_t - λ_t a_{t-1} + λ_t b_t]` with `x^{-1} = x^0` (`a_{-1} = a_0`)
  produces `- λ_0 a_0 = - λ_0 [f(x^0) - f(x^*)]` (`sum_one_add_lam_sub_eq`), which is omitted in
  `\label{eq:ima-proof-2}` (lines 744–753). For `λ_t = t` in `\label{thm:ima-M-lip-last}`,
  `λ_0 = 0` so this term vanishes (`integral_empiricalRisk_imaIterX_last_add_bregman_le`). For
  positive nonincreasing schedules such as `λ_t = 9` (Section 4.1, line 447), dividing by `T` adds
  `λ_0 [f(x^0) - f(x^*)] / T` (`integral_empiricalRisk_imaIterX_cesaro_add_bregman_le`), or
  `λ_1 [f(x^0) - f(x^*)] / T` whenever `λ_t ≥ 0` and `(λ_t)_{t > 0}` is nonincreasing
  (`integral_empiricalRisk_imaIterX_cesaro_add_bregman_le_of_antitoneOn_pos`); without this
  `O(1/T)` term, the printed inequality fails on non-interpolated convex `1`-Lipschitz instances on
  `ℝ²` (`not_printed_thm_ima_M_lip_const_lam`, `not_printed_thm_ima_M_lip_pos_subseq`,
  `not_printed_thm_ima_M_lip_strictAnti`). A minor display typo on line 740 (`G^2 ||x^0 - x^*||^2`
  for `\max\{G^2, M\} ||x^0 - x^*||^2`) does not affect the theorem statements once the
  `O(1 / T)` initial term is included.
-/

public section

namespace Papers.arxiv_2512_02342

open Optimization MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

/-! ### Momentum composite quantity `Δ_t` and one-step Lyapunov analysis -/

section ImaDeltaDefs

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Momentum optimality-and-Bregman composite quantity `Δ_t` for Iterate Moving Average updates:
`(1 + lam_t) * (empiricalRisk f x_t - empiricalRisk f xStar) -
  lam_t * (empiricalRisk f x_prev - empiricalRisk f xStar) +
  lam_t * subgradBregmanDiv (empiricalRisk f) (avgSubgrad g x_t) x_prev x_t`. -/
noncomputable def imaDelta {n : ℕ} (f : Fin n → H → ℝ) (g : Fin n → H → H) (xStar : H)
    (lam_t : ℝ) (x_t x_prev : H) : ℝ :=
  (1 + lam_t) * (empiricalRisk f x_t - empiricalRisk f xStar) -
    lam_t * (empiricalRisk f x_prev - empiricalRisk f xStar) +
    lam_t * subgradBregmanDiv (empiricalRisk f) (avgSubgrad g x_t) x_prev x_t

theorem imaDelta_def {n : ℕ} (f : Fin n → H → ℝ) (g : Fin n → H → H) (xStar : H)
    (lam_t : ℝ) (x_t x_prev : H) :
    imaDelta f g xStar lam_t x_t x_prev =
      (1 + lam_t) * (empiricalRisk f x_t - empiricalRisk f xStar) -
        lam_t * (empiricalRisk f x_prev - empiricalRisk f xStar) +
        lam_t * subgradBregmanDiv (empiricalRisk f) (avgSubgrad g x_t) x_prev x_t := by
  rfl

@[simp, grind =]
theorem imaDelta_zero_lam {n : ℕ} (f : Fin n → H → ℝ) (g : Fin n → H → H) (xStar x_t x_prev : H) :
    imaDelta f g xStar 0 x_t x_prev = empiricalRisk f x_t - empiricalRisk f xStar := by
  rw [imaDelta_def]; ring

@[simp, grind =]
theorem imaDelta_self_prev {n : ℕ} (f : Fin n → H → ℝ) (g : Fin n → H → H) (xStar : H)
    (lam_t : ℝ) (x_t : H) :
    imaDelta f g xStar lam_t x_t x_t = empiricalRisk f x_t - empiricalRisk f xStar := by
  rw [imaDelta_def, subgradBregmanDiv_self]; ring

/-- By the nonsmooth three-point momentum Bregman identity, `imaDelta` equals the directional
inner-product expression `empiricalRisk f x_t - empiricalRisk f xStar +
  lam_t * ⟪avgSubgrad g x_t, x_t - x_prev⟫_ℝ`. -/
theorem imaDelta_eq_sub_add_inner {n : ℕ} (f : Fin n → H → ℝ) (g : Fin n → H → H)
    (xStar : H) (lam_t : ℝ) (x_t x_prev : H) :
    imaDelta f g xStar lam_t x_t x_prev =
      empiricalRisk f x_t - empiricalRisk f xStar +
        lam_t * ⟪avgSubgrad g x_t, x_t - x_prev⟫_ℝ := by
  rw [imaDelta_def, ← sub_add_lam_inner_eq_subgradBregmanDiv]

private lemma avg_component_eq_imaDelta {n : ℕ} [NeZero n] (f : Fin n → H → ℝ)
    (g : Fin n → H → H) (xStar : H) (lam_t : ℝ) (x_t x_prev : H) :
    (∑ i : Fin n, (f i x_t - f i xStar + lam_t * ⟪g i x_t, x_t - x_prev⟫_ℝ)) / n =
      imaDelta f g xStar lam_t x_t x_prev := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [imaDelta_eq_sub_add_inner, empiricalRisk_def, empiricalRisk_def, avgSubgrad_def,
    real_inner_smul_left, sum_inner]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  field_simp [hn_ne]

/-- By `avgSubgrad_mem_hilbertSubdiff` and `subgradBregmanDiv_nonneg_of_mem_hilbertSubdiff`, the
empirical-risk Bregman divergence `B_f(u, v)` with respect to the conditional-expectation
subgradient `avgSubgrad g v` is nonnegative. -/
theorem subgradBregmanDiv_empiricalRisk_avgSubgrad_nonneg {n : ℕ} [NeZero n]
    {f : Fin n → H → ℝ} {g : Fin n → H → H} {u v : H}
    (hg : ∀ i, g i v ∈ hilbertSubdiff (f i) v) :
    0 ≤ subgradBregmanDiv (empiricalRisk f) (avgSubgrad g v) u v :=
  subgradBregmanDiv_nonneg_of_mem_hilbertSubdiff (avgSubgrad_mem_hilbertSubdiff hg)

end ImaDeltaDefs

section OneStepAndExpectedBounds

/-- Deterministic one-step Lyapunov inequality for the auxiliary IMA sequence `z^t`: when each
component `f i` is `G`-Lipschitz and lower bounded by `ℓ i`, `g i u ∈ hilbertSubdiff (f i) u`,
`-1 < lam (k + 1)` for all `k`, and `0 < M`, the squared distance `‖z^t - xStar‖ ^ 2` changes by
at most `-(f_i(x^t) - f_i(xStar) + λ_t ⟪g_i^t, x^t - x^{t-1}⟫)_+ ^ 2 / max (G ^ 2) M +
  (f_i(xStar) - ℓ_i) ^ 2 / M`. -/
theorem norm_imaPathZ_succ_sub_sq_sub_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n : ℕ}
    {f : Fin n → H → ℝ} {ℓ : Fin n → ℝ} {g : Fin n → H → H} {G M : ℝ} {lam : ℕ → ℝ}
    (hf_lip : ∀ i u v, |f i u - f i v| ≤ G * ‖u - v‖)
    (hℓ : ∀ i u, ℓ i ≤ f i u)
    (hg : ∀ i u, g i u ∈ hilbertSubdiff (f i) u)
    (hlam : ∀ k, -1 < lam (k + 1))
    (hM : 0 < M)
    (idx : ℕ → Fin n) (x₀ xStar : H) (t : ℕ) :
    ‖imaPathZ M f ℓ g lam idx x₀ (t + 1) - xStar‖ ^ 2 -
        ‖imaPathZ M f ℓ g lam idx x₀ t - xStar‖ ^ 2 ≤
      -(max (f (idx t) (imaPathX M f ℓ g lam idx x₀ t) - f (idx t) xStar +
          lam t * ⟪g (idx t) (imaPathX M f ℓ g lam idx x₀ t),
            imaPathX M f ℓ g lam idx x₀ t - imaPathXPrev M f ℓ g lam idx x₀ t⟫_ℝ) 0) ^ 2 /
          max (G ^ 2) M +
        (f (idx t) xStar - ℓ (idx t)) ^ 2 / M := by
  let xt := imaPathX M f ℓ g lam idx x₀ t
  let xPrev := imaPathXPrev M f ℓ g lam idx x₀ t
  let zt := imaPathZ M f ℓ g lam idx x₀ t
  let i := idx t
  let gt := g i xt
  let ηt := imaSpsSafeStepsize M (ℓ i) (lam t) (f i) gt xt xPrev
  have hη_nn : 0 ≤ ηt := imaSpsSafeStepsize_nonneg hM (ℓ i) (lam t) (f i) gt xt xPrev
  rw [imaPathZ_succ, TauCeti.norm_sub_smul_sub_sq]
  change (‖zt - xStar‖ ^ 2 - 2 * ηt * ⟪gt, zt - xStar⟫_ℝ + ηt ^ 2 * ‖gt‖ ^ 2) -
      ‖zt - xStar‖ ^ 2 ≤
    -(max (f i xt - f i xStar + lam t * ⟪gt, xt - xPrev⟫_ℝ) 0) ^ 2 / max (G ^ 2) M +
      (f i xStar - ℓ i) ^ 2 / M
  have hzt : zt - xStar = (xt - xStar) + lam t • (xt - xPrev) := by
    dsimp only [zt, xt, xPrev]
    rw [imaPathZ_eq_add_smul_sub M f ℓ g hlam idx x₀ t]; abel
  have hinner_z : ⟪gt, zt - xStar⟫_ℝ = ⟪gt, xt - xStar⟫_ℝ + lam t * ⟪gt, xt - xPrev⟫_ℝ := by
    rw [hzt, inner_add_right, real_inner_smul_right]
  have hsub : f i xt - f i xStar ≤ ⟪gt, xt - xStar⟫_ℝ := by
    have h := mem_hilbertSubdiff_iff.mp (hg i xt) xStar
    rw [show xStar - xt = -(xt - xStar) by abel, inner_neg_right] at h; linarith
  set q := f i xt + lam t * ⟪gt, xt - xPrev⟫_ℝ
  set D := max (‖gt‖ ^ 2) M
  have hD_pos : 0 < D := lt_of_lt_of_le hM (le_max_right _ _)
  have hη_eq : ηt = max (q - ℓ i) 0 / D := by
    dsimp only [ηt, D, q]; rw [imaSpsSafeStepsize_def]; congr 2; ring
  have h1 : -2 * ηt * ⟪gt, zt - xStar⟫_ℝ ≤ (-2 * max (q - ℓ i) 0 * (q - f i xStar)) / D := by
    have hle : q - f i xStar ≤ ⟪gt, zt - xStar⟫_ℝ := by rw [hinner_z]; linarith
    calc
      -2 * ηt * ⟪gt, zt - xStar⟫_ℝ
          ≤ -2 * ηt * (q - f i xStar) := mul_le_mul_of_nonpos_left hle (by linarith)
      _ = (-2 * max (q - ℓ i) 0 * (q - f i xStar)) / D := by rw [hη_eq]; ring
  have h2 : ηt ^ 2 * ‖gt‖ ^ 2 ≤ max (q - ℓ i) 0 ^ 2 / D := by
    rw [hη_eq, div_pow]
    calc
      max (q - ℓ i) 0 ^ 2 / D ^ 2 * ‖gt‖ ^ 2
          ≤ max (q - ℓ i) 0 ^ 2 / D ^ 2 * D :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) (div_nonneg (sq_nonneg _) (sq_nonneg _))
      _ = max (q - ℓ i) 0 ^ 2 / D := by have := hD_pos.ne'; field_simp
  have h3 : (-2 * max (q - ℓ i) 0 * (q - f i xStar) + max (q - ℓ i) 0 ^ 2) / D ≤
      ((f i xStar - ℓ i) ^ 2 - max (q - f i xStar) 0 ^ 2) / D :=
    div_le_div_of_nonneg_right
      (neg_two_posPart_mul_add_posPart_sq_le q (f i xStar) (ℓ i) (hℓ i xStar)) hD_pos.le
  have hD_le : D ≤ max (G ^ 2) M :=
    max_le_max_right M (norm_sq_le_of_mem_hilbertSubdiff_of_lip (hf_lip i) (hg i xt))
  have h4 : max (q - f i xStar) 0 ^ 2 / max (G ^ 2) M ≤ max (q - f i xStar) 0 ^ 2 / D :=
    div_le_div_of_nonneg_left (sq_nonneg _) hD_pos hD_le
  have h5 : (f i xStar - ℓ i) ^ 2 / D ≤ (f i xStar - ℓ i) ^ 2 / M :=
    div_le_div_of_nonneg_left (sq_nonneg _) hM (le_max_right _ _)
  rw [← show q - f i xStar = f i xt - f i xStar + lam t * ⟪gt, xt - xPrev⟫_ℝ by ring]
  rw [add_div, sub_div] at h3
  rw [neg_div]
  linarith

private def extendFinPrefix {n t : ℕ} (w : Fin t → Fin n) (i : Fin n) : ℕ → Fin n :=
  fun s ↦ if h : s < t then w ⟨s, h⟩ else i

private lemma extendFinPrefix_lt {n t s : ℕ} (w : Fin t → Fin n) (i : Fin n) (hs : s < t) :
    extendFinPrefix w i s = w ⟨s, hs⟩ := by simp [extendFinPrefix, hs]

private lemma extendFinPrefix_self {n t : ℕ} (w : Fin t → Fin n) (i : Fin n) :
    extendFinPrefix w i t = i := by simp [extendFinPrefix]

private lemma imaIter_eq_extendFinPrefix
    {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Ω : Type*} {n : ℕ} (M : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (lam : ℕ → ℝ) (ξ : ℕ → Ω → Fin n) (x₀ : H) (t : ℕ)
    (i : Fin n) (ω : Ω) :
    imaIterX M f ℓ g lam ξ x₀ t ω =
        imaPathX M f ℓ g lam (extendFinPrefix (fun s : Fin t ↦ ξ s ω) i) x₀ t ∧
      imaIterXPrev M f ℓ g lam ξ x₀ t ω =
        imaPathXPrev M f ℓ g lam (extendFinPrefix (fun s : Fin t ↦ ξ s ω) i) x₀ t ∧
      imaIterZ M f ℓ g lam ξ x₀ t ω =
        imaPathZ M f ℓ g lam (extendFinPrefix (fun s : Fin t ↦ ξ s ω) i) x₀ t :=
  ⟨by rw [imaIterX_def]; exact imaPathX_congr M f ℓ g lam x₀ fun _ hs ↦
      (extendFinPrefix_lt (fun r : Fin t ↦ ξ r ω) i hs).symm,
   by rw [imaIterXPrev_def]; exact imaPathXPrev_congr M f ℓ g lam x₀ fun _ hs ↦
      (extendFinPrefix_lt (fun r : Fin t ↦ ξ r ω) i hs).symm,
   by rw [imaIterZ_def]; exact imaPathZ_congr M f ℓ g lam x₀ fun _ hs ↦
      (extendFinPrefix_lt (fun r : Fin t ↦ ξ r ω) i hs).symm⟩

private lemma imaIterZ_succ_eq_extendFinPrefix
    {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Ω : Type*} {n : ℕ} (M : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (lam : ℕ → ℝ) (ξ : ℕ → Ω → Fin n) (x₀ : H) (t : ℕ) (ω : Ω) :
    imaIterZ M f ℓ g lam ξ x₀ (t + 1) ω =
      imaPathZ M f ℓ g lam (extendFinPrefix (fun s : Fin t ↦ ξ s ω) (ξ t ω)) x₀ (t + 1) := by
  rw [imaIterZ_def]
  refine imaPathZ_congr M f ℓ g lam x₀ fun s hs ↦ ?_
  rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | heq
  · exact (extendFinPrefix_lt (fun r : Fin t ↦ ξ r ω) (ξ t ω) hlt).symm
  · rw [heq]
    exact (extendFinPrefix_self (fun r : Fin t ↦ ξ r ω) (ξ t ω)).symm

private lemma integrable_imaIter_triple
    {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsFiniteMeasure μ] {n : ℕ} [NeZero n]
    (M : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ) (g : Fin n → H → H)
    (lam : ℕ → ℝ) {ξ : ℕ → Ω → Fin n} (hξ_meas : ∀ s, Measurable (ξ s))
    (x₀ : H) (t : ℕ) (ψ : H → H → H → ℝ) :
    MeasureTheory.Integrable
      (fun ω ↦ ψ (imaIterX M f ℓ g lam ξ x₀ t ω)
        (imaIterXPrev M f ℓ g lam ξ x₀ t ω)
        (imaIterZ M f ℓ g lam ξ x₀ t ω)) μ := by
  have heq : (fun ω ↦ ψ (imaIterX M f ℓ g lam ξ x₀ t ω)
      (imaIterXPrev M f ℓ g lam ξ x₀ t ω) (imaIterZ M f ℓ g lam ξ x₀ t ω)) =
      fun ω ↦ ψ (imaPathX M f ℓ g lam (extendFinPrefix (fun s : Fin t ↦ ξ s ω) 0) x₀ t)
        (imaPathXPrev M f ℓ g lam (extendFinPrefix (fun s : Fin t ↦ ξ s ω) 0) x₀ t)
        (imaPathZ M f ℓ g lam (extendFinPrefix (fun s : Fin t ↦ ξ s ω) 0) x₀ t) := by
    ext ω
    obtain ⟨hx, hxp, hz⟩ := imaIter_eq_extendFinPrefix M f ℓ g lam ξ x₀ t 0 ω
    rw [hx, hxp, hz]
  rw [heq]
  exact integrable_comp_finPrefix hξ_meas fun w ↦
    ψ (imaPathX M f ℓ g lam (extendFinPrefix w 0) x₀ t)
      (imaPathXPrev M f ℓ g lam (extendFinPrefix w 0) x₀ t)
      (imaPathZ M f ℓ g lam (extendFinPrefix w 0) x₀ t)

/-- Expected one-step IMA Lyapunov inequality: under i.i.d. uniform index draws on `Fin n`,
`𝔼[max (imaDelta …) 0 ^ 2]` is bounded by the `max (G ^ 2) M`-scaled decrease in
`𝔼[‖z^t - xStar‖ ^ 2]` plus `(max (G ^ 2) M / M) * spsVariance f ℓ xStar ^ 2`. -/
theorem integral_posPart_imaDelta_sq_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {n : ℕ} [NeZero n]
    {f : Fin n → H → ℝ} {ℓ : Fin n → ℝ} {g : Fin n → H → H}
    {xStar : H} {G M : ℝ} {lam : ℕ → ℝ} {ξ : ℕ → Ω → Fin n} (x₀ : H) (t : ℕ)
    (hf_lip : ∀ i u v, |f i u - f i v| ≤ G * ‖u - v‖)
    (hℓ : ∀ i u, ℓ i ≤ f i u)
    (hg : ∀ i u, g i u ∈ hilbertSubdiff (f i) u)
    (hlam : ∀ k, -1 < lam (k + 1))
    (hM : 0 < M)
    (hξ_meas : ∀ s, Measurable (ξ s))
    (hξ_indep : ProbabilityTheory.iIndepFun ξ μ)
    (hξ_unif : ∀ s (i : Fin n), μ (ξ s ⁻¹' {i}) = (n : ℝ≥0∞)⁻¹) :
    ∫ ω, max (imaDelta f g xStar (lam t)
        (imaIterX M f ℓ g lam ξ x₀ t ω)
        (imaIterXPrev M f ℓ g lam ξ x₀ t ω)) 0 ^ 2 ∂μ ≤
      max (G ^ 2) M * (∫ ω, ‖imaIterZ M f ℓ g lam ξ x₀ t ω - xStar‖ ^ 2 ∂μ) -
        max (G ^ 2) M * (∫ ω, ‖imaIterZ M f ℓ g lam ξ x₀ (t + 1) ω - xStar‖ ^ 2 ∂μ) +
        (max (G ^ 2) M / M) * spsVariance f ℓ xStar ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hGM_pos : 0 < max (G ^ 2) M := lt_of_lt_of_le hM (le_max_right _ _)
  let Φ : (Fin t → Fin n) → Fin n → ℝ := fun w i ↦
    ‖imaPathZ M f ℓ g lam (extendFinPrefix w i) x₀ (t + 1) - xStar‖ ^ 2 -
      ‖imaPathZ M f ℓ g lam (extendFinPrefix w 0) x₀ t - xStar‖ ^ 2
  have hΦ_avg : ∀ w : Fin t → Fin n,
      (∑ i : Fin n, Φ w i) / n ≤
        -(max (imaDelta f g xStar (lam t)
            (imaPathX M f ℓ g lam (extendFinPrefix w 0) x₀ t)
            (imaPathXPrev M f ℓ g lam (extendFinPrefix w 0) x₀ t)) 0 ^ 2 / max (G ^ 2) M) +
          spsVariance f ℓ xStar ^ 2 / M := by
    intro w
    set xw := imaPathX M f ℓ g lam (extendFinPrefix w 0) x₀ t
    set xPrevw := imaPathXPrev M f ℓ g lam (extendFinPrefix w 0) x₀ t
    let X : Fin n → ℝ := fun i ↦ f i xw - f i xStar + lam t * ⟪g i xw, xw - xPrevw⟫_ℝ
    have hstep_i : ∀ i : Fin n, Φ w i ≤
        -(max (X i) 0 ^ 2 / max (G ^ 2) M) + (f i xStar - ℓ i) ^ 2 / M := fun i ↦ by
      have hdet := norm_imaPathZ_succ_sub_sq_sub_le hf_lip hℓ hg hlam hM
        (extendFinPrefix w i) x₀ xStar t
      have hz_eq : imaPathZ M f ℓ g lam (extendFinPrefix w i) x₀ t =
          imaPathZ M f ℓ g lam (extendFinPrefix w 0) x₀ t :=
        imaPathZ_congr M f ℓ g lam x₀ fun s hs ↦ by
          rw [extendFinPrefix_lt _ i hs, extendFinPrefix_lt _ 0 hs]
      have hx_eq : imaPathX M f ℓ g lam (extendFinPrefix w i) x₀ t = xw :=
        imaPathX_congr M f ℓ g lam x₀ fun s hs ↦ by
          rw [extendFinPrefix_lt _ i hs, extendFinPrefix_lt _ 0 hs]
      have hxp_eq : imaPathXPrev M f ℓ g lam (extendFinPrefix w i) x₀ t = xPrevw :=
        imaPathXPrev_congr M f ℓ g lam x₀ fun s hs ↦ by
          rw [extendFinPrefix_lt _ i hs, extendFinPrefix_lt _ 0 hs]
      rw [hz_eq, hx_eq, hxp_eq, extendFinPrefix_self] at hdet
      exact hdet.trans_eq (by dsimp only [X]; ring)
    have hsum_le := div_le_div_of_nonneg_right
      (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hstep_i i) hn_pos.le
    have htitu := div_avg_posPart_sq_le_avg_div (X := X) (Y := fun _ ↦ max (G ^ 2) M)
      (fun _ ↦ hGM_pos)
    have hY_avg : (∑ _i : Fin n, max (G ^ 2) M) / n = max (G ^ 2) M := by simp [hn_pos.ne']
    rw [hY_avg, avg_component_eq_imaDelta f g xStar (lam t) xw xPrevw] at htitu
    calc
      (∑ i : Fin n, Φ w i) / n
          ≤ (∑ i : Fin n, (-(max (X i) 0 ^ 2 / max (G ^ 2) M) + (f i xStar - ℓ i) ^ 2 / M)) / n :=
            hsum_le
      _ = -((∑ i : Fin n, max (X i) 0 ^ 2 / max (G ^ 2) M) / n) +
            spsVariance f ℓ xStar ^ 2 / M := by
            rw [sq_spsVariance, Finset.sum_add_distrib, add_div, Finset.sum_neg_distrib, neg_div,
              ← Finset.sum_div Finset.univ (fun i : Fin n ↦ (f i xStar - ℓ i) ^ 2) M,
              div_right_comm]
      _ ≤ -(max (imaDelta f g xStar (lam t) xw xPrevw) 0 ^ 2 / max (G ^ 2) M) +
            spsVariance f ℓ xStar ^ 2 / M := by linarith
  have hint_zt : Integrable (fun ω ↦ ‖imaIterZ M f ℓ g lam ξ x₀ t ω - xStar‖ ^ 2) μ :=
    integrable_imaIter_triple M f ℓ g lam hξ_meas x₀ t fun _ _ z ↦ ‖z - xStar‖ ^ 2
  have hint_zt1 : Integrable (fun ω ↦ ‖imaIterZ M f ℓ g lam ξ x₀ (t + 1) ω - xStar‖ ^ 2) μ :=
    integrable_imaIter_triple M f ℓ g lam hξ_meas x₀ (t + 1) fun _ _ z ↦ ‖z - xStar‖ ^ 2
  have hint_del : Integrable (fun ω ↦ max (imaDelta f g xStar (lam t)
      (imaIterX M f ℓ g lam ξ x₀ t ω) (imaIterXPrev M f ℓ g lam ξ x₀ t ω)) 0 ^ 2) μ :=
    integrable_imaIter_triple M f ℓ g lam hξ_meas x₀ t
      fun x xp _ ↦ max (imaDelta f g xStar (lam t) x xp) 0 ^ 2
  have hdiff_eq :
      (∫ ω, ‖imaIterZ M f ℓ g lam ξ x₀ (t + 1) ω - xStar‖ ^ 2 ∂μ) -
        (∫ ω, ‖imaIterZ M f ℓ g lam ξ x₀ t ω - xStar‖ ^ 2 ∂μ) =
      ∫ ω, ((∑ i : Fin n, Φ (fun s : Fin t ↦ ξ s ω) i) / n) ∂μ := by
    rw [← integral_sub hint_zt1 hint_zt, ← integral_comp_finPrefix_step hξ_meas hξ_indep hξ_unif Φ]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Φ]
    rw [← imaIterZ_succ_eq_extendFinPrefix M f ℓ g lam ξ x₀ t ω,
      ← (imaIter_eq_extendFinPrefix M f ℓ g lam ξ x₀ t 0 ω).2.2]
  let Ψ : Ω → ℝ := fun ω ↦
    -(max (imaDelta f g xStar (lam t)
        (imaIterX M f ℓ g lam ξ x₀ t ω) (imaIterXPrev M f ℓ g lam ξ x₀ t ω)) 0 ^ 2 /
      max (G ^ 2) M) + spsVariance f ℓ xStar ^ 2 / M
  have hint_neg : Integrable (fun ω ↦ -(max (imaDelta f g xStar (lam t)
      (imaIterX M f ℓ g lam ξ x₀ t ω) (imaIterXPrev M f ℓ g lam ξ x₀ t ω)) 0 ^ 2 /
      max (G ^ 2) M)) μ := (hint_del.div_const (max (G ^ 2) M)).neg
  have hint_Ψ : Integrable Ψ μ := hint_neg.add (integrable_const _)
  have hint_Φavg : Integrable (fun ω ↦ (∑ i : Fin n, Φ (fun s : Fin t ↦ ξ s ω) i) / n) μ :=
    integrable_comp_finPrefix hξ_meas fun w ↦ (∑ i : Fin n, Φ w i) / n
  have hint_bound : ∫ ω, ((∑ i : Fin n, Φ (fun s : Fin t ↦ ξ s ω) i) / n) ∂μ ≤
      ∫ ω, Ψ ω ∂μ := by
    refine integral_mono hint_Φavg hint_Ψ fun ω ↦ ?_
    have hw := hΦ_avg (fun s : Fin t ↦ ξ s ω)
    obtain ⟨hx, hxp, _⟩ := imaIter_eq_extendFinPrefix M f ℓ g lam ξ x₀ t 0 ω
    rwa [← hx, ← hxp] at hw
  have hΨ_eval : ∫ ω, Ψ ω ∂μ =
      -((∫ ω, max (imaDelta f g xStar (lam t)
          (imaIterX M f ℓ g lam ξ x₀ t ω) (imaIterXPrev M f ℓ g lam ξ x₀ t ω)) 0 ^ 2 ∂μ) /
        max (G ^ 2) M) + spsVariance f ℓ xStar ^ 2 / M := by
    simp only [Ψ]
    rw [integral_add hint_neg (integrable_const _), integral_neg, integral_div, integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul]
  have hcomb : (∫ ω, ‖imaIterZ M f ℓ g lam ξ x₀ (t + 1) ω - xStar‖ ^ 2 ∂μ) -
      (∫ ω, ‖imaIterZ M f ℓ g lam ξ x₀ t ω - xStar‖ ^ 2 ∂μ) ≤
      -((∫ ω, max (imaDelta f g xStar (lam t)
          (imaIterX M f ℓ g lam ξ x₀ t ω) (imaIterXPrev M f ℓ g lam ξ x₀ t ω)) 0 ^ 2 ∂μ) /
        max (G ^ 2) M) + spsVariance f ℓ xStar ^ 2 / M := by
    linarith [hdiff_eq, hint_bound, hΨ_eval]
  have hmul := mul_le_mul_of_nonneg_left hcomb hGM_pos.le
  have hrhs_mul :
      max (G ^ 2) M *
        (-((∫ ω, max (imaDelta f g xStar (lam t)
            (imaIterX M f ℓ g lam ξ x₀ t ω) (imaIterXPrev M f ℓ g lam ξ x₀ t ω)) 0 ^ 2 ∂μ) /
          max (G ^ 2) M) + spsVariance f ℓ xStar ^ 2 / M) =
      -(∫ ω, max (imaDelta f g xStar (lam t)
          (imaIterX M f ℓ g lam ξ x₀ t ω) (imaIterXPrev M f ℓ g lam ξ x₀ t ω)) 0 ^ 2 ∂μ) +
        (max (G ^ 2) M / M) * spsVariance f ℓ xStar ^ 2 := by
    have hGM_ne : max (G ^ 2) M ≠ 0 := hGM_pos.ne'
    field_simp
  linarith

/-- Positive-part Cesàro expectation bound for `imaDelta` across `T` steps (`0 < T`):
`max ((∑_{t=0}^{T-1} 𝔼[Δ_t]) / T) 0 ≤ √(max (G ^ 2) M) ‖x₀ - xStar‖ / √T +
  √(max (G ^ 2) M / M) * spsVariance f ℓ xStar`. -/
theorem posPart_avg_integral_imaDelta_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {n : ℕ} [NeZero n]
    {f : Fin n → H → ℝ} {ℓ : Fin n → ℝ} {g : Fin n → H → H}
    {xStar : H} {G M : ℝ} {lam : ℕ → ℝ} {ξ : ℕ → Ω → Fin n} (x₀ : H) {T : ℕ}
    (hf_lip : ∀ i u v, |f i u - f i v| ≤ G * ‖u - v‖)
    (hℓ : ∀ i u, ℓ i ≤ f i u)
    (hg : ∀ i u, g i u ∈ hilbertSubdiff (f i) u)
    (hlam : ∀ k, -1 < lam (k + 1))
    (hM : 0 < M)
    (hξ_meas : ∀ s, Measurable (ξ s))
    (hξ_indep : ProbabilityTheory.iIndepFun ξ μ)
    (hξ_unif : ∀ s (i : Fin n), μ (ξ s ⁻¹' {i}) = (n : ℝ≥0∞)⁻¹)
    (hT : 0 < T) :
    max ((∑ t ∈ Finset.range T,
        ∫ ω, imaDelta f g xStar (lam t)
          (imaIterX M f ℓ g lam ξ x₀ t ω)
          (imaIterXPrev M f ℓ g lam ξ x₀ t ω) ∂μ) / T) 0 ≤
      Real.sqrt (max (G ^ 2) M) * ‖x₀ - xStar‖ / Real.sqrt T +
        Real.sqrt (max (G ^ 2) M / M) * spsVariance f ℓ xStar := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hGM_pos : 0 < max (G ^ 2) M := lt_of_lt_of_le hM (le_max_right _ _)
  let u : ℕ → ℝ := fun t ↦
    ∫ ω, imaDelta f g xStar (lam t)
      (imaIterX M f ℓ g lam ξ x₀ t ω) (imaIterXPrev M f ℓ g lam ξ x₀ t ω) ∂μ
  let Z : ℕ → ℝ := fun t ↦
    max (G ^ 2) M * (∫ ω, ‖imaIterZ M f ℓ g lam ξ x₀ t ω - xStar‖ ^ 2 ∂μ)
  have hstep : ∀ t : ℕ, max (u t) 0 ^ 2 ≤
      Z t - Z (t + 1) + (max (G ^ 2) M / M) * spsVariance f ℓ xStar ^ 2 := fun t ↦ by
    have hint1 : Integrable (fun ω ↦ imaDelta f g xStar (lam t)
        (imaIterX M f ℓ g lam ξ x₀ t ω) (imaIterXPrev M f ℓ g lam ξ x₀ t ω)) μ :=
      integrable_imaIter_triple M f ℓ g lam hξ_meas x₀ t
        fun x xp _ ↦ imaDelta f g xStar (lam t) x xp
    have hint2 : Integrable (fun ω ↦ max (imaDelta f g xStar (lam t)
        (imaIterX M f ℓ g lam ξ x₀ t ω) (imaIterXPrev M f ℓ g lam ξ x₀ t ω)) 0 ^ 2) μ :=
      integrable_imaIter_triple M f ℓ g lam hξ_meas x₀ t
        fun x xp _ ↦ max (imaDelta f g xStar (lam t) x xp) 0 ^ 2
    exact (posPart_integral_sq_le_integral_posPart_sq hint1 hint2).trans
      (integral_posPart_imaDelta_sq_le x₀ t hf_lip hℓ hg hlam hM hξ_meas hξ_indep hξ_unif)
  have htele : ∀ K : ℕ, ∑ t ∈ Finset.range K, (Z t - Z (t + 1)) = Z 0 - Z K := fun K ↦ by
    induction K with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ]; linarith
  have hZ0 : Z 0 = max (G ^ 2) M * ‖x₀ - xStar‖ ^ 2 := by
    simp only [Z, imaIterZ_zero, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hZT_nn : 0 ≤ Z T := mul_nonneg hGM_pos.le (integral_nonneg fun _ ↦ sq_nonneg _)
  have hsum_u : ∑ t ∈ Finset.range T, max (u t) 0 ^ 2 ≤
      max (G ^ 2) M * ‖x₀ - xStar‖ ^ 2 +
        (T : ℝ) * ((max (G ^ 2) M / M) * spsVariance f ℓ xStar ^ 2) := by
    calc
      ∑ t ∈ Finset.range T, max (u t) 0 ^ 2
          ≤ ∑ t ∈ Finset.range T,
              (Z t - Z (t + 1) + (max (G ^ 2) M / M) * spsVariance f ℓ xStar ^ 2) :=
            Finset.sum_le_sum fun t _ ↦ hstep t
      _ = (Z 0 - Z T) + (T : ℝ) * ((max (G ^ 2) M / M) * spsVariance f ℓ xStar ^ 2) := by
            rw [Finset.sum_add_distrib, htele T, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ max (G ^ 2) M * ‖x₀ - xStar‖ ^ 2 +
            (T : ℝ) * ((max (G ^ 2) M / M) * spsVariance f ℓ xStar ^ 2) := by
            rw [hZ0]; linarith
  have havg_sq : max ((∑ t ∈ Finset.range T, u t) / T) 0 ^ 2 ≤
      max (G ^ 2) M * ‖x₀ - xStar‖ ^ 2 / T +
        (max (G ^ 2) M / M) * spsVariance f ℓ xStar ^ 2 := by
    refine (posPart_avg_range_sq_le_avg_posPart_sq hT u).trans ?_
    refine (div_le_div_of_nonneg_right hsum_u hT_pos.le).trans_eq ?_
    rw [add_div, mul_div_cancel_left₀ _ hT_pos.ne']
  have hsqrt := Real.sqrt_le_sqrt havg_sq
  rw [Real.sqrt_sq (le_max_right _ _)] at hsqrt
  have ht1_nn : 0 ≤ max (G ^ 2) M * ‖x₀ - xStar‖ ^ 2 / T := by positivity
  have ht2_nn : 0 ≤ (max (G ^ 2) M / M) * spsVariance f ℓ xStar ^ 2 := by positivity
  refine hsqrt.trans ((sqrt_add_le_add_sqrt ht1_nn ht2_nn).trans_eq ?_)
  rw [Real.sqrt_div (by positivity), Real.sqrt_mul hGM_pos.le, Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_mul (div_nonneg hGM_pos.le hM.le), Real.sqrt_sq (spsVariance_nonneg f ℓ xStar)]

end OneStepAndExpectedBounds

/-! ### Exact telescoping identities for `∑_{t=0}^{T-1} Δ_t` -/

section Telescoping

private lemma sum_one_add_lam_sub_succ (k : ℕ) (lam a b : ℕ → ℝ) :
    (∑ t ∈ Finset.range (k + 1),
        ((1 + lam t) * a t - lam t * (if t = 0 then a 0 else a (t - 1)) + lam t * b t)) =
      (∑ t ∈ Finset.range (k + 1), lam t * b t) +
        (∑ t ∈ Finset.range (k + 1), a t) +
        (∑ t ∈ Finset.range k, (lam t - lam (t + 1)) * a t) +
        lam k * a k -
        lam 0 * a 0 := by
  induction k with
  | zero =>
    rw [Finset.range_one, Finset.range_zero, Finset.sum_singleton, Finset.sum_singleton,
      Finset.sum_singleton, Finset.sum_empty]
    simp only [↓reduceIte]
    ring
  | succ m ih =>
    rw [Finset.sum_range_succ (n := m + 1), ih,
      Finset.sum_range_succ (f := fun t ↦ lam t * b t) (n := m + 1),
      Finset.sum_range_succ (f := a) (n := m + 1),
      Finset.sum_range_succ (f := fun t ↦ (lam t - lam (t + 1)) * a t) (n := m)]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    ring

/-- Exact momentum telescoping identity across `T` steps (`0 < T`) with initial convention
`a_{-1} = a 0`:
`∑_{t=0}^{T-1} ((1 + λ_t) a_t - λ_t a_{t-1} + λ_t b_t) =
  ∑_{t=0}^{T-1} λ_t b_t + ∑_{t=0}^{T-1} a_t + ∑_{t=0}^{T-2} (λ_t - λ_{t+1}) a_t +
  λ_{T-1} a_{T-1} - λ_0 a_0`. -/
theorem sum_one_add_lam_sub_eq {T : ℕ} (hT : 0 < T) (lam a b : ℕ → ℝ) :
    (∑ t ∈ Finset.range T, ((1 + lam t) * a t - lam t * (if t = 0 then a 0 else a (t - 1)) +
        lam t * b t)) =
      (∑ t ∈ Finset.range T, lam t * b t) +
        (∑ t ∈ Finset.range T, a t) +
        (∑ t ∈ Finset.range (T - 1), (lam t - lam (t + 1)) * a t) +
        lam (T - 1) * a (T - 1) -
        lam 0 * a 0 := by
  cases T with
  | zero => exact absurd hT (Nat.lt_irrefl 0)
  | succ k => exact sum_one_add_lam_sub_succ k lam a b

/-- Pathwise telescoping identity for `∑_{t=0}^{T-1} imaDelta` along `imaPathX` and
`imaPathXPrev` (`0 < T`), including the boundary term
`- lam 0 * (empiricalRisk f x₀ - empiricalRisk f xStar)`. -/
theorem sum_imaDelta_eq
    {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] {n : ℕ}
    (M : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ) (g : Fin n → H → H)
    (lam : ℕ → ℝ) (idx : ℕ → Fin n) (x₀ xStar : H) {T : ℕ} (hT : 0 < T) :
    (∑ t ∈ Finset.range T,
        imaDelta f g xStar (lam t)
          (imaPathX M f ℓ g lam idx x₀ t)
          (imaPathXPrev M f ℓ g lam idx x₀ t)) =
      (∑ t ∈ Finset.range T,
          lam t * subgradBregmanDiv (empiricalRisk f)
            (avgSubgrad g (imaPathX M f ℓ g lam idx x₀ t))
            (imaPathXPrev M f ℓ g lam idx x₀ t)
            (imaPathX M f ℓ g lam idx x₀ t)) +
        (∑ t ∈ Finset.range T,
          (empiricalRisk f (imaPathX M f ℓ g lam idx x₀ t) - empiricalRisk f xStar)) +
        (∑ t ∈ Finset.range (T - 1),
          (lam t - lam (t + 1)) *
            (empiricalRisk f (imaPathX M f ℓ g lam idx x₀ t) - empiricalRisk f xStar)) +
        lam (T - 1) *
          (empiricalRisk f (imaPathX M f ℓ g lam idx x₀ (T - 1)) - empiricalRisk f xStar) -
        lam 0 * (empiricalRisk f x₀ - empiricalRisk f xStar) := by
  let a : ℕ → ℝ := fun t ↦ empiricalRisk f (imaPathX M f ℓ g lam idx x₀ t) - empiricalRisk f xStar
  let b : ℕ → ℝ := fun t ↦
    subgradBregmanDiv (empiricalRisk f) (avgSubgrad g (imaPathX M f ℓ g lam idx x₀ t))
      (imaPathXPrev M f ℓ g lam idx x₀ t) (imaPathX M f ℓ g lam idx x₀ t)
  have hprev : ∀ t : ℕ,
      empiricalRisk f (imaPathXPrev M f ℓ g lam idx x₀ t) - empiricalRisk f xStar =
        if t = 0 then a 0 else a (t - 1) := fun t ↦ by cases t <;> simp [a]
  have hlhs : (∑ t ∈ Finset.range T,
      imaDelta f g xStar (lam t)
        (imaPathX M f ℓ g lam idx x₀ t) (imaPathXPrev M f ℓ g lam idx x₀ t)) =
      ∑ t ∈ Finset.range T,
        ((1 + lam t) * a t - lam t * (if t = 0 then a 0 else a (t - 1)) + lam t * b t) :=
    Finset.sum_congr rfl fun t _ ↦ by rw [imaDelta_def, hprev t]
  rw [hlhs, sum_one_add_lam_sub_eq hT lam a b]
  simp [a, b]

private lemma sum_integral_imaDelta_eq
    {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] {n : ℕ} [NeZero n]
    (M : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ) (g : Fin n → H → H)
    (lam : ℕ → ℝ) {ξ : ℕ → Ω → Fin n} (hξ_meas : ∀ s, Measurable (ξ s))
    (x₀ xStar : H) {T : ℕ} (hT : 0 < T) :
    (∑ t ∈ Finset.range T,
        ∫ ω, imaDelta f g xStar (lam t)
          (imaIterX M f ℓ g lam ξ x₀ t ω)
          (imaIterXPrev M f ℓ g lam ξ x₀ t ω) ∂μ) =
      (∑ t ∈ Finset.range T,
          lam t * ∫ ω, subgradBregmanDiv (empiricalRisk f)
            (avgSubgrad g (imaIterX M f ℓ g lam ξ x₀ t ω))
            (imaIterXPrev M f ℓ g lam ξ x₀ t ω)
            (imaIterX M f ℓ g lam ξ x₀ t ω) ∂μ) +
        (∑ t ∈ Finset.range T,
          ∫ ω, (empiricalRisk f (imaIterX M f ℓ g lam ξ x₀ t ω) - empiricalRisk f xStar) ∂μ) +
        (∑ t ∈ Finset.range (T - 1),
          (lam t - lam (t + 1)) *
            ∫ ω, (empiricalRisk f (imaIterX M f ℓ g lam ξ x₀ t ω) - empiricalRisk f xStar) ∂μ) +
        lam (T - 1) *
          (∫ ω, (empiricalRisk f (imaIterX M f ℓ g lam ξ x₀ (T - 1) ω) -
            empiricalRisk f xStar) ∂μ) -
        lam 0 * (empiricalRisk f x₀ - empiricalRisk f xStar) := by
  let a : ℕ → ℝ := fun t ↦
    ∫ ω, (empiricalRisk f (imaIterX M f ℓ g lam ξ x₀ t ω) - empiricalRisk f xStar) ∂μ
  let b : ℕ → ℝ := fun t ↦
    ∫ ω, subgradBregmanDiv (empiricalRisk f)
      (avgSubgrad g (imaIterX M f ℓ g lam ξ x₀ t ω))
      (imaIterXPrev M f ℓ g lam ξ x₀ t ω)
      (imaIterX M f ℓ g lam ξ x₀ t ω) ∂μ
  have ha0 : a 0 = empiricalRisk f x₀ - empiricalRisk f xStar := by
    simp only [a, imaIterX_zero, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hterm : ∀ t : ℕ,
      ∫ ω, imaDelta f g xStar (lam t)
          (imaIterX M f ℓ g lam ξ x₀ t ω) (imaIterXPrev M f ℓ g lam ξ x₀ t ω) ∂μ =
        (1 + lam t) * a t - lam t * (if t = 0 then a 0 else a (t - 1)) + lam t * b t := by
    intro t
    have hint_x : Integrable
        (fun ω ↦ empiricalRisk f (imaIterX M f ℓ g lam ξ x₀ t ω) - empiricalRisk f xStar) μ :=
      integrable_imaIter_triple M f ℓ g lam hξ_meas x₀ t
        fun x _ _ ↦ empiricalRisk f x - empiricalRisk f xStar
    have hint_xp : Integrable
        (fun ω ↦ empiricalRisk f (imaIterXPrev M f ℓ g lam ξ x₀ t ω) - empiricalRisk f xStar) μ :=
      integrable_imaIter_triple M f ℓ g lam hξ_meas x₀ t
        fun _ xp _ ↦ empiricalRisk f xp - empiricalRisk f xStar
    have hint_b : Integrable
        (fun ω ↦ subgradBregmanDiv (empiricalRisk f)
          (avgSubgrad g (imaIterX M f ℓ g lam ξ x₀ t ω))
          (imaIterXPrev M f ℓ g lam ξ x₀ t ω)
          (imaIterX M f ℓ g lam ξ x₀ t ω)) μ :=
      integrable_imaIter_triple M f ℓ g lam hξ_meas x₀ t
        fun x xp _ ↦ subgradBregmanDiv (empiricalRisk f) (avgSubgrad g x) xp x
    have hint_sub : Integrable
        (fun ω ↦ (1 + lam t) *
            (empiricalRisk f (imaIterX M f ℓ g lam ξ x₀ t ω) - empiricalRisk f xStar) -
          lam t *
            (empiricalRisk f (imaIterXPrev M f ℓ g lam ξ x₀ t ω) - empiricalRisk f xStar)) μ :=
      (hint_x.const_mul _).sub (hint_xp.const_mul _)
    have hprev_eq :
        ∫ ω, (empiricalRisk f (imaIterXPrev M f ℓ g lam ξ x₀ t ω) - empiricalRisk f xStar) ∂μ =
          if t = 0 then a 0 else a (t - 1) := by cases t <;> simp [a]
    simp_rw [imaDelta_def]
    rw [integral_add hint_sub (hint_b.const_mul _),
      integral_sub (hint_x.const_mul _) (hint_xp.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, hprev_eq]
  simp_rw [hterm]
  rw [sum_one_add_lam_sub_eq hT lam a b, ha0]

end Telescoping

/-! ### Repaired Cesàro + Bregman convergence guarantees for safeguarded IMA -/

section CesaroConvergence

private lemma integrable_sum_range {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : ℕ → Ω → ℝ} (hF : ∀ t, Integrable (F t) μ) :
    ∀ K : ℕ, Integrable (fun ω ↦ ∑ t ∈ Finset.range K, F t ω) μ ∧
      (∫ ω, (∑ t ∈ Finset.range K, F t ω) ∂μ) = ∑ t ∈ Finset.range K, ∫ ω, F t ω ∂μ
  | 0 => by simp
  | k + 1 => by
    obtain ⟨hint_k, heq_k⟩ := integrable_sum_range hF k
    simp only [Finset.sum_range_succ]
    exact ⟨hint_k.add (hF k), by rw [integral_add hint_k (hF k), heq_k]⟩

private lemma integral_empiricalRisk_cesaro_le_avg
    {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] {n : ℕ} [NeZero n]
    {f : Fin n → H → ℝ} {ℓ : Fin n → ℝ} {g : Fin n → H → H}
    {xStar : H} {M : ℝ} {lam : ℕ → ℝ} {ξ : ℕ → Ω → Fin n} (x₀ : H) {T : ℕ}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hξ_meas : ∀ s, Measurable (ξ s))
    (hT : 0 < T) :
    ∫ ω, (empiricalRisk f (iterateAvg (fun t ↦ imaIterX M f ℓ g lam ξ x₀ t ω) T) -
        empiricalRisk f xStar) ∂μ ≤
      (∑ t ∈ Finset.range T,
        ∫ ω, (empiricalRisk f (imaIterX M f ℓ g lam ξ x₀ t ω) - empiricalRisk f xStar) ∂μ) / T := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hint_lhs : Integrable
      (fun ω ↦ empiricalRisk f (iterateAvg (fun t ↦ imaIterX M f ℓ g lam ξ x₀ t ω) T) -
        empiricalRisk f xStar) μ := by
    have heq : (fun ω ↦ empiricalRisk f (iterateAvg (fun t ↦ imaIterX M f ℓ g lam ξ x₀ t ω) T) -
        empiricalRisk f xStar) =
        fun ω ↦ empiricalRisk f (iterateAvg
          (fun t ↦ imaPathX M f ℓ g lam (extendFinPrefix (fun s : Fin T ↦ ξ s ω) 0) x₀ t) T) -
          empiricalRisk f xStar := by
      ext ω; congr 2; rw [iterateAvg_def, iterateAvg_def]; congr 1
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [imaIterX_def]
      exact imaPathX_congr M f ℓ g lam x₀ fun s hs ↦
        (extendFinPrefix_lt (fun r : Fin T ↦ ξ r ω) 0 (lt_trans hs (Finset.mem_range.mp ht))).symm
    rw [heq]
    exact integrable_comp_finPrefix hξ_meas fun w ↦
      empiricalRisk f (iterateAvg (fun t ↦ imaPathX M f ℓ g lam (extendFinPrefix w 0) x₀ t) T) -
        empiricalRisk f xStar
  obtain ⟨hint_sum, hsum_int⟩ := integrable_sum_range (μ := μ)
    (F := fun t ω ↦ empiricalRisk f (imaIterX M f ℓ g lam ξ x₀ t ω) - empiricalRisk f xStar)
    (fun t ↦ integrable_imaIter_triple M f ℓ g lam hξ_meas x₀ t
      fun x _ _ ↦ empiricalRisk f x - empiricalRisk f xStar) T
  refine (integral_mono hint_lhs (hint_sum.div_const T) fun ω ↦ ?_).trans_eq ?_
  · have hj := empiricalRisk_iterateAvg_le hf_conv (fun t ↦ imaIterX M f ℓ g lam ξ x₀ t ω) hT
    have hconst : (∑ t ∈ Finset.range T,
        (empiricalRisk f (imaIterX M f ℓ g lam ξ x₀ t ω) - empiricalRisk f xStar)) / T =
        (∑ t ∈ Finset.range T, empiricalRisk f (imaIterX M f ℓ g lam ξ x₀ t ω)) / T -
          empiricalRisk f xStar := by
      rw [Finset.sum_sub_distrib, sub_div, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_div_cancel_left₀ _ hT_pos.ne']
    linarith
  · rw [integral_div, hsum_int]

private lemma cesaro_add_bregman_le_of_sum_low
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] {n : ℕ} [NeZero n]
    {f : Fin n → H → ℝ} {ℓ : Fin n → ℝ} {g : Fin n → H → H}
    {xStar : H} {G M C : ℝ} {lam : ℕ → ℝ} {ξ : ℕ → Ω → Fin n} (x₀ : H) {T : ℕ}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hf_lip : ∀ i u v, |f i u - f i v| ≤ G * ‖u - v‖)
    (hℓ : ∀ i u, ℓ i ≤ f i u)
    (hg : ∀ i u, g i u ∈ hilbertSubdiff (f i) u)
    (hlam_gt : ∀ k, -1 < lam (k + 1))
    (hM : 0 < M)
    (hξ_meas : ∀ s, Measurable (ξ s))
    (hξ_indep : ProbabilityTheory.iIndepFun ξ μ)
    (hξ_unif : ∀ s (i : Fin n), μ (ξ s ⁻¹' {i}) = (n : ℝ≥0∞)⁻¹)
    (hT : 0 < T)
    (hsum_low :
      (∑ t ∈ Finset.range T,
          ∫ ω, (empiricalRisk f (imaIterX M f ℓ g lam ξ x₀ t ω) - empiricalRisk f xStar) ∂μ) +
        (∑ t ∈ Finset.range T,
          lam t * ∫ ω, subgradBregmanDiv (empiricalRisk f)
            (avgSubgrad g (imaIterX M f ℓ g lam ξ x₀ t ω))
            (imaIterXPrev M f ℓ g lam ξ x₀ t ω)
            (imaIterX M f ℓ g lam ξ x₀ t ω) ∂μ) - C ≤
      ∑ t ∈ Finset.range T,
        ∫ ω, imaDelta f g xStar (lam t)
          (imaIterX M f ℓ g lam ξ x₀ t ω) (imaIterXPrev M f ℓ g lam ξ x₀ t ω) ∂μ) :
    (∫ ω, (empiricalRisk f (iterateAvg (fun t ↦ imaIterX M f ℓ g lam ξ x₀ t ω) T) -
        empiricalRisk f xStar) ∂μ) +
      (∑ t ∈ Finset.range T, (lam t / T) *
        ∫ ω, subgradBregmanDiv (empiricalRisk f)
          (avgSubgrad g (imaIterX M f ℓ g lam ξ x₀ t ω))
          (imaIterXPrev M f ℓ g lam ξ x₀ t ω)
          (imaIterX M f ℓ g lam ξ x₀ t ω) ∂μ) ≤
      Real.sqrt (max (G ^ 2) M) * ‖x₀ - xStar‖ / Real.sqrt T + C / T +
        Real.sqrt (max (G ^ 2) M / M) * spsVariance f ℓ xStar := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hpos := posPart_avg_integral_imaDelta_le (μ := μ) (lam := lam) (xStar := xStar) x₀
    hf_lip hℓ hg hlam_gt hM hξ_meas hξ_indep hξ_unif hT
  have hdiv := (div_le_div_of_nonneg_right hsum_low hT_pos.le).trans
    ((le_max_left _ 0).trans hpos)
  have hdiv_rw :
      ((∑ t ∈ Finset.range T,
          ∫ ω, (empiricalRisk f (imaIterX M f ℓ g lam ξ x₀ t ω) - empiricalRisk f xStar) ∂μ) +
        (∑ t ∈ Finset.range T,
          lam t * ∫ ω, subgradBregmanDiv (empiricalRisk f)
            (avgSubgrad g (imaIterX M f ℓ g lam ξ x₀ t ω))
            (imaIterXPrev M f ℓ g lam ξ x₀ t ω)
            (imaIterX M f ℓ g lam ξ x₀ t ω) ∂μ) - C) / T =
      (∑ t ∈ Finset.range T,
          ∫ ω, (empiricalRisk f (imaIterX M f ℓ g lam ξ x₀ t ω) - empiricalRisk f xStar) ∂μ) / T +
        (∑ t ∈ Finset.range T, (lam t / T) *
          ∫ ω, subgradBregmanDiv (empiricalRisk f)
            (avgSubgrad g (imaIterX M f ℓ g lam ξ x₀ t ω))
            (imaIterXPrev M f ℓ g lam ξ x₀ t ω)
            (imaIterX M f ℓ g lam ξ x₀ t ω) ∂μ) - C / T := by
    rw [sub_div, add_div]
    congr 2
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun t _ ↦ by ring
  have hces := integral_empiricalRisk_cesaro_le_avg μ (M := M) (ℓ := ℓ) (g := g) (lam := lam)
    (xStar := xStar) x₀ hf_conv hξ_meas hT
  linarith

/-- **Safeguarded IMA Cesàro + Bregman convergence (repaired)**: for globally convex `G`-Lipschitz
components `f i` lower bounded by `ℓ i`, global minimizer `xStar` of `empiricalRisk f`, safeguard
`0 < M`, nonnegative nonincreasing momentum schedule `lam`, and i.i.d. uniform index draws `ξ` on
`Fin n`, the expected Cesàro suboptimality plus `(1 / T)`-weighted Bregman divergences is bounded by
`√(max (G ^ 2) M) ‖x₀ - xStar‖ / √T + lam 0 * (f(x₀) - f(xStar)) / T +
  √(max (G ^ 2) M / M) * spsVariance f ℓ xStar`. -/
theorem integral_empiricalRisk_imaIterX_cesaro_add_bregman_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {n : ℕ} [NeZero n]
    {f : Fin n → H → ℝ} {ℓ : Fin n → ℝ} {g : Fin n → H → H}
    {xStar : H} {G M : ℝ} {lam : ℕ → ℝ} {ξ : ℕ → Ω → Fin n} (x₀ : H) {T : ℕ}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hf_lip : ∀ i u v, |f i u - f i v| ≤ G * ‖u - v‖)
    (hℓ : ∀ i u, ℓ i ≤ f i u)
    (hxStar : IsMinOn (empiricalRisk f) Set.univ xStar)
    (hg : ∀ i u, g i u ∈ hilbertSubdiff (f i) u)
    (hM : 0 < M)
    (hlam_nonneg : ∀ t, 0 ≤ lam t)
    (hlam_anti : Antitone lam)
    (hξ_meas : ∀ s, Measurable (ξ s))
    (hξ_indep : ProbabilityTheory.iIndepFun ξ μ)
    (hξ_unif : ∀ s (i : Fin n), μ (ξ s ⁻¹' {i}) = (n : ℝ≥0∞)⁻¹)
    (hT : 0 < T) :
    (∫ ω, (empiricalRisk f (iterateAvg (fun t ↦ imaIterX M f ℓ g lam ξ x₀ t ω) T) -
        empiricalRisk f xStar) ∂μ) +
      (∑ t ∈ Finset.range T, (lam t / T) *
        ∫ ω, subgradBregmanDiv (empiricalRisk f)
          (avgSubgrad g (imaIterX M f ℓ g lam ξ x₀ t ω))
          (imaIterXPrev M f ℓ g lam ξ x₀ t ω)
          (imaIterX M f ℓ g lam ξ x₀ t ω) ∂μ) ≤
      Real.sqrt (max (G ^ 2) M) * ‖x₀ - xStar‖ / Real.sqrt T +
        lam 0 * (empiricalRisk f x₀ - empiricalRisk f xStar) / T +
        Real.sqrt (max (G ^ 2) M / M) * spsVariance f ℓ xStar := by
  refine cesaro_add_bregman_le_of_sum_low μ x₀ hf_conv hf_lip hℓ hg
    (fun k ↦ by linarith [hlam_nonneg (k + 1)]) hM hξ_meas hξ_indep hξ_unif hT ?_
  have htele := sum_integral_imaDelta_eq μ M f ℓ g lam hξ_meas x₀ xStar hT
  have ha_nn : ∀ t : ℕ,
      0 ≤ ∫ ω, (empiricalRisk f (imaIterX M f ℓ g lam ξ x₀ t ω) - empiricalRisk f xStar) ∂μ :=
    fun t ↦ integral_nonneg fun ω ↦ sub_nonneg.mpr (hxStar (Set.mem_univ _))
  have hmid_nn : 0 ≤ ∑ t ∈ Finset.range (T - 1),
      (lam t - lam (t + 1)) *
        ∫ ω, (empiricalRisk f (imaIterX M f ℓ g lam ξ x₀ t ω) - empiricalRisk f xStar) ∂μ :=
    Finset.sum_nonneg fun t _ ↦
      mul_nonneg (sub_nonneg.mpr (hlam_anti (Nat.le_succ t))) (ha_nn t)
  have hlast_nn : 0 ≤ lam (T - 1) *
      (∫ ω, (empiricalRisk f (imaIterX M f ℓ g lam ξ x₀ (T - 1) ω) -
        empiricalRisk f xStar) ∂μ) :=
    mul_nonneg (hlam_nonneg (T - 1)) (ha_nn (T - 1))
  linarith

/-- **Safeguarded IMA Cesàro + Bregman convergence under `(λ_t)_{t > 0}` nonincreasing**: for any
nonnegative schedule `lam` that is antitone on `Set.Ioi 0` (without requiring `lam 0 = 0` or
`lam 1 ≤ lam 0`), the initial telescoping terms yield at most the `O(1 / T)` initial-gap boundary
term `lam 1 * (empiricalRisk f x₀ - empiricalRisk f xStar) / T`. -/
theorem integral_empiricalRisk_imaIterX_cesaro_add_bregman_le_of_antitoneOn_pos
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {n : ℕ} [NeZero n]
    {f : Fin n → H → ℝ} {ℓ : Fin n → ℝ} {g : Fin n → H → H}
    {xStar : H} {G M : ℝ} {lam : ℕ → ℝ} {ξ : ℕ → Ω → Fin n} (x₀ : H) {T : ℕ}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hf_lip : ∀ i u v, |f i u - f i v| ≤ G * ‖u - v‖)
    (hℓ : ∀ i u, ℓ i ≤ f i u)
    (hxStar : IsMinOn (empiricalRisk f) Set.univ xStar)
    (hg : ∀ i u, g i u ∈ hilbertSubdiff (f i) u)
    (hM : 0 < M)
    (hlam_nonneg : ∀ t, 0 ≤ lam t)
    (hlam_anti_pos : AntitoneOn lam (Set.Ioi 0))
    (hξ_meas : ∀ s, Measurable (ξ s))
    (hξ_indep : ProbabilityTheory.iIndepFun ξ μ)
    (hξ_unif : ∀ s (i : Fin n), μ (ξ s ⁻¹' {i}) = (n : ℝ≥0∞)⁻¹)
    (hT : 0 < T) :
    (∫ ω, (empiricalRisk f (iterateAvg (fun t ↦ imaIterX M f ℓ g lam ξ x₀ t ω) T) -
        empiricalRisk f xStar) ∂μ) +
      (∑ t ∈ Finset.range T, (lam t / T) *
        ∫ ω, subgradBregmanDiv (empiricalRisk f)
          (avgSubgrad g (imaIterX M f ℓ g lam ξ x₀ t ω))
          (imaIterXPrev M f ℓ g lam ξ x₀ t ω)
          (imaIterX M f ℓ g lam ξ x₀ t ω) ∂μ) ≤
      Real.sqrt (max (G ^ 2) M) * ‖x₀ - xStar‖ / Real.sqrt T +
        lam 1 * (empiricalRisk f x₀ - empiricalRisk f xStar) / T +
        Real.sqrt (max (G ^ 2) M / M) * spsVariance f ℓ xStar := by
  refine cesaro_add_bregman_le_of_sum_low μ x₀ hf_conv hf_lip hℓ hg
    (fun k ↦ by linarith [hlam_nonneg (k + 1)]) hM hξ_meas hξ_indep hξ_unif hT ?_
  have htele := sum_integral_imaDelta_eq μ M f ℓ g lam hξ_meas x₀ xStar hT
  have ha_nn : ∀ t : ℕ,
      0 ≤ ∫ ω, (empiricalRisk f (imaIterX M f ℓ g lam ξ x₀ t ω) - empiricalRisk f xStar) ∂μ :=
    fun t ↦ integral_nonneg fun ω ↦ sub_nonneg.mpr (hxStar (Set.mem_univ _))
  have ha0 : ∫ ω, (empiricalRisk f (imaIterX M f ℓ g lam ξ x₀ 0 ω) - empiricalRisk f xStar) ∂μ =
      empiricalRisk f x₀ - empiricalRisk f xStar := by
    simp only [imaIterX_zero, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hx0_nn : 0 ≤ empiricalRisk f x₀ - empiricalRisk f xStar :=
    sub_nonneg.mpr (hxStar (Set.mem_univ x₀))
  have htail_low :
      -lam 1 * (empiricalRisk f x₀ - empiricalRisk f xStar) ≤
        (∑ t ∈ Finset.range (T - 1), (lam t - lam (t + 1)) *
            ∫ ω, (empiricalRisk f (imaIterX M f ℓ g lam ξ x₀ t ω) - empiricalRisk f xStar) ∂μ) +
          lam (T - 1) * (∫ ω, (empiricalRisk f (imaIterX M f ℓ g lam ξ x₀ (T - 1) ω) -
              empiricalRisk f xStar) ∂μ) -
          lam 0 * (empiricalRisk f x₀ - empiricalRisk f xStar) := by
    cases T - 1 with
    | zero =>
      rw [Finset.range_zero, Finset.sum_empty, zero_add, ha0, sub_self]
      nlinarith [hlam_nonneg 1]
    | succ m =>
      rw [Finset.sum_range_succ', Nat.zero_add, ha0]
      have hrest_nn : 0 ≤ ∑ s ∈ Finset.range m,
          (lam (s + 1) - lam (s + 2)) *
            ∫ ω, (empiricalRisk f (imaIterX M f ℓ g lam ξ x₀ (s + 1) ω) -
              empiricalRisk f xStar) ∂μ :=
        Finset.sum_nonneg fun s _ ↦ mul_nonneg (sub_nonneg.mpr
          (hlam_anti_pos (Nat.succ_pos s) (Nat.succ_pos (s + 1)) (Nat.le_succ (s + 1))))
          (ha_nn (s + 1))
      have hlast_nn := mul_nonneg (hlam_nonneg (m + 1)) (ha_nn (m + 1))
      linarith
  linarith

/-- When `lam t = 0` for every `t`, the initial boundary term and Bregman sum vanish, recovering
the momentum-free safeguarded SPS Cesàro suboptimality bound. -/
theorem integral_empiricalRisk_imaIterX_cesaro_le_of_lam_eq_zero
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {n : ℕ} [NeZero n]
    {f : Fin n → H → ℝ} {ℓ : Fin n → ℝ} {g : Fin n → H → H}
    {xStar : H} {G M : ℝ} {lam : ℕ → ℝ} {ξ : ℕ → Ω → Fin n} (x₀ : H) {T : ℕ}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hf_lip : ∀ i u v, |f i u - f i v| ≤ G * ‖u - v‖)
    (hℓ : ∀ i u, ℓ i ≤ f i u)
    (hxStar : IsMinOn (empiricalRisk f) Set.univ xStar)
    (hg : ∀ i u, g i u ∈ hilbertSubdiff (f i) u)
    (hM : 0 < M)
    (hlam : ∀ t, lam t = 0)
    (hξ_meas : ∀ s, Measurable (ξ s))
    (hξ_indep : ProbabilityTheory.iIndepFun ξ μ)
    (hξ_unif : ∀ s (i : Fin n), μ (ξ s ⁻¹' {i}) = (n : ℝ≥0∞)⁻¹)
    (hT : 0 < T) :
    (∫ ω, (empiricalRisk f (iterateAvg (fun t ↦ imaIterX M f ℓ g lam ξ x₀ t ω) T) -
        empiricalRisk f xStar) ∂μ) ≤
      Real.sqrt (max (G ^ 2) M) * ‖x₀ - xStar‖ / Real.sqrt T +
        Real.sqrt (max (G ^ 2) M / M) * spsVariance f ℓ xStar := by
  have hmain := integral_empiricalRisk_imaIterX_cesaro_add_bregman_le
    (μ := μ) (lam := lam) (xStar := xStar) x₀
    hf_conv hf_lip hℓ hxStar hg hM (fun t ↦ by rw [hlam t])
    (fun a b _ ↦ by rw [hlam a, hlam b]) hξ_meas hξ_indep hξ_unif hT
  have hb0 : (∑ t ∈ Finset.range T, (lam t / T) *
      ∫ ω, subgradBregmanDiv (empiricalRisk f)
        (avgSubgrad g (imaIterX M f ℓ g lam ξ x₀ t ω))
        (imaIterXPrev M f ℓ g lam ξ x₀ t ω)
        (imaIterX M f ℓ g lam ξ x₀ t ω) ∂μ) = 0 :=
    Finset.sum_eq_zero fun t _ ↦ by rw [hlam t]; ring
  have hc0 : lam 0 * (empiricalRisk f x₀ - empiricalRisk f xStar) / T = 0 := by
    rw [hlam 0]; ring
  linarith

/-- On `EuclideanSpace ℝ (Fin d)`, global convexity of each `f i` automatically provides a valid
subgradient oracle `g` satisfying the repaired safeguarded IMA Cesàro + Bregman bound. -/
theorem exists_subgrad_euclidean_imaIterX_cesaro_add_bregman_le
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {n : ℕ} [NeZero n]
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {ℓ : Fin n → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} {G M : ℝ} {lam : ℕ → ℝ} {ξ : ℕ → Ω → Fin n}
    (x₀ : EuclideanSpace ℝ (Fin d)) {T : ℕ}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hf_lip : ∀ i u v, |f i u - f i v| ≤ G * ‖u - v‖)
    (hℓ : ∀ i u, ℓ i ≤ f i u)
    (hxStar : IsMinOn (empiricalRisk f) Set.univ xStar)
    (hM : 0 < M)
    (hlam_nonneg : ∀ t, 0 ≤ lam t)
    (hlam_anti : Antitone lam)
    (hξ_meas : ∀ s, Measurable (ξ s))
    (hξ_indep : ProbabilityTheory.iIndepFun ξ μ)
    (hξ_unif : ∀ s (i : Fin n), μ (ξ s ⁻¹' {i}) = (n : ℝ≥0∞)⁻¹)
    (hT : 0 < T) :
    ∃ g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      (∀ i u, g i u ∈ hilbertSubdiff (f i) u) ∧
      (∫ ω, (empiricalRisk f (iterateAvg (fun t ↦ imaIterX M f ℓ g lam ξ x₀ t ω) T) -
          empiricalRisk f xStar) ∂μ) +
        (∑ t ∈ Finset.range T, (lam t / T) *
          ∫ ω, subgradBregmanDiv (empiricalRisk f)
            (avgSubgrad g (imaIterX M f ℓ g lam ξ x₀ t ω))
            (imaIterXPrev M f ℓ g lam ξ x₀ t ω)
            (imaIterX M f ℓ g lam ξ x₀ t ω) ∂μ) ≤
        Real.sqrt (max (G ^ 2) M) * ‖x₀ - xStar‖ / Real.sqrt T +
          lam 0 * (empiricalRisk f x₀ - empiricalRisk f xStar) / T +
          Real.sqrt (max (G ^ 2) M / M) * spsVariance f ℓ xStar := by
  obtain ⟨g, hg⟩ := exists_hilbertSubdiff_selection hf_conv
  exact ⟨g, hg, integral_empiricalRisk_imaIterX_cesaro_add_bregman_le x₀
    hf_conv hf_lip hℓ hxStar hg hM hlam_nonneg hlam_anti hξ_meas hξ_indep hξ_unif hT⟩

end CesaroConvergence

/-! ### Standing-assumption-compliant counterexamples for the omitted boundary term -/

section BoundaryTermCounterexamples

private noncomputable def e20 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1

private lemma norm_e20 : ‖e20‖ = 1 := by simp [e20]

private lemma e20_ne_zero : e20 ≠ 0 := fun h0 ↦ by
  have hn := norm_e20; rw [h0, norm_zero] at hn; norm_num at hn

private noncomputable def errLoss : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
  fun i x ↦ if i = 0 then ‖x‖ + 1 / 100 else ‖x‖

private noncomputable def errSubgrad :
    Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun _ x ↦ if x = 0 then 0 else ‖x‖⁻¹ • x

private lemma normSubgrad2_mem_hilbertSubdiff (x : EuclideanSpace ℝ (Fin 2)) :
    (if x = 0 then (0 : EuclideanSpace ℝ (Fin 2)) else ‖x‖⁻¹ • x) ∈
      hilbertSubdiff (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖) x := by
  rw [mem_hilbertSubdiff_iff]; intro y
  split_ifs with hx
  · subst hx; simp [norm_nonneg]
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [inner_sub_right, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hself : ‖x‖⁻¹ * ‖x‖ ^ 2 = ‖x‖ := by field_simp [hx_pos.ne']
    have hle : ‖x‖⁻¹ * ⟪x, y⟫_ℝ ≤ ‖y‖ :=
      (mul_le_mul_of_nonneg_left (real_inner_le_norm x y) (inv_nonneg.mpr hx_pos.le)).trans_eq
        (inv_mul_cancel_left₀ hx_pos.ne' ‖y‖)
    linarith

private lemma errLoss_not_differentiable : ∀ i, ¬ Differentiable ℝ (errLoss i) := by
  intro i hd
  fin_cases i
  · have hnorm : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖) = fun x ↦ errLoss 0 x - 1 / 100 := by
      ext x; change ‖x‖ = (‖x‖ + 1 / 100) - 1 / 100; ring
    have hd0 : DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖) 0 := by
      rw [hnorm]; exact (hd 0).sub_const (1 / 100)
    exact not_differentiableAt_norm_zero (EuclideanSpace ℝ (Fin 2)) hd0
  · exact not_differentiableAt_norm_zero (EuclideanSpace ℝ (Fin 2)) (hd 0)

private lemma errLoss_props :
    (∀ i, ConvexOn ℝ Set.univ (errLoss i)) ∧
      (∀ i u v, |errLoss i u - errLoss i v| ≤ (1 : ℝ) * ‖u - v‖) ∧
      (∀ i u, (0 : ℝ) ≤ errLoss i u) ∧
      IsMinOn (empiricalRisk errLoss) Set.univ (0 : EuclideanSpace ℝ (Fin 2)) ∧
      (∀ i u, errSubgrad i u ∈ hilbertSubdiff (errLoss i) u) ∧
      0 < spsVariance errLoss (fun _ ↦ 0) (0 : EuclideanSpace ℝ (Fin 2)) := by
  have herisk : ∀ x : EuclideanSpace ℝ (Fin 2),
      empiricalRisk errLoss x = ‖x‖ + 1 / 200 := fun x ↦ by
    rw [empiricalRisk_def, Fin.sum_univ_two]
    change ((‖x‖ + 1 / 100) + ‖x‖) / 2 = ‖x‖ + 1 / 200; ring
  refine ⟨fun i ↦ ?_, fun i u v ↦ ?_, fun i u ↦ ?_, isMinOn_iff.mpr fun x _ ↦ ?_,
    fun i u ↦ ?_, ?_⟩
  · fin_cases i
    · exact convexOn_univ_norm.add (convexOn_const (1 / 100) convex_univ)
    · exact convexOn_univ_norm
  · fin_cases i
    · change |(‖u‖ + 1 / 100) - (‖v‖ + 1 / 100)| ≤ 1 * ‖u - v‖
      rw [add_sub_add_right_eq_sub, one_mul]; exact abs_norm_sub_norm_le u v
    · change |‖u‖ - ‖v‖| ≤ 1 * ‖u - v‖; rw [one_mul]; exact abs_norm_sub_norm_le u v
  · fin_cases i <;> [exact add_nonneg (norm_nonneg u) (by norm_num); exact norm_nonneg u]
  · rw [herisk, herisk, norm_zero]; linarith [norm_nonneg x]
  · fin_cases i
    · change (if u = 0 then 0 else ‖u‖⁻¹ • u) ∈
        hilbertSubdiff (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ + 1 / 100) u
      rw [mem_hilbertSubdiff_add_const_iff]; exact normSubgrad2_mem_hilbertSubdiff u
    · exact normSubgrad2_mem_hilbertSubdiff u
  · rw [spsVariance_def, Fin.sum_univ_two]; refine Real.sqrt_pos.mpr ?_
    change 0 < ((‖(0 : EuclideanSpace ℝ (Fin 2))‖ + 1 / 100 - 0) ^ 2 +
      (‖(0 : EuclideanSpace ℝ (Fin 2))‖ - 0) ^ 2) / 2
    rw [norm_zero]; norm_num

private lemma printed_rhs_lt_of_lam1_eq_nine {lam : ℕ → ℝ}
    (hlam_nn : ∀ t, 0 ≤ lam t) (hlam1 : lam 1 = 9) :
    Real.sqrt (max ((1 : ℝ) ^ 2) 1) * ‖e20 - 0‖ / Real.sqrt (2 : ℕ) +
        Real.sqrt (max ((1 : ℝ) ^ 2) 1 / 1) * spsVariance errLoss (fun _ ↦ 0) 0 <
      (∫ ω, (empiricalRisk errLoss
          (iterateAvg (fun t ↦ imaIterX 1 errLoss (fun _ ↦ 0) errSubgrad lam
            (fun s ω' ↦ ω' s) e20 t ω) 2) -
          empiricalRisk errLoss 0) ∂uniformSampleMeasure 2) +
        (∑ t ∈ Finset.range 2, (lam t / (2 : ℕ)) *
          ∫ ω, subgradBregmanDiv (empiricalRisk errLoss)
            (avgSubgrad errSubgrad (imaIterX 1 errLoss (fun _ ↦ 0) errSubgrad lam
              (fun s ω' ↦ ω' s) e20 t ω))
            (imaIterXPrev 1 errLoss (fun _ ↦ 0) errSubgrad lam (fun s ω' ↦ ω' s) e20 t ω)
            (imaIterX 1 errLoss (fun _ ↦ 0) errSubgrad lam (fun s ω' ↦ ω' s) e20 t ω)
            ∂uniformSampleMeasure 2) := by
  have herisk : ∀ x : EuclideanSpace ℝ (Fin 2),
      empiricalRisk errLoss x = ‖x‖ + 1 / 200 := fun x ↦ by
    rw [empiricalRisk_def, Fin.sum_univ_two]
    change ((‖x‖ + 1 / 100) + ‖x‖) / 2 = ‖x‖ + 1 / 200; ring
  have hg0 : ∀ i : Fin 2, errSubgrad i e20 = e20 := fun _ ↦ by
    simp [errSubgrad, e20_ne_zero, norm_e20]
  have hpath1 : ∀ idx : ℕ → Fin 2,
      empiricalRisk errLoss
        (iterateAvg (fun t ↦ imaPathX 1 errLoss (fun _ ↦ 0) errSubgrad lam idx e20 t) 2) -
        empiricalRisk errLoss 0 =
      if idx 0 = 0 then 1899 / 2000 else 19 / 20 := by
    intro idx
    rw [herisk, herisk, norm_zero, add_sub_add_right_eq_sub, sub_zero, iterateAvg_def,
      Finset.sum_range_succ, Finset.sum_range_one, imaPathX_zero, imaPathX_succ, imaPathX_zero,
      imaPathZ_succ, imaPathZ_zero, imaPathX_zero, imaPathXPrev_zero, hg0 (idx 0), hlam1,
      imaSpsSafeStepsize_def, sub_self, inner_zero_right, mul_zero, add_zero, sub_zero, norm_e20]
    match idx 0 with
    | 0 =>
      have hf0 : errLoss 0 e20 = 101 / 100 := by
        change ‖e20‖ + 1 / 100 = 101 / 100; rw [norm_e20]; norm_num
      have hsc : max (101 / 100 : ℝ) 0 / max ((1 : ℝ) ^ 2) 1 = 101 / 100 := by norm_num
      have hvec : ((2 : ℕ) : ℝ)⁻¹ • (e20 + (((9 : ℝ) / (9 + 1)) • e20 +
          ((1 : ℝ) / (9 + 1)) • (e20 - (101 / 100 : ℝ) • e20))) = (1899 / 2000 : ℝ) • e20 := by
        push_cast; module
      rw [hf0, hsc, hvec, norm_smul, norm_e20, mul_one, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      rfl
    | 1 =>
      have hsc : max (1 : ℝ) 0 / max ((1 : ℝ) ^ 2) 1 = 1 := by norm_num
      have hvec : ((2 : ℕ) : ℝ)⁻¹ • (e20 + (((9 : ℝ) / (9 + 1)) • e20 +
          ((1 : ℝ) / (9 + 1)) • (e20 - (1 : ℝ) • e20))) = (19 / 20 : ℝ) • e20 := by
        push_cast; module
      rw [show errLoss 1 e20 = 1 from norm_e20, hsc, hvec, norm_smul, norm_e20, mul_one,
        Real.norm_eq_abs, abs_of_pos (by norm_num)]
      rfl
  let F₁ : (Fin 1 → Fin 2) → ℝ := fun w ↦ if w 0 = 0 then 1899 / 2000 else 19 / 20
  have hint_eq :
      (∫ ω, (empiricalRisk errLoss (iterateAvg (fun t ↦ imaIterX 1 errLoss (fun _ ↦ 0)
          errSubgrad lam (fun s ω' ↦ ω' s) e20 t ω) 2) - empiricalRisk errLoss 0)
        ∂uniformSampleMeasure 2) = ∫ ω, F₁ (fun s : Fin 1 ↦ ω s) ∂uniformSampleMeasure 2 :=
    integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
      simpa only [imaIterX_def, F₁, Fin.val_zero] using hpath1 (fun s ↦ ω s))
  have hces_val :
      ∫ ω, F₁ (fun s : Fin 1 ↦ ω s) ∂uniformSampleMeasure 2 = 3799 / 4000 := by
    rw [integral_comp_finPrefix_eq_avg (measurable_sampleCoord 2) (iIndepFun_sampleCoord 2)
      (uniformSampleMeasure_coord_singleton 2) F₁,
      ← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp, Fin.sum_univ_two]
    simp only [F₁, Equiv.funUnique_symm_apply, Fin.isValue]; norm_num
  have hbreg_nn : 0 ≤ ∑ t ∈ Finset.range 2, (lam t / (2 : ℕ)) *
      ∫ ω, subgradBregmanDiv (empiricalRisk errLoss)
        (avgSubgrad errSubgrad (imaIterX 1 errLoss (fun _ ↦ 0) errSubgrad lam
          (fun s ω' ↦ ω' s) e20 t ω))
        (imaIterXPrev 1 errLoss (fun _ ↦ 0) errSubgrad lam (fun s ω' ↦ ω' s) e20 t ω)
        (imaIterX 1 errLoss (fun _ ↦ 0) errSubgrad lam (fun s ω' ↦ ω' s) e20 t ω)
        ∂uniformSampleMeasure 2 :=
    Finset.sum_nonneg fun t _ ↦ mul_nonneg (div_nonneg (hlam_nn t) (by positivity))
      (integral_nonneg fun _ ↦ subgradBregmanDiv_nonneg_of_mem_hilbertSubdiff
        (avgSubgrad_mem_hilbertSubdiff fun i ↦ errLoss_props.2.2.2.2.1 i _))
  have hrhs1 : Real.sqrt (max ((1 : ℝ) ^ 2) 1) * ‖e20 - 0‖ / Real.sqrt (2 : ℕ) < 3 / 4 := by
    rw [sub_zero, norm_e20, show max ((1 : ℝ) ^ 2) 1 = 1 by norm_num, Real.sqrt_one, one_mul,
      Nat.cast_ofNat, div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    have hsq2 : (4 / 3 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 3)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hrhs2 :
      Real.sqrt (max ((1 : ℝ) ^ 2) 1 / 1) * spsVariance errLoss (fun _ ↦ 0) 0 ≤ 1 / 100 := by
    rw [show max ((1 : ℝ) ^ 2) 1 / 1 = 1 by norm_num, Real.sqrt_one, one_mul, spsVariance_def,
      Fin.sum_univ_two, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 100)]
    refine Real.sqrt_le_sqrt ?_
    change ((‖(0 : EuclideanSpace ℝ (Fin 2))‖ + 1 / 100 - 0) ^ 2 +
      (‖(0 : EuclideanSpace ℝ (Fin 2))‖ - 0) ^ 2) / 2 ≤ (1 / 100) ^ 2
    rw [norm_zero]; norm_num
  linarith

/-- **Counterexample to the printed Cesàro IMA bound under constant momentum `λ_t = 9`**:
on `EuclideanSpace ℝ (Fin 2)` with `n = 2`, canonical uniform sample space
`uniformSampleMeasure 2`, `M = 1`, `G = 1`, `T = 2`, `x₀ = e₀ ≠ xStar = 0`, `ℓ = 0`, strictly
non-interpolated non-differentiable convex `1`-Lipschitz losses `f 0 x = ‖x‖ + 1 / 100` and
`f 1 x = ‖x‖`, valid subgradient oracle `g`, and constant schedule `lam = fun _ ↦ 9`, every
standing and local hypothesis holds while omitting `+ lam 0 * (f(x₀) - f(xStar)) / T` fails. -/
theorem not_printed_thm_ima_M_lip_const_lam :
    let μ := uniformSampleMeasure 2
    let ξ : ℕ → (ℕ → Fin 2) → Fin 2 := fun t ω ↦ ω t
    let f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun i x ↦ if i = 0 then ‖x‖ + 1 / 100 else ‖x‖
    let ℓ : Fin 2 → ℝ := fun _ ↦ 0
    let g : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ x ↦ if x = 0 then 0 else ‖x‖⁻¹ • x
    let xStar : EuclideanSpace ℝ (Fin 2) := 0
    let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let G : ℝ := 1
    let M : ℝ := 1
    let lam : ℕ → ℝ := fun _ ↦ 9
    let T : ℕ := 2
    (∀ i, ConvexOn ℝ Set.univ (f i)) ∧ (∀ i u v, |f i u - f i v| ≤ G * ‖u - v‖) ∧
      (∀ i, ¬ Differentiable ℝ (f i)) ∧ (∀ i u, ℓ i ≤ f i u) ∧
      IsMinOn (empiricalRisk f) Set.univ xStar ∧ (∀ i u, g i u ∈ hilbertSubdiff (f i) u) ∧
      0 < G ∧ 0 < M ∧ x₀ ≠ xStar ∧ 0 < spsVariance f ℓ xStar ∧
      (∀ t, 0 ≤ lam t) ∧ Antitone lam ∧
      (∀ s, Measurable (ξ s)) ∧ ProbabilityTheory.iIndepFun ξ μ ∧
      (∀ s (i : Fin 2), μ (ξ s ⁻¹' {i}) = (2 : ℝ≥0∞)⁻¹) ∧ 0 < T ∧
      Real.sqrt (max (G ^ 2) M) * ‖x₀ - xStar‖ / Real.sqrt T +
          Real.sqrt (max (G ^ 2) M / M) * spsVariance f ℓ xStar <
        (∫ ω, (empiricalRisk f (iterateAvg (fun t ↦ imaIterX M f ℓ g lam ξ x₀ t ω) T) -
            empiricalRisk f xStar) ∂μ) +
          (∑ t ∈ Finset.range T, (lam t / T) *
            ∫ ω, subgradBregmanDiv (empiricalRisk f)
              (avgSubgrad g (imaIterX M f ℓ g lam ξ x₀ t ω))
              (imaIterXPrev M f ℓ g lam ξ x₀ t ω)
              (imaIterX M f ℓ g lam ξ x₀ t ω) ∂μ) := by
  obtain ⟨hc, hl, hnn, hmin, hg, hvar⟩ := errLoss_props
  exact ⟨hc, hl, errLoss_not_differentiable, hnn, hmin, hg, zero_lt_one, zero_lt_one,
    e20_ne_zero, hvar, fun _ ↦ by norm_num, antitone_const, measurable_sampleCoord 2,
    iIndepFun_sampleCoord 2, uniformSampleMeasure_coord_singleton 2, Nat.succ_pos 1,
    printed_rhs_lt_of_lam1_eq_nine (lam := fun _ ↦ 9) (fun _ ↦ by norm_num) rfl⟩

/-- **Counterexample to the printed Cesàro IMA bound under `(λ_t)_{t > 0}` nonincreasing with
`λ_0 = 0`**: on the same non-interpolated non-differentiable convex `1`-Lipschitz problem on
`EuclideanSpace ℝ (Fin 2)` with `lam = fun t ↦ if t = 0 then 0 else 9`, omitting
`+ lam 1 * (f(x₀) - f(xStar)) / T` strictly violates the printed bound (`RHS_printed < LHS`). -/
theorem not_printed_thm_ima_M_lip_pos_subseq :
    let μ := uniformSampleMeasure 2
    let ξ : ℕ → (ℕ → Fin 2) → Fin 2 := fun t ω ↦ ω t
    let f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun i x ↦ if i = 0 then ‖x‖ + 1 / 100 else ‖x‖
    let ℓ : Fin 2 → ℝ := fun _ ↦ 0
    let g : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ x ↦ if x = 0 then 0 else ‖x‖⁻¹ • x
    let xStar : EuclideanSpace ℝ (Fin 2) := 0
    let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let G : ℝ := 1
    let M : ℝ := 1
    let lam : ℕ → ℝ := fun t ↦ if t = 0 then 0 else 9
    let T : ℕ := 2
    (∀ i, ConvexOn ℝ Set.univ (f i)) ∧ (∀ i u v, |f i u - f i v| ≤ G * ‖u - v‖) ∧
      (∀ i, ¬ Differentiable ℝ (f i)) ∧ (∀ i u, ℓ i ≤ f i u) ∧
      IsMinOn (empiricalRisk f) Set.univ xStar ∧ (∀ i u, g i u ∈ hilbertSubdiff (f i) u) ∧
      0 < G ∧ 0 < M ∧ x₀ ≠ xStar ∧ 0 < spsVariance f ℓ xStar ∧
      lam 0 = 0 ∧ (∀ t, 0 ≤ lam t) ∧ AntitoneOn lam (Set.Ioi 0) ∧
      (∀ s, Measurable (ξ s)) ∧ ProbabilityTheory.iIndepFun ξ μ ∧
      (∀ s (i : Fin 2), μ (ξ s ⁻¹' {i}) = (2 : ℝ≥0∞)⁻¹) ∧ 0 < T ∧
      Real.sqrt (max (G ^ 2) M) * ‖x₀ - xStar‖ / Real.sqrt T +
          Real.sqrt (max (G ^ 2) M / M) * spsVariance f ℓ xStar <
        (∫ ω, (empiricalRisk f (iterateAvg (fun t ↦ imaIterX M f ℓ g lam ξ x₀ t ω) T) -
            empiricalRisk f xStar) ∂μ) +
          (∑ t ∈ Finset.range T, (lam t / T) *
            ∫ ω, subgradBregmanDiv (empiricalRisk f)
              (avgSubgrad g (imaIterX M f ℓ g lam ξ x₀ t ω))
              (imaIterXPrev M f ℓ g lam ξ x₀ t ω)
              (imaIterX M f ℓ g lam ξ x₀ t ω) ∂μ) := by
  obtain ⟨hc, hl, hnn, hmin, hg, hvar⟩ := errLoss_props
  exact ⟨hc, hl, errLoss_not_differentiable, hnn, hmin, hg, zero_lt_one, zero_lt_one,
    e20_ne_zero, hvar, rfl, fun t ↦ by dsimp only; split_ifs <;> norm_num,
    fun a ha b hb _ ↦ by simp [Nat.pos_iff_ne_zero.mp ha, Nat.pos_iff_ne_zero.mp hb],
    measurable_sampleCoord 2, iIndepFun_sampleCoord 2, uniformSampleMeasure_coord_singleton 2,
    Nat.succ_pos 1, printed_rhs_lt_of_lam1_eq_nine (lam := fun t ↦ if t = 0 then 0 else 9)
      (fun t ↦ by split_ifs <;> norm_num) (by simp)⟩

/-- **Counterexample to the printed Cesàro IMA bound under strictly decreasing momentum**: on the
same non-interpolated non-differentiable convex `1`-Lipschitz problem on `EuclideanSpace ℝ (Fin 2)`
with `lam = fun t ↦ 18 / (t + 1)` (`∀ t, 0 < lam t` and `StrictAnti lam`, so `lam 1 = 9`),
omitting `+ lam 0 * (f(x₀) - f(xStar)) / T` strictly violates the printed bound. -/
theorem not_printed_thm_ima_M_lip_strictAnti :
    let f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun i x ↦ if i = 0 then ‖x‖ + 1 / 100 else ‖x‖
    let g : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ x ↦ if x = 0 then 0 else ‖x‖⁻¹ • x
    let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let lam : ℕ → ℝ := fun t ↦ 18 / (t + 1)
    (∀ i, ConvexOn ℝ Set.univ (f i)) ∧ (∀ i u v, |f i u - f i v| ≤ (1 : ℝ) * ‖u - v‖) ∧
      (∀ i, ¬ Differentiable ℝ (f i)) ∧ (∀ i u, (0 : ℝ) ≤ f i u) ∧
      IsMinOn (empiricalRisk f) Set.univ (0 : EuclideanSpace ℝ (Fin 2)) ∧
      (∀ i u, g i u ∈ hilbertSubdiff (f i) u) ∧ (0 : ℝ) < 1 ∧ x₀ ≠ 0 ∧
      0 < spsVariance f (fun _ ↦ 0) 0 ∧ (∀ t, 0 < lam t) ∧ StrictAnti lam ∧
      (∀ s, Measurable (fun ω : ℕ → Fin 2 ↦ ω s)) ∧
      ProbabilityTheory.iIndepFun (fun t (ω : ℕ → Fin 2) ↦ ω t) (uniformSampleMeasure 2) ∧
      (∀ s (i : Fin 2), uniformSampleMeasure 2 ((fun ω ↦ ω s) ⁻¹' {i}) = (2 : ℝ≥0∞)⁻¹) ∧
      (0 : ℕ) < 2 ∧
      Real.sqrt (max ((1 : ℝ) ^ 2) 1) * ‖x₀ - 0‖ / Real.sqrt (2 : ℕ) +
          Real.sqrt (max ((1 : ℝ) ^ 2) 1 / 1) * spsVariance f (fun _ ↦ 0) 0 <
        (∫ ω, (empiricalRisk f (iterateAvg (fun t ↦ imaIterX 1 f (fun _ ↦ 0) g lam
            (fun s ω' ↦ ω' s) x₀ t ω) 2) - empiricalRisk f 0) ∂uniformSampleMeasure 2) +
          (∑ t ∈ Finset.range 2, (lam t / (2 : ℕ)) *
            ∫ ω, subgradBregmanDiv (empiricalRisk f)
              (avgSubgrad g (imaIterX 1 f (fun _ ↦ 0) g lam (fun s ω' ↦ ω' s) x₀ t ω))
              (imaIterXPrev 1 f (fun _ ↦ 0) g lam (fun s ω' ↦ ω' s) x₀ t ω)
              (imaIterX 1 f (fun _ ↦ 0) g lam (fun s ω' ↦ ω' s) x₀ t ω)
              ∂uniformSampleMeasure 2) := by
  have hpos : ∀ t : ℕ, 0 < (18 : ℝ) / (t + 1) := fun t ↦ by positivity
  have hanti : StrictAnti (fun t : ℕ ↦ (18 : ℝ) / (t + 1)) := fun _ _ h ↦
    div_lt_div_of_pos_left (by norm_num) (by positivity)
      (by exact_mod_cast Nat.add_lt_add_right h 1)
  obtain ⟨hc, hl, hnn, hmin, hg, hvar⟩ := errLoss_props
  exact ⟨hc, hl, errLoss_not_differentiable, hnn, hmin, hg, zero_lt_one, e20_ne_zero,
    hvar, hpos, hanti, measurable_sampleCoord 2, iIndepFun_sampleCoord 2,
    uniformSampleMeasure_coord_singleton 2, Nat.succ_pos 1,
    printed_rhs_lt_of_lam1_eq_nine (lam := fun t ↦ 18 / (t + 1))
      (fun t ↦ (hpos t).le) (by norm_num)⟩

end BoundaryTermCounterexamples

/-! ### Last-iterate convergence of safeguarded IMA (`λ_t = t`) -/

section LastIterateConvergence

/-- **Safeguarded IMA last-iterate + Bregman convergence**: with linear momentum schedule
`lam = fun t : ℕ ↦ (t : ℝ)`, for `G`-Lipschitz components `f i` lower bounded by `ℓ i` with
subgradient oracle `g`, global minimizer `xStar` of `empiricalRisk f`, safeguard `0 < M`, and
i.i.d. uniform index draws `ξ` on `Fin n` (`0 < T`), the expected suboptimality of the last iterate
`x^{T-1}` plus `(1 / T) * ∑_{t=0}^{T-1} t * 𝔼[B_f(x^{t-1}, x^t)]` satisfies the exact
`O(1 / √T + σ²)` bound
`√(max (G ^ 2) M) ‖x₀ - xStar‖ / √T + √(max (G ^ 2) M / M) * spsVariance f ℓ xStar`. -/
theorem integral_empiricalRisk_imaIterX_last_add_bregman_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {n : ℕ} [NeZero n]
    {f : Fin n → H → ℝ} {ℓ : Fin n → ℝ} {g : Fin n → H → H}
    {xStar : H} {G M : ℝ} {ξ : ℕ → Ω → Fin n} (x₀ : H) {T : ℕ}
    (hf_lip : ∀ i u v, |f i u - f i v| ≤ G * ‖u - v‖)
    (hℓ : ∀ i u, ℓ i ≤ f i u)
    (hxStar : IsMinOn (empiricalRisk f) Set.univ xStar)
    (hg : ∀ i u, g i u ∈ hilbertSubdiff (f i) u)
    (hM : 0 < M)
    (hξ_meas : ∀ s, Measurable (ξ s))
    (hξ_indep : ProbabilityTheory.iIndepFun ξ μ)
    (hξ_unif : ∀ s (i : Fin n), μ (ξ s ⁻¹' {i}) = (n : ℝ≥0∞)⁻¹)
    (hT : 0 < T) :
    (∫ ω, (empiricalRisk f
        (imaIterX M f ℓ g (fun t : ℕ ↦ (t : ℝ)) ξ x₀ (T - 1) ω) -
        empiricalRisk f xStar) ∂μ) +
      (1 / (T : ℝ)) * (∑ t ∈ Finset.range T, (t : ℝ) *
        ∫ ω, subgradBregmanDiv (empiricalRisk f)
          (avgSubgrad g (imaIterX M f ℓ g (fun s : ℕ ↦ (s : ℝ)) ξ x₀ t ω))
          (imaIterXPrev M f ℓ g (fun s : ℕ ↦ (s : ℝ)) ξ x₀ t ω)
          (imaIterX M f ℓ g (fun s : ℕ ↦ (s : ℝ)) ξ x₀ t ω) ∂μ) ≤
      Real.sqrt (max (G ^ 2) M) * ‖x₀ - xStar‖ / Real.sqrt T +
        Real.sqrt (max (G ^ 2) M / M) * spsVariance f ℓ xStar := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  let lam : ℕ → ℝ := fun t ↦ (t : ℝ)
  have hlam_gt : ∀ k, -1 < lam (k + 1) := fun k ↦ by
    dsimp only [lam]; linarith [Nat.cast_nonneg (α := ℝ) (k + 1)]
  have hpos := posPart_avg_integral_imaDelta_le (μ := μ) (lam := lam) (xStar := xStar) x₀
    hf_lip hℓ hg hlam_gt hM hξ_meas hξ_indep hξ_unif hT
  have htele := sum_integral_imaDelta_eq μ M f ℓ g lam hξ_meas x₀ xStar hT
  let a : ℕ → ℝ := fun t ↦
    ∫ ω, (empiricalRisk f (imaIterX M f ℓ g lam ξ x₀ t ω) - empiricalRisk f xStar) ∂μ
  let b : ℕ → ℝ := fun t ↦
    ∫ ω, subgradBregmanDiv (empiricalRisk f)
      (avgSubgrad g (imaIterX M f ℓ g lam ξ x₀ t ω))
      (imaIterXPrev M f ℓ g lam ξ x₀ t ω)
      (imaIterX M f ℓ g lam ξ x₀ t ω) ∂μ
  have hdiff : ∑ t ∈ Finset.range (T - 1), (lam t - lam (t + 1)) * a t =
      -(∑ t ∈ Finset.range (T - 1), a t) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [lam, Nat.cast_add, Nat.cast_one]; ring
  rcases Nat.exists_eq_succ_of_ne_zero hT.ne' with ⟨k, hk⟩
  have hsum_a : ∑ t ∈ Finset.range T, a t = (∑ t ∈ Finset.range (T - 1), a t) + a (T - 1) := by
    rw [hk, Nat.succ_sub_one]; exact Finset.sum_range_succ a k
  have hcast_T1 : 1 + ((T - 1 : ℕ) : ℝ) = (T : ℝ) := by
    rw [hk, Nat.succ_sub_one, Nat.cast_succ]; ring
  have hsum_eq :
      ∑ t ∈ Finset.range T,
        ∫ ω, imaDelta f g xStar (lam t)
          (imaIterX M f ℓ g lam ξ x₀ t ω) (imaIterXPrev M f ℓ g lam ξ x₀ t ω) ∂μ =
      (T : ℝ) * a (T - 1) + ∑ t ∈ Finset.range T, (t : ℝ) * b t := by
    dsimp only [a, b] at hdiff hsum_a ⊢
    rw [htele, hsum_a, hdiff]
    simp only [lam, Nat.cast_zero, zero_mul, sub_zero]
    rw [← hcast_T1]; ring
  have havg_eq :
      (∑ t ∈ Finset.range T,
        ∫ ω, imaDelta f g xStar (lam t)
          (imaIterX M f ℓ g lam ξ x₀ t ω) (imaIterXPrev M f ℓ g lam ξ x₀ t ω) ∂μ) / T =
      a (T - 1) + (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, (t : ℝ) * b t := by
    rw [hsum_eq, add_div, mul_div_cancel_left₀ _ hT_pos.ne', one_div_mul_eq_div]
  have ha_nn : 0 ≤ a (T - 1) :=
    integral_nonneg fun ω ↦ sub_nonneg.mpr (hxStar (Set.mem_univ _))
  have hb_nn : 0 ≤ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, (t : ℝ) * b t :=
    mul_nonneg (one_div_nonneg.mpr hT_pos.le) (Finset.sum_nonneg fun t _ ↦
      mul_nonneg (Nat.cast_nonneg t) (integral_nonneg fun _ ↦
        subgradBregmanDiv_nonneg_of_mem_hilbertSubdiff
          (avgSubgrad_mem_hilbertSubdiff fun i ↦ hg i _)))
  rw [havg_eq, max_eq_left (add_nonneg ha_nn hb_nn)] at hpos
  exact hpos

/-- Direct last-iterate expected suboptimality bound for safeguarded IMA (`λ_t = t`), obtained by
dropping the nonnegative Bregman divergence sum from
`integral_empiricalRisk_imaIterX_last_add_bregman_le`. -/
theorem integral_empiricalRisk_imaIterX_last_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {n : ℕ} [NeZero n]
    {f : Fin n → H → ℝ} {ℓ : Fin n → ℝ} {g : Fin n → H → H}
    {xStar : H} {G M : ℝ} {ξ : ℕ → Ω → Fin n} (x₀ : H) {T : ℕ}
    (hf_lip : ∀ i u v, |f i u - f i v| ≤ G * ‖u - v‖)
    (hℓ : ∀ i u, ℓ i ≤ f i u)
    (hxStar : IsMinOn (empiricalRisk f) Set.univ xStar)
    (hg : ∀ i u, g i u ∈ hilbertSubdiff (f i) u)
    (hM : 0 < M)
    (hξ_meas : ∀ s, Measurable (ξ s))
    (hξ_indep : ProbabilityTheory.iIndepFun ξ μ)
    (hξ_unif : ∀ s (i : Fin n), μ (ξ s ⁻¹' {i}) = (n : ℝ≥0∞)⁻¹)
    (hT : 0 < T) :
    (∫ ω, (empiricalRisk f
        (imaIterX M f ℓ g (fun t : ℕ ↦ (t : ℝ)) ξ x₀ (T - 1) ω) -
        empiricalRisk f xStar) ∂μ) ≤
      Real.sqrt (max (G ^ 2) M) * ‖x₀ - xStar‖ / Real.sqrt T +
        Real.sqrt (max (G ^ 2) M / M) * spsVariance f ℓ xStar := by
  have hmain := integral_empiricalRisk_imaIterX_last_add_bregman_le x₀
    hf_lip hℓ hxStar hg hM hξ_meas hξ_indep hξ_unif hT
  have hb_nn : 0 ≤ (1 / (T : ℝ)) * (∑ t ∈ Finset.range T, (t : ℝ) *
      ∫ ω, subgradBregmanDiv (empiricalRisk f)
        (avgSubgrad g (imaIterX M f ℓ g (fun s : ℕ ↦ (s : ℝ)) ξ x₀ t ω))
        (imaIterXPrev M f ℓ g (fun s : ℕ ↦ (s : ℝ)) ξ x₀ t ω)
        (imaIterX M f ℓ g (fun s : ℕ ↦ (s : ℝ)) ξ x₀ t ω) ∂μ) :=
    mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg T)) (Finset.sum_nonneg fun t _ ↦
      mul_nonneg (Nat.cast_nonneg t) (integral_nonneg fun _ ↦
        subgradBregmanDiv_nonneg_of_mem_hilbertSubdiff
          (avgSubgrad_mem_hilbertSubdiff fun i ↦ hg i _)))
  linarith

/-- On `EuclideanSpace ℝ (Fin d)`, global convexity of each `f i` automatically provides a valid
subgradient oracle `g` satisfying the safeguarded IMA last-iterate + Bregman bound. -/
theorem exists_subgrad_euclidean_imaIterX_last_add_bregman_le
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {n : ℕ} [NeZero n]
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {ℓ : Fin n → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} {G M : ℝ} {ξ : ℕ → Ω → Fin n}
    (x₀ : EuclideanSpace ℝ (Fin d)) {T : ℕ}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hf_lip : ∀ i u v, |f i u - f i v| ≤ G * ‖u - v‖)
    (hℓ : ∀ i u, ℓ i ≤ f i u)
    (hxStar : IsMinOn (empiricalRisk f) Set.univ xStar)
    (hM : 0 < M)
    (hξ_meas : ∀ s, Measurable (ξ s))
    (hξ_indep : ProbabilityTheory.iIndepFun ξ μ)
    (hξ_unif : ∀ s (i : Fin n), μ (ξ s ⁻¹' {i}) = (n : ℝ≥0∞)⁻¹)
    (hT : 0 < T) :
    ∃ g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      (∀ i u, g i u ∈ hilbertSubdiff (f i) u) ∧
      (∫ ω, (empiricalRisk f
          (imaIterX M f ℓ g (fun t : ℕ ↦ (t : ℝ)) ξ x₀ (T - 1) ω) -
          empiricalRisk f xStar) ∂μ) +
        (1 / (T : ℝ)) * (∑ t ∈ Finset.range T, (t : ℝ) *
          ∫ ω, subgradBregmanDiv (empiricalRisk f)
            (avgSubgrad g (imaIterX M f ℓ g (fun s : ℕ ↦ (s : ℝ)) ξ x₀ t ω))
            (imaIterXPrev M f ℓ g (fun s : ℕ ↦ (s : ℝ)) ξ x₀ t ω)
            (imaIterX M f ℓ g (fun s : ℕ ↦ (s : ℝ)) ξ x₀ t ω) ∂μ) ≤
        Real.sqrt (max (G ^ 2) M) * ‖x₀ - xStar‖ / Real.sqrt T +
          Real.sqrt (max (G ^ 2) M / M) * spsVariance f ℓ xStar := by
  obtain ⟨g, hg⟩ := exists_hilbertSubdiff_selection hf_conv
  exact ⟨g, hg, integral_empiricalRisk_imaIterX_last_add_bregman_le x₀
    hf_lip hℓ hxStar hg hM hξ_meas hξ_indep hξ_unif hT⟩

end LastIterateConvergence

end Papers.arxiv_2512_02342
