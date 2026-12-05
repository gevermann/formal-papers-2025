module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melanie Harms, Michael Herty, Chiara
   Segala, Eva Zerz, "Sparse control in microscopic and mean-field leader-follower models",
   arXiv:2503.14113, https://arxiv.org/abs/2503.14113. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_14113.MeanFieldDefs

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.ODE.Gronwall

/-!
# Sparse Control Lyapunov Decay for Microscopic and Mean-Field Leader-Follower Models

Lyapunov derivative decompositions, cross-moment and quadratic dissipation bounds, and exponential
decay theorems for the leader-follower model under sparse feedback control applied solely to the
leader population, in both the fully microscopic setting and the hybrid mean-field/microscopic
setting.

## Main declarations

- **Microscopic sparse control Lyapunov decay**:
  - `Papers.arxiv_2503_14113.hasDerivAt_followerLyapunov`
  - `Papers.arxiv_2503_14113.hasDerivAt_leaderLyapunov`
  - `Papers.arxiv_2503_14113.Q1_eq_neg_sum_sq`
  - `Papers.arxiv_2503_14113.Q1_nonpos`
  - `Papers.arxiv_2503_14113.Q2_const_kernel_eq`
  - `Papers.arxiv_2503_14113.Q3_eq_neg_sum_sq`
  - `Papers.arxiv_2503_14113.Q3_nonpos`
  - `Papers.arxiv_2503_14113.Q4_nonpos`
  - `Papers.arxiv_2503_14113.Q5_const_kernel_eq`
  - `Papers.arxiv_2503_14113.hasDerivAt_microSparseLyapunov_le_cross`
  - `Papers.arxiv_2503_14113.hasDerivAt_microSparseLyapunov_le_quad`
  - `Papers.arxiv_2503_14113.hasDerivAt_microSparseLyapunov_le_sharp`
  - `Papers.arxiv_2503_14113.prop_micro_sparse_control`
  - `Papers.arxiv_2503_14113.prop_micro_sparse_control_of_gain_interval`
  - `Papers.arxiv_2503_14113.microSparseLyapunov_le_mul_exp`
- **Mean-field sparse control Lyapunov decay**:
  - `Papers.arxiv_2503_14113.hasDerivAt_mfFollowerLyapunov`
  - `Papers.arxiv_2503_14113.hasDerivAt_mfFollowerLyapunov_const_kernel`
  - `Papers.arxiv_2503_14113.hasDerivAt_mfLeaderLyapunov`
  - `Papers.arxiv_2503_14113.hasDerivAt_mfLeaderLyapunov_const_kernel`
  - `Papers.arxiv_2503_14113.hasDerivAt_mfSparseLyapunov_le_cross`
  - `Papers.arxiv_2503_14113.hasDerivAt_mfSparseLyapunov_le_quad`
  - `Papers.arxiv_2503_14113.sq_firstMoment_sub_le_mass_mul_mfLyapunov`
  - `Papers.arxiv_2503_14113.prop_LF_MF`
  - `Papers.arxiv_2503_14113.prop_LF_MF_of_gain_interval`
  - `Papers.arxiv_2503_14113.mfSparseLyapunov_le_mul_exp`

## Source correspondence

Formalizes Section 4.2 of `main.tex`
(`arXiv:2503.14113`):
- Proposition 4.4: microscopic sparse-control Lyapunov
  derivative decomposition `Q_1 + \dots + Q_6`, cross-term inequality, and exponential decay
- Proposition 4.5: mean-field/microscopic sparse-control Lyapunov
  derivative decomposition `\tilde{Q}_1 + \dots + \tilde{Q}_6`, cross-term inequality, and
  exponential decay

## Formalization Notes

In Section 4.2 (`\label{prop:micro_sparse_control}` and `\label{prop:LF_MF}`), the source paper
deduces `d/dt (L^F + L^L) ≤ (4 \bar{p} - 2 |k|) u v` and then substitutes a Cauchy--Schwarz upper
bound on `u v` without reversing the inequality sign when `4 \bar{p} - 2 |k| < 0`. When `u` and
`v` have opposite signs and `|k| > 4 \bar{p} (1 + \rho^L / \rho^F)`, the total Lyapunov derivative
can be strictly positive. Retaining the leader feedback dissipation `-2 |k| v^2` and diagonal
coupling `-2 \bar{p} (\rho^L L^F + \rho^F L^L)` yields strict exponential decay under the sharp
quadratic condition `(2 \bar{p} - |k|)^2 \rho^F < 4 \bar{p} |k| \rho^L`.
-/

public section

noncomputable section

open scoped BigOperators
open Filter (Tendsto atBot atTop)
open MeasureTheory (Integrable volume)
open Metric (ball)

namespace Papers.arxiv_2503_14113

/-! ### 1. Shared quadratic dissipation estimate -/

section QuadraticDissipation

private def sparseDecayRate (pBar ρF ρL k : ℝ) : ℝ :=
  max (((2 * pBar - |k|) ^ 2 * ρF - 4 * pBar * |k| * ρL) / (2 * |k|)) (-2 * pBar * ρF)

private lemma sparseDecayRate_neg {pBar ρF ρL k : ℝ} (hp : 0 < pBar) (hρF : 0 < ρF)
    (hρL : 0 < ρL) (hk : k < 0)
    (hgain : (2 * pBar - |k|) ^ 2 * ρF < 4 * pBar * |k| * ρL) :
    sparseDecayRate pBar ρF ρL k < 0 := by
  rw [sparseDecayRate, max_lt_iff]
  have habs : 0 < |k| := abs_pos.mpr hk.ne
  have h4 : 0 < 4 * pBar * |k| * ρL := by positivity
  exact ⟨div_neg_of_neg_of_pos (by linarith [h4]) (by positivity), by nlinarith⟩

private lemma sparse_quadratic_form_le {pBar ρF ρL k LF LL u v : ℝ}
    (hLF : 0 ≤ LF) (hLL : 0 ≤ LL) (hu : u ^ 2 ≤ ρF * LF) (hk : k < 0) :
    -2 * pBar * ρL * LF - 2 * pBar * ρF * LL - 2 * |k| * v ^ 2 + (4 * pBar - 2 * |k|) * u * v ≤
      sparseDecayRate pBar ρF ρL k * (LF + LL) := by
  have habs : 0 < |k| := abs_pos.mpr hk.ne
  have h8k : 0 < 8 * |k| := by positivity
  have hsq : 0 ≤ ((4 * pBar - 2 * |k|) * u - 4 * |k| * v) ^ 2 / (8 * |k|) :=
    div_nonneg (sq_nonneg _) h8k.le
  have hcross :
      -2 * |k| * v ^ 2 + (4 * pBar - 2 * |k|) * u * v ≤
        ((4 * pBar - 2 * |k|) ^ 2 / (8 * |k|)) * u ^ 2 := by
    have hid :
        ((4 * pBar - 2 * |k|) ^ 2 / (8 * |k|)) * u ^ 2 + 2 * |k| * v ^ 2 -
            (4 * pBar - 2 * |k|) * u * v =
          ((4 * pBar - 2 * |k|) * u - 4 * |k| * v) ^ 2 / (8 * |k|) := by
      field_simp [habs.ne']
      ring
    linarith
  have hcoef_nonneg : 0 ≤ (4 * pBar - 2 * |k|) ^ 2 / (8 * |k|) :=
    div_nonneg (sq_nonneg _) h8k.le
  have hu_bound :
      ((4 * pBar - 2 * |k|) ^ 2 / (8 * |k|)) * u ^ 2 ≤
        ((4 * pBar - 2 * |k|) ^ 2 / (8 * |k|)) * (ρF * LF) :=
    mul_le_mul_of_nonneg_left hu hcoef_nonneg
  have h_alg :
      -2 * pBar * ρL * LF + ((4 * pBar - 2 * |k|) ^ 2 / (8 * |k|)) * (ρF * LF) =
        (((2 * pBar - |k|) ^ 2 * ρF - 4 * pBar * |k| * ρL) / (2 * |k|)) * LF := by
    field_simp [habs.ne']
    ring
  have h1 :
      (((2 * pBar - |k|) ^ 2 * ρF - 4 * pBar * |k| * ρL) / (2 * |k|)) * LF ≤
        sparseDecayRate pBar ρF ρL k * LF :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hLF
  have h2 : (-2 * pBar * ρF) * LL ≤ sparseDecayRate pBar ρF ρL k * LL :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hLL
  linarith

private lemma gain_condition_of_interval {pBar ρF ρL k : ℝ} (hp : 0 < pBar) (hρF : 0 < ρF)
    (hρL : 0 < ρL) (hk_low : 2 * pBar ≤ |k|)
    (hk_high : |k| < 2 * pBar * (1 + min 1 (ρL / ρF))) :
    (2 * pBar - |k|) ^ 2 * ρF < 4 * pBar * |k| * ρL := by
  have hd_nonneg : 0 ≤ |k| - 2 * pBar := by linarith
  have hd_lt1 : |k| - 2 * pBar < 2 * pBar := by
    have hmin : min 1 (ρL / ρF) ≤ 1 := min_le_left _ _
    nlinarith
  have hd_lt2 : |k| - 2 * pBar < 2 * pBar * (ρL / ρF) := by
    have hmin : min 1 (ρL / ρF) ≤ ρL / ρF := min_le_right _ _
    nlinarith
  have hsq_eq : (2 * pBar - |k|) ^ 2 * ρF = ((|k| - 2 * pBar) * ρF) * (|k| - 2 * pBar) := by
    ring
  have hstep1 : ((|k| - 2 * pBar) * ρF) * (|k| - 2 * pBar) < (2 * pBar * ρL) * |k| := by
    have hmul1 : (|k| - 2 * pBar) * ρF < 2 * pBar * ρL := by
      have h := mul_lt_mul_of_pos_right hd_lt2 hρF
      have hcancel : 2 * pBar * (ρL / ρF) * ρF = 2 * pBar * ρL := by
        field_simp [hρF.ne']
      linarith
    have hk_pos : 0 < |k| := by linarith
    have hd_lt_k : |k| - 2 * pBar < |k| := by linarith
    nlinarith [mul_pos hp hρL]
  nlinarith [mul_pos hp (mul_pos (by linarith : 0 < |k|) hρL)]

end QuadraticDissipation

/-! ### 2. Microscopic sparse control Lyapunov decay -/

section MicroSparseControl

private lemma two_mul_finset_sum_sub_mul_kernel {P : ℝ → ℝ → ℝ} (hP : IsSymmetricKernel P)
    {α : Type*} (S : Finset α) (y : α → ℝ) (c : ℝ) :
    2 * ∑ i ∈ S, ∑ j ∈ S, (y i - c) * P (y i) (y j) * (y j - y i) =
      -∑ i ∈ S, ∑ j ∈ S, P (y i) (y j) * (y j - y i) ^ 2 := by
  set T : ℝ := ∑ i ∈ S, ∑ j ∈ S, (y i - c) * P (y i) (y j) * (y j - y i)
  have hT_symm :
      T = ∑ i ∈ S, ∑ j ∈ S, (y j - c) * P (y i) (y j) * (y i - y j) := by
    calc T = ∑ j ∈ S, ∑ i ∈ S, (y i - c) * P (y i) (y j) * (y j - y i) := Finset.sum_comm
      _ = ∑ i ∈ S, ∑ j ∈ S, (y j - c) * P (y i) (y j) * (y i - y j) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hP.symm (y j) (y i)]
  calc 2 * T = T + T := two_mul T
    _ = (∑ i ∈ S, ∑ j ∈ S, (y i - c) * P (y i) (y j) * (y j - y i)) +
          ∑ i ∈ S, ∑ j ∈ S, (y j - c) * P (y i) (y j) * (y i - y j) := by
        nth_rw 2 [hT_symm]
    _ = ∑ i ∈ S, ∑ j ∈ S,
          ((y i - c) * P (y i) (y j) * (y j - y i) +
            (y j - c) * P (y i) (y j) * (y i - y j)) := by
        simp_rw [← Finset.sum_add_distrib]
    _ = ∑ i ∈ S, ∑ j ∈ S, -(P (y i) (y j) * (y j - y i) ^ 2) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring
    _ = -∑ i ∈ S, ∑ j ∈ S, P (y i) (y j) * (y j - y i) ^ 2 := by
        simp_rw [Finset.sum_neg_distrib]

/-- Exact time derivative `Q_1 + Q_2` of the microscopic follower Lyapunov functional
`followerLyapunov IF ωF c (x s)` along a microscopic leader-follower solution. -/
theorem hasDerivAt_followerLyapunov {P : ℝ → ℝ → ℝ} {α : Type*}
    {IF JL : Finset α} {ωF ωL k c : ℝ} {x : ℝ → α → ℝ}
    (hx : IsLeaderFollowerMicroSol P IF JL ωF ωL k c x) (t : ℝ) :
    HasDerivAt (fun s ↦ followerLyapunov IF ωF c (x s))
      (2 * ωF ^ 2 * ∑ i ∈ IF, ∑ j ∈ IF, (x t i - c) * P (x t i) (x t j) * (x t j - x t i) +
        2 * ωF * ωL *
          ∑ i ∈ IF, ∑ j ∈ JL, (x t i - c) * P (x t i) (x t j) * (x t j - x t i)) t := by
  have hcoord :
      ∀ i ∈ IF,
        HasDerivAt (fun s ↦ (x s i - c) ^ 2)
          (2 * (x t i - c) *
            (ωF * ∑ j ∈ IF, P (x t i) (x t j) * (x t j - x t i) +
              ωL * ∑ j ∈ JL, P (x t i) (x t j) * (x t j - x t i))) t := by
    intro i hi
    convert ((hx.hasDerivAt_follower t hi).sub_const c).fun_pow 2 using 1
    simp only [Nat.add_one_sub_one, pow_one]
    ring
  have hL :
      HasDerivAt (fun s ↦ followerLyapunov IF ωF c (x s))
        (ωF *
          ∑ i ∈ IF,
            2 * (x t i - c) *
              (ωF * ∑ j ∈ IF, P (x t i) (x t j) * (x t j - x t i) +
                ωL * ∑ j ∈ JL, P (x t i) (x t j) * (x t j - x t i))) t := by
    simpa only [followerLyapunov_def] using
      (HasDerivAt.fun_sum fun i hi ↦ hcoord i hi).const_mul ωF
  have hval :
      ωF *
          ∑ i ∈ IF,
            2 * (x t i - c) *
              (ωF * ∑ j ∈ IF, P (x t i) (x t j) * (x t j - x t i) +
                ωL * ∑ j ∈ JL, P (x t i) (x t j) * (x t j - x t i)) =
        2 * ωF ^ 2 * ∑ i ∈ IF, ∑ j ∈ IF, (x t i - c) * P (x t i) (x t j) * (x t j - x t i) +
          2 * ωF * ωL *
            ∑ i ∈ IF, ∑ j ∈ JL, (x t i - c) * P (x t i) (x t j) * (x t j - x t i) := by
    have hsplit :
        ∀ i ∈ IF,
          2 * (x t i - c) *
              (ωF * ∑ j ∈ IF, P (x t i) (x t j) * (x t j - x t i) +
                ωL * ∑ j ∈ JL, P (x t i) (x t j) * (x t j - x t i)) =
            (∑ j ∈ IF, 2 * ωF * ((x t i - c) * P (x t i) (x t j) * (x t j - x t i))) +
              ∑ j ∈ JL, 2 * ωL * ((x t i - c) * P (x t i) (x t j) * (x t j - x t i)) := by
      intro i _
      rw [mul_add, ← mul_assoc, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    simp only [← Finset.mul_sum]
    ring
  exact hval ▸ hL

/-- Exact time derivative `Q_3 + Q_4 + Q_5 + Q_6` of the microscopic leader Lyapunov functional
`leaderLyapunov JL ωL c (x s)` along a microscopic leader-follower solution. -/
theorem hasDerivAt_leaderLyapunov {P : ℝ → ℝ → ℝ} {α : Type*}
    {IF JL : Finset α} {ωF ωL k c : ℝ} {x : ℝ → α → ℝ}
    (hx : IsLeaderFollowerMicroSol P IF JL ωF ωL k c x) (t : ℝ) :
    HasDerivAt (fun s ↦ leaderLyapunov JL ωL c (x s))
      (2 * ωL ^ 2 * ∑ i ∈ JL, ∑ j ∈ JL, (x t i - c) * P (x t i) (x t j) * (x t j - x t i) +
        2 * ωL ^ 2 * k * (∑ i ∈ JL, (x t i - c)) ^ 2 +
        2 * ωL * ωF * ∑ i ∈ JL, ∑ j ∈ IF, (x t i - c) * P (x t i) (x t j) * (x t j - x t i) +
        2 * ωL * ωF * k * (∑ i ∈ JL, (x t i - c)) * (∑ j ∈ IF, (x t j - c))) t := by
  have hcoord :
      ∀ i ∈ JL,
        HasDerivAt (fun s ↦ (x s i - c) ^ 2)
          (2 * (x t i - c) *
            (ωF * ∑ j ∈ IF, P (x t i) (x t j) * (x t j - x t i) +
              ωL * ∑ j ∈ JL, P (x t i) (x t j) * (x t j - x t i) +
              k * (ωF * ∑ j ∈ IF, (x t j - c) + ωL * ∑ j ∈ JL, (x t j - c)))) t := by
    intro i hi
    convert ((hx.hasDerivAt_leader t hi).sub_const c).fun_pow 2 using 1
    simp only [Nat.add_one_sub_one, pow_one]
    ring
  have hL :
      HasDerivAt (fun s ↦ leaderLyapunov JL ωL c (x s))
        (ωL *
          ∑ i ∈ JL,
            2 * (x t i - c) *
              (ωF * ∑ j ∈ IF, P (x t i) (x t j) * (x t j - x t i) +
                ωL * ∑ j ∈ JL, P (x t i) (x t j) * (x t j - x t i) +
                k * (ωF * ∑ j ∈ IF, (x t j - c) + ωL * ∑ j ∈ JL, (x t j - c)))) t := by
    simpa only [leaderLyapunov_def] using
      (HasDerivAt.fun_sum fun i hi ↦ hcoord i hi).const_mul ωL
  have hval :
      ωL *
          ∑ i ∈ JL,
            2 * (x t i - c) *
              (ωF * ∑ j ∈ IF, P (x t i) (x t j) * (x t j - x t i) +
                ωL * ∑ j ∈ JL, P (x t i) (x t j) * (x t j - x t i) +
                k * (ωF * ∑ j ∈ IF, (x t j - c) + ωL * ∑ j ∈ JL, (x t j - c))) =
        2 * ωL ^ 2 * ∑ i ∈ JL, ∑ j ∈ JL, (x t i - c) * P (x t i) (x t j) * (x t j - x t i) +
          2 * ωL ^ 2 * k * (∑ i ∈ JL, (x t i - c)) ^ 2 +
          2 * ωL * ωF * ∑ i ∈ JL, ∑ j ∈ IF, (x t i - c) * P (x t i) (x t j) * (x t j - x t i) +
          2 * ωL * ωF * k * (∑ i ∈ JL, (x t i - c)) * (∑ j ∈ IF, (x t j - c)) := by
    have hsplit :
        ∀ i ∈ JL,
          2 * (x t i - c) *
              (ωF * ∑ j ∈ IF, P (x t i) (x t j) * (x t j - x t i) +
                ωL * ∑ j ∈ JL, P (x t i) (x t j) * (x t j - x t i) +
                k * (ωF * ∑ j ∈ IF, (x t j - c) + ωL * ∑ j ∈ JL, (x t j - c))) =
            ((2 * ωL * ∑ j ∈ JL, (x t i - c) * P (x t i) (x t j) * (x t j - x t i)) +
              2 * ωL * k * (x t i - c) * ∑ j ∈ JL, (x t j - c)) +
              ((2 * ωF * ∑ j ∈ IF, (x t i - c) * P (x t i) (x t j) * (x t j - x t i)) +
                2 * ωF * k * (x t i - c) * ∑ j ∈ IF, (x t j - c)) := by
      intro i _
      have h1 :
          2 * (x t i - c) * (ωL * ∑ j ∈ JL, P (x t i) (x t j) * (x t j - x t i)) =
            2 * ωL * ∑ j ∈ JL, (x t i - c) * P (x t i) (x t j) * (x t j - x t i) := by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      have h2 :
          2 * (x t i - c) * (ωF * ∑ j ∈ IF, P (x t i) (x t j) * (x t j - x t i)) =
            2 * ωF * ∑ j ∈ IF, (x t i - c) * P (x t i) (x t j) * (x t j - x t i) := by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      calc 2 * (x t i - c) *
              (ωF * ∑ j ∈ IF, P (x t i) (x t j) * (x t j - x t i) +
                ωL * ∑ j ∈ JL, P (x t i) (x t j) * (x t j - x t i) +
                k * (ωF * ∑ j ∈ IF, (x t j - c) + ωL * ∑ j ∈ JL, (x t j - c)))
          = 2 * (x t i - c) * (ωL * ∑ j ∈ JL, P (x t i) (x t j) * (x t j - x t i)) +
              2 * ωL * k * (x t i - c) * ∑ j ∈ JL, (x t j - c) +
              (2 * (x t i - c) * (ωF * ∑ j ∈ IF, P (x t i) (x t j) * (x t j - x t i)) +
                2 * ωF * k * (x t i - c) * ∑ j ∈ IF, (x t j - c)) := by ring
        _ = ((2 * ωL * ∑ j ∈ JL, (x t i - c) * P (x t i) (x t j) * (x t j - x t i)) +
              2 * ωL * k * (x t i - c) * ∑ j ∈ JL, (x t j - c)) +
              ((2 * ωF * ∑ j ∈ IF, (x t i - c) * P (x t i) (x t j) * (x t j - x t i)) +
                2 * ωF * k * (x t i - c) * ∑ j ∈ IF, (x t j - c)) := by
            rw [h1, h2]
    rw [Finset.sum_congr rfl hsplit]
    simp_rw [Finset.sum_add_distrib]
    have hsum1 :
        ∑ i ∈ JL, 2 * ωL * k * (x t i - c) * ∑ j ∈ JL, (x t j - c) =
          2 * ωL * k * (∑ i ∈ JL, (x t i - c)) ^ 2 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      ring
    have hsum2 :
        ∑ i ∈ JL, 2 * ωF * k * (x t i - c) * ∑ j ∈ IF, (x t j - c) =
          2 * ωF * k * (∑ i ∈ JL, (x t i - c)) * ∑ j ∈ IF, (x t j - c) := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [hsum1, hsum2]
    simp only [← Finset.mul_sum]
    ring
  exact hval ▸ hL

/-- Symmetrized quadratic form identity for the follower-follower interaction term `Q_1`. -/
theorem Q1_eq_neg_sum_sq {P : ℝ → ℝ → ℝ} (hP : IsSymmetricKernel P) {α : Type*}
    (IF : Finset α) (ωF c : ℝ) (y : α → ℝ) :
    2 * ωF ^ 2 * ∑ i ∈ IF, ∑ j ∈ IF, (y i - c) * P (y i) (y j) * (y j - y i) =
      -ωF ^ 2 * ∑ i ∈ IF, ∑ j ∈ IF, P (y i) (y j) * (y j - y i) ^ 2 := by
  calc 2 * ωF ^ 2 * ∑ i ∈ IF, ∑ j ∈ IF, (y i - c) * P (y i) (y j) * (y j - y i)
      = ωF ^ 2 * (2 * ∑ i ∈ IF, ∑ j ∈ IF, (y i - c) * P (y i) (y j) * (y j - y i)) := by ring
    _ = ωF ^ 2 * (-∑ i ∈ IF, ∑ j ∈ IF, P (y i) (y j) * (y j - y i) ^ 2) := by
        rw [two_mul_finset_sum_sub_mul_kernel hP IF y c]
    _ = -ωF ^ 2 * ∑ i ∈ IF, ∑ j ∈ IF, P (y i) (y j) * (y j - y i) ^ 2 := by ring

/-- Nonpositivity of `Q_1` under a symmetric, nonnegative interaction kernel `P`. -/
theorem Q1_nonpos {P : ℝ → ℝ → ℝ} (hPs : IsSymmetricKernel P) (hPp : IsPosOffDiagKernel P)
    {α : Type*} (IF : Finset α) (ωF c : ℝ) (y : α → ℝ) :
    2 * ωF ^ 2 * ∑ i ∈ IF, ∑ j ∈ IF, (y i - c) * P (y i) (y j) * (y j - y i) ≤ 0 := by
  rw [Q1_eq_neg_sum_sq hPs]
  have hsum : 0 ≤ ∑ i ∈ IF, ∑ j ∈ IF, P (y i) (y j) * (y j - y i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hPp.nonneg (y i) (y j)) (sq_nonneg _)
  nlinarith [sq_nonneg ωF]

/-- Exact constant-kernel decomposition of the follower-leader cross interaction term `Q_2`. -/
theorem Q2_const_kernel_eq {α : Type*} (IF JL : Finset α) (pBar ωF ωL c : ℝ) (y : α → ℝ) :
    2 * ωF * ωL * ∑ i ∈ IF, ∑ j ∈ JL, (y i - c) * pBar * (y j - y i) =
      2 * pBar * ωF * ωL * (∑ i ∈ IF, (y i - c)) * (∑ j ∈ JL, (y j - c)) -
        2 * pBar * ωF * ωL * (JL.card : ℝ) * ∑ i ∈ IF, (y i - c) ^ 2 := by
  have hterm :
      ∀ i ∈ IF, ∀ j ∈ JL,
        (y i - c) * pBar * (y j - y i) =
          pBar * (y i - c) * (y j - c) - pBar * (y i - c) ^ 2 := by
    intro i _ j _
    ring
  have hsum :
      ∑ i ∈ IF, ∑ j ∈ JL, (y i - c) * pBar * (y j - y i) =
        pBar * (∑ i ∈ IF, (y i - c)) * (∑ j ∈ JL, (y j - c)) -
          pBar * (JL.card : ℝ) * ∑ i ∈ IF, (y i - c) ^ 2 := by
    calc ∑ i ∈ IF, ∑ j ∈ JL, (y i - c) * pBar * (y j - y i)
        = ∑ i ∈ IF, ∑ j ∈ JL, (pBar * (y i - c) * (y j - c) - pBar * (y i - c) ^ 2) := by
          refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ hterm i hi j hj
      _ = (∑ i ∈ IF, ∑ j ∈ JL, pBar * (y i - c) * (y j - c)) -
            ∑ i ∈ IF, ∑ _j ∈ JL, pBar * (y i - c) ^ 2 := by
          simp_rw [Finset.sum_sub_distrib]
      _ = pBar * (∑ i ∈ IF, (y i - c)) * (∑ j ∈ JL, (y j - c)) -
            pBar * (JL.card : ℝ) * ∑ i ∈ IF, (y i - c) ^ 2 := by
          simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
          ring
  rw [hsum]
  ring

/-- Symmetrized quadratic form identity for the leader-leader interaction term `Q_3`. -/
theorem Q3_eq_neg_sum_sq {P : ℝ → ℝ → ℝ} (hP : IsSymmetricKernel P) {α : Type*}
    (JL : Finset α) (ωL c : ℝ) (y : α → ℝ) :
    2 * ωL ^ 2 * ∑ i ∈ JL, ∑ j ∈ JL, (y i - c) * P (y i) (y j) * (y j - y i) =
      -ωL ^ 2 * ∑ i ∈ JL, ∑ j ∈ JL, P (y i) (y j) * (y j - y i) ^ 2 :=
  Q1_eq_neg_sum_sq hP JL ωL c y

/-- Nonpositivity of `Q_3` under a symmetric, nonnegative interaction kernel `P`. -/
theorem Q3_nonpos {P : ℝ → ℝ → ℝ} (hPs : IsSymmetricKernel P) (hPp : IsPosOffDiagKernel P)
    {α : Type*} (JL : Finset α) (ωL c : ℝ) (y : α → ℝ) :
    2 * ωL ^ 2 * ∑ i ∈ JL, ∑ j ∈ JL, (y i - c) * P (y i) (y j) * (y j - y i) ≤ 0 :=
  Q1_nonpos hPs hPp JL ωL c y

/-- Nonpositivity of the leader feedback self-term `Q_4` when `k ≤ 0`. -/
theorem Q4_nonpos {α : Type*} (JL : Finset α) (ωL k c : ℝ) (hk : k ≤ 0) (y : α → ℝ) :
    2 * ωL ^ 2 * k * (∑ i ∈ JL, (y i - c)) ^ 2 ≤ 0 := by
  have h1 : 2 * ωL ^ 2 * k ≤ 0 := by nlinarith [sq_nonneg ωL]
  exact mul_nonpos_of_nonpos_of_nonneg h1 (sq_nonneg _)

/-- Exact constant-kernel decomposition of the leader-follower cross interaction term `Q_5`. -/
theorem Q5_const_kernel_eq {α : Type*} (IF JL : Finset α) (pBar ωF ωL c : ℝ) (y : α → ℝ) :
    2 * ωL * ωF * ∑ i ∈ JL, ∑ j ∈ IF, (y i - c) * pBar * (y j - y i) =
      2 * pBar * ωL * ωF * (∑ i ∈ JL, (y i - c)) * (∑ j ∈ IF, (y j - c)) -
        2 * pBar * ωL * ωF * (IF.card : ℝ) * ∑ i ∈ JL, (y i - c) ^ 2 :=
  Q2_const_kernel_eq JL IF pBar ωL ωF c y

/-- Quadratic upper bound on the derivative of the total microscopic sparse-control Lyapunov
functional `followerLyapunov + leaderLyapunov` for a constant kernel `P = fun _ _ ↦ pBar`,
retaining the diagonal coupling and leader feedback dissipation terms. -/
theorem hasDerivAt_microSparseLyapunov_le_quad {P : ℝ → ℝ → ℝ} (hPs : IsSymmetricKernel P)
    (hPp : IsPosOffDiagKernel P) {pBar : ℝ} (hPconst : P = fun _ _ ↦ pBar)
    {α : Type*} {IF JL : Finset α} {ωF ωL k c : ℝ} (hk : k ≤ 0)
    {x : ℝ → α → ℝ} (hx : IsLeaderFollowerMicroSol P IF JL ωF ωL k c x) (t : ℝ) :
    deriv (fun s ↦ followerLyapunov IF ωF c (x s) + leaderLyapunov JL ωL c (x s)) t ≤
      -2 * pBar * (ωL * (JL.card : ℝ)) * followerLyapunov IF ωF c (x t) -
        2 * pBar * (ωF * (IF.card : ℝ)) * leaderLyapunov JL ωL c (x t) -
        2 * |k| * (ωL * ∑ j ∈ JL, (x t j - c)) ^ 2 +
        (4 * pBar - 2 * |k|) * (ωF * ∑ i ∈ IF, (x t i - c)) * (ωL * ∑ j ∈ JL, (x t j - c)) := by
  have hderiv := (hasDerivAt_followerLyapunov hx t).fun_add (hasDerivAt_leaderLyapunov hx t)
  rw [hderiv.deriv]
  have hQ1 :
      2 * ωF ^ 2 * ∑ i ∈ IF, ∑ j ∈ IF, (x t i - c) * P (x t i) (x t j) * (x t j - x t i) ≤ 0 :=
    Q1_nonpos hPs hPp IF ωF c (x t)
  have hQ3 :
      2 * ωL ^ 2 * ∑ i ∈ JL, ∑ j ∈ JL, (x t i - c) * P (x t i) (x t j) * (x t j - x t i) ≤ 0 :=
    Q3_nonpos hPs hPp JL ωL c (x t)
  have hk_prod : ∀ u : ℝ, k * u = -(|k| * u) := fun u ↦ by
    rw [abs_of_nonpos hk]
    ring
  have hQ2 :
      2 * ωF * ωL * ∑ i ∈ IF, ∑ j ∈ JL, (x t i - c) * P (x t i) (x t j) * (x t j - x t i) =
        2 * pBar * ωF * ωL * (∑ i ∈ IF, (x t i - c)) * (∑ j ∈ JL, (x t j - c)) -
          2 * pBar * (ωL * (JL.card : ℝ)) * followerLyapunov IF ωF c (x t) := by
    simp only [hPconst]
    rw [Q2_const_kernel_eq, followerLyapunov_def]
    ring
  have hQ5 :
      2 * ωL * ωF * ∑ i ∈ JL, ∑ j ∈ IF, (x t i - c) * P (x t i) (x t j) * (x t j - x t i) =
        2 * pBar * ωL * ωF * (∑ i ∈ JL, (x t i - c)) * (∑ j ∈ IF, (x t j - c)) -
          2 * pBar * (ωF * (IF.card : ℝ)) * leaderLyapunov JL ωL c (x t) := by
    simp only [hPconst]
    rw [Q5_const_kernel_eq, leaderLyapunov_def]
    ring
  have hQ46 :
      2 * ωL ^ 2 * k * (∑ i ∈ JL, (x t i - c)) ^ 2 +
          2 * ωL * ωF * k * (∑ i ∈ JL, (x t i - c)) * (∑ j ∈ IF, (x t j - c)) =
        -2 * |k| * (ωL * ∑ j ∈ JL, (x t j - c)) ^ 2 -
          2 * |k| * (ωF * ∑ i ∈ IF, (x t i - c)) * (ωL * ∑ j ∈ JL, (x t j - c)) := by
    have h1 :
        2 * ωL ^ 2 * k * (∑ i ∈ JL, (x t i - c)) ^ 2 =
          -2 * |k| * (ωL * ∑ j ∈ JL, (x t j - c)) ^ 2 := by
      rw [mul_assoc (2 * ωL ^ 2) k, hk_prod]
      ring
    have h2 :
        2 * ωL * ωF * k * (∑ i ∈ JL, (x t i - c)) * (∑ j ∈ IF, (x t j - c)) =
          -2 * |k| * (ωF * ∑ i ∈ IF, (x t i - c)) * (ωL * ∑ j ∈ JL, (x t j - c)) := by
      rw [mul_assoc (2 * ωL * ωF) k, hk_prod]
      ring
    rw [h1, h2]
    ring
  linarith

/-- Cross-term upper bound
`(4 * pBar - 2 * |k|) * (ωF * ∑_{I^F} (x_i - c)) * (ωL * ∑_{J^L} (x_j - c))` for the derivative of
the total microscopic sparse-control Lyapunov functional. -/
theorem hasDerivAt_microSparseLyapunov_le_cross {P : ℝ → ℝ → ℝ} (hPs : IsSymmetricKernel P)
    (hPp : IsPosOffDiagKernel P) {pBar : ℝ} (hPconst : P = fun _ _ ↦ pBar)
    {α : Type*} {IF JL : Finset α} {ωF ωL k c : ℝ} (hωF : 0 ≤ ωF) (hωL : 0 ≤ ωL) (hk : k ≤ 0)
    {x : ℝ → α → ℝ} (hx : IsLeaderFollowerMicroSol P IF JL ωF ωL k c x) (t : ℝ) :
    deriv (fun s ↦ followerLyapunov IF ωF c (x s) + leaderLyapunov JL ωL c (x s)) t ≤
      (4 * pBar - 2 * |k|) * (ωF * ∑ i ∈ IF, (x t i - c)) * (ωL * ∑ j ∈ JL, (x t j - c)) := by
  have hp : 0 ≤ pBar := by simpa [hPconst] using hPp.nonneg 0 0
  have hquad := hasDerivAt_microSparseLyapunov_le_quad hPs hPp hPconst hk hx t
  have hLF : 0 ≤ followerLyapunov IF ωF c (x t) := followerLyapunov_nonneg IF hωF c (x t)
  have hLL : 0 ≤ leaderLyapunov JL ωL c (x t) := leaderLyapunov_nonneg JL hωL c (x t)
  have ht1 : 0 ≤ 2 * pBar * (ωL * (JL.card : ℝ)) * followerLyapunov IF ωF c (x t) := by
    positivity
  have ht2 : 0 ≤ 2 * pBar * (ωF * (IF.card : ℝ)) * leaderLyapunov JL ωL c (x t) := by
    positivity
  have ht3 : 0 ≤ 2 * |k| * (ωL * ∑ j ∈ JL, (x t j - c)) ^ 2 := by positivity
  linarith

/-- Explicit linear decay bound for the total microscopic sparse-control Lyapunov functional
under the sharp gain condition `(2 * pBar - |k|) ^ 2 * ρF < 4 * pBar * |k| * ρL`. -/
theorem hasDerivAt_microSparseLyapunov_le_sharp {P : ℝ → ℝ → ℝ} (hPs : IsSymmetricKernel P)
    (hPp : IsPosOffDiagKernel P) {pBar : ℝ} (hPconst : P = fun _ _ ↦ pBar)
    {α : Type*} {IF JL : Finset α} {ωF ωL k c : ℝ} (hωF : 0 ≤ ωF) (hωL : 0 ≤ ωL) (hk : k < 0)
    {x : ℝ → α → ℝ} (hx : IsLeaderFollowerMicroSol P IF JL ωF ωL k c x) (t : ℝ) :
    deriv (fun s ↦ followerLyapunov IF ωF c (x s) + leaderLyapunov JL ωL c (x s)) t ≤
      max (((2 * pBar - |k|) ^ 2 * (ωF * (IF.card : ℝ)) -
            4 * pBar * |k| * (ωL * (JL.card : ℝ))) / (2 * |k|))
          (-2 * pBar * (ωF * (IF.card : ℝ))) *
        (followerLyapunov IF ωF c (x t) + leaderLyapunov JL ωL c (x t)) := by
  have hquad := hasDerivAt_microSparseLyapunov_le_quad hPs hPp hPconst hk.le hx t
  have hLF : 0 ≤ followerLyapunov IF ωF c (x t) := followerLyapunov_nonneg IF hωF c (x t)
  have hLL : 0 ≤ leaderLyapunov JL ωL c (x t) := leaderLyapunov_nonneg JL hωL c (x t)
  have hcs :
      (∑ i ∈ IF, (x t i - c)) ^ 2 ≤ (IF.card : ℝ) * ∑ i ∈ IF, (x t i - c) ^ 2 :=
    sq_sum_le_card_mul_sum_sq (s := IF) (f := fun i ↦ x t i - c)
  have hu :
      (ωF * ∑ i ∈ IF, (x t i - c)) ^ 2 ≤
        (ωF * (IF.card : ℝ)) * followerLyapunov IF ωF c (x t) := by
    rw [followerLyapunov_def]
    calc (ωF * ∑ i ∈ IF, (x t i - c)) ^ 2
        = ωF ^ 2 * (∑ i ∈ IF, (x t i - c)) ^ 2 := by ring
      _ ≤ ωF ^ 2 * ((IF.card : ℝ) * ∑ i ∈ IF, (x t i - c) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg ωF)
      _ = (ωF * (IF.card : ℝ)) * (ωF * ∑ i ∈ IF, (x t i - c) ^ 2) := by ring
  exact hquad.trans (sparse_quadratic_form_le hLF hLL hu hk)

/-- Proposition 4.4: for a constant positive kernel
`P = fun _ _ ↦ pBar`, nonempty follower and leader populations `IF`, `JL` with positive weights
`ωF, ωL > 0`, and negative leader feedback gain `k < 0` satisfying the sharp quadratic stability
condition `(2 * pBar - |k|) ^ 2 * ρF < 4 * pBar * |k| * ρL`, there exists `β < 0` such that the
total microscopic Lyapunov functional satisfies `d/dt (L^F + L^L) ≤ β (L^F + L^L)` everywhere. -/
theorem prop_micro_sparse_control {P : ℝ → ℝ → ℝ} (hPs : IsSymmetricKernel P)
    (hPp : IsPosOffDiagKernel P) {pBar : ℝ} (hPconst : P = fun _ _ ↦ pBar)
    {α : Type*} {IF JL : Finset α} (hIF : IF.Nonempty) (hJL : JL.Nonempty)
    {ωF ωL k c : ℝ} (hωF : 0 < ωF) (hωL : 0 < ωL) (hk : k < 0)
    (hgain : (2 * pBar - |k|) ^ 2 * (ωF * (IF.card : ℝ)) < 4 * pBar * |k| * (ωL * (JL.card : ℝ)))
    {x : ℝ → α → ℝ} (hx : IsLeaderFollowerMicroSol P IF JL ωF ωL k c x) :
    ∃ β < 0, ∀ t : ℝ,
      HasDerivAt (fun s ↦ followerLyapunov IF ωF c (x s) + leaderLyapunov JL ωL c (x s))
        (deriv (fun s ↦ followerLyapunov IF ωF c (x s) + leaderLyapunov JL ωL c (x s)) t) t ∧
      deriv (fun s ↦ followerLyapunov IF ωF c (x s) + leaderLyapunov JL ωL c (x s)) t ≤
        β * (followerLyapunov IF ωF c (x t) + leaderLyapunov JL ωL c (x t)) := by
  have hp : 0 < pBar := by simpa [hPconst] using hPp.pos_of_ne (zero_ne_one : (0 : ℝ) ≠ 1)
  have hρF : 0 < ωF * (IF.card : ℝ) := mul_pos hωF (Nat.cast_pos.mpr hIF.card_pos)
  have hρL : 0 < ωL * (JL.card : ℝ) := mul_pos hωL (Nat.cast_pos.mpr hJL.card_pos)
  refine ⟨sparseDecayRate pBar (ωF * (IF.card : ℝ)) (ωL * (JL.card : ℝ)) k,
    sparseDecayRate_neg hp hρF hρL hk hgain, fun t ↦ ?_⟩
  have hd := (hasDerivAt_followerLyapunov hx t).fun_add (hasDerivAt_leaderLyapunov hx t)
  exact ⟨hd.differentiableAt.hasDerivAt,
    hasDerivAt_microSparseLyapunov_le_sharp hPs hPp hPconst hωF.le hωL.le hk hx t⟩

/-- Corollary of Proposition 4.4 on the explicit gain interval
`2 * pBar < |k| < 2 * pBar * (1 + min 1 (ρL / ρF))`. -/
theorem prop_micro_sparse_control_of_gain_interval {P : ℝ → ℝ → ℝ} (hPs : IsSymmetricKernel P)
    (hPp : IsPosOffDiagKernel P) {pBar : ℝ} (hPconst : P = fun _ _ ↦ pBar)
    {α : Type*} {IF JL : Finset α} (hIF : IF.Nonempty) (hJL : JL.Nonempty)
    {ωF ωL k c : ℝ} (hωF : 0 < ωF) (hωL : 0 < ωL) (hk : k < 0)
    (hk_low : 2 * pBar < |k|)
    (hk_high :
      |k| < 2 * pBar * (1 + min 1 ((ωL * (JL.card : ℝ)) / (ωF * (IF.card : ℝ)))))
    {x : ℝ → α → ℝ} (hx : IsLeaderFollowerMicroSol P IF JL ωF ωL k c x) :
    ∃ β < 0, ∀ t : ℝ,
      HasDerivAt (fun s ↦ followerLyapunov IF ωF c (x s) + leaderLyapunov JL ωL c (x s))
        (deriv (fun s ↦ followerLyapunov IF ωF c (x s) + leaderLyapunov JL ωL c (x s)) t) t ∧
      deriv (fun s ↦ followerLyapunov IF ωF c (x s) + leaderLyapunov JL ωL c (x s)) t ≤
        β * (followerLyapunov IF ωF c (x t) + leaderLyapunov JL ωL c (x t)) := by
  have hp : 0 < pBar := by simpa [hPconst] using hPp.pos_of_ne (zero_ne_one : (0 : ℝ) ≠ 1)
  have hρF : 0 < ωF * (IF.card : ℝ) := mul_pos hωF (Nat.cast_pos.mpr hIF.card_pos)
  have hρL : 0 < ωL * (JL.card : ℝ) := mul_pos hωL (Nat.cast_pos.mpr hJL.card_pos)
  exact prop_micro_sparse_control hPs hPp hPconst hIF hJL hωF hωL hk
    (gain_condition_of_interval hp hρF hρL hk_low.le hk_high) hx

/-- Global exponential decay of `followerLyapunov + leaderLyapunov` for `t ≥ 0` under
Proposition 4.4 via Grönwall's differential inequality. -/
theorem microSparseLyapunov_le_mul_exp {P : ℝ → ℝ → ℝ} (hPs : IsSymmetricKernel P)
    (hPp : IsPosOffDiagKernel P) {pBar : ℝ} (hPconst : P = fun _ _ ↦ pBar)
    {α : Type*} {IF JL : Finset α} (hIF : IF.Nonempty) (hJL : JL.Nonempty)
    {ωF ωL k c : ℝ} (hωF : 0 < ωF) (hωL : 0 < ωL) (hk : k < 0)
    (hgain : (2 * pBar - |k|) ^ 2 * (ωF * (IF.card : ℝ)) < 4 * pBar * |k| * (ωL * (JL.card : ℝ)))
    {x : ℝ → α → ℝ} (hx : IsLeaderFollowerMicroSol P IF JL ωF ωL k c x) :
    ∃ β < 0, ∀ {t : ℝ}, 0 ≤ t →
      followerLyapunov IF ωF c (x t) + leaderLyapunov JL ωL c (x t) ≤
        (followerLyapunov IF ωF c (x 0) + leaderLyapunov JL ωL c (x 0)) * Real.exp (β * t) := by
  rcases prop_micro_sparse_control hPs hPp hPconst hIF hJL hωF hωL hk hgain hx with ⟨β, hβ, hode⟩
  refine ⟨β, hβ, fun {t} ht ↦ ?_⟩
  have h :=
    TauCeti.le_mul_exp_of_hasDerivAt_le_neg_mul
      (g := fun s ↦ followerLyapunov IF ωF c (x s) + leaderLyapunov JL ωL c (x s))
      (g' := fun s ↦
        deriv (fun r ↦ followerLyapunov IF ωF c (x r) + leaderLyapunov JL ωL c (x r)) s)
      (T := 0) (lam := -β)
      (fun s _ ↦ (hode s).1)
      (fun s _ ↦ by linarith [(hode s).2])
      ht
  simpa only [sub_zero, neg_mul, neg_neg] using h

end MicroSparseControl

/-! ### 3. Mean-field sparse control Lyapunov decay -/

section MeanFieldSparseControl

private lemma integral_sub_sq_mul_dt_lf_eq {P : ℝ → ℝ → ℝ} {α : Type*} {JL : Finset α}
    {ρF ωL k c : ℝ} {ν dtν : ℝ → ℝ → ℝ} {xL : ℝ → α → ℝ} {t : ℝ}
    (hsol : IsLeaderFollowerMFSolAt P JL ρF ωL k c ν dtν xL t) :
    ∫ x : ℝ, (x - c) ^ 2 * dtν t x =
      2 * ∫ x : ℝ, (x - c) * lfFollowerFlux P JL ωL (ν t) (xL t) x := by
  rcases hsol with ⟨_, _, _, hflux_deriv, hbot, htop, _, hdt_int, hflux_int, _⟩
  have hprod_deriv :
      ∀ x : ℝ,
        HasDerivAt (fun y ↦ (y - c) ^ 2 * lfFollowerFlux P JL ωL (ν t) (xL t) y)
          (2 * (x - c) * lfFollowerFlux P JL ωL (ν t) (xL t) x +
            (x - c) ^ 2 * (-(dtν t x))) x := by
    intro x
    have hsub : HasDerivAt (fun y : ℝ ↦ y - c) 1 x := (hasDerivAt_id x).sub_const c
    have hsq : HasDerivAt (fun y : ℝ ↦ (y - c) ^ 2) (2 * (x - c)) x := by
      convert hsub.fun_pow 2 using 1
      norm_num
    exact hsq.mul (hflux_deriv x)
  have h1 : Integrable (fun x : ℝ ↦ 2 * (x - c) * lfFollowerFlux P JL ωL (ν t) (xL t) x) := by
    refine (hflux_int.const_mul 2).congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    ring
  have h2 : Integrable (fun x : ℝ ↦ (x - c) ^ 2 * (-(dtν t x))) := by
    refine hdt_int.neg.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [Pi.neg_apply]
    ring
  have hibp :
      ∫ x : ℝ,
        (2 * (x - c) * lfFollowerFlux P JL ωL (ν t) (xL t) x +
          (x - c) ^ 2 * (-(dtν t x))) = 0 := by
    simpa only [sub_self] using
      MeasureTheory.integral_of_hasDerivAt_of_tendsto hprod_deriv (h1.add h2) hbot htop
  rw [MeasureTheory.integral_add h1 h2] at hibp
  have h2_eq :
      ∫ x : ℝ, (x - c) ^ 2 * (-(dtν t x)) = -(∫ x : ℝ, (x - c) ^ 2 * dtν t x) := by
    simp_rw [mul_neg, MeasureTheory.integral_neg]
  have h1_eq :
      ∫ x : ℝ, 2 * (x - c) * lfFollowerFlux P JL ωL (ν t) (xL t) x =
        2 * ∫ x : ℝ, (x - c) * lfFollowerFlux P JL ωL (ν t) (xL t) x := by
    simp_rw [mul_assoc, MeasureTheory.integral_const_mul]
  rw [h1_eq, h2_eq] at hibp
  linarith

private lemma two_mul_integral_sub_mul_nonlocalOp_eq {P : ℝ → ℝ → ℝ} (hP : IsSymmetricKernel P)
    (c : ℝ) {f : ℝ → ℝ}
    (hint1 : Integrable (Function.uncurry fun x y : ℝ ↦ (x - c) * P x y * (y - x) * f x * f y)) :
    2 * ∫ x : ℝ, (x - c) * f x * nonlocalOp P f x =
      -(∫ z : ℝ × ℝ, P z.1 z.2 * (z.2 - z.1) ^ 2 * f z.1 * f z.2) := by
  have hinner :
      ∀ x : ℝ,
        (x - c) * f x * nonlocalOp P f x =
          ∫ y : ℝ, (x - c) * P x y * (y - x) * f x * f y := by
    intro x
    rw [nonlocalOp_def, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    ring
  simp_rw [hinner]
  have hprod :
      ∫ x : ℝ, ∫ y : ℝ, (x - c) * P x y * (y - x) * f x * f y =
        ∫ z : ℝ × ℝ, (z.1 - c) * P z.1 z.2 * (z.2 - z.1) * f z.1 * f z.2 :=
    (MeasureTheory.integral_prod
      (fun z : ℝ × ℝ ↦ (z.1 - c) * P z.1 z.2 * (z.2 - z.1) * f z.1 * f z.2) hint1).symm
  rw [hprod]
  set I : ℝ := ∫ z : ℝ × ℝ, (z.1 - c) * P z.1 z.2 * (z.2 - z.1) * f z.1 * f z.2
  have hswap :
      I = ∫ z : ℝ × ℝ, (z.2 - c) * P z.1 z.2 * (z.1 - z.2) * f z.1 * f z.2 := by
    calc I = ∫ z : ℝ × ℝ, (z.2 - c) * P z.2 z.1 * (z.1 - z.2) * f z.2 * f z.1 :=
          (MeasureTheory.integral_prod_swap
            (fun z : ℝ × ℝ ↦ (z.1 - c) * P z.1 z.2 * (z.2 - z.1) * f z.1 * f z.2)).symm
      _ = ∫ z : ℝ × ℝ, (z.2 - c) * P z.1 z.2 * (z.1 - z.2) * f z.1 * f z.2 := by
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
          dsimp only
          rw [hP.symm z.2 z.1]
          ring
  have hint1_swap :
      Integrable (fun z : ℝ × ℝ ↦ (z.2 - c) * P z.1 z.2 * (z.1 - z.2) * f z.1 * f z.2) := by
    have hsw := hint1.swap
    refine hsw.congr (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only [Function.comp_apply, Function.uncurry, Prod.swap]
    rw [hP.symm z.2 z.1]
    ring
  calc 2 * I = I + I := two_mul I
    _ = (∫ z : ℝ × ℝ, (z.1 - c) * P z.1 z.2 * (z.2 - z.1) * f z.1 * f z.2) +
          ∫ z : ℝ × ℝ, (z.2 - c) * P z.1 z.2 * (z.1 - z.2) * f z.1 * f z.2 := by
        nth_rw 2 [hswap]
    _ = ∫ z : ℝ × ℝ,
          ((z.1 - c) * P z.1 z.2 * (z.2 - z.1) * f z.1 * f z.2 +
            (z.2 - c) * P z.1 z.2 * (z.1 - z.2) * f z.1 * f z.2) :=
        (MeasureTheory.integral_add hint1 hint1_swap).symm
    _ = ∫ z : ℝ × ℝ, -(P z.1 z.2 * (z.2 - z.1) ^ 2 * f z.1 * f z.2) := by
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
        ring
    _ = -(∫ z : ℝ × ℝ, P z.1 z.2 * (z.2 - z.1) ^ 2 * f z.1 * f z.2) :=
        MeasureTheory.integral_neg _

private lemma integrable_finset_sum_real {α : Type*} (s : Finset α) (g : α → ℝ → ℝ)
    (hg : ∀ j ∈ s, Integrable (g j) volume) :
    Integrable (fun x : ℝ ↦ ∑ j ∈ s, g j x) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hfun : (fun x : ℝ ↦ ∑ j ∈ insert a t, g j x) = fun x : ℝ ↦ g a x + ∑ j ∈ t, g j x := by
      ext x
      exact Finset.sum_insert ha
    rw [hfun]
    exact (hg a (Finset.mem_insert_self a t)).add
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_real {α : Type*} (s : Finset α) (g : α → ℝ → ℝ)
    (hg : ∀ j ∈ s, Integrable (g j) volume) :
    ∫ x : ℝ, ∑ j ∈ s, g j x = ∑ j ∈ s, ∫ x : ℝ, g j x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [MeasureTheory.integral_add (hg a (Finset.mem_insert_self a t))
      (integrable_finset_sum_real t g fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)]

/-- Exact time derivative `\tilde{Q}_1 + \tilde{Q}_2` of the mean-field follower Lyapunov
functional `mfLyapunov c (ν s)` along a hybrid leader-follower solution at time `t`. -/
theorem hasDerivAt_mfFollowerLyapunov {P : ℝ → ℝ → ℝ} (hP : IsSymmetricKernel P)
    {α : Type*} {JL : Finset α} {ρF ωL k c : ℝ} {ν dtν : ℝ → ℝ → ℝ} {xL : ℝ → α → ℝ} {t : ℝ}
    (hsol : IsLeaderFollowerMFSolAt P JL ρF ωL k c ν dtν xL t) :
    HasDerivAt (fun s ↦ mfLyapunov c (ν s))
      (-(∫ z : ℝ × ℝ, P z.1 z.2 * (z.2 - z.1) ^ 2 * ν t z.1 * ν t z.2) +
        2 * ∫ x : ℝ, (x - c) * ν t x * (ωL * ∑ j ∈ JL, P x (xL t j) * (xL t j - x))) t := by
  rcases hsol with ⟨hnonneg, hmass, hint_ν, hflux_deriv, hbot, htop,
    ⟨ε, hε, h_meas, h_int_t, h_dt_meas, ⟨g, hg_int, hg_bound⟩, h_deriv⟩,
    hdt_int, hflux_int, hmom_int, hprod1_int, hprod2_int, hL_ode, hL_int⟩
  have hsol' : IsLeaderFollowerMFSolAt P JL ρF ωL k c ν dtν xL t :=
    ⟨hnonneg, hmass, hint_ν, hflux_deriv, hbot, htop,
      ⟨ε, hε, h_meas, h_int_t, h_dt_meas, ⟨g, hg_int, hg_bound⟩, h_deriv⟩,
      hdt_int, hflux_int, hmom_int, hprod1_int, hprod2_int, hL_ode, hL_int⟩
  have hparam :
      Integrable (fun x : ℝ ↦ (x - c) ^ 2 * dtν t x) ∧
        HasDerivAt (fun s ↦ mfLyapunov c (ν s)) (∫ x : ℝ, (x - c) ^ 2 * dtν t x) t :=
    hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds t hε)
      (Filter.eventually_of_mem (Metric.ball_mem_nhds t hε) h_meas)
      h_int_t
      h_dt_meas
      (Filter.Eventually.of_forall fun x s hs ↦ by
        rw [Real.norm_eq_abs]
        exact hg_bound x s hs)
      hg_int
      (Filter.Eventually.of_forall fun x s hs ↦ (h_deriv x s hs).const_mul ((x - c) ^ 2))
  have hibp := integral_sub_sq_mul_dt_lf_eq hsol'
  have hint_t1 : Integrable (fun x : ℝ ↦ (x - c) * ν t x * nonlocalOp P (ν t) x) := by
    have hleft := hprod1_int.integral_prod_left
    refine hleft.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [Function.uncurry]
    rw [nonlocalOp_def, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    ring
  have hint_t2 :
      Integrable (fun x : ℝ ↦
        (x - c) * ν t x * (ωL * ∑ j ∈ JL, P x (xL t j) * (xL t j - x))) := by
    have hdiff :
        Integrable (fun x : ℝ ↦
          (x - c) * lfFollowerFlux P JL ωL (ν t) (xL t) x -
            (x - c) * ν t x * nonlocalOp P (ν t) x) :=
      hflux_int.sub hint_t1
    refine hdiff.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [Pi.sub_apply]
    rw [lfFollowerFlux_def]
    ring
  have hsplit :
      2 * ∫ x : ℝ, (x - c) * lfFollowerFlux P JL ωL (ν t) (xL t) x =
        (2 * ∫ x : ℝ, (x - c) * ν t x * nonlocalOp P (ν t) x) +
          2 * ∫ x : ℝ, (x - c) * ν t x * (ωL * ∑ j ∈ JL, P x (xL t j) * (xL t j - x)) := by
    have hfun :
        (fun x : ℝ ↦ (x - c) * lfFollowerFlux P JL ωL (ν t) (xL t) x) =
          fun x : ℝ ↦
            (x - c) * ν t x * nonlocalOp P (ν t) x +
              (x - c) * ν t x * (ωL * ∑ j ∈ JL, P x (xL t j) * (xL t j - x)) := by
      ext x
      rw [lfFollowerFlux_def]
      ring
    rw [hfun, MeasureTheory.integral_add hint_t1 hint_t2, mul_add]
  have hfubini := two_mul_integral_sub_mul_nonlocalOp_eq hP c hprod1_int
  have hval :
      ∫ x : ℝ, (x - c) ^ 2 * dtν t x =
        -(∫ z : ℝ × ℝ, P z.1 z.2 * (z.2 - z.1) ^ 2 * ν t z.1 * ν t z.2) +
          2 * ∫ x : ℝ, (x - c) * ν t x * (ωL * ∑ j ∈ JL, P x (xL t j) * (xL t j - x)) := by
    rw [hibp, hsplit, hfubini]
  exact hval ▸ hparam.2

/-- Constant-kernel evaluation of `\tilde{Q}_2` in the time derivative of `mfLyapunov c (ν s)`. -/
theorem hasDerivAt_mfFollowerLyapunov_const_kernel {P : ℝ → ℝ → ℝ} (hP : IsSymmetricKernel P)
    {pBar : ℝ} (hPconst : P = fun _ _ ↦ pBar)
    {α : Type*} {JL : Finset α} {ρF ωL k c : ℝ} (hωL : 0 ≤ ωL)
    {ν dtν : ℝ → ℝ → ℝ} {xL : ℝ → α → ℝ} {t : ℝ}
    (hsol : IsLeaderFollowerMFSolAt P JL ρF ωL k c ν dtν xL t) :
    HasDerivAt (fun s ↦ mfLyapunov c (ν s))
      (-(∫ z : ℝ × ℝ, P z.1 z.2 * (z.2 - z.1) ^ 2 * ν t z.1 * ν t z.2) +
        (2 * pBar * (firstMoment (ν t) - ρF * c) *
            (firstMomentMeasure (empiricalMeasure JL ωL (xL t)) - (ωL * (JL.card : ℝ)) * c) -
          2 * pBar * (ωL * (JL.card : ℝ)) * mfLyapunov c (ν t))) t := by
  have hd := hasDerivAt_mfFollowerLyapunov hP hsol
  rcases hsol with ⟨_, hmass, hint_ν, _, _, _, ⟨_, _, _, hsq_int, _, _, _⟩, _, _, hmom_int, _⟩
  have hsub_int : Integrable (fun x : ℝ ↦ (x - c) * ν t x) := by
    refine (hmom_int.sub (hint_ν.const_mul c)).congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [Pi.sub_apply]
    ring
  have hsub_eq : ∫ x : ℝ, (x - c) * ν t x = firstMoment (ν t) - ρF * c := by
    have hfun : (fun x : ℝ ↦ (x - c) * ν t x) = fun x : ℝ ↦ x * ν t x - c * ν t x := by
      ext x; ring
    rw [hfun, MeasureTheory.integral_sub hmom_int (hint_ν.const_mul c), ← firstMoment_def,
      MeasureTheory.integral_const_mul, hmass]
    ring
  have hQ2_eq :
      2 * ∫ x : ℝ, (x - c) * ν t x * (ωL * ∑ j ∈ JL, P x (xL t j) * (xL t j - x)) =
        2 * pBar * (firstMoment (ν t) - ρF * c) *
            (firstMomentMeasure (empiricalMeasure JL ωL (xL t)) - (ωL * (JL.card : ℝ)) * c) -
          2 * pBar * (ωL * (JL.card : ℝ)) * mfLyapunov c (ν t) := by
    have hterm_int :
        ∀ j ∈ JL, Integrable (fun x : ℝ ↦ (x - c) * ν t x * (pBar * (xL t j - x))) := by
      intro j _
      have h := (hsub_int.const_mul (pBar * (xL t j - c))).sub (hsq_int.const_mul pBar)
      refine h.congr (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only [Pi.sub_apply]
      ring
    have hfun :
        (fun x : ℝ ↦ (x - c) * ν t x * (ωL * ∑ j ∈ JL, P x (xL t j) * (xL t j - x))) =
          fun x : ℝ ↦ ωL * ∑ j ∈ JL, (x - c) * ν t x * (pBar * (xL t j - x)) := by
      ext x
      simp only [hPconst]
      rw [← mul_assoc, mul_comm ((x - c) * ν t x) ωL, mul_assoc, Finset.mul_sum]
    rw [hfun, MeasureTheory.integral_const_mul,
      integral_finset_sum_real JL (fun j x ↦ (x - c) * ν t x * (pBar * (xL t j - x))) hterm_int]
    have hsingle :
        ∀ j ∈ JL,
          ∫ x : ℝ, (x - c) * ν t x * (pBar * (xL t j - x)) =
            pBar * (xL t j - c) * (firstMoment (ν t) - ρF * c) - pBar * mfLyapunov c (ν t) := by
      intro j _
      have h1 :
          (fun x : ℝ ↦ (x - c) * ν t x * (pBar * (xL t j - x))) =
            fun x : ℝ ↦ pBar * (xL t j - c) * ((x - c) * ν t x) - pBar * ((x - c) ^ 2 * ν t x) := by
        ext x; ring
      rw [h1, MeasureTheory.integral_sub (hsub_int.const_mul _) (hsq_int.const_mul _),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hsub_eq,
        mfLyapunov_def]
    have hfactor :
        ∑ j ∈ JL, pBar * (xL t j - c) = pBar * ∑ j ∈ JL, (xL t j - c) := by
      rw [← Finset.mul_sum]
    rw [Finset.sum_congr rfl hsingle, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.sum_mul, hfactor, firstMomentMeasure_empiricalMeasure JL hωL (xL t),
      leaderMean_def]
    have hsum_leader :
        ωL * ∑ j ∈ JL, xL t j - (ωL * (JL.card : ℝ)) * c = ωL * ∑ j ∈ JL, (xL t j - c) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hsum_leader]
    ring
  exact hQ2_eq ▸ hd

/-- Exact time derivative `\tilde{Q}_3 + \tilde{Q}_4 + \tilde{Q}_5 + \tilde{Q}_6` of the
microscopic leader Lyapunov functional `leaderLyapunov JL ωL c (xL s)` along a hybrid
leader-follower solution at time `t`. -/
theorem hasDerivAt_mfLeaderLyapunov {P : ℝ → ℝ → ℝ} {α : Type*} {JL : Finset α}
    {ρF ωL k c : ℝ} {ν dtν : ℝ → ℝ → ℝ} {xL : ℝ → α → ℝ} {t : ℝ}
    (hsol : IsLeaderFollowerMFSolAt P JL ρF ωL k c ν dtν xL t) :
    HasDerivAt (fun s ↦ leaderLyapunov JL ωL c (xL s))
      (2 * ωL ^ 2 * ∑ i ∈ JL, ∑ j ∈ JL, (xL t i - c) * P (xL t i) (xL t j) * (xL t j - xL t i) +
        2 * ωL ^ 2 * k * (∑ i ∈ JL, (xL t i - c)) ^ 2 +
        2 * ωL * ∑ i ∈ JL, (xL t i - c) * (∫ y : ℝ, P (xL t i) y * (y - xL t i) * ν t y) +
        2 * ωL * k * (∑ i ∈ JL, (xL t i - c)) * (firstMoment (ν t) - ρF * c)) t := by
  have hL_ode := hsol.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcoord :
      ∀ i ∈ JL,
        HasDerivAt (fun s ↦ (xL s i - c) ^ 2)
          (2 * (xL t i - c) *
            ((∫ y : ℝ, P (xL t i) y * (y - xL t i) * ν t y) +
              ωL * ∑ j ∈ JL, P (xL t i) (xL t j) * (xL t j - xL t i) +
              k * (firstMoment (ν t) - ρF * c + ωL * ∑ j ∈ JL, (xL t j - c)))) t := by
    intro i hi
    convert ((hL_ode i hi).sub_const c).fun_pow 2 using 1
    simp only [Nat.add_one_sub_one, pow_one]
    ring
  have hL :
      HasDerivAt (fun s ↦ leaderLyapunov JL ωL c (xL s))
        (ωL *
          ∑ i ∈ JL,
            2 * (xL t i - c) *
              ((∫ y : ℝ, P (xL t i) y * (y - xL t i) * ν t y) +
                ωL * ∑ j ∈ JL, P (xL t i) (xL t j) * (xL t j - xL t i) +
                k * (firstMoment (ν t) - ρF * c + ωL * ∑ j ∈ JL, (xL t j - c)))) t := by
    simpa only [leaderLyapunov_def] using
      (HasDerivAt.fun_sum fun i hi ↦ hcoord i hi).const_mul ωL
  have hval :
      ωL *
          ∑ i ∈ JL,
            2 * (xL t i - c) *
              ((∫ y : ℝ, P (xL t i) y * (y - xL t i) * ν t y) +
                ωL * ∑ j ∈ JL, P (xL t i) (xL t j) * (xL t j - xL t i) +
                k * (firstMoment (ν t) - ρF * c + ωL * ∑ j ∈ JL, (xL t j - c))) =
        2 * ωL ^ 2 * ∑ i ∈ JL, ∑ j ∈ JL, (xL t i - c) * P (xL t i) (xL t j) * (xL t j - xL t i) +
          2 * ωL ^ 2 * k * (∑ i ∈ JL, (xL t i - c)) ^ 2 +
          2 * ωL * ∑ i ∈ JL, (xL t i - c) * (∫ y : ℝ, P (xL t i) y * (y - xL t i) * ν t y) +
          2 * ωL * k * (∑ i ∈ JL, (xL t i - c)) * (firstMoment (ν t) - ρF * c) := by
    have hsplit :
        ∀ i ∈ JL,
          2 * (xL t i - c) *
              ((∫ y : ℝ, P (xL t i) y * (y - xL t i) * ν t y) +
                ωL * ∑ j ∈ JL, P (xL t i) (xL t j) * (xL t j - xL t i) +
                k * (firstMoment (ν t) - ρF * c + ωL * ∑ j ∈ JL, (xL t j - c))) =
            ((2 * ωL * ∑ j ∈ JL, (xL t i - c) * P (xL t i) (xL t j) * (xL t j - xL t i)) +
              2 * ωL * k * (xL t i - c) * ∑ j ∈ JL, (xL t j - c)) +
              (2 * (xL t i - c) * (∫ y : ℝ, P (xL t i) y * (y - xL t i) * ν t y) +
                2 * k * (xL t i - c) * (firstMoment (ν t) - ρF * c)) := by
      intro i _
      have h1 :
          2 * (xL t i - c) * (ωL * ∑ j ∈ JL, P (xL t i) (xL t j) * (xL t j - xL t i)) =
            2 * ωL * ∑ j ∈ JL, (xL t i - c) * P (xL t i) (xL t j) * (xL t j - xL t i) := by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      calc 2 * (xL t i - c) *
              ((∫ y : ℝ, P (xL t i) y * (y - xL t i) * ν t y) +
                ωL * ∑ j ∈ JL, P (xL t i) (xL t j) * (xL t j - xL t i) +
                k * (firstMoment (ν t) - ρF * c + ωL * ∑ j ∈ JL, (xL t j - c)))
          = 2 * (xL t i - c) * (ωL * ∑ j ∈ JL, P (xL t i) (xL t j) * (xL t j - xL t i)) +
              2 * ωL * k * (xL t i - c) * ∑ j ∈ JL, (xL t j - c) +
              (2 * (xL t i - c) * (∫ y : ℝ, P (xL t i) y * (y - xL t i) * ν t y) +
                2 * k * (xL t i - c) * (firstMoment (ν t) - ρF * c)) := by ring
        _ = ((2 * ωL * ∑ j ∈ JL, (xL t i - c) * P (xL t i) (xL t j) * (xL t j - xL t i)) +
              2 * ωL * k * (xL t i - c) * ∑ j ∈ JL, (xL t j - c)) +
              (2 * (xL t i - c) * (∫ y : ℝ, P (xL t i) y * (y - xL t i) * ν t y) +
                2 * k * (xL t i - c) * (firstMoment (ν t) - ρF * c)) := by
            rw [h1]
    rw [Finset.sum_congr rfl hsplit]
    simp_rw [Finset.sum_add_distrib]
    have hsum1 :
        ∑ i ∈ JL, 2 * ωL * k * (xL t i - c) * ∑ j ∈ JL, (xL t j - c) =
          2 * ωL * k * (∑ i ∈ JL, (xL t i - c)) ^ 2 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      ring
    have hsum2 :
        ∑ i ∈ JL, 2 * k * (xL t i - c) * (firstMoment (ν t) - ρF * c) =
          2 * k * (∑ i ∈ JL, (xL t i - c)) * (firstMoment (ν t) - ρF * c) := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    have hsum3 :
        ∑ i ∈ JL, 2 * (xL t i - c) * (∫ y : ℝ, P (xL t i) y * (y - xL t i) * ν t y) =
          2 * ∑ i ∈ JL, (xL t i - c) * (∫ y : ℝ, P (xL t i) y * (y - xL t i) * ν t y) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum1, hsum2, hsum3]
    simp only [← Finset.mul_sum]
    ring
  exact hval ▸ hL

/-- Constant-kernel evaluation of `\tilde{Q}_5` and `\tilde{Q}_6` in the time derivative of
`leaderLyapunov JL ωL c (xL s)`. -/
theorem hasDerivAt_mfLeaderLyapunov_const_kernel {P : ℝ → ℝ → ℝ} {pBar : ℝ}
    (hPconst : P = fun _ _ ↦ pBar) {α : Type*} {JL : Finset α} {ρF ωL k c : ℝ}
    (hωL : 0 ≤ ωL) {ν dtν : ℝ → ℝ → ℝ} {xL : ℝ → α → ℝ} {t : ℝ}
    (hsol : IsLeaderFollowerMFSolAt P JL ρF ωL k c ν dtν xL t) :
    HasDerivAt (fun s ↦ leaderLyapunov JL ωL c (xL s))
      (2 * ωL ^ 2 * ∑ i ∈ JL, ∑ j ∈ JL, (xL t i - c) * P (xL t i) (xL t j) * (xL t j - xL t i) +
        2 * ωL ^ 2 * k * (∑ i ∈ JL, (xL t i - c)) ^ 2 +
        (2 * pBar * (firstMoment (ν t) - ρF * c) *
            (firstMomentMeasure (empiricalMeasure JL ωL (xL t)) - (ωL * (JL.card : ℝ)) * c) -
          2 * pBar * ρF * leaderLyapunov JL ωL c (xL t)) +
        2 * k * (firstMomentMeasure (empiricalMeasure JL ωL (xL t)) - (ωL * (JL.card : ℝ)) * c) *
          (firstMoment (ν t) - ρF * c)) t := by
  have hd := hasDerivAt_mfLeaderLyapunov hsol
  rcases hsol with ⟨_, hmass, hint_ν, _, _, _, _, _, _, hmom_int, _⟩
  have hQ5_eq :
      2 * ωL * ∑ i ∈ JL, (xL t i - c) * (∫ y : ℝ, P (xL t i) y * (y - xL t i) * ν t y) =
        2 * pBar * (firstMoment (ν t) - ρF * c) *
            (firstMomentMeasure (empiricalMeasure JL ωL (xL t)) - (ωL * (JL.card : ℝ)) * c) -
          2 * pBar * ρF * leaderLyapunov JL ωL c (xL t) := by
    have hsingle :
        ∀ i ∈ JL,
          ∫ y : ℝ, P (xL t i) y * (y - xL t i) * ν t y =
            pBar * (firstMoment (ν t) - ρF * c) - pBar * ρF * (xL t i - c) := by
      intro i _
      have hfun :
          (fun y : ℝ ↦ P (xL t i) y * (y - xL t i) * ν t y) =
            fun y : ℝ ↦ pBar * (y * ν t y) - (pBar * xL t i) * ν t y := by
        ext y
        simp only [hPconst]
        ring
      rw [hfun, MeasureTheory.integral_sub (hmom_int.const_mul pBar) (hint_ν.const_mul _),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, ← firstMoment_def,
        hmass]
      ring
    rw [Finset.sum_congr rfl fun i hi ↦ by rw [hsingle i hi]]
    have hsum :
        ∑ i ∈ JL, (xL t i - c) * (pBar * (firstMoment (ν t) - ρF * c) - pBar * ρF * (xL t i - c)) =
          pBar * (firstMoment (ν t) - ρF * c) * ∑ i ∈ JL, (xL t i - c) -
            pBar * ρF * ∑ i ∈ JL, (xL t i - c) ^ 2 := by
      have hterm :
          ∀ i ∈ JL,
            (xL t i - c) *
                (pBar * (firstMoment (ν t) - ρF * c) - pBar * ρF * (xL t i - c)) =
              pBar * (firstMoment (ν t) - ρF * c) * (xL t i - c) -
                pBar * ρF * (xL t i - c) ^ 2 := by
        intro i _; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hsum, firstMomentMeasure_empiricalMeasure JL hωL (xL t), leaderMean_def, leaderLyapunov_def]
    have hsum_leader :
        ωL * ∑ j ∈ JL, xL t j - (ωL * (JL.card : ℝ)) * c = ωL * ∑ j ∈ JL, (xL t j - c) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hsum_leader]
    ring
  have hQ6_eq :
      2 * ωL * k * (∑ i ∈ JL, (xL t i - c)) * (firstMoment (ν t) - ρF * c) =
        2 * k * (firstMomentMeasure (empiricalMeasure JL ωL (xL t)) - (ωL * (JL.card : ℝ)) * c) *
          (firstMoment (ν t) - ρF * c) := by
    rw [firstMomentMeasure_empiricalMeasure JL hωL (xL t), leaderMean_def]
    have hsum_leader :
        ωL * ∑ j ∈ JL, xL t j - (ωL * (JL.card : ℝ)) * c = ωL * ∑ j ∈ JL, (xL t j - c) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hsum_leader]
    ring
  rw [hQ5_eq, hQ6_eq] at hd
  exact hd

/-- Quadratic upper bound on the derivative of the total hybrid mean-field/microscopic
sparse-control Lyapunov functional `mfLyapunov + leaderLyapunov` for a constant kernel
`P = fun _ _ ↦ pBar`. -/
theorem hasDerivAt_mfSparseLyapunov_le_quad {P : ℝ → ℝ → ℝ} (hPs : IsSymmetricKernel P)
    (hPp : IsPosOffDiagKernel P) {pBar : ℝ} (hPconst : P = fun _ _ ↦ pBar)
    {α : Type*} {JL : Finset α} {ρF ωL k c : ℝ} (hωL : 0 ≤ ωL) (hk : k ≤ 0)
    {ν dtν : ℝ → ℝ → ℝ} {xL : ℝ → α → ℝ} {t : ℝ}
    (hsol : IsLeaderFollowerMFSolAt P JL ρF ωL k c ν dtν xL t) :
    deriv (fun s ↦ mfLyapunov c (ν s) + leaderLyapunov JL ωL c (xL s)) t ≤
      -2 * pBar * (ωL * (JL.card : ℝ)) * mfLyapunov c (ν t) -
        2 * pBar * ρF * leaderLyapunov JL ωL c (xL t) -
        2 * |k| *
          (firstMomentMeasure (empiricalMeasure JL ωL (xL t)) - (ωL * (JL.card : ℝ)) * c) ^ 2 +
        (4 * pBar - 2 * |k|) * (firstMoment (ν t) - ρF * c) *
          (firstMomentMeasure (empiricalMeasure JL ωL (xL t)) - (ωL * (JL.card : ℝ)) * c) := by
  have hd :=
    (hasDerivAt_mfFollowerLyapunov_const_kernel hPs hPconst hωL hsol).fun_add
      (hasDerivAt_mfLeaderLyapunov_const_kernel hPconst hωL hsol)
  rw [hd.deriv]
  have hQ1 :
      -(∫ z : ℝ × ℝ, P z.1 z.2 * (z.2 - z.1) ^ 2 * ν t z.1 * ν t z.2) ≤ 0 := by
    have hnonneg : 0 ≤ ∫ z : ℝ × ℝ, P z.1 z.2 * (z.2 - z.1) ^ 2 * ν t z.1 * ν t z.2 :=
      MeasureTheory.integral_nonneg fun z ↦
        mul_nonneg (mul_nonneg (mul_nonneg (hPp.nonneg z.1 z.2) (sq_nonneg _)) (hsol.1 z.1))
          (hsol.1 z.2)
    linarith
  have hQ3 :
      2 * ωL ^ 2 * ∑ i ∈ JL, ∑ j ∈ JL, (xL t i - c) * P (xL t i) (xL t j) * (xL t j - xL t i) ≤ 0 :=
    Q3_nonpos hPs hPp JL ωL c (xL t)
  have hk_prod : ∀ u : ℝ, k * u = -(|k| * u) := fun u ↦ by
    rw [abs_of_nonpos hk]
    ring
  have hsum_leader :
      firstMomentMeasure (empiricalMeasure JL ωL (xL t)) - (ωL * (JL.card : ℝ)) * c =
        ωL * ∑ j ∈ JL, (xL t j - c) := by
    rw [firstMomentMeasure_empiricalMeasure JL hωL (xL t), leaderMean_def, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul]
    ring
  have hQ46 :
      2 * ωL ^ 2 * k * (∑ i ∈ JL, (xL t i - c)) ^ 2 +
          2 * k * (firstMomentMeasure (empiricalMeasure JL ωL (xL t)) - (ωL * (JL.card : ℝ)) * c) *
            (firstMoment (ν t) - ρF * c) =
        -2 * |k| *
            (firstMomentMeasure (empiricalMeasure JL ωL (xL t)) - (ωL * (JL.card : ℝ)) * c) ^ 2 -
          2 * |k| * (firstMoment (ν t) - ρF * c) *
            (firstMomentMeasure (empiricalMeasure JL ωL (xL t)) - (ωL * (JL.card : ℝ)) * c) := by
    rw [hsum_leader]
    have h1 : 2 * ωL ^ 2 * k * (∑ i ∈ JL, (xL t i - c)) ^ 2 =
        -2 * |k| * (ωL * ∑ j ∈ JL, (xL t j - c)) ^ 2 := by
      rw [mul_assoc (2 * ωL ^ 2) k, hk_prod]
      ring
    have h2 :
        2 * k * (ωL * ∑ j ∈ JL, (xL t j - c)) * (firstMoment (ν t) - ρF * c) =
          -2 * |k| * (firstMoment (ν t) - ρF * c) * (ωL * ∑ j ∈ JL, (xL t j - c)) := by
      rw [mul_assoc 2 k, hk_prod]
      ring
    rw [h1, h2]
    ring
  linarith

/-- Cross-moment upper bound `(4 * pBar - 2 * |k|) * (m_1[ν] - ρF * c) * (m_1[η] - ρL * c)` for the
derivative of the total hybrid mean-field/microscopic sparse-control Lyapunov functional. -/
theorem hasDerivAt_mfSparseLyapunov_le_cross {P : ℝ → ℝ → ℝ} (hPs : IsSymmetricKernel P)
    (hPp : IsPosOffDiagKernel P) {pBar : ℝ} (hPconst : P = fun _ _ ↦ pBar)
    {α : Type*} {JL : Finset α} {ρF ωL k c : ℝ} (hρF : 0 ≤ ρF) (hωL : 0 ≤ ωL) (hk : k ≤ 0)
    {ν dtν : ℝ → ℝ → ℝ} {xL : ℝ → α → ℝ} {t : ℝ}
    (hsol : IsLeaderFollowerMFSolAt P JL ρF ωL k c ν dtν xL t) :
    deriv (fun s ↦ mfLyapunov c (ν s) + leaderLyapunov JL ωL c (xL s)) t ≤
      (4 * pBar - 2 * |k|) * (firstMoment (ν t) - ρF * c) *
        (firstMomentMeasure (empiricalMeasure JL ωL (xL t)) - (ωL * (JL.card : ℝ)) * c) := by
  have hp : 0 ≤ pBar := by simpa [hPconst] using hPp.nonneg 0 0
  have hquad := hasDerivAt_mfSparseLyapunov_le_quad hPs hPp hPconst hωL hk hsol
  have hLF : 0 ≤ mfLyapunov c (ν t) := mfLyapunov_nonneg c hsol.1
  have hLL : 0 ≤ leaderLyapunov JL ωL c (xL t) := leaderLyapunov_nonneg JL hωL c (xL t)
  have ht1 : 0 ≤ 2 * pBar * (ωL * (JL.card : ℝ)) * mfLyapunov c (ν t) := by positivity
  have ht2 : 0 ≤ 2 * pBar * ρF * leaderLyapunov JL ωL c (xL t) := by positivity
  have ht3 :
      0 ≤ 2 * |k| *
        (firstMomentMeasure (empiricalMeasure JL ωL (xL t)) - (ωL * (JL.card : ℝ)) * c) ^ 2 := by
    positivity
  linarith

/-- Moment-Lyapunov Cauchy--Schwarz inequality `(firstMoment f - ρF * c) ^ 2 ≤ ρF * mfLyapunov c f`
for a nonnegative integrable density `f` of total mass `ρF > 0`. -/
theorem sq_firstMoment_sub_le_mass_mul_mfLyapunov {f : ℝ → ℝ} {ρF c : ℝ} (hρF : 0 < ρF)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_int : Integrable f) (hf_mass : ∫ x : ℝ, f x = ρF)
    (hmom_int : Integrable (fun x : ℝ ↦ x * f x))
    (hsq_int : Integrable (fun x : ℝ ↦ (x - c) ^ 2 * f x)) :
    (firstMoment f - ρF * c) ^ 2 ≤ ρF * mfLyapunov c f := by
  set a : ℝ := (firstMoment f - ρF * c) / ρF
  have hsub_int : Integrable (fun x : ℝ ↦ (x - c) * f x) := by
    refine (hmom_int.sub (hf_int.const_mul c)).congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [Pi.sub_apply]
    ring
  have hsub_eq : ∫ x : ℝ, (x - c) * f x = firstMoment f - ρF * c := by
    have hfun : (fun x : ℝ ↦ (x - c) * f x) = fun x : ℝ ↦ x * f x - c * f x := by
      ext x; ring
    rw [hfun, MeasureTheory.integral_sub hmom_int (hf_int.const_mul c), ← firstMoment_def,
      MeasureTheory.integral_const_mul, hf_mass]
    ring
  have hint_a : Integrable (fun x : ℝ ↦ 2 * a * ((x - c) * f x)) := hsub_int.const_mul (2 * a)
  have hint_ab : Integrable (fun x : ℝ ↦ (x - c) ^ 2 * f x - 2 * a * ((x - c) * f x)) := by
    refine (hsq_int.sub hint_a).congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [Pi.sub_apply]
  have hint_c : Integrable (fun x : ℝ ↦ a ^ 2 * f x) := hf_int.const_mul (a ^ 2)
  have hquad_int : Integrable (fun x : ℝ ↦ ((x - c) - a) ^ 2 * f x) := by
    refine (hint_ab.add hint_c).congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [Pi.add_apply]
    ring
  have hquad_nonneg : 0 ≤ ∫ x : ℝ, ((x - c) - a) ^ 2 * f x :=
    MeasureTheory.integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (hf_nonneg x)
  have hquad_eval :
      ∫ x : ℝ, ((x - c) - a) ^ 2 * f x =
        mfLyapunov c f - 2 * a * (firstMoment f - ρF * c) + a ^ 2 * ρF := by
    have hfun :
        (fun x : ℝ ↦ ((x - c) - a) ^ 2 * f x) =
          fun x : ℝ ↦ ((x - c) ^ 2 * f x - 2 * a * ((x - c) * f x)) + a ^ 2 * f x := by
      ext x; ring
    rw [hfun, MeasureTheory.integral_add hint_ab hint_c, MeasureTheory.integral_sub hsq_int hint_a,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, mfLyapunov_def, hsub_eq,
      hf_mass]
  rw [hquad_eval] at hquad_nonneg
  have hmul_nonneg : 0 ≤ ρF * (mfLyapunov c f - 2 * a * (firstMoment f - ρF * c) + a ^ 2 * ρF) :=
    mul_nonneg hρF.le hquad_nonneg
  have hidentity :
      ρF * (mfLyapunov c f - 2 * a * (firstMoment f - ρF * c) + a ^ 2 * ρF) =
        ρF * mfLyapunov c f - (firstMoment f - ρF * c) ^ 2 := by
    simp only [a]
    field_simp [hρF.ne']
    ring
  linarith

private lemma sq_firstMoment_sub_le_of_mfSol {P : ℝ → ℝ → ℝ} {α : Type*} {JL : Finset α}
    {ρF ωL k c : ℝ} (hρF : 0 < ρF) {ν dtν : ℝ → ℝ → ℝ} {xL : ℝ → α → ℝ} {t : ℝ}
    (hsol : IsLeaderFollowerMFSolAt P JL ρF ωL k c ν dtν xL t) :
    (firstMoment (ν t) - ρF * c) ^ 2 ≤ ρF * mfLyapunov c (ν t) := by
  rcases hsol with ⟨hnonneg, hmass, hint_ν, _, _, _, ⟨_, _, _, hsq_int, _⟩, _, _, hmom_int, _⟩
  exact sq_firstMoment_sub_le_mass_mul_mfLyapunov hρF hnonneg hint_ν hmass hmom_int hsq_int

/-- Proposition 4.5: for a constant positive kernel `P = fun _ _ ↦ pBar`,
positive follower mass `ρF > 0` and leader mass `ρL = ωL * JL.card > 0`, and negative leader
feedback gain `k < 0` satisfying `(2 * pBar - |k|) ^ 2 * ρF < 4 * pBar * |k| * ρL`, there exists
`β < 0` such that the total hybrid Lyapunov functional satisfies
`d/dt (L^ν + L^η) ≤ β (L^ν + L^η)`. -/
theorem prop_LF_MF {P : ℝ → ℝ → ℝ} (hPs : IsSymmetricKernel P) (hPp : IsPosOffDiagKernel P)
    {pBar : ℝ} (hPconst : P = fun _ _ ↦ pBar)
    {α : Type*} {JL : Finset α} {ρF ρL ωL k c : ℝ} (hρF : 0 < ρF) (hρL : 0 < ρL)
    (hωL : 0 ≤ ωL) (hmassL : ωL * (JL.card : ℝ) = ρL) (hk : k < 0)
    (hgain : (2 * pBar - |k|) ^ 2 * ρF < 4 * pBar * |k| * ρL)
    {ν dtν : ℝ → ℝ → ℝ} {xL : ℝ → α → ℝ} {t : ℝ}
    (hsol : IsLeaderFollowerMFSolAt P JL ρF ωL k c ν dtν xL t) :
    ∃ β < 0,
      deriv (fun s ↦ mfLyapunov c (ν s) + leaderLyapunov JL ωL c (xL s)) t ≤
        β * (mfLyapunov c (ν t) + leaderLyapunov JL ωL c (xL t)) := by
  have hp : 0 < pBar := by simpa [hPconst] using hPp.pos_of_ne (zero_ne_one : (0 : ℝ) ≠ 1)
  refine ⟨sparseDecayRate pBar ρF ρL k, sparseDecayRate_neg hp hρF hρL hk hgain, ?_⟩
  have hquad := hasDerivAt_mfSparseLyapunov_le_quad hPs hPp hPconst hωL hk.le hsol
  rw [hmassL] at hquad
  have hLF : 0 ≤ mfLyapunov c (ν t) := mfLyapunov_nonneg c hsol.1
  have hLL : 0 ≤ leaderLyapunov JL ωL c (xL t) := leaderLyapunov_nonneg JL hωL c (xL t)
  exact hquad.trans (sparse_quadratic_form_le hLF hLL (sq_firstMoment_sub_le_of_mfSol hρF hsol) hk)

/-- Corollary of Proposition 4.5 on the explicit gain interval
`2 * pBar < |k| < 2 * pBar * (1 + min 1 (ρL / ρF))`. -/
theorem prop_LF_MF_of_gain_interval {P : ℝ → ℝ → ℝ} (hPs : IsSymmetricKernel P)
    (hPp : IsPosOffDiagKernel P) {pBar : ℝ} (hPconst : P = fun _ _ ↦ pBar)
    {α : Type*} {JL : Finset α} {ρF ρL ωL k c : ℝ} (hρF : 0 < ρF) (hρL : 0 < ρL)
    (hωL : 0 ≤ ωL) (hmassL : ωL * (JL.card : ℝ) = ρL) (hk : k < 0)
    (hk_low : 2 * pBar < |k|) (hk_high : |k| < 2 * pBar * (1 + min 1 (ρL / ρF)))
    {ν dtν : ℝ → ℝ → ℝ} {xL : ℝ → α → ℝ} {t : ℝ}
    (hsol : IsLeaderFollowerMFSolAt P JL ρF ωL k c ν dtν xL t) :
    ∃ β < 0,
      deriv (fun s ↦ mfLyapunov c (ν s) + leaderLyapunov JL ωL c (xL s)) t ≤
        β * (mfLyapunov c (ν t) + leaderLyapunov JL ωL c (xL t)) := by
  have hp : 0 < pBar := by simpa [hPconst] using hPp.pos_of_ne (zero_ne_one : (0 : ℝ) ≠ 1)
  exact prop_LF_MF hPs hPp hPconst hρF hρL hωL hmassL hk
    (gain_condition_of_interval hp hρF hρL hk_low.le hk_high) hsol

/-- Global exponential decay of `mfLyapunov + leaderLyapunov` for `t ≥ 0` under Proposition 4.5
via Grönwall's differential inequality. -/
theorem mfSparseLyapunov_le_mul_exp {P : ℝ → ℝ → ℝ} (hPs : IsSymmetricKernel P)
    (hPp : IsPosOffDiagKernel P) {pBar : ℝ} (hPconst : P = fun _ _ ↦ pBar)
    {α : Type*} {JL : Finset α} {ρF ρL ωL k c : ℝ} (hρF : 0 < ρF) (hρL : 0 < ρL)
    (hωL : 0 ≤ ωL) (hmassL : ωL * (JL.card : ℝ) = ρL) (hk : k < 0)
    (hgain : (2 * pBar - |k|) ^ 2 * ρF < 4 * pBar * |k| * ρL)
    {ν dtν : ℝ → ℝ → ℝ} {xL : ℝ → α → ℝ}
    (hsol : ∀ s : ℝ, 0 ≤ s → IsLeaderFollowerMFSolAt P JL ρF ωL k c ν dtν xL s) :
    ∃ β < 0, ∀ {t : ℝ}, 0 ≤ t →
      mfLyapunov c (ν t) + leaderLyapunov JL ωL c (xL t) ≤
        (mfLyapunov c (ν 0) + leaderLyapunov JL ωL c (xL 0)) * Real.exp (β * t) := by
  have hp : 0 < pBar := by simpa [hPconst] using hPp.pos_of_ne (zero_ne_one : (0 : ℝ) ≠ 1)
  set β : ℝ := sparseDecayRate pBar ρF ρL k
  have hβ : β < 0 := sparseDecayRate_neg hp hρF hρL hk hgain
  refine ⟨β, hβ, fun {t} ht ↦ ?_⟩
  have h :=
    TauCeti.le_mul_exp_of_hasDerivAt_le_neg_mul
      (g := fun s ↦ mfLyapunov c (ν s) + leaderLyapunov JL ωL c (xL s))
      (g' := fun s ↦
        deriv (fun r ↦ mfLyapunov c (ν r) + leaderLyapunov JL ωL c (xL r)) s)
      (T := 0) (lam := -β)
      (fun s hs ↦
        ((hasDerivAt_mfFollowerLyapunov hPs (hsol s hs)).fun_add
          (hasDerivAt_mfLeaderLyapunov (hsol s hs))).differentiableAt.hasDerivAt)
      (fun s hs ↦ by
        have hquad :=
          hasDerivAt_mfSparseLyapunov_le_quad hPs hPp hPconst hωL hk.le (hsol s hs)
        rw [hmassL] at hquad
        have hLF : 0 ≤ mfLyapunov c (ν s) := mfLyapunov_nonneg c (hsol s hs).1
        have hLL : 0 ≤ leaderLyapunov JL ωL c (xL s) := leaderLyapunov_nonneg JL hωL c (xL s)
        have hu := sq_firstMoment_sub_le_of_mfSol hρF (hsol s hs)
        have hle := hquad.trans (sparse_quadratic_form_le hLF hLL hu hk)
        linarith)
      ht
  simpa only [sub_zero, neg_mul, neg_neg] using h

end MeanFieldSparseControl

end Papers.arxiv_2503_14113
