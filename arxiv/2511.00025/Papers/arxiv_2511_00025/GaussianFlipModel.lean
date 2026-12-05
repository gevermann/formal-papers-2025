module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tadisetty Sai Yashwanth, "On the Structure
   of Floating-Point Noise in Batch-Invariant GPU Matrix Multiplication", arXiv:2511.00025,
   https://arxiv.org/abs/2511.00025. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# Independent Gaussian Noise Model and Prediction Flip Analysis

This module formalizes the independent and identically distributed (i.i.d.) Gaussian floating-point
noise model and prediction flip analysis from Tadisetty Sai Yashwanth's preprint
*"On the Structure of Floating-Point Noise in Batch-Invariant GPU Matrix Multiplication"*
(`arXiv:2511.00025`), proved under standard Lean axioms.

## Main declarations

* `argmaxFin`, `runnerUpIndex`, `logitMargin`: deterministic tie-breaking argmax (least index
  attaining the global maximum), runner-up index, and top-two logit margin on finite logit vectors.
* `rmseNoiseLevel`: empirical root-mean-square error (RMSE) noise level across trials and logits.
* `standardNormalCdf`, `modelFlipProb`: standard normal cumulative distribution function and the
  analytical flip probability under independent Gaussian perturbations.
* `iidGaussianNoise`, `iidGaussianNoise_diff_law`, `iidGaussianNoise_indepFun_coords`: multivariate
  isotropic Gaussian noise law $\mathcal{N}(0, \sigma^2 I)$, coordinate independence, and the
  distribution $\mathcal{N}(0, 2\sigma^2)$ of pairwise coordinate differences.
* `iidGaussianTwoLogitFlipProb_eq_modelFlipProb`, `modelFlipProb_le_iidGaussianFlipProb`,
  `iidGaussianFlipProb_eq_modelFlipProb_of_two`: exact two-logit flip probability, lower bound on
  the full argmax flip probability by the top-two logit margin for $K \ge 2$, and exact equality
  when $K = 2$.
* `empiricalFlipRate`, `empiricalFlipRate_eq_zero_of_coherent_shift`: empirical prediction flip
  rate across trials and its vanishing under per-sample coherent shifts.
* `appendixCLogits`, `appendixCPerturbedLogits`, `appendixC_abs_dev_gt_claimed`,
  `no_flip_of_max_abs_dev_lt_half_margin`, `appendixC_no_flip_within_claimed_dev`,
  `exists_small_margin_flip_within_claimed_dev`: formalization of the three-logit example, the
  coordinate-deviation discrepancy in the perturbed vector, and the small-margin repair.

## Source correspondence

* Section 3.1 (Hypothesis 1: i.i.d. Gaussian noise model, empirical RMSE noise level, analytical
  flip probability, and empirical flip rate).
* Appendix A (derivation of the flip probability from
  $\eta_w - \eta_r \sim \mathcal{N}(0, 2\sigma^2)$).
* Appendix B & Appendix E (empirical flip rate and vanishing under coherent shifts).
* Appendix C (three-logit prediction flip example).

## Formalization Notes

In Appendix C of `arXiv:2511.00025`, the perturbed vector
$\tilde{y} = [2.3099,\, 2.3103,\, 2.10]$ for $y = [2.31,\, 2.29,\, 2.10]$ (margin $\Delta = 0.02$)
is described as having absolute deviation $2 \times 10^{-4}$, whereas coordinate $1$ has deviation
$|2.3103 - 2.29| = 0.0203 > 2 \times 10^{-4}$ (`appendixC_abs_dev_gt_claimed`), and no perturbation
of $y$ within coordinate deviation $2 \times 10^{-4}$ can change the argmax
(`appendixC_no_flip_within_claimed_dev`). A repaired pair with margin $2 \times 10^{-4}$ and
coordinate deviations at most $1.5 \times 10^{-4} \le 2 \times 10^{-4}$ exhibiting an argmax flip
is given in `exists_small_margin_flip_within_claimed_dev`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped Matrix NNReal

namespace Papers.arxiv_2511_00025

/-! ### Deterministic Argmax and Logit Margin -/

/-- Deterministic argmax on `Fin K`, defined canonically as the least index attaining the
global maximum so that constant shifts preserve the chosen index even under ties. -/
noncomputable def argmaxFin {K : ℕ} (hK : 0 < K) (y : Fin K → ℝ) : Fin K :=
  (Finset.univ.filter fun i : Fin K ↦ ∀ j : Fin K, y j ≤ y i).min' <| by
    obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ y ⟨⟨0, hK⟩, Finset.mem_univ _⟩
    exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, fun j ↦ hm j (Finset.mem_univ j)⟩⟩

/-- Every coordinate of `y` is bounded above by `y (argmaxFin hK y)`. -/
theorem le_argmaxFin {K : ℕ} (hK : 0 < K) (y : Fin K → ℝ) (j : Fin K) :
    y j ≤ y (argmaxFin hK y) := by
  have hmem : argmaxFin hK y ∈ Finset.univ.filter (fun i : Fin K ↦ ∀ k : Fin K, y k ≤ y i) :=
    Finset.min'_mem _ _
  exact (Finset.mem_filter.mp hmem).2 j

/-- Any index strictly smaller than `argmaxFin hK y` has strictly smaller value than
`y (argmaxFin hK y)`. -/
theorem argmaxFin_lt_of_gt {K : ℕ} (hK : 0 < K) (y : Fin K → ℝ) {j : Fin K}
    (hj : j < argmaxFin hK y) : y j < y (argmaxFin hK y) := by
  have hj_not_mem :
      j ∉ Finset.univ.filter (fun i : Fin K ↦ ∀ k : Fin K, y k ≤ y i) :=
    fun hmem ↦ not_le_of_gt hj (Finset.min'_le _ j hmem)
  rw [Finset.mem_filter, not_and_or, not_forall] at hj_not_mem
  rcases hj_not_mem with hnu | ⟨k, hk⟩
  · exact absurd (Finset.mem_univ j) hnu
  · exact (lt_of_not_ge hk).trans_le (le_argmaxFin hK y k)

/-- If `i` strictly dominates all other coordinates of `y`, then `argmaxFin hK y = i`. -/
theorem argmaxFin_eq_of_strict_max {K : ℕ} (hK : 0 < K) (y : Fin K → ℝ) {i : Fin K}
    (hi : ∀ j, j ≠ i → y j < y i) : argmaxFin hK y = i := by
  by_contra hne
  exact not_le_of_gt (hi (argmaxFin hK y) hne) (le_argmaxFin hK y i)

/-- Adding a uniform constant `c` to every coordinate leaves `argmaxFin` unchanged. -/
@[simp]
theorem argmaxFin_add_const {K : ℕ} (hK : 0 < K) (y : Fin K → ℝ) (c : ℝ) :
    argmaxFin hK (fun i ↦ y i + c) = argmaxFin hK y := by
  have hmem₁ : argmaxFin hK y ∈ Finset.univ.filter (fun i : Fin K ↦ ∀ j : Fin K, y j ≤ y i) :=
    Finset.min'_mem _ _
  have hmem₂ : argmaxFin hK (fun i ↦ y i + c) ∈
      Finset.univ.filter (fun i : Fin K ↦ ∀ j : Fin K, y j + c ≤ y i + c) :=
    Finset.min'_mem _ _
  refine le_antisymm ?_ ?_
  · exact Finset.min'_le _ (argmaxFin hK y)
      (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun j ↦ add_le_add_left ((Finset.mem_filter.mp hmem₁).2 j) c⟩)
  · exact Finset.min'_le _ (argmaxFin hK (fun i ↦ y i + c))
      (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,
          fun j ↦ (add_le_add_iff_right c).mp ((Finset.mem_filter.mp hmem₂).2 j)⟩)

/-- Scaling every coordinate by a positive constant `a > 0` leaves `argmaxFin` unchanged. -/
theorem argmaxFin_mul_pos {K : ℕ} (hK : 0 < K) (y : Fin K → ℝ) {a : ℝ} (ha : 0 < a) :
    argmaxFin hK (fun i ↦ a * y i) = argmaxFin hK y := by
  have hmem₁ : argmaxFin hK y ∈ Finset.univ.filter (fun i : Fin K ↦ ∀ j : Fin K, y j ≤ y i) :=
    Finset.min'_mem _ _
  have hmem₂ : argmaxFin hK (fun i ↦ a * y i) ∈
      Finset.univ.filter (fun i : Fin K ↦ ∀ j : Fin K, a * y j ≤ a * y i) :=
    Finset.min'_mem _ _
  refine le_antisymm ?_ ?_
  · exact Finset.min'_le _ (argmaxFin hK y)
      (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,
          fun j ↦ mul_le_mul_of_nonneg_left ((Finset.mem_filter.mp hmem₁).2 j) ha.le⟩)
  · exact Finset.min'_le _ (argmaxFin hK (fun i ↦ a * y i))
      (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,
          fun j ↦ (mul_le_mul_iff_right₀ ha).mp ((Finset.mem_filter.mp hmem₂).2 j)⟩)

/-- If a perturbation `η` keeps the winner strictly ahead of every competitor, the argmax does
not change. -/
theorem argmaxFin_eq_of_perturbation_lt_margin {K : ℕ} (hK : 0 < K) (y η : Fin K → ℝ)
    (hmargin : ∀ j, j ≠ argmaxFin hK y →
      y j + η j < y (argmaxFin hK y) + η (argmaxFin hK y)) :
    argmaxFin hK (fun i ↦ y i + η i) = argmaxFin hK y :=
  argmaxFin_eq_of_strict_max hK (fun i ↦ y i + η i) hmargin

/-- If some competitor `r` strictly exceeds the winner after perturbation,
a prediction flip occurs. -/
theorem argmaxFin_ne_of_competitor_gt {K : ℕ} (hK : 0 < K) (y η : Fin K → ℝ) {r : Fin K}
    (hflip : y (argmaxFin hK y) + η (argmaxFin hK y) < y r + η r) :
    argmaxFin hK (fun i ↦ y i + η i) ≠ argmaxFin hK y := by
  intro heq
  have hle := le_argmaxFin hK (fun i ↦ y i + η i) r
  rw [heq] at hle
  exact not_le_of_gt hflip hle

/-- Canonical runner-up index on `Fin K` for `2 ≤ K`, defined as the least index distinct
from `argmaxFin` attaining the second-highest value. -/
noncomputable def runnerUpIndex {K : ℕ} (hK : 2 ≤ K) (y : Fin K → ℝ) : Fin K :=
  (Finset.univ.filter fun i : Fin K ↦
    i ≠ argmaxFin (by omega) y ∧
      ∀ j : Fin K, j ≠ argmaxFin (by omega) y → y j ≤ y i).min' <| by
    set w : Fin K := argmaxFin (by omega) y
    have hothers : (Finset.univ.erase w).Nonempty := by
      by_cases hw : w = ⟨0, by omega⟩
      · refine ⟨⟨1, hK⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
        intro h1
        rw [hw, Fin.ext_iff] at h1
        exact one_ne_zero h1
      · exact ⟨⟨0, by omega⟩, Finset.mem_erase.mpr ⟨Ne.symm hw, Finset.mem_univ _⟩⟩
    obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image (Finset.univ.erase w) y hothers
    exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, Finset.ne_of_mem_erase hm_mem,
      fun j hj ↦ hm_max j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)⟩⟩

/-- The runner-up index is always distinct from the argmax index. -/
theorem runnerUpIndex_ne_argmaxFin {K : ℕ} (hK : 2 ≤ K) (y : Fin K → ℝ) :
    runnerUpIndex hK y ≠ argmaxFin (by omega) y := by
  have hmem : runnerUpIndex hK y ∈ Finset.univ.filter (fun i : Fin K ↦
      i ≠ argmaxFin (by omega) y ∧ ∀ j : Fin K, j ≠ argmaxFin (by omega) y → y j ≤ y i) :=
    Finset.min'_mem _ _
  exact (Finset.mem_filter.mp hmem).2.1

/-- Every index distinct from `argmaxFin` has logit at most the runner-up logit. -/
theorem le_runnerUpLogit_of_ne {K : ℕ} (hK : 2 ≤ K) (y : Fin K → ℝ) {j : Fin K}
    (hj : j ≠ argmaxFin (by omega) y) : y j ≤ y (runnerUpIndex hK y) := by
  have hmem : runnerUpIndex hK y ∈ Finset.univ.filter (fun i : Fin K ↦
      i ≠ argmaxFin (by omega) y ∧ ∀ k : Fin K, k ≠ argmaxFin (by omega) y → y k ≤ y i) :=
    Finset.min'_mem _ _
  exact (Finset.mem_filter.mp hmem).2.2 j hj

/-- If `r ≠ argmaxFin` strictly dominates all other non-argmax indices, then
`runnerUpIndex hK y = r`. -/
theorem runnerUpIndex_eq_of_strict_max {K : ℕ} (hK : 2 ≤ K) (y : Fin K → ℝ) {r : Fin K}
    (hr_ne : r ≠ argmaxFin (by omega) y)
    (hr : ∀ j, j ≠ argmaxFin (by omega) y → j ≠ r → y j < y r) :
    runnerUpIndex hK y = r := by
  by_contra hne
  exact not_le_of_gt (hr (runnerUpIndex hK y) (runnerUpIndex_ne_argmaxFin hK y) hne)
    (le_runnerUpLogit_of_ne hK y hr_ne)

/-- Adding a uniform constant `c` to every coordinate leaves `runnerUpIndex` unchanged. -/
@[simp]
theorem runnerUpIndex_add_const {K : ℕ} (hK : 2 ≤ K) (y : Fin K → ℝ) (c : ℝ) :
    runnerUpIndex hK (fun i ↦ y i + c) = runnerUpIndex hK y := by
  have hmem₁ : runnerUpIndex hK y ∈ Finset.univ.filter (fun i : Fin K ↦
      i ≠ argmaxFin (by omega) y ∧ ∀ j : Fin K, j ≠ argmaxFin (by omega) y → y j ≤ y i) :=
    Finset.min'_mem _ _
  have hmem₂ : runnerUpIndex hK (fun i ↦ y i + c) ∈ Finset.univ.filter (fun i : Fin K ↦
      i ≠ argmaxFin (by omega) (fun k ↦ y k + c) ∧
        ∀ j : Fin K, j ≠ argmaxFin (by omega) (fun k ↦ y k + c) → y j + c ≤ y i + c) :=
    Finset.min'_mem _ _
  have h1 := (Finset.mem_filter.mp hmem₁).2
  have h2 := (Finset.mem_filter.mp hmem₂).2
  refine le_antisymm ?_ ?_
  · refine Finset.min'_le _ (runnerUpIndex hK y) ?_
    rw [Finset.mem_filter, argmaxFin_add_const]
    exact ⟨Finset.mem_univ _, h1.1, fun j hj ↦ add_le_add_left (h1.2 j hj) c⟩
  · refine Finset.min'_le _ (runnerUpIndex hK (fun i ↦ y i + c)) ?_
    rw [Finset.mem_filter]
    rw [argmaxFin_add_const] at h2
    exact ⟨Finset.mem_univ _, h2.1, fun j hj ↦ (add_le_add_iff_right c).mp (h2.2 j hj)⟩

/-- The logit margin `Δ = y_w - y_r` between the top logit and runner-up logit. -/
noncomputable def logitMargin {K : ℕ} (hK : 2 ≤ K) (y : Fin K → ℝ) : ℝ :=
  y (argmaxFin (by omega) y) - y (runnerUpIndex hK y)

/-- Defining equation for `logitMargin`. -/
theorem logitMargin_def {K : ℕ} (hK : 2 ≤ K) (y : Fin K → ℝ) :
    logitMargin hK y = y (argmaxFin (by omega) y) - y (runnerUpIndex hK y) :=
  rfl

/-- The logit margin is always nonnegative. -/
theorem logitMargin_nonneg {K : ℕ} (hK : 2 ≤ K) (y : Fin K → ℝ) :
    0 ≤ logitMargin hK y :=
  sub_nonneg.mpr (le_argmaxFin (by omega) y (runnerUpIndex hK y))

/-- When the maximum logit is uniquely attained, the logit margin is strictly positive. -/
theorem logitMargin_pos_of_unique_max {K : ℕ} (hK : 2 ≤ K) (y : Fin K → ℝ)
    (huniq : ∀ j, j ≠ argmaxFin (by omega) y → y j < y (argmaxFin (by omega) y)) :
    0 < logitMargin hK y :=
  sub_pos.mpr (huniq (runnerUpIndex hK y) (runnerUpIndex_ne_argmaxFin hK y))

/-- For any competitor `j ≠ argmaxFin`, the logit gap `y_w - y_j` is at least `logitMargin`. -/
theorem logitMargin_le_sub_of_ne {K : ℕ} (hK : 2 ≤ K) (y : Fin K → ℝ) {j : Fin K}
    (hj : j ≠ argmaxFin (by omega) y) :
    logitMargin hK y ≤ y (argmaxFin (by omega) y) - y j :=
  sub_le_sub_left (le_runnerUpLogit_of_ne hK y hj) _

/-- Adding a uniform constant `c` to every coordinate leaves `logitMargin` unchanged. -/
@[simp]
theorem logitMargin_add_const {K : ℕ} (hK : 2 ≤ K) (y : Fin K → ℝ) (c : ℝ) :
    logitMargin hK (fun i ↦ y i + c) = logitMargin hK y := by
  simp only [logitMargin_def, argmaxFin_add_const, runnerUpIndex_add_const]
  ring

/-! ### Empirical RMSE Noise Level -/

/-- Empirical root-mean-square error (RMSE) noise level estimated across `N` trials and
`K` output logits. -/
noncomputable def rmseNoiseLevel {N K : ℕ} (y yTilde : Fin N → Fin K → ℝ) : ℝ :=
  √((1 / ((N : ℝ) * K)) * ∑ i : Fin N, ∑ j : Fin K, (yTilde i j - y i j) ^ 2)

/-- Defining equation for `rmseNoiseLevel`. -/
theorem rmseNoiseLevel_def {N K : ℕ} (y yTilde : Fin N → Fin K → ℝ) :
    rmseNoiseLevel y yTilde =
      √((1 / ((N : ℝ) * K)) * ∑ i : Fin N, ∑ j : Fin K, (yTilde i j - y i j) ^ 2) :=
  rfl

/-- The empirical RMSE noise level is always nonnegative. -/
theorem rmseNoiseLevel_nonneg {N K : ℕ} (y yTilde : Fin N → Fin K → ℝ) :
    0 ≤ rmseNoiseLevel y yTilde :=
  Real.sqrt_nonneg _

private lemma rmseNoiseLevel_inner_nonneg {N K : ℕ} (y yTilde : Fin N → Fin K → ℝ) :
    0 ≤ (1 / ((N : ℝ) * K)) * ∑ i : Fin N, ∑ j : Fin K, (yTilde i j - y i j) ^ 2 := by
  positivity

/-- The squared empirical RMSE noise level equals the average squared coordinate error. -/
theorem rmseNoiseLevel_sq {N K : ℕ}
    (y yTilde : Fin N → Fin K → ℝ) :
    rmseNoiseLevel y yTilde ^ 2 =
      (1 / ((N : ℝ) * K)) * ∑ i : Fin N, ∑ j : Fin K, (yTilde i j - y i j) ^ 2 :=
  Real.sq_sqrt (rmseNoiseLevel_inner_nonneg y yTilde)

/-- For `0 < N` and `0 < K`, the empirical RMSE noise level vanishes if and only if
`yTilde = y`. -/
theorem rmseNoiseLevel_eq_zero_iff {N K : ℕ} (hN : 0 < N) (hK : 0 < K)
    (y yTilde : Fin N → Fin K → ℝ) :
    rmseNoiseLevel y yTilde = 0 ↔ yTilde = y := by
  have hNK : (0 : ℝ) < (N : ℝ) * K := by positivity
  rw [rmseNoiseLevel_def, Real.sqrt_eq_zero (rmseNoiseLevel_inner_nonneg y yTilde),
    mul_eq_zero, one_div, inv_eq_zero, or_iff_right hNK.ne']
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _)]
  simp_rw [Finset.mem_univ, forall_true_left,
    Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _), Finset.mem_univ, forall_true_left,
    sq_eq_zero_iff, sub_eq_zero, funext_iff]

/-- For `0 < N` and `0 < K`, any nonzero discrepancy `yTilde ≠ y` yields a strictly positive
empirical RMSE noise level. -/
theorem rmseNoiseLevel_pos_of_ne {N K : ℕ} (hN : 0 < N) (hK : 0 < K)
    {y yTilde : Fin N → Fin K → ℝ} (hne : yTilde ≠ y) :
    0 < rmseNoiseLevel y yTilde :=
  lt_of_le_of_ne (rmseNoiseLevel_nonneg y yTilde)
    (Ne.symm ((rmseNoiseLevel_eq_zero_iff hN hK y yTilde).not.mpr hne))

/-- Under a uniform constant shift `yTilde i j = y i j + c` across `0 < N` trials and `0 < K`
logits, the empirical RMSE noise level equals `|c|`. -/
theorem rmseNoiseLevel_const_shift {N K : ℕ} (hN : 0 < N) (hK : 0 < K)
    (y : Fin N → Fin K → ℝ) (c : ℝ) :
    rmseNoiseLevel y (fun i j ↦ y i j + c) = |c| := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  rw [rmseNoiseLevel_def]
  simp only [add_sub_cancel_left, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hsimp : (1 / ((N : ℝ) * K)) * ((N : ℝ) * ((K : ℝ) * c ^ 2)) = c ^ 2 := by
    field_simp
  rw [hsimp, Real.sqrt_sq_eq_abs]

/-! ### Standard Normal CDF, Analytical Flip Probability, and Multivariate Gaussian Model -/

/-- The standard normal cumulative distribution function `Φ(x)`. -/
noncomputable def standardNormalCdf (x : ℝ) : ℝ :=
  ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x

/-- Defining equation for `standardNormalCdf`. -/
theorem standardNormalCdf_def (x : ℝ) :
    standardNormalCdf x = ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x :=
  rfl

/-- Analytical prediction flip probability `Φ(-Δ / (σ * √2))` under i.i.d. Gaussian noise of
standard deviation `σ` and logit margin `Δ`. -/
noncomputable def modelFlipProb (Δ σ : ℝ) : ℝ :=
  standardNormalCdf (-Δ / (σ * √2))

/-- Defining equation for `modelFlipProb`. -/
theorem modelFlipProb_def (Δ σ : ℝ) :
    modelFlipProb Δ σ = standardNormalCdf (-Δ / (σ * √2)) :=
  rfl

/-- Closed-form expression for `modelFlipProb` in terms of the Gauss error function `erf`. -/
theorem modelFlipProb_eq_erf (Δ σ : ℝ) :
    modelFlipProb Δ σ = (1 - TauCeti.Real.erf (Δ / (2 * σ))) / 2 := by
  rw [modelFlipProb_def, standardNormalCdf_def, TauCeti.Probability.cdf_gaussianReal_zero_one]
  have harg : (-Δ / (σ * √2)) / √2 = -(Δ / (2 * σ)) := by
    by_cases hσ : σ = 0
    · simp [hσ]
    · have hsq : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt zero_le_two
      rw [div_div, mul_assoc, hsq, neg_div, mul_comm σ 2]
  rw [harg, TauCeti.Real.erf_neg, sub_eq_add_neg]

/-- `modelFlipProb Δ σ` is strictly positive. -/
theorem modelFlipProb_pos (Δ σ : ℝ) :
    0 < modelFlipProb Δ σ :=
  TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero (-Δ / (σ * √2))

/-- `modelFlipProb Δ σ` is strictly less than `1`. -/
theorem modelFlipProb_lt_one (Δ σ : ℝ) :
    modelFlipProb Δ σ < 1 :=
  TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero (-Δ / (σ * √2))

/-- For positive logit margin `0 < Δ` and positive noise level `0 < σ`,
`modelFlipProb Δ σ < 1 / 2`. -/
theorem modelFlipProb_lt_half {Δ σ : ℝ} (hΔ : 0 < Δ) (hσ : 0 < σ) :
    modelFlipProb Δ σ < 1 / 2 := by
  have hneg : -Δ / (σ * √2) < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hΔ) (by positivity)
  calc
    modelFlipProb Δ σ = cdf (gaussianReal 0 1) (-Δ / (σ * √2)) := rfl
    _ < cdf (gaussianReal 0 1) 0 :=
      TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero hneg
    _ = 1 / 2 := TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero

/-- At zero logit margin `Δ = 0`, the flip probability is `1 / 2`. -/
theorem modelFlipProb_zero_margin (σ : ℝ) :
    modelFlipProb 0 σ = 1 / 2 := by
  simp [modelFlipProb_def, standardNormalCdf_def, TauCeti.Probability.cdf_gaussianReal_self]

/-- For fixed positive noise level `0 < σ`, `modelFlipProb · σ` is strictly antitone in the
logit margin `Δ`. -/
theorem modelFlipProb_strictAnti_margin {σ : ℝ} (hσ : 0 < σ) :
    StrictAnti (fun Δ ↦ modelFlipProb Δ σ) := by
  intro Δ₁ Δ₂ hΔ
  have hden : 0 < σ * √2 := by positivity
  have harg : -Δ₂ / (σ * √2) < -Δ₁ / (σ * √2) :=
    div_lt_div_of_pos_right (neg_lt_neg hΔ) hden
  exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero harg

/-- For positive logit margin `0 < Δ`, `modelFlipProb Δ ·` is strictly increasing in `σ` on
`(0, ∞)`. -/
theorem modelFlipProb_strictMono_noise {Δ : ℝ} (hΔ : 0 < Δ) {σ₁ σ₂ : ℝ}
    (hσ₁ : 0 < σ₁) (hσ : σ₁ < σ₂) :
    modelFlipProb Δ σ₁ < modelFlipProb Δ σ₂ := by
  have hden₁ : 0 < σ₁ * √2 := by positivity
  have hden_lt : σ₁ * √2 < σ₂ * √2 := mul_lt_mul_of_pos_right hσ (by positivity)
  have hdiv : Δ / (σ₂ * √2) < Δ / (σ₁ * √2) := div_lt_div_of_pos_left hΔ hden₁ hden_lt
  have harg : -Δ / (σ₁ * √2) < -Δ / (σ₂ * √2) := by
    simpa only [neg_div] using neg_lt_neg hdiv
  exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero harg

/-- Boundary value of `modelFlipProb` at `σ = 0` under totalized real division:
`-Δ / (0 * √2) = 0`, so `modelFlipProb Δ 0 = 1 / 2`. -/
theorem modelFlipProb_zero_sigma (Δ : ℝ) :
    modelFlipProb Δ 0 = 1 / 2 := by
  simp [modelFlipProb_def, standardNormalCdf_def, TauCeti.Probability.cdf_gaussianReal_self]

/-- Multivariate i.i.d. Gaussian noise distribution `𝓝(0, σ² I)` on `EuclideanSpace ℝ (Fin K)`. -/
noncomputable def iidGaussianNoise (K : ℕ) (σ : ℝ) : Measure (EuclideanSpace ℝ (Fin K)) :=
  ProbabilityTheory.multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix (Fin K) (Fin K) ℝ))

private lemma iidGaussianNoise_cov_posSemidef (K : ℕ) (σ : ℝ) :
    ((σ ^ 2) • (1 : Matrix (Fin K) (Fin K) ℝ)).PosSemidef :=
  Matrix.PosSemidef.one.smul (sq_nonneg σ)

/-- The multivariate i.i.d. Gaussian noise law `iidGaussianNoise K σ` is a probability
measure. -/
instance isProbabilityMeasure_iidGaussianNoise (K : ℕ) (σ : ℝ) :
    MeasureTheory.IsProbabilityMeasure (iidGaussianNoise K σ) := by
  rw [iidGaussianNoise]
  infer_instance

private instance isGaussian_iidGaussianNoise (K : ℕ) (σ : ℝ) :
    ProbabilityTheory.IsGaussian (iidGaussianNoise K σ) := by
  rw [iidGaussianNoise]
  infer_instance

/-- Under `iidGaussianNoise K σ`, any two distinct coordinates `w ≠ r` are independent random
variables. -/
theorem iidGaussianNoise_indepFun_coords {K : ℕ} (σ : ℝ) {w r : Fin K} (hwr : w ≠ r) :
    ProbabilityTheory.IndepFun
      (fun η : EuclideanSpace ℝ (Fin K) ↦ η w)
      (fun η : EuclideanSpace ℝ (Fin K) ↦ η r)
      (iidGaussianNoise K σ) := by
  have hgauss : HasGaussianLaw (fun η : EuclideanSpace ℝ (Fin K) ↦ (η w, η r))
      (iidGaussianNoise K σ) := by
    have hid : HasGaussianLaw id (iidGaussianNoise K σ) := IsGaussian.hasGaussianLaw_id
    exact hid.map ((EuclideanSpace.proj w).prod (EuclideanSpace.proj r))
  refine hgauss.indepFun_of_covariance_eq_zero ?_
  rw [iidGaussianNoise,
    covariance_eval_multivariateGaussian (iidGaussianNoise_cov_posSemidef K σ) w r]
  simp [Matrix.one_apply_ne hwr]

/-- Under `iidGaussianNoise K σ`, the difference `η w - η r` of two distinct coordinates
follows a centered real Gaussian distribution with variance `2 * σ ^ 2`. -/
theorem iidGaussianNoise_diff_law {K : ℕ} (σ : ℝ) {w r : Fin K} (hwr : w ≠ r) :
    (iidGaussianNoise K σ).map (fun η ↦ η w - η r) =
      ProbabilityTheory.gaussianReal 0 (2 * σ ^ 2).toNNReal := by
  let L : EuclideanSpace ℝ (Fin K) →L[ℝ] ℝ :=
    EuclideanSpace.proj w - EuclideanSpace.proj r
  have hL_coe : (⇑L : EuclideanSpace ℝ (Fin K) → ℝ) =
      fun η : EuclideanSpace ℝ (Fin K) ↦ η w - η r := rfl
  have hL_sub : (fun η : EuclideanSpace ℝ (Fin K) ↦ η w - η r) =
      (fun η : EuclideanSpace ℝ (Fin K) ↦ η w) - (fun η ↦ η r) := rfl
  have hmap : (iidGaussianNoise K σ).map L =
      gaussianReal ((iidGaussianNoise K σ)[L]) (Var[L; iidGaussianNoise K σ]).toNNReal :=
    IsGaussian.map_eq_gaussianReal L
  have hmean : (iidGaussianNoise K σ)[L] = 0 := by
    rw [L.integral_comp_id_comm IsGaussian.integrable_id, iidGaussianNoise,
      integral_id_multivariateGaussian, map_zero]
  have hXw : MemLp (fun η : EuclideanSpace ℝ (Fin K) ↦ η w) 2 (iidGaussianNoise K σ) :=
    IsGaussian.memLp_dual (iidGaussianNoise K σ) (EuclideanSpace.proj w) 2 (by simp)
  have hXr : MemLp (fun η : EuclideanSpace ℝ (Fin K) ↦ η r) 2 (iidGaussianNoise K σ) :=
    IsGaussian.memLp_dual (iidGaussianNoise K σ) (EuclideanSpace.proj r) 2 (by simp)
  have hS := iidGaussianNoise_cov_posSemidef K σ
  have hvw : Var[fun η : EuclideanSpace ℝ (Fin K) ↦ η w; iidGaussianNoise K σ] = σ ^ 2 := by
    rw [iidGaussianNoise, variance_eval_multivariateGaussian hS w]
    simp
  have hvr : Var[fun η : EuclideanSpace ℝ (Fin K) ↦ η r; iidGaussianNoise K σ] = σ ^ 2 := by
    rw [iidGaussianNoise, variance_eval_multivariateGaussian hS r]
    simp
  have hcov : cov[fun η : EuclideanSpace ℝ (Fin K) ↦ η w,
      fun η : EuclideanSpace ℝ (Fin K) ↦ η r; iidGaussianNoise K σ] = 0 := by
    rw [iidGaussianNoise, covariance_eval_multivariateGaussian hS w r]
    simp [Matrix.one_apply_ne hwr]
  have hvar : Var[L; iidGaussianNoise K σ] = 2 * σ ^ 2 := by
    rw [hL_coe, hL_sub, variance_sub hXw hXr, hvw, hvr, hcov]
    ring
  rw [hL_coe] at hmap hmean hvar
  rw [hmap, hmean, hvar]

/-- For two distinct logits `w ≠ r` and positive noise level `0 < σ`, the probability under
`iidGaussianNoise K σ` that `y w + η w < y r + η r` equals `modelFlipProb (y w - y r) σ`. -/
theorem iidGaussianTwoLogitFlipProb_eq_modelFlipProb {K : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (y : Fin K → ℝ) {w r : Fin K} (hwr : w ≠ r) :
    (iidGaussianNoise K σ).real {η | y w + η w < y r + η r} =
      modelFlipProb (y w - y r) σ := by
  let v : ℝ≥0 := (2 * σ ^ 2).toNNReal
  have hv_pos : 0 < 2 * σ ^ 2 := by positivity
  have hv_coe : (v : ℝ) = 2 * σ ^ 2 := Real.coe_toNNReal _ hv_pos.le
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hcoe0 : (v : ℝ) = 0 := by simp [hv0]
    linarith
  have hset : {η : EuclideanSpace ℝ (Fin K) | y w + η w < y r + η r} =
      (fun η : EuclideanSpace ℝ (Fin K) ↦ η w - η r) ⁻¹' Set.Iio (-(y w - y r)) := by
    ext η
    change y w + η w < y r + η r ↔ η w - η r < -(y w - y r)
    constructor <;> intro h <;> linarith
  have hmeas_diff : Measurable (fun η : EuclideanSpace ℝ (Fin K) ↦ η w - η r) := by
    fun_prop
  rw [hset, ← map_measureReal_apply hmeas_diff measurableSet_Iio,
    iidGaussianNoise_diff_law σ hwr]
  have hns := ProbabilityTheory.nullSingletonClass_gaussianReal (μ := 0) hv_ne
  have hIic : Set.Iic (-(y w - y r)) = Set.Iio (-(y w - y r)) ∪ {-(y w - y r)} :=
    Set.Iio_union_right.symm
  have hdisj : Disjoint (Set.Iio (-(y w - y r))) {-(y w - y r)} :=
    Set.disjoint_singleton_right.mpr (lt_irrefl _)
  have hsingleton : (gaussianReal 0 v).real {-(y w - y r)} = 0 := by
    simp [measureReal_def]
  have hIio_eq_cdf : (gaussianReal 0 v).real (Set.Iio (-(y w - y r))) =
      cdf (gaussianReal 0 v) (-(y w - y r)) := by
    rw [cdf_eq_real, hIic, measureReal_union hdisj (measurableSet_singleton _),
      hsingleton, add_zero]
  rw [hIio_eq_cdf, TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hv_ne (-(y w - y r))]
  have hsqrt : √(v : ℝ) = σ * √2 := by
    rw [hv_coe, mul_comm 2 (σ ^ 2), Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ.le]
  rw [sub_zero, hsqrt]
  rfl

/-- For `2 ≤ K` and `0 < σ`, the analytical flip probability evaluated at `logitMargin hK y`
lower-bounds the true argmax flip probability under `iidGaussianNoise K σ`. -/
theorem modelFlipProb_le_iidGaussianFlipProb {K : ℕ} (hK : 2 ≤ K) {σ : ℝ} (hσ : 0 < σ)
    (y : Fin K → ℝ) :
    modelFlipProb (logitMargin hK y) σ ≤
      (iidGaussianNoise K σ).real
        {η | argmaxFin (by omega) (fun i ↦ y i + η i) ≠ argmaxFin (by omega) y} := by
  set w : Fin K := argmaxFin (by omega) y
  set r : Fin K := runnerUpIndex hK y
  have hwr : w ≠ r := (runnerUpIndex_ne_argmaxFin hK y).symm
  rw [logitMargin_def, ← iidGaussianTwoLogitFlipProb_eq_modelFlipProb hσ y hwr]
  refine measureReal_mono fun η (hη : y w + η w < y r + η r) ↦ ?_
  exact argmaxFin_ne_of_competitor_gt (by omega) y η hη

/-- For `K = 2` and `0 < σ`, the argmax flip probability under `iidGaussianNoise 2 σ` equals
`modelFlipProb (logitMargin (by omega) y) σ`. -/
theorem iidGaussianFlipProb_eq_modelFlipProb_of_two {σ : ℝ} (hσ : 0 < σ) (y : Fin 2 → ℝ) :
    (iidGaussianNoise 2 σ).real
        {η | argmaxFin (by omega) (fun i ↦ y i + η i) ≠ argmaxFin (by omega) y} =
      modelFlipProb (logitMargin (by omega) y) σ := by
  set w : Fin 2 := argmaxFin (by omega) y
  set r : Fin 2 := runnerUpIndex (by omega : 2 ≤ 2) y
  have hwr : w ≠ r := (runnerUpIndex_ne_argmaxFin (by omega : 2 ≤ 2) y).symm
  let A : Set (EuclideanSpace ℝ (Fin 2)) := {η | y w + η w < y r + η r}
  let B : Set (EuclideanSpace ℝ (Fin 2)) :=
    {η | argmaxFin (by omega) (fun i ↦ y i + η i) ≠ w}
  let N₀ : Set (EuclideanSpace ℝ (Fin 2)) := {η | η w - η r = -(y w - y r)}
  have hAB : A ⊆ B := fun η (hη : y w + η w < y r + η r) ↦
    argmaxFin_ne_of_competitor_gt (by omega) y η hη
  have hBAN : B ⊆ A ∪ N₀ := by
    intro η (hηB : argmaxFin (by omega) (fun i ↦ y i + η i) ≠ w)
    by_cases hηA : η ∈ A
    · exact Or.inl hηA
    · refine Or.inr ?_
      have hle : y r + η r ≤ y w + η w := not_lt.mp hηA
      have heq : y r + η r = y w + η w := by
        by_contra hne
        have hlt : y r + η r < y w + η w := lt_of_le_of_ne hle hne
        have hmargin : ∀ j : Fin 2, j ≠ w → y j + η j < y w + η w := by
          intro j hj
          have hjr : j = r := Fin.ext (by
            have hw2 := w.isLt
            have hr2 := r.isLt
            have hj2 := j.isLt
            have hwr_val : w.val ≠ r.val := Fin.val_ne_of_ne hwr
            have hjw_val : j.val ≠ w.val := Fin.val_ne_of_ne hj
            omega)
          rwa [hjr]
        exact hηB (argmaxFin_eq_of_perturbation_lt_margin (by omega) y η hmargin)
      change η w - η r = -(y w - y r)
      linarith
  let v : ℝ≥0 := (2 * σ ^ 2).toNNReal
  have hv_pos : 0 < 2 * σ ^ 2 := by positivity
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hcoe0 : (v : ℝ) = 0 := by simp [hv0]
    linarith [Real.coe_toNNReal (2 * σ ^ 2) hv_pos.le]
  have hns := ProbabilityTheory.nullSingletonClass_gaussianReal (μ := 0) hv_ne
  have hmeas_diff : Measurable (fun η : EuclideanSpace ℝ (Fin 2) ↦ η w - η r) := by
    fun_prop
  have hN₀_zero : (iidGaussianNoise 2 σ).real N₀ = 0 := by
    have hpre : N₀ = (fun η : EuclideanSpace ℝ (Fin 2) ↦ η w - η r) ⁻¹' {-(y w - y r)} := by
      ext η
      simp [N₀]
    rw [hpre, ← map_measureReal_apply hmeas_diff (measurableSet_singleton _),
      iidGaussianNoise_diff_law σ hwr]
    simp [measureReal_def]
  have hle₁ : (iidGaussianNoise 2 σ).real A ≤ (iidGaussianNoise 2 σ).real B :=
    measureReal_mono hAB
  have hle₂ : (iidGaussianNoise 2 σ).real B ≤ (iidGaussianNoise 2 σ).real A := by
    calc
      (iidGaussianNoise 2 σ).real B
          ≤ (iidGaussianNoise 2 σ).real (A ∪ N₀) := measureReal_mono hBAN
      _ ≤ (iidGaussianNoise 2 σ).real A + (iidGaussianNoise 2 σ).real N₀ :=
          measureReal_union_le A N₀
      _ = (iidGaussianNoise 2 σ).real A := by rw [hN₀_zero, add_zero]
  rw [le_antisymm hle₂ hle₁, iidGaussianTwoLogitFlipProb_eq_modelFlipProb hσ y hwr, logitMargin_def]

/-! ### Empirical Flip Rate -/

/-- Empirical prediction flip rate across `N` trials comparing `argmaxFin` of ideal logits `y`
and perturbed logits `yTilde`. -/
noncomputable def empiricalFlipRate {N K : ℕ} (hK : 0 < K)
    (y yTilde : Fin N → Fin K → ℝ) : ℝ :=
  ((Finset.univ.filter fun i : Fin N ↦ argmaxFin hK (y i) ≠ argmaxFin hK (yTilde i)).card : ℝ) /
    N

/-- Defining equation for `empiricalFlipRate`. -/
theorem empiricalFlipRate_def {N K : ℕ} (hK : 0 < K) (y yTilde : Fin N → Fin K → ℝ) :
    empiricalFlipRate hK y yTilde =
      ((Finset.univ.filter fun i : Fin N ↦
        argmaxFin hK (y i) ≠ argmaxFin hK (yTilde i)).card : ℝ) / N :=
  rfl

/-- The empirical prediction flip rate is always nonnegative. -/
theorem empiricalFlipRate_nonneg {N K : ℕ} (hK : 0 < K) (y yTilde : Fin N → Fin K → ℝ) :
    0 ≤ empiricalFlipRate hK y yTilde := by
  rw [empiricalFlipRate_def]
  positivity

/-- For `0 < N`, the empirical prediction flip rate is at most `1`. -/
theorem empiricalFlipRate_le_one {N K : ℕ} (hN : 0 < N) (hK : 0 < K)
    (y yTilde : Fin N → Fin K → ℝ) :
    empiricalFlipRate hK y yTilde ≤ 1 := by
  rw [empiricalFlipRate_def]
  have hcard : ((Finset.univ.filter fun i : Fin N ↦
      argmaxFin hK (y i) ≠ argmaxFin hK (yTilde i)).card : ℝ) ≤ N := by
    exact_mod_cast (Finset.card_filter_le Finset.univ _).trans_eq (Finset.card_fin N)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  exact (div_le_one hNpos).mpr hcard

/-- For `0 < N`, the empirical prediction flip rate vanishes if and only if every trial
preserves `argmaxFin`. -/
theorem empiricalFlipRate_eq_zero_iff {N K : ℕ} (hN : 0 < N) (hK : 0 < K)
    (y yTilde : Fin N → Fin K → ℝ) :
    empiricalFlipRate hK y yTilde = 0 ↔
      ∀ i : Fin N, argmaxFin hK (y i) = argmaxFin hK (yTilde i) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [empiricalFlipRate_def, div_eq_zero_iff, or_iff_left hN0, Nat.cast_eq_zero,
    Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp

/-- If the perturbation acts as a per-sample coherent shift `yTilde i j = y i j + c i`, then
the empirical prediction flip rate is identically `0`. -/
theorem empiricalFlipRate_eq_zero_of_coherent_shift {N K : ℕ} (hK : 0 < K)
    (y yTilde : Fin N → Fin K → ℝ) (c : Fin N → ℝ)
    (hshift : ∀ i j, yTilde i j = y i j + c i) :
    empiricalFlipRate hK y yTilde = 0 := by
  rw [empiricalFlipRate_def]
  have hfilter : (Finset.univ.filter fun i : Fin N ↦
      argmaxFin hK (y i) ≠ argmaxFin hK (yTilde i)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro i _
    have hyi : yTilde i = fun j ↦ y i j + c i := funext (hshift i)
    rw [hyi, argmaxFin_add_const]
    exact not_not.mpr rfl
  rw [hfilter, Finset.card_empty, Nat.cast_zero, zero_div]

/-! ### Three-Logit Numerical Example, Discrepancy, and Repair -/

/-- Three-logit ideal output vector `[2.31, 2.29, 2.10]` from the Appendix C example. -/
def appendixCLogits : Fin 3 → ℝ := ![2.31, 2.29, 2.10]

/-- Three-logit perturbed output vector `[2.3099, 2.3103, 2.10]` from the Appendix C
example. -/
def appendixCPerturbedLogits : Fin 3 → ℝ := ![2.3099, 2.3103, 2.10]

/-- The initial winner of `appendixCLogits` is index `0`. -/
theorem appendixC_argmax_initial :
    argmaxFin (by omega) appendixCLogits = 0 := by
  refine argmaxFin_eq_of_strict_max (by omega) appendixCLogits fun j hj ↦ ?_
  fin_cases j
  · exact absurd rfl hj
  · norm_num [appendixCLogits]
  · norm_num [appendixCLogits]

/-- The perturbed winner of `appendixCPerturbedLogits` is index `1`. -/
theorem appendixC_argmax_perturbed :
    argmaxFin (by omega) appendixCPerturbedLogits = 1 := by
  refine argmaxFin_eq_of_strict_max (by omega) appendixCPerturbedLogits fun j hj ↦ ?_
  fin_cases j
  · norm_num [appendixCPerturbedLogits]
  · exact absurd rfl hj
  · norm_num [appendixCPerturbedLogits]

/-- The argmax flips between `appendixCLogits` and `appendixCPerturbedLogits`. -/
theorem appendixC_argmax_flip :
    argmaxFin (by omega) appendixCLogits ≠ argmaxFin (by omega) appendixCPerturbedLogits := by
  rw [appendixC_argmax_initial, appendixC_argmax_perturbed]
  decide

/-- The logit margin of `appendixCLogits` is `0.02`. -/
theorem appendixC_margin_eq :
    logitMargin (by omega) appendixCLogits = 0.02 := by
  have hrun : runnerUpIndex (by omega : 2 ≤ 3) appendixCLogits = 1 := by
    refine runnerUpIndex_eq_of_strict_max (by omega) appendixCLogits ?_ fun j hj0 hj1 ↦ ?_
    · rw [appendixC_argmax_initial]
      decide
    · rw [appendixC_argmax_initial] at hj0
      fin_cases j
      · exact absurd rfl hj0
      · exact absurd rfl hj1
      · norm_num [appendixCLogits]
  rw [logitMargin_def, appendixC_argmax_initial, hrun]
  norm_num [appendixCLogits]

/-- The coordinate-1 absolute deviation between `appendixCPerturbedLogits` and
`appendixCLogits` is `0.0203`. -/
theorem appendixC_abs_dev_index1_eq :
    |appendixCPerturbedLogits 1 - appendixCLogits 1| = 0.0203 := by
  norm_num [appendixCPerturbedLogits, appendixCLogits]

/-- The coordinate-1 deviation `0.0203` strictly exceeds the claimed `2 * 10 ^ (-4 : ℤ)`
deviation bound. -/
theorem appendixC_abs_dev_gt_claimed :
    (2 : ℝ) * 10 ^ (-4 : ℤ) < |appendixCPerturbedLogits 1 - appendixCLogits 1| := by
  rw [appendixC_abs_dev_index1_eq]
  norm_num

/-- If every competitor logit trails the winner by at least `Δ` and every coordinate
perturbation has magnitude strictly less than `Δ / 2`, no prediction flip can occur. -/
theorem no_flip_of_max_abs_dev_lt_half_margin {K : ℕ} (hK : 0 < K)
    (y yTilde : Fin K → ℝ) {Δ : ℝ}
    (hmargin : ∀ j, j ≠ argmaxFin hK y → y j + Δ ≤ y (argmaxFin hK y))
    (hdev : ∀ j, |yTilde j - y j| < Δ / 2) :
    argmaxFin hK yTilde = argmaxFin hK y := by
  refine argmaxFin_eq_of_strict_max hK yTilde fun j hj ↦ ?_
  have hj_lt : yTilde j < y j + Δ / 2 := by
    linarith [(abs_lt.mp (hdev j)).2]
  have hw_gt : y (argmaxFin hK y) - Δ / 2 < yTilde (argmaxFin hK y) := by
    linarith [(abs_lt.mp (hdev (argmaxFin hK y))).1]
  have hm : y j + Δ ≤ y (argmaxFin hK y) := hmargin j hj
  linarith

/-- Any perturbation of `appendixCLogits` whose coordinatewise deviation is at most
`2 * 10 ^ (-4 : ℤ)` preserves the argmax at index `0`. -/
theorem appendixC_no_flip_within_claimed_dev (yTilde : Fin 3 → ℝ)
    (hdev : ∀ j, |yTilde j - appendixCLogits j| ≤ (2 : ℝ) * 10 ^ (-4 : ℤ)) :
    argmaxFin (by omega) yTilde = 0 := by
  have hmargin : ∀ j : Fin 3, j ≠ argmaxFin (by omega) appendixCLogits →
      appendixCLogits j + 0.02 ≤ appendixCLogits (argmaxFin (by omega) appendixCLogits) := by
    intro j hj
    rw [appendixC_argmax_initial] at hj ⊢
    fin_cases j
    · exact absurd rfl hj
    · norm_num [appendixCLogits]
    · norm_num [appendixCLogits]
  have hdev_lt : ∀ j : Fin 3, |yTilde j - appendixCLogits j| < (0.02 : ℝ) / 2 := by
    intro j
    exact (hdev j).trans_lt (by norm_num)
  exact (no_flip_of_max_abs_dev_lt_half_margin (by omega) appendixCLogits yTilde
    hmargin hdev_lt).trans appendixC_argmax_initial

/-- Repaired small-margin example: for `y = ![2.3001, 2.2999, 2.10]` (margin `2 * 10 ^ (-4)`)
and `yTilde = ![2.29995, 2.30005, 2.10]`, every coordinate deviation is at most `2 * 10 ^ (-4)`
and the argmax flips from index `0` to index `1`. -/
theorem exists_small_margin_flip_within_claimed_dev :
    ∃ (y yTilde : Fin 3 → ℝ),
      (∀ j, |yTilde j - y j| ≤ (2 : ℝ) * 10 ^ (-4 : ℤ)) ∧
      argmaxFin (by omega) y = 0 ∧
      argmaxFin (by omega) yTilde = 1 ∧
      argmaxFin (by omega) y ≠ argmaxFin (by omega) yTilde := by
  let y : Fin 3 → ℝ := ![2.3001, 2.2999, 2.10]
  let yTilde : Fin 3 → ℝ := ![2.29995, 2.30005, 2.10]
  have hy0 : argmaxFin (by omega) y = 0 := by
    refine argmaxFin_eq_of_strict_max (by omega) y fun j hj ↦ ?_
    fin_cases j
    · exact absurd rfl hj
    · norm_num [y]
    · norm_num [y]
  have hyTilde1 : argmaxFin (by omega) yTilde = 1 := by
    refine argmaxFin_eq_of_strict_max (by omega) yTilde fun j hj ↦ ?_
    fin_cases j
    · norm_num [yTilde]
    · exact absurd rfl hj
    · norm_num [yTilde]
  refine ⟨y, yTilde, ?_, hy0, hyTilde1, ?_⟩
  · intro j
    fin_cases j <;> norm_num [y, yTilde]
  · rw [hy0, hyTilde1]
    decide

end Papers.arxiv_2511_00025
