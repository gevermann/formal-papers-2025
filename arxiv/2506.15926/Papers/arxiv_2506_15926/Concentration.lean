module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumya Basu, "Competing Bandits in Matching
   Markets via Super Stability", arXiv:2506.15926 (v2), https://arxiv.org/abs/2506.15926.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_15926.Defs
public import PaperLib.Statistics.Sequential.ConfidenceSequence

import Mathlib.NumberTheory.ZetaValues
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic

/-!
# Bandit Stochastic Model, UCB–LCB Partial Ranks, and Concentration (`arxiv-2506.15926`, App. B)

This module formalizes the two-sided conditional `1`-sub-Gaussian matching bandit model, empirical
pull counts and mean estimators, UCB–LCB confidence bounds and interval partial rankings
(Eqs. 1–3, `centralized.tex:27–43`, `appendix_algo.tex:2–7`), Lemma B.1
(`\label{lemm:bad-event-prob}`, `appendix_upper.tex:68–97`), the finite-sum Basel upper bound,
and a non-degenerate `N = 2, K = 3` Bernoulli-shifted stochastic bandit witness.

## Main declarations

- `Papers.«arxiv-2506.15926».pullCount`, `Papers.«arxiv-2506.15926».empUserSum`,
  `Papers.«arxiv-2506.15926».empArmSum`, `Papers.«arxiv-2506.15926».empUserMean`,
  `Papers.«arxiv-2506.15926».empArmMean`, `Papers.«arxiv-2506.15926».confRadius`.
- `Papers.«arxiv-2506.15926».userUCB`, `Papers.«arxiv-2506.15926».userLCB`,
  `Papers.«arxiv-2506.15926».armUCB`, `Papers.«arxiv-2506.15926».armLCB`.
- `Papers.«arxiv-2506.15926».ucbLcbUserDag`, `Papers.«arxiv-2506.15926».ucbLcbArmDag`,
  `Papers.«arxiv-2506.15926».isPartialRank_ucbLcbDag`.
- `Papers.«arxiv-2506.15926».IsTwoSidedSubGaussianBandit`, `Papers.«arxiv-2506.15926».goodEvent`,
  `Papers.«arxiv-2506.15926».measurableSet_goodEvent`,
  `Papers.«arxiv-2506.15926».lemm_bad_event_prob`.
- `Papers.«arxiv-2506.15926».sum_inv_succ_sq_le`,
  `Papers.«arxiv-2506.15926».exists_two_three_subGaussianBandit_noTies`.
-/

public section

open scoped BigOperators NNReal
open MeasureTheory Relation GameTheory ProbabilityTheory

namespace Papers.arxiv_2506_15926

private theorem finite_pequiv (α β : Type*) [Finite α] [Finite β] : Finite (α ≃. β) :=
  Finite.of_injective (fun M : α ≃. β ↦ (M : α → Option β)) fun _ _ h ↦ PEquiv.ext (congrFun h)

section EmpiricalEstimates

variable {Ω : Type*} {N K : ℕ}

/-- Number of completed rounds `k < r` in which user `i` is matched with arm `j`
(`appendix_algo.tex:4`). -/
def pullCount (m : ℕ → Ω → (Fin N ≃. Fin K)) (r : ℕ) (i : Fin N) (j : Fin K) (ω : Ω) : ℕ :=
  ∑ k ∈ Finset.range r, if m k ω i = some j then 1 else 0

theorem pullCount_def (m : ℕ → Ω → (Fin N ≃. Fin K)) :
    pullCount m =
      fun r i j ω ↦ ∑ k ∈ Finset.range r, if m k ω i = some j then 1 else 0 := by rfl

@[simp]
theorem pullCount_apply (m : ℕ → Ω → (Fin N ≃. Fin K)) (r : ℕ) (i : Fin N) (j : Fin K) (ω : Ω) :
    pullCount m r i j ω = ∑ k ∈ Finset.range r, if m k ω i = some j then 1 else 0 := by rfl

theorem pullCount_zero (m : ℕ → Ω → (Fin N ≃. Fin K)) (i : Fin N) (j : Fin K) (ω : Ω) :
    pullCount m 0 i j ω = 0 := by rw [pullCount_apply, Finset.sum_range_zero]

theorem pullCount_succ (m : ℕ → Ω → (Fin N ≃. Fin K)) (r : ℕ) (i : Fin N) (j : Fin K) (ω : Ω) :
    pullCount m (r + 1) i j ω = pullCount m r i j ω + if m r ω i = some j then 1 else 0 := by
  rw [pullCount_apply, pullCount_apply, Finset.sum_range_succ]

theorem pullCount_le (m : ℕ → Ω → (Fin N ≃. Fin K)) (r : ℕ) (i : Fin N) (j : Fin K) (ω : Ω) :
    pullCount m r i j ω ≤ r := by
  rw [pullCount_apply]
  calc ∑ k ∈ Finset.range r, (if m k ω i = some j then 1 else 0)
      ≤ ∑ _k ∈ Finset.range r, (1 : ℕ) := Finset.sum_le_sum fun k _ ↦ by split_ifs <;> omega
    _ = r := by simp

theorem pullCount_mono (m : ℕ → Ω → (Fin N ≃. Fin K)) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂)
    (i : Fin N) (j : Fin K) (ω : Ω) : pullCount m r₁ i j ω ≤ pullCount m r₂ i j ω := by
  rw [pullCount_apply, pullCount_apply]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hr)

theorem pullCount_eq_sum_symm (m : ℕ → Ω → (Fin N ≃. Fin K)) (r : ℕ) (i : Fin N) (j : Fin K)
    (ω : Ω) :
    pullCount m r i j ω = ∑ k ∈ Finset.range r, if (m k ω).symm j = some i then 1 else 0 := by
  rw [pullCount_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases h : m k ω i = some j
  · have hs : (m k ω).symm j = some i := (m k ω).mem_iff_mem.mpr h
    simp only [eq_true h, eq_true hs, ite_true]
  · have h' : (m k ω).symm j ≠ some i := fun hs ↦ h ((m k ω).mem_iff_mem.mp hs)
    simp only [eq_false h, eq_false h', ite_false]

/-- Cumulative observed reward of user `i` across rounds `k < r` matched to arm `j`. -/
def empUserSum (m : ℕ → Ω → (Fin N ≃. Fin K)) (Y : ℕ → Fin N → Ω → ℝ)
    (r : ℕ) (i : Fin N) (j : Fin K) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range r, if m k ω i = some j then Y k i ω else 0

theorem empUserSum_def (m : ℕ → Ω → (Fin N ≃. Fin K)) (Y : ℕ → Fin N → Ω → ℝ) :
    empUserSum m Y =
      fun r i j ω ↦ ∑ k ∈ Finset.range r, if m k ω i = some j then Y k i ω else 0 := by rfl

@[simp]
theorem empUserSum_apply (m : ℕ → Ω → (Fin N ≃. Fin K)) (Y : ℕ → Fin N → Ω → ℝ)
    (r : ℕ) (i : Fin N) (j : Fin K) (ω : Ω) :
    empUserSum m Y r i j ω =
      ∑ k ∈ Finset.range r, if m k ω i = some j then Y k i ω else 0 := by rfl

theorem empUserSum_zero (m : ℕ → Ω → (Fin N ≃. Fin K)) (Y : ℕ → Fin N → Ω → ℝ)
    (i : Fin N) (j : Fin K) (ω : Ω) : empUserSum m Y 0 i j ω = 0 := by
  rw [empUserSum_apply, Finset.sum_range_zero]

theorem empUserSum_succ (m : ℕ → Ω → (Fin N ≃. Fin K)) (Y : ℕ → Fin N → Ω → ℝ)
    (r : ℕ) (i : Fin N) (j : Fin K) (ω : Ω) :
    empUserSum m Y (r + 1) i j ω =
      empUserSum m Y r i j ω + if m r ω i = some j then Y r i ω else 0 := by
  rw [empUserSum_apply, empUserSum_apply, Finset.sum_range_succ]

/-- Cumulative observed reward of arm `j` across rounds `k < r` matched to user `i`. -/
def empArmSum (m : ℕ → Ω → (Fin N ≃. Fin K)) (Ya : ℕ → Fin K → Ω → ℝ)
    (r : ℕ) (j : Fin K) (i : Fin N) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range r, if (m k ω).symm j = some i then Ya k j ω else 0

theorem empArmSum_def (m : ℕ → Ω → (Fin N ≃. Fin K)) (Ya : ℕ → Fin K → Ω → ℝ) :
    empArmSum m Ya =
      fun r j i ω ↦ ∑ k ∈ Finset.range r, if (m k ω).symm j = some i then Ya k j ω else 0 := by
  rfl

@[simp]
theorem empArmSum_apply (m : ℕ → Ω → (Fin N ≃. Fin K)) (Ya : ℕ → Fin K → Ω → ℝ)
    (r : ℕ) (j : Fin K) (i : Fin N) (ω : Ω) :
    empArmSum m Ya r j i ω =
      ∑ k ∈ Finset.range r, if (m k ω).symm j = some i then Ya k j ω else 0 := by rfl

theorem empArmSum_zero (m : ℕ → Ω → (Fin N ≃. Fin K)) (Ya : ℕ → Fin K → Ω → ℝ)
    (j : Fin K) (i : Fin N) (ω : Ω) : empArmSum m Ya 0 j i ω = 0 := by
  rw [empArmSum_apply, Finset.sum_range_zero]

theorem empArmSum_succ (m : ℕ → Ω → (Fin N ≃. Fin K)) (Ya : ℕ → Fin K → Ω → ℝ)
    (r : ℕ) (j : Fin K) (i : Fin N) (ω : Ω) :
    empArmSum m Ya (r + 1) j i ω =
      empArmSum m Ya r j i ω + if (m r ω).symm j = some i then Ya r j ω else 0 := by
  rw [empArmSum_apply, empArmSum_apply, Finset.sum_range_succ]

/-- Empirical mean user reward `μ̂_{i, j}` after `r` completed rounds (`0` if `pullCount = 0`). -/
noncomputable def empUserMean (m : ℕ → Ω → (Fin N ≃. Fin K)) (Y : ℕ → Fin N → Ω → ℝ)
    (r : ℕ) (i : Fin N) (j : Fin K) (ω : Ω) : ℝ :=
  if 0 < pullCount m r i j ω then empUserSum m Y r i j ω / (pullCount m r i j ω : ℝ) else 0

theorem empUserMean_def (m : ℕ → Ω → (Fin N ≃. Fin K)) (Y : ℕ → Fin N → Ω → ℝ) :
    empUserMean m Y = fun r i j ω ↦ if 0 < pullCount m r i j ω then
      empUserSum m Y r i j ω / (pullCount m r i j ω : ℝ) else 0 := by rfl

@[simp]
theorem empUserMean_apply (m : ℕ → Ω → (Fin N ≃. Fin K)) (Y : ℕ → Fin N → Ω → ℝ)
    (r : ℕ) (i : Fin N) (j : Fin K) (ω : Ω) : empUserMean m Y r i j ω =
      if 0 < pullCount m r i j ω then
        empUserSum m Y r i j ω / (pullCount m r i j ω : ℝ) else 0 := by
  rfl

theorem empUserMean_of_pos {m : ℕ → Ω → (Fin N ≃. Fin K)} {Y : ℕ → Fin N → Ω → ℝ}
    {r : ℕ} {i : Fin N} {j : Fin K} {ω : Ω} (hpos : 0 < pullCount m r i j ω) :
    empUserMean m Y r i j ω = empUserSum m Y r i j ω / (pullCount m r i j ω : ℝ) := by
  rw [empUserMean_apply, ite_eq_left_iff]; exact fun h ↦ absurd hpos h

theorem empUserMean_of_eq_zero {m : ℕ → Ω → (Fin N ≃. Fin K)} {Y : ℕ → Fin N → Ω → ℝ}
    {r : ℕ} {i : Fin N} {j : Fin K} {ω : Ω} (hz : pullCount m r i j ω = 0) :
    empUserMean m Y r i j ω = 0 := by
  rw [empUserMean_apply, ite_eq_right_iff]; intro h; omega

/-- Empirical mean arm reward `γ̂_{j, i}` after `r` completed rounds (`0` if `pullCount = 0`). -/
noncomputable def empArmMean (m : ℕ → Ω → (Fin N ≃. Fin K)) (Ya : ℕ → Fin K → Ω → ℝ)
    (r : ℕ) (j : Fin K) (i : Fin N) (ω : Ω) : ℝ :=
  if 0 < pullCount m r i j ω then empArmSum m Ya r j i ω / (pullCount m r i j ω : ℝ) else 0

theorem empArmMean_def (m : ℕ → Ω → (Fin N ≃. Fin K)) (Ya : ℕ → Fin K → Ω → ℝ) :
    empArmMean m Ya = fun r j i ω ↦ if 0 < pullCount m r i j ω then
      empArmSum m Ya r j i ω / (pullCount m r i j ω : ℝ) else 0 := by rfl

@[simp]
theorem empArmMean_apply (m : ℕ → Ω → (Fin N ≃. Fin K)) (Ya : ℕ → Fin K → Ω → ℝ)
    (r : ℕ) (j : Fin K) (i : Fin N) (ω : Ω) : empArmMean m Ya r j i ω =
      if 0 < pullCount m r i j ω then
        empArmSum m Ya r j i ω / (pullCount m r i j ω : ℝ) else 0 := by
  rfl

theorem empArmMean_of_pos {m : ℕ → Ω → (Fin N ≃. Fin K)} {Ya : ℕ → Fin K → Ω → ℝ}
    {r : ℕ} {j : Fin K} {i : Fin N} {ω : Ω} (hpos : 0 < pullCount m r i j ω) :
    empArmMean m Ya r j i ω = empArmSum m Ya r j i ω / (pullCount m r i j ω : ℝ) := by
  rw [empArmMean_apply, ite_eq_left_iff]; exact fun h ↦ absurd hpos h

theorem empArmMean_of_eq_zero {m : ℕ → Ω → (Fin N ≃. Fin K)} {Ya : ℕ → Fin K → Ω → ℝ}
    {r : ℕ} {j : Fin K} {i : Fin N} {ω : Ω} (hz : pullCount m r i j ω = 0) :
    empArmMean m Ya r j i ω = 0 := by
  rw [empArmMean_apply, ite_eq_right_iff]; intro h; omega

/-- Confidence radius `√(6 log(r + 1) / n)` at `r` completed rounds (`t = r + 1`) and `n` pulls
(Eqs. 1–2, `centralized.tex:29–30`). -/
noncomputable def confRadius (r n : ℕ) : ℝ := Real.sqrt (6 * Real.log (r + 1 : ℝ) / (n : ℝ))

theorem confRadius_def :
    confRadius = fun (r n : ℕ) ↦ Real.sqrt (6 * Real.log (r + 1 : ℝ) / (n : ℝ)) := by rfl

@[simp]
theorem confRadius_apply (r n : ℕ) :
    confRadius r n = Real.sqrt (6 * Real.log (r + 1 : ℝ) / (n : ℝ)) := by rfl

theorem confRadius_nonneg (r n : ℕ) : 0 ≤ confRadius r n := by
  rw [confRadius_apply]; exact Real.sqrt_nonneg _

theorem confRadius_zero_left (n : ℕ) : confRadius 0 n = 0 := by simp [confRadius_apply]

theorem confRadius_zero_right (r : ℕ) : confRadius r 0 = 0 := by simp [confRadius_apply]

theorem confRadius_antitone_right (r : ℕ) {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hle : n₁ ≤ n₂) :
    confRadius r n₂ ≤ confRadius r n₁ := by
  rw [confRadius_apply, confRadius_apply]
  refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_left ?_ (Nat.cast_pos.mpr hn₁)
    (Nat.cast_le.mpr hle))
  exact mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast Nat.succ_pos r))

theorem confRadius_mono_left {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (n : ℕ) :
    confRadius r₁ n ≤ confRadius r₂ n := by
  rw [confRadius_apply, confRadius_apply]
  refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n))
  exact mul_le_mul_of_nonneg_left
    (Real.log_le_log (by exact_mod_cast Nat.succ_pos r₁) (by exact_mod_cast Nat.succ_le_succ hr))
    (by norm_num)

/-- User UCB index `UUCB_{i, j}` at `r` completed rounds (Eq. 1, `centralized.tex:29`). -/
noncomputable def userUCB (m : ℕ → Ω → (Fin N ≃. Fin K)) (Y : ℕ → Fin N → Ω → ℝ)
    (r : ℕ) (i : Fin N) (j : Fin K) (ω : Ω) : ℝ :=
  empUserMean m Y r i j ω + confRadius r (pullCount m r i j ω)

theorem userUCB_def (m : ℕ → Ω → (Fin N ≃. Fin K)) (Y : ℕ → Fin N → Ω → ℝ) :
    userUCB m Y = fun r i j ω ↦ empUserMean m Y r i j ω + confRadius r (pullCount m r i j ω) := by
  rfl

@[simp]
theorem userUCB_apply (m : ℕ → Ω → (Fin N ≃. Fin K)) (Y : ℕ → Fin N → Ω → ℝ)
    (r : ℕ) (i : Fin N) (j : Fin K) (ω : Ω) :
    userUCB m Y r i j ω = empUserMean m Y r i j ω + confRadius r (pullCount m r i j ω) := by rfl

/-- User LCB index `ULCB_{i, j}` at `r` completed rounds (Eq. 1, `centralized.tex:29`). -/
noncomputable def userLCB (m : ℕ → Ω → (Fin N ≃. Fin K)) (Y : ℕ → Fin N → Ω → ℝ)
    (r : ℕ) (i : Fin N) (j : Fin K) (ω : Ω) : ℝ :=
  empUserMean m Y r i j ω - confRadius r (pullCount m r i j ω)

theorem userLCB_def (m : ℕ → Ω → (Fin N ≃. Fin K)) (Y : ℕ → Fin N → Ω → ℝ) :
    userLCB m Y = fun r i j ω ↦ empUserMean m Y r i j ω - confRadius r (pullCount m r i j ω) := by
  rfl

@[simp]
theorem userLCB_apply (m : ℕ → Ω → (Fin N ≃. Fin K)) (Y : ℕ → Fin N → Ω → ℝ)
    (r : ℕ) (i : Fin N) (j : Fin K) (ω : Ω) :
    userLCB m Y r i j ω = empUserMean m Y r i j ω - confRadius r (pullCount m r i j ω) := by rfl

/-- Arm UCB index `AUCB_{j, i}` at `r` completed rounds (Eq. 2, `centralized.tex:30`). -/
noncomputable def armUCB (m : ℕ → Ω → (Fin N ≃. Fin K)) (Ya : ℕ → Fin K → Ω → ℝ)
    (r : ℕ) (j : Fin K) (i : Fin N) (ω : Ω) : ℝ :=
  empArmMean m Ya r j i ω + confRadius r (pullCount m r i j ω)

theorem armUCB_def (m : ℕ → Ω → (Fin N ≃. Fin K)) (Ya : ℕ → Fin K → Ω → ℝ) :
    armUCB m Ya = fun r j i ω ↦ empArmMean m Ya r j i ω + confRadius r (pullCount m r i j ω) := by
  rfl

@[simp]
theorem armUCB_apply (m : ℕ → Ω → (Fin N ≃. Fin K)) (Ya : ℕ → Fin K → Ω → ℝ)
    (r : ℕ) (j : Fin K) (i : Fin N) (ω : Ω) :
    armUCB m Ya r j i ω = empArmMean m Ya r j i ω + confRadius r (pullCount m r i j ω) := by rfl

/-- Arm LCB index `ALCB_{j, i}` at `r` completed rounds (Eq. 2, `centralized.tex:30`). -/
noncomputable def armLCB (m : ℕ → Ω → (Fin N ≃. Fin K)) (Ya : ℕ → Fin K → Ω → ℝ)
    (r : ℕ) (j : Fin K) (i : Fin N) (ω : Ω) : ℝ :=
  empArmMean m Ya r j i ω - confRadius r (pullCount m r i j ω)

theorem armLCB_def (m : ℕ → Ω → (Fin N ≃. Fin K)) (Ya : ℕ → Fin K → Ω → ℝ) :
    armLCB m Ya = fun r j i ω ↦ empArmMean m Ya r j i ω - confRadius r (pullCount m r i j ω) := by
  rfl

@[simp]
theorem armLCB_apply (m : ℕ → Ω → (Fin N ≃. Fin K)) (Ya : ℕ → Fin K → Ω → ℝ)
    (r : ℕ) (j : Fin K) (i : Fin N) (ω : Ω) :
    armLCB m Ya r j i ω = empArmMean m Ya r j i ω - confRadius r (pullCount m r i j ω) := by rfl

theorem userLCB_le_empUserMean (m : ℕ → Ω → (Fin N ≃. Fin K)) (Y : ℕ → Fin N → Ω → ℝ)
    (r : ℕ) (i : Fin N) (j : Fin K) (ω : Ω) :
    userLCB m Y r i j ω ≤ empUserMean m Y r i j ω := by
  rw [userLCB_apply]; linarith [confRadius_nonneg r (pullCount m r i j ω)]

theorem empUserMean_le_userUCB (m : ℕ → Ω → (Fin N ≃. Fin K)) (Y : ℕ → Fin N → Ω → ℝ)
    (r : ℕ) (i : Fin N) (j : Fin K) (ω : Ω) :
    empUserMean m Y r i j ω ≤ userUCB m Y r i j ω := by
  rw [userUCB_apply]; linarith [confRadius_nonneg r (pullCount m r i j ω)]

theorem userLCB_le_userUCB (m : ℕ → Ω → (Fin N ≃. Fin K)) (Y : ℕ → Fin N → Ω → ℝ)
    (r : ℕ) (i : Fin N) (j : Fin K) (ω : Ω) :
    userLCB m Y r i j ω ≤ userUCB m Y r i j ω :=
  (userLCB_le_empUserMean m Y r i j ω).trans (empUserMean_le_userUCB m Y r i j ω)

theorem armLCB_le_empArmMean (m : ℕ → Ω → (Fin N ≃. Fin K)) (Ya : ℕ → Fin K → Ω → ℝ)
    (r : ℕ) (j : Fin K) (i : Fin N) (ω : Ω) :
    armLCB m Ya r j i ω ≤ empArmMean m Ya r j i ω := by
  rw [armLCB_apply]; linarith [confRadius_nonneg r (pullCount m r i j ω)]

theorem empArmMean_le_armUCB (m : ℕ → Ω → (Fin N ≃. Fin K)) (Ya : ℕ → Fin K → Ω → ℝ)
    (r : ℕ) (j : Fin K) (i : Fin N) (ω : Ω) :
    empArmMean m Ya r j i ω ≤ armUCB m Ya r j i ω := by
  rw [armUCB_apply]; linarith [confRadius_nonneg r (pullCount m r i j ω)]

theorem armLCB_le_armUCB (m : ℕ → Ω → (Fin N ≃. Fin K)) (Ya : ℕ → Fin K → Ω → ℝ)
    (r : ℕ) (j : Fin K) (i : Fin N) (ω : Ω) :
    armLCB m Ya r j i ω ≤ armUCB m Ya r j i ω :=
  (armLCB_le_empArmMean m Ya r j i ω).trans (empArmMean_le_armUCB m Ya r j i ω)

/-- UCB–LCB interval partial ranking DAG `P_{u, i}(r + 1)` of user `i` (Eq. 3,
`centralized.tex:31–35`). -/
noncomputable def ucbLcbUserDag (m : ℕ → Ω → (Fin N ≃. Fin K)) (Y : ℕ → Fin N → Ω → ℝ)
    (r : ℕ) (ω : Ω) (i : Fin N) : Digraph (Fin K) :=
  ⟨fun j' j ↦ 0 < pullCount m r i j ω ∧ 0 < pullCount m r i j' ω ∧
    userUCB m Y r i j ω < userLCB m Y r i j' ω⟩

theorem ucbLcbUserDag_def (m : ℕ → Ω → (Fin N ≃. Fin K)) (Y : ℕ → Fin N → Ω → ℝ) :
    ucbLcbUserDag m Y = fun r ω i ↦ ⟨fun j' j ↦ 0 < pullCount m r i j ω ∧
      0 < pullCount m r i j' ω ∧ userUCB m Y r i j ω < userLCB m Y r i j' ω⟩ := by rfl

@[simp]
theorem ucbLcbUserDag_adj (m : ℕ → Ω → (Fin N ≃. Fin K)) (Y : ℕ → Fin N → Ω → ℝ)
    (r : ℕ) (ω : Ω) (i : Fin N) (j' j : Fin K) :
    (ucbLcbUserDag m Y r ω i).Adj j' j ↔ 0 < pullCount m r i j ω ∧
      0 < pullCount m r i j' ω ∧ userUCB m Y r i j ω < userLCB m Y r i j' ω := by rfl

/-- UCB–LCB interval partial ranking DAG `P_{a, j}(r + 1)` of arm `j` (Eq. 3,
`centralized.tex:37–41`). -/
noncomputable def ucbLcbArmDag (m : ℕ → Ω → (Fin N ≃. Fin K)) (Ya : ℕ → Fin K → Ω → ℝ)
    (r : ℕ) (ω : Ω) (j : Fin K) : Digraph (Fin N) :=
  ⟨fun i' i ↦ 0 < pullCount m r i j ω ∧ 0 < pullCount m r i' j ω ∧
    armUCB m Ya r j i ω < armLCB m Ya r j i' ω⟩

theorem ucbLcbArmDag_def (m : ℕ → Ω → (Fin N ≃. Fin K)) (Ya : ℕ → Fin K → Ω → ℝ) :
    ucbLcbArmDag m Ya = fun r ω j ↦ ⟨fun i' i ↦ 0 < pullCount m r i j ω ∧
      0 < pullCount m r i' j ω ∧ armUCB m Ya r j i ω < armLCB m Ya r j i' ω⟩ := by rfl

@[simp]
theorem ucbLcbArmDag_adj (m : ℕ → Ω → (Fin N ≃. Fin K)) (Ya : ℕ → Fin K → Ω → ℝ)
    (r : ℕ) (ω : Ω) (j : Fin K) (i' i : Fin N) :
    (ucbLcbArmDag m Ya r ω j).Adj i' i ↔ 0 < pullCount m r i j ω ∧
      0 < pullCount m r i' j ω ∧ armUCB m Ya r j i ω < armLCB m Ya r j i' ω := by rfl

@[simp]
theorem userStrictPref_ucbLcbUserDag_iff (m : ℕ → Ω → (Fin N ≃. Fin K))
    (Y : ℕ → Fin N → Ω → ℝ) (r : ℕ) (ω : Ω) (i : Fin N) (j' j : Fin K) :
    userStrictPref (ucbLcbUserDag m Y r ω) i j' j ↔ (ucbLcbUserDag m Y r ω i).Adj j' j := by
  rw [userStrictPref_def]
  refine ⟨fun h ↦ ?_, TransGen.single⟩
  induction h with
  | single hadj => exact hadj
  | tail _ hbc ih =>
    rw [ucbLcbUserDag_adj] at ih hbc ⊢
    exact ⟨hbc.1, ih.2.1, hbc.2.2.trans_le ((userLCB_le_userUCB m Y r i _ ω).trans ih.2.2.le)⟩

@[simp]
theorem armStrictPref_ucbLcbArmDag_iff (m : ℕ → Ω → (Fin N ≃. Fin K))
    (Ya : ℕ → Fin K → Ω → ℝ) (r : ℕ) (ω : Ω) (j : Fin K) (i' i : Fin N) :
    armStrictPref (ucbLcbArmDag m Ya r ω) j i' i ↔ (ucbLcbArmDag m Ya r ω j).Adj i' i := by
  rw [armStrictPref_def]
  refine ⟨fun h ↦ ?_, TransGen.single⟩
  induction h with
  | single hadj => exact hadj
  | tail _ hbc ih =>
    rw [ucbLcbArmDag_adj] at ih hbc ⊢
    exact ⟨hbc.1, ih.2.1, hbc.2.2.trans_le ((armLCB_le_armUCB m Ya r j _ ω).trans ih.2.2.le)⟩

theorem isPartialRank_ucbLcbDag (m : ℕ → Ω → (Fin N ≃. Fin K))
    (Y : ℕ → Fin N → Ω → ℝ) (Ya : ℕ → Fin K → Ω → ℝ) (r : ℕ) (ω : Ω) :
    IsPartialRank (ucbLcbUserDag m Y r ω) (ucbLcbArmDag m Ya r ω) := by
  rw [isPartialRank_iff]
  refine ⟨fun i v hv ↦ ?_, fun j v hv ↦ ?_⟩
  · have h := (userStrictPref_ucbLcbUserDag_iff m Y r ω i v v).mp
      ((userStrictPref_def _ _ _ _).symm ▸ hv)
    exact (userLCB_le_userUCB m Y r i v ω).not_gt ((ucbLcbUserDag_adj ..).mp h).2.2
  · have h := (armStrictPref_ucbLcbArmDag_iff m Ya r ω j v v).mp
      ((armStrictPref_def _ _ _ _).symm ▸ hv)
    exact (armLCB_le_armUCB m Ya r j v ω).not_gt ((ucbLcbArmDag_adj ..).mp h).2.2

end EmpiricalEstimates

section BanditModelAndGoodEvent

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Conditional `1`-sub-Gaussian two-sided matching bandit model on filtration `ℱ`
(`problem.tex:6–12`). -/
def IsTwoSidedSubGaussianBandit (ℱ : Filtration ℕ mΩ) (P : Measure Ω) {N K : ℕ}
    (μ : Fin N → Fin K → ℝ) (γ : Fin K → Fin N → ℝ)
    (m : ℕ → Ω → (Fin N ≃. Fin K)) (Y : ℕ → Fin N → Ω → ℝ) (Ya : ℕ → Fin K → Ω → ℝ) : Prop :=
  (∀ (r : ℕ) (M : Fin N ≃. Fin K), MeasurableSet[ℱ r] {ω | m r ω = M}) ∧
  (∀ (r : ℕ) (i : Fin N), StronglyMeasurable[ℱ (r + 1)] (Y r i)) ∧
  (∀ (r : ℕ) (j : Fin K), StronglyMeasurable[ℱ (r + 1)] (Ya r j)) ∧
  (∀ (r : ℕ) (i : Fin N) (j : Fin K) (lam : ℝ), Integrable
    (fun ω ↦ Real.exp (lam * if m r ω i = some j then Y r i ω - μ i j else 0)) P) ∧
  (∀ (r : ℕ) (i : Fin N) (j : Fin K) (lam : ℝ),
    P[fun ω ↦ Real.exp (lam * if m r ω i = some j then Y r i ω - μ i j else 0) | ℱ r]
      ≤ᵐ[P] fun _ ↦ Real.exp (lam ^ 2 / 2)) ∧
  (∀ (r : ℕ) (j : Fin K) (i : Fin N) (lam : ℝ), Integrable
    (fun ω ↦ Real.exp (lam * if (m r ω).symm j = some i then Ya r j ω - γ j i else 0)) P) ∧
  (∀ (r : ℕ) (j : Fin K) (i : Fin N) (lam : ℝ),
    P[fun ω ↦ Real.exp (lam * if (m r ω).symm j = some i then Ya r j ω - γ j i else 0) | ℱ r]
      ≤ᵐ[P] fun _ ↦ Real.exp (lam ^ 2 / 2))

theorem isTwoSidedSubGaussianBandit_def (ℱ : Filtration ℕ mΩ) (P : Measure Ω) {N K : ℕ}
    (μ : Fin N → Fin K → ℝ) (γ : Fin K → Fin N → ℝ) (m : ℕ → Ω → (Fin N ≃. Fin K))
    (Y : ℕ → Fin N → Ω → ℝ) (Ya : ℕ → Fin K → Ω → ℝ) :
    IsTwoSidedSubGaussianBandit ℱ P μ γ m Y Ya =
      ((∀ (r : ℕ) (M : Fin N ≃. Fin K), MeasurableSet[ℱ r] {ω | m r ω = M}) ∧
      (∀ (r : ℕ) (i : Fin N), StronglyMeasurable[ℱ (r + 1)] (Y r i)) ∧
      (∀ (r : ℕ) (j : Fin K), StronglyMeasurable[ℱ (r + 1)] (Ya r j)) ∧
      (∀ (r : ℕ) (i : Fin N) (j : Fin K) (lam : ℝ), Integrable
        (fun ω ↦ Real.exp (lam * if m r ω i = some j then Y r i ω - μ i j else 0)) P) ∧
      (∀ (r : ℕ) (i : Fin N) (j : Fin K) (lam : ℝ),
        P[fun ω ↦ Real.exp (lam * if m r ω i = some j then Y r i ω - μ i j else 0) | ℱ r]
          ≤ᵐ[P] fun _ ↦ Real.exp (lam ^ 2 / 2)) ∧
      (∀ (r : ℕ) (j : Fin K) (i : Fin N) (lam : ℝ), Integrable
        (fun ω ↦ Real.exp (lam * if (m r ω).symm j = some i then Ya r j ω - γ j i else 0)) P) ∧
      (∀ (r : ℕ) (j : Fin K) (i : Fin N) (lam : ℝ),
        P[fun ω ↦ Real.exp (lam * if (m r ω).symm j = some i then Ya r j ω - γ j i else 0) | ℱ r]
          ≤ᵐ[P] fun _ ↦ Real.exp (lam ^ 2 / 2))) := by rfl

@[simp]
theorem isTwoSidedSubGaussianBandit_iff {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {N K : ℕ}
    {μ : Fin N → Fin K → ℝ} {γ : Fin K → Fin N → ℝ} {m : ℕ → Ω → (Fin N ≃. Fin K)}
    {Y : ℕ → Fin N → Ω → ℝ} {Ya : ℕ → Fin K → Ω → ℝ} :
    IsTwoSidedSubGaussianBandit ℱ P μ γ m Y Ya ↔
      ((∀ (r : ℕ) (M : Fin N ≃. Fin K), MeasurableSet[ℱ r] {ω | m r ω = M}) ∧
      (∀ (r : ℕ) (i : Fin N), StronglyMeasurable[ℱ (r + 1)] (Y r i)) ∧
      (∀ (r : ℕ) (j : Fin K), StronglyMeasurable[ℱ (r + 1)] (Ya r j)) ∧
      (∀ (r : ℕ) (i : Fin N) (j : Fin K) (lam : ℝ), Integrable
        (fun ω ↦ Real.exp (lam * if m r ω i = some j then Y r i ω - μ i j else 0)) P) ∧
      (∀ (r : ℕ) (i : Fin N) (j : Fin K) (lam : ℝ),
        P[fun ω ↦ Real.exp (lam * if m r ω i = some j then Y r i ω - μ i j else 0) | ℱ r]
          ≤ᵐ[P] fun _ ↦ Real.exp (lam ^ 2 / 2)) ∧
      (∀ (r : ℕ) (j : Fin K) (i : Fin N) (lam : ℝ), Integrable
        (fun ω ↦ Real.exp (lam * if (m r ω).symm j = some i then Ya r j ω - γ j i else 0)) P) ∧
      (∀ (r : ℕ) (j : Fin K) (i : Fin N) (lam : ℝ),
        P[fun ω ↦ Real.exp (lam * if (m r ω).symm j = some i then Ya r j ω - γ j i else 0) | ℱ r]
          ≤ᵐ[P] fun _ ↦ Real.exp (lam ^ 2 / 2))) := by rfl

private theorem measurableSet_userPull {N K : ℕ} {m : ℕ → Ω → (Fin N ≃. Fin K)}
    {m0 : MeasurableSpace Ω} {k : ℕ}
    (hm : ∀ M : Fin N ≃. Fin K, MeasurableSet[m0] {ω | m k ω = M})
    (i : Fin N) (j : Fin K) : MeasurableSet[m0] {ω | m k ω i = some j} := by
  classical
  have _ : Finite (Fin N ≃. Fin K) := finite_pequiv (Fin N) (Fin K)
  cases nonempty_fintype (Fin N ≃. Fin K)
  have heq : {ω | m k ω i = some j} =
      ⋃ M ∈ Finset.univ.filter (fun M : Fin N ≃. Fin K ↦ M i = some j), {ω | m k ω = M} := by
    ext ω; simp
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun M _ ↦ hm M

private theorem measurableSet_armPull {N K : ℕ} {m : ℕ → Ω → (Fin N ≃. Fin K)}
    {m0 : MeasurableSpace Ω} {k : ℕ}
    (hm : ∀ M : Fin N ≃. Fin K, MeasurableSet[m0] {ω | m k ω = M})
    (j : Fin K) (i : Fin N) : MeasurableSet[m0] {ω | (m k ω).symm j = some i} := by
  have heq : {ω | (m k ω).symm j = some i} = {ω | m k ω i = some j} := by
    ext ω; exact (m k ω).mem_iff_mem
  rw [heq]; exact measurableSet_userPull hm i j

/-- Confidence good event `𝒢_{r + 1}` (`appendix_upper.tex:68–71`). -/
def goodEvent {N K : ℕ} (m : ℕ → Ω → (Fin N ≃. Fin K)) (Y : ℕ → Fin N → Ω → ℝ)
    (Ya : ℕ → Fin K → Ω → ℝ) (μ : Fin N → Fin K → ℝ) (γ : Fin K → Fin N → ℝ)
    (r : ℕ) : Set Ω :=
  {ω | ∀ (i : Fin N) (j : Fin K), 0 < pullCount m r i j ω →
    |μ i j - empUserMean m Y r i j ω| ≤ confRadius r (pullCount m r i j ω) ∧
    |γ j i - empArmMean m Ya r j i ω| ≤ confRadius r (pullCount m r i j ω)}

theorem goodEvent_def {N K : ℕ} (m : ℕ → Ω → (Fin N ≃. Fin K)) (Y : ℕ → Fin N → Ω → ℝ)
    (Ya : ℕ → Fin K → Ω → ℝ) (μ : Fin N → Fin K → ℝ) (γ : Fin K → Fin N → ℝ) :
    goodEvent m Y Ya μ γ = fun r ↦ {ω | ∀ (i : Fin N) (j : Fin K), 0 < pullCount m r i j ω →
      |μ i j - empUserMean m Y r i j ω| ≤ confRadius r (pullCount m r i j ω) ∧
      |γ j i - empArmMean m Ya r j i ω| ≤ confRadius r (pullCount m r i j ω)} := by rfl

@[simp]
theorem mem_goodEvent_iff {N K : ℕ} {m : ℕ → Ω → (Fin N ≃. Fin K)} {Y : ℕ → Fin N → Ω → ℝ}
    {Ya : ℕ → Fin K → Ω → ℝ} {μ : Fin N → Fin K → ℝ} {γ : Fin K → Fin N → ℝ}
    {r : ℕ} {ω : Ω} : ω ∈ goodEvent m Y Ya μ γ r ↔
      ∀ (i : Fin N) (j : Fin K), 0 < pullCount m r i j ω →
        |μ i j - empUserMean m Y r i j ω| ≤ confRadius r (pullCount m r i j ω) ∧
        |γ j i - empArmMean m Ya r j i ω| ≤ confRadius r (pullCount m r i j ω) := by rfl

theorem userLCB_le_of_mem_goodEvent {N K : ℕ} {m : ℕ → Ω → (Fin N ≃. Fin K)}
    {Y : ℕ → Fin N → Ω → ℝ} {Ya : ℕ → Fin K → Ω → ℝ} {μ : Fin N → Fin K → ℝ}
    {γ : Fin K → Fin N → ℝ} {r : ℕ} {ω : Ω} (hω : ω ∈ goodEvent m Y Ya μ γ r)
    {i : Fin N} {j : Fin K} (hpos : 0 < pullCount m r i j ω) : userLCB m Y r i j ω ≤ μ i j := by
  have h := (abs_sub_le_iff.mp (mem_goodEvent_iff.mp hω i j hpos).1).2
  rw [userLCB_apply]; linarith

theorem le_userUCB_of_mem_goodEvent {N K : ℕ} {m : ℕ → Ω → (Fin N ≃. Fin K)}
    {Y : ℕ → Fin N → Ω → ℝ} {Ya : ℕ → Fin K → Ω → ℝ} {μ : Fin N → Fin K → ℝ}
    {γ : Fin K → Fin N → ℝ} {r : ℕ} {ω : Ω} (hω : ω ∈ goodEvent m Y Ya μ γ r)
    {i : Fin N} {j : Fin K} (hpos : 0 < pullCount m r i j ω) : μ i j ≤ userUCB m Y r i j ω := by
  have h := (abs_sub_le_iff.mp (mem_goodEvent_iff.mp hω i j hpos).1).1
  rw [userUCB_apply]; linarith

theorem armLCB_le_of_mem_goodEvent {N K : ℕ} {m : ℕ → Ω → (Fin N ≃. Fin K)}
    {Y : ℕ → Fin N → Ω → ℝ} {Ya : ℕ → Fin K → Ω → ℝ} {μ : Fin N → Fin K → ℝ}
    {γ : Fin K → Fin N → ℝ} {r : ℕ} {ω : Ω} (hω : ω ∈ goodEvent m Y Ya μ γ r)
    {j : Fin K} {i : Fin N} (hpos : 0 < pullCount m r i j ω) : armLCB m Ya r j i ω ≤ γ j i := by
  have h := (abs_sub_le_iff.mp (mem_goodEvent_iff.mp hω i j hpos).2).2
  rw [armLCB_apply]; linarith

theorem le_armUCB_of_mem_goodEvent {N K : ℕ} {m : ℕ → Ω → (Fin N ≃. Fin K)}
    {Y : ℕ → Fin N → Ω → ℝ} {Ya : ℕ → Fin K → Ω → ℝ} {μ : Fin N → Fin K → ℝ}
    {γ : Fin K → Fin N → ℝ} {r : ℕ} {ω : Ω} (hω : ω ∈ goodEvent m Y Ya μ γ r)
    {j : Fin K} {i : Fin N} (hpos : 0 < pullCount m r i j ω) : γ j i ≤ armUCB m Ya r j i ω := by
  have h := (abs_sub_le_iff.mp (mem_goodEvent_iff.mp hω i j hpos).2).1
  rw [armUCB_apply]; linarith

private theorem measurable_pullCount_filtration {N K : ℕ} {ℱ : Filtration ℕ mΩ}
    {m : ℕ → Ω → (Fin N ≃. Fin K)}
    (hm : ∀ (k : ℕ) (M : Fin N ≃. Fin K), MeasurableSet[ℱ k] {ω | m k ω = M})
    (r : ℕ) (i : Fin N) (j : Fin K) : Measurable[ℱ r] (pullCount m r i j) := by
  classical
  rw [show pullCount m r i j = fun ω ↦ ∑ k ∈ Finset.range r, if m k ω i = some j then 1 else 0
    from funext fun ω ↦ pullCount_apply m r i j ω]
  exact Finset.measurable_sum _ fun k hk ↦ Measurable.ite
    (ℱ.mono (Finset.mem_range.mp hk).le _ (measurableSet_userPull (hm k) i j))
    measurable_const measurable_const

private theorem measurable_empMean_filtration {N K : ℕ} {ℱ : Filtration ℕ mΩ}
    {m : ℕ → Ω → (Fin N ≃. Fin K)}
    (hm : ∀ (k : ℕ) (M : Fin N ≃. Fin K), MeasurableSet[ℱ k] {ω | m k ω = M})
    (r : ℕ) (i : Fin N) (j : Fin K) {A : ℕ → Set Ω} {X : ℕ → Ω → ℝ}
    (hA : ∀ k, MeasurableSet[ℱ k] (A k)) (hX : ∀ k, StronglyMeasurable[ℱ (k + 1)] (X k)) :
    Measurable[ℱ r] (fun ω ↦ if 0 < pullCount m r i j ω then
      (∑ k ∈ Finset.range r, (A k).indicator (X k) ω) / (pullCount m r i j ω : ℝ) else 0) := by
  have hsum : Measurable[ℱ r] (fun ω ↦ ∑ k ∈ Finset.range r, (A k).indicator (X k) ω) :=
    Finset.measurable_sum _ fun k hk ↦
      ((hX k).mono (ℱ.mono (Finset.mem_range.mp hk))).measurable.indicator
        (ℱ.mono (Finset.mem_range.mp hk).le _ (hA k))
  have hcnt := measurable_pullCount_filtration hm r i j
  exact Measurable.ite (measurableSet_lt measurable_const hcnt)
    (hsum.div ((measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).comp hcnt)) measurable_const

theorem measurableSet_filtration_goodEvent {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {N K : ℕ}
    {μ : Fin N → Fin K → ℝ} {γ : Fin K → Fin N → ℝ} {m : ℕ → Ω → (Fin N ≃. Fin K)}
    {Y : ℕ → Fin N → Ω → ℝ} {Ya : ℕ → Fin K → Ω → ℝ}
    (hbandit : IsTwoSidedSubGaussianBandit ℱ P μ γ m Y Ya) (r : ℕ) :
    MeasurableSet[ℱ r] (goodEvent m Y Ya μ γ r) := by
  have heq : goodEvent m Y Ya μ γ r =
      ⋂ (i : Fin N) (j : Fin K), ({ω | pullCount m r i j ω = 0} ∪
        ({ω | |μ i j - empUserMean m Y r i j ω| ≤ confRadius r (pullCount m r i j ω)} ∩
          {ω | |γ j i - empArmMean m Ya r j i ω| ≤ confRadius r (pullCount m r i j ω)})) := by
    ext ω
    simp only [mem_goodEvent_iff, Set.mem_iInter, Set.mem_union, Set.mem_inter_iff,
      Set.mem_ofPred_eq]
    refine ⟨fun h i j ↦ ?_, fun h i j hpos ↦ ?_⟩
    · by_cases hp : 0 < pullCount m r i j ω <;> [exact Or.inr (h i j hp); exact Or.inl (by omega)]
    · rcases h i j with hz | hpair <;> [omega; exact hpair]
  rw [heq]
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
  have hcnt := measurable_pullCount_filtration hbandit.1 r i j
  have hrad : Measurable[ℱ r] (fun ω ↦ confRadius r (pullCount m r i j ω)) :=
    (measurable_of_countable (confRadius r)).comp hcnt
  have hu_mean : Measurable[ℱ r] (empUserMean m Y r i j) := by
    have heq' : empUserMean m Y r i j = fun ω ↦ if 0 < pullCount m r i j ω then
        (∑ k ∈ Finset.range r, ({ω' | m k ω' i = some j}).indicator (Y k i) ω) /
          (pullCount m r i j ω : ℝ) else 0 := by
      ext ω; simp only [empUserMean_apply, empUserSum_apply]
      congr 2; refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases h : m k ω i = some j <;> simp [h]
    exact heq' ▸ measurable_empMean_filtration hbandit.1 r i j
      (fun k ↦ measurableSet_userPull (hbandit.1 k) i j) (fun k ↦ hbandit.2.1 k i)
  have ha_mean : Measurable[ℱ r] (empArmMean m Ya r j i) := by
    have heq' : empArmMean m Ya r j i = fun ω ↦ if 0 < pullCount m r i j ω then
        (∑ k ∈ Finset.range r, ({ω' | (m k ω').symm j = some i}).indicator (Ya k j) ω) /
          (pullCount m r i j ω : ℝ) else 0 := by
      ext ω; simp only [empArmMean_apply, empArmSum_apply]
      congr 2; refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases h : (m k ω).symm j = some i <;> simp [h]
    exact heq' ▸ measurable_empMean_filtration hbandit.1 r i j
      (fun k ↦ measurableSet_armPull (hbandit.1 k) j i) (fun k ↦ hbandit.2.2.1 k j)
  exact (measurableSet_eq_fun hcnt measurable_const).union
    ((measurableSet_le (continuous_abs.measurable.comp (measurable_const.sub hu_mean)) hrad).inter
      (measurableSet_le (continuous_abs.measurable.comp (measurable_const.sub ha_mean)) hrad))

theorem measurableSet_goodEvent {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {N K : ℕ}
    {μ : Fin N → Fin K → ℝ} {γ : Fin K → Fin N → ℝ} {m : ℕ → Ω → (Fin N ≃. Fin K)}
    {Y : ℕ → Fin N → Ω → ℝ} {Ya : ℕ → Fin K → Ω → ℝ}
    (hbandit : IsTwoSidedSubGaussianBandit ℱ P μ γ m Y Ya) (r : ℕ) :
    MeasurableSet (goodEvent m Y Ya μ γ r) :=
  ℱ.le r _ (measurableSet_filtration_goodEvent hbandit r)

end BanditModelAndGoodEvent

section MartingaleConcentration

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private noncomputable def banditExpProcess (I Z : ℕ → Ω → ℝ) (lam : ℝ) : ℕ → Ω → ℝ :=
  bettingWealthProcess
    (fun k ω ↦ Real.exp (lam * I k ω * Z k ω - lam ^ 2 * I k ω / 2)) 1 1

private theorem banditExpProcess_eq_exp (A : ℕ → Set Ω) (Z : ℕ → Ω → ℝ) (lam : ℝ)
    (n : ℕ) (ω : Ω) :
    let I : ℕ → Ω → ℝ := fun k ω' ↦ (A k).indicator (fun _ ↦ 1) ω'
    banditExpProcess I Z lam n ω = Real.exp
      (lam * (∑ k ∈ Finset.range n, (A k).indicator (Z k) ω) -
        lam ^ 2 * (∑ k ∈ Finset.range n, I k ω) / 2) := by
  intro I; unfold banditExpProcess; rw [bettingWealthProcess_eq_prod]
  have hfac : ∀ k : ℕ, 1 + (1 : ℝ) * (Real.exp (lam * I k ω * Z k ω - lam ^ 2 * I k ω / 2) - 1) =
      Real.exp (lam * (A k).indicator (Z k) ω - lam ^ 2 * I k ω / 2) := fun k ↦ by
    classical
    have hIZ : I k ω * Z k ω = (A k).indicator (Z k) ω := by
      by_cases hω : ω ∈ A k <;> simp [I, hω]
    rw [mul_assoc, hIZ]; ring_nf
  simp_rw [Pi.one_apply, hfac, ← Real.exp_sum]
  congr 1; rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div, ← Finset.mul_sum]

private theorem isTestSupermartingale_banditExpProcess {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {A : ℕ → Set Ω} {Z : ℕ → Ω → ℝ} {lam : ℝ}
    (hA : ∀ k, MeasurableSet[ℱ k] (A k)) (hZ : ∀ k, StronglyMeasurable[ℱ (k + 1)] (Z k))
    (hint : ∀ k, Integrable (fun ω ↦ Real.exp (lam * (A k).indicator (Z k) ω)) P)
    (hmgf : ∀ k, P[fun ω ↦ Real.exp (lam * (A k).indicator (Z k) ω) | ℱ k] ≤ᵐ[P]
      fun _ ↦ Real.exp (lam ^ 2 / 2)) :
    IsTestSupermartingale
      (banditExpProcess (fun k ω ↦ (A k).indicator (fun _ ↦ 1) ω) Z lam) ℱ P := by
  let I : ℕ → Ω → ℝ := fun k ω ↦ (A k).indicator (fun _ ↦ 1) ω
  let W : ℕ → Ω → ℝ := fun k ω ↦ Real.exp (lam * I k ω * Z k ω - lam ^ 2 * I k ω / 2)
  change IsTestSupermartingale (bettingWealthProcess W 1 1) ℱ P
  have hW_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (W k) := fun k ↦ by
    have hIk : StronglyMeasurable[ℱ (k + 1)] (I k) :=
      stronglyMeasurable_const.indicator (ℱ.mono k.le_succ _ (hA k))
    have hsm : StronglyMeasurable[ℱ (k + 1)]
        (fun ω ↦ lam * I k ω * Z k ω - lam ^ 2 * I k ω / 2) := by
      have heq : (fun ω ↦ lam * I k ω * Z k ω - lam ^ 2 * I k ω / 2) =
          fun ω ↦ lam * I k ω * Z k ω - lam ^ 2 / 2 * I k ω := funext fun _ ↦ by ring
      rw [heq]
      exact ((hIk.const_mul lam).mul (hZ k)).sub (hIk.const_mul (lam ^ 2 / 2))
    exact Real.continuous_exp.comp_stronglyMeasurable hsm
  have hW_int : ∀ k, Integrable (W k) P := fun k ↦ by
    refine (hint k).mono' ((hW_meas k).mono (ℱ.le (k + 1))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    classical
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    refine Real.exp_le_exp.mpr ?_
    have hIZ : I k ω * Z k ω = (A k).indicator (Z k) ω := by
      by_cases hω : ω ∈ A k <;> simp [I, hω]
    have hInn : 0 ≤ lam ^ 2 * I k ω / 2 :=
      div_nonneg (mul_nonneg (sq_nonneg lam) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω))
        two_pos.le
    rw [mul_assoc, hIZ]; linarith
  have hW_cond : ∀ k, P[W k | ℱ k] ≤ᵐ[P] fun _ ↦ 1 := fun k ↦ by
    classical
    let f₁ : Ω → ℝ := (A k)ᶜ.indicator (fun _ ↦ 1)
    let f₂ : Ω → ℝ := (A k).indicator
      (fun ω ↦ Real.exp (-lam ^ 2 / 2) * Real.exp (lam * (A k).indicator (Z k) ω))
    have hf₁_int : Integrable f₁ P :=
      (integrable_const (1 : ℝ)).indicator (ℱ.le k _ (hA k).compl)
    have hg_int : Integrable
        (fun ω ↦ Real.exp (-lam ^ 2 / 2) * Real.exp (lam * (A k).indicator (Z k) ω)) P :=
      (hint k).const_mul _
    have hf₂_int : Integrable f₂ P := hg_int.indicator (ℱ.le k _ (hA k))
    have hW_fun : W k = f₁ + f₂ := funext fun ω ↦ by
      by_cases hω : ω ∈ A k
      · have hc : ω ∉ (A k)ᶜ := fun h ↦ h hω
        simp only [W, I, f₁, f₂, Pi.add_apply, Set.indicator_of_mem hω,
          Set.indicator_of_notMem hc, mul_one, zero_add, ← Real.exp_add]
        congr 1; ring
      · have hc : ω ∈ (A k)ᶜ := hω
        simp only [W, I, f₁, f₂, Pi.add_apply, Set.indicator_of_notMem hω,
          Set.indicator_of_mem hc, mul_zero, zero_mul, zero_div, sub_self,
          Real.exp_zero, add_zero]
    rw [hW_fun]
    have h1 : P[f₁ | ℱ k] = f₁ :=
      condExp_of_stronglyMeasurable (ℱ.le k) (stronglyMeasurable_const.indicator (hA k).compl)
        hf₁_int
    have h2 := condExp_indicator hg_int (hA k)
    have h3 : P[fun ω ↦ Real.exp (-lam ^ 2 / 2) * Real.exp (lam * (A k).indicator (Z k) ω) | ℱ k]
        =ᵐ[P] Real.exp (-lam ^ 2 / 2) •
          P[fun ω ↦ Real.exp (lam * (A k).indicator (Z k) ω) | ℱ k] :=
      condExp_smul (Real.exp (-lam ^ 2 / 2)) _ (ℱ k)
    filter_upwards [condExp_add hf₁_int hf₂_int (ℱ k), h2, h3, hmgf k] with ω hadd h2ω h3ω hmgfω
    rw [hadd, Pi.add_apply, h1, h2ω]
    by_cases hω : ω ∈ A k
    · have hc : ω ∉ (A k)ᶜ := fun h ↦ h hω
      simp only [f₁, Set.indicator_of_notMem hc, Set.indicator_of_mem hω, zero_add]
      rw [h3ω, Pi.smul_apply, smul_eq_mul]
      calc Real.exp (-lam ^ 2 / 2) * P[fun ω ↦ Real.exp (lam * (A k).indicator (Z k) ω) | ℱ k] ω
          ≤ Real.exp (-lam ^ 2 / 2) * Real.exp (lam ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left hmgfω (Real.exp_nonneg _)
        _ = 1 := by
            rw [← Real.exp_add, show -lam ^ 2 / 2 + lam ^ 2 / 2 = 0 by ring, Real.exp_zero]
    · have hc : ω ∈ (A k)ᶜ := hω
      simp [f₁, hω, hc]
  exact isTestSupermartingale_bettingWealthProcess hW_meas hW_int
    (fun _ ↦ stronglyMeasurable_const)
    (fun k ↦ Filter.Eventually.of_forall fun ω ↦ by
      simp only [Pi.one_apply, one_mul, add_sub_cancel, W]; exact Real.exp_nonneg _)
    (fun _ ↦ Filter.Eventually.of_forall fun _ ↦ zero_le_one) hW_cond

private theorem measureReal_exists_masked_sum_ge_le {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {A : ℕ → Set Ω} {Z : ℕ → Ω → ℝ} {a b : ℝ} (hb : 0 < b)
    (hA : ∀ k, MeasurableSet[ℱ k] (A k)) (hZ : ∀ k, StronglyMeasurable[ℱ (k + 1)] (Z k))
    (hint : ∀ k, Integrable (fun ω ↦ Real.exp ((2 * b) * (A k).indicator (Z k) ω)) P)
    (hmgf : ∀ k, P[fun ω ↦ Real.exp ((2 * b) * (A k).indicator (Z k) ω) | ℱ k] ≤ᵐ[P]
      fun _ ↦ Real.exp ((2 * b) ^ 2 / 2)) :
    P.real {ω | ∃ n : ℕ, a + b * (∑ k ∈ Finset.range n, (A k).indicator (fun _ ↦ (1 : ℝ)) ω) ≤
        ∑ k ∈ Finset.range n, (A k).indicator (Z k) ω} ≤ Real.exp (-2 * a * b) := by
  let lam : ℝ := 2 * b
  have hlam_pos : 0 < lam := by positivity
  let I : ℕ → Ω → ℝ := fun k ω ↦ (A k).indicator (fun _ ↦ 1) ω
  have hE := (isTestSupermartingale_banditExpProcess hA hZ hint hmgf).isEProcess
  have hsub :
      {ω | ∃ n : ℕ, a + b * (∑ k ∈ Finset.range n, I k ω) ≤
          ∑ k ∈ Finset.range n, (A k).indicator (Z k) ω} ⊆
        {ω | ∃ n : ℕ, 1 / Real.exp (-2 * a * b) ≤ banditExpProcess I Z lam n ω} := by
    rintro ω ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [one_div, show -2 * a * b = -(2 * a * b) by ring, Real.exp_neg, inv_inv,
      banditExpProcess_eq_exp A Z lam n ω, Real.exp_le_exp]
    have hmul := mul_le_mul_of_nonneg_left hn hlam_pos.le
    dsimp only [lam] at hmul ⊢; linarith
  exact (measureReal_mono hsub (measure_ne_top P _)).trans
    (hE.measureReal_exists_one_div_le (Real.exp_pos _))

private theorem secant_sqrt_le {A B s : ℕ} {c : ℝ} (hc : 0 ≤ c) (hA : 0 < A)
    (hAs : A ≤ s) (hsB : s ≤ B) :
    c * Real.sqrt ((A : ℝ) * B) / (Real.sqrt A + Real.sqrt B) +
        (c / (Real.sqrt A + Real.sqrt B)) * (s : ℝ) ≤ c * Real.sqrt s := by
  have hAr : (0 : ℝ) < A := Nat.cast_pos.mpr hA
  have hs_pos : (0 : ℝ) < s := lt_of_lt_of_le hAr (Nat.cast_le.mpr hAs)
  have hden : 0 < Real.sqrt A + Real.sqrt B := by positivity
  have hsq_id : (Real.sqrt A + Real.sqrt B) * Real.sqrt s -
      (Real.sqrt ((A : ℝ) * B) + (s : ℝ)) =
      (Real.sqrt B - Real.sqrt s) * (Real.sqrt s - Real.sqrt A) := by
    rw [Real.sqrt_mul hAr.le]
    have hss : Real.sqrt s ^ 2 = (s : ℝ) := Real.sq_sqrt hs_pos.le
    nlinarith
  have h1 : 0 ≤ Real.sqrt B - Real.sqrt s :=
    sub_nonneg.mpr (Real.sqrt_le_sqrt (Nat.cast_le.mpr hsB))
  have h2 : 0 ≤ Real.sqrt s - Real.sqrt A :=
    sub_nonneg.mpr (Real.sqrt_le_sqrt (Nat.cast_le.mpr hAs))
  have hcore : Real.sqrt ((A : ℝ) * B) + (s : ℝ) ≤ (Real.sqrt A + Real.sqrt B) * Real.sqrt s := by
    nlinarith [mul_nonneg h1 h2]
  have hmul : c * (Real.sqrt ((A : ℝ) * B) + (s : ℝ)) ≤
      (c * Real.sqrt s) * (Real.sqrt A + Real.sqrt B) := by
    have := mul_le_mul_of_nonneg_left hcore hc; linarith
  calc
    c * Real.sqrt ((A : ℝ) * B) / (Real.sqrt A + Real.sqrt B) +
        (c / (Real.sqrt A + Real.sqrt B)) * (s : ℝ)
      = c * (Real.sqrt ((A : ℝ) * B) + (s : ℝ)) / (Real.sqrt A + Real.sqrt B) := by ring
    _ ≤ ((c * Real.sqrt s) * (Real.sqrt A + Real.sqrt B)) / (Real.sqrt A + Real.sqrt B) :=
        div_le_div_of_nonneg_right hmul hden.le
    _ = c * Real.sqrt s := by field_simp [hden.ne']

private theorem measureReal_tail_block_le {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {A : ℕ → Set Ω} {Z : ℕ → Ω → ℝ}
    (hA : ∀ k, MeasurableSet[ℱ k] (A k)) (hZ : ∀ k, StronglyMeasurable[ℱ (k + 1)] (Z k))
    (hint : ∀ (k : ℕ) (lam : ℝ), Integrable (fun ω ↦ Real.exp (lam * (A k).indicator (Z k) ω)) P)
    (hmgf : ∀ (k : ℕ) (lam : ℝ), P[fun ω ↦ Real.exp (lam * (A k).indicator (Z k) ω) | ℱ k] ≤ᵐ[P]
      fun _ ↦ Real.exp (lam ^ 2 / 2))
    {r A₀ B₀ : ℕ} (hr : 1 ≤ r) (hA₀ : 0 < A₀) (hAB : A₀ ≤ B₀) :
    let cnt : Ω → ℕ := fun ω ↦ ∑ k ∈ Finset.range r, (A k).indicator (fun _ ↦ 1) ω
    let sumZ : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.range r, (A k).indicator (Z k) ω
    P.real {ω | A₀ ≤ cnt ω ∧ cnt ω ≤ B₀ ∧
        Real.sqrt (6 * (cnt ω : ℝ) * Real.log (r + 1 : ℝ)) < sumZ ω} ≤
      Real.exp (-12 * Real.log (r + 1 : ℝ) * Real.sqrt ((A₀ : ℝ) * B₀) /
        (Real.sqrt A₀ + Real.sqrt B₀) ^ 2) := by
  intro cnt sumZ
  have hlog_pos : 0 < Real.log (r + 1 : ℝ) :=
    Real.log_pos (by exact_mod_cast Nat.succ_lt_succ hr)
  let c : ℝ := Real.sqrt (6 * Real.log (r + 1 : ℝ))
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hAr : (0 : ℝ) < A₀ := Nat.cast_pos.mpr hA₀
  have _ : (0 : ℝ) < B₀ := lt_of_lt_of_le hAr (Nat.cast_le.mpr hAB)
  have hden_pos : 0 < Real.sqrt A₀ + Real.sqrt B₀ := by positivity
  let a : ℝ := c * Real.sqrt ((A₀ : ℝ) * B₀) / (Real.sqrt A₀ + Real.sqrt B₀)
  let b : ℝ := c / (Real.sqrt A₀ + Real.sqrt B₀)
  have hsub :
      {ω | A₀ ≤ cnt ω ∧ cnt ω ≤ B₀ ∧
          Real.sqrt (6 * (cnt ω : ℝ) * Real.log (r + 1 : ℝ)) < sumZ ω} ⊆
        {ω | ∃ n : ℕ, a + b * (∑ k ∈ Finset.range n, (A k).indicator (fun _ ↦ (1 : ℝ)) ω) ≤
            ∑ k ∈ Finset.range n, (A k).indicator (Z k) ω} := by
    rintro ω ⟨hlo, hhi, hgt⟩
    refine ⟨r, ?_⟩
    have hcast : (∑ k ∈ Finset.range r, (A k).indicator (fun _ ↦ (1 : ℝ)) ω) = (cnt ω : ℝ) := by
      classical
      rw [Nat.cast_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by by_cases h : ω ∈ A k <;> simp [h]
    have hsqrt_eq : c * Real.sqrt (cnt ω) =
        Real.sqrt (6 * (cnt ω : ℝ) * Real.log (r + 1 : ℝ)) := by
      dsimp only [c]; rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
    rw [hcast]
    exact (secant_sqrt_le hc_pos.le hA₀ hlo hhi).trans (hsqrt_eq ▸ hgt.le)
  have hcross := measureReal_exists_masked_sum_ge_le (a := a) (b := b) (div_pos hc_pos hden_pos)
    hA hZ (fun k ↦ hint k (2 * b)) (fun k ↦ hmgf k (2 * b))
  have hexp_eq : -2 * a * b =
      -12 * Real.log (r + 1 : ℝ) * Real.sqrt ((A₀ : ℝ) * B₀) /
        (Real.sqrt A₀ + Real.sqrt B₀) ^ 2 := by
    have hcsq : c ^ 2 = 6 * Real.log (r + 1 : ℝ) := Real.sq_sqrt (by positivity)
    dsimp only [a, b]
    calc -2 * (c * Real.sqrt ((A₀ : ℝ) * B₀) / (Real.sqrt A₀ + Real.sqrt B₀)) *
          (c / (Real.sqrt A₀ + Real.sqrt B₀))
        = -2 * c ^ 2 * Real.sqrt ((A₀ : ℝ) * B₀) / (Real.sqrt A₀ + Real.sqrt B₀) ^ 2 := by
            field_simp [hden_pos.ne']
      _ = -12 * Real.log (r + 1 : ℝ) * Real.sqrt ((A₀ : ℝ) * B₀) /
          (Real.sqrt A₀ + Real.sqrt B₀) ^ 2 := by rw [hcsq]; ring
  rw [← hexp_eq]
  exact (measureReal_mono hsub (measure_ne_top P _)).trans hcross

private theorem nat_two_mul_pow_eleven_le {M : ℕ} (hM : 3 ≤ M) : (2 * M) ^ 11 ≤ (2 ^ M) ^ 10 := by
  induction M, hM using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h11 : (2 * (m + 1)) ^ 11 * 3 ^ 11 ≤ 4 ^ 11 * (2 * m) ^ 11 := by
      calc (2 * (m + 1)) ^ 11 * 3 ^ 11 = (2 * (3 * (m + 1))) ^ 11 := by ring
        _ ≤ (2 * (4 * m)) ^ 11 := Nat.pow_le_pow_left (by omega) 11
        _ = 4 ^ 11 * (2 * m) ^ 11 := by ring
    have htot : (2 * (m + 1)) ^ 11 * 3 ^ 11 ≤ (2 ^ (m + 1)) ^ 10 * 3 ^ 11 := by
      calc (2 * (m + 1)) ^ 11 * 3 ^ 11 ≤ 4 ^ 11 * (2 * m) ^ 11 := h11
        _ ≤ (3 ^ 11 * 2 ^ 10) * (2 ^ m) ^ 10 := Nat.mul_le_mul (by norm_num) ih
        _ = (2 ^ (m + 1)) ^ 10 * 3 ^ 11 := by rw [pow_succ]; ring
    exact Nat.le_of_mul_le_mul_right htot (by norm_num)

private theorem exp_neg_36_div_13_le {r : ℕ} (hr : r = 2 ∨ r = 3) :
    Real.exp (-(36 / 13 : ℝ) * Real.log (r + 1 : ℝ)) ≤ 1 / (2 * (r + 1 : ℝ) ^ 2) := by
  have ht_pos : (0 : ℝ) < (r + 1 : ℝ) := by exact_mod_cast Nat.succ_pos r
  have hpow : 2 ^ 13 ≤ (r + 1) ^ 10 := by rcases hr with rfl | rfl <;> norm_num
  have hpow_r : (2 * (r + 1 : ℝ) ^ 2) ^ 13 ≤ (r + 1 : ℝ) ^ 36 := by
    exact_mod_cast show (2 * (r + 1) ^ 2) ^ 13 ≤ (r + 1) ^ 36 by
      calc (2 * (r + 1) ^ 2) ^ 13 = 2 ^ 13 * (r + 1) ^ 26 := by ring
        _ ≤ (r + 1) ^ 10 * (r + 1) ^ 26 := Nat.mul_le_mul_right _ hpow
        _ = (r + 1) ^ 36 := by ring
  have hexp_pow : (2 * (r + 1 : ℝ) ^ 2) ^ 13 ≤
      (Real.exp ((36 / 13 : ℝ) * Real.log (r + 1 : ℝ))) ^ 13 := by
    rw [← Real.exp_nat_mul, show ((13 : ℕ) : ℝ) * ((36 / 13 : ℝ) * Real.log (r + 1 : ℝ)) =
        ((36 : ℕ) : ℝ) * Real.log (r + 1 : ℝ) by push_cast; ring,
      Real.exp_nat_mul, Real.exp_log ht_pos]
    exact hpow_r
  have hle := (pow_le_pow_iff_left₀ (by positivity) (Real.exp_nonneg _) (by decide)).mp hexp_pow
  rw [show -(36 / 13 : ℝ) * Real.log (r + 1 : ℝ) =
      -((36 / 13 : ℝ) * Real.log (r + 1 : ℝ)) by ring, Real.exp_neg, inv_eq_one_div]
  exact div_le_div_of_nonneg_left zero_le_one (by positivity) hle

private theorem mul_exp_neg_32_div_11_le {r M : ℕ} (hr : 4 ≤ r) (hM : 2 ^ M ≤ r + 1)
    (hM_ge : 2 ≤ M) :
    (M : ℝ) * Real.exp (-(32 / 11 : ℝ) * Real.log (r + 1 : ℝ)) ≤ 1 / (2 * (r + 1 : ℝ) ^ 2) := by
  have ht_pos : (0 : ℝ) < (r + 1 : ℝ) := by exact_mod_cast Nat.succ_pos r
  have hnat_bound : (2 * M) ^ 11 ≤ (r + 1) ^ 10 := by
    rcases eq_or_lt_of_le hM_ge with rfl | hM3
    · exact (by norm_num : (2 * 2) ^ 11 ≤ 5 ^ 10).trans (Nat.pow_le_pow_left (by omega) 10)
    · exact (nat_two_mul_pow_eleven_le hM3).trans (Nat.pow_le_pow_left hM 10)
  have hpow_r : (2 * (M : ℝ) * (r + 1 : ℝ) ^ 2) ^ 11 ≤ (r + 1 : ℝ) ^ 32 := by
    exact_mod_cast show (2 * M * (r + 1) ^ 2) ^ 11 ≤ (r + 1) ^ 32 by
      calc (2 * M * (r + 1) ^ 2) ^ 11 = (2 * M) ^ 11 * (r + 1) ^ 22 := by ring
        _ ≤ (r + 1) ^ 10 * (r + 1) ^ 22 := Nat.mul_le_mul_right _ hnat_bound
        _ = (r + 1) ^ 32 := by ring
  have hexp_pow : (2 * (M : ℝ) * (r + 1 : ℝ) ^ 2) ^ 11 ≤
      (Real.exp ((32 / 11 : ℝ) * Real.log (r + 1 : ℝ))) ^ 11 := by
    rw [← Real.exp_nat_mul, show ((11 : ℕ) : ℝ) * ((32 / 11 : ℝ) * Real.log (r + 1 : ℝ)) =
        ((32 : ℕ) : ℝ) * Real.log (r + 1 : ℝ) by push_cast; ring,
      Real.exp_nat_mul, Real.exp_log ht_pos]
    exact hpow_r
  have hle := (pow_le_pow_iff_left₀ (by positivity) (Real.exp_nonneg _) (by decide)).mp hexp_pow
  rw [show -(32 / 11 : ℝ) * Real.log (r + 1 : ℝ) =
      -((32 / 11 : ℝ) * Real.log (r + 1 : ℝ)) by ring, Real.exp_neg]
  calc (M : ℝ) * (Real.exp ((32 / 11 : ℝ) * Real.log (r + 1 : ℝ)))⁻¹
      ≤ (M : ℝ) * (2 * (M : ℝ) * (r + 1 : ℝ) ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hle) (Nat.cast_nonneg M)
    _ = 1 / (2 * (r + 1 : ℝ) ^ 2) := by
        have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
        field_simp [hM_ne, ht_pos.ne']

private theorem measureReal_one_sided_tail_le {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {A : ℕ → Set Ω} {Z : ℕ → Ω → ℝ}
    (hA : ∀ k, MeasurableSet[ℱ k] (A k)) (hZ : ∀ k, StronglyMeasurable[ℱ (k + 1)] (Z k))
    (hint : ∀ (k : ℕ) (lam : ℝ), Integrable (fun ω ↦ Real.exp (lam * (A k).indicator (Z k) ω)) P)
    (hmgf : ∀ (k : ℕ) (lam : ℝ), P[fun ω ↦ Real.exp (lam * (A k).indicator (Z k) ω) | ℱ k] ≤ᵐ[P]
      fun _ ↦ Real.exp (lam ^ 2 / 2))
    (r : ℕ) :
    let cnt : Ω → ℕ := fun ω ↦ ∑ k ∈ Finset.range r, (A k).indicator (fun _ ↦ 1) ω
    let sumZ : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.range r, (A k).indicator (Z k) ω
    P.real {ω | 0 < cnt ω ∧ Real.sqrt (6 * (cnt ω : ℝ) * Real.log (r + 1 : ℝ)) < sumZ ω} ≤
      1 / (2 * (r + 1 : ℝ) ^ 2) := by
  intro cnt sumZ
  by_cases hr0 : r = 0
  · subst hr0
    have hemp : {ω | 0 < cnt ω ∧
        Real.sqrt (6 * (cnt ω : ℝ) * Real.log ((0 : ℕ) + 1 : ℝ)) < sumZ ω} = ∅ := by
      ext ω; simp [cnt]
    rw [hemp, measureReal_empty]; positivity
  have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
  have hlog_pos : 0 < Real.log (r + 1 : ℝ) :=
    Real.log_pos (by exact_mod_cast Nat.succ_lt_succ hr1)
  have hcnt_le : ∀ ω, cnt ω ≤ r := fun ω ↦ by
    classical
    calc cnt ω ≤ ∑ _k ∈ Finset.range r, (1 : ℕ) := Finset.sum_le_sum fun k _ ↦ by
            by_cases h : ω ∈ A k <;> simp [h]
      _ = r := by simp
  by_cases hr_one : r = 1
  · subst hr_one
    have hsub :
        {ω | 0 < cnt ω ∧ Real.sqrt (6 * (cnt ω : ℝ) * Real.log ((1 : ℕ) + 1 : ℝ)) < sumZ ω} ⊆
          {ω | 1 ≤ cnt ω ∧ cnt ω ≤ 1 ∧
            Real.sqrt (6 * (cnt ω : ℝ) * Real.log ((1 : ℕ) + 1 : ℝ)) < sumZ ω} :=
      fun ω ⟨hpos, hgt⟩ ↦ ⟨hpos, hcnt_le ω, hgt⟩
    have hblk := measureReal_tail_block_le hA hZ hint hmgf (r := 1) (A₀ := 1) (B₀ := 1)
      le_rfl Nat.one_pos le_rfl
    refine (measureReal_mono hsub (measure_ne_top P _)).trans (hblk.trans_eq ?_)
    have harg : -12 * Real.log ((1 : ℕ) + 1 : ℝ) *
        Real.sqrt (((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)) /
        (Real.sqrt ((1 : ℕ) : ℝ) + Real.sqrt ((1 : ℕ) : ℝ)) ^ 2 = -((3 : ℕ) * Real.log 2) := by
      norm_num; ring
    rw [harg, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num)]; norm_num
  by_cases hr23 : r = 2 ∨ r = 3
  · have hsub :
        {ω | 0 < cnt ω ∧ Real.sqrt (6 * (cnt ω : ℝ) * Real.log (r + 1 : ℝ)) < sumZ ω} ⊆
          {ω | 1 ≤ cnt ω ∧ cnt ω ≤ r ∧
            Real.sqrt (6 * (cnt ω : ℝ) * Real.log (r + 1 : ℝ)) < sumZ ω} :=
      fun ω ⟨hpos, hgt⟩ ↦ ⟨hpos, hcnt_le ω, hgt⟩
    have hblk := measureReal_tail_block_le hA hZ hint hmgf (r := r) (A₀ := 1) (B₀ := r)
      hr1 Nat.one_pos hr1
    have h7sq : 3 + 3 * (r : ℝ) ≤ 7 * Real.sqrt r := by
      rcases hr23 with rfl | rfl
      · have h : (81 : ℝ) ≤ (7 * Real.sqrt 2) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
        push_cast; nlinarith [Real.sqrt_nonneg 2]
      · have h : (144 : ℝ) ≤ (7 * Real.sqrt 3) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
        push_cast; nlinarith [Real.sqrt_nonneg 3]
    have hden_pos : (0 : ℝ) < (Real.sqrt 1 + Real.sqrt r) ^ 2 := by positivity
    have hcoeff : 3 * (Real.sqrt 1 + Real.sqrt r) ^ 2 ≤ 13 * Real.sqrt ((1 : ℝ) * r) := by
      have hsq : (Real.sqrt r) ^ 2 = (r : ℝ) := Real.sq_sqrt (by positivity)
      rw [Real.sqrt_one, one_mul]; nlinarith
    have hrate : -12 * Real.log (r + 1 : ℝ) * Real.sqrt ((1 : ℝ) * r) /
        (Real.sqrt 1 + Real.sqrt r) ^ 2 ≤ -(36 / 13 : ℝ) * Real.log (r + 1 : ℝ) := by
      rw [div_le_iff₀ hden_pos]
      have hmul := mul_le_mul_of_nonneg_left hcoeff hlog_pos.le
      calc -(12 : ℝ) * Real.log (r + 1 : ℝ) * Real.sqrt ((1 : ℝ) * r)
          = -(12 / 13 : ℝ) * (Real.log (r + 1 : ℝ) * (13 * Real.sqrt ((1 : ℝ) * r))) := by ring
        _ ≤ -(12 / 13 : ℝ) * (Real.log (r + 1 : ℝ) * (3 * (Real.sqrt 1 + Real.sqrt r) ^ 2)) :=
            mul_le_mul_of_nonpos_left hmul (by norm_num)
        _ = -(36 / 13 : ℝ) * Real.log (r + 1 : ℝ) * (Real.sqrt 1 + Real.sqrt r) ^ 2 := by ring
    refine (measureReal_mono hsub (measure_ne_top P _)).trans (hblk.trans ?_)
    simpa only [Nat.cast_one] using (Real.exp_le_exp.mpr hrate).trans (exp_neg_36_div_13_le hr23)
  have hr4 : 4 ≤ r := by omega
  let M : ℕ := Nat.log 2 (r + 1)
  have hM_le : 2 ^ M ≤ r + 1 := Nat.pow_log_le_self 2 (by omega)
  have hM_lt : r + 1 < 2 ^ (M + 1) := Nat.lt_pow_succ_log_self (by norm_num) (r + 1)
  have hM_ge2 : 2 ≤ M := (show 2 = Nat.log 2 4 by decide) ▸ Nat.log_mono_right (by omega)
  have hcov :
      {ω | 0 < cnt ω ∧ Real.sqrt (6 * (cnt ω : ℝ) * Real.log (r + 1 : ℝ)) < sumZ ω} ⊆
        ⋃ k ∈ Finset.Icc 1 M, {ω | 2 ^ k - 1 ≤ cnt ω ∧ cnt ω ≤ 2 * (2 ^ k - 1) ∧
            Real.sqrt (6 * (cnt ω : ℝ) * Real.log (r + 1 : ℝ)) < sumZ ω} := by
    rintro ω ⟨hpos, hgt⟩
    have hcnt_lt : cnt ω + 1 < 2 ^ (M + 1) := lt_of_le_of_lt (Nat.succ_le_succ (hcnt_le ω)) hM_lt
    let k := Nat.log 2 (cnt ω + 1)
    have hk1 : 1 ≤ k := (show 1 = Nat.log 2 2 by decide) ▸ Nat.log_mono_right (by omega)
    have h2k : 2 ^ k ≤ cnt ω + 1 := Nat.pow_log_le_self 2 (by omega)
    have hkM : k ≤ M := by
      by_contra hnot
      have hpow_le : 2 ^ (M + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hlo : 2 ^ k - 1 ≤ cnt ω := by omega
    have hhi : cnt ω ≤ 2 * (2 ^ k - 1) := by
      have hlt : cnt ω + 1 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) (cnt ω + 1)
      have hpow_eq : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      rw [hpow_eq] at hlt
      have hk_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
      omega
    exact Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hk1, hkM⟩) ⟨hlo, hhi, hgt⟩
  have h17 : (24 : ℝ) ≤ 17 * Real.sqrt 2 := by
    have : (576 : ℝ) ≤ (17 * Real.sqrt 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hblk_le : ∀ k ∈ Finset.Icc 1 M,
      P.real {ω | 2 ^ k - 1 ≤ cnt ω ∧ cnt ω ≤ 2 * (2 ^ k - 1) ∧
          Real.sqrt (6 * (cnt ω : ℝ) * Real.log (r + 1 : ℝ)) < sumZ ω} ≤
        Real.exp (-(32 / 11 : ℝ) * Real.log (r + 1 : ℝ)) := fun k hk ↦ by
    have hpow_ge2 : 2 ≤ 2 ^ k :=
      (by norm_num : 2 = 2 ^ 1) ▸ Nat.pow_le_pow_right (by norm_num) (Finset.mem_Icc.mp hk).1
    have hA_pos : 0 < 2 ^ k - 1 := by omega
    have hblk := measureReal_tail_block_le hA hZ hint hmgf (r := r)
      (A₀ := 2 ^ k - 1) (B₀ := 2 * (2 ^ k - 1)) hr1 hA_pos (by omega)
    let u : ℝ := ((2 ^ k - 1 : ℕ) : ℝ)
    have hu_pos : 0 < u := Nat.cast_pos.mpr hA_pos
    have hcast2 : ((2 * (2 ^ k - 1) : ℕ) : ℝ) = 2 * u := by push_cast; rfl
    have hden_pos : 0 < (Real.sqrt u + Real.sqrt (2 * u)) ^ 2 := by positivity
    have hsqrt_ab : Real.sqrt (u * (2 * u)) = Real.sqrt 2 * u := by
      rw [show u * (2 * u) = 2 * u ^ 2 by ring, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq hu_pos.le]
    have hsqrt_den : (Real.sqrt u + Real.sqrt (2 * u)) ^ 2 = (3 + 2 * Real.sqrt 2) * u := by
      rw [Real.sqrt_mul (by norm_num)]
      have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu_pos.le
      have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith
    have hcoeff : 8 * (Real.sqrt u + Real.sqrt (2 * u)) ^ 2 ≤ 33 * Real.sqrt (u * (2 * u)) := by
      rw [hsqrt_ab, hsqrt_den]; nlinarith [mul_le_mul_of_nonneg_right h17 hu_pos.le]
    have hrate : -12 * Real.log (r + 1 : ℝ) * Real.sqrt (u * (2 * u)) /
        (Real.sqrt u + Real.sqrt (2 * u)) ^ 2 ≤ -(32 / 11 : ℝ) * Real.log (r + 1 : ℝ) := by
      rw [div_le_iff₀ hden_pos]; linarith [mul_le_mul_of_nonneg_left hcoeff hlog_pos.le]
    rw [hcast2] at hblk
    exact hblk.trans (Real.exp_le_exp.mpr hrate)
  have hsum_le :
      (∑ k ∈ Finset.Icc 1 M, P.real {ω | 2 ^ k - 1 ≤ cnt ω ∧ cnt ω ≤ 2 * (2 ^ k - 1) ∧
          Real.sqrt (6 * (cnt ω : ℝ) * Real.log (r + 1 : ℝ)) < sumZ ω}) ≤
        (M : ℝ) * Real.exp (-(32 / 11 : ℝ) * Real.log (r + 1 : ℝ)) :=
    (Finset.sum_le_sum hblk_le).trans_eq (by simp [Nat.card_Icc])
  exact (measureReal_mono hcov (measure_ne_top P _)).trans <|
    (measureReal_biUnion_finset_le _ _).trans <|
      hsum_le.trans (mul_exp_neg_32_div_11_le hr4 hM_le hM_ge2)

private theorem measureReal_two_sided_tail_le {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {A : ℕ → Set Ω} {Z : ℕ → Ω → ℝ}
    (hA : ∀ k, MeasurableSet[ℱ k] (A k)) (hZ : ∀ k, StronglyMeasurable[ℱ (k + 1)] (Z k))
    (hint : ∀ (k : ℕ) (lam : ℝ), Integrable (fun ω ↦ Real.exp (lam * (A k).indicator (Z k) ω)) P)
    (hmgf : ∀ (k : ℕ) (lam : ℝ), P[fun ω ↦ Real.exp (lam * (A k).indicator (Z k) ω) | ℱ k] ≤ᵐ[P]
      fun _ ↦ Real.exp (lam ^ 2 / 2))
    (r : ℕ) :
    let cnt : Ω → ℕ := fun ω ↦ ∑ k ∈ Finset.range r, (A k).indicator (fun _ ↦ 1) ω
    let mean : Ω → ℝ := fun ω ↦ if 0 < cnt ω then
      (∑ k ∈ Finset.range r, (A k).indicator (Z k) ω) / (cnt ω : ℝ) else 0
    P.real {ω | 0 < cnt ω ∧ confRadius r (cnt ω) < |mean ω|} ≤ 1 / ((r + 1 : ℝ) ^ 2) := by
  intro cnt mean
  let Zn : ℕ → Ω → ℝ := fun k ω ↦ -Z k ω
  have hint_n : ∀ k (lam : ℝ),
      Integrable (fun ω ↦ Real.exp (lam * (A k).indicator (Zn k) ω)) P := fun k lam ↦ by
    simpa only [Zn, Set.indicator_neg, mul_neg, neg_mul] using hint k (-lam)
  have hmgf_n : ∀ k (lam : ℝ),
      P[fun ω ↦ Real.exp (lam * (A k).indicator (Zn k) ω) | ℱ k] ≤ᵐ[P]
        fun _ ↦ Real.exp (lam ^ 2 / 2) := fun k lam ↦ by
    simpa only [Zn, Set.indicator_neg, mul_neg, neg_mul, neg_sq] using hmgf k (-lam)
  have hsub :
      {ω | 0 < cnt ω ∧ confRadius r (cnt ω) < |mean ω|} ⊆
        {ω | 0 < cnt ω ∧ Real.sqrt (6 * (cnt ω : ℝ) * Real.log (r + 1 : ℝ)) <
            ∑ k ∈ Finset.range r, (A k).indicator (Z k) ω} ∪
        {ω | 0 < cnt ω ∧ Real.sqrt (6 * (cnt ω : ℝ) * Real.log (r + 1 : ℝ)) <
            ∑ k ∈ Finset.range r, (A k).indicator (Zn k) ω} := by
    rintro ω ⟨hpos, hgt⟩
    have hs_pos : (0 : ℝ) < (cnt ω : ℝ) := Nat.cast_pos.mpr hpos
    have hmean_eq : mean ω = (∑ k ∈ Finset.range r, (A k).indicator (Z k) ω) / (cnt ω : ℝ) := by
      dsimp only [mean]; rw [ite_eq_left_iff]; exact fun h ↦ absurd hpos h
    have hrad : (cnt ω : ℝ) * confRadius r (cnt ω) =
        Real.sqrt (6 * (cnt ω : ℝ) * Real.log (r + 1 : ℝ)) := by
      rw [confRadius_apply]
      calc (cnt ω : ℝ) * Real.sqrt (6 * Real.log (r + 1 : ℝ) / (cnt ω : ℝ))
          = Real.sqrt ((cnt ω : ℝ) ^ 2) *
              Real.sqrt (6 * Real.log (r + 1 : ℝ) / (cnt ω : ℝ)) := by
            rw [Real.sqrt_sq hs_pos.le]
        _ = Real.sqrt ((cnt ω : ℝ) ^ 2 * (6 * Real.log (r + 1 : ℝ) / (cnt ω : ℝ))) := by
            rw [← Real.sqrt_mul (sq_nonneg _)]
        _ = Real.sqrt (6 * (cnt ω : ℝ) * Real.log (r + 1 : ℝ)) := by
            congr 1; rw [sq, mul_assoc, mul_div_cancel₀ _ hs_pos.ne']; ring
    have hmul : (cnt ω : ℝ) * confRadius r (cnt ω) < |(cnt ω : ℝ) * mean ω| := by
      calc (cnt ω : ℝ) * confRadius r (cnt ω) < (cnt ω : ℝ) * |mean ω| :=
            mul_lt_mul_of_pos_left hgt hs_pos
        _ = |(cnt ω : ℝ)| * |mean ω| := by rw [abs_of_pos hs_pos]
        _ = |(cnt ω : ℝ) * mean ω| := (abs_mul _ _).symm
    rw [hrad, hmean_eq, mul_div_cancel₀ _ hs_pos.ne', lt_abs] at hmul
    rcases hmul with h1 | h2
    · exact Or.inl ⟨hpos, h1⟩
    · exact Or.inr ⟨hpos, by simpa only [Zn, Set.indicator_neg, Finset.sum_neg_distrib] using h2⟩
  calc P.real {ω | 0 < cnt ω ∧ confRadius r (cnt ω) < |mean ω|}
      ≤ P.real ({ω | 0 < cnt ω ∧ Real.sqrt (6 * (cnt ω : ℝ) * Real.log (r + 1 : ℝ)) <
            ∑ k ∈ Finset.range r, (A k).indicator (Z k) ω} ∪
          {ω | 0 < cnt ω ∧ Real.sqrt (6 * (cnt ω : ℝ) * Real.log (r + 1 : ℝ)) <
            ∑ k ∈ Finset.range r, (A k).indicator (Zn k) ω}) :=
        measureReal_mono hsub (measure_ne_top P _)
    _ ≤ P.real {ω | 0 < cnt ω ∧ Real.sqrt (6 * (cnt ω : ℝ) * Real.log (r + 1 : ℝ)) <
            ∑ k ∈ Finset.range r, (A k).indicator (Z k) ω} +
          P.real {ω | 0 < cnt ω ∧ Real.sqrt (6 * (cnt ω : ℝ) * Real.log (r + 1 : ℝ)) <
            ∑ k ∈ Finset.range r, (A k).indicator (Zn k) ω} := measureReal_union_le _ _
    _ ≤ 1 / (2 * (r + 1 : ℝ) ^ 2) + 1 / (2 * (r + 1 : ℝ) ^ 2) :=
        add_le_add (measureReal_one_sided_tail_le hA hZ hint hmgf r)
          (measureReal_one_sided_tail_le hA (fun k ↦ (hZ k).neg) hint_n hmgf_n r)
    _ = 1 / ((r + 1 : ℝ) ^ 2) := by field_simp; ring

/-- **Lemma B.1 (`\label{lemm:bad-event-prob}`, `appendix_upper.tex:68–97`)**: for every
completed round count `r : ℕ`, the bad confidence event `(goodEvent m Y Ya μ γ r)ᶜ` has
probability at most `2 * N * K / (r + 1)^2`. -/
theorem lemm_bad_event_prob {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {N K : ℕ} {μ : Fin N → Fin K → ℝ} {γ : Fin K → Fin N → ℝ}
    {m : ℕ → Ω → (Fin N ≃. Fin K)} {Y : ℕ → Fin N → Ω → ℝ} {Ya : ℕ → Fin K → Ω → ℝ}
    (hbandit : IsTwoSidedSubGaussianBandit ℱ P μ γ m Y Ya) (r : ℕ) :
    P.real (goodEvent m Y Ya μ γ r)ᶜ ≤ 2 * (N : ℝ) * (K : ℝ) / ((r + 1 : ℝ) ^ 2) := by
  have hu_le : ∀ (i : Fin N) (j : Fin K), P.real {ω | 0 < pullCount m r i j ω ∧
      confRadius r (pullCount m r i j ω) < |μ i j - empUserMean m Y r i j ω|} ≤
      1 / ((r + 1 : ℝ) ^ 2) := fun i j ↦ by
    classical
    let A : ℕ → Set Ω := fun k ↦ {ω | m k ω i = some j}
    let Z : ℕ → Ω → ℝ := fun k ω ↦ Y k i ω - μ i j
    have hind : ∀ k ω, (A k).indicator (Z k) ω =
        if m k ω i = some j then Y k i ω - μ i j else 0 := fun k ω ↦ by
      by_cases hω : m k ω i = some j <;> simp [A, Z, hω]
    have htail := measureReal_two_sided_tail_le (ℱ := ℱ) (P := P) (A := A) (Z := Z)
      (fun k ↦ measurableSet_userPull (hbandit.1 k) i j)
      (fun k ↦ (hbandit.2.1 k i).sub stronglyMeasurable_const)
      (fun k lam ↦ by simpa only [hind] using hbandit.2.2.2.1 k i j lam)
      (fun k lam ↦ by simpa only [hind] using hbandit.2.2.2.2.1 k i j lam) r
    refine (measureReal_mono ?_ (measure_ne_top P _)).trans htail
    rintro ω ⟨hpos, hgt⟩; dsimp only
    have hcnt : (∑ k ∈ Finset.range r, (A k).indicator (fun _ ↦ 1) ω) = pullCount m r i j ω := by
      rw [pullCount_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hω : m k ω i = some j <;> simp [A, hω]
    have hsum : (∑ k ∈ Finset.range r, (A k).indicator (Z k) ω) =
        empUserSum m Y r i j ω - (pullCount m r i j ω : ℝ) * μ i j := by
      simp only [hind, empUserSum_apply, pullCount_apply, Nat.cast_sum, Finset.sum_mul,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hω : m k ω i = some j <;> simp [hω]
    have hs_pos : (0 : ℝ) < (pullCount m r i j ω : ℝ) := Nat.cast_pos.mpr hpos
    refine ⟨hcnt.symm ▸ hpos, ?_⟩
    simp only [hcnt, hsum, eq_true hpos, ite_true]
    rw [sub_div, mul_div_cancel_left₀ _ hs_pos.ne', abs_sub_comm, ← empUserMean_of_pos hpos]
    exact hgt
  have ha_le : ∀ (i : Fin N) (j : Fin K), P.real {ω | 0 < pullCount m r i j ω ∧
      confRadius r (pullCount m r i j ω) < |γ j i - empArmMean m Ya r j i ω|} ≤
      1 / ((r + 1 : ℝ) ^ 2) := fun i j ↦ by
    classical
    let A : ℕ → Set Ω := fun k ↦ {ω | (m k ω).symm j = some i}
    let Z : ℕ → Ω → ℝ := fun k ω ↦ Ya k j ω - γ j i
    have hind : ∀ k ω, (A k).indicator (Z k) ω =
        if (m k ω).symm j = some i then Ya k j ω - γ j i else 0 := fun k ω ↦ by
      by_cases hω : (m k ω).symm j = some i <;> simp [A, Z, hω]
    have htail := measureReal_two_sided_tail_le (ℱ := ℱ) (P := P) (A := A) (Z := Z)
      (fun k ↦ measurableSet_armPull (hbandit.1 k) j i)
      (fun k ↦ (hbandit.2.2.1 k j).sub stronglyMeasurable_const)
      (fun k lam ↦ by simpa only [hind] using hbandit.2.2.2.2.2.1 k j i lam)
      (fun k lam ↦ by simpa only [hind] using hbandit.2.2.2.2.2.2 k j i lam) r
    refine (measureReal_mono ?_ (measure_ne_top P _)).trans htail
    rintro ω ⟨hpos, hgt⟩; dsimp only
    have hcnt : (∑ k ∈ Finset.range r, (A k).indicator (fun _ ↦ 1) ω) = pullCount m r i j ω := by
      rw [pullCount_eq_sum_symm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hω : (m k ω).symm j = some i <;> simp [A, hω]
    have hsum : (∑ k ∈ Finset.range r, (A k).indicator (Z k) ω) =
        empArmSum m Ya r j i ω - (pullCount m r i j ω : ℝ) * γ j i := by
      rw [pullCount_eq_sum_symm]
      simp only [hind, empArmSum_apply, Nat.cast_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hω : (m k ω).symm j = some i <;> simp [hω]
    have hs_pos : (0 : ℝ) < (pullCount m r i j ω : ℝ) := Nat.cast_pos.mpr hpos
    refine ⟨hcnt.symm ▸ hpos, ?_⟩
    simp only [hcnt, hsum, eq_true hpos, ite_true]
    rw [sub_div, mul_div_cancel_left₀ _ hs_pos.ne', abs_sub_comm, ← empArmMean_of_pos hpos]
    exact hgt
  have hdecomp :
      (goodEvent m Y Ya μ γ r)ᶜ ⊆
        ⋃ p ∈ (Finset.univ : Finset (Fin N × Fin K)),
          ({ω | 0 < pullCount m r p.1 p.2 ω ∧ confRadius r (pullCount m r p.1 p.2 ω) <
              |μ p.1 p.2 - empUserMean m Y r p.1 p.2 ω|} ∪
           {ω | 0 < pullCount m r p.1 p.2 ω ∧ confRadius r (pullCount m r p.1 p.2 ω) <
              |γ p.2 p.1 - empArmMean m Ya r p.2 p.1 ω|}) := by
    intro ω hω
    rw [Set.mem_compl_iff, mem_goodEvent_iff] at hω
    push Not at hω
    obtain ⟨i, j, hpos, hfail⟩ := hω
    refine Set.mem_biUnion (Finset.mem_univ (i, j)) ?_
    by_cases hu : confRadius r (pullCount m r i j ω) < |μ i j - empUserMean m Y r i j ω|
    · exact Or.inl ⟨hpos, hu⟩
    · exact Or.inr ⟨hpos, hfail (le_of_not_gt hu)⟩
  calc P.real (goodEvent m Y Ya μ γ r)ᶜ
      ≤ P.real (⋃ p ∈ (Finset.univ : Finset (Fin N × Fin K)), _) :=
        measureReal_mono hdecomp (measure_ne_top P _)
    _ ≤ ∑ p ∈ (Finset.univ : Finset (Fin N × Fin K)),
          P.real ({ω | 0 < pullCount m r p.1 p.2 ω ∧ confRadius r (pullCount m r p.1 p.2 ω) <
              |μ p.1 p.2 - empUserMean m Y r p.1 p.2 ω|} ∪
            {ω | 0 < pullCount m r p.1 p.2 ω ∧ confRadius r (pullCount m r p.1 p.2 ω) <
              |γ p.2 p.1 - empArmMean m Ya r p.2 p.1 ω|}) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _p ∈ (Finset.univ : Finset (Fin N × Fin K)),
          (1 / ((r + 1 : ℝ) ^ 2) + 1 / ((r + 1 : ℝ) ^ 2)) :=
        Finset.sum_le_sum fun p _ ↦
          (measureReal_union_le _ _).trans (add_le_add (hu_le p.1 p.2) (ha_le p.1 p.2))
    _ = 2 * (N : ℝ) * (K : ℝ) / ((r + 1 : ℝ) ^ 2) := by simp [Fintype.card_prod]; ring

end MartingaleConcentration

section BaselAndWitness

/-- Finite Basel sum upper bound `∑_{r < T} 1 / (r + 1)^2 ≤ π^2 / 6`
(`appendix_upper.tex:163`). -/
theorem sum_inv_succ_sq_le (T : ℕ) :
    ∑ r ∈ Finset.range T, (1 : ℝ) / ((r : ℝ) + 1) ^ 2 ≤ Real.pi ^ 2 / 6 := by
  have hshift :
      ∑ r ∈ Finset.range T, (1 : ℝ) / ((r : ℝ) + 1) ^ 2 =
        ∑ n ∈ Finset.Ico 1 (T + 1), (1 : ℝ) / (n : ℝ) ^ 2 := by
    rw [← Finset.sum_Ico_add' (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) 0 T 1]; simp
  rw [hshift, ← hasSum_zeta_two.tsum_eq]
  exact hasSum_zeta_two.summable.sum_le_tsum (Finset.Ico 1 (T + 1)) fun n _ ↦ by positivity

/-- Combined bad-event union bound summed over `r < T`:
`∑_{r < T} P.real (goodEvent ... r)ᶜ ≤ N * K * π^2 / 3`. -/
theorem sum_lemm_bad_event_prob_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {N K : ℕ} {μ : Fin N → Fin K → ℝ} {γ : Fin K → Fin N → ℝ}
    {m : ℕ → Ω → (Fin N ≃. Fin K)} {Y : ℕ → Fin N → Ω → ℝ} {Ya : ℕ → Fin K → Ω → ℝ}
    (hbandit : IsTwoSidedSubGaussianBandit ℱ P μ γ m Y Ya) (T : ℕ) :
    ∑ r ∈ Finset.range T, P.real (goodEvent m Y Ya μ γ r)ᶜ ≤
      (N : ℝ) * (K : ℝ) * Real.pi ^ 2 / 3 := by
  calc ∑ r ∈ Finset.range T, P.real (goodEvent m Y Ya μ γ r)ᶜ
      ≤ ∑ r ∈ Finset.range T, (2 * (N : ℝ) * (K : ℝ)) * ((1 : ℝ) / ((r : ℝ) + 1) ^ 2) :=
        Finset.sum_le_sum fun r _ ↦ by
          simpa [div_eq_mul_inv, mul_assoc] using lemm_bad_event_prob hbandit r
    _ = (2 * (N : ℝ) * (K : ℝ)) * ∑ r ∈ Finset.range T, (1 : ℝ) / ((r : ℝ) + 1) ^ 2 := by
        rw [← Finset.mul_sum]
    _ ≤ (2 * (N : ℝ) * (K : ℝ)) * (Real.pi ^ 2 / 6) :=
        mul_le_mul_of_nonneg_left (sum_inv_succ_sq_le T) (by positivity)
    _ = (N : ℝ) * (K : ℝ) * Real.pi ^ 2 / 3 := by ring

private noncomputable def witnessCoinPair : Measure (Bool × Bool) :=
  (bernoulliMeasure true false ⟨2⁻¹, by constructor <;> norm_num⟩).prod
    (bernoulliMeasure true false ⟨2⁻¹, by constructor <;> norm_num⟩)

private instance : IsProbabilityMeasure witnessCoinPair := by
  unfold witnessCoinPair; infer_instance

private def witnessUserMean (i : Fin 2) (j : Fin 3) : ℝ :=
  if i = 0 then (j.1 : ℝ) else 2 - (j.1 : ℝ)

private def witnessArmMean (j : Fin 3) (i : Fin 2) : ℝ :=
  if j = 1 then 1 - (i.1 : ℝ) else (i.1 : ℝ)

private def witnessMatching (r : ℕ) : Fin 2 ≃. Fin 3 where
  toFun i := some ⟨(i.1 + r) % 3, Nat.mod_lt _ (by decide)⟩
  invFun j :=
    if ((0 + r) % 3) = j.1 then some 0 else if ((1 + r) % 3) = j.1 then some 1 else none
  inv i j := by
    fin_cases i <;> fin_cases j <;> simp only [Option.some.injEq] <;>
      split_ifs <;> simp_all [Fin.ext_iff] <;> omega

private lemma witnessCoordNoise_subgaussian (proj : Bool × Bool → Bool)
    (hbal : (if proj (true, true) then (1 : ℝ) else -1) +
        (if proj (true, false) then 1 else -1) + (if proj (false, true) then 1 else -1) +
        (if proj (false, false) then 1 else -1) = 0) (r : ℕ) :
    HasSubgaussianMGF (fun ω : ℕ → Bool × Bool ↦ if proj (ω r) then (1 : ℝ) else -1) 1
      (Measure.infinitePi (fun _ ↦ witnessCoinPair)) := by
  let P : Measure (ℕ → Bool × Bool) := Measure.infinitePi (fun _ ↦ witnessCoinPair)
  let base : Bool × Bool → ℝ := fun p ↦ if proj p then 1 else -1
  have hmem : ∀ᵐ ω ∂P, base (ω r) ∈ Set.Icc (-1 : ℝ) 1 :=
    Filter.Eventually.of_forall fun ω ↦ by dsimp only [base]; split_ifs <;> norm_num
  have hint0 : ∫ ω, base (ω r) ∂P = 0 := by
    have hint_map : ∫ p, base p ∂(P.map (fun ω : ℕ → Bool × Bool ↦ ω r)) =
        ∫ ω, base (ω r) ∂P :=
      integral_map (measurable_pi_apply r).aemeasurable
        (measurable_of_countable base).aestronglyMeasurable
    rw [← hint_map, Measure.infinitePi_map_eval (fun _ ↦ witnessCoinPair) r]
    unfold witnessCoinPair
    rw [integral_prod _ Integrable.of_finite]
    simp only [integral_bernoulliMeasure, smul_eq_mul]; norm_num
    have hsum4 : base (true, true) + base (true, false) +
        base (false, true) + base (false, false) = 0 := hbal
    linarith
  have hsub := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    ((measurable_of_countable base).comp (measurable_pi_apply r)).aemeasurable hmem
    (by simpa using hint0)
  have hc : (‖(1 : ℝ) - (-1 : ℝ)‖₊ / 2) ^ 2 = (1 : ℝ≥0) := by norm_num
  exact hc ▸ hsub

/-- Non-degenerate `N = 2, K = 3` stochastic two-sided `1`-sub-Gaussian matching bandit witness
with strict no-tie mean tables `(μ, γ)` and non-constant `±1` Rademacher noise at every round. -/
theorem exists_two_three_subGaussianBandit_noTies :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℕ mΩ) (P : Measure Ω)
      (μ : Fin 2 → Fin 3 → ℝ) (γ : Fin 3 → Fin 2 → ℝ)
      (m : ℕ → Ω → (Fin 2 ≃. Fin 3)) (Y : ℕ → Fin 2 → Ω → ℝ) (Ya : ℕ → Fin 3 → Ω → ℝ),
      IsProbabilityMeasure P ∧ HasNoTies μ γ ∧ IsTwoSidedSubGaussianBandit ℱ P μ γ m Y Ya := by
  let Ω := ℕ → Bool × Bool
  let mΩ : MeasurableSpace Ω := inferInstance
  let P : Measure Ω := Measure.infinitePi (fun _ ↦ witnessCoinPair)
  have hprob : IsProbabilityMeasure P := inferInstance
  let coord (k : ℕ) : Ω → Bool × Bool := fun ω ↦ ω k
  let ℱseq : ℕ → MeasurableSpace Ω :=
    fun r ↦ ⨆ k ∈ {k : ℕ | k < r}, MeasurableSpace.comap (coord k) inferInstance
  let ℱ : Filtration ℕ mΩ :=
    ⟨ℱseq, fun _ _ hr ↦ iSup₂_le fun k hk ↦ le_iSup₂_of_le k (lt_of_lt_of_le hk hr) le_rfl,
      fun _ ↦ iSup₂_le fun k _ ↦ (measurable_pi_apply k).comap_le⟩
  let m : ℕ → Ω → (Fin 2 ≃. Fin 3) := fun r _ ↦ witnessMatching r
  let Y : ℕ → Fin 2 → Ω → ℝ := fun r i ω ↦
    match m r ω i with | none => 0 | some j => witnessUserMean i j + if (ω r).1 then 1 else -1
  let Ya : ℕ → Fin 3 → Ω → ℝ := fun r j ω ↦
    match (m r ω).symm j with
    | none => 0 | some i => witnessArmMean j i + if (ω r).2 then 1 else -1
  have hnt : HasNoTies witnessUserMean witnessArmMean := by
    rw [hasNoTies_iff]
    refine ⟨fun i j₁ j₂ h ↦ ?_, fun j i₁ i₂ h ↦ ?_⟩
    · fin_cases i <;> fin_cases j₁ <;> fin_cases j₂ <;>
        simp_all [witnessUserMean] <;> norm_num at h
    · fin_cases j <;> fin_cases i₁ <;> fin_cases i₂ <;> simp_all [witnessArmMean]
  have hindep_r : ∀ r, Indep (MeasurableSpace.comap (coord r) inferInstance) (ℱ r) P := fun r ↦ by
    have hdisj : Disjoint ({r} : Set ℕ) {k : ℕ | k < r} :=
      Set.disjoint_singleton_left.mpr (lt_irrefl r)
    have hind : iIndep (fun k ↦ MeasurableSpace.comap (coord k) inferInstance) P :=
      (iIndepFun_infinitePi (X := fun _ (x : Bool × Bool) ↦ x) (fun _ ↦ measurable_id)).iIndep
    simpa only [iSup_singleton] using
      indep_iSup_of_disjoint (fun k ↦ (measurable_pi_apply k).comap_le) hind hdisj
  have hcond_sub : ∀ (r : ℕ) (proj : Bool × Bool → Bool),
      ((if proj (true, true) then (1 : ℝ) else -1) + (if proj (true, false) then 1 else -1) +
        (if proj (false, true) then 1 else -1) + (if proj (false, false) then 1 else -1) = 0) →
      ∀ (lam : ℝ),
        Integrable (fun ω : Ω ↦ Real.exp (lam * if proj (ω r) then (1 : ℝ) else -1)) P ∧
        P[fun ω : Ω ↦ Real.exp (lam * if proj (ω r) then (1 : ℝ) else -1) | ℱ r] ≤ᵐ[P]
          fun _ ↦ Real.exp (lam ^ 2 / 2) := fun r proj hbal lam ↦ by
    have hsub := witnessCoordNoise_subgaussian proj hbal r
    let g : Bool × Bool → ℝ := fun p ↦ Real.exp (lam * if proj p then 1 else -1)
    have hf_meas :
        StronglyMeasurable[MeasurableSpace.comap (coord r) inferInstance] (g ∘ coord r) :=
      ((measurable_of_countable g).comp (measurable_iff_comap_le.mpr le_rfl)).stronglyMeasurable
    have hcond := condExp_indep_eq (measurable_pi_apply r).comap_le (ℱ.le r) hf_meas (hindep_r r)
    have hmgf : ∫ ω, (g ∘ coord r) ω ∂P ≤ Real.exp (lam ^ 2 / 2) := by
      simpa [mgf, g, coord] using hsub.mgf_le lam
    refine ⟨hsub.integrable_exp_mul lam, ?_⟩
    filter_upwards [hcond] with ω hω
    change P[g ∘ coord r | ℱ r] ω ≤ Real.exp (lam ^ 2 / 2)
    rw [hω]; simpa using hmgf
  have hbal1 : (if (Prod.fst (true, true)) then (1 : ℝ) else -1) +
      (if (Prod.fst (true, false)) then 1 else -1) +
      (if (Prod.fst (false, true)) then 1 else -1) +
      (if (Prod.fst (false, false)) then 1 else -1) = 0 := by norm_num
  have hbal2 : (if (Prod.snd (true, true)) then (1 : ℝ) else -1) +
      (if (Prod.snd (true, false)) then 1 else -1) +
      (if (Prod.snd (false, true)) then 1 else -1) +
      (if (Prod.snd (false, false)) then 1 else -1) = 0 := by norm_num
  have hmeas_r : ∀ r, Measurable[ℱ (r + 1)] (coord r) := fun r ↦
    measurable_iff_comap_le.mpr (le_iSup₂_of_le r (Nat.lt_succ_self r) le_rfl)
  refine ⟨Ω, mΩ, ℱ, P, witnessUserMean, witnessArmMean, m, Y, Ya, hprob, hnt,
    fun r M ↦ by by_cases hM : witnessMatching r = M <;> simp [m, hM],
    fun r i ↦ Measurable.stronglyMeasurable (by
      let f : Bool × Bool → ℝ := fun p ↦ if p.1 then 1 else -1
      change Measurable[ℱ (r + 1)] (fun ω ↦
        witnessUserMean i ⟨(i.1 + r) % 3, Nat.mod_lt _ (by decide)⟩ + f (coord r ω))
      exact measurable_const.add ((measurable_of_countable f).comp (hmeas_r r))),
    fun r j ↦ Measurable.stronglyMeasurable (by
      let f : Bool × Bool → ℝ := fun p ↦ if p.2 then 1 else -1
      dsimp only [Ya, m]; cases (witnessMatching r).symm j with
      | none => exact measurable_const
      | some i => exact measurable_const.add ((measurable_of_countable f).comp (hmeas_r r))),
    fun r i j lam ↦ by
      by_cases hij : witnessMatching r i = some j
      · simpa only [m, Y, hij, ite_true, add_sub_cancel_left] using
          (hcond_sub r Prod.fst hbal1 lam).1
      · simpa only [m, hij, ite_false, mul_zero, Real.exp_zero] using integrable_const 1,
    fun r i j lam ↦ by
      by_cases hij : witnessMatching r i = some j
      · simpa only [m, Y, hij, ite_true, add_sub_cancel_left] using
          (hcond_sub r Prod.fst hbal1 lam).2
      · rw [show (fun ω : Ω ↦ Real.exp (lam * if m r ω i = some j then
            Y r i ω - witnessUserMean i j else 0)) = fun _ ↦ 1 by ext ω; simp [m, hij],
          condExp_const (ℱ.le r) (1 : ℝ)]
        exact Filter.Eventually.of_forall fun _ ↦ Real.one_le_exp (by positivity),
    fun r j i lam ↦ by
      by_cases hij : (witnessMatching r).symm j = some i
      · simpa only [m, Ya, hij, ite_true, add_sub_cancel_left] using
          (hcond_sub r Prod.snd hbal2 lam).1
      · simpa only [m, hij, ite_false, mul_zero, Real.exp_zero] using integrable_const 1,
    fun r j i lam ↦ by
      by_cases hij : (witnessMatching r).symm j = some i
      · simpa only [m, Ya, hij, ite_true, add_sub_cancel_left] using
          (hcond_sub r Prod.snd hbal2 lam).2
      · rw [show (fun ω : Ω ↦ Real.exp (lam * if (m r ω).symm j = some i then
            Ya r j ω - witnessArmMean j i else 0)) = fun _ ↦ 1 by ext ω; simp [m, hij],
          condExp_const (ℱ.le r) (1 : ℝ)]
        exact Filter.Eventually.of_forall fun _ ↦ Real.one_le_exp (by positivity)⟩

end BaselAndWitness

end Papers.arxiv_2506_15926
