/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Conrad J. Burden, Robert C. Griffiths, "The
   Feller diffusion conditioned on a single ancestral founder", arXiv:2504.19428,
   https://arxiv.org/abs/2504.19428, DOI: https://doi.org/10.1016/j.tpb.2025.09.001. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19428.SingleFounder

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Single-Founder Feller Diffusion Without Conditioning on Final Population Size

Formalizes the ancestor count and marginal/joint coalescent time distributions obtained by
integrating out the terminal population size $X(t)$ against the single-founder exponential final
population law `singleFounderFinalMeasure` in Burden and Griffiths, *The Feller diffusion
conditioned on a single ancestral founder* (`arXiv:2504.19428`), proved under standard Lean axioms
in `Papers.«arxiv-2504.19428»`.

## Main declarations

* Unconditioned ancestor distribution:
  `Papers.«arxiv-2504.19428».singleFounderUncondAncestorProb`,
  `Papers.«arxiv-2504.19428».theorem_withoutConditioningX_ancestors`,
  `Papers.«arxiv-2504.19428».theorem_withoutConditioningX_ancestors_measure`,
  `Papers.«arxiv-2504.19428».hasSum_singleFounderUncondAncestorProb`.
* Unconditioned marginal and joint coalescent densities:
  `Papers.«arxiv-2504.19428».singleFounderUncondCoalescentDensity`,
  `Papers.«arxiv-2504.19428».singleFounderUncondJointCoalescentDensity`,
  `Papers.«arxiv-2504.19428».theorem_withoutConditioningX_marginal`,
  `Papers.«arxiv-2504.19428».theorem_withoutConditioningX_marginal_measure`,
  `Papers.«arxiv-2504.19428».theorem_withoutConditioningX_joint`,
  `Papers.«arxiv-2504.19428».theorem_withoutConditioningX_joint_measure`,
  `Papers.«arxiv-2504.19428».integral_singleFounderUncondCoalescentDensity`,
  `Papers.«arxiv-2504.19428».uncondCoalescent_formula_neg_of_gt_counterexample`.

## Source correspondence

* Section 3.2 (`\label{theorem:withoutConditioningX}`):
  `singleFounderUncondAncestorProb`, `singleFounderUncondCoalescentDensity`,
  `singleFounderUncondJointCoalescentDensity`, `theorem_withoutConditioningX_ancestors`,
  `theorem_withoutConditioningX_ancestors_measure`, `theorem_withoutConditioningX_marginal`,
  `theorem_withoutConditioningX_marginal_measure`, `theorem_withoutConditioningX_joint`,
  `theorem_withoutConditioningX_joint_measure`, `hasSum_singleFounderUncondAncestorProb`,
  `integral_singleFounderUncondCoalescentDensity`.

## Formalization notes

* In `\label{theorem:withoutConditioningX}` (lines 446–453 of
  `paper_SingleFounder_v56_arxiv.tex`), the printed support conditions for the marginal and joint
  coalescent densities write $s > 0$ and $s_2 > \cdots > s_k > 0$, omitting the upper bound
  $s < t$ (respectively $s_2 < t$) of $(0, t)$; for $s > t$ and $k = 3$, the algebraic formula
  takes strictly negative values (`uncondCoalescent_formula_neg_of_gt_counterexample`), and its
  integral over $(0, t)$ already equals $1$ (`integral_singleFounderUncondCoalescentDensity`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Nat NNReal

namespace Papers.arxiv_2504_19428

/-! ### Ancestor and Coalescent Distributions Without Conditioning on $X(t)$ -/

/-- Unconditioned ancestor probability $\mathbb{P}(A_\infty(s) = k \mid T_1 = t, X(t) > 0)$:
a geometric distribution on $k \ge 1$ with success parameter $\beta(s; \alpha) / \beta(t; \alpha)$.
-/
def singleFounderUncondAncestorProb (α t s : ℝ) (k : ℕ) : ℝ :=
  if 1 ≤ k then
    (fellerBeta α s / fellerBeta α t) * (1 - fellerBeta α s / fellerBeta α t) ^ (k - 1)
  else 0

/-- Definitional unfolding of `singleFounderUncondAncestorProb`. -/
theorem singleFounderUncondAncestorProb_def (α t s : ℝ) (k : ℕ) :
    singleFounderUncondAncestorProb α t s k =
      if 1 ≤ k then
        (fellerBeta α s / fellerBeta α t) * (1 - fellerBeta α s / fellerBeta α t) ^ (k - 1)
      else 0 := (rfl)

@[simp, grind =]
theorem singleFounderUncondAncestorProb_of_pos (α t s : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    singleFounderUncondAncestorProb α t s k =
      (fellerBeta α s / fellerBeta α t) * (1 - fellerBeta α s / fellerBeta α t) ^ (k - 1) := by
  simp [singleFounderUncondAncestorProb_def, hk]

@[simp, grind =]
theorem singleFounderUncondAncestorProb_zero (α t s : ℝ) :
    singleFounderUncondAncestorProb α t s 0 = 0 := by simp [singleFounderUncondAncestorProb_def]

/-- Nonnegativity of `singleFounderUncondAncestorProb` for $0 < s \le t$. -/
theorem singleFounderUncondAncestorProb_nonneg (α : ℝ) {t s : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (k : ℕ) : 0 ≤ singleFounderUncondAncestorProb α t s k := by
  rw [singleFounderUncondAncestorProb_def]; split_ifs
  · have hle : fellerBeta α s / fellerBeta α t ≤ 1 := by
      rcases hst.eq_or_lt with rfl | hlt
      · rw [div_self (fellerBeta_ne_zero α hs)]
      · exact (fellerBeta_div_fellerBeta_lt_one α hs hlt).le
    exact mul_nonneg (div_pos (fellerBeta_pos α hs) (fellerBeta_pos α (lt_of_lt_of_le hs hst))).le
      (pow_nonneg (sub_nonneg.mpr hle) _)
  · exact le_rfl

/-- Unconditioned marginal Lebesgue density of $T_k$ ($k \ge 2$) given $T_1 = t$ and $X(t) > 0$,
supported on $s \in (0, t)$. -/
def singleFounderUncondCoalescentDensity (α t : ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  if 2 ≤ k ∧ 0 < s ∧ s < t then
    (1 / 2) * ((k - 1 : ℕ) : ℝ) * (fellerMu α s * fellerBeta α s / fellerBeta α t) *
      (1 - fellerBeta α s / fellerBeta α t) ^ (k - 2)
  else 0

/-- Definitional unfolding of `singleFounderUncondCoalescentDensity`. -/
theorem singleFounderUncondCoalescentDensity_def (α t : ℝ) (k : ℕ) (s : ℝ) :
    singleFounderUncondCoalescentDensity α t k s =
      if 2 ≤ k ∧ 0 < s ∧ s < t then
        (1 / 2) * ((k - 1 : ℕ) : ℝ) * (fellerMu α s * fellerBeta α s / fellerBeta α t) *
          (1 - fellerBeta α s / fellerBeta α t) ^ (k - 2)
      else 0 := (rfl)

@[simp, grind =]
theorem singleFounderUncondCoalescentDensity_of_mem (α t : ℝ) {k : ℕ} (hk : 2 ≤ k) {s : ℝ}
    (hs0 : 0 < s) (hst : s < t) :
    singleFounderUncondCoalescentDensity α t k s =
      (1 / 2) * ((k - 1 : ℕ) : ℝ) * (fellerMu α s * fellerBeta α s / fellerBeta α t) *
        (1 - fellerBeta α s / fellerBeta α t) ^ (k - 2) := by
  simp [singleFounderUncondCoalescentDensity_def, hk, hs0, hst]

/-- Nonnegativity of `singleFounderUncondCoalescentDensity` for all $\alpha, t, k, s$. -/
theorem singleFounderUncondCoalescentDensity_nonneg (α t : ℝ) (k : ℕ) (s : ℝ) :
    0 ≤ singleFounderUncondCoalescentDensity α t k s := by
  rw [singleFounderUncondCoalescentDensity_def]; split_ifs with h
  · have hμ := fellerMu_pos α h.2.1; have hβs := fellerBeta_pos α h.2.1
    have hβt := fellerBeta_pos α (lt_trans h.2.1 h.2.2)
    have hsub : 0 ≤ 1 - fellerBeta α s / fellerBeta α t := by
      linarith [fellerBeta_div_fellerBeta_lt_one α h.2.1 h.2.2]
    positivity
  · exact le_rfl

/-- Unconditioned joint Lebesgue density of $(T_2, \ldots, T_k)$ ($k \ge 2$) given $T_1 = t$ and
$X(t) > 0$, supported on `orderedAntiInterval t (k - 1)`. -/
def singleFounderUncondJointCoalescentDensity (α t : ℝ) (k : ℕ) (hk : 2 ≤ k)
    (s : Fin (k - 1) → ℝ) : ℝ :=
  (orderedAntiInterval t (k - 1)).indicator
    (fun v ↦ (((k - 1)! : ℝ) * fellerBeta α (v ⟨k - 2, by omega⟩) ^ k / fellerBeta α t) *
      ∏ j : Fin (k - 1), fellerMu α (v j) / (2 * fellerBeta α (v j))) s

/-- Definitional unfolding of `singleFounderUncondJointCoalescentDensity`. -/
theorem singleFounderUncondJointCoalescentDensity_def (α t : ℝ) (k : ℕ) (hk : 2 ≤ k)
    (s : Fin (k - 1) → ℝ) :
    singleFounderUncondJointCoalescentDensity α t k hk s =
      (orderedAntiInterval t (k - 1)).indicator
        (fun v ↦ (((k - 1)! : ℝ) * fellerBeta α (v ⟨k - 2, by omega⟩) ^ k / fellerBeta α t) *
          ∏ j : Fin (k - 1), fellerMu α (v j) / (2 * fellerBeta α (v j))) s := (rfl)

@[simp, grind =]
theorem singleFounderUncondJointCoalescentDensity_of_mem (α t : ℝ) {k : ℕ} (hk : 2 ≤ k)
    {s : Fin (k - 1) → ℝ} (hs : s ∈ orderedAntiInterval t (k - 1)) :
    singleFounderUncondJointCoalescentDensity α t k hk s =
      (((k - 1)! : ℝ) * fellerBeta α (s ⟨k - 2, by omega⟩) ^ k / fellerBeta α t) *
        ∏ j : Fin (k - 1), fellerMu α (s j) / (2 * fellerBeta α (s j)) := by
  rw [singleFounderUncondJointCoalescentDensity_def, Set.indicator_of_mem hs]

/-- `singleFounderUncondJointCoalescentDensity` vanishes outside `orderedAntiInterval t (k - 1)`. -/
theorem singleFounderUncondJointCoalescentDensity_of_notMem (α t : ℝ) {k : ℕ} (hk : 2 ≤ k)
    {s : Fin (k - 1) → ℝ} (hs : s ∉ orderedAntiInterval t (k - 1)) :
    singleFounderUncondJointCoalescentDensity α t k hk s = 0 := by
  rw [singleFounderUncondJointCoalescentDensity_def, Set.indicator_of_notMem hs]

/-- Nonnegativity of `singleFounderUncondJointCoalescentDensity`. -/
theorem singleFounderUncondJointCoalescentDensity_nonneg (α t : ℝ) {k : ℕ} (hk : 2 ≤ k)
    (s : Fin (k - 1) → ℝ) : 0 ≤ singleFounderUncondJointCoalescentDensity α t k hk s := by
  by_cases hs : s ∈ orderedAntiInterval t (k - 1)
  · rw [singleFounderUncondJointCoalescentDensity_of_mem α t hk hs]
    have hmem := (mem_orderedAntiInterval_iff.mp hs).1
    have hlast := hmem ⟨k - 2, by omega⟩
    have hβlast := fellerBeta_pos α hlast.1
    have hβt := fellerBeta_pos α (lt_trans hlast.1 hlast.2)
    refine mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ ↦ ?_)
    have hμj := fellerMu_pos α (hmem j).1; have hβj := fellerBeta_pos α (hmem j).1; positivity
  · rw [singleFounderUncondJointCoalescentDensity_of_notMem α t hk hs]

private lemma mul_rate_abs_eq (α : ℝ) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    x * fellerMu |α| s / (2 * fellerBeta |α| s) = x * (fellerMu α s / (2 * fellerBeta α s)) := by
  have hmb := (fellerMu_div_fellerBeta_abs α hs).symm
  calc
    x * fellerMu |α| s / (2 * fellerBeta |α| s)
      = x * ((1 / 2) * (fellerMu |α| s / fellerBeta |α| s)) := by ring
    _ = x * ((1 / 2) * (fellerMu α s / fellerBeta α s)) := by rw [hmb]
    _ = x * (fellerMu α s / (2 * fellerBeta α s)) := by ring

private lemma exp_neg_eta_mul_exp_final (α : ℝ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : ℝ) :
    Real.exp (-(x * singleFounderEta α s t)) * Real.exp (-x / fellerBeta α t) =
      Real.exp (-((fellerBeta α s)⁻¹ * x)) := by
  rw [← Real.exp_add, singleFounderEta_eq_alpha α hs ht]; congr 1; ring

/-- Mixing the conditioned ancestor probability `singleFounderAncestorProb` over $X(t)$ with
density `singleFounderFinalDensity` yields `singleFounderUncondAncestorProb` for $0 < s < t$ and
$k \ge 1$. -/
theorem theorem_withoutConditioningX_ancestors (α : ℝ) {s t : ℝ} (hs : 0 < s) (hst : s < t)
    {k : ℕ} (hk : 1 ≤ k) :
    ∫ x in Set.Ioi (0 : ℝ),
        singleFounderAncestorProb α t x s k * singleFounderFinalDensity α t x =
      singleFounderUncondAncestorProb α t s k := by
  have ht : 0 < t := lt_trans hs hst
  have hβs := fellerBeta_pos α hs; have hβt := fellerBeta_pos α ht
  have hcongr : Set.EqOn
      (fun x ↦ singleFounderAncestorProb α t x s k * singleFounderFinalDensity α t x)
      (fun x ↦ (singleFounderEta α s t ^ (k - 1) / (((k - 1)! : ℝ) * fellerBeta α t)) *
        (x ^ (k - 1) * Real.exp (-((fellerBeta α s)⁻¹ * x)))) (Set.Ioi 0) := by
    intro x hx; dsimp only
    rw [singleFounderAncestorProb_of_pos α t x s hk,
      singleFounderFinalDensity_of_pos α t (Set.mem_Ioi.mp hx), ← exp_neg_eta_mul_exp_final α hs ht,
      mul_pow]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_pow_mul_exp_neg_Ioi (k - 1) (inv_pos.mpr hβs), Nat.sub_add_cancel hk,
    singleFounderUncondAncestorProb_of_pos α t s hk, singleFounderEta_eq_alpha α hs ht,
    inv_pow, div_inv_eq_mul]
  have hfac : ((k - 1)! : ℝ) ≠ 0 := by positivity
  have hpow : fellerBeta α s ^ k = fellerBeta α s * fellerBeta α s ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ, mul_comm]
  rw [hpow, show 1 - fellerBeta α s / fellerBeta α t =
      ((fellerBeta α s)⁻¹ - (fellerBeta α t)⁻¹) * fellerBeta α s by
        field_simp [hβs.ne', hβt.ne'], mul_pow]
  field_simp [hfac, hβt.ne']

/-- Measure-integral form of `theorem_withoutConditioningX_ancestors` against
`singleFounderFinalMeasure α t`. -/
theorem theorem_withoutConditioningX_ancestors_measure (α : ℝ) {s t : ℝ} (hs : 0 < s)
    (hst : s < t) {k : ℕ} (hk : 1 ≤ k) :
    ∫ x, singleFounderAncestorProb α t x s k ∂singleFounderFinalMeasure α t =
      singleFounderUncondAncestorProb α t s k := by
  rw [integral_singleFounderFinalMeasure α (lt_trans hs hst)]
  exact theorem_withoutConditioningX_ancestors α hs hst hk

/-- Mixing the conditioned marginal coalescent density `singleFounderCoalescentDensity` over $X(t)$
with density `singleFounderFinalDensity` yields `singleFounderUncondCoalescentDensity` for
$0 < s < t$ and $k \ge 2$. -/
theorem theorem_withoutConditioningX_marginal (α : ℝ) {s t : ℝ} (hs : 0 < s) (hst : s < t)
    {k : ℕ} (hk : 2 ≤ k) :
    ∫ x in Set.Ioi (0 : ℝ),
        singleFounderCoalescentDensity α t x k s * singleFounderFinalDensity α t x =
      singleFounderUncondCoalescentDensity α t k s := by
  have ht : 0 < t := lt_trans hs hst
  have hβs := fellerBeta_pos α hs; have hβt := fellerBeta_pos α ht
  have hcongr : Set.EqOn
      (fun x ↦ singleFounderCoalescentDensity α t x k s * singleFounderFinalDensity α t x)
      (fun x ↦ (singleFounderEta α s t ^ (k - 2) / ((k - 2)! : ℝ) *
          (fellerMu α s / (2 * fellerBeta α s)) * (fellerBeta α t)⁻¹) *
        (x ^ (k - 1) * Real.exp (-((fellerBeta α s)⁻¹ * x)))) (Set.Ioi 0) := by
    intro x hx; dsimp only
    rw [singleFounderCoalescentDensity_of_mem α t x hk hs hst,
      singleFounderFinalDensity_of_pos α t (Set.mem_Ioi.mp hx), mul_rate_abs_eq α hs x,
      ← exp_neg_eta_mul_exp_final α hs ht,
      show x ^ (k - 1) = x ^ (k - 2) * x by rw [← pow_succ]; congr 1; omega, mul_pow]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_pow_mul_exp_neg_Ioi (k - 1) (inv_pos.mpr hβs), show k - 1 + 1 = k by omega,
    singleFounderUncondCoalescentDensity_of_mem α t hk hs hst, singleFounderEta_eq_alpha α hs ht,
    inv_pow, div_inv_eq_mul]
  have hfac_rel : ((k - 1)! : ℝ) = ((k - 1 : ℕ) : ℝ) * ((k - 2)! : ℝ) := by
    have hk1 : k - 1 = (k - 2) + 1 := by omega
    exact_mod_cast (show (k - 1)! = (k - 1) * (k - 2)! by
      conv_lhs => rw [hk1, Nat.factorial_succ, ← hk1])
  have hfac2 : ((k - 2)! : ℝ) ≠ 0 := by positivity
  rw [hfac_rel, show fellerBeta α s ^ k = fellerBeta α s ^ 2 * fellerBeta α s ^ (k - 2) by
      rw [← pow_add]; congr 1; omega,
    show 1 - fellerBeta α s / fellerBeta α t =
      ((fellerBeta α s)⁻¹ - (fellerBeta α t)⁻¹) * fellerBeta α s by
        field_simp [hβs.ne', hβt.ne'], mul_pow]
  field_simp [hfac2, hβs.ne', hβt.ne']

/-- Measure-integral form of `theorem_withoutConditioningX_marginal` against
`singleFounderFinalMeasure α t`. -/
theorem theorem_withoutConditioningX_marginal_measure (α : ℝ) {s t : ℝ} (hs : 0 < s)
    (hst : s < t) {k : ℕ} (hk : 2 ≤ k) :
    ∫ x, singleFounderCoalescentDensity α t x k s ∂singleFounderFinalMeasure α t =
      singleFounderUncondCoalescentDensity α t k s := by
  rw [integral_singleFounderFinalMeasure α (lt_trans hs hst)]
  exact theorem_withoutConditioningX_marginal α hs hst hk

/-- Mixing the conditioned joint coalescent density `singleFounderJointCoalescentDensity` over
$X(t)$ with density `singleFounderFinalDensity` yields
`singleFounderUncondJointCoalescentDensity` on `orderedAntiInterval t (k - 1)` for $k \ge 2$. -/
theorem theorem_withoutConditioningX_joint (α : ℝ) {t : ℝ} {k : ℕ} (hk : 2 ≤ k)
    {s : Fin (k - 1) → ℝ} (hs : s ∈ orderedAntiInterval t (k - 1)) :
    ∫ x in Set.Ioi (0 : ℝ),
        singleFounderJointCoalescentDensity α t x k hk s * singleFounderFinalDensity α t x =
      singleFounderUncondJointCoalescentDensity α t k hk s := by
  have hmem := (mem_orderedAntiInterval_iff.mp hs).1
  let last : Fin (k - 1) := ⟨k - 2, by omega⟩
  have hlast : 0 < s last ∧ s last < t := hmem last
  have hcongr : Set.EqOn
      (fun x ↦ singleFounderJointCoalescentDensity α t x k hk s * singleFounderFinalDensity α t x)
      (fun x ↦ ((fellerBeta α t)⁻¹ *
          ∏ j : Fin (k - 1), fellerMu α (s j) / (2 * fellerBeta α (s j))) *
        (x ^ (k - 1) * Real.exp (-((fellerBeta α (s last))⁻¹ * x)))) (Set.Ioi 0) := by
    intro x hx; dsimp only
    rw [singleFounderJointCoalescentDensity_of_mem α t x hk hs,
      singleFounderFinalDensity_of_pos α t (Set.mem_Ioi.mp hx),
      ← exp_neg_eta_mul_exp_final α hlast.1 (lt_trans hlast.1 hlast.2)]
    simp_rw [fun j : Fin (k - 1) ↦ mul_rate_abs_eq α (hmem j).1 x]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_pow_mul_exp_neg_Ioi (k - 1) (inv_pos.mpr (fellerBeta_pos α hlast.1)),
    show k - 1 + 1 = k by omega,
    singleFounderUncondJointCoalescentDensity_of_mem α t hk hs, inv_pow, div_inv_eq_mul]
  change (fellerBeta α t)⁻¹ *
      (∏ j : Fin (k - 1), fellerMu α (s j) / (2 * fellerBeta α (s j))) *
      (((k - 1)! : ℝ) * fellerBeta α (s last) ^ k) =
    (((k - 1)! : ℝ) * fellerBeta α (s last) ^ k / fellerBeta α t) *
      ∏ j : Fin (k - 1), fellerMu α (s j) / (2 * fellerBeta α (s j))
  ring

/-- Measure-integral form of `theorem_withoutConditioningX_joint` against
`singleFounderFinalMeasure α t`. -/
theorem theorem_withoutConditioningX_joint_measure (α : ℝ) {t : ℝ} {k : ℕ} (hk : 2 ≤ k)
    {s : Fin (k - 1) → ℝ} (hs : s ∈ orderedAntiInterval t (k - 1)) :
    ∫ x, singleFounderJointCoalescentDensity α t x k hk s ∂singleFounderFinalMeasure α t =
      singleFounderUncondJointCoalescentDensity α t k hk s := by
  have hmem := (mem_orderedAntiInterval_iff.mp hs).1 ⟨k - 2, by omega⟩
  rw [integral_singleFounderFinalMeasure α (lt_trans hmem.1 hmem.2)]
  exact theorem_withoutConditioningX_joint α hk hs

/-- Normalization of `singleFounderUncondAncestorProb`: for $0 < s \le t$,
$\sum_{k = 0}^\infty \mathbb{P}(A_\infty(s) = k \mid T_1 = t, X(t) > 0) = 1$. -/
theorem hasSum_singleFounderUncondAncestorProb (α : ℝ) {t s : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    HasSum (singleFounderUncondAncestorProb α t s) 1 := by
  have hr_pos : 0 < fellerBeta α s / fellerBeta α t :=
    div_pos (fellerBeta_pos α hs) (fellerBeta_pos α (lt_of_lt_of_le hs hst))
  have hr_le : fellerBeta α s / fellerBeta α t ≤ 1 := by
    rcases hst.eq_or_lt with rfl | hlt
    · rw [div_self (fellerBeta_ne_zero α hs)]
    · exact (fellerBeta_div_fellerBeta_lt_one α hs hlt).le
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, singleFounderUncondAncestorProb_zero, sub_zero]
  have hgeom := (hasSum_geometric_of_lt_one (sub_nonneg.mpr hr_le) (by linarith)).mul_left
    (fellerBeta α s / fellerBeta α t)
  rw [sub_sub_cancel, mul_inv_cancel₀ hr_pos.ne'] at hgeom
  refine hgeom.congr_fun fun j ↦ ?_
  rw [singleFounderUncondAncestorProb_of_pos α t s (Nat.succ_le_succ (Nat.zero_le j)),
    Nat.succ_sub_one]

/-- Normalization of `singleFounderUncondCoalescentDensity`: for $t > 0$ and $k \ge 2$,
$\int_0^t f_{T_k \mid T_1 = t, X(t) > 0}(s)\,ds = 1$. -/
theorem integral_singleFounderUncondCoalescentDensity (α : ℝ) {t : ℝ} (ht : 0 < t) {k : ℕ}
    (hk : 2 ≤ k) :
    ∫ s in Set.Ioo (0 : ℝ) t, singleFounderUncondCoalescentDensity α t k s = 1 := by
  have hβt := fellerBeta_pos α ht
  let F : ℝ → ℝ := fun s ↦ -(1 - fellerBeta α s / fellerBeta α t) ^ (k - 1)
  let g : ℝ → ℝ := fun s ↦
    (1 / 2) * ((k - 1 : ℕ) : ℝ) * (Real.exp (α * s) / fellerBeta α t) *
      (1 - fellerBeta α s / fellerBeta α t) ^ (k - 2)
  have hderiv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt F (g s) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun u ↦ 1 - fellerBeta α u / fellerBeta α t)
        (-(Real.exp (α * s) / 2 / fellerBeta α t)) s := by
      simpa using ((hasDerivAt_fellerBeta α s).div_const (fellerBeta α t)).const_sub 1
    have h2 := (h1.pow (k - 1)).neg
    have hval : -(((k - 1 : ℕ) : ℝ) * (1 - fellerBeta α s / fellerBeta α t) ^ (k - 1 - 1) *
        (-(Real.exp (α * s) / 2 / fellerBeta α t))) = g s := by
      rw [show k - 1 - 1 = k - 2 by omega]; dsimp only [g]; ring
    rwa [hval] at h2
  have hg_cont : Continuous g := by
    have hβ_cont : Continuous (fellerBeta α) := by
      by_cases hα : α = 0
      · subst hα
        rw [show fellerBeta 0 = fun s ↦ s / 2 by ext s; exact fellerBeta_zero_left s]
        exact continuous_id.div_const 2
      · rw [show fellerBeta α = fun s ↦ (Real.exp (α * s) - 1) / (2 * α) by
          ext s; exact fellerBeta_of_ne_zero hα s]
        exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
          continuous_const).div_const (2 * α)
    exact (continuous_const.mul ((Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).div_const _)).mul
        ((continuous_const.sub (hβ_cont.div_const _)).pow (k - 2))
  have hcongr : Set.EqOn (singleFounderUncondCoalescentDensity α t k) g (Set.Ioo 0 t) := by
    intro s hs
    rw [singleFounderUncondCoalescentDensity_of_mem α t hk hs.1 hs.2]
    dsimp only [g]; rw [fellerMu_mul_fellerBeta α hs.1]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le ht.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hg_cont.intervalIntegrable 0 t)]
  have hβ0 : fellerBeta α 0 = 0 := by rw [fellerBeta_def]; split_ifs <;> simp
  simp [F, hβ0, div_self hβt.ne', zero_pow (show k - 1 ≠ 0 by omega)]

/-- Concrete witness showing that the algebraic coalescent density formula
$\frac{1}{2}(k - 1)\frac{\mu(s; \alpha)\beta(s; \alpha)}{\beta(t; \alpha)}
\left(1 - \frac{\beta(s; \alpha)}{\beta(t; \alpha)}\right)^{k - 2}$ takes strictly negative values
above the upper support bound $s = t$: at $\alpha = 0$, $t = 1$, $k = 3$, and $s = 2 > t$, it
evaluates to $-2 < 0$. -/
theorem uncondCoalescent_formula_neg_of_gt_counterexample :
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 2 ∧ (2 : ℕ) ≤ 3 ∧
      (1 / 2 : ℝ) * ((3 - 1 : ℕ) : ℝ) *
        (fellerMu 0 2 * fellerBeta 0 2 / fellerBeta 0 1) *
        (1 - fellerBeta 0 2 / fellerBeta 0 1) ^ (3 - 2) < 0 := by
  norm_num [fellerMu_zero_left, fellerBeta_zero_left]

end Papers.arxiv_2504_19428

end
