module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Qing Zhu, Xian Yu, and Yu-Li Huang, "Distributionally Robust Optimization for Chemotherapy
Scheduling under Asymmetric and Multi-Modal Uncertainty", arXiv:2510.10953 (2025),
https://arxiv.org/abs/2510.10953. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2510.10953/README.md. -/

public import Papers.arxiv_2510_10953.Formulation

import PaperLib.Optimization.LinearProgramming.StrongDuality

/-!
# Misspecified Moment Ambiguity Set and Repaired LP Duality (`arXiv:2510.10953`)

Misspecified moment ambiguity formulation ($\mathrm{MMA}\text{-}\mathrm{DRO}^{\mathrm{mis}}$)
from Appendix C, including verbatim counterexamples showing ambiguity-set emptiness for negative
normalized semivariance (`s < 0, \delta > 0`) and weak-duality failure of the unadjusted dual
objective, together with a repaired LP formulation satisfying strong duality (`arXiv:2510.10953`).

## Main declarations

- **Verbatim formulation & counterexamples**: `misModeProbSet`, `misInnerPrimalCost`,
  `IsEq20DualFeasible`, `eq20DualObj`, `misModeProbSet_eq_empty_of_neg_s`,
  `misModeProbSet_empty_of_neg_s_mayo`, `eq20_weak_duality_counterexample`.
- **Repaired formulation & strong LP duality**: `misModeProbSetRepaired`,
  `misInnerPrimalCostRepaired`, `misInnerDualObjRepaired`, `sum_le_misInnerDualObjRepaired`,
  `misInnerPrimalCostRepaired_le_dualObj`, `exists_misRepairedDual_eq_primalCost`,
  `misInnerPrimalCostRepaired_eq_sInf_dualObj`, `mayoClinic_type7_misRepaired_nonempty`.

## Source correspondence

Corresponds to `main.tex`:
- Appendix C (`\label{app:mmadro_mis}`, lines 4534–4563):
  $\mathrm{MMA}\text{-}\mathrm{DRO}^{\mathrm{mis}}$.

## Formalization notes

In Appendix C (lines 4534–4563), writing `s_l (1 - \delta) <= ... <= s_l (1 + \delta)` fails
whenever `s_l < 0` and `\delta > 0` (e.g. Mayo Clinic type 7 with `s = -0.25`, yielding an empty
ambiguity set), and the unadjusted dual objective uses `(1 - \delta)` in both upper and lower
terms, violating weak duality (`eq20_weak_duality_counterexample`). Ordering the endpoints via
`min (s * (1 - \delta)) (s * (1 + \delta))` and `max (s * (1 - \delta)) (s * (1 + \delta))` and
separating `(1 + \delta)` / `(1 - \delta)` multipliers restores nonemptiness and strong LP duality.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal BigOperators Matrix

namespace Papers.arxiv_2510_10953

/-! ### 4. Misspecified Moment Ambiguity Set and Repaired LP Duality -/
section MisspecifiedDRO
/-- Verbatim perturbed finite-support mode ambiguity set for
$\mathrm{MMA}\text{-}\mathrm{DRO}^{\mathrm{mis}}$. -/
def misModeProbSet {K : ℕ} (ξ : Fin K → ℝ) (m σ s δ : ℝ) : Set (Fin K → ℝ) := {π |
  (∀ k, 0 ≤ π k) ∧ ∑ k, π k = 1 ∧ ∑ k, π k * ξ k ≤ m * (1 + δ) ∧ m * (1 - δ) ≤ ∑ k, π k * ξ k ∧
  ∑ k, π k * (ξ k - m) ^ 2 ≤ σ ^ 2 * (1 + δ) ∧ σ ^ 2 * (1 - δ) ≤ ∑ k, π k * (ξ k - m) ^ 2 ∧
  1 / σ ^ 2 * (∑ k, π k * max (ξ k - m) 0 ^ 2 - ∑ k, π k * max (m - ξ k) 0 ^ 2) ≤ s * (1 + δ) ∧
  s * (1 - δ) ≤ 1 / σ ^ 2 * (∑ k, π k * max (ξ k - m) 0 ^ 2 - ∑ k, π k * max (m - ξ k) 0 ^ 2)}
lemma misModeProbSet_def {K : ℕ} (ξ : Fin K → ℝ) (m σ s δ : ℝ) : misModeProbSet ξ m σ s δ = {π |
  (∀ k, 0 ≤ π k) ∧ ∑ k, π k = 1 ∧ ∑ k, π k * ξ k ≤ m * (1 + δ) ∧ m * (1 - δ) ≤ ∑ k, π k * ξ k ∧
  ∑ k, π k * (ξ k - m) ^ 2 ≤ σ ^ 2 * (1 + δ) ∧ σ ^ 2 * (1 - δ) ≤ ∑ k, π k * (ξ k - m) ^ 2 ∧
  1 / σ ^ 2 * (∑ k, π k * max (ξ k - m) 0 ^ 2 - ∑ k, π k * max (m - ξ k) 0 ^ 2) ≤ s * (1 + δ) ∧
  s * (1 - δ) ≤ 1 / σ ^ 2 * (∑ k, π k * max (ξ k - m) 0 ^ 2 - ∑ k, π k * max (m - ξ k) 0 ^ 2)}
  := rfl
@[simp, grind =] lemma mem_misModeProbSet_iff {K : ℕ} {ξ : Fin K → ℝ} {m σ s δ : ℝ}
    {π : Fin K → ℝ} : π ∈ misModeProbSet ξ m σ s δ ↔ (∀ k, 0 ≤ π k) ∧ ∑ k, π k = 1 ∧
  ∑ k, π k * ξ k ≤ m * (1 + δ) ∧ m * (1 - δ) ≤ ∑ k, π k * ξ k ∧ ∑ k, π k * (ξ k - m) ^ 2 ≤
  σ ^ 2 * (1 + δ) ∧ σ ^ 2 * (1 - δ) ≤ ∑ k, π k * (ξ k - m) ^ 2 ∧ 1 / σ ^ 2 * (∑ k, π k *
  max (ξ k - m) 0 ^ 2 - ∑ k, π k * max (m - ξ k) 0 ^ 2) ≤ s * (1 + δ) ∧ s * (1 - δ) ≤ 1 / σ ^ 2
  * (∑ k, π k * max (ξ k - m) 0 ^ 2 - ∑ k, π k * max (m - ξ k) 0 ^ 2) := .rfl

/-- Primal worst-case expected newsvendor cost over `misModeProbSet ξ m σ s δ`. -/
noncomputable def misInnerPrimalCost {K : ℕ} (ξ : Fin K → ℝ) (m σ s δ b q t : ℝ) : ℝ :=
  sSup ((fun π ↦ ∑ k, π k * newsvendorCost b q t (ξ k)) '' misModeProbSet ξ m σ s δ)
lemma misInnerPrimalCost_def {K : ℕ} (ξ : Fin K → ℝ) (m σ s δ b q t : ℝ) :
    misInnerPrimalCost ξ m σ s δ b q t = sSup ((fun π ↦ ∑ k, π k * newsvendorCost b q t (ξ k)) ''
      misModeProbSet ξ m σ s δ) := rfl
@[simp, grind =] lemma misInnerPrimalCost_apply {K : ℕ} (ξ : Fin K → ℝ) (m σ s δ b q t : ℝ) :
    misInnerPrimalCost ξ m σ s δ b q t = sSup ((fun π ↦ ∑ k, π k * newsvendorCost b q t (ξ k)) ''
      misModeProbSet ξ m σ s δ) := rfl

/-- Verbatim misspecified dual feasibility predicate over support grid `ξ : Fin K → ℝ`. -/
def IsEq20DualFeasible {K : ℕ} (ξ : Fin K → ℝ) (m σ b q t γ ν₁ ν₂ κ₁ κ₂ ζ₁ ζ₂ : ℝ) : Prop :=
  0 ≤ ν₁ ∧ 0 ≤ ν₂ ∧ 0 ≤ κ₁ ∧ 0 ≤ κ₂ ∧ 0 ≤ ζ₁ ∧ 0 ≤ ζ₂ ∧ ∀ k : Fin K,
    newsvendorCost b q t (ξ k) ≤ γ + (ν₁ - ν₂) * ξ k + (κ₁ - κ₂) * (ξ k - m) ^ 2 +
      1 / σ ^ 2 * (ζ₁ - ζ₂) * (max (ξ k - m) 0 ^ 2 - max (m - ξ k) 0 ^ 2)
lemma isEq20DualFeasible_def {K : ℕ} (ξ : Fin K → ℝ) (m σ b q t γ ν₁ ν₂ κ₁ κ₂ ζ₁ ζ₂ : ℝ) :
    IsEq20DualFeasible ξ m σ b q t γ ν₁ ν₂ κ₁ κ₂ ζ₁ ζ₂ = (0 ≤ ν₁ ∧ 0 ≤ ν₂ ∧ 0 ≤ κ₁ ∧ 0 ≤ κ₂ ∧
      0 ≤ ζ₁ ∧ 0 ≤ ζ₂ ∧ ∀ k : Fin K, newsvendorCost b q t (ξ k) ≤ γ + (ν₁ - ν₂) * ξ k +
      (κ₁ - κ₂) * (ξ k - m) ^ 2 + 1 / σ ^ 2 * (ζ₁ - ζ₂) *
      (max (ξ k - m) 0 ^ 2 - max (m - ξ k) 0 ^ 2)) := rfl
@[simp, grind =] lemma isEq20DualFeasible_iff {K : ℕ} {ξ : Fin K → ℝ}
    {m σ b q t γ ν₁ ν₂ κ₁ κ₂ ζ₁ ζ₂ : ℝ} : IsEq20DualFeasible ξ m σ b q t γ ν₁ ν₂ κ₁ κ₂ ζ₁ ζ₂ ↔
      0 ≤ ν₁ ∧ 0 ≤ ν₂ ∧ 0 ≤ κ₁ ∧ 0 ≤ κ₂ ∧ 0 ≤ ζ₁ ∧ 0 ≤ ζ₂ ∧ ∀ k : Fin K,
        newsvendorCost b q t (ξ k) ≤ γ + (ν₁ - ν₂) * ξ k + (κ₁ - κ₂) * (ξ k - m) ^ 2 +
        1 / σ ^ 2 * (ζ₁ - ζ₂) * (max (ξ k - m) 0 ^ 2 - max (m - ξ k) 0 ^ 2) := .rfl

/-- Verbatim misspecified dual objective expression as written in the appendix reformulation. -/
def eq20DualObj (m σ s δ γ ν₁ ν₂ κ₁ κ₂ ζ₁ ζ₂ : ℝ) : ℝ :=
  γ + ((1 - δ) * ν₁ - (1 - δ) * ν₂) * m + ((1 - δ) * κ₁ - (1 - δ) * κ₂) * σ ^ 2 +
    ((1 - δ) * ζ₁ - (1 - δ) * ζ₂) * s * σ ^ 2
lemma eq20DualObj_def (m σ s δ γ ν₁ ν₂ κ₁ κ₂ ζ₁ ζ₂ : ℝ) : eq20DualObj m σ s δ γ ν₁ ν₂ κ₁ κ₂
    ζ₁ ζ₂ = γ + ((1 - δ) * ν₁ - (1 - δ) * ν₂) * m + ((1 - δ) * κ₁ - (1 - δ) * κ₂) * σ ^ 2 +
    ((1 - δ) * ζ₁ - (1 - δ) * ζ₂) * s * σ ^ 2 := rfl
@[simp, grind =] lemma eq20DualObj_apply (m σ s δ γ ν₁ ν₂ κ₁ κ₂ ζ₁ ζ₂ : ℝ) : eq20DualObj m σ s δ
    γ ν₁ ν₂ κ₁ κ₂ ζ₁ ζ₂ = γ + ((1 - δ) * ν₁ - (1 - δ) * ν₂) * m +
    ((1 - δ) * κ₁ - (1 - δ) * κ₂) * σ ^ 2 + ((1 - δ) * ζ₁ - (1 - δ) * ζ₂) * s * σ ^ 2 := rfl

/-- Any negative semivariance `s < 0` with `0 < δ` forces `misModeProbSet = ∅`. -/
theorem misModeProbSet_eq_empty_of_neg_s {K : ℕ} (ξ : Fin K → ℝ) {m σ s δ : ℝ}
    (hs : s < 0) (hδ : 0 < δ) : misModeProbSet ξ m σ s δ = ∅ := by
  ext π; simp only [Set.mem_empty_iff_false, iff_false]
  intro hπ; rw [mem_misModeProbSet_iff] at hπ
  linarith [hπ.2.2.2.2.2.2.1, hπ.2.2.2.2.2.2.2, mul_pos (neg_pos.mpr hs) hδ]

/-- **Counterexample 1**: Mayo Clinic type 7 (`s = -0.25`) is moment-feasible, yet
`misModeProbSet` is empty for `δ = 0.2` on every finite grid. -/
theorem misModeProbSet_empty_of_neg_s_mayo {K : ℕ} (ξ : Fin K → ℝ) :
    IsAsymmetricMomentFeasible (mayoMean 6) (mayoStd 6) (mayoSemivar 6) ∧
      misModeProbSet ξ (mayoMean 6) (mayoStd 6) (mayoSemivar 6) 0.2 = ∅ :=
  ⟨mayoClinic_table1_feasible.2.2.1 6,
    misModeProbSet_eq_empty_of_neg_s ξ (by norm_num [mayoSemivar_apply]) (by norm_num)⟩

/-- **Counterexample 2**: on `(m, σ, s, δ) = (10, 2, 0.25, 0.2)` with `ξ = ![7, 10, 15]` and
`(b, q, t) = (1, 1, 10)`, `misModeProbSet` is nonempty yet `eq20DualObj = -4/5 < 1 ≤ primal`. -/
theorem eq20_weak_duality_counterexample :
    let ξ : Fin 3 → ℝ := ![7, 10, 15]
    IsAsymmetricMomentFeasible 10 2 0.25 ∧ (misModeProbSet ξ 10 2 0.25 0.2).Nonempty ∧
      ∃ γ ν₁ ν₂ κ₁ κ₂ ζ₁ ζ₂ : ℝ, IsEq20DualFeasible ξ 10 2 1 1 10 γ ν₁ ν₂ κ₁ κ₂ ζ₁ ζ₂ ∧
        eq20DualObj 10 2 0.25 0.2 γ ν₁ ν₂ κ₁ κ₂ ζ₁ ζ₂ <
          misInnerPrimalCost ξ 10 2 0.25 0.2 1 1 10 := by
  intro ξ; let π : Fin 3 → ℝ := ![1 / 6, 11 / 15, 1 / 10]
  have hπ : π ∈ misModeProbSet ξ 10 2 0.25 0.2 := by
    rw [mem_misModeProbSet_iff]
    refine ⟨fun k ↦ by fin_cases k <;> norm_num [π], by simp [π, Fin.sum_univ_three]; norm_num,
      ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (simp [ξ, π, Fin.sum_univ_three]; norm_num)
  have hbdd : BddAbove ((fun p : Fin 3 → ℝ ↦ ∑ k, p k * newsvendorCost 1 1 10 (ξ k)) ''
      misModeProbSet ξ 10 2 0.25 0.2) := ⟨∑ k : Fin 3, |newsvendorCost 1 1 10 (ξ k)|,
    fun _ ⟨p, hp, h_eq⟩ ↦ h_eq ▸ Finset.sum_le_sum fun k _ ↦ (mul_le_mul_of_nonneg_right
      ((Finset.single_le_sum (fun j _ ↦ hp.1 j) (Finset.mem_univ k)).trans_eq hp.2.1)
      (newsvendorCost_nonneg zero_le_one zero_le_one 10 (ξ k))).trans
      (by rw [one_mul]; exact le_abs_self _)⟩
  have hprimal_ge : 1 ≤ misInnerPrimalCost ξ 10 2 0.25 0.2 1 1 10 := by
    rw [misInnerPrimalCost_def]
    exact (by simp [ξ, π, Fin.sum_univ_three, newsvendorCost_apply]; norm_num :
      (1 : ℝ) = ∑ k : Fin 3, π k * newsvendorCost 1 1 10 (ξ k)).trans_le
      (le_csSup hbdd (Set.mem_image_of_mem _ hπ))
  exact ⟨by rw [isAsymmetricMomentFeasible_iff]; norm_num, ⟨π, hπ⟩, -20, 2, 0, 1, 0, 0, 0,
    (isEq20DualFeasible_iff).mpr ⟨by norm_num, le_rfl, by norm_num, le_rfl, le_rfl, le_rfl,
      fun k ↦ by fin_cases k <;> simp [ξ, newsvendorCost_apply] <;> norm_num⟩,
    by rw [eq20DualObj_apply]; linarith⟩

/-- Sharp repaired finite-support perturbed ambiguity set using `min`/`max` on the signed
normalized semivariance bounds `(s * (1 - δ), s * (1 + δ))`. -/
def misModeProbSetRepaired {K : ℕ} (ξ : Fin K → ℝ) (m σ s δ : ℝ) : Set (Fin K → ℝ) := {π |
  (∀ k, 0 ≤ π k) ∧ ∑ k, π k = 1 ∧ ∑ k, π k * ξ k ≤ m * (1 + δ) ∧ m * (1 - δ) ≤ ∑ k, π k * ξ k ∧
  ∑ k, π k * (ξ k - m) ^ 2 ≤ σ ^ 2 * (1 + δ) ∧ σ ^ 2 * (1 - δ) ≤ ∑ k, π k * (ξ k - m) ^ 2 ∧
  1 / σ ^ 2 * (∑ k, π k * max (ξ k - m) 0 ^ 2 - ∑ k, π k * max (m - ξ k) 0 ^ 2) ≤ max (s * (1 - δ))
    (s * (1 + δ)) ∧ min (s * (1 - δ)) (s * (1 + δ)) ≤ 1 / σ ^ 2 * (∑ k, π k * max (ξ k - m) 0 ^ 2 -
    ∑ k, π k * max (m - ξ k) 0 ^ 2)}
lemma misModeProbSetRepaired_def {K : ℕ} (ξ : Fin K → ℝ) (m σ s δ : ℝ) : misModeProbSetRepaired ξ m
    σ s δ = {π | (∀ k, 0 ≤ π k) ∧ ∑ k, π k = 1 ∧ ∑ k, π k * ξ k ≤ m * (1 + δ) ∧ m * (1 - δ) ≤
      ∑ k, π k * ξ k ∧ ∑ k, π k * (ξ k - m) ^ 2 ≤ σ ^ 2 * (1 + δ) ∧ σ ^ 2 * (1 - δ) ≤ ∑ k, π k *
      (ξ k - m) ^ 2 ∧ 1 / σ ^ 2 * (∑ k, π k * max (ξ k - m) 0 ^ 2 - ∑ k, π k * max (m - ξ k) 0 ^ 2)
      ≤ max (s * (1 - δ)) (s * (1 + δ)) ∧ min (s * (1 - δ)) (s * (1 + δ)) ≤ 1 / σ ^ 2 *
      (∑ k, π k * max (ξ k - m) 0 ^ 2 - ∑ k, π k * max (m - ξ k) 0 ^ 2)} := rfl
@[simp, grind =] lemma mem_misModeProbSetRepaired_iff {K : ℕ} {ξ : Fin K → ℝ} {m σ s δ : ℝ}
    {π : Fin K → ℝ} : π ∈ misModeProbSetRepaired ξ m σ s δ ↔ (∀ k, 0 ≤ π k) ∧ ∑ k, π k = 1 ∧
      ∑ k, π k * ξ k ≤ m * (1 + δ) ∧ m * (1 - δ) ≤ ∑ k, π k * ξ k ∧ ∑ k, π k * (ξ k - m) ^ 2 ≤
      σ ^ 2 * (1 + δ) ∧ σ ^ 2 * (1 - δ) ≤ ∑ k, π k * (ξ k - m) ^ 2 ∧ 1 / σ ^ 2 * (∑ k, π k *
      max (ξ k - m) 0 ^ 2 - ∑ k, π k * max (m - ξ k) 0 ^ 2) ≤ max (s * (1 - δ)) (s * (1 + δ)) ∧
      min (s * (1 - δ)) (s * (1 + δ)) ≤ 1 / σ ^ 2 * (∑ k, π k * max (ξ k - m) 0 ^ 2 -
      ∑ k, π k * max (m - ξ k) 0 ^ 2) := .rfl

/-- Primal worst-case expected newsvendor cost over `misModeProbSetRepaired`. -/
noncomputable def misInnerPrimalCostRepaired {K : ℕ} (ξ : Fin K → ℝ) (m σ s δ b q t : ℝ) : ℝ :=
  sSup ((fun π ↦ ∑ k, π k * newsvendorCost b q t (ξ k)) '' misModeProbSetRepaired ξ m σ s δ)
lemma misInnerPrimalCostRepaired_def {K : ℕ} (ξ : Fin K → ℝ) (m σ s δ b q t : ℝ) :
    misInnerPrimalCostRepaired ξ m σ s δ b q t = sSup ((fun π ↦ ∑ k, π k *
      newsvendorCost b q t (ξ k)) '' misModeProbSetRepaired ξ m σ s δ) := rfl
@[simp, grind =] lemma misInnerPrimalCostRepaired_apply {K : ℕ} (ξ : Fin K → ℝ) (m σ s δ b q t : ℝ)
    : misInnerPrimalCostRepaired ξ m σ s δ b q t = sSup ((fun π ↦ ∑ k, π k *
      newsvendorCost b q t (ξ k)) '' misModeProbSetRepaired ξ m σ s δ) := rfl

/-- Sharp repaired dual objective matching the perturbation bounds and `1 / σ ^ 2` scaling. -/
def misInnerDualObjRepaired (m σ s δ γ ν₁ ν₂ κ₁ κ₂ ζ₁ ζ₂ : ℝ) : ℝ := γ + ((1 + δ) * ν₁ -
  (1 - δ) * ν₂) * m + ((1 + δ) * κ₁ - (1 - δ) * κ₂) * σ ^ 2 +
  max (s * (1 - δ)) (s * (1 + δ)) * ζ₁ - min (s * (1 - δ)) (s * (1 + δ)) * ζ₂
lemma misInnerDualObjRepaired_def (m σ s δ γ ν₁ ν₂ κ₁ κ₂ ζ₁ ζ₂ : ℝ) : misInnerDualObjRepaired m σ
    s δ γ ν₁ ν₂ κ₁ κ₂ ζ₁ ζ₂ = γ + ((1 + δ) * ν₁ - (1 - δ) * ν₂) * m + ((1 + δ) * κ₁ - (1 - δ) * κ₂)
    * σ ^ 2 + max (s * (1 - δ)) (s * (1 + δ)) * ζ₁ - min (s * (1 - δ)) (s * (1 + δ)) * ζ₂ := rfl
@[simp, grind =] lemma misInnerDualObjRepaired_apply (m σ s δ γ ν₁ ν₂ κ₁ κ₂ ζ₁ ζ₂ : ℝ) :
    misInnerDualObjRepaired m σ s δ γ ν₁ ν₂ κ₁ κ₂ ζ₁ ζ₂ = γ + ((1 + δ) * ν₁ - (1 - δ) * ν₂) * m +
    ((1 + δ) * κ₁ - (1 - δ) * κ₂) * σ ^ 2 + max (s * (1 - δ)) (s * (1 + δ)) * ζ₁ -
    min (s * (1 - δ)) (s * (1 + δ)) * ζ₂ := rfl

/-- Pointwise weak duality for the repaired misspecified primal/dual pair. -/
theorem sum_le_misInnerDualObjRepaired {K : ℕ} {ξ : Fin K → ℝ}
    {m σ s δ b q t γ ν₁ ν₂ κ₁ κ₂ ζ₁ ζ₂ : ℝ} {π : Fin K → ℝ}
    (hπ : π ∈ misModeProbSetRepaired ξ m σ s δ)
    (hdual : IsEq20DualFeasible ξ m σ b q t γ ν₁ ν₂ κ₁ κ₂ ζ₁ ζ₂) :
    ∑ k, π k * newsvendorCost b q t (ξ k) ≤
      misInnerDualObjRepaired m σ s δ γ ν₁ ν₂ κ₁ κ₂ ζ₁ ζ₂ := by
  obtain ⟨hp0, hp1, hm_hi, hm_lo, hv_hi, hv_lo, hs_hi, hs_lo⟩ := hπ
  obtain ⟨hν₁, hν₂, hκ₁, hκ₂, hζ₁, hζ₂, hcon⟩ := hdual
  have hsum : ∑ k, π k * newsvendorCost b q t (ξ k) ≤ ∑ k, π k * (γ + (ν₁ - ν₂) * ξ k +
      (κ₁ - κ₂) * (ξ k - m) ^ 2 + (1 / σ ^ 2) * (ζ₁ - ζ₂) * ((max (ξ k - m) 0) ^ 2 -
      (max (m - ξ k) 0) ^ 2)) := Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hcon k)
    (hp0 k)
  have hexp : γ * ∑ k, π k + ν₁ * ∑ k, π k * ξ k - ν₂ * ∑ k, π k * ξ k + κ₁ * ∑ k, π k *
      (ξ k - m) ^ 2 - κ₂ * ∑ k, π k * (ξ k - m) ^ 2 + ζ₁ * ((1 / σ ^ 2) * (∑ k, π k *
      (max (ξ k - m) 0) ^ 2 - ∑ k, π k * (max (m - ξ k) 0) ^ 2)) - ζ₂ * ((1 / σ ^ 2) *
      (∑ k, π k * (max (ξ k - m) 0) ^ 2 - ∑ k, π k * (max (m - ξ k) 0) ^ 2)) = ∑ k, π k * (γ +
      (ν₁ - ν₂) * ξ k + (κ₁ - κ₂) * (ξ k - m) ^ 2 + (1 / σ ^ 2) * (ζ₁ - ζ₂) *
      ((max (ξ k - m) 0) ^ 2 - (max (m - ξ k) 0) ^ 2)) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [← hexp, hp1] at hsum; rw [misInnerDualObjRepaired_apply]
  have h1 := mul_le_mul_of_nonneg_left hm_hi hν₁; have h2 := mul_le_mul_of_nonneg_left hm_lo hν₂
  have h3 := mul_le_mul_of_nonneg_left hv_hi hκ₁; have h4 := mul_le_mul_of_nonneg_left hv_lo hκ₂
  have h5 := mul_le_mul_of_nonneg_left hs_hi hζ₁; have h6 := mul_le_mul_of_nonneg_left hs_lo hζ₂
  linarith

/-- Weak duality for the repaired misspecified formulation when `misModeProbSetRepaired` is
nonempty. -/
theorem misInnerPrimalCostRepaired_le_dualObj {K : ℕ} {ξ : Fin K → ℝ}
    {m σ s δ b q t γ ν₁ ν₂ κ₁ κ₂ ζ₁ ζ₂ : ℝ} (hne : (misModeProbSetRepaired ξ m σ s δ).Nonempty)
    (hdual : IsEq20DualFeasible ξ m σ b q t γ ν₁ ν₂ κ₁ κ₂ ζ₁ ζ₂) :
    misInnerPrimalCostRepaired ξ m σ s δ b q t ≤
      misInnerDualObjRepaired m σ s δ γ ν₁ ν₂ κ₁ κ₂ ζ₁ ζ₂ := by
  rw [misInnerPrimalCostRepaired_def]
  exact csSup_le (hne.image _) fun _ ⟨_, hπ, h_eq⟩ ↦ h_eq ▸ sum_le_misInnerDualObjRepaired hπ hdual

private noncomputable def misLpMatrix {K : ℕ} (ξ : Fin K → ℝ) (m σ : ℝ) :
    Matrix (Fin K) (Fin 8) ℝ := Matrix.of fun k j ↦ match j with
  | 0 => 1 | 1 => -1 | 2 => ξ k | 3 => -ξ k | 4 => (ξ k - m) ^ 2 | 5 => -(ξ k - m) ^ 2
  | 6 => (1 / σ ^ 2) * ((max (ξ k - m) 0) ^ 2 - (max (m - ξ k) 0) ^ 2)
  | 7 => -(1 / σ ^ 2) * ((max (ξ k - m) 0) ^ 2 - (max (m - ξ k) 0) ^ 2)

private def misLpCost (m σ s δ : ℝ) : Fin 8 → ℝ :=
  ![1, -1, (1 + δ) * m, -(1 - δ) * m, (1 + δ) * σ ^ 2, -(1 - δ) * σ ^ 2,
    max (s * (1 - δ)) (s * (1 + δ)), -min (s * (1 - δ)) (s * (1 + δ))]

private def misLpRhs {K : ℕ} (ξ : Fin K → ℝ) (b q t : ℝ) : Fin K → ℝ :=
  fun k ↦ newsvendorCost b q t (ξ k)

private lemma misLpPrimal_iff {K : ℕ} (ξ : Fin K → ℝ) (m σ b q t : ℝ) (w : Fin 8 → ℝ) :
    LinearProgramming.IsIneqPrimalFeasible (misLpMatrix ξ m σ) (misLpRhs ξ b q t) w ↔
      0 ≤ w 0 ∧ 0 ≤ w 1 ∧
        IsEq20DualFeasible ξ m σ b q t (w 0 - w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7) := by
  rw [LinearProgramming.isIneqPrimalFeasible_iff, isEq20DualFeasible_iff]
  have hrow : ∀ k : Fin K, (misLpMatrix ξ m σ *ᵥ w) k =
      (w 0 - w 1) + (w 2 - w 3) * ξ k + (w 4 - w 5) * (ξ k - m) ^ 2 +
        (1 / σ ^ 2) * (w 6 - w 7) * ((max (ξ k - m) 0) ^ 2 - (max (m - ξ k) 0) ^ 2) := fun k ↦ by
    simp [misLpMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]; ring
  refine ⟨fun ⟨hAx, hw0⟩ ↦ ⟨hw0 0, hw0 1, hw0 2, hw0 3, hw0 4, hw0 5, hw0 6, hw0 7,
      fun k ↦ by simpa [misLpRhs, hrow k] using hAx k⟩, ?_⟩
  rintro ⟨hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hcon⟩
  exact ⟨fun k ↦ by simpa [misLpRhs, hrow k] using hcon k, fun j ↦ by fin_cases j <;> assumption⟩

private lemma misLpCost_dotProduct (m σ s δ : ℝ) (w : Fin 8 → ℝ) : misLpCost m σ s δ ⬝ᵥ w =
    misInnerDualObjRepaired m σ s δ (w 0 - w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7) := by
  simp [dotProduct, misLpCost, misInnerDualObjRepaired_apply, Fin.sum_univ_eight]; ring

private lemma misLpDual_iff {K : ℕ} (ξ : Fin K → ℝ) (m σ s δ : ℝ) (π : Fin K → ℝ) :
    LinearProgramming.IsIneqDualFeasible (misLpMatrix ξ m σ) (misLpCost m σ s δ) π ↔
      π ∈ misModeProbSetRepaired ξ m σ s δ := by
  rw [LinearProgramming.isIneqDualFeasible_iff, mem_misModeProbSetRepaired_iff]
  let A := (misLpMatrix ξ m σ)ᵀ
  have h0 : (A *ᵥ π) 0 = ∑ k, π k := by simp [A, misLpMatrix, Matrix.mulVec, dotProduct]
  have h1 : (A *ᵥ π) 1 = -∑ k, π k := by simp [A, misLpMatrix, Matrix.mulVec, dotProduct]
  have h2 : (A *ᵥ π) 2 = ∑ k, π k * ξ k := by
    simp only [A, misLpMatrix, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have h3 : (A *ᵥ π) 3 = -∑ k, π k * ξ k := by
    simp only [A, misLpMatrix, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h4 : (A *ᵥ π) 4 = ∑ k, π k * (ξ k - m) ^ 2 := by
    simp only [A, misLpMatrix, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have h5 : (A *ᵥ π) 5 = -∑ k, π k * (ξ k - m) ^ 2 := by
    simp only [A, misLpMatrix, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h6 : (A *ᵥ π) 6 = (1 / σ ^ 2) * (∑ k, π k * (max (ξ k - m) 0) ^ 2 -
      ∑ k, π k * (max (m - ξ k) 0) ^ 2) := by
    simp only [A, misLpMatrix, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply]
    symm; rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h7 : (A *ᵥ π) 7 = -((1 / σ ^ 2) * (∑ k, π k * (max (ξ k - m) 0) ^ 2 -
      ∑ k, π k * (max (m - ξ k) 0) ^ 2)) := by
    simp only [A, misLpMatrix, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply]
    symm; rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  constructor
  · rintro ⟨hAt, hπ0⟩
    have c0 : ∑ k, π k ≤ 1 := h0 ▸ hAt 0; have c1 : -∑ k, π k ≤ -1 := h1 ▸ hAt 1
    have c2 : ∑ k, π k * ξ k ≤ (1 + δ) * m := h2 ▸ hAt 2
    have c3 : -∑ k, π k * ξ k ≤ -(1 - δ) * m := h3 ▸ hAt 3
    have c4 : ∑ k, π k * (ξ k - m) ^ 2 ≤ (1 + δ) * σ ^ 2 := h4 ▸ hAt 4
    have c5 : -∑ k, π k * (ξ k - m) ^ 2 ≤ -(1 - δ) * σ ^ 2 := h5 ▸ hAt 5
    have c6 : (1 / σ ^ 2) * (∑ k, π k * (max (ξ k - m) 0) ^ 2 -
        ∑ k, π k * (max (m - ξ k) 0) ^ 2) ≤ max (s * (1 - δ)) (s * (1 + δ)) := h6 ▸ hAt 6
    have c7 : -((1 / σ ^ 2) * (∑ k, π k * (max (ξ k - m) 0) ^ 2 -
        ∑ k, π k * (max (m - ξ k) 0) ^ 2)) ≤ -min (s * (1 - δ)) (s * (1 + δ)) := h7 ▸ hAt 7
    exact ⟨hπ0, by linarith, by linarith, by linarith, by linarith, by linarith, c6, by linarith⟩
  · rintro ⟨hπ0, hp1, hm_hi, hm_lo, hv_hi, hv_lo, hs_hi, hs_lo⟩
    refine ⟨fun j ↦ match j with
      | 0 => h0.symm ▸ by dsimp [misLpCost]; linarith
      | 1 => h1.symm ▸ by dsimp [misLpCost]; linarith
      | 2 => h2.symm ▸ by dsimp [misLpCost]; linarith
      | 3 => h3.symm ▸ by dsimp [misLpCost]; linarith
      | 4 => h4.symm ▸ by dsimp [misLpCost]; linarith
      | 5 => h5.symm ▸ by dsimp [misLpCost]; linarith
      | 6 => h6.symm ▸ by dsimp [misLpCost]; exact hs_hi
      | 7 => h7.symm ▸ by dsimp [misLpCost]; linarith, hπ0⟩

/-- **Strong LP duality for repaired $\mathrm{MMA}\text{-}\mathrm{DRO}^{\mathrm{mis}}$ (dual
attainment)**: whenever `misModeProbSetRepaired` is nonempty, dual multipliers attain
`misInnerPrimalCostRepaired`. -/
theorem exists_misRepairedDual_eq_primalCost {K : ℕ} (ξ : Fin K → ℝ) {m σ s δ : ℝ}
    (b q t : ℝ) (hne : (misModeProbSetRepaired ξ m σ s δ).Nonempty) :
    ∃ γ ν₁ ν₂ κ₁ κ₂ ζ₁ ζ₂ : ℝ, IsEq20DualFeasible ξ m σ b q t γ ν₁ ν₂ κ₁ κ₂ ζ₁ ζ₂ ∧
      misInnerDualObjRepaired m σ s δ γ ν₁ ν₂ κ₁ κ₂ ζ₁ ζ₂ =
        misInnerPrimalCostRepaired ξ m σ s δ b q t := by
  let M : ℝ := ∑ k : Fin K, |newsvendorCost b q t (ξ k)|
  let w₀ : Fin 8 → ℝ := ![M, 0, 0, 0, 0, 0, 0, 0]
  have hP : ∃ w, LinearProgramming.IsIneqPrimalFeasible (misLpMatrix ξ m σ)
      (misLpRhs ξ b q t) w := by
    refine ⟨w₀, (misLpPrimal_iff ξ m σ b q t w₀).mpr ?_⟩
    refine ⟨?_, by simp [w₀], by simp [w₀], by simp [w₀], by simp [w₀], by simp [w₀], by simp [w₀],
      by simp [w₀], fun k ↦ ?_⟩
    · simp only [w₀, Matrix.cons_val_zero]
      exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    · simp only [w₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_zero,
        sub_self, zero_mul, mul_zero, add_zero]
      exact (le_abs_self _).trans (Finset.single_le_sum (f := fun j ↦
        |newsvendorCost b q t (ξ j)|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k))
  obtain ⟨π₀, hπ₀⟩ := hne
  obtain ⟨w, π, hw_opt, hπ_opt, hEq⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible hP
      ⟨π₀, (misLpDual_iff ξ m σ s δ π₀).mpr hπ₀⟩
  have hdual : IsEq20DualFeasible ξ m σ b q t (w 0 - w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7) :=
    ((misLpPrimal_iff ξ m σ b q t w).mp hw_opt.isIneqPrimalFeasible).2.2
  have hobj_eq : misInnerDualObjRepaired m σ s δ (w 0 - w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7) =
      ∑ k, π k * newsvendorCost b q t (ξ k) := by
    rw [← misLpCost_dotProduct m σ s δ w, hEq]; simp only [misLpRhs, dotProduct]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hle_sup : ∑ k, π k * newsvendorCost b q t (ξ k) ≤ misInnerPrimalCostRepaired ξ m σ s δ b
      q t := by rw [misInnerPrimalCostRepaired_def]; exact le_csSup ⟨misInnerDualObjRepaired m σ s δ
    (w 0 - w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7), fun _ ⟨π', hπ', heq⟩ ↦ heq ▸
    sum_le_misInnerDualObjRepaired hπ' hdual⟩ (Set.mem_image_of_mem _
    ((misLpDual_iff ξ m σ s δ π).mp hπ_opt.isIneqDualFeasible))
  exact ⟨w 0 - w 1, w 2, w 3, w 4, w 5, w 6, w 7, hdual, le_antisymm (hobj_eq.symm ▸ hle_sup)
    (misInnerPrimalCostRepaired_le_dualObj ⟨π₀, hπ₀⟩ hdual)⟩

/-- **Strong LP duality (`sSup = sInf`)** for the repaired misspecified formulation whenever
`misModeProbSetRepaired` is nonempty. -/
theorem misInnerPrimalCostRepaired_eq_sInf_dualObj {K : ℕ} (ξ : Fin K → ℝ) {m σ s δ : ℝ}
    (b q t : ℝ) (hne : (misModeProbSetRepaired ξ m σ s δ).Nonempty) :
    misInnerPrimalCostRepaired ξ m σ s δ b q t = sInf {z : ℝ | ∃ γ ν₁ ν₂ κ₁ κ₂ ζ₁ ζ₂ : ℝ,
      IsEq20DualFeasible ξ m σ b q t γ ν₁ ν₂ κ₁ κ₂ ζ₁ ζ₂ ∧ z = misInnerDualObjRepaired m σ s δ
        γ ν₁ ν₂ κ₁ κ₂ ζ₁ ζ₂} := by
  obtain ⟨γ₀, ν₁₀, ν₂₀, κ₁₀, κ₂₀, ζ₁₀, ζ₂₀, hdual₀, h_eq₀⟩ :=
    exists_misRepairedDual_eq_primalCost ξ b q t hne
  exact le_antisymm (le_csInf ⟨_, γ₀, ν₁₀, ν₂₀, κ₁₀, κ₂₀, ζ₁₀, ζ₂₀, hdual₀, rfl⟩ fun _
      ⟨γ, ν₁, ν₂, κ₁, κ₂, ζ₁, ζ₂, hdual, h_eq⟩ ↦ h_eq ▸ misInnerPrimalCostRepaired_le_dualObj
      hne hdual) (csInf_le ⟨misInnerPrimalCostRepaired ξ m σ s δ b q t, fun _ ⟨γ, ν₁, ν₂, κ₁,
      κ₂, ζ₁, ζ₂, hdual, h_eq⟩ ↦ h_eq ▸ misInnerPrimalCostRepaired_le_dualObj hne hdual⟩
    ⟨γ₀, ν₁₀, ν₂₀, κ₁₀, κ₂₀, ζ₁₀, ζ₂₀, hdual₀, h_eq₀.symm⟩)

/-- Nonemptiness of `misModeProbSetRepaired` for Mayo Clinic type 7 (`s = -0.25`) with `δ = 0.2`,
contrasting with the empty verbatim set. -/
theorem mayoClinic_type7_misRepaired_nonempty :
    let m := mayoMean 6; let σ := mayoStd 6; let s := mayoSemivar 6
    let r₁ := Real.sqrt (1 - s); let r₂ := Real.sqrt (1 + s)
    let ξ : Fin 2 → ℝ := ![m - σ * r₁ / r₂, m + σ * r₂ / r₁]
    (misModeProbSetRepaired ξ m σ s 0.2).Nonempty ∧ misModeProbSet ξ m σ s 0.2 = ∅ := by
  intro m σ s r₁ r₂ ξ
  have h1p : 0 < 1 + s := by norm_num [s, mayoSemivar_apply]
  have h1m : 0 < 1 - s := by norm_num [s, mayoSemivar_apply]
  have hσ_pos : 0 < σ := by norm_num [σ, mayoStd_apply]
  have hr₁_pos : 0 < r₁ := Real.sqrt_pos_of_pos h1m
  have hr₂_pos : 0 < r₂ := Real.sqrt_pos_of_pos h1p
  have hr₁_sq : r₁ ^ 2 = 1 - s := Real.sq_sqrt h1m.le
  have hr₂_sq : r₂ ^ 2 = 1 + s := Real.sq_sqrt h1p.le
  let π : Fin 2 → ℝ := ![(1 + s) / 2, (1 - s) / 2]
  have hmean : ∑ k : Fin 2, π k * ξ k = m := by
    simp only [Fin.sum_univ_two, π, ξ, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← hr₂_sq, ← hr₁_sq, show (r₂ ^ 2 / 2) * (m - σ * r₁ / r₂) + (r₁ ^ 2 / 2) *
        (m + σ * r₂ / r₁) = ((r₂ ^ 2 + r₁ ^ 2) / 2) * m by
      field_simp [hr₁_pos.ne', hr₂_pos.ne']; ring, hr₂_sq, hr₁_sq]; ring
  have hvar : ∑ k : Fin 2, π k * (ξ k - m) ^ 2 = σ ^ 2 := by
    simp only [Fin.sum_univ_two, π, ξ, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← hr₂_sq, ← hr₁_sq, show (r₂ ^ 2 / 2) * (m - σ * r₁ / r₂ - m) ^ 2 + (r₁ ^ 2 / 2) *
        (m + σ * r₂ / r₁ - m) ^ 2 = ((r₂ ^ 2 + r₁ ^ 2) / 2) * σ ^ 2 by
      field_simp [hr₁_pos.ne', hr₂_pos.ne']; ring, hr₂_sq, hr₁_sq]; ring
  have hsemi : (1 / σ ^ 2) * (∑ k : Fin 2, π k * (max (ξ k - m) 0) ^ 2 -
      ∑ k : Fin 2, π k * (max (m - ξ k) 0) ^ 2) = s := by
    have ha : 0 < σ * r₁ / r₂ := div_pos (mul_pos hσ_pos hr₁_pos) hr₂_pos
    have hb : 0 < σ * r₂ / r₁ := div_pos (mul_pos hσ_pos hr₂_pos) hr₁_pos
    simp only [Fin.sum_univ_two, ξ, Matrix.cons_val_zero, Matrix.cons_val_one,
      show m - σ * r₁ / r₂ - m = -(σ * r₁ / r₂) by ring,
      show m - (m - σ * r₁ / r₂) = σ * r₁ / r₂ by ring,
      show m + σ * r₂ / r₁ - m = σ * r₂ / r₁ by ring,
      show m - (m + σ * r₂ / r₁) = -(σ * r₂ / r₁) by ring,
      max_eq_right (neg_nonpos.mpr ha.le), max_eq_left ha.le,
      max_eq_left hb.le, max_eq_right (neg_nonpos.mpr hb.le), π]
    rw [← hr₂_sq, ← hr₁_sq, show (1 / σ ^ 2) * ((r₂ ^ 2 / 2 * 0 ^ 2 + r₁ ^ 2 / 2 *
        (σ * r₂ / r₁) ^ 2) - (r₂ ^ 2 / 2 * (σ * r₁ / r₂) ^ 2 + r₁ ^ 2 / 2 * 0 ^ 2)) =
        (r₂ ^ 2 - r₁ ^ 2) / 2 by field_simp [hσ_pos.ne', hr₁_pos.ne', hr₂_pos.ne']; ring,
      hr₂_sq, hr₁_sq]; ring
  refine ⟨⟨π, ?_⟩, (misModeProbSet_empty_of_neg_s_mayo ξ).2⟩; rw [mem_misModeProbSetRepaired_iff]
  exact ⟨fun k ↦ by fin_cases k <;> [exact (div_pos h1p two_pos).le;
      exact (div_pos h1m two_pos).le],
    by simp [π, Fin.sum_univ_two]; ring, by rw [hmean]; norm_num [m, mayoMean_apply],
    by rw [hmean]; norm_num [m, mayoMean_apply], by rw [hvar]; nlinarith [sq_pos_of_pos hσ_pos],
    by rw [hvar]; nlinarith [sq_pos_of_pos hσ_pos],
    by rw [hsemi, le_max_iff]; left; norm_num [s, mayoSemivar_apply],
    by rw [hsemi, min_le_iff]; right; norm_num [s, mayoSemivar_apply]⟩
end MisspecifiedDRO

end Papers.arxiv_2510_10953
