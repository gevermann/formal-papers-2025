module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bayaz Daraby, Asghar Rahimi, Hasan
   Haddadzadeh, "A New Class of Fuzzy Inner Products and Fuzzy Norms over Ordered Intervals",
   arXiv:2512.22253 (v1), https://arxiv.org/abs/2512.22253. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2512_22253.FuzzyStructures
public import «Papers».arxiv_2512_22253.Preliminaries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fuzzy Norm Properties and Equivalence Comparisons

This module formalizes definiteness, quasi-linearity, and quasi-homogeneity of fuzzy norms in the
simplified two-sided regime (`C_α ‖x‖' ≤ |‖x‖_α| ≤ D_α ‖x‖'`), quasinorm instantiations when
`C_α = D_α` (`IsQuasinorm` and `NormedSpace.IsQuasiNormFun`), uniform bounds when
`inf_α (C_α / D_α) > 0` (plus a signed-scalar counterexample for all `L ≥ 1`), and two-sided
equivalence comparisons both in the simplified regime and in the exact `⇔`-regime under `α`-level
membership.

## Main declarations

- `SimpleFuzzyNorm.norm_eq_zero_iff`, `fnorm_eq_zero_iff`, `fuzzy_norm_smul_add_le`,
  `fuzzy_norm_smul_bounds`: Proposition 5.3(1)--(3) in `Papers.«arxiv-2512.22253»`.
- `SimpleFuzzyNorm.slice_isQuasinorm_of_eq_bounds`,
  `SimpleFuzzyNorm.slice_isQuasiNormFun_of_eq_bounds`: quasinorm and `IsQuasiNormFun ℝ 1` when
  `C_α = D_α`.
- `SimpleFuzzyNorm.exists_uniform_fuzzy_norm_bound`,
  `corollary_5_6_signed_scalar_counterexample`: Corollary 5.2 with `L ≥ 1` and signed-scalar
  counterexample for all `L ≥ 1`.
- `fuzzy_inner_two_sided_comparison`, `fuzzy_inner_two_sided_comparison_of_levelMembership`,
  `fuzzy_inner_two_sided_comparison_not_without_level_mem`: Proposition 5.4 (simplified and
  `⇔`-regimes, plus normal counterexample).
- `fuzzy_norm_two_sided_comparison`, `fuzzy_norm_two_sided_comparison_of_levelMembership`,
  `fuzzy_norm_two_sided_comparison_not_without_level_mem`: Proposition 5.5 (simplified and
  `⇔`-regimes, plus normal counterexample).
- `SimpleFuzzyNorm.level_comparison`, `SimpleFuzzyInnerProduct.level_comparison`,
  `FuzzyNorm.level_comparison_of_levelMembership`,
  `fuzzy_norm_level_comparison_not_without_level_mem`: Corollaries 5.3 and 5.4.

## Source correspondence

- Section 5 (`ASLY.tex`, lines 899--1023): Proposition 5.3 (`1`--`3`), Corollary 5.2 (`1`--`2`),
  Proposition 5.4 (`\label{def:fuzzy-inner-equivalence}`, `\label{eq:fuzzy-inner-equivalence}`),
  Corollary 5.3, Proposition 5.5, and Corollary 5.4.

## Formalization notes

- Corollary 5.2(1) (`ASLY.tex`, line 936) writes `(k / L) |‖x‖_α| ≤ |‖k x‖_α| ≤ k L |‖x‖_α|`
  without absolute value bars around `k`. For `k < 0` and `x ≠ 0`, `k L |‖x‖_α| < 0 ≤ |‖k x‖_α|`
  for every `L ≥ 1` (`corollary_5_6_signed_scalar_counterexample`); replacing `k` by `|k|` restores
  the inequality (`exists_uniform_fuzzy_norm_bound`).
- Proposition 5.4, Proposition 5.5, and Corollary 5.4 (`ASLY.tex`, lines 955--1022) invoke the
  `⇔`-equivalence formulas without explicitly listing the `α`-level membership assumptions
  `𝒦(|‖x‖_α|) ≥ α` / `𝒦'(|⟪x, y⟫'_α|) ≥ α`. Without level membership, all three fail even for
  normal fuzzy numbers (`fuzzy_inner_two_sided_comparison_not_without_level_mem`,
  `fuzzy_norm_two_sided_comparison_not_without_level_mem`,
  `fuzzy_norm_level_comparison_not_without_level_mem`); adding level membership restores them
  (`fuzzy_inner_two_sided_comparison_of_levelMembership`,
  `fuzzy_norm_two_sided_comparison_of_levelMembership`,
  `FuzzyNorm.level_comparison_of_levelMembership`).
-/

public section

noncomputable section

namespace Papers.arxiv_2512_22253

open scoped InnerProductSpace

namespace SimpleFuzzyNorm

/-- Proposition 5.3(1): `|‖x‖_α| = 0 ↔ x = 0`. -/
theorem norm_eq_zero_iff {𝕜 : Type*} [RCLike 𝕜] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (N : SimpleFuzzyNorm 𝕜 X) (α : Set.Ioc (0 : ℝ) 1) (x : X) :
    ‖N.fnorm α x‖ = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hlo := N.lower_le α x
    rw [h] at hlo
    have hx : ‖x‖ = 0 := by nlinarith [N.lowerBound_pos α, norm_nonneg x]
    exact _root_.norm_eq_zero.mp hx
  · intro h
    subst h
    have hhi := N.upper_le α 0
    rw [norm_zero, mul_zero] at hhi
    exact le_antisymm hhi (norm_nonneg _)

/-- Proposition 5.3(1) in complex-value form: `‖x‖_α = 0 ↔ x = 0`. -/
theorem fnorm_eq_zero_iff {𝕜 : Type*} [RCLike 𝕜] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (N : SimpleFuzzyNorm 𝕜 X) (α : Set.Ioc (0 : ℝ) 1) (x : X) :
    N.fnorm α x = 0 ↔ x = 0 := by
  rw [← _root_.norm_eq_zero, N.norm_eq_zero_iff α x]

/-- Proposition 5.3(2):
`|‖k x + y‖_α| ≤ (D_α / C_α) (|k| |‖x‖_α| + |‖y‖_α|)`. -/
theorem fuzzy_norm_smul_add_le {𝕜 : Type*} [RCLike 𝕜] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (N : SimpleFuzzyNorm 𝕜 X) (α : Set.Ioc (0 : ℝ) 1) (k : 𝕜) (x y : X) :
    ‖N.fnorm α (k • x + y)‖ ≤
      (N.upperBound α / N.lowerBound α) * (‖k‖ * ‖N.fnorm α x‖ + ‖N.fnorm α y‖) := by
  have hC : 0 < N.lowerBound α := N.lowerBound_pos α
  have hD : 0 < N.upperBound α := N.upperBound_pos α
  have htri : ‖k • x + y‖ ≤ ‖k‖ * ‖x‖ + ‖y‖ := by
    calc ‖k • x + y‖ ≤ ‖k • x‖ + ‖y‖ := norm_add_le _ _
      _ = ‖k‖ * ‖x‖ + ‖y‖ := by rw [norm_smul]
  calc ‖N.fnorm α (k • x + y)‖
      ≤ N.upperBound α * ‖k • x + y‖ := N.upper_le α (k • x + y)
    _ ≤ N.upperBound α * (‖k‖ * ‖x‖ + ‖y‖) :=
        mul_le_mul_of_nonneg_left htri (le_of_lt hD)
    _ = (N.upperBound α / N.lowerBound α) *
          (‖k‖ * (N.lowerBound α * ‖x‖) + N.lowerBound α * ‖y‖) := by
        field_simp [ne_of_gt hC]
    _ ≤ (N.upperBound α / N.lowerBound α) * (‖k‖ * ‖N.fnorm α x‖ + ‖N.fnorm α y‖) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact add_le_add
          (mul_le_mul_of_nonneg_left (N.lower_le α x) (norm_nonneg k))
          (N.lower_le α y)

/-- Proposition 5.3(3):
`(|k| C_α / D_α) |‖x‖_α| ≤ |‖k x‖_α| ≤ (|k| D_α / C_α) |‖x‖_α|`. -/
theorem fuzzy_norm_smul_bounds {𝕜 : Type*} [RCLike 𝕜] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (N : SimpleFuzzyNorm 𝕜 X) (α : Set.Ioc (0 : ℝ) 1) (k : 𝕜) (x : X) :
    (‖k‖ * N.lowerBound α / N.upperBound α) * ‖N.fnorm α x‖ ≤ ‖N.fnorm α (k • x)‖ ∧
      ‖N.fnorm α (k • x)‖ ≤ (‖k‖ * N.upperBound α / N.lowerBound α) * ‖N.fnorm α x‖ := by
  have hC : 0 < N.lowerBound α := N.lowerBound_pos α
  have hD : 0 < N.upperBound α := N.upperBound_pos α
  refine ⟨?_, ?_⟩
  · calc (‖k‖ * N.lowerBound α / N.upperBound α) * ‖N.fnorm α x‖
        ≤ (‖k‖ * N.lowerBound α / N.upperBound α) * (N.upperBound α * ‖x‖) :=
          mul_le_mul_of_nonneg_left (N.upper_le α x) (by positivity)
      _ = N.lowerBound α * ‖k • x‖ := by
          rw [norm_smul]
          field_simp [ne_of_gt hD]
      _ ≤ ‖N.fnorm α (k • x)‖ := N.lower_le α (k • x)
  · have h := N.fuzzy_norm_smul_add_le α k x 0
    have h0 : ‖N.fnorm α 0‖ = 0 := (N.norm_eq_zero_iff α 0).mpr rfl
    rw [add_zero, h0, add_zero] at h
    calc ‖N.fnorm α (k • x)‖
        ≤ (N.upperBound α / N.lowerBound α) * (‖k‖ * ‖N.fnorm α x‖) := h
      _ = (‖k‖ * N.upperBound α / N.lowerBound α) * ‖N.fnorm α x‖ := by ring

/-- When `C_α = D_α` on a real normed space, the `α`-level modulus `x ↦ |‖x‖_α|` satisfies all
quasinorm axioms of Definition 2.2. -/
theorem slice_isQuasinorm_of_eq_bounds {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (N : SimpleFuzzyNorm ℝ X) (α : Set.Ioc (0 : ℝ) 1)
    (hCD : N.lowerBound α = N.upperBound α) :
    IsQuasinorm X (fun x : X ↦ ‖N.fnorm α x‖) where
  nonneg _ := norm_nonneg _
  eq_zero_iff x := N.norm_eq_zero_iff α x
  smul_eq a x := by
    have hb := N.fuzzy_norm_smul_bounds α a x
    have hC : N.lowerBound α ≠ 0 := ne_of_gt (N.lowerBound_pos α)
    rw [hCD] at hb
    have h1 : (‖a‖ * N.upperBound α / N.upperBound α) * ‖N.fnorm α x‖ =
        |a| * ‖N.fnorm α x‖ := by
      have hU : N.upperBound α ≠ 0 := by rwa [← hCD]
      rw [Real.norm_eq_abs]
      field_simp [hU]
    rw [h1] at hb
    exact le_antisymm hb.2 hb.1
  quasi_triangle := by
    refine ⟨N.upperBound α / N.lowerBound α,
      div_pos (N.upperBound_pos α) (N.lowerBound_pos α), fun x y ↦ ?_⟩
    have h := N.fuzzy_norm_smul_add_le α (1 : ℝ) x y
    simpa using h

/-- When `C_α = D_α` on a real normed space, the `α`-level modulus `x ↦ |‖x‖_α|` satisfies
`NormedSpace.IsQuasiNormFun ℝ 1`. -/
theorem slice_isQuasiNormFun_of_eq_bounds {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (N : SimpleFuzzyNorm ℝ X) (α : Set.Ioc (0 : ℝ) 1)
    (hCD : N.lowerBound α = N.upperBound α) :
    NormedSpace.IsQuasiNormFun ℝ (1 : ℝ) (fun x : X ↦ ‖N.fnorm α x‖) := by
  have hq := N.slice_isQuasinorm_of_eq_bounds α hCD
  rw [NormedSpace.isQuasiNormFun_iff]
  refine ⟨le_rfl, hq.nonneg, hq.eq_zero_iff, ?_, fun x y ↦ ?_⟩
  · intro c x
    simpa [Real.norm_eq_abs] using hq.smul_eq c x
  · have h := N.fuzzy_norm_smul_add_le α (1 : ℝ) x y
    have hU : N.upperBound α ≠ 0 := by
      rw [← hCD]
      exact ne_of_gt (N.lowerBound_pos α)
    rw [hCD, div_self hU] at h
    simpa using h

/-- Corollary 5.2: when `inf_{α ∈ (0, 1]} (C_α / D_α) > 0`, there exists `L ≥ 1` such that for all
`α ∈ (0, 1]`, `x, y ∈ X`, and `k ∈ 𝕜`:
1. `(|k| / L) |‖x‖_α| ≤ |‖k x‖_α| ≤ |k| L |‖x‖_α|`,
2. `|‖k x + y‖_α| ≤ L (|k| |‖x‖_α| + |‖y‖_α|)`. -/
theorem exists_uniform_fuzzy_norm_bound {𝕜 : Type*} [RCLike 𝕜] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (N : SimpleFuzzyNorm 𝕜 X)
    (hinf : 0 < ⨅ α : Set.Ioc (0 : ℝ) 1, N.lowerBound α / N.upperBound α) :
    ∃ L : ℝ, 1 ≤ L ∧
      ∀ (α : Set.Ioc (0 : ℝ) 1) (k : 𝕜) (x y : X),
        ((‖k‖ / L) * ‖N.fnorm α x‖ ≤ ‖N.fnorm α (k • x)‖ ∧
          ‖N.fnorm α (k • x)‖ ≤ ‖k‖ * L * ‖N.fnorm α x‖) ∧
        ‖N.fnorm α (k • x + y)‖ ≤ L * (‖k‖ * ‖N.fnorm α x‖ + ‖N.fnorm α y‖) := by
  let m : ℝ := ⨅ α : Set.Ioc (0 : ℝ) 1, N.lowerBound α / N.upperBound α
  have hm_pos : 0 < m := hinf
  have hbdd :
      BddBelow (Set.range (fun α : Set.Ioc (0 : ℝ) 1 ↦ N.lowerBound α / N.upperBound α)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨α, rfl⟩
    exact div_nonneg (le_of_lt (N.lowerBound_pos α)) (le_of_lt (N.upperBound_pos α))
  have hm_le : ∀ α : Set.Ioc (0 : ℝ) 1, m ≤ N.lowerBound α / N.upperBound α :=
    fun α ↦ ciInf_le hbdd α
  have hα₁ : Set.Ioc (0 : ℝ) 1 := ⟨1, zero_lt_one, le_rfl⟩
  have hm_le_one : m ≤ 1 := by
    have h1 : N.lowerBound hα₁ / N.upperBound hα₁ ≤ 1 :=
      (div_le_one (N.upperBound_pos hα₁)).mpr (N.lower_le_upper hα₁)
    exact le_trans (hm_le hα₁) h1
  let L : ℝ := 1 / m
  have hL1 : 1 ≤ L := (one_le_div hm_pos).mpr hm_le_one
  refine ⟨L, hL1, fun α k x y ↦ ?_⟩
  have hC : 0 < N.lowerBound α := N.lowerBound_pos α
  have hD : 0 < N.upperBound α := N.upperBound_pos α
  have hmα : m ≤ N.lowerBound α / N.upperBound α := hm_le α
  have hratio : N.upperBound α / N.lowerBound α ≤ L := by
    have h1 : m * N.upperBound α ≤ N.lowerBound α := (le_div_iff₀ hD).mp hmα
    calc N.upperBound α / N.lowerBound α
        ≤ N.upperBound α / (m * N.upperBound α) :=
          div_le_div_of_nonneg_left (le_of_lt hD) (mul_pos hm_pos hD) h1
      _ = 1 / m := by field_simp [ne_of_gt hD]
  have hinv : 1 / L ≤ N.lowerBound α / N.upperBound α := by
    have h1L : 1 / L = m := by simp [L]
    rwa [h1L]
  have hkinv : ‖k‖ / L ≤ ‖k‖ * N.lowerBound α / N.upperBound α := by
    calc ‖k‖ / L = ‖k‖ * (1 / L) := by ring
      _ ≤ ‖k‖ * (N.lowerBound α / N.upperBound α) :=
          mul_le_mul_of_nonneg_left hinv (norm_nonneg k)
      _ = ‖k‖ * N.lowerBound α / N.upperBound α := by ring
  have hkratio : ‖k‖ * N.upperBound α / N.lowerBound α ≤ ‖k‖ * L := by
    calc ‖k‖ * N.upperBound α / N.lowerBound α
        = ‖k‖ * (N.upperBound α / N.lowerBound α) := by ring
      _ ≤ ‖k‖ * L := mul_le_mul_of_nonneg_left hratio (norm_nonneg k)
  have p2 := N.fuzzy_norm_smul_add_le α k x y
  have p3 := N.fuzzy_norm_smul_bounds α k x
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_right hkinv (norm_nonneg _)) p3.1
  · exact le_trans p3.2 (mul_le_mul_of_nonneg_right hkratio (norm_nonneg _))
  · exact le_trans p2 (mul_le_mul_of_nonneg_right hratio (by positivity))

/-- Corollary 5.4: level comparison for a single fuzzy norm across `α₁, α₂ ∈ (0, 1]`:
`(C_{α₁} / D_{α₂}) |‖x‖_{α₂}| ≤ |‖x‖_{α₁}| ≤ (D_{α₁} / C_{α₂}) |‖x‖_{α₂}|`. -/
theorem level_comparison {𝕜 : Type*} [RCLike 𝕜] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (N : SimpleFuzzyNorm 𝕜 X) (α₁ α₂ : Set.Ioc (0 : ℝ) 1) (x : X) :
    (N.lowerBound α₁ / N.upperBound α₂) * ‖N.fnorm α₂ x‖ ≤ ‖N.fnorm α₁ x‖ ∧
      ‖N.fnorm α₁ x‖ ≤ (N.upperBound α₁ / N.lowerBound α₂) * ‖N.fnorm α₂ x‖ := by
  have hC₁ : 0 < N.lowerBound α₁ := N.lowerBound_pos α₁
  have hD₁ : 0 < N.upperBound α₁ := N.upperBound_pos α₁
  have hC₂ : 0 < N.lowerBound α₂ := N.lowerBound_pos α₂
  have hD₂ : 0 < N.upperBound α₂ := N.upperBound_pos α₂
  refine ⟨?_, ?_⟩
  · calc (N.lowerBound α₁ / N.upperBound α₂) * ‖N.fnorm α₂ x‖
        ≤ (N.lowerBound α₁ / N.upperBound α₂) * (N.upperBound α₂ * ‖x‖) :=
          mul_le_mul_of_nonneg_left (N.upper_le α₂ x) (by positivity)
      _ = N.lowerBound α₁ * ‖x‖ := by field_simp [ne_of_gt hD₂]
      _ ≤ ‖N.fnorm α₁ x‖ := N.lower_le α₁ x
  · calc ‖N.fnorm α₁ x‖
        ≤ N.upperBound α₁ * ‖x‖ := N.upper_le α₁ x
      _ = (N.upperBound α₁ / N.lowerBound α₂) * (N.lowerBound α₂ * ‖x‖) := by
          field_simp [ne_of_gt hC₂]
      _ ≤ (N.upperBound α₁ / N.lowerBound α₂) * ‖N.fnorm α₂ x‖ :=
          mul_le_mul_of_nonneg_left (N.lower_le α₂ x) (by positivity)

end SimpleFuzzyNorm

namespace SimpleFuzzyInnerProduct

/-- Corollary 5.3: level comparison for a single fuzzy inner product across `α₁, α₂ ∈ (0, 1]`:
`(A_{α₁} / B_{α₂}) |⟪x, y⟫_{α₂}| ≤ |⟪x, y⟫_{α₁}| ≤ (B_{α₁} / A_{α₂}) |⟪x, y⟫_{α₂}|`. -/
theorem level_comparison {𝕜 : Type*} [RCLike 𝕜] {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
    (F : SimpleFuzzyInnerProduct 𝕜 X) (α₁ α₂ : Set.Ioc (0 : ℝ) 1) (x y : X) :
    (F.lowerBound α₁ / F.upperBound α₂) * ‖F.fip α₂ x y‖ ≤ ‖F.fip α₁ x y‖ ∧
      ‖F.fip α₁ x y‖ ≤ (F.upperBound α₁ / F.lowerBound α₂) * ‖F.fip α₂ x y‖ := by
  have hA₁ : 0 < F.lowerBound α₁ := F.lowerBound_pos α₁
  have hB₁ : 0 < F.upperBound α₁ := F.upperBound_pos α₁
  have hA₂ : 0 < F.lowerBound α₂ := F.lowerBound_pos α₂
  have hB₂ : 0 < F.upperBound α₂ := F.upperBound_pos α₂
  refine ⟨?_, ?_⟩
  · calc (F.lowerBound α₁ / F.upperBound α₂) * ‖F.fip α₂ x y‖
        ≤ (F.lowerBound α₁ / F.upperBound α₂) * (F.upperBound α₂ * ‖⟪x, y⟫_𝕜‖) :=
          mul_le_mul_of_nonneg_left (F.upper_le α₂ x y) (by positivity)
      _ = F.lowerBound α₁ * ‖⟪x, y⟫_𝕜‖ := by field_simp [ne_of_gt hB₂]
      _ ≤ ‖F.fip α₁ x y‖ := F.lower_le α₁ x y
  · calc ‖F.fip α₁ x y‖
        ≤ F.upperBound α₁ * ‖⟪x, y⟫_𝕜‖ := F.upper_le α₁ x y
      _ = (F.upperBound α₁ / F.lowerBound α₂) * (F.lowerBound α₂ * ‖⟪x, y⟫_𝕜‖) := by
          field_simp [ne_of_gt hA₂]
      _ ≤ (F.upperBound α₁ / F.lowerBound α₂) * ‖F.fip α₂ x y‖ :=
          mul_le_mul_of_nonneg_left (F.lower_le α₂ x y) (by positivity)

end SimpleFuzzyInnerProduct

/-- Proposition 5.4: two-sided equivalence comparison between two fuzzy inner products `F₁`
(bounds `A_α, B_α`) and `F₂` (bounds `M_α, N_α`) relative to the same classical inner product
on `X`: `(A_{α₁} / N_{α₂}) |⟪x, y⟫'_{α₂}| ≤ |⟪x, y⟫_{α₁}| ≤ (B_{α₁} / M_{α₂}) |⟪x, y⟫'_{α₂}|`. -/
theorem fuzzy_inner_two_sided_comparison {𝕜 : Type*} [RCLike 𝕜] {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
    (F₁ F₂ : SimpleFuzzyInnerProduct 𝕜 X)
    (α₁ α₂ : Set.Ioc (0 : ℝ) 1) (x y : X) :
    (F₁.lowerBound α₁ / F₂.upperBound α₂) * ‖F₂.fip α₂ x y‖ ≤ ‖F₁.fip α₁ x y‖ ∧
      ‖F₁.fip α₁ x y‖ ≤ (F₁.upperBound α₁ / F₂.lowerBound α₂) * ‖F₂.fip α₂ x y‖ := by
  have hA₁ : 0 < F₁.lowerBound α₁ := F₁.lowerBound_pos α₁
  have hB₁ : 0 < F₁.upperBound α₁ := F₁.upperBound_pos α₁
  have hM₂ : 0 < F₂.lowerBound α₂ := F₂.lowerBound_pos α₂
  have hN₂ : 0 < F₂.upperBound α₂ := F₂.upperBound_pos α₂
  refine ⟨?_, ?_⟩
  · calc (F₁.lowerBound α₁ / F₂.upperBound α₂) * ‖F₂.fip α₂ x y‖
        ≤ (F₁.lowerBound α₁ / F₂.upperBound α₂) * (F₂.upperBound α₂ * ‖⟪x, y⟫_𝕜‖) :=
          mul_le_mul_of_nonneg_left (F₂.upper_le α₂ x y) (by positivity)
      _ = F₁.lowerBound α₁ * ‖⟪x, y⟫_𝕜‖ := by field_simp [ne_of_gt hN₂]
      _ ≤ ‖F₁.fip α₁ x y‖ := F₁.lower_le α₁ x y
  · calc ‖F₁.fip α₁ x y‖
        ≤ F₁.upperBound α₁ * ‖⟪x, y⟫_𝕜‖ := F₁.upper_le α₁ x y
      _ = (F₁.upperBound α₁ / F₂.lowerBound α₂) * (F₂.lowerBound α₂ * ‖⟪x, y⟫_𝕜‖) := by
          field_simp [ne_of_gt hM₂]
      _ ≤ (F₁.upperBound α₁ / F₂.lowerBound α₂) * ‖F₂.fip α₂ x y‖ :=
          mul_le_mul_of_nonneg_left (F₂.lower_le α₂ x y) (by positivity)

/-- Proposition 5.5: two-sided equivalence comparison between two fuzzy norms `N₁`
(bounds `C_α, D_α`) and `N₂` (bounds `M_α, N_α`) relative to the same classical norm on `X`:
`(C_{α₁} / N_{α₂}) |‖x‖'_{α₂}| ≤ |‖x‖_{α₁}| ≤ (D_{α₁} / M_{α₂}) |‖x‖'_{α₂}|`. -/
theorem fuzzy_norm_two_sided_comparison {𝕜 : Type*} [RCLike 𝕜] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (N₁ N₂ : SimpleFuzzyNorm 𝕜 X)
    (α₁ α₂ : Set.Ioc (0 : ℝ) 1) (x : X) :
    (N₁.lowerBound α₁ / N₂.upperBound α₂) * ‖N₂.fnorm α₂ x‖ ≤ ‖N₁.fnorm α₁ x‖ ∧
      ‖N₁.fnorm α₁ x‖ ≤ (N₁.upperBound α₁ / N₂.lowerBound α₂) * ‖N₂.fnorm α₂ x‖ := by
  have hC₁ : 0 < N₁.lowerBound α₁ := N₁.lowerBound_pos α₁
  have hD₁ : 0 < N₁.upperBound α₁ := N₁.upperBound_pos α₁
  have hM₂ : 0 < N₂.lowerBound α₂ := N₂.lowerBound_pos α₂
  have hN₂ : 0 < N₂.upperBound α₂ := N₂.upperBound_pos α₂
  refine ⟨?_, ?_⟩
  · calc (N₁.lowerBound α₁ / N₂.upperBound α₂) * ‖N₂.fnorm α₂ x‖
        ≤ (N₁.lowerBound α₁ / N₂.upperBound α₂) * (N₂.upperBound α₂ * ‖x‖) :=
          mul_le_mul_of_nonneg_left (N₂.upper_le α₂ x) (by positivity)
      _ = N₁.lowerBound α₁ * ‖x‖ := by field_simp [ne_of_gt hN₂]
      _ ≤ ‖N₁.fnorm α₁ x‖ := N₁.lower_le α₁ x
  · calc ‖N₁.fnorm α₁ x‖
        ≤ N₁.upperBound α₁ * ‖x‖ := N₁.upper_le α₁ x
      _ = (N₁.upperBound α₁ / N₂.lowerBound α₂) * (N₂.lowerBound α₂ * ‖x‖) := by
          field_simp [ne_of_gt hM₂]
      _ ≤ (N₁.upperBound α₁ / N₂.lowerBound α₂) * ‖N₂.fnorm α₂ x‖ :=
          mul_le_mul_of_nonneg_left (N₂.lower_le α₂ x) (by positivity)

private def tentMembership : FuzzyNumber :=
  fun t : ℝ ↦ ⟨max 0 (min 1 (1 - |t|)), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma tentMembership_zero : (tentMembership 0).1 = 1 := by
  simp [tentMembership]

private lemma tentMembership_one_add_iff (α : Set.Ioc (0 : ℝ) 1) {r : ℝ} (hr : 0 ≤ r) :
    ‖((1 + r : ℝ) : ℂ)‖ ∈ levelSet tentMembership α ↔
      ‖((1 + r : ℝ) : ℂ)‖ ∈ orderedInterval (1 * r) (1 * r) := by
  have h1 : (tentMembership (1 + r)).1 = 0 := by
    simp only [tentMembership, abs_of_nonneg (by linarith : 0 ≤ 1 + r)]
    exact max_eq_left (min_le_of_right_le (by linarith))
  simp only [mem_levelSet_iff, orderedInterval_self, Set.mem_singleton_iff, Complex.norm_real,
    Real.norm_eq_abs, one_mul, abs_of_nonneg (by linarith : 0 ≤ 1 + r), h1]
  exact ⟨fun h ↦ absurd h (not_le_of_gt α.2.1), fun h ↦ by linarith⟩

/-- Proposition 5.4 in the `⇔`-regime (`eq:fuzzyinerproduct-simple2` and
`def:fuzzy-inner-equivalence`): when `F₁` satisfies the simplified two-sided bounds and `F₂` is a
general `FuzzyInnerProduct` with coinciding underlying inner products, ordered bounds
`M_α ≤ N_α`, and `α₂`-level membership `‖F₂.fip α₂ x y‖ ∈ levelSet F₂.membership α₂`,
`(A_{α₁} / N_{α₂}) |⟪x, y⟫'_{α₂}| ≤ |⟪x, y⟫_{α₁}| ≤ (B_{α₁} / M_{α₂}) |⟪x, y⟫'_{α₂}|`. -/
theorem fuzzy_inner_two_sided_comparison_of_levelMembership {𝕜 : Type*} [RCLike 𝕜] {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
    (F₁ : SimpleFuzzyInnerProduct 𝕜 X) (F₂ : FuzzyInnerProduct 𝕜 X)
    (hInner : ∀ u v : X, ‖@inner 𝕜 X F₂.secondInner.toInner u v‖ = ‖⟪u, v⟫_𝕜‖)
    (hle : ∀ α : Set.Ioc (0 : ℝ) 1, F₂.lowerBound α ≤ F₂.upperBound α)
    (α₁ α₂ : Set.Ioc (0 : ℝ) 1) (x y : X)
    (hmem₂ : ‖F₂.fip α₂ x y‖ ∈ levelSet F₂.membership α₂) :
    (F₁.lowerBound α₁ / F₂.upperBound α₂) * ‖F₂.fip α₂ x y‖ ≤ ‖F₁.fip α₁ x y‖ ∧
      ‖F₁.fip α₁ x y‖ ≤ (F₁.upperBound α₁ / F₂.lowerBound α₂) * ‖F₂.fip α₂ x y‖ := by
  have h₂ := (F₂.membership_iff α₂ x y).mp hmem₂
  rw [hInner x y, mem_orderedInterval_iff,
    min_eq_left (mul_le_mul_of_nonneg_right (hle α₂) (norm_nonneg _)),
    max_eq_right (mul_le_mul_of_nonneg_right (hle α₂) (norm_nonneg _))] at h₂
  have hM₂ : 0 < F₂.lowerBound α₂ := F₂.lowerBound_pos α₂
  have hN₂ : 0 < F₂.upperBound α₂ := F₂.upperBound_pos α₂
  refine ⟨?_, ?_⟩
  · calc (F₁.lowerBound α₁ / F₂.upperBound α₂) * ‖F₂.fip α₂ x y‖
        ≤ (F₁.lowerBound α₁ / F₂.upperBound α₂) * (F₂.upperBound α₂ * ‖⟪x, y⟫_𝕜‖) :=
          mul_le_mul_of_nonneg_left h₂.2 (div_nonneg (F₁.lowerBound_pos α₁).le hN₂.le)
      _ = F₁.lowerBound α₁ * ‖⟪x, y⟫_𝕜‖ := by field_simp [ne_of_gt hN₂]
      _ ≤ ‖F₁.fip α₁ x y‖ := F₁.lower_le α₁ x y
  · calc ‖F₁.fip α₁ x y‖
        ≤ F₁.upperBound α₁ * ‖⟪x, y⟫_𝕜‖ := F₁.upper_le α₁ x y
      _ = (F₁.upperBound α₁ / F₂.lowerBound α₂) * (F₂.lowerBound α₂ * ‖⟪x, y⟫_𝕜‖) := by
          field_simp [ne_of_gt hM₂]
      _ ≤ (F₁.upperBound α₁ / F₂.lowerBound α₂) * ‖F₂.fip α₂ x y‖ :=
          mul_le_mul_of_nonneg_left h₂.1 (div_nonneg (F₁.upperBound_pos α₁).le hM₂.le)

/-- Counterexample showing that Proposition 5.4 fails without `hmem₂`, even when `F₂` has
coinciding underlying inner products, unit bounds, and a normal fuzzy number
(`(F₂.membership 0).1 = 1`). -/
theorem fuzzy_inner_two_sided_comparison_not_without_level_mem :
    ∃ (F₁ : SimpleFuzzyInnerProduct ℂ (EuclideanSpace ℂ (Fin 2)))
      (F₂ : FuzzyInnerProduct ℂ (EuclideanSpace ℂ (Fin 2)))
      (α₁ α₂ : Set.Ioc (0 : ℝ) 1),
      (∀ u v : EuclideanSpace ℂ (Fin 2),
        ‖@inner ℂ (EuclideanSpace ℂ (Fin 2)) F₂.secondInner.toInner u v‖ = ‖⟪u, v⟫_ℂ‖) ∧
      (∀ α : Set.Ioc (0 : ℝ) 1, F₂.lowerBound α ≤ F₂.upperBound α) ∧
      (F₂.membership 0).1 = 1 ∧
      ‖F₁.fip α₁ 0 0‖ < (F₁.lowerBound α₁ / F₂.upperBound α₂) * ‖F₂.fip α₂ 0 0‖ := by
  let F₁ : SimpleFuzzyInnerProduct ℂ (EuclideanSpace ℂ (Fin 2)) :=
    { fip := fun _ u v ↦ ⟪u, v⟫_ℂ
      lowerBound := fun _ ↦ 1, upperBound := fun _ ↦ 1
      lowerBound_pos := fun _ ↦ zero_lt_one, lower_le_upper := fun _ ↦ le_rfl
      lower_le := fun _ _ _ ↦ by simp, upper_le := fun _ _ _ ↦ by simp }
  let F₂ : FuzzyInnerProduct ℂ (EuclideanSpace ℂ (Fin 2)) :=
    { fip := fun _ u v ↦ ((1 + ‖⟪u, v⟫_ℂ‖ : ℝ) : ℂ)
      membership := tentMembership
      lowerBound := fun _ ↦ 1, upperBound := fun _ ↦ 1
      lowerBound_pos := fun _ ↦ zero_lt_one, upperBound_pos := fun _ ↦ zero_lt_one
      secondNormed := inferInstance, secondInner := inferInstance
      second_add_eq := fun _ _ ↦ rfl, second_smul_eq := fun _ _ ↦ rfl
      membership_iff := fun α _ _ ↦ tentMembership_one_add_iff α (norm_nonneg _) }
  let α : Set.Ioc (0 : ℝ) 1 := ⟨1, zero_lt_one, le_rfl⟩
  refine ⟨F₁, F₂, α, α, fun _ _ ↦ rfl, fun _ ↦ le_rfl, tentMembership_zero, ?_⟩
  simp [F₁, F₂]

private lemma fuzzyNorm_bounds_of_levelMembership {𝕜 : Type*} [RCLike 𝕜] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (N : FuzzyNorm 𝕜 X) (hNorm : ∀ u : X, @norm X N.secondNormed.toNorm u = ‖u‖)
    (hle : ∀ α : Set.Ioc (0 : ℝ) 1, N.lowerBound α ≤ N.upperBound α)
    (α : Set.Ioc (0 : ℝ) 1) (x : X) (hmem : ‖N.fnorm α x‖ ∈ levelSet N.membership α) :
    N.lowerBound α * ‖x‖ ≤ ‖N.fnorm α x‖ ∧ ‖N.fnorm α x‖ ≤ N.upperBound α * ‖x‖ := by
  have h := (N.membership_iff α x).mp hmem
  rw [hNorm x, mem_orderedInterval_iff,
    min_eq_left (mul_le_mul_of_nonneg_right (hle α) (norm_nonneg _)),
    max_eq_right (mul_le_mul_of_nonneg_right (hle α) (norm_nonneg _))] at h
  exact h

/-- Proposition 5.5 in the `⇔`-regime (`eq:fuzzynorm-simple1`): two-sided comparison between
two `FuzzyNorm` triples `N₁` and `N₂` with coinciding underlying norms, ordered bounds, and
level memberships at `α₁` and `α₂`. -/
theorem fuzzy_norm_two_sided_comparison_of_levelMembership {𝕜 : Type*} [RCLike 𝕜] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (N₁ N₂ : FuzzyNorm 𝕜 X)
    (hNorm₁ : ∀ u : X, @norm X N₁.secondNormed.toNorm u = ‖u‖)
    (hNorm₂ : ∀ u : X, @norm X N₂.secondNormed.toNorm u = ‖u‖)
    (hle₁ : ∀ α : Set.Ioc (0 : ℝ) 1, N₁.lowerBound α ≤ N₁.upperBound α)
    (hle₂ : ∀ α : Set.Ioc (0 : ℝ) 1, N₂.lowerBound α ≤ N₂.upperBound α)
    (α₁ α₂ : Set.Ioc (0 : ℝ) 1) (x : X)
    (hmem₁ : ‖N₁.fnorm α₁ x‖ ∈ levelSet N₁.membership α₁)
    (hmem₂ : ‖N₂.fnorm α₂ x‖ ∈ levelSet N₂.membership α₂) :
    (N₁.lowerBound α₁ / N₂.upperBound α₂) * ‖N₂.fnorm α₂ x‖ ≤ ‖N₁.fnorm α₁ x‖ ∧
      ‖N₁.fnorm α₁ x‖ ≤ (N₁.upperBound α₁ / N₂.lowerBound α₂) * ‖N₂.fnorm α₂ x‖ := by
  have h₁ := fuzzyNorm_bounds_of_levelMembership N₁ hNorm₁ hle₁ α₁ x hmem₁
  have h₂ := fuzzyNorm_bounds_of_levelMembership N₂ hNorm₂ hle₂ α₂ x hmem₂
  have hM₂ : 0 < N₂.lowerBound α₂ := N₂.lowerBound_pos α₂
  have hN₂ : 0 < N₂.upperBound α₂ := N₂.upperBound_pos α₂
  refine ⟨?_, ?_⟩
  · calc (N₁.lowerBound α₁ / N₂.upperBound α₂) * ‖N₂.fnorm α₂ x‖
        ≤ (N₁.lowerBound α₁ / N₂.upperBound α₂) * (N₂.upperBound α₂ * ‖x‖) :=
          mul_le_mul_of_nonneg_left h₂.2 (div_nonneg (N₁.lowerBound_pos α₁).le hN₂.le)
      _ = N₁.lowerBound α₁ * ‖x‖ := by field_simp [ne_of_gt hN₂]
      _ ≤ ‖N₁.fnorm α₁ x‖ := h₁.1
  · calc ‖N₁.fnorm α₁ x‖
        ≤ N₁.upperBound α₁ * ‖x‖ := h₁.2
      _ = (N₁.upperBound α₁ / N₂.lowerBound α₂) * (N₂.lowerBound α₂ * ‖x‖) := by
          field_simp [ne_of_gt hM₂]
      _ ≤ (N₁.upperBound α₁ / N₂.lowerBound α₂) * ‖N₂.fnorm α₂ x‖ :=
          mul_le_mul_of_nonneg_left h₂.1 (div_nonneg (N₁.upperBound_pos α₁).le hM₂.le)

/-- Counterexample showing that Proposition 5.5 fails without `hmem₁, hmem₂`, even when `N₁, N₂`
have coinciding underlying norms, unit bounds, and normal fuzzy numbers
(`(N₁.membership 0).1 = 1` and `(N₂.membership 0).1 = 1`). -/
theorem fuzzy_norm_two_sided_comparison_not_without_level_mem :
    ∃ (N₁ N₂ : FuzzyNorm ℂ (EuclideanSpace ℂ (Fin 2)))
      (α₁ α₂ : Set.Ioc (0 : ℝ) 1) (x : EuclideanSpace ℂ (Fin 2)),
      (∀ u : EuclideanSpace ℂ (Fin 2), @norm _ N₁.secondNormed.toNorm u = ‖u‖) ∧
      (∀ u : EuclideanSpace ℂ (Fin 2), @norm _ N₂.secondNormed.toNorm u = ‖u‖) ∧
      (∀ α : Set.Ioc (0 : ℝ) 1, N₁.lowerBound α ≤ N₁.upperBound α) ∧
      (∀ α : Set.Ioc (0 : ℝ) 1, N₂.lowerBound α ≤ N₂.upperBound α) ∧
      (N₁.membership 0).1 = 1 ∧ (N₂.membership 0).1 = 1 ∧
      ‖N₁.fnorm α₁ x‖ < (N₁.lowerBound α₁ / N₂.upperBound α₂) * ‖N₂.fnorm α₂ x‖ := by
  let N₁ : FuzzyNorm ℂ (EuclideanSpace ℂ (Fin 2)) :=
    { fnorm := fun _ u ↦ if u = 0 then 0 else ((1 + ‖u‖ : ℝ) : ℂ)
      membership := tentMembership
      lowerBound := fun _ ↦ 1, upperBound := fun _ ↦ 1
      lowerBound_pos := fun _ ↦ zero_lt_one, upperBound_pos := fun _ ↦ zero_lt_one
      secondNormed := inferInstance, secondNormedSpace := inferInstance
      second_add_eq := fun _ _ ↦ rfl, second_smul_eq := fun _ _ ↦ rfl
      membership_iff := fun α u ↦ by
        by_cases hu : u = 0
        · simp [hu, mem_levelSet_iff, tentMembership_zero, α.2.2]
        · simp only [hu, ↓reduceIte]; exact tentMembership_one_add_iff α (norm_nonneg u) }
  let N₂ : FuzzyNorm ℂ (EuclideanSpace ℂ (Fin 2)) :=
    { fnorm := fun _ u ↦ ((1 + ‖u‖ : ℝ) : ℂ)
      membership := tentMembership
      lowerBound := fun _ ↦ 1, upperBound := fun _ ↦ 1
      lowerBound_pos := fun _ ↦ zero_lt_one, upperBound_pos := fun _ ↦ zero_lt_one
      secondNormed := inferInstance, secondNormedSpace := inferInstance
      second_add_eq := fun _ _ ↦ rfl, second_smul_eq := fun _ _ ↦ rfl
      membership_iff := fun α u ↦ tentMembership_one_add_iff α (norm_nonneg u) }
  let α : Set.Ioc (0 : ℝ) 1 := ⟨1, zero_lt_one, le_rfl⟩
  refine ⟨N₁, N₂, α, α, 0, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl,
    tentMembership_zero, tentMembership_zero, ?_⟩
  simp [N₁, N₂]

/-- Corollary 5.4 in the `⇔`-regime (`eq:fuzzynorm-simple1`): level comparison for a single
`FuzzyNorm` triple across `α₁, α₂ ∈ (0, 1]` under `α`-level membership at both levels. -/
theorem FuzzyNorm.level_comparison_of_levelMembership {𝕜 : Type*} [RCLike 𝕜] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (N : FuzzyNorm 𝕜 X)
    (hNorm : ∀ u : X, @norm X N.secondNormed.toNorm u = ‖u‖)
    (hle : ∀ α : Set.Ioc (0 : ℝ) 1, N.lowerBound α ≤ N.upperBound α)
    (α₁ α₂ : Set.Ioc (0 : ℝ) 1) (x : X)
    (hmem₁ : ‖N.fnorm α₁ x‖ ∈ levelSet N.membership α₁)
    (hmem₂ : ‖N.fnorm α₂ x‖ ∈ levelSet N.membership α₂) :
    (N.lowerBound α₁ / N.upperBound α₂) * ‖N.fnorm α₂ x‖ ≤ ‖N.fnorm α₁ x‖ ∧
      ‖N.fnorm α₁ x‖ ≤ (N.upperBound α₁ / N.lowerBound α₂) * ‖N.fnorm α₂ x‖ :=
  fuzzy_norm_two_sided_comparison_of_levelMembership N N hNorm hNorm hle hle α₁ α₂ x hmem₁ hmem₂

/-- Counterexample showing that Corollary 5.4 fails without `α`-level membership, even when `N`
has coinciding underlying norms, unit bounds, and a normal fuzzy number
(`(N.membership 0).1 = 1`). -/
theorem fuzzy_norm_level_comparison_not_without_level_mem :
    ∃ (N : FuzzyNorm ℂ (EuclideanSpace ℂ (Fin 2)))
      (α₁ α₂ : Set.Ioc (0 : ℝ) 1) (x : EuclideanSpace ℂ (Fin 2)),
      (∀ u : EuclideanSpace ℂ (Fin 2), @norm _ N.secondNormed.toNorm u = ‖u‖) ∧
      (∀ α : Set.Ioc (0 : ℝ) 1, N.lowerBound α ≤ N.upperBound α) ∧
      (N.membership 0).1 = 1 ∧
      (N.upperBound α₁ / N.lowerBound α₂) * ‖N.fnorm α₂ x‖ < ‖N.fnorm α₁ x‖ := by
  let N : FuzzyNorm ℂ (EuclideanSpace ℂ (Fin 2)) :=
    { fnorm := fun α u ↦
        if α.1 = 1 then ((2 + ‖u‖ : ℝ) : ℂ) else if u = 0 then 0 else ((2 + ‖u‖ : ℝ) : ℂ)
      membership := fun t : ℝ ↦ if t = 0 then 1 else 0
      lowerBound := fun _ ↦ 1, upperBound := fun _ ↦ 1
      lowerBound_pos := fun _ ↦ zero_lt_one, upperBound_pos := fun _ ↦ zero_lt_one
      secondNormed := inferInstance, secondNormedSpace := inferInstance
      second_add_eq := fun _ _ ↦ rfl, second_smul_eq := fun _ _ ↦ rfl
      membership_iff := fun α u ↦ by
        have hpos : 0 < 2 + ‖u‖ := by positivity
        have hne : 2 + ‖u‖ ≠ 0 := ne_of_gt hpos
        split_ifs with hα hu
        · simp only [mem_levelSet_iff, orderedInterval_self, Set.mem_singleton_iff,
            Complex.norm_real, Real.norm_eq_abs, one_mul, abs_of_pos hpos, hne, ↓reduceIte]
          exact ⟨fun h ↦ absurd h (not_le_of_gt α.2.1), fun h ↦ by linarith⟩
        · simp [hu, mem_levelSet_iff, α.2.2]
        · simp only [mem_levelSet_iff, orderedInterval_self, Set.mem_singleton_iff,
            Complex.norm_real, Real.norm_eq_abs, one_mul, abs_of_pos hpos, hne, ↓reduceIte]
          exact ⟨fun h ↦ absurd h (not_le_of_gt α.2.1), fun h ↦ by linarith⟩ }
  let α₁ : Set.Ioc (0 : ℝ) 1 := ⟨1, zero_lt_one, le_rfl⟩
  let α₂ : Set.Ioc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  refine ⟨N, α₁, α₂, 0, fun _ ↦ rfl, fun _ ↦ le_rfl, by simp [N], by simp [N, α₁, α₂]⟩

/-- Counterexample showing that Corollary 5.2(1) (`ASLY.tex`, line 936) requires `|k|` rather than
signed `k` on the right-hand side: for `k = -1 < 0`, `x = 1 ≠ 0`, and every `L ≥ 1`,
`k * L * |‖x‖_α| < |‖k x‖_α|`, so no uniform constant `L ≥ 1` satisfies the signed inequality. -/
theorem corollary_5_6_signed_scalar_counterexample :
    let N : SimpleFuzzyNorm ℝ ℝ := {
      fnorm := fun _ x ↦ (x : ℂ)
      lowerBound := fun _ ↦ 1, upperBound := fun _ ↦ 1
      lowerBound_pos := fun _ ↦ zero_lt_one, lower_le_upper := fun _ ↦ le_rfl
      lower_le := fun _ x ↦ by simp, upper_le := fun _ x ↦ by simp
    }
    let α : Set.Ioc (0 : ℝ) 1 := ⟨1, zero_lt_one, le_rfl⟩
    let k : ℝ := -1
    let x : ℝ := 1
    (∀ L : ℝ, 1 ≤ L → k * L * ‖N.fnorm α x‖ < ‖N.fnorm α (k • x)‖) ∧
      ¬ ∃ L : ℝ, 1 ≤ L ∧
        ∀ (α' : Set.Ioc (0 : ℝ) 1) (k' : ℝ) (x' : ℝ),
          (k' / L) * ‖N.fnorm α' x'‖ ≤ ‖N.fnorm α' (k' • x')‖ ∧
            ‖N.fnorm α' (k' • x')‖ ≤ k' * L * ‖N.fnorm α' x'‖ := by
  intro N α k x
  have hlt : ∀ L : ℝ, 1 ≤ L → k * L * ‖N.fnorm α x‖ < ‖N.fnorm α (k • x)‖ := fun L hL ↦ by
    rw [show ‖N.fnorm α x‖ = 1 by simp [N, x], show ‖N.fnorm α (k • x)‖ = 1 by simp [N, k, x]]
    dsimp only [k]; linarith
  refine ⟨hlt, fun ⟨L, hL, hbound⟩ ↦ absurd (hbound α k x).2 (not_le_of_gt (hlt L hL))⟩

end Papers.arxiv_2512_22253
