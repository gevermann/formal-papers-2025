module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Pavlina K. Jordanova and Evelina Veleva,
"IAPO estimators in Exponentiated Fréchet case", arXiv:2506.12743 (v1),
https://arxiv.org/abs/2506.12743v1. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Probability.Cdf.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Theoretical Asymmetric `p`-Fences and Outside-Value Probabilities

This module formalizes the general distribution-level theory of asymmetric right and left
`p`-fences and probabilities for asymmetric `p`-outside values from Section 1 (and the
location-scale invariance properties from Sections 2 and 5) of Pavlina K. Jordanova and
Evelina Veleva, *IAPO estimators in Exponentiated Fréchet case* (`arXiv:2506.12743v1`):

1. **Theoretical asymmetric right and left `p`-fences**: `Papers.arxiv_2506_12743.asymRightFence`
   and `Papers.arxiv_2506_12743.asymLeftFence` defined directly on Borel measures `μ : Measure ℝ`
   via `MeasureTheory.Measure.quantile`, together with their equivalent algebraic forms, functional
   bridges via `ProbabilityTheory.genInvCdf (cdf μ)`, median boundary identities at `p = 1 / 2`,
   ordering relative to the median on `Set.Ioc 0 (1 / 2)`, monotonicity/antitonicity, and strict
   monotonicity/antitonicity for atomless probability laws.
2. **Probabilities for asymmetric right and left `p`-outside values**:
   `Papers.arxiv_2506_12743.asymRightOutsideProb` and
   `Papers.arxiv_2506_12743.asymLeftOutsideProb`, their cumulative distribution function
   representations, random-variable pushforward bridges, bounds in `[0, 1 / 2]` on `Set.Ioc 0 (1 /
   2)`, exact value `1 / 2` at `p = 1 / 2` for continuous cumulative distribution functions, and
   monotonicity on `Set.Ioc 0 (1 / 2)`.
3. **Coincidence with symmetric `p`-fences for symmetric continuous laws**:
   `Papers.arxiv_2506_12743.symRightFence` and `Papers.arxiv_2506_12743.symRightOutsideProb`,
   algebraic coincidence under quantile symmetry `μ.quantile (1 - p) + μ.quantile p = 2 * μ.quantile
   (1 / 2)`, proof of quantile antisymmetry for negation-invariant laws with continuous strictly
   increasing cumulative distribution functions, and concrete instantiation on `gaussianReal 0 1`.
4. **Positive affine (location-scale) equivariance and invariance**: positive affine equivariance
   of quantiles and asymmetric `p`-fences under `x ↦ m + σ * x` (`0 < σ`), and location-scale
   invariance of asymmetric right and left `p`-outside probabilities on `Set.Ioc 0 (1 / 2)`.

## Main declarations

* `Papers.arxiv_2506_12743.asymRightFence`, `Papers.arxiv_2506_12743.asymLeftFence`: theoretical
  asymmetric right and left `p`-fences of a real measure `μ`.
* `Papers.arxiv_2506_12743.asymRightOutsideProb`, `Papers.arxiv_2506_12743.asymLeftOutsideProb`:
  probabilities for asymmetric right and left `p`-outside values.
* `Papers.arxiv_2506_12743.symRightFence`, `Papers.arxiv_2506_12743.symRightOutsideProb`:
  symmetric right `p`-fence and right `p`-outside probability, coinciding with their asymmetric
  counterparts on symmetric continuous strictly increasing laws such as `gaussianReal 0 1`.
* `Papers.arxiv_2506_12743.asymRightFence_map_add_mul`,
  `Papers.arxiv_2506_12743.asymLeftFence_map_add_mul`,
  `Papers.arxiv_2506_12743.asymRightOutsideProb_map_add_mul`,
  `Papers.arxiv_2506_12743.asymLeftOutsideProb_map_add_mul`: positive affine equivariance of
  asymmetric fences and location-scale invariance of outside-value probabilities.

## Source correspondence

* `\label{aRF}` and `\label{aLF}` in `AMEE2025ArXiv.tex`
  (`arXiv:2506.12743v1`, Section 1, lines 44–57):
  `Papers.arxiv_2506_12743.asymRightFence`, `Papers.arxiv_2506_12743.asymRightFence_def`,
  `Papers.arxiv_2506_12743.asymRightFence_zero`,
  `Papers.arxiv_2506_12743.asymRightFence_eq_sub`,
  `Papers.arxiv_2506_12743.asymRightFence_eq_median_add`,
  `Papers.arxiv_2506_12743.asymRightFence_eq_genInvCdf`,
  `Papers.arxiv_2506_12743.asymLeftFence`, `Papers.arxiv_2506_12743.asymLeftFence_def`,
  `Papers.arxiv_2506_12743.asymLeftFence_zero`, `Papers.arxiv_2506_12743.asymLeftFence_eq_sub`,
  `Papers.arxiv_2506_12743.asymLeftFence_eq_median_sub`,
  `Papers.arxiv_2506_12743.asymLeftFence_eq_genInvCdf`,
  `Papers.arxiv_2506_12743.asymRightFence_one_half`,
  `Papers.arxiv_2506_12743.asymLeftFence_one_half`,
  `Papers.arxiv_2506_12743.quantile_one_half_le_asymRightFence`,
  `Papers.arxiv_2506_12743.asymLeftFence_le_quantile_one_half`,
  `Papers.arxiv_2506_12743.asymLeftFence_le_asymRightFence`,
  `Papers.arxiv_2506_12743.antitoneOn_asymRightFence`,
  `Papers.arxiv_2506_12743.monotoneOn_asymLeftFence`,
  `Papers.arxiv_2506_12743.strictAntiOn_asymRightFence`,
  `Papers.arxiv_2506_12743.strictMonoOn_asymLeftFence`.
* `\label{PaRP}` and `\label{PaLP}` in `AMEE2025ArXiv.tex`
  (`arXiv:2506.12743v1`, Section 1, lines 40–52, and Section 4, line 230):
  `Papers.arxiv_2506_12743.asymRightOutsideProb`,
  `Papers.arxiv_2506_12743.asymRightOutsideProb_def`,
  `Papers.arxiv_2506_12743.asymRightOutsideProb_zero`,
  `Papers.arxiv_2506_12743.asymRightOutsideProb_eq_one_sub_cdf`,
  `Papers.arxiv_2506_12743.asymRightOutsideProb_map`,
  `Papers.arxiv_2506_12743.asymRightOutsideProb_nonneg`,
  `Papers.arxiv_2506_12743.asymRightOutsideProb_le_one_half`,
  `Papers.arxiv_2506_12743.asymRightOutsideProb_one_half`,
  `Papers.arxiv_2506_12743.monotoneOn_asymRightOutsideProb`,
  `Papers.arxiv_2506_12743.asymLeftOutsideProb`,
  `Papers.arxiv_2506_12743.asymLeftOutsideProb_def`,
  `Papers.arxiv_2506_12743.asymLeftOutsideProb_zero`,
  `Papers.arxiv_2506_12743.asymLeftOutsideProb_eq_cdf_of_continuous`,
  `Papers.arxiv_2506_12743.asymLeftOutsideProb_map`,
  `Papers.arxiv_2506_12743.asymLeftOutsideProb_nonneg`,
  `Papers.arxiv_2506_12743.asymLeftOutsideProb_le_one_half`,
  `Papers.arxiv_2506_12743.asymLeftOutsideProb_one_half`,
  `Papers.arxiv_2506_12743.monotoneOn_asymLeftOutsideProb`.
* Symmetric-law coincidence remark following `\label{aRF}` in
  `AMEE2025ArXiv.tex` (`arXiv:2506.12743v1`, Section 1, line 48):
  `Papers.arxiv_2506_12743.symRightFence`, `Papers.arxiv_2506_12743.symRightFence_def`,
  `Papers.arxiv_2506_12743.symRightFence_zero`, `Papers.arxiv_2506_12743.symRightOutsideProb`,
  `Papers.arxiv_2506_12743.symRightOutsideProb_def`,
  `Papers.arxiv_2506_12743.symRightOutsideProb_zero`,
  `Papers.arxiv_2506_12743.asymRightFence_eq_symRightFence_of_quantile_add`,
  `Papers.arxiv_2506_12743.asymRightOutsideProb_eq_symRightOutsideProb_of_quantile_add`,
  `Papers.arxiv_2506_12743.quantile_one_half_eq_zero_of_isNegInvariant`,
  `Papers.arxiv_2506_12743.quantile_one_sub_add_quantile_eq_zero_of_isNegInvariant`,
  `Papers.arxiv_2506_12743.asymRightFence_eq_symRightFence_of_isNegInvariant`,
  `Papers.arxiv_2506_12743.asymRightOutsideProb_eq_symRightOutsideProb_of_isNegInvariant`,
  `Papers.arxiv_2506_12743.asymRightFence_gaussianReal_eq_symRightFence`,
  `Papers.arxiv_2506_12743.asymRightOutsideProb_gaussianReal_eq_symRightOutsideProb`.
* Location-scale invariance remarks in `AMEE2025ArXiv.tex`
  (`arXiv:2506.12743v1`, Section 2, line 68, and Section 5, line 276):
  `Papers.arxiv_2506_12743.quantile_map_add_mul`,
  `Papers.arxiv_2506_12743.asymRightFence_map_add_mul`,
  `Papers.arxiv_2506_12743.asymLeftFence_map_add_mul`,
  `Papers.arxiv_2506_12743.asymRightOutsideProb_map_add_mul`,
  `Papers.arxiv_2506_12743.asymLeftOutsideProb_map_add_mul`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace Papers.arxiv_2506_12743

open ProbabilityTheory

/-! ### Private interval and coefficient helpers -/

private lemma mem_Ioo_one_half : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 :=
  ⟨by norm_num, by norm_num⟩

private lemma mem_Ioo_of_mem_Ioc {p : ℝ} (hp : p ∈ Set.Ioc 0 (1 / 2)) : p ∈ Set.Ioo 0 1 :=
  ⟨hp.1, hp.2.trans_lt (by norm_num)⟩

private lemma mem_Ioo_one_sub_of_mem_Ioc {p : ℝ} (hp : p ∈ Set.Ioc 0 (1 / 2)) :
    1 - p ∈ Set.Ioo 0 1 :=
  ⟨by linarith [hp.2], by linarith [hp.1]⟩

private lemma two_sub_div_pos_of_mem_Ioc {p : ℝ} (hp : p ∈ Set.Ioc 0 (1 / 2)) :
    0 < (2 - p) / p :=
  div_pos (by linarith [hp.2]) hp.1

private lemma two_sub_div_le_of_le {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp : p₁ ≤ p₂) :
    (2 - p₂) / p₂ ≤ (2 - p₁) / p₁ := by
  have hp₂ : 0 < p₂ := hp₁.trans_le hp
  have hdiv : 2 / p₂ ≤ 2 / p₁ := div_le_div_of_nonneg_left zero_le_two hp₁ hp
  have h1 : (2 - p₁) / p₁ = 2 / p₁ - 1 := by
    rw [sub_div, div_self hp₁.ne']
  have h2 : (2 - p₂) / p₂ = 2 / p₂ - 1 := by
    rw [sub_div, div_self hp₂.ne']
  linarith

/-! ### Theoretical asymmetric right and left `p`-fences -/

section AsymmetricFences

/-- Theoretical asymmetric right `p`-fence of a Borel measure `μ` on `ℝ`,
`μ.quantile (1 - p) + 2 * ((1 - p) / p) * (μ.quantile (1 - p) - μ.quantile (1 / 2))`. -/
def asymRightFence (μ : Measure ℝ) (p : ℝ) : ℝ :=
  μ.quantile (1 - p) + 2 * ((1 - p) / p) * (μ.quantile (1 - p) - μ.quantile (1 / 2))

/-- Explicit unfolding of `Papers.arxiv_2506_12743.asymRightFence`. -/
theorem asymRightFence_def (μ : Measure ℝ) (p : ℝ) :
    asymRightFence μ p =
      μ.quantile (1 - p) + 2 * ((1 - p) / p) * (μ.quantile (1 - p) - μ.quantile (1 / 2)) :=
  (rfl)

/-- On the zero measure, `Papers.arxiv_2506_12743.asymRightFence` vanishes identically. -/
@[simp, grind =]
theorem asymRightFence_zero (p : ℝ) : asymRightFence (0 : Measure ℝ) p = 0 := by
  simp [asymRightFence_def]

/-- Linear-combination form of `Papers.arxiv_2506_12743.asymRightFence` for `p ≠ 0`:
`((2 - p) / p) * μ.quantile (1 - p) - 2 * ((1 - p) / p) * μ.quantile (1 / 2)`. -/
theorem asymRightFence_eq_sub (μ : Measure ℝ) {p : ℝ} (hp : p ≠ 0) :
    asymRightFence μ p =
      ((2 - p) / p) * μ.quantile (1 - p) - 2 * ((1 - p) / p) * μ.quantile (1 / 2) := by
  rw [asymRightFence_def]
  field_simp [hp]
  ring

/-- Median-centered form of `Papers.arxiv_2506_12743.asymRightFence` for `p ≠ 0`:
`μ.quantile (1 / 2) + ((2 - p) / p) * (μ.quantile (1 - p) - μ.quantile (1 / 2))`. -/
theorem asymRightFence_eq_median_add (μ : Measure ℝ) {p : ℝ} (hp : p ≠ 0) :
    asymRightFence μ p =
      μ.quantile (1 / 2) + ((2 - p) / p) * (μ.quantile (1 - p) - μ.quantile (1 / 2)) := by
  rw [asymRightFence_def]
  field_simp [hp]
  ring

/-- Functional cumulative-distribution bridge expressing `Papers.arxiv_2506_12743.asymRightFence`
via `ProbabilityTheory.genInvCdf (cdf μ)`. -/
theorem asymRightFence_eq_genInvCdf (μ : Measure ℝ) (p : ℝ) :
    asymRightFence μ p =
      genInvCdf (cdf μ) (1 - p) +
        2 * ((1 - p) / p) * (genInvCdf (cdf μ) (1 - p) - genInvCdf (cdf μ) (1 / 2)) := by
  simp only [asymRightFence_def, genInvCdf_cdf]

/-- Theoretical asymmetric left `p`-fence of a Borel measure `μ` on `ℝ`,
`μ.quantile p - 2 * ((1 - p) / p) * (μ.quantile (1 / 2) - μ.quantile p)`. -/
def asymLeftFence (μ : Measure ℝ) (p : ℝ) : ℝ :=
  μ.quantile p - 2 * ((1 - p) / p) * (μ.quantile (1 / 2) - μ.quantile p)

/-- Explicit unfolding of `Papers.arxiv_2506_12743.asymLeftFence`. -/
theorem asymLeftFence_def (μ : Measure ℝ) (p : ℝ) :
    asymLeftFence μ p =
      μ.quantile p - 2 * ((1 - p) / p) * (μ.quantile (1 / 2) - μ.quantile p) :=
  (rfl)

/-- On the zero measure, `Papers.arxiv_2506_12743.asymLeftFence` vanishes identically. -/
@[simp, grind =]
theorem asymLeftFence_zero (p : ℝ) : asymLeftFence (0 : Measure ℝ) p = 0 := by
  simp [asymLeftFence_def]

/-- Linear-combination form of `Papers.arxiv_2506_12743.asymLeftFence` for `p ≠ 0`:
`((2 - p) / p) * μ.quantile p - 2 * ((1 - p) / p) * μ.quantile (1 / 2)`. -/
theorem asymLeftFence_eq_sub (μ : Measure ℝ) {p : ℝ} (hp : p ≠ 0) :
    asymLeftFence μ p =
      ((2 - p) / p) * μ.quantile p - 2 * ((1 - p) / p) * μ.quantile (1 / 2) := by
  rw [asymLeftFence_def]
  field_simp [hp]
  ring

/-- Median-centered form of `Papers.arxiv_2506_12743.asymLeftFence` for `p ≠ 0`:
`μ.quantile (1 / 2) - ((2 - p) / p) * (μ.quantile (1 / 2) - μ.quantile p)`. -/
theorem asymLeftFence_eq_median_sub (μ : Measure ℝ) {p : ℝ} (hp : p ≠ 0) :
    asymLeftFence μ p =
      μ.quantile (1 / 2) - ((2 - p) / p) * (μ.quantile (1 / 2) - μ.quantile p) := by
  rw [asymLeftFence_def]
  field_simp [hp]
  ring

/-- Functional cumulative-distribution bridge expressing `Papers.arxiv_2506_12743.asymLeftFence`
via `ProbabilityTheory.genInvCdf (cdf μ)`. -/
theorem asymLeftFence_eq_genInvCdf (μ : Measure ℝ) (p : ℝ) :
    asymLeftFence μ p =
      genInvCdf (cdf μ) p -
        2 * ((1 - p) / p) * (genInvCdf (cdf μ) (1 / 2) - genInvCdf (cdf μ) p) := by
  simp only [asymLeftFence_def, genInvCdf_cdf]

/-- At `p = 1 / 2`, the asymmetric right `p`-fence equals the median `μ.quantile (1 / 2)`. -/
theorem asymRightFence_one_half (μ : Measure ℝ) :
    asymRightFence μ (1 / 2) = μ.quantile (1 / 2) := by
  rw [asymRightFence_def]
  norm_num

/-- At `p = 1 / 2`, the asymmetric left `p`-fence equals the median `μ.quantile (1 / 2)`. -/
theorem asymLeftFence_one_half (μ : Measure ℝ) :
    asymLeftFence μ (1 / 2) = μ.quantile (1 / 2) := by
  rw [asymLeftFence_def]
  norm_num

/-- For `p ∈ (0, 1 / 2]`, the asymmetric right `p`-fence is at least the median
`μ.quantile (1 / 2)`. -/
theorem quantile_one_half_le_asymRightFence (μ : Measure ℝ) {p : ℝ}
    (hp : p ∈ Set.Ioc 0 (1 / 2)) :
    μ.quantile (1 / 2) ≤ asymRightFence μ p := by
  rw [asymRightFence_eq_median_add μ hp.1.ne']
  have hq : μ.quantile (1 / 2) ≤ μ.quantile (1 - p) :=
    μ.monotoneOn_quantile mem_Ioo_one_half (mem_Ioo_one_sub_of_mem_Ioc hp) (by linarith [hp.2])
  exact le_add_of_nonneg_right
    (mul_nonneg (two_sub_div_pos_of_mem_Ioc hp).le (sub_nonneg.mpr hq))

/-- For `p ∈ (0, 1 / 2]`, the asymmetric left `p`-fence is at most the median
`μ.quantile (1 / 2)`. -/
theorem asymLeftFence_le_quantile_one_half (μ : Measure ℝ) {p : ℝ}
    (hp : p ∈ Set.Ioc 0 (1 / 2)) :
    asymLeftFence μ p ≤ μ.quantile (1 / 2) := by
  rw [asymLeftFence_eq_median_sub μ hp.1.ne']
  have hq : μ.quantile p ≤ μ.quantile (1 / 2) :=
    μ.monotoneOn_quantile (mem_Ioo_of_mem_Ioc hp) mem_Ioo_one_half hp.2
  exact sub_le_self _ (mul_nonneg (two_sub_div_pos_of_mem_Ioc hp).le (sub_nonneg.mpr hq))

/-- For `p ∈ (0, 1 / 2]`, the asymmetric left `p`-fence does not exceed the asymmetric right
`p`-fence. -/
theorem asymLeftFence_le_asymRightFence (μ : Measure ℝ) {p : ℝ}
    (hp : p ∈ Set.Ioc 0 (1 / 2)) :
    asymLeftFence μ p ≤ asymRightFence μ p :=
  (asymLeftFence_le_quantile_one_half μ hp).trans (quantile_one_half_le_asymRightFence μ hp)

/-- The asymmetric right `p`-fence is antitone (non-increasing) in `p` on `(0, 1 / 2]`. -/
theorem antitoneOn_asymRightFence (μ : Measure ℝ) :
    AntitoneOn (asymRightFence μ) (Set.Ioc 0 (1 / 2)) := by
  intro p₁ hp₁ p₂ hp₂ hp
  rw [asymRightFence_eq_median_add μ hp₂.1.ne', asymRightFence_eq_median_add μ hp₁.1.ne']
  have hq₀ : 0 ≤ μ.quantile (1 - p₂) - μ.quantile (1 / 2) :=
    sub_nonneg.mpr (μ.monotoneOn_quantile mem_Ioo_one_half
      (mem_Ioo_one_sub_of_mem_Ioc hp₂) (by linarith [hp₂.2]))
  have hq₁₂ : μ.quantile (1 - p₂) - μ.quantile (1 / 2) ≤
      μ.quantile (1 - p₁) - μ.quantile (1 / 2) :=
    sub_le_sub_right (μ.monotoneOn_quantile (mem_Ioo_one_sub_of_mem_Ioc hp₂)
      (mem_Ioo_one_sub_of_mem_Ioc hp₁) (sub_le_sub_left hp 1)) _
  exact add_le_add_right (mul_le_mul (two_sub_div_le_of_le hp₁.1 hp) hq₁₂ hq₀
    (two_sub_div_pos_of_mem_Ioc hp₁).le) _

/-- The asymmetric left `p`-fence is monotone (non-decreasing) in `p` on `(0, 1 / 2]`. -/
theorem monotoneOn_asymLeftFence (μ : Measure ℝ) :
    MonotoneOn (asymLeftFence μ) (Set.Ioc 0 (1 / 2)) := by
  intro p₁ hp₁ p₂ hp₂ hp
  rw [asymLeftFence_eq_median_sub μ hp₁.1.ne', asymLeftFence_eq_median_sub μ hp₂.1.ne']
  have hq₀ : 0 ≤ μ.quantile (1 / 2) - μ.quantile p₂ :=
    sub_nonneg.mpr (μ.monotoneOn_quantile (mem_Ioo_of_mem_Ioc hp₂) mem_Ioo_one_half hp₂.2)
  have hq₁₂ : μ.quantile (1 / 2) - μ.quantile p₂ ≤ μ.quantile (1 / 2) - μ.quantile p₁ :=
    sub_le_sub_left (μ.monotoneOn_quantile (mem_Ioo_of_mem_Ioc hp₁)
      (mem_Ioo_of_mem_Ioc hp₂) hp) _
  exact sub_le_sub_left (mul_le_mul (two_sub_div_le_of_le hp₁.1 hp) hq₁₂ hq₀
    (two_sub_div_pos_of_mem_Ioc hp₁).le) _

/-- For an atomless probability measure `μ` on `ℝ`, the asymmetric right `p`-fence is strictly
decreasing on `(0, 1 / 2]`. -/
theorem strictAntiOn_asymRightFence (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] :
    StrictAntiOn (asymRightFence μ) (Set.Ioc 0 (1 / 2)) := by
  intro p₁ hp₁ p₂ hp₂ hp
  rw [asymRightFence_eq_median_add μ hp₂.1.ne', asymRightFence_eq_median_add μ hp₁.1.ne']
  have hq₀ : 0 ≤ μ.quantile (1 - p₂) - μ.quantile (1 / 2) :=
    sub_nonneg.mpr (μ.monotoneOn_quantile mem_Ioo_one_half
      (mem_Ioo_one_sub_of_mem_Ioc hp₂) (by linarith [hp₂.2]))
  have hq_lt : μ.quantile (1 - p₂) - μ.quantile (1 / 2) <
      μ.quantile (1 - p₁) - μ.quantile (1 / 2) :=
    sub_lt_sub_right (μ.strictMonoOn_quantile_of_noAtoms (mem_Ioo_one_sub_of_mem_Ioc hp₂)
      (mem_Ioo_one_sub_of_mem_Ioc hp₁) (sub_lt_sub_left hp 1)) _
  have hmul : ((2 - p₂) / p₂) * (μ.quantile (1 - p₂) - μ.quantile (1 / 2)) <
      ((2 - p₁) / p₁) * (μ.quantile (1 - p₁) - μ.quantile (1 / 2)) :=
    calc
      ((2 - p₂) / p₂) * (μ.quantile (1 - p₂) - μ.quantile (1 / 2))
          ≤ ((2 - p₁) / p₁) * (μ.quantile (1 - p₂) - μ.quantile (1 / 2)) :=
        mul_le_mul_of_nonneg_right (two_sub_div_le_of_le hp₁.1 hp.le) hq₀
      _ < ((2 - p₁) / p₁) * (μ.quantile (1 - p₁) - μ.quantile (1 / 2)) :=
        mul_lt_mul_of_pos_left hq_lt (two_sub_div_pos_of_mem_Ioc hp₁)
  exact add_lt_add_right hmul _

/-- For an atomless probability measure `μ` on `ℝ`, the asymmetric left `p`-fence is strictly
increasing on `(0, 1 / 2]`. -/
theorem strictMonoOn_asymLeftFence (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] :
    StrictMonoOn (asymLeftFence μ) (Set.Ioc 0 (1 / 2)) := by
  intro p₁ hp₁ p₂ hp₂ hp
  rw [asymLeftFence_eq_median_sub μ hp₁.1.ne', asymLeftFence_eq_median_sub μ hp₂.1.ne']
  have hq₀ : 0 ≤ μ.quantile (1 / 2) - μ.quantile p₂ :=
    sub_nonneg.mpr (μ.monotoneOn_quantile (mem_Ioo_of_mem_Ioc hp₂) mem_Ioo_one_half hp₂.2)
  have hq_lt : μ.quantile (1 / 2) - μ.quantile p₂ < μ.quantile (1 / 2) - μ.quantile p₁ :=
    sub_lt_sub_left (μ.strictMonoOn_quantile_of_noAtoms (mem_Ioo_of_mem_Ioc hp₁)
      (mem_Ioo_of_mem_Ioc hp₂) hp) _
  have hmul : ((2 - p₂) / p₂) * (μ.quantile (1 / 2) - μ.quantile p₂) <
      ((2 - p₁) / p₁) * (μ.quantile (1 / 2) - μ.quantile p₁) :=
    calc
      ((2 - p₂) / p₂) * (μ.quantile (1 / 2) - μ.quantile p₂)
          ≤ ((2 - p₁) / p₁) * (μ.quantile (1 / 2) - μ.quantile p₂) :=
        mul_le_mul_of_nonneg_right (two_sub_div_le_of_le hp₁.1 hp.le) hq₀
      _ < ((2 - p₁) / p₁) * (μ.quantile (1 / 2) - μ.quantile p₁) :=
        mul_lt_mul_of_pos_left hq_lt (two_sub_div_pos_of_mem_Ioc hp₁)
  exact sub_lt_sub_left hmul _

end AsymmetricFences

/-! ### Probabilities for asymmetric right and left `p`-outside values -/

section AsymmetricOutsideProb

/-- Probability for asymmetric right `p`-outside values of a real law `μ`, defined as the real
measure `μ.real (Set.Ioi (asymRightFence μ p))` strictly above the asymmetric right `p`-fence. -/
def asymRightOutsideProb (μ : Measure ℝ) (p : ℝ) : ℝ :=
  μ.real (Set.Ioi (asymRightFence μ p))

/-- Explicit unfolding of `Papers.arxiv_2506_12743.asymRightOutsideProb`. -/
theorem asymRightOutsideProb_def (μ : Measure ℝ) (p : ℝ) :
    asymRightOutsideProb μ p = μ.real (Set.Ioi (asymRightFence μ p)) :=
  (rfl)

/-- On the zero measure, `Papers.arxiv_2506_12743.asymRightOutsideProb` vanishes identically. -/
@[simp, grind =]
theorem asymRightOutsideProb_zero (p : ℝ) : asymRightOutsideProb (0 : Measure ℝ) p = 0 := by
  simp [asymRightOutsideProb_def]

/-- For a probability measure `μ` on `ℝ`, the probability for asymmetric right `p`-outside values
equals `1 - cdf μ (asymRightFence μ p)`. -/
theorem asymRightOutsideProb_eq_one_sub_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] (p : ℝ) :
    asymRightOutsideProb μ p = 1 - cdf μ (asymRightFence μ p) := by
  rw [asymRightOutsideProb_def, Measure.measureReal_Ioi_eq_one_sub_cdf]

/-- Random-variable bridge for `Papers.arxiv_2506_12743.asymRightOutsideProb`: for an
almost-everywhere measurable real observable `X` on `(Ω, P)`, the real measure of `{ω |
asymRightFence (P.map X) p < X ω}` equals `asymRightOutsideProb (P.map X) p`. -/
theorem asymRightOutsideProb_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : AEMeasurable X P) (p : ℝ) :
    P.real {ω | asymRightFence (P.map X) p < X ω} = asymRightOutsideProb (P.map X) p :=
  (map_measureReal_apply_of_aemeasurable hX measurableSet_Ioi).symm

/-- `Papers.arxiv_2506_12743.asymRightOutsideProb` is always nonnegative. -/
theorem asymRightOutsideProb_nonneg (μ : Measure ℝ) (p : ℝ) :
    0 ≤ asymRightOutsideProb μ p :=
  measureReal_nonneg

/-- For any probability measure `μ` on `ℝ` and `p ∈ (0, 1 / 2]`, the probability for asymmetric
right `p`-outside values is at most `1 / 2`. -/
theorem asymRightOutsideProb_le_one_half (μ : Measure ℝ) [IsProbabilityMeasure μ] {p : ℝ}
    (hp : p ∈ Set.Ioc 0 (1 / 2)) :
    asymRightOutsideProb μ p ≤ 1 / 2 := by
  rw [asymRightOutsideProb_eq_one_sub_cdf]
  have hcdf : 1 / 2 ≤ cdf μ (asymRightFence μ p) :=
    (μ.le_cdf_quantile (by norm_num : (1 / 2 : ℝ) < 1)).trans
      (monotone_cdf μ (quantile_one_half_le_asymRightFence μ hp))
  linarith

/-- For a probability measure `μ` on `ℝ` with continuous cumulative distribution function, the
probability for asymmetric right `(1 / 2)`-outside values equals `1 / 2`. -/
theorem asymRightOutsideProb_one_half (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) :
    asymRightOutsideProb μ (1 / 2) = 1 / 2 := by
  rw [asymRightOutsideProb_eq_one_sub_cdf, asymRightFence_one_half,
    μ.cdf_quantile hcont (by norm_num) (by norm_num)]
  norm_num

/-- For any probability measure `μ` on `ℝ`, `Papers.arxiv_2506_12743.asymRightOutsideProb μ` is
monotone (non-decreasing) on `(0, 1 / 2]`. -/
theorem monotoneOn_asymRightOutsideProb (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MonotoneOn (asymRightOutsideProb μ) (Set.Ioc 0 (1 / 2)) := by
  intro p₁ hp₁ p₂ hp₂ hp
  exact measureReal_mono (Set.Ioi_subset_Ioi (antitoneOn_asymRightFence μ hp₁ hp₂ hp))

/-- Probability for asymmetric left `p`-outside values of a real law `μ`, defined as the real
measure `μ.real (Set.Iio (asymLeftFence μ p))` strictly below the asymmetric left `p`-fence. -/
def asymLeftOutsideProb (μ : Measure ℝ) (p : ℝ) : ℝ :=
  μ.real (Set.Iio (asymLeftFence μ p))

/-- Explicit unfolding of `Papers.arxiv_2506_12743.asymLeftOutsideProb`. -/
theorem asymLeftOutsideProb_def (μ : Measure ℝ) (p : ℝ) :
    asymLeftOutsideProb μ p = μ.real (Set.Iio (asymLeftFence μ p)) :=
  (rfl)

/-- On the zero measure, `Papers.arxiv_2506_12743.asymLeftOutsideProb` vanishes identically. -/
@[simp, grind =]
theorem asymLeftOutsideProb_zero (p : ℝ) : asymLeftOutsideProb (0 : Measure ℝ) p = 0 := by
  simp [asymLeftOutsideProb_def]

/-- For a probability measure `μ` on `ℝ` with continuous cumulative distribution function, the
probability for asymmetric left `p`-outside values equals `cdf μ (asymLeftFence μ p)`. -/
theorem asymLeftOutsideProb_eq_cdf_of_continuous (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) (p : ℝ) :
    asymLeftOutsideProb μ p = cdf μ (asymLeftFence μ p) := by
  have hsing : μ {asymLeftFence μ p} = 0 :=
    (μ.continuousAt_cdf_iff (asymLeftFence μ p)).mp hcont.continuousAt
  rw [asymLeftOutsideProb_def, measureReal_congr (Iio_ae_eq_Iic' hsing), ← cdf_eq_real]

/-- Random-variable bridge for `Papers.arxiv_2506_12743.asymLeftOutsideProb`: for an
almost-everywhere measurable real observable `X` on `(Ω, P)`, the real measure of `{ω | X ω <
asymLeftFence (P.map X) p}` equals `asymLeftOutsideProb (P.map X) p`. -/
theorem asymLeftOutsideProb_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : AEMeasurable X P) (p : ℝ) :
    P.real {ω | X ω < asymLeftFence (P.map X) p} = asymLeftOutsideProb (P.map X) p :=
  (map_measureReal_apply_of_aemeasurable hX measurableSet_Iio).symm

/-- `Papers.arxiv_2506_12743.asymLeftOutsideProb` is always nonnegative. -/
theorem asymLeftOutsideProb_nonneg (μ : Measure ℝ) (p : ℝ) :
    0 ≤ asymLeftOutsideProb μ p :=
  measureReal_nonneg

/-- For any probability measure `μ` on `ℝ` and `p ∈ (0, 1 / 2]`, the probability for asymmetric
left `p`-outside values is at most `1 / 2`. -/
theorem asymLeftOutsideProb_le_one_half (μ : Measure ℝ) [IsProbabilityMeasure μ] {p : ℝ}
    (hp : p ∈ Set.Ioc 0 (1 / 2)) :
    asymLeftOutsideProb μ p ≤ 1 / 2 := by
  rw [asymLeftOutsideProb_def]
  exact (measureReal_mono (Set.Iio_subset_Iio (asymLeftFence_le_quantile_one_half μ hp))).trans
    (μ.measureReal_Iio_quantile_le (by norm_num))

/-- For a probability measure `μ` on `ℝ` with continuous cumulative distribution function, the
probability for asymmetric left `(1 / 2)`-outside values equals `1 / 2`. -/
theorem asymLeftOutsideProb_one_half (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) :
    asymLeftOutsideProb μ (1 / 2) = 1 / 2 := by
  rw [asymLeftOutsideProb_eq_cdf_of_continuous μ hcont, asymLeftFence_one_half,
    μ.cdf_quantile hcont (by norm_num) (by norm_num)]

/-- For any probability measure `μ` on `ℝ`, `Papers.arxiv_2506_12743.asymLeftOutsideProb μ` is
monotone (non-decreasing) on `(0, 1 / 2]`. -/
theorem monotoneOn_asymLeftOutsideProb (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MonotoneOn (asymLeftOutsideProb μ) (Set.Ioc 0 (1 / 2)) := by
  intro p₁ hp₁ p₂ hp₂ hp
  exact measureReal_mono (Set.Iio_subset_Iio (monotoneOn_asymLeftFence μ hp₁ hp₂ hp))

end AsymmetricOutsideProb

/-! ### Coincidence with symmetric `p`-fences for symmetric continuous laws -/

section SymmetricCoincidence

/-- Theoretical symmetric right `p`-fence of a Borel measure `μ` on `ℝ`,
`μ.quantile (1 - p) + ((1 - p) / p) * (μ.quantile (1 - p) - μ.quantile p)`. -/
def symRightFence (μ : Measure ℝ) (p : ℝ) : ℝ :=
  μ.quantile (1 - p) + ((1 - p) / p) * (μ.quantile (1 - p) - μ.quantile p)

/-- Explicit unfolding of `Papers.arxiv_2506_12743.symRightFence`. -/
theorem symRightFence_def (μ : Measure ℝ) (p : ℝ) :
    symRightFence μ p =
      μ.quantile (1 - p) + ((1 - p) / p) * (μ.quantile (1 - p) - μ.quantile p) :=
  (rfl)

/-- On the zero measure, `Papers.arxiv_2506_12743.symRightFence` vanishes identically. -/
@[simp, grind =]
theorem symRightFence_zero (p : ℝ) : symRightFence (0 : Measure ℝ) p = 0 := by
  simp [symRightFence_def]

/-- Probability for symmetric right `p`-outside values of a real law `μ`, defined as the real
measure `μ.real (Set.Ioi (symRightFence μ p))` strictly above the symmetric right `p`-fence. -/
def symRightOutsideProb (μ : Measure ℝ) (p : ℝ) : ℝ :=
  μ.real (Set.Ioi (symRightFence μ p))

/-- Explicit unfolding of `Papers.arxiv_2506_12743.symRightOutsideProb`. -/
theorem symRightOutsideProb_def (μ : Measure ℝ) (p : ℝ) :
    symRightOutsideProb μ p = μ.real (Set.Ioi (symRightFence μ p)) :=
  (rfl)

/-- On the zero measure, `Papers.arxiv_2506_12743.symRightOutsideProb` vanishes identically. -/
@[simp, grind =]
theorem symRightOutsideProb_zero (p : ℝ) : symRightOutsideProb (0 : Measure ℝ) p = 0 := by
  simp [symRightOutsideProb_def]

/-- Whenever `p ≠ 0` and the complementary quantiles satisfy
`μ.quantile (1 - p) + μ.quantile p = 2 * μ.quantile (1 / 2)`, the asymmetric right `p`-fence
coincides with the symmetric right `p`-fence. -/
theorem asymRightFence_eq_symRightFence_of_quantile_add (μ : Measure ℝ) {p : ℝ} (hp : p ≠ 0)
    (h : μ.quantile (1 - p) + μ.quantile p = 2 * μ.quantile (1 / 2)) :
    asymRightFence μ p = symRightFence μ p := by
  rw [asymRightFence_eq_sub μ hp, symRightFence_def]
  have hmul : 2 * ((1 - p) / p) * μ.quantile (1 / 2) =
      ((1 - p) / p) * (2 * μ.quantile (1 / 2)) := by
    ring
  rw [hmul, ← h]
  field_simp [hp]
  ring

/-- Whenever `p ≠ 0` and `μ.quantile (1 - p) + μ.quantile p = 2 * μ.quantile (1 / 2)`, the
probability for asymmetric right `p`-outside values coincides with the probability for symmetric
right `p`-outside values. -/
theorem asymRightOutsideProb_eq_symRightOutsideProb_of_quantile_add (μ : Measure ℝ) {p : ℝ}
    (hp : p ≠ 0) (h : μ.quantile (1 - p) + μ.quantile p = 2 * μ.quantile (1 / 2)) :
    asymRightOutsideProb μ p = symRightOutsideProb μ p := by
  rw [asymRightOutsideProb_def, symRightOutsideProb_def,
    asymRightFence_eq_symRightFence_of_quantile_add μ hp h]

private lemma cdf_neg_of_isNegInvariant (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [μ.IsNegInvariant] (hcont : Continuous (cdf μ)) (x : ℝ) :
    cdf μ (-x) = 1 - cdf μ x := by
  have hsing : μ {-(-x)} = 0 := by
    rw [neg_neg]
    exact (μ.continuousAt_cdf_iff x).mp hcont.continuousAt
  simpa only [Measure.neg_eq_self, neg_neg] using μ.cdf_neg_of_measure_singleton_eq_zero hsing

/-- For a negation-invariant probability measure `μ` on `ℝ` with continuous strictly increasing
cumulative distribution function, the median `μ.quantile (1 / 2)` is `0`. -/
theorem quantile_one_half_eq_zero_of_isNegInvariant (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [μ.IsNegInvariant] (hcont : Continuous (cdf μ)) (hmono : StrictMono (cdf μ)) :
    μ.quantile (1 / 2) = 0 := by
  have hcdf0 : cdf μ 0 = 1 / 2 := by
    have hsym := cdf_neg_of_isNegInvariant μ hcont 0
    rw [neg_zero] at hsym
    linarith
  exact μ.quantile_eq_of_cdf_eq (hmono.strictMonoOn _) hcdf0 mem_Ioo_one_half

/-- For a negation-invariant probability measure `μ` on `ℝ` with continuous strictly increasing
cumulative distribution function, complementary interior quantiles sum to zero:
`μ.quantile (1 - p) + μ.quantile p = 0` for all `p ∈ (0, 1)`. -/
theorem quantile_one_sub_add_quantile_eq_zero_of_isNegInvariant (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [μ.IsNegInvariant] (hcont : Continuous (cdf μ))
    (hmono : StrictMono (cdf μ)) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    μ.quantile (1 - p) + μ.quantile p = 0 := by
  have hcdf : cdf μ (-μ.quantile p) = 1 - p := by
    rw [cdf_neg_of_isNegInvariant μ hcont (μ.quantile p), μ.cdf_quantile hcont hp.1 hp.2]
  have h1p : 1 - p ∈ Set.Ioo 0 1 := ⟨sub_pos.mpr hp.2, sub_lt_self 1 hp.1⟩
  have hq : μ.quantile (1 - p) = -μ.quantile p :=
    μ.quantile_eq_of_cdf_eq (hmono.strictMonoOn _) hcdf h1p
  linarith

/-- For a negation-invariant probability measure `μ` on `ℝ` with continuous strictly increasing
cumulative distribution function and every `p ∈ (0, 1 / 2]`, the asymmetric right `p`-fence equals
the symmetric right `p`-fence. -/
theorem asymRightFence_eq_symRightFence_of_isNegInvariant (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [μ.IsNegInvariant] (hcont : Continuous (cdf μ))
    (hmono : StrictMono (cdf μ)) {p : ℝ} (hp : p ∈ Set.Ioc 0 (1 / 2)) :
    asymRightFence μ p = symRightFence μ p := by
  apply asymRightFence_eq_symRightFence_of_quantile_add μ hp.1.ne'
  rw [quantile_one_sub_add_quantile_eq_zero_of_isNegInvariant μ hcont hmono
    (mem_Ioo_of_mem_Ioc hp), quantile_one_half_eq_zero_of_isNegInvariant μ hcont hmono, mul_zero]

/-- For a negation-invariant probability measure `μ` on `ℝ` with continuous strictly increasing
cumulative distribution function and every `p ∈ (0, 1 / 2]`, the probability for asymmetric right
`p`-outside values equals the probability for symmetric right `p`-outside values. -/
theorem asymRightOutsideProb_eq_symRightOutsideProb_of_isNegInvariant (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [μ.IsNegInvariant] (hcont : Continuous (cdf μ))
    (hmono : StrictMono (cdf μ)) {p : ℝ} (hp : p ∈ Set.Ioc 0 (1 / 2)) :
    asymRightOutsideProb μ p = symRightOutsideProb μ p := by
  rw [asymRightOutsideProb_def, symRightOutsideProb_def,
    asymRightFence_eq_symRightFence_of_isNegInvariant μ hcont hmono hp]

/-- Concrete Gaussian benchmark: for the standard normal law `gaussianReal 0 1` and every
`p ∈ (0, 1 / 2]`, the asymmetric right `p`-fence coincides with the symmetric right `p`-fence. -/
theorem asymRightFence_gaussianReal_eq_symRightFence {p : ℝ} (hp : p ∈ Set.Ioc 0 (1 / 2)) :
    asymRightFence (gaussianReal 0 1) p = symRightFence (gaussianReal 0 1) p := by
  have hneg : (gaussianReal 0 1).IsNegInvariant :=
    ⟨by simpa only [Measure.neg_def, neg_zero] using (gaussianReal_map_neg (μ := 0) (v := 1))⟩
  have hcont : Continuous (cdf (gaussianReal 0 1)) :=
    continuous_iff_continuousAt.mpr fun x ↦
      (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0
        (one_ne_zero : (1 : ℝ≥0) ≠ 0) x).continuousAt
  exact asymRightFence_eq_symRightFence_of_isNegInvariant (gaussianReal 0 1) hcont
    (TauCeti.Probability.strictMono_cdf_gaussianReal 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)) hp

/-- Concrete Gaussian benchmark: for the standard normal law `gaussianReal 0 1` and every
`p ∈ (0, 1 / 2]`, the probability for asymmetric right `p`-outside values coincides with the
probability for symmetric right `p`-outside values. -/
theorem asymRightOutsideProb_gaussianReal_eq_symRightOutsideProb {p : ℝ}
    (hp : p ∈ Set.Ioc 0 (1 / 2)) :
    asymRightOutsideProb (gaussianReal 0 1) p = symRightOutsideProb (gaussianReal 0 1) p := by
  rw [asymRightOutsideProb_def, symRightOutsideProb_def,
    asymRightFence_gaussianReal_eq_symRightFence hp]

end SymmetricCoincidence

/-! ### Positive affine (location-scale) equivariance and invariance -/

section LocationScale

/-- Positive affine equivariance of `MeasureTheory.Measure.quantile`: for a probability measure `μ`
on `ℝ`, location `m : ℝ`, positive scale `0 < σ`, and interior level `u ∈ (0, 1)`, pushing `μ`
forward along `x ↦ m + σ * x` transforms quantiles as `m + σ * μ.quantile u`. -/
theorem quantile_map_add_mul (μ : Measure ℝ) [IsProbabilityMeasure μ] (m : ℝ) {σ : ℝ}
    (hσ : 0 < σ) {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    (μ.map (fun x ↦ m + σ * x)).quantile u = m + σ * μ.quantile u := by
  refine eq_of_forall_ge_iff fun y ↦ ?_
  have hpre : (fun x ↦ m + σ * x) ⁻¹' Set.Iic y = Set.Iic ((y - m) / σ) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iic, ← le_sub_iff_add_le', le_div_iff₀' hσ]
  rw [Measure.quantile_le_iff _ hu.1 hu.2, Measure.cdf_map _ _ (by fun_prop), hpre, ← cdf_eq_real,
    ← Measure.quantile_le_iff μ hu.1 hu.2, le_div_iff₀' hσ, le_sub_iff_add_le']

/-- Positive affine equivariance of `Papers.arxiv_2506_12743.asymRightFence` on `(0, 1 / 2]`:
pushing a probability measure `μ` forward along `x ↦ m + σ * x` (`0 < σ`) maps the asymmetric
right `p`-fence to `m + σ * asymRightFence μ p`. -/
theorem asymRightFence_map_add_mul (μ : Measure ℝ) [IsProbabilityMeasure μ] (m : ℝ) {σ : ℝ}
    (hσ : 0 < σ) {p : ℝ} (hp : p ∈ Set.Ioc 0 (1 / 2)) :
    asymRightFence (μ.map (fun x ↦ m + σ * x)) p = m + σ * asymRightFence μ p := by
  rw [asymRightFence_def, asymRightFence_def,
    quantile_map_add_mul μ m hσ (mem_Ioo_one_sub_of_mem_Ioc hp),
    quantile_map_add_mul μ m hσ mem_Ioo_one_half]
  ring

/-- Positive affine equivariance of `Papers.arxiv_2506_12743.asymLeftFence` on `(0, 1 / 2]`:
pushing a probability measure `μ` forward along `x ↦ m + σ * x` (`0 < σ`) maps the asymmetric
left `p`-fence to `m + σ * asymLeftFence μ p`. -/
theorem asymLeftFence_map_add_mul (μ : Measure ℝ) [IsProbabilityMeasure μ] (m : ℝ) {σ : ℝ}
    (hσ : 0 < σ) {p : ℝ} (hp : p ∈ Set.Ioc 0 (1 / 2)) :
    asymLeftFence (μ.map (fun x ↦ m + σ * x)) p = m + σ * asymLeftFence μ p := by
  rw [asymLeftFence_def, asymLeftFence_def,
    quantile_map_add_mul μ m hσ (mem_Ioo_of_mem_Ioc hp),
    quantile_map_add_mul μ m hσ mem_Ioo_one_half]
  ring

/-- Location-scale invariance of `Papers.arxiv_2506_12743.asymRightOutsideProb` on `(0, 1 / 2]`:
for any probability measure `μ` on `ℝ`, location `m : ℝ`, and positive scale `0 < σ`, pushing
`μ` forward along `x ↦ m + σ * x` leaves the probability for asymmetric right `p`-outside values
unchanged. -/
theorem asymRightOutsideProb_map_add_mul (μ : Measure ℝ) [IsProbabilityMeasure μ] (m : ℝ)
    {σ : ℝ} (hσ : 0 < σ) {p : ℝ} (hp : p ∈ Set.Ioc 0 (1 / 2)) :
    asymRightOutsideProb (μ.map (fun x ↦ m + σ * x)) p = asymRightOutsideProb μ p := by
  rw [asymRightOutsideProb_def, asymRightFence_map_add_mul μ m hσ hp,
    map_measureReal_apply (by fun_prop) measurableSet_Ioi, asymRightOutsideProb_def]
  congr 1
  ext x
  simp only [Set.mem_preimage, Set.mem_Ioi, add_lt_add_iff_left, mul_lt_mul_iff_right₀ hσ]

/-- Location-scale invariance of `Papers.arxiv_2506_12743.asymLeftOutsideProb` on `(0, 1 / 2]`:
for any probability measure `μ` on `ℝ`, location `m : ℝ`, and positive scale `0 < σ`, pushing
`μ` forward along `x ↦ m + σ * x` leaves the probability for asymmetric left `p`-outside values
unchanged. -/
theorem asymLeftOutsideProb_map_add_mul (μ : Measure ℝ) [IsProbabilityMeasure μ] (m : ℝ)
    {σ : ℝ} (hσ : 0 < σ) {p : ℝ} (hp : p ∈ Set.Ioc 0 (1 / 2)) :
    asymLeftOutsideProb (μ.map (fun x ↦ m + σ * x)) p = asymLeftOutsideProb μ p := by
  rw [asymLeftOutsideProb_def, asymLeftFence_map_add_mul μ m hσ hp,
    map_measureReal_apply (by fun_prop) measurableSet_Iio, asymLeftOutsideProb_def]
  congr 1
  ext x
  simp only [Set.mem_preimage, Set.mem_Iio, add_lt_add_iff_left, mul_lt_mul_iff_right₀ hσ]

end LocationScale

end Papers.arxiv_2506_12743
