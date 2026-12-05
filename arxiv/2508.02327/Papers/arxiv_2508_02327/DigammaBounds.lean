module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Jean-Marcel T. Dje, Eyram A. K. Schwinger, and Benoit F.
Sehba, "Some inequalities for the beta function and its ratios", arXiv:2508.02327,
https://arxiv.org/abs/2508.02327. Original paper copyright (c) 2026 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2508_02327/README.md. -/

public import Papers.arxiv_2508_02327.RatioBounds

/-!
# Digamma-Increment Inequalities from Beta Logarithmic Derivatives

Two-sided bounds on digamma differences `Real.digamma (x + y) - Real.digamma x` and
`Real.digamma (x + 1 / 2) - Real.digamma x` deduced from the pointwise logarithmic-derivative
estimates for Euler's beta function in Section 4 ("Further remarks") of Dje–Schwinger–Sehba
(*Some inequalities for the beta function and its ratios*, `arXiv:2508.02327`,
`1_Revision_2_bis_final.tex`).

## Main declarations

- `Papers.arxiv_2508_02327.digamma_sub_bounds_of_le_one`: two-sided bounds on
  `Real.digamma (x + y) - Real.digamma x` for `0 < x` and `0 < y ≤ 1`.
- `Papers.arxiv_2508_02327.digamma_sub_bounds_of_one_lt`: two-sided bounds on
  `Real.digamma (x + y) - Real.digamma x` for `0 < x` and `1 < y`.
- `Papers.arxiv_2508_02327.digamma_add_half_sub_bounds`: two-sided bounds on
  `Real.digamma (x + 1 / 2) - Real.digamma x` for `0 < x`.
- `Papers.arxiv_2508_02327.digamma_add_half_sub_bounds_refined`: refined two-sided bounds on
  `Real.digamma (x + 1 / 2) - Real.digamma x` for `0 < x`, combining the diagonal estimate with the
  `y = 1 / 2` specialization of `digamma_sub_bounds_of_le_one`.

## Source correspondence

Coverage of `1_Revision_2_bis_final.tex` (Section 4, lines 850–903):
- `\label{prop:diffpsi1}` (`\label{eq:diffpsi1}`, lines 857–862):
  `Papers.arxiv_2508_02327.digamma_sub_bounds_of_le_one`.
- `\label{prop:diffpsi2}` (`\label{eq:diffpsi2}`, lines 871–876):
  `Papers.arxiv_2508_02327.digamma_sub_bounds_of_one_lt`.
- `\label{prop:psi}` (`\label{eq:psiany}`, lines 891–895):
  `Papers.arxiv_2508_02327.digamma_add_half_sub_bounds`.
- `\label{eq:psismallfinal}` (lines 897–902):
  `Papers.arxiv_2508_02327.digamma_add_half_sub_bounds_refined`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_02327

private lemma log_div_add_eq_neg_log_one_add_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log (x / (x + y)) = -Real.log (1 + y / x) := by
  have hxy : 0 < x + y := add_pos hx hy
  have h1 : 1 + y / x = (x + y) / x := by
    field_simp [hx.ne']
  rw [h1, ← Real.log_inv, inv_div]

/-- Two-sided bounds on `Real.digamma (x + y) - Real.digamma x` for `0 < x` and `0 < y ≤ 1`:
`1 / x + (1 - 1 / y) * Real.log (1 + y / x) ≤ Real.digamma (x + y) - Real.digamma x ≤
  y * (x + 1) / (x * (x + y))`. -/
theorem digamma_sub_bounds_of_le_one {x y : ℝ} (hx : 0 < x) (hy0 : 0 < y) (hy1 : y ≤ 1) :
    1 / x + (1 - 1 / y) * Real.log (1 + y / x) ≤ Real.digamma (x + y) - Real.digamma x ∧
      Real.digamma (x + y) - Real.digamma x ≤ y * (x + 1) / (x * (x + y)) := by
  have hlo := diffmain4_of_le_one hx hy0 hy1
  have hhi := (diffquotient1_of_le_one hx hy0 hy1).1
  rw [log_div_add_eq_neg_log_one_add_div hx hy0] at hlo
  refine ⟨by linarith, ?_⟩
  have hrhs : -(y - 1) / (x + y) - 1 / x = -(y * (x + 1) / (x * (x + y))) := by
    field_simp [hx.ne', (by linarith : x + y ≠ 0)]
    ring
  linarith

/-- Two-sided bounds on `Real.digamma (x + y) - Real.digamma x` for `0 < x` and `1 < y`:
`1 / x + Real.log ((x + y) / (x + 1)) ≤ Real.digamma (x + y) - Real.digamma x ≤
  1 / x + (1 - 1 / y) * Real.log (1 + y / x)`. -/
theorem digamma_sub_bounds_of_one_lt {x y : ℝ} (hx : 0 < x) (hy : 1 < y) :
    1 / x + Real.log ((x + y) / (x + 1)) ≤ Real.digamma (x + y) - Real.digamma x ∧
      Real.digamma (x + y) - Real.digamma x ≤ 1 / x + (1 - 1 / y) * Real.log (1 + y / x) := by
  have hy0 : 0 < y := lt_trans zero_lt_one hy
  have hlo := (diffmain3_bounds hx hy).2
  have hhi := diffmain4_of_one_lt hx hy
  rw [log_div_add_eq_neg_log_one_add_div hx hy0] at hhi
  have hlog_inv : Real.log ((x + 1) / (x + y)) = -Real.log ((x + y) / (x + 1)) := by
    rw [← Real.log_inv, inv_div]
  rw [hlog_inv] at hlo
  exact ⟨by linarith, by linarith⟩

/-- Two-sided bounds on `Real.digamma (x + 1 / 2) - Real.digamma x` for `0 < x`:
`1 + 1 / x - 1 / (2 * x + 1) - Real.log 4 ≤ Real.digamma (x + 1 / 2) - Real.digamma x ≤
  2 + 1 / x - Real.log 4`. -/
theorem digamma_add_half_sub_bounds {x : ℝ} (hx : 0 < x) :
    1 + 1 / x - 1 / (2 * x + 1) - Real.log 4 ≤ Real.digamma (x + 1 / 2) - Real.digamma x ∧
      Real.digamma (x + 1 / 2) - Real.digamma x ≤ 2 + 1 / x - Real.log 4 := by
  obtain ⟨h1, h2⟩ := diffquotient200 hx
  exact ⟨by linarith, by linarith⟩

/-- Refined two-sided bounds on `Real.digamma (x + 1 / 2) - Real.digamma x` for `0 < x`:
`max (1 + 1 / x - 1 / (2 * x + 1) - Real.log 4) (1 / x - Real.log (1 + 1 / (2 * x))) ≤
  Real.digamma (x + 1 / 2) - Real.digamma x ≤ (x + 1) / (x * (2 * x + 1))`. -/
theorem digamma_add_half_sub_bounds_refined {x : ℝ} (hx : 0 < x) :
    max (1 + 1 / x - 1 / (2 * x + 1) - Real.log 4) (1 / x - Real.log (1 + 1 / (2 * x))) ≤
        Real.digamma (x + 1 / 2) - Real.digamma x ∧
      Real.digamma (x + 1 / 2) - Real.digamma x ≤ (x + 1) / (x * (2 * x + 1)) := by
  obtain ⟨hlo1, _⟩ := digamma_add_half_sub_bounds hx
  obtain ⟨hlo2, hhi2⟩ := digamma_sub_bounds_of_le_one hx (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hlo2' : 1 / x - Real.log (1 + 1 / (2 * x)) ≤
      Real.digamma (x + 1 / 2) - Real.digamma x := by
    have h1 : 1 / x + (1 - 1 / (1 / 2 : ℝ)) * Real.log (1 + (1 / 2 : ℝ) / x) =
        1 / x - Real.log (1 + 1 / (2 * x)) := by
      rw [show (1 / 2 : ℝ) / x = 1 / (2 * x) by ring]
      ring
    linarith
  have hhi2' : Real.digamma (x + 1 / 2) - Real.digamma x ≤ (x + 1) / (x * (2 * x + 1)) := by
    have h2 : (1 / 2 : ℝ) * (x + 1) / (x * (x + 1 / 2)) = (x + 1) / (x * (2 * x + 1)) := by
      field_simp [hx.ne', (by linarith : x + 1 / 2 ≠ 0), (by linarith : 2 * x + 1 ≠ 0)]
    linarith
  exact ⟨max_le hlo1 hlo2', hhi2'⟩

end Papers.arxiv_2508_02327

end
