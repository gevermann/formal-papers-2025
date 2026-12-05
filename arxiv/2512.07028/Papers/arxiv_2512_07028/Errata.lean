module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Halina Wiśniewska, "Some inequalities for
   Gurland's ratio of the gamma functions", arXiv:2512.07028,
   https://arxiv.org/abs/2512.07028. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_07028.Defs

/-!
# Diagonal Counterexamples and Standing-Hypothesis Witnesses for `arXiv:2512.07028`

Concrete counterexamples on genuine carriers (`x = 1`, `y = 1`) for the two diagonal (`x = y > 0`)
strict-inequality / open-interval boundary statements in Halina Wiśniewska, *"Some inequalities
for Gurland's ratio of the gamma functions"* (`arXiv:2512.07028`), together with standing-hypothesis
non-vacuity witnesses:

1. **Section 1 (`Inequalities_for_Gurlands_ratio.tex:58`, ll. 58–60)**: states
   `\mathcal{G}(x, y) > 1` for all `x, y > 0`. At `x = y = 1`, `\mathcal{G}(1, 1) = 1 \not> 1`;
   the strict inequality holds when `x ≠ y`
   (`Papers.arxiv_2512_07028.gurlandRatio_gt_one_of_ne`), while `\mathcal{G}(x, y) ≥ 1` holds for
   all `x, y > 0` (`Papers.arxiv_2512_07028.gurlandRatio_ge_one`).
2. **Corollary 3 (`\ref{wn3}`, `Inequalities_for_Gurlands_ratio.tex:131`, l. 131)**: states that for
   every `x, y > 0` there exists `t(x, y) ∈ (\sqrt{xy}, \frac{x+y}{2})` with
   `\ln \mathcal{G}_\star(x, y) = \left(\frac{x-y}{2}\right)^2 \zeta(2, 1 + t)`. At `x = y = 1`,
   `(\sqrt{1 \cdot 1}, \frac{1 + 1}{2}) = (1, 1) = \emptyset` is empty (whereas proof l. 392 uses
   the closed interval `[\sqrt{xy}, \frac{x+y}{2}]`). The closed-interval statement holds for all
   `x, y > 0` (`Papers.arxiv_2512_07028.exists_mem_Icc_log_gurlandStarRatio_eq`), and
   open-interval existence and uniqueness hold whenever `x ≠ y`
   (`Papers.arxiv_2512_07028.existsUnique_mem_Ioo_log_gurlandStarRatio_eq`).

## Main declarations

* `Papers.arxiv_2512_07028.gurlandRatio_one_one`,
  `Papers.arxiv_2512_07028.not_forall_gurlandRatio_gt_one`:
  diagonal counterexample `x = y = 1` to unconditional `\mathcal{G}(x, y) > 1` on `x, y > 0`.
* `Papers.arxiv_2512_07028.not_forall_exists_mem_Ioo_gurlandStarRatio`:
  diagonal counterexample `x = y = 1` to open-interval membership `t ∈ (\sqrt{xy}, \frac{x+y}{2})`
  in Corollary 3 (`\ref{wn3}`, l. 131).
* `Papers.arxiv_2512_07028.exists_pos_pos_ne`,
  `Papers.arxiv_2512_07028.exists_pos_pos_eq`:
  standing-hypothesis non-vacuity witnesses on the positive orthant `0 < x, 0 < y`.

## Source correspondence

* `Inequalities_for_Gurlands_ratio.tex` (`arXiv:2512.07028`):
  - Section 1 (`Inequalities_for_Gurlands_ratio.tex:58`, ll. 58–60):
    `Papers.arxiv_2512_07028.not_forall_gurlandRatio_gt_one`.
  - Corollary 3 (`\ref{wn3}`, `Inequalities_for_Gurlands_ratio.tex:131`, l. 131):
    `Papers.arxiv_2512_07028.not_forall_exists_mem_Ioo_gurlandStarRatio`.
-/

public section

namespace Papers.arxiv_2512_07028

/-- Evaluation of the classical Gurland ratio at `x = 1, y = 1`: `\mathcal{G}(1, 1) = 1`. -/
theorem gurlandRatio_one_one : gurlandRatio 1 1 = 1 :=
  gurlandRatio_self fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]

/-- Disproof of the unguarded strict inequality `\forall x, y > 0, \mathcal{G}(x, y) > 1`
(Section 1, `Inequalities_for_Gurlands_ratio.tex:58`, ll. 58–60): fails on `x = y = 1`. -/
theorem not_forall_gurlandRatio_gt_one :
    ¬ ∀ x y : ℝ, 0 < x → 0 < y → 1 < gurlandRatio x y := by
  intro h
  have h1 := h 1 1 zero_lt_one zero_lt_one
  rw [gurlandRatio_one_one] at h1
  exact lt_irrefl 1 h1

/-- Disproof of the unguarded open-interval existence in Corollary 3 (`\ref{wn3}`,
`Inequalities_for_Gurlands_ratio.tex:131`, l. 131) on the diagonal `x = y = 1`, where
`(\sqrt{1 \cdot 1}, \frac{1 + 1}{2}) = (1, 1) = \emptyset`. -/
theorem not_forall_exists_mem_Ioo_gurlandStarRatio :
    ¬ ∀ x y : ℝ, 0 < x → 0 < y →
      ∃ t ∈ Set.Ioo (Real.sqrt (x * y)) ((x + y) / 2),
        Real.log (gurlandStarRatio x y) = ((x - y) / 2) ^ 2 * hurwitzZetaReal 2 (1 + t) := by
  intro h
  obtain ⟨t, ht_mem, _⟩ := h 1 1 zero_lt_one zero_lt_one
  rw [mul_one, Real.sqrt_one, show (1 + 1 : ℝ) / 2 = 1 by norm_num, Set.Ioo_self] at ht_mem
  exact Set.notMem_empty t ht_mem

/-- Non-vacuity witness for the standing positive-orthant hypotheses `0 < x` and `0 < y`
with `x ≠ y`. -/
theorem exists_pos_pos_ne : ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ x ≠ y :=
  ⟨1, 2, zero_lt_one, by norm_num, by norm_num⟩

/-- Non-vacuity witness for the diagonal subset `0 < x`, `0 < y`, and `x = y` of the standing
positive-orthant hypotheses. -/
theorem exists_pos_pos_eq : ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ x = y :=
  ⟨1, 1, zero_lt_one, zero_lt_one, rfl⟩

end Papers.arxiv_2512_07028
