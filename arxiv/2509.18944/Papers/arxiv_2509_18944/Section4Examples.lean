module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nadya Nabahi, Vladimir Shpilrain, "Easy estimates of Lyapunov exponents for random products of
matrices", arXiv:2509.18944v5 (2026-07-28), https://arxiv.org/abs/2509.18944. Original paper
copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2509_18944.Section2Examples
public import Papers.arxiv_2509_18944.Theorem2

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Section 4 Lyapunov-Exponent Examples and Numerical Comparisons (`arXiv:2509.18944v5`)

This module formalizes all examples, upper bounds, asymptotic comparisons, and numerical
inequalities from Sections 1, 2.2, and 4 of Nabahi and Shpilrain (`arXiv:2509.18944v5`):

1. **Sturman–Thiffeault comparison for the shear family `(A(k), B(m))`**:
   * `sturmanThiffeaultBound c k m` formalizes `(c + log(√(km) + 1/√(km)) + (1/2) log(1 + km)) / 4`.
   * `shear_binaryLyapunovExponent_le` proves
     `binaryLyapunovExponent (shearA k) (shearB m) (1 / 2) ... ≤ (Real.log (1 + √(km) / 2) : EReal)`
     for all `0 < k` and `0 < m`, while `shear_binaryLyapunovExponent_eq_neg` and
     `shear_binaryLyapunovExponent_le_of_neg` extend this bound to `k < 0` and `m < 0`.
   * `tendsto_sturmanThiffeaultBound_sub_asymptotic`, `eventually_sturmanThiffeaultBound_lt_shear`,
     and `exists_shear_lt_sturmanThiffeaultBound_near_zero` establish the asymptotic growth
     `c / 4 + (1 / 2) log k` on `m = k` and the exact crossover regime: Sturman–Thiffeault is
     tighter for large `k * m`, whereas `log(1 + √(km) / 2)` is tighter for small `k * m`.
2. **Concrete Examples (1)–(6)**:
   * **Example (1)** (`A(1), B(1)` and `A(k), B(k⁻¹)` for `0 < k` or `k < 0`):
     `λ ≤ log (3 / 2) ∈ (0.405, 0.406)` is strictly tighter than
     `sturmanThiffeaultBound 1.0157 k k⁻¹ ∈ (0.513, 0.514)`.
   * **Example (2)** (`A(2), B(2)`): `λ ≤ log 2 ∈ (0.693, 0.694)` while
     `sturmanThiffeaultBound 1.0157 2 2 ∈ (0.684, 0.685) < log 2`.
   * **Example (3)** (`A(k), B(k)` for `0 < k` or `k < 0`): diagonal `λ ≤ log (1 + |k| / 2)` plus
     asymptotic dominance.
   * **Example (4)** (Pollicott's matrices): `λ ≤ log ((7 + √33) / 4) ∈ (1.1585, 1.1595)` above
     Pollicott's approximation `1.1433`.
   * **Example (5)** (Jurga–Morris matrices `[[3, 1], [1, 3]]`, `[[5, 2], [2, 5]]`): `μ = 11 / 2`
     with `λ ≤ log (11 / 2) ∈ (1.704, 1.706)` above Jurga–Morris's `1.66`.
   * **Example (6)** (signed factor `[[1, -1], [0, 1]]` with `[[1, 2], [2, 1]]`):
     `ex6Expectation = [[1, 1 / 2], [1, 1]]` is strictly positive with Perron eigenvalue
     `μ = 1 + √(1 / 2) ∈ (1.707, 1.708)` and `log μ ∈ (0.534, 0.535)`. We prove
     `ex6_lyapunovExponent_le : binaryLyapunovExponent ex6A ex6B (1 / 2) ... ≤ (Real.log μ : EReal)`
     via 4-step Frobenius submultiplicativity
     (`binaryLyapunovExponent_le_div_integral_log_of_submult`).
3. **Pollicott2 series `A₁(t), A₂(t)` (`t > 0`, Subsection 4.1)**:
   * `pollicottSeriesExpectation t` has distinct real eigenvalues with largest eigenvalue
     `t + 3 / 2`, yielding `λ ≤ log (t + 3 / 2)` (`pollicottSeries_lyapunovExponent_le`).
   * `pollicottSeries_numerical_comparisons` certifies all seven parameter comparisons at
     `t ∈ {2, 1, 0.5, 0.4, 0.3, 0.2, 0.1}`: tighter than Pollicott2 at `t = 0.5, 0.4` and larger at
     `t = 2, 1, 0.3, 0.2, 0.1`.
4. **Section 2.2 signed-entry and Section 1 singular-matrix Lyapunov bounds**:
   * `sec22_lyapunovExponent_le_sharp` (`λ ≤ log ((5 + √17) / 4)`) and `sec22_lyapunovExponent_le`
     (`λ ≤ log (1 + √2)`) for `sec22A = [[-2, 1], [3, 1]]` and `sec22B = [[1, 0], [1, 1]]`.
   * `singular_lyapunovExponent_le` (`λ ≤ log ((1 + √5) / 2)`) for the singular pair
     `singularA = [[0, 0], [2, 1]]` and `singularB = [[0, 2], [0, 1]]`.

## Main declarations

* `Papers.arxiv_2509_18944.sturmanThiffeaultBound`,
  `Papers.arxiv_2509_18944.shear_binaryLyapunovExponent_le`,
  `Papers.arxiv_2509_18944.shear_binaryLyapunovExponent_eq_neg`,
  `Papers.arxiv_2509_18944.shear_binaryLyapunovExponent_le_of_neg`,
  `Papers.arxiv_2509_18944.tendsto_sturmanThiffeaultBound_sub_asymptotic`,
  `Papers.arxiv_2509_18944.eventually_sturmanThiffeaultBound_lt_shear`,
  `Papers.arxiv_2509_18944.exists_shear_lt_sturmanThiffeaultBound_near_zero`
* `Papers.arxiv_2509_18944.shear_one_lyapunovExponent_le`,
  `Papers.arxiv_2509_18944.shear_inv_lyapunovExponent_le`,
  `Papers.arxiv_2509_18944.shear_inv_lyapunovExponent_le_of_neg`,
  `Papers.arxiv_2509_18944.ex1_log_bounds`
* `Papers.arxiv_2509_18944.shear_two_lyapunovExponent_le`,
  `Papers.arxiv_2509_18944.ex2_log_bounds`
* `Papers.arxiv_2509_18944.shear_diag_lyapunovExponent_le`,
  `Papers.arxiv_2509_18944.shear_diag_lyapunovExponent_le_of_neg`,
  `Papers.arxiv_2509_18944.ex3_asymptotic_and_crossover`
* `Papers.arxiv_2509_18944.pollicott_lyapunovExponent_le`,
  `Papers.arxiv_2509_18944.ex4_log_bounds`
* `Papers.arxiv_2509_18944.jurgaA`, `Papers.arxiv_2509_18944.jurgaB`,
  `Papers.arxiv_2509_18944.jurgaExpectation`,
  `Papers.arxiv_2509_18944.isLargestPosEigenvalue_jurgaExpectation`,
  `Papers.arxiv_2509_18944.jurga_lyapunovExponent_le`,
  `Papers.arxiv_2509_18944.ex5_log_bounds`
* `Papers.arxiv_2509_18944.ex6A`, `Papers.arxiv_2509_18944.ex6B`,
  `Papers.arxiv_2509_18944.ex6Expectation`,
  `Papers.arxiv_2509_18944.isLargestPosEigenvalue_ex6Expectation`,
  `Papers.arxiv_2509_18944.ex6_root_and_log_bounds`,
  `Papers.arxiv_2509_18944.ex6_lyapunovExponent_le`
* `Papers.arxiv_2509_18944.pollicottSeriesA₁`,
  `Papers.arxiv_2509_18944.pollicottSeriesA₁_def`,
  `Papers.arxiv_2509_18944.pollicottSeriesA₂`,
  `Papers.arxiv_2509_18944.pollicottSeriesA₂_def`,
  `Papers.arxiv_2509_18944.pollicottSeriesExpectation`,
  `Papers.arxiv_2509_18944.isLargestPosEigenvalue_pollicottSeriesExpectation`,
  `Papers.arxiv_2509_18944.pollicottSeries_lyapunovExponent_le`,
  `Papers.arxiv_2509_18944.pollicottSeries_numerical_comparisons`
* `Papers.arxiv_2509_18944.sec22_lyapunovExponent_le_sharp`,
  `Papers.arxiv_2509_18944.sec22_lyapunovExponent_le`,
  `Papers.arxiv_2509_18944.singular_lyapunovExponent_le`

## Source correspondence

* `Lyapunov_exp.tex` (`arXiv:2509.18944v5`, 2026-07-28):
  * `Section 1` singular example (L114-116): singular pair `A = [[0, 0], [2, 1]]`,
    `B = [[0, 2], [0, 1]]` at `p = 1 / 2` with dominant eigenvalue `(1 + √5) / 2`
    (`singular_lyapunovExponent_le`).
  * `§2.2` (`\label{growthav1-1}`, L181-201): signed-entry pair `A = [[-2, 1], [3, 1]]`,
    `B = [[1, 0], [1, 1]]` at `p = 1 / 2` with sharp bound `log ((5 + √17) / 4)`
    (`sec22_lyapunovExponent_le_sharp`) and relaxed bound `log (1 + √2)`
    (`sec22_lyapunovExponent_le`).
  * `Section 4` (`\label{Examples}`, L332-411): `(A(k), B(m))` shear family (both positive and
    negative parameters, L343), Sturman–Thiffeault bound, and large-vs-small `km` comparison.
  * Example (1) (L350): `(A(1), B(1))` and `(A(k), B(1/k))` (`0 < k` and `k < 0`) with `μ = 1.5`,
    `log 1.5 ≈ 0.405 < 0.514`.
  * Example (2) (L353): `(A(2), B(2))` with `μ = 2`, `0.684 < log 2 ≈ 0.693`.
  * Example (3) (L356): `(A(k), B(k))` (`0 < k` and `k < 0`) asymptotic comparison
    `c/4 + (1/2) log k` vs `log(1 + k/2)`.
  * Example (4) (L359-361): Pollicott's matrices with `μ = (7 + √33) / 4`,
    `log μ ≈ 1.159 > 1.1433`.
  * Example (5) (L364-366): Jurga–Morris matrices with `μ = 5.5`, `log 5.5 ≈ 1.705 > 1.66`.
  * Example (6) (L369-371): signed pair `([[1, -1], [0, 1]], [[1, 2], [2, 1]])` with
    `μ = 1 + √(1/2) ≈ 1.707`, `log μ ≈ 0.535`.
  * Subsection 4.1 (L375-411): Pollicott2 series `A₁(t), A₂(t)` (`t > 0`), `μ = t + 1.5`,
    and the seven comparisons at `t ∈ {2, 1, 0.5, 0.4, 0.3, 0.2, 0.1}`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix Topology Papers.arxiv_2509_18944

namespace Papers.arxiv_2509_18944

/-! ### Part 1: DRY Taylor logarithm enclosure and `2 × 2` spectral helpers -/

section Helpers

private lemma log_one_sub_bounds {x : ℝ} (hx : |x| < 1) (n : ℕ) :
    -(∑ i ∈ Finset.range n, x ^ (i + 1) / ((i : ℝ) + 1)) - |x| ^ (n + 1) / (1 - |x|) ≤
      Real.log (1 - x) ∧
    Real.log (1 - x) ≤
      -(∑ i ∈ Finset.range n, x ^ (i + 1) / ((i : ℝ) + 1)) + |x| ^ (n + 1) / (1 - |x|) := by
  have h := Real.abs_log_sub_add_sum_range_le hx n
  rw [abs_le] at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

private lemma lt_log_of_mul_one_sub {y b x bound : ℝ} (hb : 0 < b) (hx : |x| < 1) (n : ℕ)
    (hy : y = b * (1 - x))
    (hbound : bound <
      Real.log b - (∑ i ∈ Finset.range n, x ^ (i + 1) / ((i : ℝ) + 1)) -
        |x| ^ (n + 1) / (1 - |x|)) :
    bound < Real.log y := by
  have h1x : 0 < 1 - x := sub_pos.mpr (abs_lt.mp hx).2
  rw [hy, Real.log_mul hb.ne' h1x.ne']
  linarith [(log_one_sub_bounds hx n).1]

private lemma log_lt_of_mul_one_sub {y b x bound : ℝ} (hb : 0 < b) (hx : |x| < 1) (n : ℕ)
    (hy : y = b * (1 - x))
    (hbound :
      Real.log b - (∑ i ∈ Finset.range n, x ^ (i + 1) / ((i : ℝ) + 1)) +
        |x| ^ (n + 1) / (1 - |x|) < bound) :
    Real.log y < bound := by
  have h1x : 0 < 1 - x := sub_pos.mpr (abs_lt.mp hx).2
  rw [hy, Real.log_mul hb.ne' h1x.ne']
  linarith [(log_one_sub_bounds hx n).2]

private lemma fin_two_spectral_of_roots {M : Matrix (Fin 2) (Fin 2) ℝ} (μ ν₂ : ℝ)
    (hμ_pos : 0 < μ) (hν_lt : ν₂ < μ)
    (hsum : μ + ν₂ = M 0 0 + M 1 1) (hmul : μ * ν₂ = M 0 0 * M 1 1 - M 0 1 * M 1 0) :
    HasDistinctRealEigenvalues M ∧ IsLargestPosEigenvalue M μ := by
  have hdisc : 0 < (M 0 0 + M 1 1) ^ 2 - 4 * (M 0 0 * M 1 1 - M 0 1 * M 1 0) := by
    have hsq : 0 < (μ - ν₂) ^ 2 := sq_pos_of_pos (sub_pos.mpr hν_lt)
    rw [← hsum, ← hmul]
    linarith
  have hdist : HasDistinctRealEigenvalues M :=
    hasDistinctRealEigenvalues_fin_two_of_disc_pos M hdisc
  have hroot_iff : ∀ r : ℝ, M.charpoly.IsRoot r ↔ r = μ ∨ r = ν₂ := by
    intro r
    rw [Polynomial.IsRoot.def, charpoly_fin_two M, ← hsum, ← hmul]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    have hfac : r ^ 2 - (μ + ν₂) * r + μ * ν₂ = (r - μ) * (r - ν₂) := by ring
    rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  refine ⟨hdist, isLargestPosEigenvalue_iff.mpr
    ⟨hμ_pos, (hroot_iff μ).mpr (Or.inl rfl), fun r hr ↦ ?_⟩⟩
  rcases (hroot_iff r).mp hr with rfl | rfl
  · exact le_rfl
  · exact hν_lt.le

private lemma log_three_div_two_bounds :
    (0.405 : ℝ) < Real.log (3 / 2) ∧ Real.log (3 / 2) < 0.406 := by
  rw [Real.log_div (by norm_num) (by norm_num)]
  have h2a := Real.log_two_gt_d9
  have h2b := Real.log_two_lt_d9
  have h3a := Real.log_three_gt_d9
  have h3b := Real.log_three_lt_d9
  exact ⟨by linarith, by linarith⟩

private lemma log_five_div_two_bounds :
    (0.9162 : ℝ) < Real.log (5 / 2) ∧ Real.log (5 / 2) < 0.9163 := by
  rw [Real.log_div (by norm_num) (by norm_num)]
  have h2a := Real.log_two_gt_d9
  have h2b := Real.log_two_lt_d9
  have h5a := Real.log_five_gt_d9
  have h5b := Real.log_five_lt_d9
  exact ⟨by linarith, by linarith⟩

private lemma log_five_thirds_eq :
    Real.log (5 / 3 : ℝ) = Real.log 5 - Real.log 3 :=
  Real.log_div (by norm_num) (by norm_num)

private lemma log_sixteen_fifths_eq :
    Real.log (16 / 5 : ℝ) = 4 * Real.log 2 - Real.log 5 := by
  rw [Real.log_div (by norm_num) (by norm_num), show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
  norm_num

private lemma log_eighteen_fifths_eq :
    Real.log (18 / 5 : ℝ) = 2 * Real.log 3 + Real.log 2 - Real.log 5 := by
  rw [Real.log_div (by norm_num) (by norm_num), show (18 : ℝ) = 3 ^ 2 * 2 by norm_num,
    Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  norm_num

end Helpers

/-! ### Part 2: Sturman–Thiffeault comparison for `(A(k), B(m))` -/

section SturmanThiffeault

/-- The Sturman–Thiffeault analytical upper bound
`(c + Real.log (Real.sqrt (k * m) + (Real.sqrt (k * m))⁻¹) + (1 / 2) * Real.log (1 + k * m)) / 4`
for random products of the shear matrices `shearA k` and `shearB m` at `p = 1 / 2`. -/
noncomputable def sturmanThiffeaultBound (c k m : ℝ) : ℝ :=
  (c + Real.log (Real.sqrt (k * m) + (Real.sqrt (k * m))⁻¹) + (1 / 2) * Real.log (1 + k * m)) / 4

/-- Explicit unfolding of `sturmanThiffeaultBound`. -/
theorem sturmanThiffeaultBound_def (c k m : ℝ) :
    sturmanThiffeaultBound c k m =
      (c + Real.log (Real.sqrt (k * m) + (Real.sqrt (k * m))⁻¹) +
        (1 / 2) * Real.log (1 + k * m)) / 4 := by
  rfl

/-- On the diagonal `m = k` with `0 < k`, `sturmanThiffeaultBound c k k` simplifies to
`(c + Real.log (k + k⁻¹) + (1 / 2) * Real.log (1 + k ^ 2)) / 4`. -/
theorem sturmanThiffeaultBound_eq_diag (c : ℝ) {k : ℝ} (hk : 0 < k) :
    sturmanThiffeaultBound c k k =
      (c + Real.log (k + k⁻¹) + (1 / 2) * Real.log (1 + k ^ 2)) / 4 := by
  rw [sturmanThiffeaultBound_def, Real.sqrt_mul_self hk.le, sq]

/-- Two algebraic normal forms for `sturmanThiffeaultBound c k m` in terms of `u = √(k * m)` for
`0 < k` and `0 < m`:
1. `c / 4 + Real.log u / 2 + (3 / 8) * Real.log (1 + (u ^ 2)⁻¹)` (large-`km` expansion);
2. `(c - Real.log u + (3 / 2) * Real.log (1 + u ^ 2)) / 4` (small-`km` expansion). -/
theorem sturmanThiffeaultBound_eq_sqrt (c : ℝ) {k m : ℝ} (hk : 0 < k) (hm : 0 < m) :
    let u := Real.sqrt (k * m)
    sturmanThiffeaultBound c k m =
        c / 4 + Real.log u / 2 + (3 / 8) * Real.log (1 + (u ^ 2)⁻¹) ∧
      sturmanThiffeaultBound c k m =
        (c - Real.log u + (3 / 2) * Real.log (1 + u ^ 2)) / 4 := by
  intro u
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (mul_pos hk hm)
  have hu_sq : u ^ 2 = k * m := Real.sq_sqrt (mul_pos hk hm).le
  have h1u2_pos : 0 < 1 + u ^ 2 := by positivity
  have h1inv_pos : 0 < 1 + (u ^ 2)⁻¹ := by positivity
  have hsum_eq1 : u + u⁻¹ = u * (1 + (u ^ 2)⁻¹) := by
    have hu0 : u ≠ 0 := hu_pos.ne'
    field_simp
  have hsum_eq2 : u + u⁻¹ = u⁻¹ * (1 + u ^ 2) := by
    have hu0 : u ≠ 0 := hu_pos.ne'
    field_simp
    ring
  have hkm_eq : 1 + k * m = u ^ 2 * (1 + (u ^ 2)⁻¹) := by
    rw [← hu_sq]
    have hu0 : u ≠ 0 := hu_pos.ne'
    field_simp
    ring
  have hlog1 : Real.log (u + u⁻¹) = Real.log u + Real.log (1 + (u ^ 2)⁻¹) := by
    rw [hsum_eq1, Real.log_mul hu_pos.ne' h1inv_pos.ne']
  have hlog2 : Real.log (u + u⁻¹) = -Real.log u + Real.log (1 + u ^ 2) := by
    rw [hsum_eq2, Real.log_mul (inv_pos.mpr hu_pos).ne' h1u2_pos.ne', Real.log_inv]
  have hlog_km1 : Real.log (1 + k * m) = 2 * Real.log u + Real.log (1 + (u ^ 2)⁻¹) := by
    rw [hkm_eq, Real.log_mul (pow_pos hu_pos 2).ne' h1inv_pos.ne', Real.log_pow]
    norm_num
  have hlog_km2 : Real.log (1 + k * m) = Real.log (1 + u ^ 2) := by rw [hu_sq]
  rw [sturmanThiffeaultBound_def]
  change (c + Real.log (u + u⁻¹) + (1 / 2) * Real.log (1 + k * m)) / 4 = _ ∧
    (c + Real.log (u + u⁻¹) + (1 / 2) * Real.log (1 + k * m)) / 4 = _
  constructor
  · rw [hlog1, hlog_km1]
    ring
  · rw [hlog2, hlog_km2]
    ring

/-- **Lyapunov exponent upper bound for the `(A(k), B(m))` shear family (L341–344)**:
for `0 < k` and `0 < m`,
`binaryLyapunovExponent (shearA k) (shearB m) (1 / 2) ... ≤ (Real.log (1 + √(k * m) / 2) : EReal)`.
-/
theorem shear_binaryLyapunovExponent_le {k m : ℝ} (hk : 0 < k) (hm : 0 < m) :
    binaryLyapunovExponent (shearA k) (shearB m) (1 / 2) (by norm_num) (by norm_num) ≤
      (Real.log (1 + Real.sqrt (k * m) / 2) : EReal) :=
  binaryLyapunovExponent_le_erealLog_of_nonneg (by norm_num) (by norm_num)
    (shearA_nonneg hk.le) (shearB_nonneg hm.le)
    (by rw [← shearExpectation_def]; exact isLargestPosEigenvalue_shearExpectation hk hm)

/-- **Negative-parameter shear Lyapunov invariance**: simultaneous sign reversal `(k, m) ↦ (-k, -m)`
preserves the binary Lyapunov exponent of `(shearA k, shearB m)` for every `p ∈ [0, 1]`. -/
theorem shear_binaryLyapunovExponent_eq_neg (k m : ℝ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binaryLyapunovExponent (shearA (-k)) (shearB (-m)) p hp0 hp1 =
      binaryLyapunovExponent (shearA k) (shearB m) p hp0 hp1 := by
  obtain ⟨ω, ht1, ht2⟩ :=
    ((ae_tendsto_erealLog_matrixMaxNorm_div_binaryLyapunovExponent
        (shearA (-k)) (shearB (-m)) hp0 hp1).and
      (ae_tendsto_erealLog_matrixMaxNorm_div_binaryLyapunovExponent
        (shearA k) (shearB m) hp0 hp1)).exists
  simp_rw [matrixMaxNorm_binaryRandMatProd_shear_neg] at ht1
  exact tendsto_nhds_unique ht1 ht2

/-- **Negative-parameter shear Lyapunov upper bound**: for `k < 0` and `m < 0`,
`binaryLyapunovExponent (shearA k) (shearB m) (1 / 2) ... ≤ (Real.log (1 + √(k * m) / 2) : EReal)`.
-/
theorem shear_binaryLyapunovExponent_le_of_neg {k m : ℝ} (hk : k < 0) (hm : m < 0) :
    binaryLyapunovExponent (shearA k) (shearB m) (1 / 2) (by norm_num) (by norm_num) ≤
      (Real.log (1 + Real.sqrt (k * m) / 2) : EReal) := by
  have h := shear_binaryLyapunovExponent_le (neg_pos.mpr hk) (neg_pos.mpr hm)
  rwa [neg_mul_neg, shear_binaryLyapunovExponent_eq_neg] at h

/-- **Asymptotic limit of the diagonal Sturman–Thiffeault bound (L356)**:
`sturmanThiffeaultBound c k k - (c / 4 + Real.log k / 2) → 0` as `k → ∞`. -/
theorem tendsto_sturmanThiffeaultBound_sub_asymptotic (c : ℝ) :
    Tendsto (fun k : ℝ ↦ sturmanThiffeaultBound c k k - (c / 4 + Real.log k / 2))
      atTop (𝓝 0) := by
  have hinv : Tendsto (fun k : ℝ ↦ (1 : ℝ) + (k ^ 2)⁻¹) atTop (𝓝 1) := by
    have hpow : Tendsto (fun k : ℝ ↦ k ^ 2) atTop atTop :=
      tendsto_pow_atTop (by norm_num)
    have hpow_inv : Tendsto (fun k : ℝ ↦ (k ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hpow
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hpow_inv
  have hlog : Tendsto (fun k : ℝ ↦ (3 / 8 : ℝ) * Real.log (1 + (k ^ 2)⁻¹)) atTop (𝓝 0) := by
    have h1 := ((Real.continuousAt_log one_ne_zero).tendsto.comp hinv).const_mul (3 / 8 : ℝ)
    simpa only [Function.comp_def, Real.log_one, mul_zero] using h1
  refine hlog.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
  have hsq := (sturmanThiffeaultBound_eq_sqrt c hk hk).1
  rw [Real.sqrt_mul_self hk.le] at hsq
  linarith

/-- **Large-`km` crossover (L346–347)**: for every `c : ℝ`, once `k * m` is sufficiently large
(`K ≤ k * m`), the Sturman–Thiffeault bound is strictly tighter than `Real.log (1 + √(k * m) / 2)`.
-/
theorem eventually_sturmanThiffeaultBound_lt_shear (c : ℝ) :
    ∃ K > 0, ∀ k m : ℝ, 0 < k → 0 < m → K ≤ k * m →
      sturmanThiffeaultBound c k m < Real.log (1 + Real.sqrt (k * m) / 2) := by
  let U : ℝ := max 1 (Real.exp (2 * (c / 4 + (11 / 8) * Real.log 2) + 1))
  have hU1 : 1 ≤ U := le_max_left _ _
  have hU_pos : 0 < U := zero_lt_one.trans_le hU1
  refine ⟨U ^ 2, pow_pos hU_pos 2, fun k m hk hm hkm ↦ ?_⟩
  set u : ℝ := Real.sqrt (k * m)
  have hu_ge : U ≤ u := by
    rw [← Real.sqrt_sq hU_pos.le]
    exact Real.sqrt_le_sqrt hkm
  have hu1 : 1 ≤ u := hU1.trans hu_ge
  have hu_pos : 0 < u := zero_lt_one.trans_le hu1
  have hlog_u : 2 * (c / 4 + (11 / 8) * Real.log 2) + 1 ≤ Real.log u := by
    calc
      2 * (c / 4 + (11 / 8) * Real.log 2) + 1
        = Real.log (Real.exp (2 * (c / 4 + (11 / 8) * Real.log 2) + 1)) :=
          (Real.log_exp _).symm
      _ ≤ Real.log U := Real.log_le_log (Real.exp_pos _) (le_max_right _ _)
      _ ≤ Real.log u := Real.log_le_log hU_pos hu_ge
  have hinv_le : 1 + (u ^ 2)⁻¹ ≤ 2 := by
    have hu2 : 1 ≤ u ^ 2 := by nlinarith
    have : (u ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hu2
    linarith
  have hlog_inv : Real.log (1 + (u ^ 2)⁻¹) ≤ Real.log 2 :=
    Real.log_le_log (by positivity) hinv_le
  have hshear_gt : Real.log u - Real.log 2 < Real.log (1 + u / 2) := by
    rw [← Real.log_div hu_pos.ne' (by norm_num)]
    exact Real.log_lt_log (by positivity) (by linarith)
  have hst := (sturmanThiffeaultBound_eq_sqrt c hk hm).1
  change sturmanThiffeaultBound c k m =
    c / 4 + Real.log u / 2 + (3 / 8) * Real.log (1 + (u ^ 2)⁻¹) at hst
  linarith

/-- **Small-`km` crossover (L346–347)**: for every `c : ℝ`, once `k * m` is sufficiently small
(`0 < k * m < δ`), `Real.log (1 + √(k * m) / 2)` is strictly tighter than the Sturman–Thiffeault
bound. -/
theorem exists_shear_lt_sturmanThiffeaultBound_near_zero (c : ℝ) :
    ∃ δ > 0, ∀ k m : ℝ, 0 < k → 0 < m → k * m < δ →
      Real.log (1 + Real.sqrt (k * m) / 2) < sturmanThiffeaultBound c k m := by
  let U : ℝ := min 1 (Real.exp (c - 4 * Real.log (3 / 2) - 1))
  have hU_pos : 0 < U := lt_min zero_lt_one (Real.exp_pos _)
  refine ⟨U ^ 2, pow_pos hU_pos 2, fun k m hk hm hkm ↦ ?_⟩
  set u : ℝ := Real.sqrt (k * m)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (mul_pos hk hm)
  have hu_lt : u < U := by
    rw [← Real.sqrt_sq hU_pos.le]
    exact Real.sqrt_lt_sqrt (mul_pos hk hm).le hkm
  have hu1 : u < 1 := hu_lt.trans_le (min_le_left _ _)
  have hshear_lt : Real.log (1 + u / 2) < Real.log (3 / 2) :=
    Real.log_lt_log (by positivity) (by linarith)
  have hlog_u : Real.log u < c - 4 * Real.log (3 / 2) - 1 := by
    calc
      Real.log u < Real.log U := Real.log_lt_log hu_pos hu_lt
      _ ≤ Real.log (Real.exp (c - 4 * Real.log (3 / 2) - 1)) :=
          Real.log_le_log hU_pos (min_le_right _ _)
      _ = c - 4 * Real.log (3 / 2) - 1 := Real.log_exp _
  have hlog_sq_pos : 0 ≤ Real.log (1 + u ^ 2) :=
    Real.log_nonneg (by nlinarith [sq_nonneg u])
  have hst := (sturmanThiffeaultBound_eq_sqrt c hk hm).2
  change sturmanThiffeaultBound c k m =
    (c - Real.log u + (3 / 2) * Real.log (1 + u ^ 2)) / 4 at hst
  linarith

end SturmanThiffeault

/-! ### Part 3: Concrete Section 4 examples (1)–(5) -/

section ExamplesOneToFive

/-- **Example (1), case `(A(1), B(1))` (L350)**:
`binaryLyapunovExponent (shearA 1) (shearB 1) (1 / 2) ... ≤ (Real.log (3 / 2) : EReal)`. -/
theorem shear_one_lyapunovExponent_le :
    binaryLyapunovExponent (shearA 1) (shearB 1) (1 / 2) (by norm_num) (by norm_num) ≤
      (Real.log (3 / 2) : EReal) := by
  have h := shear_binaryLyapunovExponent_le (k := 1) (m := 1) one_pos one_pos
  have hval : (1 : ℝ) + Real.sqrt (1 * 1) / 2 = 3 / 2 := by norm_num
  rwa [hval] at h

/-- **Example (1), general `(A(k), B(k⁻¹))` (L350)**: for every `0 < k`,
`binaryLyapunovExponent (shearA k) (shearB k⁻¹) (1 / 2) ... ≤ (Real.log (3 / 2) : EReal)`. -/
theorem shear_inv_lyapunovExponent_le {k : ℝ} (hk : 0 < k) :
    binaryLyapunovExponent (shearA k) (shearB k⁻¹) (1 / 2) (by norm_num) (by norm_num) ≤
      (Real.log (3 / 2) : EReal) := by
  have h := shear_binaryLyapunovExponent_le hk (inv_pos.mpr hk)
  have hval : (1 : ℝ) + Real.sqrt (k * k⁻¹) / 2 = 3 / 2 := by
    rw [mul_inv_cancel₀ hk.ne', Real.sqrt_one]
    norm_num
  rwa [hval] at h

/-- **Example (1), negative `(A(k), B(k⁻¹))`**: for every `k < 0`,
`binaryLyapunovExponent (shearA k) (shearB k⁻¹) (1 / 2) ... ≤ (Real.log (3 / 2) : EReal)`. -/
theorem shear_inv_lyapunovExponent_le_of_neg {k : ℝ} (hk : k < 0) :
    binaryLyapunovExponent (shearA k) (shearB k⁻¹) (1 / 2) (by norm_num) (by norm_num) ≤
      (Real.log (3 / 2) : EReal) := by
  have h := shear_binaryLyapunovExponent_le_of_neg hk (inv_lt_zero.mpr hk)
  have hval : (1 : ℝ) + Real.sqrt (k * k⁻¹) / 2 = 3 / 2 := by
    rw [mul_inv_cancel₀ hk.ne, Real.sqrt_one]
    norm_num
  rwa [hval] at h

/-- **Example (1) numerical certification (L350)**: for every `0 < k`,
`0.405 < Real.log (3 / 2) < 0.406`, `0.513 < sturmanThiffeaultBound 1.0157 k k⁻¹ < 0.514`, and
`Real.log (3 / 2) < sturmanThiffeaultBound 1.0157 k k⁻¹`. -/
theorem ex1_log_bounds {k : ℝ} (hk : 0 < k) :
    (0.405 : ℝ) < Real.log (3 / 2) ∧ Real.log (3 / 2) < 0.406 ∧
    (0.513 : ℝ) < sturmanThiffeaultBound 1.0157 k k⁻¹ ∧
      sturmanThiffeaultBound 1.0157 k k⁻¹ < 0.514 ∧
    Real.log (3 / 2) < sturmanThiffeaultBound 1.0157 k k⁻¹ := by
  have hst : sturmanThiffeaultBound 1.0157 k k⁻¹ =
      (1.0157 + (3 / 2) * Real.log 2) / 4 := by
    rw [sturmanThiffeaultBound_def, mul_inv_cancel₀ hk.ne', Real.sqrt_one]
    norm_num
    ring
  obtain ⟨h32_lo, h32_hi⟩ := log_three_div_two_bounds
  have h2a := Real.log_two_gt_d9
  have h2b := Real.log_two_lt_d9
  rw [hst]
  exact ⟨h32_lo, h32_hi, by linarith, by linarith, by linarith⟩

/-- **Example (2) (`A(2), B(2)`, L353)**:
`binaryLyapunovExponent (shearA 2) (shearB 2) (1 / 2) ... ≤ (Real.log 2 : EReal)`. -/
theorem shear_two_lyapunovExponent_le :
    binaryLyapunovExponent (shearA 2) (shearB 2) (1 / 2) (by norm_num) (by norm_num) ≤
      (Real.log 2 : EReal) := by
  have h := shear_binaryLyapunovExponent_le (k := 2) (m := 2) (by norm_num) (by norm_num)
  have hval : (1 : ℝ) + Real.sqrt (2 * 2) / 2 = 2 := by
    rw [show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  rwa [hval] at h

/-- **Example (2) numerical certification (L353)**:
`0.693 < Real.log 2 < 0.694`, `0.684 < sturmanThiffeaultBound 1.0157 2 2 < 0.685`, and
`sturmanThiffeaultBound 1.0157 2 2 < Real.log 2`. -/
theorem ex2_log_bounds :
    (0.693 : ℝ) < Real.log 2 ∧ Real.log 2 < 0.694 ∧
    (0.684 : ℝ) < sturmanThiffeaultBound 1.0157 2 2 ∧
      sturmanThiffeaultBound 1.0157 2 2 < 0.685 ∧
    sturmanThiffeaultBound 1.0157 2 2 < Real.log 2 := by
  have hst : sturmanThiffeaultBound 1.0157 2 2 =
      (1.0157 + (3 / 2) * Real.log 5 - Real.log 2) / 4 := by
    rw [sturmanThiffeaultBound_def,
      show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
    rw [Real.log_div (by norm_num) (by norm_num)]
    ring
  have h2a := Real.log_two_gt_d9
  have h2b := Real.log_two_lt_d9
  have h5a := Real.log_five_gt_d9
  have h5b := Real.log_five_lt_d9
  rw [hst]
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- **Example (3) (`A(k), B(k)`, L356)**: for every `0 < k`,
`binaryLyapunovExponent (shearA k) (shearB k) (1 / 2) ... ≤ (Real.log (1 + k / 2) : EReal)`. -/
theorem shear_diag_lyapunovExponent_le {k : ℝ} (hk : 0 < k) :
    binaryLyapunovExponent (shearA k) (shearB k) (1 / 2) (by norm_num) (by norm_num) ≤
      (Real.log (1 + k / 2) : EReal) := by
  simpa [Real.sqrt_mul_self hk.le] using shear_binaryLyapunovExponent_le hk hk

/-- **Example (3), negative diagonal (`A(k), B(k)`)**: for every `k < 0`,
`binaryLyapunovExponent (shearA k) (shearB k) (1 / 2) ... ≤ (Real.log (1 + |k| / 2) : EReal)`. -/
theorem shear_diag_lyapunovExponent_le_of_neg {k : ℝ} (hk : k < 0) :
    binaryLyapunovExponent (shearA k) (shearB k) (1 / 2) (by norm_num) (by norm_num) ≤
      (Real.log (1 + |k| / 2) : EReal) := by
  simpa [Real.sqrt_mul_self_eq_abs] using shear_binaryLyapunovExponent_le_of_neg hk hk

/-- **Example (3) asymptotic and crossover comparison (L356)**: along `m = k`,
`sturmanThiffeaultBound c k k` is asymptotic to `c / 4 + Real.log k / 2`, strictly beats
`Real.log (1 + k / 2)` for sufficiently large `k`, and is strictly beaten by `Real.log (1 + k / 2)`
for sufficiently small positive `k`. -/
theorem ex3_asymptotic_and_crossover (c : ℝ) :
    Tendsto (fun k : ℝ ↦ sturmanThiffeaultBound c k k - (c / 4 + Real.log k / 2)) atTop (𝓝 0) ∧
    (∃ K > 0, ∀ k : ℝ, K ≤ k → sturmanThiffeaultBound c k k < Real.log (1 + k / 2)) ∧
    (∃ δ > 0, ∀ k : ℝ, 0 < k → k < δ → Real.log (1 + k / 2) < sturmanThiffeaultBound c k k) := by
  obtain ⟨K₀, hK₀, hlarge⟩ := eventually_sturmanThiffeaultBound_lt_shear c
  obtain ⟨δ₀, hδ₀, hsmall⟩ := exists_shear_lt_sturmanThiffeaultBound_near_zero c
  refine ⟨tendsto_sturmanThiffeaultBound_sub_asymptotic c, ⟨max 1 K₀, by positivity, ?_⟩,
    ⟨min 1 δ₀, lt_min zero_lt_one hδ₀, ?_⟩⟩
  · intro k hk
    have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one ((le_max_left 1 K₀).trans hk)
    have hK0k : K₀ ≤ k := (le_max_right 1 K₀).trans hk
    have hk2 : K₀ ≤ k * k := hK0k.trans (le_mul_of_one_le_right hk_pos.le
      ((le_max_left 1 K₀).trans hk))
    simpa only [Real.sqrt_mul_self hk_pos.le] using hlarge k k hk_pos hk_pos hk2
  · intro k hkp hkd
    have hk1 : k ≤ 1 := (hkd.trans_le (min_le_left 1 δ₀)).le
    have hkd0 : k * k < δ₀ :=
      (mul_le_of_le_one_right hkp.le hk1).trans_lt (hkd.trans_le (min_le_right 1 δ₀))
    simpa only [Real.sqrt_mul_self hkp.le] using hsmall k k hkp hkp hkd0

/-- **Example (4) (Pollicott's matrices, L359–361)**:
`binaryLyapunovExponent pollicottA pollicottB (1 / 2) ... ≤ (Real.log ((7 + √33) / 4) : EReal)`. -/
theorem pollicott_lyapunovExponent_le :
    binaryLyapunovExponent pollicottA pollicottB (1 / 2) (by norm_num) (by norm_num) ≤
      (Real.log ((7 + Real.sqrt 33) / 4) : EReal) :=
  binaryLyapunovExponent_le_erealLog_of_nonneg (by norm_num) (by norm_num)
    pollicottA_nonneg pollicottB_nonneg
    (by rw [← pollicottExpectation_def]; exact isLargestPosEigenvalue_pollicottExpectation)

/-- **Example (4) numerical certification (L359–361)**:
`1.1585 < Real.log ((7 + √33) / 4) < 1.1595` and `1.1433 < Real.log ((7 + √33) / 4)`. -/
theorem ex4_log_bounds :
    (1.1585 : ℝ) < Real.log ((7 + Real.sqrt 33) / 4) ∧
    Real.log ((7 + Real.sqrt 33) / 4) < 1.1595 ∧
    (1.1433 : ℝ) < Real.log ((7 + Real.sqrt 33) / 4) := by
  obtain ⟨hlo_r, hhi_r⟩ := pollicott_root_bounds
  have hlog_lo : Real.log 3.186 < Real.log ((7 + Real.sqrt 33) / 4) :=
    Real.log_lt_log (by norm_num) hlo_r
  have hlog_hi : Real.log ((7 + Real.sqrt 33) / 4) < Real.log 3.187 :=
    Real.log_lt_log (by linarith) hhi_r
  have h2a := Real.log_two_gt_d9
  have h2b := Real.log_two_lt_d9
  have h5a := Real.log_five_gt_d9
  have h5b := Real.log_five_lt_d9
  have h3186 : (1.1585 : ℝ) < Real.log 3.186 := by
    refine lt_log_of_mul_one_sub (b := 16 / 5) (x := 7 / 1600) (by norm_num) (by norm_num) 2
      (by norm_num) ?_
    rw [log_sixteen_fifths_eq]
    norm_num [Finset.sum_range_succ]
    linarith
  have h3187 : Real.log 3.187 < 1.1595 := by
    refine log_lt_of_mul_one_sub (b := 16 / 5) (x := 13 / 3200) (by norm_num) (by norm_num) 2
      (by norm_num) ?_
    rw [log_sixteen_fifths_eq]
    norm_num [Finset.sum_range_succ]
    linarith
  exact ⟨h3186.trans hlog_lo, hlog_hi.trans h3187, by linarith⟩

/-- Jurga–Morris's first `2 × 2` positive matrix `[[3, 1], [1, 3]]` (Example (5), L365). -/
def jurgaA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![3, 1], ![1, 3]]

/-- Explicit unfolding of `jurgaA`. -/
theorem jurgaA_def : jurgaA = Matrix.of ![![3, 1], ![1, 3]] := by rfl

/-- Entrywise evaluation of `jurgaA`. -/
@[simp, grind =]
theorem jurgaA_apply (i j : Fin 2) : jurgaA i j = ![![3, 1], ![1, 3]] i j := by rfl

/-- Every entry of `jurgaA` is nonnegative. -/
theorem jurgaA_nonneg (i j : Fin 2) : 0 ≤ jurgaA i j := by
  fin_cases i <;> fin_cases j <;> simp

/-- Jurga–Morris's second `2 × 2` positive matrix `[[5, 2], [2, 5]]` (Example (5), L365). -/
def jurgaB : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![5, 2], ![2, 5]]

/-- Explicit unfolding of `jurgaB`. -/
theorem jurgaB_def : jurgaB = Matrix.of ![![5, 2], ![2, 5]] := by rfl

/-- Entrywise evaluation of `jurgaB`. -/
@[simp, grind =]
theorem jurgaB_apply (i j : Fin 2) : jurgaB i j = ![![5, 2], ![2, 5]] i j := by rfl

/-- Every entry of `jurgaB` is nonnegative. -/
theorem jurgaB_nonneg (i j : Fin 2) : 0 ≤ jurgaB i j := by
  fin_cases i <;> fin_cases j <;> simp

/-- Expectation matrix `(jurgaA + jurgaB) / 2` for Example (5) at `p = 1 / 2`. -/
noncomputable def jurgaExpectation : Matrix (Fin 2) (Fin 2) ℝ :=
  binaryExpectation (1 / 2) jurgaA jurgaB

/-- Explicit unfolding of `jurgaExpectation`. -/
theorem jurgaExpectation_def :
    jurgaExpectation = binaryExpectation (1 / 2) jurgaA jurgaB := by rfl

/-- Explicit `2 × 2` form `[[4, 3 / 2], [3 / 2, 4]]` of `jurgaExpectation`. -/
theorem jurgaExpectation_eq :
    jurgaExpectation = Matrix.of ![![4, 3 / 2], ![3 / 2, 4]] := by
  ext i j
  rw [jurgaExpectation_def, binaryExpectation_apply]
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- Entrywise evaluation of `jurgaExpectation`. -/
@[simp, grind =]
theorem jurgaExpectation_apply (i j : Fin 2) :
    jurgaExpectation i j = ![![4, 3 / 2], ![3 / 2, 4]] i j := by
  rw [jurgaExpectation_eq]
  rfl

private lemma jurgaExpectation_spectral :
    HasDistinctRealEigenvalues jurgaExpectation ∧
      IsLargestPosEigenvalue jurgaExpectation (11 / 2) :=
  fin_two_spectral_of_roots (11 / 2) (5 / 2) (by norm_num) (by norm_num)
    (by simp; norm_num) (by simp; norm_num)

/-- `jurgaExpectation` has distinct real eigenvalues. -/
theorem hasDistinctRealEigenvalues_jurgaExpectation :
    HasDistinctRealEigenvalues jurgaExpectation :=
  jurgaExpectation_spectral.1

/-- The largest positive eigenvalue of `jurgaExpectation` is `11 / 2` (`5.5`). -/
theorem isLargestPosEigenvalue_jurgaExpectation :
    IsLargestPosEigenvalue jurgaExpectation (11 / 2) :=
  jurgaExpectation_spectral.2

/-- **Example (5) (Jurga–Morris matrices, L364–366)**:
`binaryLyapunovExponent jurgaA jurgaB (1 / 2) ... ≤ (Real.log (11 / 2) : EReal)`. -/
theorem jurga_lyapunovExponent_le :
    binaryLyapunovExponent jurgaA jurgaB (1 / 2) (by norm_num) (by norm_num) ≤
      (Real.log (11 / 2) : EReal) :=
  binaryLyapunovExponent_le_erealLog_of_nonneg (by norm_num) (by norm_num)
    jurgaA_nonneg jurgaB_nonneg
    isLargestPosEigenvalue_jurgaExpectation

/-- **Example (5) numerical certification (L364–366)**:
`1.704 < Real.log (11 / 2) < 1.706` and `1.66 < Real.log (11 / 2)`. -/
theorem ex5_log_bounds :
    (1.704 : ℝ) < Real.log (11 / 2) ∧ Real.log (11 / 2) < 1.706 ∧
    (1.66 : ℝ) < Real.log (11 / 2) := by
  have h5a := Real.log_five_gt_d9
  have h5b := Real.log_five_lt_d9
  have hlo : (1.704 : ℝ) < Real.log (11 / 2) := by
    refine lt_log_of_mul_one_sub (b := 5) (x := -1 / 10) (by norm_num) (by norm_num) 4
      (by norm_num) ?_
    norm_num [Finset.sum_range_succ]
    linarith
  have hhi : Real.log (11 / 2) < 1.706 := by
    refine log_lt_of_mul_one_sub (b := 5) (x := -1 / 10) (by norm_num) (by norm_num) 4
      (by norm_num) ?_
    norm_num [Finset.sum_range_succ]
    linarith
  exact ⟨hlo, hhi, by linarith⟩

end ExamplesOneToFive

/-! ### Part 4: Example (6) — Signed pair with positive expectation matrix (L369–371) -/

section ExampleSix

/-- First matrix `[[1, -1], [0, 1]]` of Example (6) (L370, containing a negative entry). -/
def ex6A : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, -1], ![0, 1]]

/-- Explicit unfolding of `ex6A`. -/
theorem ex6A_def : ex6A = Matrix.of ![![1, -1], ![0, 1]] := by rfl

/-- Entrywise evaluation of `ex6A`. -/
@[simp, grind =]
theorem ex6A_apply (i j : Fin 2) : ex6A i j = ![![1, -1], ![0, 1]] i j := by rfl

/-- Second matrix `[[1, 2], [2, 1]]` of Example (6) (L370–371). -/
def ex6B : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 2], ![2, 1]]

/-- Explicit unfolding of `ex6B`. -/
theorem ex6B_def : ex6B = Matrix.of ![![1, 2], ![2, 1]] := by rfl

/-- Entrywise evaluation of `ex6B`. -/
@[simp, grind =]
theorem ex6B_apply (i j : Fin 2) : ex6B i j = ![![1, 2], ![2, 1]] i j := by rfl

/-- Expectation matrix `(ex6A + ex6B) / 2` for Example (6) at `p = 1 / 2`. -/
noncomputable def ex6Expectation : Matrix (Fin 2) (Fin 2) ℝ :=
  binaryExpectation (1 / 2) ex6A ex6B

/-- Explicit unfolding of `ex6Expectation`. -/
theorem ex6Expectation_def :
    ex6Expectation = binaryExpectation (1 / 2) ex6A ex6B := by rfl

/-- Explicit `2 × 2` form `[[1, 1 / 2], [1, 1]]` of `ex6Expectation`. -/
theorem ex6Expectation_eq :
    ex6Expectation = Matrix.of ![![1, 1 / 2], ![1, 1]] := by
  ext i j
  rw [ex6Expectation_def, binaryExpectation_apply]
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- Entrywise evaluation of `ex6Expectation`. -/
@[simp, grind =]
theorem ex6Expectation_apply (i j : Fin 2) :
    ex6Expectation i j = ![![1, 1 / 2], ![1, 1]] i j := by
  rw [ex6Expectation_eq]
  rfl

/-- Every entry of `ex6Expectation` is strictly positive. -/
theorem ex6Expectation_pos (i j : Fin 2) : 0 < ex6Expectation i j := by
  fin_cases i <;> fin_cases j <;> simp

private lemma ex6Expectation_spectral :
    HasDistinctRealEigenvalues ex6Expectation ∧
      IsLargestPosEigenvalue ex6Expectation (1 + Real.sqrt (1 / 2)) := by
  have hsqrt_pos : 0 < Real.sqrt (1 / 2) := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_sq : Real.sqrt (1 / 2) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  refine fin_two_spectral_of_roots (1 + Real.sqrt (1 / 2)) (1 - Real.sqrt (1 / 2))
    (by positivity) (by linarith) (by simp) ?_
  simp only [ex6Expectation_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
  calc
    (1 + Real.sqrt (1 / 2)) * (1 - Real.sqrt (1 / 2))
      = 1 - Real.sqrt (1 / 2) ^ 2 := by ring
    _ = 1 - 1 / 2 := by rw [hsqrt_sq]

/-- `ex6Expectation` has distinct real eigenvalues. -/
theorem hasDistinctRealEigenvalues_ex6Expectation :
    HasDistinctRealEigenvalues ex6Expectation :=
  ex6Expectation_spectral.1

/-- The largest positive eigenvalue of `ex6Expectation` is `1 + Real.sqrt (1 / 2)`. -/
theorem isLargestPosEigenvalue_ex6Expectation :
    IsLargestPosEigenvalue ex6Expectation (1 + Real.sqrt (1 / 2)) :=
  ex6Expectation_spectral.2

private lemma ex6_root_gt : (1.7071 : ℝ) < 1 + Real.sqrt (1 / 2) := by
  have hsqrt : (0.7071 : ℝ) < Real.sqrt (1 / 2) :=
    Real.lt_sqrt_of_sq_lt (by norm_num : (0.7071 : ℝ) ^ 2 < 1 / 2)
  linarith

/-- **Example (6) numerical certification (L371)**:
`1.707 < 1 + √(1 / 2) < 1.708` and `0.534 < Real.log (1 + √(1 / 2)) < 0.535`. -/
theorem ex6_root_and_log_bounds :
    (1.707 : ℝ) < 1 + Real.sqrt (1 / 2) ∧ 1 + Real.sqrt (1 / 2) < 1.708 ∧
    (0.534 : ℝ) < Real.log (1 + Real.sqrt (1 / 2)) ∧
      Real.log (1 + Real.sqrt (1 / 2)) < 0.535 := by
  have hlo_r : (1.7071 : ℝ) < 1 + Real.sqrt (1 / 2) := ex6_root_gt
  have hhi_r : 1 + Real.sqrt (1 / 2) < 1.7072 := by
    have hsqrt : Real.sqrt (1 / 2) < 0.7072 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num : (1 / 2 : ℝ) < 0.7072 ^ 2)
    linarith
  have hlog_lo : Real.log 1.7071 < Real.log (1 + Real.sqrt (1 / 2)) :=
    Real.log_lt_log (by norm_num) hlo_r
  have hlog_hi : Real.log (1 + Real.sqrt (1 / 2)) < Real.log 1.7072 :=
    Real.log_lt_log (by linarith) hhi_r
  have h3a := Real.log_three_gt_d9
  have h3b := Real.log_three_lt_d9
  have h5a := Real.log_five_gt_d9
  have h5b := Real.log_five_lt_d9
  have h17071 : (0.534 : ℝ) < Real.log 1.7071 := by
    refine lt_log_of_mul_one_sub (b := 5 / 3) (x := -1213 / 50000) (by norm_num) (by norm_num) 3
      (by norm_num) ?_
    rw [log_five_thirds_eq]
    norm_num [Finset.sum_range_succ]
    linarith
  have h17072 : Real.log 1.7072 < 0.535 := by
    refine log_lt_of_mul_one_sub (b := 5 / 3) (x := -76 / 3125) (by norm_num) (by norm_num) 3
      (by norm_num) ?_
    rw [log_five_thirds_eq]
    norm_num [Finset.sum_range_succ]
    linarith
  exact ⟨by linarith, by linarith, h17071.trans hlog_lo, hlog_hi.trans h17072⟩

section ExampleSixFrobenius

open scoped Matrix.Norms.Frobenius

private def ex6Word (b₀ b₁ b₂ b₃ : Bool) : Matrix (Fin 2) (Fin 2) ℝ :=
  boolMatChoice ex6A ex6B b₀ * boolMatChoice ex6A ex6B b₁ *
    boolMatChoice ex6A ex6B b₂ * boolMatChoice ex6A ex6B b₃

private def ex6FrobSq (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (M 0 0) ^ 2 + (M 0 1) ^ 2 + (M 1 0) ^ 2 + (M 1 1) ^ 2

private lemma ex6FrobSq_eq (M : Matrix (Fin 2) (Fin 2) ℝ) :
    ex6FrobSq M = ∑ i : Fin 2, ∑ j : Fin 2, ‖M i j‖ ^ (2 : ℝ) := by
  simp only [ex6FrobSq, Fin.sum_univ_two, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  ring

private lemma frobenius_norm_sq_eq (M : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖M‖ = Real.sqrt (ex6FrobSq M) := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, ex6FrobSq_eq]

private lemma ex6Word_frobSq_pos (b₀ b₁ b₂ b₃ : Bool) :
    0 < ex6FrobSq (ex6Word b₀ b₁ b₂ b₃) := by
  cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;>
    norm_num [ex6FrobSq, ex6Word, ex6A, ex6B, Matrix.mul_apply, Fin.sum_univ_two]

private lemma ex6Word_norm_pos (b₀ b₁ b₂ b₃ : Bool) :
    0 < ‖ex6Word b₀ b₁ b₂ b₃‖ := by
  rw [frobenius_norm_sq_eq]
  exact Real.sqrt_pos.mpr (ex6Word_frobSq_pos b₀ b₁ b₂ b₃)

private def finRangeFourBoolEquiv :
    (Finset.range 4 → Bool) ≃ Bool × Bool × Bool × Bool where
  toFun u :=
    (u ⟨0, by simp⟩, u ⟨1, by simp⟩, u ⟨2, by simp⟩, u ⟨3, by simp⟩)
  invFun q k :=
    if k.1 = 0 then q.1 else if k.1 = 1 then q.2.1 else if k.1 = 2 then q.2.2.1 else q.2.2.2
  left_inv u := by
    ext k
    have hk : k.1 < 4 := Finset.mem_range.mp k.2
    rcases k with ⟨m, hm⟩
    interval_cases m <;> rfl
  right_inv q := by
    rcases q with ⟨b₀, b₁, b₂, b₃⟩
    rfl

private lemma randMatProd_four_eq (A B : Matrix (Fin 2) (Fin 2) ℝ) (ω : ℕ → Bool) :
    randMatProd (boolMatChoice A B) 4 ω =
      boolMatChoice A B (ω 0) * boolMatChoice A B (ω 1) *
        boolMatChoice A B (ω 2) * boolMatChoice A B (ω 3) := by
  simp [randMatProd_succ, randMatProd_zero, Matrix.mul_assoc]

/-- **Example (6) (L369–371)**: for `ex6A = [[1, -1], [0, 1]]` and
`ex6B = [[1, 2], [2, 1]]` at `p = 1 / 2`, the maximal Lyapunov exponent satisfies
`binaryLyapunovExponent ex6A ex6B (1 / 2) ... ≤ (Real.log (1 + Real.sqrt (1 / 2)) : EReal)`.
Proved rigorously via 4-step Frobenius submultiplicativity (`n = 4`). -/
theorem ex6_lyapunovExponent_le :
    binaryLyapunovExponent ex6A ex6B (1 / 2) (by norm_num) (by norm_num) ≤
      (Real.log (1 + Real.sqrt (1 / 2)) : EReal) := by
  let hp0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  let hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hpos : ∀ ω : ℕ → Bool, 0 < ‖binaryRandMatProd ex6A ex6B 4 ω‖ := fun ω ↦ by
    rw [binaryRandMatProd_def, randMatProd_four_eq]
    exact ex6Word_norm_pos (ω 0) (ω 1) (ω 2) (ω 3)
  have hstep := binaryLyapunovExponent_le_div_integral_log_of_submult ex6A ex6B hp0 hp1
    (fun M₁ M₂ ↦ Matrix.frobenius_norm_mul M₁ M₂) (n := 4) (by omega) hpos
    (fun M₁ M₂ ↦ by ext i j; rfl) (fun r M ↦ by ext i j; rfl)
  refine hstep.trans (EReal.coe_le_coe_iff.mpr ?_)
  let g : (Finset.range 4 → Bool) → ℝ := fun u ↦
    Real.log ‖ex6Word (u ⟨0, by simp⟩) (u ⟨1, by simp⟩) (u ⟨2, by simp⟩) (u ⟨3, by simp⟩)‖
  have hres_meas : Measurable ((Finset.range 4).restrict : (ℕ → Bool) → (Finset.range 4 → Bool)) :=
    measurable_pi_iff.mpr fun k ↦ measurable_pi_apply k.1
  have hcomp : (fun ω : ℕ → Bool ↦ Real.log ‖binaryRandMatProd ex6A ex6B 4 ω‖) =
      fun ω ↦ g ((Finset.range 4).restrict ω) := by
    funext ω
    rw [binaryRandMatProd_def, randMatProd_four_eq]
    rfl
  let μ₄ : Measure (Finset.range 4 → Bool) :=
    Measure.pi fun _ : Finset.range 4 ↦ binaryLaw (1 / 2) hp0 hp1
  have hmap : (binaryProdLaw (1 / 2) hp0 hp1).map (Finset.range 4).restrict = μ₄ := by
    rw [binaryProdLaw_def, prodLaw_def]
    exact Measure.infinitePi_map_restrict (fun _ : ℕ ↦ binaryLaw (1 / 2) hp0 hp1)
  have hint_eq : ∫ ω, Real.log ‖binaryRandMatProd ex6A ex6B 4 ω‖ ∂(binaryProdLaw (1 / 2) hp0 hp1) =
      ∫ u, g u ∂μ₄ := by
    rw [hcomp, ← hmap,
      integral_map hres_meas.aemeasurable (Measurable.of_discrete).aestronglyMeasurable]
  have hμ₄_real : ∀ u : Finset.range 4 → Bool, μ₄.real {u} = 1 / 16 := fun u ↦ by
    have hmeas_b :
        ∀ b : Bool, (binaryLaw (1 / 2) hp0 hp1) {b} = ENNReal.ofReal (1 / 2) := fun b ↦ by
      cases b
      · rw [binaryLaw_singleton_false]
        norm_num
      · exact binaryLaw_singleton_true (1 / 2) hp0 hp1
    have hpi : μ₄ {u} = ENNReal.ofReal (1 / 16) := by
      simp only [μ₄, Measure.pi_singleton, hmeas_b, Finset.prod_const, Finset.card_univ,
        Fintype.card_coe, Finset.card_range, ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      norm_num
    rw [measureReal_def, hpi, ENNReal.toReal_ofReal (by norm_num)]
  have hint_sum : ∫ u, g u ∂μ₄ =
      (1 / 16 : ℝ) * ∑ u : Finset.range 4 → Bool, g u := by
    rw [integral_fintype Integrable.of_finite]
    simp_rw [hμ₄_real, smul_eq_mul, ← Finset.mul_sum]
  have hsum_eq : ∑ u : Finset.range 4 → Bool, g u =
      ∑ q : Bool × Bool × Bool × Bool,
        Real.log ‖ex6Word q.1 q.2.1 q.2.2.1 q.2.2.2‖ :=
    Fintype.sum_equiv finRangeFourBoolEquiv _ _ fun _ ↦ rfl
  have hlog_sum :
      (∑ q : Bool × Bool × Bool × Bool, Real.log ‖ex6Word q.1 q.2.1 q.2.2.1 q.2.2.2‖) =
      (1 / 2 : ℝ) * Real.log
        (∏ q : Bool × Bool × Bool × Bool, ex6FrobSq (ex6Word q.1 q.2.1 q.2.2.1 q.2.2.2)) := by
    have hterm : ∀ q : Bool × Bool × Bool × Bool,
        Real.log ‖ex6Word q.1 q.2.1 q.2.2.1 q.2.2.2‖ =
          (1 / 2 : ℝ) * Real.log (ex6FrobSq (ex6Word q.1 q.2.1 q.2.2.1 q.2.2.2)) := fun q ↦ by
      rw [frobenius_norm_sq_eq, Real.sqrt_eq_rpow,
        Real.log_rpow (ex6Word_frobSq_pos q.1 q.2.1 q.2.2.1 q.2.2.2)]
    simp_rw [hterm, ← Finset.mul_sum]
    rw [Real.log_prod (fun q _ ↦ (ex6Word_frobSq_pos q.1 q.2.1 q.2.2.1 q.2.2.2).ne')]
  have hprod_val :
      (∏ q : Bool × Bool × Bool × Bool, ex6FrobSq (ex6Word q.1 q.2.1 q.2.2.1 q.2.2.2)) =
        (401927650709502177558402787584 : ℝ) := by
    simp only [Fintype.prod_prod_type, Fintype.prod_bool]
    norm_num [ex6FrobSq, ex6Word, ex6A, ex6B, Matrix.mul_apply, Fin.sum_univ_two]
  have hlog_lt :
      Real.log (401927650709502177558402787584 : ℝ) / 128 < Real.log 1.7071 := by
    have hpow_lt : (401927650709502177558402787584 : ℝ) < (1.7071 : ℝ) ^ 128 := by
      norm_num
    have hlog_pow : Real.log (401927650709502177558402787584 : ℝ) <
        128 * Real.log 1.7071 := by
      calc
        Real.log (401927650709502177558402787584 : ℝ)
          < Real.log ((1.7071 : ℝ) ^ 128) := Real.log_lt_log (by norm_num) hpow_lt
        _ = 128 * Real.log 1.7071 := by rw [Real.log_pow]; norm_num
    linarith
  have hfinal_lt : Real.log 1.7071 < Real.log (1 + Real.sqrt (1 / 2)) :=
    Real.log_lt_log (by norm_num) ex6_root_gt
  exact (calc
    (∫ ω, Real.log ‖binaryRandMatProd ex6A ex6B 4 ω‖ ∂(binaryProdLaw (1 / 2) hp0 hp1)) / 4
      = Real.log (401927650709502177558402787584 : ℝ) / 128 := by
          rw [hint_eq, hint_sum, hsum_eq, hlog_sum, hprod_val]
          ring
    _ < Real.log 1.7071 := hlog_lt
    _ < Real.log (1 + Real.sqrt (1 / 2)) := hfinal_lt).le

end ExampleSixFrobenius

end ExampleSix

/-! ### Part 5: Subsection 4.1 — Series of matrices from Pollicott2 (`t > 0`) -/

section Pollicott2Series

/-- First matrix `[[1 + t, 1], [t, 1]]` of Pollicott2's parametric family (L379–381). -/
def pollicottSeriesA₁ (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1 + t, 1], ![t, 1]]

/-- Explicit unfolding of `pollicottSeriesA₁`. -/
theorem pollicottSeriesA₁_def (t : ℝ) :
    pollicottSeriesA₁ t = Matrix.of ![![1 + t, 1], ![t, 1]] := by rfl

/-- Entrywise evaluation of `pollicottSeriesA₁`. -/
@[simp, grind =]
theorem pollicottSeriesA₁_apply (t : ℝ) (i j : Fin 2) :
    pollicottSeriesA₁ t i j = ![![1 + t, 1], ![t, 1]] i j := by rfl

/-- For `0 ≤ t`, every entry of `pollicottSeriesA₁ t` is nonnegative. -/
theorem pollicottSeriesA₁_nonneg {t : ℝ} (ht : 0 ≤ t) (i j : Fin 2) :
    0 ≤ pollicottSeriesA₁ t i j := by
  fin_cases i <;> fin_cases j <;> simp <;> linarith

/-- Second matrix `[[1, t], [1, 1 + t]]` of Pollicott2's parametric family (L379–381). -/
def pollicottSeriesA₂ (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, t], ![1, 1 + t]]

/-- Explicit unfolding of `pollicottSeriesA₂`. -/
theorem pollicottSeriesA₂_def (t : ℝ) :
    pollicottSeriesA₂ t = Matrix.of ![![1, t], ![1, 1 + t]] := by rfl

/-- Entrywise evaluation of `pollicottSeriesA₂`. -/
@[simp, grind =]
theorem pollicottSeriesA₂_apply (t : ℝ) (i j : Fin 2) :
    pollicottSeriesA₂ t i j = ![![1, t], ![1, 1 + t]] i j := by rfl

/-- For `0 ≤ t`, every entry of `pollicottSeriesA₂ t` is nonnegative. -/
theorem pollicottSeriesA₂_nonneg {t : ℝ} (ht : 0 ≤ t) (i j : Fin 2) :
    0 ≤ pollicottSeriesA₂ t i j := by
  fin_cases i <;> fin_cases j <;> simp <;> linarith

/-- Uniform (`p = 1 / 2`) expectation matrix `M(t) = (A₁(t) + A₂(t)) / 2` (L383). -/
noncomputable def pollicottSeriesExpectation (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  binaryExpectation (1 / 2) (pollicottSeriesA₁ t) (pollicottSeriesA₂ t)

/-- Explicit unfolding of `pollicottSeriesExpectation`. -/
theorem pollicottSeriesExpectation_def (t : ℝ) :
    pollicottSeriesExpectation t =
      binaryExpectation (1 / 2) (pollicottSeriesA₁ t) (pollicottSeriesA₂ t) := by rfl

/-- Explicit `2 × 2` matrix form `[[1 + t / 2, (1 + t) / 2], [(1 + t) / 2, 1 + t / 2]]` of
`pollicottSeriesExpectation t`. -/
theorem pollicottSeriesExpectation_eq (t : ℝ) :
    pollicottSeriesExpectation t =
      Matrix.of ![![1 + t / 2, (1 + t) / 2], ![(1 + t) / 2, 1 + t / 2]] := by
  ext i j
  rw [pollicottSeriesExpectation_def, binaryExpectation_apply]
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Entrywise evaluation of `pollicottSeriesExpectation t`. -/
@[simp, grind =]
theorem pollicottSeriesExpectation_apply (t : ℝ) (i j : Fin 2) :
    pollicottSeriesExpectation t i j =
      ![![1 + t / 2, (1 + t) / 2], ![(1 + t) / 2, 1 + t / 2]] i j := by
  rw [pollicottSeriesExpectation_eq]
  rfl

private lemma pollicottSeriesExpectation_spectral {t : ℝ} (ht : 0 < t) :
    HasDistinctRealEigenvalues (pollicottSeriesExpectation t) ∧
      IsLargestPosEigenvalue (pollicottSeriesExpectation t) (t + 3 / 2) := by
  refine fin_two_spectral_of_roots (t + 3 / 2) (1 / 2) (by linarith) (by linarith) ?_ ?_
  · simp; ring
  · simp; ring

/-- For `0 < t`, `pollicottSeriesExpectation t` has distinct real eigenvalues. -/
theorem hasDistinctRealEigenvalues_pollicottSeriesExpectation {t : ℝ} (ht : 0 < t) :
    HasDistinctRealEigenvalues (pollicottSeriesExpectation t) :=
  (pollicottSeriesExpectation_spectral ht).1

/-- For `0 < t`, the largest positive eigenvalue of `pollicottSeriesExpectation t` is `t + 3 / 2`.
-/
theorem isLargestPosEigenvalue_pollicottSeriesExpectation {t : ℝ} (ht : 0 < t) :
    IsLargestPosEigenvalue (pollicottSeriesExpectation t) (t + 3 / 2) :=
  (pollicottSeriesExpectation_spectral ht).2

/-- **Subsection 4.1 bound (L383)**: for every `t > 0`,
`binaryLyapunovExponent (pollicottSeriesA₁ t) (pollicottSeriesA₂ t) (1 / 2) ...` is at most
`(Real.log (t + 3 / 2) : EReal)`. -/
theorem pollicottSeries_lyapunovExponent_le {t : ℝ} (ht : 0 < t) :
    binaryLyapunovExponent (pollicottSeriesA₁ t) (pollicottSeriesA₂ t) (1 / 2)
        (by norm_num) (by norm_num) ≤
      (Real.log (t + 3 / 2) : EReal) :=
  binaryLyapunovExponent_le_erealLog_of_nonneg (by norm_num) (by norm_num)
    (pollicottSeriesA₁_nonneg ht.le) (pollicottSeriesA₂_nonneg ht.le)
    (isLargestPosEigenvalue_pollicottSeriesExpectation ht)

/-- **Subsection 4.1 numerical comparisons (L386–411)**: certifies all seven enclosures and
strict comparisons against Pollicott2's upper bounds at `t ∈ {2, 1, 0.5, 0.4, 0.3, 0.2, 0.1}`:
our bound is strictly tighter at `t = 0.5` and `t = 0.4`, while Pollicott2's bound is smaller at
`t ∈ {2, 1, 0.3, 0.2, 0.1}`. -/
theorem pollicottSeries_numerical_comparisons :
    ((1.2527 : ℝ) < Real.log (2 + 3 / 2) ∧ Real.log (2 + 3 / 2) < 1.2529 ∧
      (1.2509 : ℝ) < Real.log (2 + 3 / 2)) ∧
    ((0.9162 : ℝ) < Real.log (1 + 3 / 2) ∧ Real.log (1 + 3 / 2) < 0.9163 ∧
      (0.915 : ℝ) < Real.log (1 + 3 / 2)) ∧
    ((0.693 : ℝ) < Real.log (0.5 + 3 / 2) ∧ Real.log (0.5 + 3 / 2) < 0.6932 ∧
      Real.log (0.5 + 3 / 2) < 0.6936) ∧
    ((0.6417 : ℝ) < Real.log (0.4 + 3 / 2) ∧ Real.log (0.4 + 3 / 2) < 0.6419 ∧
      Real.log (0.4 + 3 / 2) < 0.6468) ∧
    ((0.5877 : ℝ) < Real.log (0.3 + 3 / 2) ∧ Real.log (0.3 + 3 / 2) < 0.5879 ∧
      (0.5872 : ℝ) < Real.log (0.3 + 3 / 2)) ∧
    ((0.5305 : ℝ) < Real.log (0.2 + 3 / 2) ∧ Real.log (0.2 + 3 / 2) < 0.5307 ∧
      (0.529 : ℝ) < Real.log (0.2 + 3 / 2)) ∧
    ((0.4699 : ℝ) < Real.log (0.1 + 3 / 2) ∧ Real.log (0.1 + 3 / 2) < 0.4701 ∧
      (0.4 : ℝ) < Real.log (0.1 + 3 / 2)) := by
  have h2a := Real.log_two_gt_d9
  have h2b := Real.log_two_lt_d9
  have h3a := Real.log_three_gt_d9
  have h3b := Real.log_three_lt_d9
  have h5a := Real.log_five_gt_d9
  have h5b := Real.log_five_lt_d9
  have ht2_lo : (1.2527 : ℝ) < Real.log (2 + 3 / 2) := by
    refine lt_log_of_mul_one_sub (b := 18 / 5) (x := 1 / 36) (by norm_num) (by norm_num) 3
      (by norm_num) ?_
    rw [log_eighteen_fifths_eq]
    norm_num [Finset.sum_range_succ]
    linarith
  have ht2_hi : Real.log (2 + 3 / 2) < 1.2529 := by
    refine log_lt_of_mul_one_sub (b := 18 / 5) (x := 1 / 36) (by norm_num) (by norm_num) 3
      (by norm_num) ?_
    rw [log_eighteen_fifths_eq]
    norm_num [Finset.sum_range_succ]
    linarith
  have ht1 : Real.log (1 + 3 / 2 : ℝ) = Real.log (5 / 2) := by norm_num
  have ht1_bounds := log_five_div_two_bounds
  have ht05 : Real.log (0.5 + 3 / 2 : ℝ) = Real.log 2 := by norm_num
  have ht04_lo : (0.6417 : ℝ) < Real.log (0.4 + 3 / 2) := by
    refine lt_log_of_mul_one_sub (b := 2) (x := 1 / 20) (by norm_num) (by norm_num) 3
      (by norm_num) ?_
    norm_num [Finset.sum_range_succ]
    linarith
  have ht04_hi : Real.log (0.4 + 3 / 2) < 0.6419 := by
    refine log_lt_of_mul_one_sub (b := 2) (x := 1 / 20) (by norm_num) (by norm_num) 3
      (by norm_num) ?_
    norm_num [Finset.sum_range_succ]
    linarith
  have ht03_eq : Real.log (0.3 + 3 / 2 : ℝ) = 2 * Real.log 3 - Real.log 5 := by
    rw [show (0.3 + 3 / 2 : ℝ) = 3 ^ 2 / 5 by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have ht02_lo : (0.5305 : ℝ) < Real.log (0.2 + 3 / 2) := by
    refine lt_log_of_mul_one_sub (b := 5 / 3) (x := -1 / 50) (by norm_num) (by norm_num) 3
      (by norm_num) ?_
    rw [log_five_thirds_eq]
    norm_num [Finset.sum_range_succ]
    linarith
  have ht02_hi : Real.log (0.2 + 3 / 2) < 0.5307 := by
    refine log_lt_of_mul_one_sub (b := 5 / 3) (x := -1 / 50) (by norm_num) (by norm_num) 3
      (by norm_num) ?_
    rw [log_five_thirds_eq]
    norm_num [Finset.sum_range_succ]
    linarith
  have ht01_eq : Real.log (0.1 + 3 / 2 : ℝ) = 3 * Real.log 2 - Real.log 5 := by
    rw [show (0.1 + 3 / 2 : ℝ) = 2 ^ 3 / 5 by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  refine ⟨⟨ht2_lo, ht2_hi, by linarith⟩, ?_, ?_, ⟨ht04_lo, ht04_hi, by linarith⟩, ?_,
    ⟨ht02_lo, ht02_hi, by linarith⟩, ?_⟩
  · rw [ht1]
    exact ⟨ht1_bounds.1, ht1_bounds.2, by linarith⟩
  · rw [ht05]
    exact ⟨by linarith, by linarith, by linarith⟩
  · rw [ht03_eq]
    exact ⟨by linarith, by linarith, by linarith⟩
  · rw [ht01_eq]
    exact ⟨by linarith, by linarith, by linarith⟩

end Pollicott2Series

/-! ### Part 6: Section 2.2 signed-entry and Section 1 singular-matrix Lyapunov bounds -/

section SignedAndSingularBounds

/-- **Signed-entry `2 × 2` sharp Lyapunov upper bound (`§2.2`)**: for `sec22A = [[-2, 1], [3, 1]]`
and `sec22B = [[1, 0], [1, 1]]` at `p = 1 / 2`,
`binaryLyapunovExponent sec22A sec22B (1 / 2) ... ≤ (Real.log ((5 + √17) / 4) : EReal)`. -/
theorem sec22_lyapunovExponent_le_sharp :
    binaryLyapunovExponent sec22A sec22B (1 / 2) (by norm_num) (by norm_num) ≤
      (Real.log ((5 + Real.sqrt 17) / 4) : EReal) :=
  binaryLyapunovExponent_le_erealLog sec22A sec22B (by norm_num) (by norm_num)
    (by rw [← sec22AbsExpectation_def]; exact isLargestPosEigenvalue_sec22AbsExpectation)

/-- **Signed-entry `2 × 2` relaxed Lyapunov upper bound (`§2.2`)**:
`binaryLyapunovExponent sec22A sec22B (1 / 2) ... ≤ (Real.log (1 + √2) : EReal)`. -/
theorem sec22_lyapunovExponent_le :
    binaryLyapunovExponent sec22A sec22B (1 / 2) (by norm_num) (by norm_num) ≤
      (Real.log (1 + Real.sqrt 2) : EReal) :=
  sec22_lyapunovExponent_le_sharp.trans
    (EReal.coe_le_coe_iff.mpr
      (Real.log_le_log (by positivity) sec22_eigenvalue_lt_one_add_sqrt_two.le))

/-- **Singular nonnegative `2 × 2` Lyapunov upper bound (`Section 1`)**: for
`singularA = [[0, 0], [2, 1]]` and `singularB = [[0, 2], [0, 1]]` at `p = 1 / 2`,
`binaryLyapunovExponent singularA singularB (1 / 2) ... ≤ (Real.log ((1 + √5) / 2) : EReal)`. -/
theorem singular_lyapunovExponent_le :
    binaryLyapunovExponent singularA singularB (1 / 2) (by norm_num) (by norm_num) ≤
      (Real.log ((1 + Real.sqrt 5) / 2) : EReal) :=
  binaryLyapunovExponent_le_erealLog_of_nonneg (by norm_num) (by norm_num)
    singularA_nonneg singularB_nonneg
    (by rw [← singularExpectation_def]; exact isLargestPosEigenvalue_singularExpectation)

end SignedAndSingularBounds

end Papers.arxiv_2509_18944
