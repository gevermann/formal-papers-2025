module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Halina Wiśniewska, "Weierstrass functions
   and a generalization of the additive-multiplicative Weierstrass inequality",
   arXiv:2512.04650 (v1), https://arxiv.org/abs/2512.04650. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_04650.Examples
public import Papers.arxiv_2512_04650.LogFunction

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Source Statement Notes and Counterexamples (`arXiv:2512.04650v1`)

Formal counterexamples on canonical real intervals `(0, 1]` and `[1, ∞)` documenting statement
refinements in Halina Wiśniewska, *"Weierstrass functions and a generalization of the
additive-multiplicative Weierstrass inequality"* (`arXiv:2512.04650v1`), verifying the sharpness of
the hypotheses in `Criteria.lean`, `ClosureCriteria.lean`, `Examples.lean`, and `LogFunction.lean`.

## Main declarations

* `Papers.arxiv_2512_04650.not_strict_isLeftWeierstrass_id_of_strictMonoOn`:
  `id` satisfies all hypotheses of Theorem 2 on `(0, 1]`, including strict
  monotonicity of `weierstrassDerivOp id (Set.Ioc 0 1)`, yet strict inequality fails at
  `x = 1, y = 1 / 2`.
* `Papers.arxiv_2512_04650.not_strict_isRightWeierstrass_two_sub_inv_of_strictAntiOn`:
  `x ↦ 2 - x⁻¹` satisfies all hypotheses of Theorem 2 on `[1, ∞)`, including
  strict antitonicity of `weierstrassDerivOp (fun x ↦ 2 - x⁻¹) (Set.Ici 1)`, yet strict
  right-Weierstrass inequality fails at `x = 1, y = 2`.
* `Papers.arxiv_2512_04650.not_strict_isLeftWeierstrass_logTwoAddOne_at_one`:
  on `(0, 1]`, `1 ≠ 1 / 2` gives equality in the `l`-Weierstrass inequality for `logTwoAddOne`.
* `Papers.arxiv_2512_04650.strict_isLeftWeierstrass_logTwoAddOne_at_half`:
  at `x = y = 1 / 2`, strict `l`-Weierstrass inequality holds for `logTwoAddOne` even though
  `x = y`, illustrating that `x ≠ 1` and `y ≠ 1` is the sharp strictness condition.
* `Papers.arxiv_2512_04650.not_isWeierstrassFun_mul_without_pos`:
  for `f x = 2 * x - 1` on `(0, 1]`, `f` is `C^1`, normalized at `1`, submultiplicative, and has
  monotone `weierstrassDerivOp`, yet `x ↦ f x * f x` vanishes at `1 / 2` and fails both
  submultiplicativity and the Weierstrass property.
* `Papers.arxiv_2512_04650.not_product_closure_without_pos`:
  formal refutation of the unguarded two-factor product closure statement when positivity is
  omitted.
* `Papers.arxiv_2512_04650.not_isLeftWeierstrass_mul_positive_Ioc`:
  both `x ↦ 2 * x / (x + 1)` and `x ↦ x⁻¹` are positive Weierstrass functions on `(0, 1]`, yet
  their product fails `IsLeftWeierstrass`, `IsWeierstrassFun`, and `weierstrassDerivOp`
  monotonicity on `(0, 1]`.
* `Papers.arxiv_2512_04650.not_isLeftWeierstrass_mul_positive_Ici`:
  both `x ↦ 1 + Real.log x` and `x ↦ x⁻¹` are positive Weierstrass functions on `[1, ∞)`, yet
  their product fails both `IsLeftWeierstrass` and `IsWeierstrassFun` on `[1, ∞)`.
* `Papers.arxiv_2512_04650.not_product_closure_of_positive_weierstrassFun`:
  formal refutation of two-factor product closure even when strict positivity of each factor is
  assumed, without a shared monotonicity direction.
* `Papers.arxiv_2512_04650.sin_pi_div_four_ne_one`:
  `Real.sin (Real.pi / 4 * 1) ≠ 1`.
* `Papers.arxiv_2512_04650.not_prz2_displayed_lhs_at_one_one`:
  the left-hand inequality displayed for the unnormalized sine-arcsine expression fails at
  `x = y = 1`.
* `Papers.arxiv_2512_04650.not_prz2_displayed_rhs_at_half_one`:
  the right-hand inequality displayed for the unnormalized sine-arcsine expression fails at
  `x = 1 / 2, y = 1`.
* `Papers.arxiv_2512_04650.not_isLeftWeierstrass_sin_pi_div_two`:
  `x ↦ Real.sin (Real.pi / 2 * x)` is positive, `C^1`, normalized at `1`, and submultiplicative on
  `(0, 1]`, yet fails `IsLeftWeierstrass`, `IsWeierstrassFun`, and `weierstrassDerivOp`
  monotonicity on `(0, 1]`.

## Source correspondence

* `WeierstrassaInequality.tex` (`arXiv:2512.04650v1`):
  * Theorem 2:
    `Papers.arxiv_2512_04650.not_strict_isLeftWeierstrass_id_of_strictMonoOn`,
    `Papers.arxiv_2512_04650.not_strict_isRightWeierstrass_two_sub_inv_of_strictAntiOn`.
  * Theorem 3(i):
    `Papers.arxiv_2512_04650.not_strict_isLeftWeierstrass_logTwoAddOne_at_one`,
    `Papers.arxiv_2512_04650.strict_isLeftWeierstrass_logTwoAddOne_at_half`.
  * Corollary 2 and Remark 2:
    `Papers.arxiv_2512_04650.not_isWeierstrassFun_mul_without_pos`,
    `Papers.arxiv_2512_04650.not_product_closure_without_pos`,
    `Papers.arxiv_2512_04650.not_isLeftWeierstrass_mul_positive_Ioc`,
    `Papers.arxiv_2512_04650.not_isLeftWeierstrass_mul_positive_Ici`,
    `Papers.arxiv_2512_04650.not_product_closure_of_positive_weierstrassFun`.
  * Example 2:
    `Papers.arxiv_2512_04650.sin_pi_div_four_ne_one`,
    `Papers.arxiv_2512_04650.not_prz2_displayed_lhs_at_one_one`,
    `Papers.arxiv_2512_04650.not_prz2_displayed_rhs_at_half_one`,
    `Papers.arxiv_2512_04650.not_isLeftWeierstrass_sin_pi_div_two`.

## Formalization notes

* Strictness in Theorem 2 and Theorem 3(i) holds for
  `x ≠ 1` and `y ≠ 1`, whereas `x = 1` or `y = 1` yields equality regardless of whether `x ≠ y`.
* Product closure in Corollary 2 requires strict positivity on `J` and a shared
  monotonicity direction among all factors; power closure in Remark 2 likewise requires positivity
  on `J`.
* Example 2 writes `sin (π / 4 * x)` without normalizing by `sin (π / 4) = √2 / 2`
  (where `f 1 ≠ 1` and both sides of the displayed inequality fail), while the normalized
  `sin (π / 2 * x)` is `C^1`, normalized, and submultiplicative on `(0, 1]` yet fails the
  `l`-Weierstrass property.
* See `Papers/arxiv_2512_04650/README.md` (`## Formalization Notes`) for the full summary and
  repaired theorems.
-/

public section

namespace Papers.arxiv_2512_04650

section Helpers

private lemma uniqueDiffOn_of_isWeierstrassInterval {J : Set ℝ}
    (hJ : IsWeierstrassInterval J) : UniqueDiffOn ℝ J := by
  rw [isWeierstrassInterval_iff] at hJ
  rcases hJ with rfl | rfl
  · exact uniqueDiffOn_Ioc (0 : ℝ) 1
  · exact uniqueDiffOn_Ici (1 : ℝ)

private lemma inv_weierstrass_props {J : Set ℝ} (hJ : IsWeierstrassInterval J) :
    (∀ x ∈ J, 0 < x⁻¹) ∧
      ContDiffOn ℝ 1 (fun x : ℝ ↦ x⁻¹) J ∧
      (fun x : ℝ ↦ x⁻¹) 1 = 1 ∧
      IsSubmultiplicativeOn (fun x : ℝ ↦ x⁻¹) J ∧
      MonotoneOn (weierstrassDerivOp (fun x : ℝ ↦ x⁻¹) J) J ∧
      IsWeierstrassFun (fun x : ℝ ↦ x⁻¹) J := by
  have hpos : ∀ x ∈ J, 0 < x⁻¹ := fun x hx ↦ inv_pos.mpr (hJ.pos_of_mem hx)
  have hc : ContDiffOn ℝ 1 (fun x : ℝ ↦ x⁻¹) J :=
    contDiffOn_id.inv fun x hx ↦ (hJ.pos_of_mem hx).ne'
  have h1 : (fun x : ℝ ↦ x⁻¹) 1 = 1 := inv_one
  have hsub : IsSubmultiplicativeOn (fun x : ℝ ↦ x⁻¹) J := by
    rw [isSubmultiplicativeOn_iff]
    intro x _ y _
    rw [mul_inv, mul_comm]
  have huniq : UniqueDiffOn ℝ J := uniqueDiffOn_of_isWeierstrassInterval hJ
  have hop_eq : ∀ x ∈ J, weierstrassDerivOp (fun t : ℝ ↦ t⁻¹) J x = -x⁻¹ := by
    intro x hx
    have hx_ne : x ≠ 0 := (hJ.pos_of_mem hx).ne'
    have hd : HasDerivWithinAt (fun t : ℝ ↦ t⁻¹) (-(x ^ 2)⁻¹) J x :=
      (hasDerivAt_inv hx_ne).hasDerivWithinAt
    rw [weierstrassDerivOp_eq_mul_of_hasDerivWithinAt hd (huniq x hx)]
    field_simp [hx_ne]
  have hop : MonotoneOn (weierstrassDerivOp (fun x : ℝ ↦ x⁻¹) J) J := by
    intro x hx y hy hxy
    rw [hop_eq x hx, hop_eq y hy, neg_le_neg_iff]
    exact inv_anti₀ (hJ.pos_of_mem hx) hxy
  have hwf : IsWeierstrassFun (fun x : ℝ ↦ x⁻¹) J :=
    (isWeierstrassFun_iff_isLeftWeierstrass_and_isSubmultiplicativeOn _ J).mpr
      ⟨isLeftWeierstrass_of_monotoneOn_weierstrassDerivOp hJ hpos h1 hc
        (hop.mono interior_subset), hsub⟩
  exact ⟨hpos, hc, h1, hsub, hop, hwf⟩

end Helpers

section StrictnessCounterexamples

/-- On `(0, 1]`, `id` satisfies all standing hypotheses of Theorem 2,
including strict monotonicity of `weierstrassDerivOp id (Set.Ioc 0 1)`, yet strict inequality
`id x + id y - 1 < id (x * y)` fails at `x = 1, y = 1 / 2`. -/
theorem not_strict_isLeftWeierstrass_id_of_strictMonoOn :
    IsWeierstrassInterval (Set.Ioc (0 : ℝ) 1) ∧
      (∀ x ∈ Set.Ioc (0 : ℝ) 1, 0 < id x) ∧
      ContDiffOn ℝ 1 id (Set.Ioc (0 : ℝ) 1) ∧
      id 1 = 1 ∧
      StrictMonoOn (weierstrassDerivOp id (Set.Ioc (0 : ℝ) 1)) (Set.Ioc (0 : ℝ) 1) ∧
      ¬ (∀ x ∈ Set.Ioc (0 : ℝ) 1, ∀ y ∈ Set.Ioc (0 : ℝ) 1,
        id x + id y - 1 < id (x * y)) := by
  have hop_eq : ∀ x ∈ Set.Ioc (0 : ℝ) 1,
      weierstrassDerivOp id (Set.Ioc (0 : ℝ) 1) x = x := by
    intro x hx
    rw [weierstrassDerivOp_eq_mul_of_hasDerivWithinAt (hasDerivAt_id x).hasDerivWithinAt
      (uniqueDiffOn_Ioc (0 : ℝ) 1 x hx), mul_one]
  refine ⟨isWeierstrassInterval_Ioc_zero_one, fun _ hx ↦ hx.1, contDiffOn_id, rfl,
    fun x hx y hy hxy ↦ ?_, fun h ↦ ?_⟩
  · rwa [hop_eq x hx, hop_eq y hy]
  · have hlt := h 1 ⟨zero_lt_one, le_rfl⟩ (1 / 2) ⟨by norm_num, by norm_num⟩
    simp only [id_eq] at hlt
    linarith

/-- On `[1, ∞)`, `x ↦ 2 - x⁻¹` satisfies all standing hypotheses of Theorem 2,
including strict antitonicity of `weierstrassDerivOp (fun x ↦ 2 - x⁻¹) (Set.Ici 1)`, yet strict
right-Weierstrass inequality `(2 - (x * y)⁻¹) < (2 - x⁻¹) + (2 - y⁻¹) - 1` fails at
`x = 1, y = 2`. -/
theorem not_strict_isRightWeierstrass_two_sub_inv_of_strictAntiOn :
    IsWeierstrassInterval (Set.Ici (1 : ℝ)) ∧
      (∀ x ∈ Set.Ici (1 : ℝ), 0 < (2 - x⁻¹)) ∧
      ContDiffOn ℝ 1 (fun x : ℝ ↦ 2 - x⁻¹) (Set.Ici (1 : ℝ)) ∧
      (2 - (1 : ℝ)⁻¹ = 1) ∧
      StrictAntiOn (weierstrassDerivOp (fun x : ℝ ↦ 2 - x⁻¹) (Set.Ici (1 : ℝ)))
        (Set.Ici (1 : ℝ)) ∧
      ¬ (∀ x ∈ Set.Ici (1 : ℝ), ∀ y ∈ Set.Ici (1 : ℝ),
        (2 - (x * y)⁻¹) < (2 - x⁻¹) + (2 - y⁻¹) - 1) := by
  have hpos : ∀ x ∈ Set.Ici (1 : ℝ), 0 < (2 - x⁻¹) := fun x (hx : 1 ≤ x) ↦ by
    have hinv : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx
    linarith
  have hc : ContDiffOn ℝ 1 (fun x : ℝ ↦ 2 - x⁻¹) (Set.Ici (1 : ℝ)) :=
    contDiffOn_const.sub (contDiffOn_id.inv fun x (hx : 1 ≤ x) ↦ (zero_lt_one.trans_le hx).ne')
  have hop_eq : ∀ x ∈ Set.Ici (1 : ℝ),
      weierstrassDerivOp (fun t : ℝ ↦ 2 - t⁻¹) (Set.Ici (1 : ℝ)) x = x⁻¹ := by
    intro x hx
    have hx_pos : 0 < x := zero_lt_one.trans_le hx
    have hd : HasDerivAt (fun t : ℝ ↦ 2 - t⁻¹) ((x ^ 2)⁻¹) x := by
      simpa using (hasDerivAt_const x (2 : ℝ)).fun_sub (hasDerivAt_inv hx_pos.ne')
    rw [weierstrassDerivOp_eq_mul_of_hasDerivWithinAt hd.hasDerivWithinAt
      (uniqueDiffOn_Ici (1 : ℝ) x hx)]
    field_simp [hx_pos.ne']
  refine ⟨isWeierstrassInterval_Ici_one, hpos, hc, by norm_num, fun x hx y hy hxy ↦ ?_,
    fun h ↦ ?_⟩
  · rw [hop_eq x hx, hop_eq y hy]
    exact inv_strictAnti₀ (zero_lt_one.trans_le hx) hxy
  · have hlt := h 1 le_rfl 2 (by norm_num)
    norm_num at hlt

/-- On `(0, 1]`, `1 ≠ 1 / 2`, yet `logTwoAddOne 1 + logTwoAddOne (1 / 2) - 1` equals
`logTwoAddOne (1 * (1 / 2))`, showing that `x ≠ y` does not suffice for strictness of the
left-Weierstrass inequality. -/
theorem not_strict_isLeftWeierstrass_logTwoAddOne_at_one :
    (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 ∧ (1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 ∧ (1 : ℝ) ≠ 1 / 2 ∧
      logTwoAddOne 1 + logTwoAddOne (1 / 2) - 1 = logTwoAddOne (1 * (1 / 2)) ∧
      ¬ (∀ x ∈ Set.Ioc (0 : ℝ) 1, ∀ y ∈ Set.Ioc (0 : ℝ) 1, x ≠ y →
        logTwoAddOne x + logTwoAddOne y - 1 < logTwoAddOne (x * y)) := by
  have h1 : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hne : (1 : ℝ) ≠ 1 / 2 := by norm_num
  have heq : logTwoAddOne 1 + logTwoAddOne (1 / 2) - 1 = logTwoAddOne (1 * (1 / 2)) := by
    rw [logTwoAddOne_one, one_mul]
    ring
  refine ⟨h1, hhalf, hne, heq, fun h ↦ ?_⟩
  have hlt := h 1 h1 (1 / 2) hhalf hne
  linarith

/-- At `x = y = 1 / 2` in `(0, 1]`, strict left-Weierstrass inequality holds for `logTwoAddOne`
even though `x = y`, because both arguments avoid `1`. -/
theorem strict_isLeftWeierstrass_logTwoAddOne_at_half :
    logTwoAddOne (1 / 2) + logTwoAddOne (1 / 2) - 1 <
      logTwoAddOne ((1 / 2) * (1 / 2)) :=
  strict_isLeftWeierstrass_logTwoAddOne isWeierstrassInterval_Ioc_zero_one
    (1 / 2) ⟨by norm_num, by norm_num⟩ (by norm_num)
    (1 / 2) ⟨by norm_num, by norm_num⟩ (by norm_num)

end StrictnessCounterexamples

section ProductClosureCounterexamples

/-- Without positivity on `(0, 1]`, `f x = 2 * x - 1` is `C^1`, normalized at `1`,
submultiplicative, and has monotone `weierstrassDerivOp`, yet `x ↦ f x * f x` vanishes at `1 / 2`
and fails both submultiplicativity (witness `x = 1 / 2, y = 1 / 4`) and `IsWeierstrassFun`. -/
theorem not_isWeierstrassFun_mul_without_pos :
    ContDiffOn ℝ 1 (fun x : ℝ ↦ 2 * x - 1) (Set.Ioc (0 : ℝ) 1) ∧
      (fun x : ℝ ↦ 2 * x - 1) 1 = 1 ∧
      IsSubmultiplicativeOn (fun x : ℝ ↦ 2 * x - 1) (Set.Ioc (0 : ℝ) 1) ∧
      MonotoneOn (weierstrassDerivOp (fun x : ℝ ↦ 2 * x - 1) (Set.Ioc (0 : ℝ) 1))
        (Set.Ioc (0 : ℝ) 1) ∧
      (fun x : ℝ ↦ (2 * x - 1) * (2 * x - 1)) (1 / 2) = 0 ∧
      ¬ IsSubmultiplicativeOn (fun x : ℝ ↦ (2 * x - 1) * (2 * x - 1))
        (Set.Ioc (0 : ℝ) 1) ∧
      ¬ IsWeierstrassFun (fun x : ℝ ↦ (2 * x - 1) * (2 * x - 1))
        (Set.Ioc (0 : ℝ) 1) := by
  have hc : ContDiffOn ℝ 1 (fun x : ℝ ↦ 2 * x - 1) (Set.Ioc (0 : ℝ) 1) :=
    ((contDiff_const.mul contDiff_id).sub contDiff_const).contDiffOn
  have h1 : (fun x : ℝ ↦ 2 * x - 1) 1 = 1 := by norm_num
  have hsub : IsSubmultiplicativeOn (fun x : ℝ ↦ 2 * x - 1) (Set.Ioc (0 : ℝ) 1) := by
    rw [isSubmultiplicativeOn_iff]
    intro x hx y hy
    have hnn : 0 ≤ 2 * (1 - x) * (1 - y) :=
      mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr hx.2)) (sub_nonneg.mpr hy.2)
    linarith
  have hop_eq : ∀ x ∈ Set.Ioc (0 : ℝ) 1,
      weierstrassDerivOp (fun t : ℝ ↦ 2 * t - 1) (Set.Ioc (0 : ℝ) 1) x = 2 * x := by
    intro x hx
    have hd : HasDerivAt (fun t : ℝ ↦ 2 * t - 1) 2 x := by
      simpa using ((hasDerivAt_id x).const_mul 2).sub_const 1
    rw [weierstrassDerivOp_eq_mul_of_hasDerivWithinAt hd.hasDerivWithinAt
      (uniqueDiffOn_Ioc (0 : ℝ) 1 x hx)]
    ring
  have hop : MonotoneOn (weierstrassDerivOp (fun x : ℝ ↦ 2 * x - 1) (Set.Ioc (0 : ℝ) 1))
      (Set.Ioc (0 : ℝ) 1) := by
    intro x hx y hy hxy
    rw [hop_eq x hx, hop_eq y hy]
    linarith
  have hzero : (fun x : ℝ ↦ (2 * x - 1) * (2 * x - 1)) (1 / 2) = 0 := by norm_num
  have hnot_sub : ¬ IsSubmultiplicativeOn (fun x : ℝ ↦ (2 * x - 1) * (2 * x - 1))
      (Set.Ioc (0 : ℝ) 1) := by
    intro h
    rw [isSubmultiplicativeOn_iff] at h
    have hle := h (1 / 2) ⟨by norm_num, by norm_num⟩ (1 / 4) ⟨by norm_num, by norm_num⟩
    norm_num at hle
  have hnot_wf : ¬ IsWeierstrassFun (fun x : ℝ ↦ (2 * x - 1) * (2 * x - 1))
      (Set.Ioc (0 : ℝ) 1) :=
    fun hw ↦ hnot_sub hw.isSubmultiplicativeOn
  exact ⟨hc, h1, hsub, hop, hzero, hnot_sub, hnot_wf⟩

/-- Counterexample to unguarded product closure when strict positivity on `J` is omitted: even for
two equal `C^1` submultiplicative factors normalized at `1` with monotone `weierstrassDerivOp`,
the product need not be a Weierstrass function on `J`. -/
theorem not_product_closure_without_pos :
    ¬ (∀ (J : Set ℝ), IsWeierstrassInterval J →
      ∀ (f : Fin 2 → ℝ → ℝ),
        (∀ i, ContDiffOn ℝ 1 (f i) J) →
        (∀ i, f i 1 = 1) →
        (∀ i, IsSubmultiplicativeOn (f i) J) →
        (∀ i, MonotoneOn (weierstrassDerivOp (f i) J) J) →
        IsWeierstrassFun (fun x ↦ ∏ i, f i x) J) := by
  intro h
  obtain ⟨hc, h1, hsub, hop, _, _, hnot_wf⟩ := not_isWeierstrassFun_mul_without_pos
  let f : Fin 2 → ℝ → ℝ := fun _ x ↦ 2 * x - 1
  have hwf := h (Set.Ioc (0 : ℝ) 1) isWeierstrassInterval_Ioc_zero_one f
    (fun _ ↦ hc) (fun _ ↦ h1) (fun _ ↦ hsub) (fun _ ↦ hop)
  have hprod : (fun x : ℝ ↦ ∏ i : Fin 2, f i x) = fun x : ℝ ↦ (2 * x - 1) * (2 * x - 1) := by
    ext x
    rw [Fin.prod_univ_two]
  rw [hprod] at hwf
  exact hnot_wf hwf

/-- On `(0, 1]`, `f₁ x = 2 * x / (x + 1)` and `f₂ x = x⁻¹` are both positive `C^1` Weierstrass
functions normalized at `1` with monotone `weierstrassDerivOp`, yet their product fails
`IsLeftWeierstrass` (witness `x = y = 1 / 2`), fails `IsWeierstrassFun`, and has non-monotone
`weierstrassDerivOp` (witness `1 / 2 < 1`). -/
theorem not_isLeftWeierstrass_mul_positive_Ioc :
    (∀ x ∈ Set.Ioc (0 : ℝ) 1, 0 < 2 * x / (x + 1)) ∧
      (∀ x ∈ Set.Ioc (0 : ℝ) 1, 0 < x⁻¹) ∧
      ContDiffOn ℝ 1 (fun x : ℝ ↦ 2 * x / (x + 1)) (Set.Ioc (0 : ℝ) 1) ∧
      ContDiffOn ℝ 1 (fun x : ℝ ↦ x⁻¹) (Set.Ioc (0 : ℝ) 1) ∧
      (fun x : ℝ ↦ 2 * x / (x + 1)) 1 = 1 ∧
      (fun x : ℝ ↦ x⁻¹) 1 = 1 ∧
      IsSubmultiplicativeOn (fun x : ℝ ↦ 2 * x / (x + 1)) (Set.Ioc (0 : ℝ) 1) ∧
      IsSubmultiplicativeOn (fun x : ℝ ↦ x⁻¹) (Set.Ioc (0 : ℝ) 1) ∧
      MonotoneOn (weierstrassDerivOp (fun x : ℝ ↦ 2 * x / (x + 1)) (Set.Ioc (0 : ℝ) 1))
        (Set.Ioc (0 : ℝ) 1) ∧
      MonotoneOn (weierstrassDerivOp (fun x : ℝ ↦ x⁻¹) (Set.Ioc (0 : ℝ) 1))
        (Set.Ioc (0 : ℝ) 1) ∧
      IsWeierstrassFun (fun x : ℝ ↦ 2 * x / (x + 1)) (Set.Ioc (0 : ℝ) 1) ∧
      IsWeierstrassFun (fun x : ℝ ↦ x⁻¹) (Set.Ioc (0 : ℝ) 1) ∧
      ¬ IsLeftWeierstrass (fun x : ℝ ↦ (2 * x / (x + 1)) * x⁻¹) (Set.Ioc (0 : ℝ) 1) ∧
      ¬ MonotoneOn
        (weierstrassDerivOp (fun x : ℝ ↦ (2 * x / (x + 1)) * x⁻¹) (Set.Ioc (0 : ℝ) 1))
        (Set.Ioc (0 : ℝ) 1) ∧
      ¬ IsWeierstrassFun (fun x : ℝ ↦ (2 * x / (x + 1)) * x⁻¹) (Set.Ioc (0 : ℝ) 1) := by
  have h1_pos : ∀ x ∈ Set.Ioc (0 : ℝ) 1, 0 < 2 * x / (x + 1) := fun x hx ↦
    div_pos (by linarith [hx.1]) (by linarith [hx.1])
  have h1_c : ContDiffOn ℝ 1 (fun x : ℝ ↦ 2 * x / (x + 1)) (Set.Ioc (0 : ℝ) 1) :=
    (contDiffOn_const.mul contDiffOn_id).div (contDiffOn_id.add contDiffOn_const)
      fun x hx ↦ by linarith [hx.1]
  have h1_one : (fun x : ℝ ↦ 2 * x / (x + 1)) 1 = 1 := by norm_num
  have h1_sub : IsSubmultiplicativeOn (fun x : ℝ ↦ 2 * x / (x + 1)) (Set.Ioc (0 : ℝ) 1) := by
    rw [isSubmultiplicativeOn_iff]
    intro x hx y hy
    have hx0 : 0 < x := hx.1
    have hy0 : 0 < y := hy.1
    have hx1 : 0 < x + 1 := by linarith
    have hy1 : 0 < y + 1 := by linarith
    have hxy1 : 0 < x * y + 1 := by positivity
    rw [div_mul_div_comm, div_le_div_iff₀ hxy1 (mul_pos hx1 hy1)]
    have hnn : 0 ≤ (2 * x * y) * ((1 - x) * (1 - y)) :=
      mul_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hy.2))
    linarith
  have hd1 : ∀ x ∈ Set.Ioc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ 2 * t / (t + 1)) (2 / (x + 1) ^ 2) x := by
    intro x hx
    have hnum : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by
      simpa using (hasDerivAt_id x).const_mul 2
    have hden : HasDerivAt (fun t : ℝ ↦ t + 1) 1 x := (hasDerivAt_id x).add_const 1
    refine (hnum.div hden (by linarith [hx.1])).congr_deriv ?_
    ring
  have hop1_eq : ∀ x ∈ Set.Ioc (0 : ℝ) 1,
      weierstrassDerivOp (fun t : ℝ ↦ 2 * t / (t + 1)) (Set.Ioc (0 : ℝ) 1) x =
        2 * x / (x + 1) ^ 2 := by
    intro x hx
    rw [weierstrassDerivOp_eq_mul_of_hasDerivWithinAt (hd1 x hx).hasDerivWithinAt
      (uniqueDiffOn_Ioc (0 : ℝ) 1 x hx)]
    ring
  have h1_op : MonotoneOn (weierstrassDerivOp (fun x : ℝ ↦ 2 * x / (x + 1)) (Set.Ioc (0 : ℝ) 1))
      (Set.Ioc (0 : ℝ) 1) := by
    intro x hx y hy hxy
    have hx1 : 0 < (x + 1) ^ 2 := sq_pos_of_pos (by linarith [hx.1])
    have hy1 : 0 < (y + 1) ^ 2 := sq_pos_of_pos (by linarith [hy.1])
    rw [hop1_eq x hx, hop1_eq y hy, div_le_div_iff₀ hx1 hy1]
    have hxy_le : x * y ≤ 1 := by nlinarith [hx.1, hx.2, hy.1, hy.2]
    have hnn : 0 ≤ 2 * (y - x) * (1 - x * y) :=
      mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr hxy)) (sub_nonneg.mpr hxy_le)
    linarith
  have h1_wf : IsWeierstrassFun (fun x : ℝ ↦ 2 * x / (x + 1)) (Set.Ioc (0 : ℝ) 1) :=
    (isWeierstrassFun_iff_isLeftWeierstrass_and_isSubmultiplicativeOn _ _).mpr
      ⟨isLeftWeierstrass_of_monotoneOn_weierstrassDerivOp isWeierstrassInterval_Ioc_zero_one
        h1_pos h1_one h1_c (h1_op.mono interior_subset), h1_sub⟩
  obtain ⟨h2_pos, h2_c, h2_one, h2_sub, h2_op, h2_wf⟩ :=
    inv_weierstrass_props isWeierstrassInterval_Ioc_zero_one
  have hnot_left : ¬ IsLeftWeierstrass (fun x : ℝ ↦ (2 * x / (x + 1)) * x⁻¹)
      (Set.Ioc (0 : ℝ) 1) := by
    intro hl
    have hineq := hl.ineq (x := 1 / 2) ⟨by norm_num, by norm_num⟩
      (y := 1 / 2) ⟨by norm_num, by norm_num⟩
    norm_num at hineq
  have hnot_op : ¬ MonotoneOn
      (weierstrassDerivOp (fun x : ℝ ↦ (2 * x / (x + 1)) * x⁻¹) (Set.Ioc (0 : ℝ) 1))
      (Set.Ioc (0 : ℝ) 1) := by
    intro hm
    have hhalf : (1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hone : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
    have hle := hm hhalf hone (by norm_num)
    have hd_prod : ∀ x ∈ Set.Ioc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ (2 * t / (t + 1)) * t⁻¹)
          ((2 / (x + 1) ^ 2) * x⁻¹ + (2 * x / (x + 1)) * -(x ^ 2)⁻¹) x :=
      fun x hx ↦ (hd1 x hx).mul (hasDerivAt_inv hx.1.ne')
    rw [weierstrassDerivOp_eq_mul_of_hasDerivWithinAt (hd_prod (1 / 2) hhalf).hasDerivWithinAt
        (uniqueDiffOn_Ioc (0 : ℝ) 1 (1 / 2) hhalf),
      weierstrassDerivOp_eq_mul_of_hasDerivWithinAt (hd_prod 1 hone).hasDerivWithinAt
        (uniqueDiffOn_Ioc (0 : ℝ) 1 1 hone)] at hle
    norm_num at hle
  have hnot_wf : ¬ IsWeierstrassFun (fun x : ℝ ↦ (2 * x / (x + 1)) * x⁻¹)
      (Set.Ioc (0 : ℝ) 1) :=
    fun hw ↦ hnot_left hw.isLeftWeierstrass
  exact ⟨h1_pos, h2_pos, h1_c, h2_c, h1_one, h2_one, h1_sub, h2_sub, h1_op, h2_op, h1_wf, h2_wf,
    hnot_left, hnot_op, hnot_wf⟩

/-- On `[1, ∞)`, `g₁ x = 1 + Real.log x` and `g₂ x = x⁻¹` are both positive `C^1` Weierstrass
functions normalized at `1` with monotone `weierstrassDerivOp`, yet their product fails both
`IsLeftWeierstrass` and `IsWeierstrassFun` on `[1, ∞)` (witness `x = y = Real.exp 1`). -/
theorem not_isLeftWeierstrass_mul_positive_Ici :
    (∀ x ∈ Set.Ici (1 : ℝ), 0 < 1 + Real.log x) ∧
      (∀ x ∈ Set.Ici (1 : ℝ), 0 < x⁻¹) ∧
      ContDiffOn ℝ 1 (fun x : ℝ ↦ 1 + Real.log x) (Set.Ici (1 : ℝ)) ∧
      ContDiffOn ℝ 1 (fun x : ℝ ↦ x⁻¹) (Set.Ici (1 : ℝ)) ∧
      (fun x : ℝ ↦ 1 + Real.log x) 1 = 1 ∧
      (fun x : ℝ ↦ x⁻¹) 1 = 1 ∧
      IsSubmultiplicativeOn (fun x : ℝ ↦ 1 + Real.log x) (Set.Ici (1 : ℝ)) ∧
      IsSubmultiplicativeOn (fun x : ℝ ↦ x⁻¹) (Set.Ici (1 : ℝ)) ∧
      MonotoneOn (weierstrassDerivOp (fun x : ℝ ↦ 1 + Real.log x) (Set.Ici (1 : ℝ)))
        (Set.Ici (1 : ℝ)) ∧
      MonotoneOn (weierstrassDerivOp (fun x : ℝ ↦ x⁻¹) (Set.Ici (1 : ℝ)))
        (Set.Ici (1 : ℝ)) ∧
      IsWeierstrassFun (fun x : ℝ ↦ 1 + Real.log x) (Set.Ici (1 : ℝ)) ∧
      IsWeierstrassFun (fun x : ℝ ↦ x⁻¹) (Set.Ici (1 : ℝ)) ∧
      ¬ IsLeftWeierstrass (fun x : ℝ ↦ (1 + Real.log x) * x⁻¹) (Set.Ici (1 : ℝ)) ∧
      ¬ IsWeierstrassFun (fun x : ℝ ↦ (1 + Real.log x) * x⁻¹) (Set.Ici (1 : ℝ)) := by
  have h1_pos : ∀ x ∈ Set.Ici (1 : ℝ), 0 < 1 + Real.log x := fun x hx ↦ by
    linarith [Real.log_nonneg hx]
  have h1_c : ContDiffOn ℝ 1 (fun x : ℝ ↦ 1 + Real.log x) (Set.Ici (1 : ℝ)) :=
    contDiffOn_const.add
      (Real.contDiffOn_log.mono fun x hx ↦ ne_of_gt (lt_of_lt_of_le zero_lt_one hx))
  have h1_one : (fun x : ℝ ↦ 1 + Real.log x) 1 = 1 := by simp
  have h1_sub : IsSubmultiplicativeOn (fun x : ℝ ↦ 1 + Real.log x) (Set.Ici (1 : ℝ)) := by
    rw [isSubmultiplicativeOn_iff]
    intro x hx y hy
    have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
    have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy
    rw [Real.log_mul hx0.ne' hy0.ne']
    have hnn : 0 ≤ Real.log x * Real.log y :=
      mul_nonneg (Real.log_nonneg hx) (Real.log_nonneg hy)
    linarith
  have hop1_eq : ∀ x ∈ Set.Ici (1 : ℝ),
      weierstrassDerivOp (fun t : ℝ ↦ 1 + Real.log t) (Set.Ici (1 : ℝ)) x = 1 := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
    have hd : HasDerivWithinAt (fun t : ℝ ↦ 1 + Real.log t) x⁻¹ (Set.Ici (1 : ℝ)) x :=
      ((Real.hasDerivAt_log hx0.ne').const_add 1).hasDerivWithinAt
    rw [weierstrassDerivOp_eq_mul_of_hasDerivWithinAt hd (uniqueDiffOn_Ici (1 : ℝ) x hx)]
    exact mul_inv_cancel₀ hx0.ne'
  have h1_op : MonotoneOn (weierstrassDerivOp (fun x : ℝ ↦ 1 + Real.log x) (Set.Ici (1 : ℝ)))
      (Set.Ici (1 : ℝ)) := by
    intro x hx y hy _
    rw [hop1_eq x hx, hop1_eq y hy]
  have h1_wf : IsWeierstrassFun (fun x : ℝ ↦ 1 + Real.log x) (Set.Ici (1 : ℝ)) :=
    (isWeierstrassFun_iff_isLeftWeierstrass_and_isSubmultiplicativeOn _ _).mpr
      ⟨isLeftWeierstrass_of_monotoneOn_weierstrassDerivOp isWeierstrassInterval_Ici_one
        h1_pos h1_one h1_c (h1_op.mono interior_subset), h1_sub⟩
  obtain ⟨h2_pos, h2_c, h2_one, h2_sub, h2_op, h2_wf⟩ :=
    inv_weierstrass_props isWeierstrassInterval_Ici_one
  have hnot_left : ¬ IsLeftWeierstrass (fun x : ℝ ↦ (1 + Real.log x) * x⁻¹)
      (Set.Ici (1 : ℝ)) := by
    intro hl
    have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    have he_mem : Real.exp 1 ∈ Set.Ici (1 : ℝ) := he1.le
    have hineq := hl.ineq he_mem he_mem
    have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have hlog_ee : Real.log (Real.exp 1 * Real.exp 1) = 2 := by
      rw [Real.log_mul he_pos.ne' he_pos.ne', Real.log_exp]
      ring
    rw [Real.log_exp, hlog_ee] at hineq
    have hmul : (4 / Real.exp 1 - 1) * (Real.exp 1) ^ 2 ≤
        (3 / (Real.exp 1) ^ 2) * (Real.exp 1) ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have h1_eq : (1 + 1) * (Real.exp 1)⁻¹ + (1 + 1) * (Real.exp 1)⁻¹ - 1 =
          4 / Real.exp 1 - 1 := by ring
      have h2_eq : (1 + 2) * (Real.exp 1 * Real.exp 1)⁻¹ = 3 / (Real.exp 1) ^ 2 := by
        rw [← sq]
        ring
      linarith
    have he_ne : Real.exp 1 ≠ 0 := he_pos.ne'
    have hpoly : 4 * Real.exp 1 - (Real.exp 1) ^ 2 ≤ 3 := by
      have hL : (4 / Real.exp 1 - 1) * (Real.exp 1) ^ 2 = 4 * Real.exp 1 - (Real.exp 1) ^ 2 := by
        field_simp [he_ne]
      have hR : (3 / (Real.exp 1) ^ 2) * (Real.exp 1) ^ 2 = 3 := by
        field_simp [he_ne]
      linarith
    have he_lt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hprod_pos : 0 < (Real.exp 1 - 1) * (3 - Real.exp 1) :=
      mul_pos (sub_pos.mpr he1) (sub_pos.mpr he_lt)
    linarith
  have hnot_wf : ¬ IsWeierstrassFun (fun x : ℝ ↦ (1 + Real.log x) * x⁻¹) (Set.Ici (1 : ℝ)) :=
    fun hw ↦ hnot_left hw.isLeftWeierstrass
  exact ⟨h1_pos, h2_pos, h1_c, h2_c, h1_one, h2_one, h1_sub, h2_sub, h1_op, h2_op, h1_wf, h2_wf,
    hnot_left, hnot_wf⟩

/-- Counterexample to product closure without a shared monotonicity direction: even when both
factors are positive `C^1` Weierstrass functions normalized at `1` with monotone
`weierstrassDerivOp` on `J`, their product need not be a Weierstrass function on `J`. -/
theorem not_product_closure_of_positive_weierstrassFun :
    ¬ (∀ (J : Set ℝ), IsWeierstrassInterval J →
      ∀ (f : Fin 2 → ℝ → ℝ),
        (∀ i, ∀ x ∈ J, 0 < f i x) →
        (∀ i, ContDiffOn ℝ 1 (f i) J) →
        (∀ i, f i 1 = 1) →
        (∀ i, IsSubmultiplicativeOn (f i) J) →
        (∀ i, MonotoneOn (weierstrassDerivOp (f i) J) J) →
        IsWeierstrassFun (fun x ↦ ∏ i, f i x) J) := by
  intro h
  obtain ⟨h1_pos, h2_pos, h1_c, h2_c, h1_one, h2_one, h1_sub, h2_sub, h1_op, h2_op, _, _, _, _,
    hnot_wf⟩ := not_isLeftWeierstrass_mul_positive_Ioc
  let f : Fin 2 → ℝ → ℝ := Fin.cases (fun x : ℝ ↦ 2 * x / (x + 1)) (fun _ x ↦ x⁻¹)
  have hf0 : f 0 = fun x : ℝ ↦ 2 * x / (x + 1) := Fin.cases_zero
  have hf1 : f 1 = fun x : ℝ ↦ x⁻¹ := Fin.cases_succ (0 : Fin 1)
  have hwf := h (Set.Ioc (0 : ℝ) 1) isWeierstrassInterval_Ioc_zero_one f
    (Fin.forall_fin_two.mpr ⟨by rw [hf0]; exact h1_pos, by rw [hf1]; exact h2_pos⟩)
    (Fin.forall_fin_two.mpr ⟨by rw [hf0]; exact h1_c, by rw [hf1]; exact h2_c⟩)
    (Fin.forall_fin_two.mpr ⟨by rw [hf0]; exact h1_one, by rw [hf1]; exact h2_one⟩)
    (Fin.forall_fin_two.mpr ⟨by rw [hf0]; exact h1_sub, by rw [hf1]; exact h2_sub⟩)
    (Fin.forall_fin_two.mpr ⟨by rw [hf0]; exact h1_op, by rw [hf1]; exact h2_op⟩)
  have hprod : (fun x : ℝ ↦ ∏ i : Fin 2, f i x) =
      fun x : ℝ ↦ (2 * x / (x + 1)) * x⁻¹ := by
    ext x
    rw [Fin.prod_univ_two, hf0, hf1]
  rw [hprod] at hwf
  exact hnot_wf hwf

end ProductClosureCounterexamples

section Example2Counterexamples

/-- The unnormalized sine function `x ↦ sin (π / 4 * x)` does not satisfy `f 1 = 1`:
`sin (π / 4 * 1) = √2 / 2 ≠ 1`. -/
theorem sin_pi_div_four_ne_one : Real.sin (Real.pi / 4 * 1) ≠ 1 := by
  rw [mul_one, Real.sin_pi_div_four]
  intro h
  have hsqrt : Real.sqrt 2 = 2 := by linarith
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [hsqrt] at hsq
  norm_num at hsq

/-- The lower bound `x + y - 1 ≤ sin (4 / π * arcsin x * arcsin y)` fails at `x = y = 1`,
where `1 + 1 - 1 = 1 > sin π = 0`. -/
theorem not_prz2_displayed_lhs_at_one_one :
    ¬ ((1 : ℝ) + 1 - 1 ≤ Real.sin (4 / Real.pi * Real.arcsin 1 * Real.arcsin 1)) := by
  have harg : 4 / Real.pi * Real.arcsin 1 * Real.arcsin 1 = Real.pi := by
    rw [Real.arcsin_one]
    field_simp [Real.pi_ne_zero]
    norm_num
  rw [harg, Real.sin_pi]
  norm_num

/-- The upper bound `sin (4 / π * arcsin x * arcsin y) ≤ x * y` fails at `x = 1 / 2, y = 1`, where
`sin (4 / π * arcsin (1 / 2) * arcsin 1) = sin (π / 3) = √3 / 2 > 1 / 2`. -/
theorem not_prz2_displayed_rhs_at_half_one :
    ¬ (Real.sin (4 / Real.pi * Real.arcsin (1 / 2) * Real.arcsin 1) ≤ (1 / 2 : ℝ) * 1) := by
  have harcsin_half : Real.arcsin (1 / 2) = Real.pi / 6 := by
    rw [← Real.sin_pi_div_six]
    exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  rw [harcsin_half, Real.arcsin_one]
  have harg : 4 / Real.pi * (Real.pi / 6) * (Real.pi / 2) = Real.pi / 3 := by
    field_simp [Real.pi_ne_zero]
    ring
  rw [harg, Real.sin_pi_div_three]
  intro h
  have hsqrt : (1 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  linarith

/-- On `(0, 1]`, `h x = sin (π / 2 * x)` is positive, `C^1`, satisfies `h 1 = 1`, and is
submultiplicative, yet fails `IsLeftWeierstrass` (witness `x = 1 / 2, y = 2 / 3`), fails
`IsWeierstrassFun`, and has non-monotone `weierstrassDerivOp` on `(0, 1]` (witness `1 / 2 < 1`). -/
theorem not_isLeftWeierstrass_sin_pi_div_two :
    (∀ x ∈ Set.Ioc (0 : ℝ) 1, 0 < Real.sin (Real.pi / 2 * x)) ∧
      ContDiffOn ℝ 1 (fun x : ℝ ↦ Real.sin (Real.pi / 2 * x)) (Set.Ioc (0 : ℝ) 1) ∧
      Real.sin (Real.pi / 2 * 1) = 1 ∧
      IsSubmultiplicativeOn (fun x : ℝ ↦ Real.sin (Real.pi / 2 * x)) (Set.Ioc (0 : ℝ) 1) ∧
      ¬ IsLeftWeierstrass (fun x : ℝ ↦ Real.sin (Real.pi / 2 * x)) (Set.Ioc (0 : ℝ) 1) ∧
      ¬ IsWeierstrassFun (fun x : ℝ ↦ Real.sin (Real.pi / 2 * x)) (Set.Ioc (0 : ℝ) 1) ∧
      ¬ MonotoneOn
        (weierstrassDerivOp (fun x : ℝ ↦ Real.sin (Real.pi / 2 * x)) (Set.Ioc (0 : ℝ) 1))
        (Set.Ioc (0 : ℝ) 1) := by
  have hpos : ∀ x ∈ Set.Ioc (0 : ℝ) 1, 0 < Real.sin (Real.pi / 2 * x) := by
    intro x hx
    have hx_pos : 0 < Real.pi / 2 * x := mul_pos (div_pos Real.pi_pos zero_lt_two) hx.1
    have hx_lt : Real.pi / 2 * x < Real.pi := by
      have hle : Real.pi / 2 * x ≤ Real.pi / 2 := mul_le_of_le_one_right (by positivity) hx.2
      linarith [Real.pi_pos]
    exact Real.sin_pos_of_pos_of_lt_pi hx_pos hx_lt
  have hc : ContDiffOn ℝ 1 (fun x : ℝ ↦ Real.sin (Real.pi / 2 * x)) (Set.Ioc (0 : ℝ) 1) :=
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).contDiffOn
  have h1 : Real.sin (Real.pi / 2 * 1) = 1 := by
    rw [mul_one, Real.sin_pi_div_two]
  have hd : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ Real.sin (Real.pi / 2 * t))
      (Real.pi / 2 * Real.cos (Real.pi / 2 * x)) x := by
    intro x
    have hlin : HasDerivAt (fun t : ℝ ↦ Real.pi / 2 * t) (Real.pi / 2) x := by
      simpa using (hasDerivAt_id x).const_mul (Real.pi / 2)
    exact ((Real.hasDerivAt_sin (Real.pi / 2 * x)).comp x hlin).congr_deriv (by ring)
  have hsub : IsSubmultiplicativeOn (fun x : ℝ ↦ Real.sin (Real.pi / 2 * x))
      (Set.Ioc (0 : ℝ) 1) := by
    let f' : ℝ → ℝ := fun x ↦ Real.pi / 2 * Real.cos (Real.pi / 2 * x)
    let k : ℝ → ℝ := fun x ↦
      (Real.pi / 2 * x * Real.cos (Real.pi / 2 * x)) / Real.sin (Real.pi / 2 * x)
    have hk_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt k
          ((Real.pi / 4 * (Real.sin (Real.pi * x) - Real.pi * x)) /
            (Real.sin (Real.pi / 2 * x)) ^ 2) x := by
      intro x hx
      have hax_pos : 0 < Real.pi / 2 * x := mul_pos (div_pos Real.pi_pos zero_lt_two) hx.1
      have hax_lt : Real.pi / 2 * x < Real.pi := by
        have hle : Real.pi / 2 * x ≤ Real.pi / 2 :=
          mul_le_of_le_one_right (by positivity) hx.2.le
        linarith [Real.pi_pos]
      have hsin_pos : 0 < Real.sin (Real.pi / 2 * x) := Real.sin_pos_of_pos_of_lt_pi hax_pos hax_lt
      have hlin : HasDerivAt (fun t : ℝ ↦ Real.pi / 2 * t) (Real.pi / 2) x := by
        simpa using (hasDerivAt_id x).const_mul (Real.pi / 2)
      have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (Real.pi / 2 * t))
          (-Real.sin (Real.pi / 2 * x) * (Real.pi / 2)) x :=
        (Real.hasDerivAt_cos (Real.pi / 2 * x)).comp x hlin
      have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (Real.pi / 2 * t))
          (Real.cos (Real.pi / 2 * x) * (Real.pi / 2)) x :=
        (Real.hasDerivAt_sin (Real.pi / 2 * x)).comp x hlin
      have hnum : HasDerivAt (fun t : ℝ ↦ Real.pi / 2 * t * Real.cos (Real.pi / 2 * t))
          (Real.pi / 2 * Real.cos (Real.pi / 2 * x) +
            Real.pi / 2 * x * (-Real.sin (Real.pi / 2 * x) * (Real.pi / 2))) x :=
        hlin.fun_mul hcos
      refine (hnum.fun_div hsin hsin_pos.ne').congr_deriv ?_
      calc
        ((Real.pi / 2 * Real.cos (Real.pi / 2 * x) +
              Real.pi / 2 * x * (-Real.sin (Real.pi / 2 * x) * (Real.pi / 2))) *
            Real.sin (Real.pi / 2 * x) -
            Real.pi / 2 * x * Real.cos (Real.pi / 2 * x) *
              (Real.cos (Real.pi / 2 * x) * (Real.pi / 2))) /
            Real.sin (Real.pi / 2 * x) ^ 2
          = (Real.pi / 2 * (Real.sin (Real.pi / 2 * x) * Real.cos (Real.pi / 2 * x) -
              Real.pi / 2 * x *
                (Real.sin (Real.pi / 2 * x) ^ 2 + Real.cos (Real.pi / 2 * x) ^ 2))) /
              Real.sin (Real.pi / 2 * x) ^ 2 := by
            ring
        _ = (Real.pi / 2 *
              (Real.sin (Real.pi / 2 * x) * Real.cos (Real.pi / 2 * x) - Real.pi / 2 * x)) /
              Real.sin (Real.pi / 2 * x) ^ 2 := by
            rw [Real.sin_sq_add_cos_sq, mul_one]
        _ = (Real.pi / 4 * (Real.sin (Real.pi * x) - Real.pi * x)) /
              Real.sin (Real.pi / 2 * x) ^ 2 := by
            have h2 : Real.pi * x = 2 * (Real.pi / 2 * x) := by ring
            rw [h2, Real.sin_two_mul]
            ring
    have hk_anti : AntitoneOn k (Set.Ioo (0 : ℝ) 1) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioo 0 1)
        (f' := fun x ↦ (Real.pi / 4 * (Real.sin (Real.pi * x) - Real.pi * x)) /
          (Real.sin (Real.pi / 2 * x)) ^ 2)
        (fun x hx ↦ (hk_deriv x hx).continuousAt.continuousWithinAt) ?_ ?_
      · intro x hx
        rw [interior_Ioo] at hx
        exact (hk_deriv x hx).hasDerivWithinAt
      · intro x hx
        rw [interior_Ioo] at hx
        have hpix_pos : 0 < Real.pi * x := mul_pos Real.pi_pos hx.1
        have hsin_le : Real.sin (Real.pi * x) - Real.pi * x ≤ 0 :=
          sub_nonpos.mpr (Real.sin_le hpix_pos.le)
        have hnum : Real.pi / 4 * (Real.sin (Real.pi * x) - Real.pi * x) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (div_nonneg Real.pi_pos.le (by norm_num)) hsin_le
        exact div_nonpos_of_nonpos_of_nonneg hnum (sq_nonneg _)
    have hanti : AntitoneOn (fun x ↦ x * f' x / Real.sin (Real.pi / 2 * x))
        (interior (Set.Ioc (0 : ℝ) 1)) := by
      rw [interior_Ioc]
      intro x hx y hy hxy
      have h_eq : ∀ t : ℝ, t * f' t / Real.sin (Real.pi / 2 * t) = k t := by
        intro t
        simp only [f', k]
        ring
      dsimp only
      rw [h_eq x, h_eq y]
      exact hk_anti hx hy hxy
    exact isSubmultiplicativeOn_of_antitoneOn_mul_div isWeierstrassInterval_Ioc_zero_one
      hpos h1 (fun x _ ↦ (hd x).continuousAt.continuousWithinAt) (fun x _ ↦ hd x) hanti
  have hnot_left : ¬ IsLeftWeierstrass (fun x : ℝ ↦ Real.sin (Real.pi / 2 * x))
      (Set.Ioc (0 : ℝ) 1) := by
    intro hl
    have hineq := hl.ineq (x := 1 / 2) ⟨by norm_num, by norm_num⟩
      (y := 2 / 3) ⟨by norm_num, by norm_num⟩
    have ha1 : Real.pi / 2 * (1 / 2 : ℝ) = Real.pi / 4 := by ring
    have ha2 : Real.pi / 2 * (2 / 3 : ℝ) = Real.pi / 3 := by ring
    have ha3 : Real.pi / 2 * ((1 / 2 : ℝ) * (2 / 3)) = Real.pi / 6 := by ring
    rw [ha1, ha2, ha3, Real.sin_pi_div_four, Real.sin_pi_div_three, Real.sin_pi_div_six] at hineq
    have hsqrt2 : (14 / 10 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 14 / 10)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by norm_num)
    have hsqrt3 : (17 / 10 : ℝ) < Real.sqrt 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17 / 10)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by norm_num)
    linarith
  have hnot_wf : ¬ IsWeierstrassFun (fun x : ℝ ↦ Real.sin (Real.pi / 2 * x))
      (Set.Ioc (0 : ℝ) 1) :=
    fun hw ↦ hnot_left hw.isLeftWeierstrass
  have hnot_op : ¬ MonotoneOn
      (weierstrassDerivOp (fun x : ℝ ↦ Real.sin (Real.pi / 2 * x)) (Set.Ioc (0 : ℝ) 1))
      (Set.Ioc (0 : ℝ) 1) := by
    intro hm
    have hhalf : (1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hone : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
    have hle := hm hhalf hone (by norm_num)
    rw [weierstrassDerivOp_eq_mul_of_hasDerivWithinAt (hd (1 / 2)).hasDerivWithinAt
        (uniqueDiffOn_Ioc (0 : ℝ) 1 (1 / 2) hhalf),
      weierstrassDerivOp_eq_mul_of_hasDerivWithinAt (hd 1).hasDerivWithinAt
        (uniqueDiffOn_Ioc (0 : ℝ) 1 1 hone)] at hle
    have ha1 : Real.pi / 2 * (1 / 2 : ℝ) = Real.pi / 4 := by ring
    have ha2 : Real.pi / 2 * (1 : ℝ) = Real.pi / 2 := by ring
    rw [ha1, ha2, Real.cos_pi_div_four, Real.cos_pi_div_two] at hle
    have hpos_val : 0 < (1 / 2 : ℝ) * (Real.pi / 2 * (Real.sqrt 2 / 2)) := by positivity
    linarith
  exact ⟨hpos, hc, h1, hsub, hnot_left, hnot_wf, hnot_op⟩

end Example2Counterexamples

end Papers.arxiv_2512_04650
