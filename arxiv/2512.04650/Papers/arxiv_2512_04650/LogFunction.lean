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

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2512_04650.Criteria

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The Base-2 Logarithm Weierstrass Function and Multiplicative Generalizations

Study of the base-2 logarithm function `L(x) = log_2 (1 + x)` as a Weierstrass function on the
intervals `(0, 1]` and `[1, ∞)`, together with the resulting multiplicative product inequality and
its low-arity algebraic equivalences, formalizing Section 4 of Halina Wiśniewska, *"Weierstrass
functions and a generalization of the additive-multiplicative Weierstrass inequality"*
(`arXiv:2512.04650v1`).

## Main declarations

* `Papers.arxiv_2512_04650.logTwoAddOne`, `Papers.arxiv_2512_04650.logTwoAddOne_def`,
  `Papers.arxiv_2512_04650.logTwoAddOne_apply`, `Papers.arxiv_2512_04650.logTwoAddOne_eq_div`,
  `Papers.arxiv_2512_04650.logTwoAddOne_one`, `Papers.arxiv_2512_04650.logTwoAddOne_pos`:
  the function `L(x) = Real.logb 2 (1 + x)` and its basic evaluation and positivity API.
* `Papers.arxiv_2512_04650.isSubmultiplicativeOn_logTwoAddOne`,
  `Papers.arxiv_2512_04650.isSubmultiplicativeOn_logTwoAddOne_Ioc`,
  `Papers.arxiv_2512_04650.isSubmultiplicativeOn_logTwoAddOne_Ici`,
  `Papers.arxiv_2512_04650.not_isSubmultiplicativeOn_logTwoAddOne_Ioi`:
  direct proof of submultiplicativity on `(0, 1]` and `[1, ∞)` separately via the logarithmic
  derivative criterion, and failure of submultiplicativity on `(0, ∞)`.
* `Papers.arxiv_2512_04650.strictMonoOn_mul_deriv_logTwoAddOne`,
  `Papers.arxiv_2512_04650.weierstrassDerivOp_logTwoAddOne_eq`,
  `Papers.arxiv_2512_04650.strictMonoOn_weierstrassDerivOp_logTwoAddOne`,
  `Papers.arxiv_2512_04650.isLeftWeierstrass_logTwoAddOne`,
  `Papers.arxiv_2512_04650.strict_isLeftWeierstrass_logTwoAddOne`,
  `Papers.arxiv_2512_04650.isWeierstrassFun_logTwoAddOne`,
  `Papers.arxiv_2512_04650.not_strict_isLeftWeierstrass_logTwoAddOne_of_ne`:
  strict monotonicity of `H_L(x) = x / ((1 + x) * Real.log 2)` and the left-Weierstrass, strict
  left-Weierstrass, and Weierstrass properties of `logTwoAddOne` on `J`.
* `Papers.arxiv_2512_04650.prod_one_add_le_two_pow_mul_one_add_prod_of_one_le`,
  `Papers.arxiv_2512_04650.prod_one_add_le_two_pow_mul_one_add_prod`:
  multiplicative product inequality `∏ i, (1 + x i) ≤ 2 ^ (n - 1) * (1 + ∏ i, x i)` on `J`.
* `Papers.arxiv_2512_04650.prod_one_add_le_two_iff`,
  `Papers.arxiv_2512_04650.prod_one_add_le_two_of_isWeierstrassInterval`,
  `Papers.arxiv_2512_04650.prod_one_add_le_two_sq_iff`,
  `Papers.arxiv_2512_04650.three_var_weierstrass_log_ineq`:
  two- and three-variable multiplicative inequalities and algebraic equivalences.

## Source correspondence

* `WeierstrassaInequality.tex` (Section 4, `arXiv:2512.04650v1`):
  * Definition of `L(x) = log_2 (1 + x)`: `Papers.arxiv_2512_04650.logTwoAddOne`.
  * Equation `\label{kk}` (Finol–Wójtowicz Theorem 10(i)):
    `Papers.arxiv_2512_04650.isSubmultiplicativeOn_logTwoAddOne`,
    `Papers.arxiv_2512_04650.isSubmultiplicativeOn_logTwoAddOne_Ioc`,
    `Papers.arxiv_2512_04650.isSubmultiplicativeOn_logTwoAddOne_Ici`,
    `Papers.arxiv_2512_04650.not_isSubmultiplicativeOn_logTwoAddOne_Ioi`.
  * Theorem 3(i):
    `Papers.arxiv_2512_04650.strictMonoOn_mul_deriv_logTwoAddOne`,
    `Papers.arxiv_2512_04650.weierstrassDerivOp_logTwoAddOne_eq`,
    `Papers.arxiv_2512_04650.strictMonoOn_weierstrassDerivOp_logTwoAddOne`,
    `Papers.arxiv_2512_04650.isLeftWeierstrass_logTwoAddOne`,
    `Papers.arxiv_2512_04650.strict_isLeftWeierstrass_logTwoAddOne`,
    `Papers.arxiv_2512_04650.isWeierstrassFun_logTwoAddOne`.
  * Theorem 3(ii):
    `Papers.arxiv_2512_04650.prod_one_add_le_two_pow_mul_one_add_prod`,
    `Papers.arxiv_2512_04650.prod_one_add_le_two_pow_mul_one_add_prod_of_one_le`.
  * Remark 3:
    `Papers.arxiv_2512_04650.prod_one_add_le_two_iff`,
    `Papers.arxiv_2512_04650.prod_one_add_le_two_of_isWeierstrassInterval`,
    `Papers.arxiv_2512_04650.prod_one_add_le_two_sq_iff`,
    `Papers.arxiv_2512_04650.three_var_weierstrass_log_ineq`.

## Formalization notes

* In `arXiv:2512.04650v1` Theorem 3(i), strictness of the
  left-Weierstrass inequality holds for `x ≠ 1` and `y ≠ 1` rather than `x ≠ y` (since
  `L 1 = 1` yields equality whenever `x = 1` or `y = 1`, e.g. `x = 1, y = 2` on `[1, ∞)`).
* See `Papers/arxiv_2512_04650/README.md` (`## Formalization Notes`) for details and
  counterexamples.
-/

public section

namespace Papers.arxiv_2512_04650

section Definition

/-- Base-2 logarithm function `L(x) = log_2 (1 + x)`. -/
@[expose] noncomputable def logTwoAddOne (x : ℝ) : ℝ :=
  Real.logb 2 (1 + x)

/-- Definitional equality for `Papers.arxiv_2512_04650.logTwoAddOne`. -/
theorem logTwoAddOne_def :
    logTwoAddOne = fun x ↦ Real.logb 2 (1 + x) :=
  rfl

/-- Evaluation formula for `Papers.arxiv_2512_04650.logTwoAddOne`. -/
@[simp, grind =]
theorem logTwoAddOne_apply (x : ℝ) :
    logTwoAddOne x = Real.logb 2 (1 + x) :=
  rfl

/-- Natural-logarithm quotient expression for `Papers.arxiv_2512_04650.logTwoAddOne`. -/
theorem logTwoAddOne_eq_div (x : ℝ) :
    logTwoAddOne x = Real.log (1 + x) / Real.log 2 :=
  rfl

/-- Normalization at `1`: `logTwoAddOne 1 = 1`. -/
theorem logTwoAddOne_one : logTwoAddOne 1 = 1 := by
  rw [logTwoAddOne_apply]
  norm_num

/-- Positivity on `(0, ∞)`: `0 < logTwoAddOne x` for `0 < x`. -/
theorem logTwoAddOne_pos {x : ℝ} (hx : 0 < x) : 0 < logTwoAddOne x := by
  rw [logTwoAddOne_apply]
  exact Real.logb_pos one_lt_two (by linarith)

end Definition

section CalculusHelpers

private lemma IsWeierstrassInterval.uniqueDiffOn {J : Set ℝ} (hJ : IsWeierstrassInterval J) :
    UniqueDiffOn ℝ J := by
  rw [isWeierstrassInterval_iff] at hJ
  rcases hJ with rfl | rfl
  · exact uniqueDiffOn_Ioc (0 : ℝ) 1
  · exact uniqueDiffOn_Ici (1 : ℝ)

private lemma hasDerivAt_logTwoAddOne {x : ℝ} (hx : 0 < x) :
    HasDerivAt logTwoAddOne (1 / ((1 + x) * Real.log 2)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := (hasDerivAt_id x).const_add 1
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 / (1 + x)) x :=
    h1.log (by linarith)
  have h3 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t) / Real.log 2)
      ((1 / (1 + x)) / Real.log 2) x :=
    h2.div_const (Real.log 2)
  rw [div_div] at h3
  exact h3

private lemma contDiffOn_logTwoAddOne {J : Set ℝ} (hJ : IsWeierstrassInterval J) :
    ContDiffOn ℝ 1 logTwoAddOne J := by
  have hfn : logTwoAddOne = fun x ↦ Real.log (1 + x) / Real.log 2 :=
    funext logTwoAddOne_eq_div
  rw [hfn]
  have hlog : ContDiffOn ℝ 1 (fun x : ℝ ↦ Real.log (1 + x)) J :=
    (contDiffOn_const.add contDiffOn_id).log fun x hx ↦ by
      dsimp only [id_eq]
      linarith [hJ.pos_of_mem hx]
  exact hlog.div_const (Real.log 2)

end CalculusHelpers

section Submultiplicativity

private lemma antitoneOn_logRatio :
    AntitoneOn (fun x : ℝ ↦ x / ((1 + x) * Real.log (1 + x))) (Set.Ioi 0) := by
  let K : ℝ → ℝ := fun x ↦ x / ((1 + x) * Real.log (1 + x))
  have hK : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt K ((Real.log (1 + x) - x) / ((1 + x) * Real.log (1 + x)) ^ 2) x := by
    intro x hx
    have hx_pos : (0 : ℝ) < x := hx
    have h1x_pos : (0 : ℝ) < 1 + x := by linarith
    have hlog_pos : 0 < Real.log (1 + x) := Real.log_pos (by linarith)
    have hden_ne : (1 + x) * Real.log (1 + x) ≠ 0 :=
      mul_ne_zero h1x_pos.ne' hlog_pos.ne'
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := (hasDerivAt_id x).const_add 1
    have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 / (1 + x)) x :=
      h1.log h1x_pos.ne'
    have hv : HasDerivAt (fun t : ℝ ↦ (1 + t) * Real.log (1 + t))
        (1 * Real.log (1 + x) + (1 + x) * (1 / (1 + x))) x :=
      h1.mul hlog
    have hv' : HasDerivAt (fun t : ℝ ↦ (1 + t) * Real.log (1 + t))
        (Real.log (1 + x) + 1) x := by
      refine hv.congr_deriv ?_
      field_simp [h1x_pos.ne']
    refine ((hasDerivAt_id x).div hv' hden_ne).congr_deriv ?_
    dsimp only [id_eq]
    ring
  have hKcont : ContinuousOn K (Set.Ioi 0) :=
    fun x hx ↦ (hK x hx).continuousAt.continuousWithinAt
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi (0 : ℝ)) hKcont
    (fun x hx ↦ (hK x (by simpa [interior_Ioi] using hx)).hasDerivWithinAt) ?_
  intro x hx
  rw [interior_Ioi] at hx
  have hlog_le : Real.log (1 + x) ≤ (1 + x) - 1 :=
    Real.log_le_sub_one_of_pos (by linarith [show (0 : ℝ) < x from hx])
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)

/-- Submultiplicativity of `logTwoAddOne` on any Weierstrass interval `J` (`(0, 1]` or `[1, ∞)`),
proved directly via the logarithmic-derivative criterion. -/
theorem isSubmultiplicativeOn_logTwoAddOne {J : Set ℝ} (hJ : IsWeierstrassInterval J) :
    IsSubmultiplicativeOn logTwoAddOne J := by
  let f' : ℝ → ℝ := fun x ↦ 1 / ((1 + x) * Real.log 2)
  have hanti : AntitoneOn (fun x ↦ x * f' x / logTwoAddOne x) (interior J) := by
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    have heq : ∀ x ∈ Set.Ioi (0 : ℝ),
        x * f' x / logTwoAddOne x = x / ((1 + x) * Real.log (1 + x)) := by
      intro x _
      rw [logTwoAddOne_eq_div]
      dsimp only [f']
      field_simp [hlog2]
    intro x hx y hy hxy
    have hx_pos : x ∈ Set.Ioi (0 : ℝ) := hJ.pos_of_mem (interior_subset hx)
    have hy_pos : y ∈ Set.Ioi (0 : ℝ) := hJ.pos_of_mem (interior_subset hy)
    dsimp only
    rw [heq y hy_pos, heq x hx_pos]
    exact antitoneOn_logRatio hx_pos hy_pos hxy
  exact isSubmultiplicativeOn_of_antitoneOn_mul_div hJ
    (fun _ hx ↦ logTwoAddOne_pos (hJ.pos_of_mem hx))
    logTwoAddOne_one
    (fun _ hx ↦ (hasDerivAt_logTwoAddOne (hJ.pos_of_mem hx)).continuousAt.continuousWithinAt)
    (fun _ hx ↦ hasDerivAt_logTwoAddOne (hJ.pos_of_mem (interior_subset hx)))
    hanti

/-- Submultiplicativity of `logTwoAddOne` on `(0, 1]`. -/
theorem isSubmultiplicativeOn_logTwoAddOne_Ioc :
    IsSubmultiplicativeOn logTwoAddOne (Set.Ioc 0 1) :=
  isSubmultiplicativeOn_logTwoAddOne isWeierstrassInterval_Ioc_zero_one

/-- Submultiplicativity of `logTwoAddOne` on `[1, ∞)`. -/
theorem isSubmultiplicativeOn_logTwoAddOne_Ici :
    IsSubmultiplicativeOn logTwoAddOne (Set.Ici 1) :=
  isSubmultiplicativeOn_logTwoAddOne isWeierstrassInterval_Ici_one

/-- `logTwoAddOne` is not submultiplicative on the full ray `(0, ∞)`: at `x = 1 / 2` and `y = 2`,
`log_2 2 = 1 > log_2 (3 / 2) * log_2 3`. -/
theorem not_isSubmultiplicativeOn_logTwoAddOne_Ioi :
    ¬ IsSubmultiplicativeOn logTwoAddOne (Set.Ioi 0) := by
  intro hsub
  have hineq := hsub (1 / 2) (by norm_num) 2 (by norm_num)
  have hleft : logTwoAddOne ((1 / 2 : ℝ) * 2) = 1 := by
    norm_num [logTwoAddOne_one]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1_lt : 1 < Real.log 3 / Real.log 2 := by
    rw [one_lt_div hlog2_pos]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have h_lt_8_5 : Real.log 3 / Real.log 2 < 8 / 5 := by
    have hpow : Real.log ((3 : ℝ) ^ 5) < Real.log ((2 : ℝ) ^ 8) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at hpow
    push_cast at hpow
    rw [div_lt_iff₀ hlog2_pos]
    linarith
  have hval1 : logTwoAddOne (1 / 2) = Real.log 3 / Real.log 2 - 1 := by
    rw [logTwoAddOne_eq_div]
    have hadd : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
    rw [hadd, Real.log_div (by norm_num) (by norm_num)]
    field_simp [hlog2_pos.ne']
  have hval2 : logTwoAddOne 2 = Real.log 3 / Real.log 2 := by
    rw [logTwoAddOne_eq_div]
    norm_num
  rw [hleft, hval1, hval2] at hineq
  have hmul : (Real.log 3 / Real.log 2 - 1) * (Real.log 3 / Real.log 2) <
      (8 / 5 - 1) * (8 / 5) := by
    gcongr
  linarith

end Submultiplicativity

section Theorem3

/-- Explicit strict monotonicity of the Weierstrass derivative expression
`x ↦ x / ((1 + x) * Real.log 2)` on `(0, ∞)`. -/
theorem strictMonoOn_mul_deriv_logTwoAddOne :
    StrictMonoOn (fun x : ℝ ↦ x / ((1 + x) * Real.log 2)) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hx1 : (0 : ℝ) < 1 + x := by linarith [show (0 : ℝ) < x from hx]
  have hy1 : (0 : ℝ) < 1 + y := by linarith [show (0 : ℝ) < y from hy]
  rw [div_lt_div_iff₀ (mul_pos hx1 hlog2) (mul_pos hy1 hlog2)]
  nlinarith

/-- Explicit formula for `weierstrassDerivOp logTwoAddOne J x` on any Weierstrass interval `J`. -/
theorem weierstrassDerivOp_logTwoAddOne_eq {J : Set ℝ} (hJ : IsWeierstrassInterval J)
    {x : ℝ} (hx : x ∈ J) :
    weierstrassDerivOp logTwoAddOne J x = x / ((1 + x) * Real.log 2) := by
  have hd : HasDerivWithinAt logTwoAddOne (1 / ((1 + x) * Real.log 2)) J x :=
    (hasDerivAt_logTwoAddOne (hJ.pos_of_mem hx)).hasDerivWithinAt
  rw [weierstrassDerivOp_eq_mul_of_hasDerivWithinAt hd (hJ.uniqueDiffOn x hx)]
  ring

/-- `weierstrassDerivOp logTwoAddOne J` is strictly increasing on any Weierstrass interval `J`. -/
theorem strictMonoOn_weierstrassDerivOp_logTwoAddOne {J : Set ℝ} (hJ : IsWeierstrassInterval J) :
    StrictMonoOn (weierstrassDerivOp logTwoAddOne J) J := by
  intro x hx y hy hxy
  rw [weierstrassDerivOp_logTwoAddOne_eq hJ hx, weierstrassDerivOp_logTwoAddOne_eq hJ hy]
  exact strictMonoOn_mul_deriv_logTwoAddOne (hJ.pos_of_mem hx) (hJ.pos_of_mem hy) hxy

/-- `logTwoAddOne` has the left-Weierstrass (`l`-Weierstrass) property on any Weierstrass
interval `J`. -/
theorem isLeftWeierstrass_logTwoAddOne {J : Set ℝ} (hJ : IsWeierstrassInterval J) :
    IsLeftWeierstrass logTwoAddOne J :=
  isLeftWeierstrass_of_monotoneOn_weierstrassDerivOp hJ
    (fun _ hx ↦ logTwoAddOne_pos (hJ.pos_of_mem hx))
    logTwoAddOne_one
    (contDiffOn_logTwoAddOne hJ)
    ((strictMonoOn_weierstrassDerivOp_logTwoAddOne hJ).monotoneOn.mono interior_subset)

/-- Strict left-Weierstrass inequality for `logTwoAddOne` on any Weierstrass interval `J`:
`logTwoAddOne x + logTwoAddOne y - 1 < logTwoAddOne (x * y)` for `x, y ∈ J` with `x ≠ 1` and
`y ≠ 1`. -/
theorem strict_isLeftWeierstrass_logTwoAddOne {J : Set ℝ} (hJ : IsWeierstrassInterval J) :
    ∀ x ∈ J, x ≠ 1 → ∀ y ∈ J, y ≠ 1 →
      logTwoAddOne x + logTwoAddOne y - 1 < logTwoAddOne (x * y) :=
  strict_isLeftWeierstrass_of_strictMonoOn_weierstrassDerivOp hJ logTwoAddOne_one
    (contDiffOn_logTwoAddOne hJ)
    ((strictMonoOn_weierstrassDerivOp_logTwoAddOne hJ).mono interior_subset)

/-- Strictness of the left-Weierstrass inequality for `logTwoAddOne` fails under `x ≠ y` alone:
on `[1, ∞)`, taking `x = 1` and `y = 2` yields equality. -/
theorem not_strict_isLeftWeierstrass_logTwoAddOne_of_ne :
    ¬ (∀ x ∈ Set.Ici (1 : ℝ), ∀ y ∈ Set.Ici (1 : ℝ), x ≠ y →
      logTwoAddOne x + logTwoAddOne y - 1 < logTwoAddOne (x * y)) := by
  intro h
  have hlt := h 1 le_rfl 2 (by norm_num) (by norm_num)
  rw [logTwoAddOne_one, one_mul] at hlt
  linarith

/-- `logTwoAddOne` is a Weierstrass function on any Weierstrass interval `J`. -/
theorem isWeierstrassFun_logTwoAddOne {J : Set ℝ} (hJ : IsWeierstrassInterval J) :
    IsWeierstrassFun logTwoAddOne J :=
  (isWeierstrassFun_iff_isLeftWeierstrass_and_isSubmultiplicativeOn logTwoAddOne J).mpr
    ⟨isLeftWeierstrass_logTwoAddOne hJ, isSubmultiplicativeOn_logTwoAddOne hJ⟩

/-- Multiplicative product inequality for `1 ≤ n`: for any `x : Fin n → ℝ` in a Weierstrass
interval `J`, `∏ i, (1 + x i) ≤ 2 ^ (n - 1) * (1 + ∏ i, x i)`. -/
theorem prod_one_add_le_two_pow_mul_one_add_prod_of_one_le {J : Set ℝ}
    (hJ : IsWeierstrassInterval J) {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ)
    (hx : ∀ i, x i ∈ J) :
    ∏ i, (1 + x i) ≤ 2 ^ (n - 1) * (1 + ∏ i, x i) := by
  have hl := (isLeftWeierstrass_logTwoAddOne hJ).sum_sub_le_map_prod hJ x hx
  have hterm_ne : ∀ i ∈ Finset.univ, 1 + x i ≠ 0 := fun i _ ↦
    (by linarith [hJ.pos_of_mem (hx i)])
  have hprod_pos : 0 < ∏ i, x i := hJ.pos_of_mem (hJ.prod_fin_mem hx)
  have hleft_pos : 0 < ∏ i, (1 + x i) :=
    Finset.prod_pos fun i _ ↦ by linarith [hJ.pos_of_mem (hx i)]
  have hright_pos : 0 < (2 : ℝ) ^ (n - 1) * (1 + ∏ i, x i) :=
    mul_pos (by positivity) (by linarith)
  have hsum_eq : ∑ i, logTwoAddOne (x i) = Real.logb 2 (∏ i, (1 + x i)) := by
    simp only [logTwoAddOne_apply]
    exact (Real.logb_prod Finset.univ (fun i ↦ 1 + x i) hterm_ne).symm
  have hpow_eq : (n : ℝ) - 1 = Real.logb 2 ((2 : ℝ) ^ (n - 1)) := by
    rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one, Nat.cast_sub hn, Nat.cast_one]
  have hrhs_eq : ((n : ℝ) - 1) + logTwoAddOne (∏ i, x i) =
      Real.logb 2 ((2 : ℝ) ^ (n - 1) * (1 + ∏ i, x i)) := by
    rw [hpow_eq, logTwoAddOne_apply, ← Real.logb_mul (by positivity) (by linarith)]
  have hlogb : Real.logb 2 (∏ i, (1 + x i)) ≤
      Real.logb 2 ((2 : ℝ) ^ (n - 1) * (1 + ∏ i, x i)) := by
    rw [← hsum_eq, ← hrhs_eq]
    linarith
  exact (Real.logb_le_logb one_lt_two hleft_pos hright_pos).mp hlogb

/-- Generalized multiplicative Weierstrass inequality: for `2 ≤ n` and `x : Fin n → ℝ` in a
Weierstrass interval `J`, `∏ i, (1 + x i) ≤ 2 ^ (n - 1) * (1 + ∏ i, x i)`. -/
theorem prod_one_add_le_two_pow_mul_one_add_prod {J : Set ℝ}
    (hJ : IsWeierstrassInterval J) {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ)
    (hx : ∀ i, x i ∈ J) :
    ∏ i, (1 + x i) ≤ 2 ^ (n - 1) * (1 + ∏ i, x i) :=
  prod_one_add_le_two_pow_mul_one_add_prod_of_one_le hJ (Nat.one_le_of_lt hn) x hx

end Theorem3

section Remark3

/-- Two-variable algebraic equivalence for the generalized multiplicative Weierstrass inequality:
`(1 + x₁) * (1 + x₂) ≤ 2 ^ (2 - 1) * (1 + x₁ * x₂)` if and only if `x₁ + x₂ - 1 ≤ x₁ * x₂`. -/
theorem prod_one_add_le_two_iff (x₁ x₂ : ℝ) :
    (1 + x₁) * (1 + x₂) ≤ 2 ^ (2 - 1) * (1 + x₁ * x₂) ↔ x₁ + x₂ - 1 ≤ x₁ * x₂ := by
  norm_num
  constructor <;> intro h <;> linarith

/-- Two-variable multiplicative Weierstrass inequality on any Weierstrass interval `J`:
`(1 + x₁) * (1 + x₂) ≤ 2 * (1 + x₁ * x₂)` for `x₁, x₂ ∈ J`. -/
theorem prod_one_add_le_two_of_isWeierstrassInterval {J : Set ℝ}
    (hJ : IsWeierstrassInterval J) {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ J) (hx₂ : x₂ ∈ J) :
    (1 + x₁) * (1 + x₂) ≤ 2 * (1 + x₁ * x₂) := by
  have hx : ∀ i : Fin 2, ![x₁, x₂] i ∈ J := Fin.forall_fin_two.mpr ⟨hx₁, hx₂⟩
  have hineq := prod_one_add_le_two_pow_mul_one_add_prod hJ le_rfl ![x₁, x₂] hx
  rw [Fin.prod_univ_two, Fin.prod_univ_two] at hineq
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hineq
  norm_num at hineq
  exact hineq

/-- Three-variable algebraic equivalence for the generalized multiplicative Weierstrass inequality:
`(1 + x₁) * (1 + x₂) * (1 + x₃) ≤ 2 ^ (3 - 1) * (1 + x₁ * x₂ * x₃)` if and only if
`x₁ * (1 + x₂) + x₂ * (1 + x₃) + x₃ * (1 + x₁) ≤ 3 * (1 + x₁ * x₂ * x₃)`. -/
theorem prod_one_add_le_two_sq_iff (x₁ x₂ x₃ : ℝ) :
    (1 + x₁) * (1 + x₂) * (1 + x₃) ≤ 2 ^ (3 - 1) * (1 + x₁ * x₂ * x₃) ↔
      x₁ * (1 + x₂) + x₂ * (1 + x₃) + x₃ * (1 + x₁) ≤ 3 * (1 + x₁ * x₂ * x₃) := by
  norm_num
  constructor <;> intro h <;> linarith

/-- Three-variable algebraic consequence of the generalized multiplicative Weierstrass inequality:
for `x₁, x₂, x₃ ∈ J` on a Weierstrass interval `J`,
`x₁ * (1 + x₂) + x₂ * (1 + x₃) + x₃ * (1 + x₁) ≤ 3 * (1 + x₁ * x₂ * x₃)`. -/
theorem three_var_weierstrass_log_ineq {J : Set ℝ} (hJ : IsWeierstrassInterval J)
    {x₁ x₂ x₃ : ℝ} (hx₁ : x₁ ∈ J) (hx₂ : x₂ ∈ J) (hx₃ : x₃ ∈ J) :
    x₁ * (1 + x₂) + x₂ * (1 + x₃) + x₃ * (1 + x₁) ≤ 3 * (1 + x₁ * x₂ * x₃) := by
  have hx : ∀ i : Fin 3, ![x₁, x₂, x₃] i ∈ J := by
    intro i
    fin_cases i <;> assumption
  have hineq := prod_one_add_le_two_pow_mul_one_add_prod hJ (by norm_num : 2 ≤ 3) ![x₁, x₂, x₃] hx
  rw [Fin.prod_univ_three, Fin.prod_univ_three] at hineq
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hineq
  have hineq' : (1 + x₁) * (1 + x₂) * (1 + x₃) ≤ 2 ^ (3 - 1) * (1 + x₁ * x₂ * x₃) := by
    linarith [hineq]
  exact (prod_one_add_le_two_sq_iff x₁ x₂ x₃).mp hineq'

end Remark3

end Papers.arxiv_2512_04650
