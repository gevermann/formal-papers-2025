module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Baeza, Pep Mulet, David Zorío,
   "High Order Extrapolation Techniques for WENO Finite-Difference Schemes Applied to NACA
   Airfoil Profiles", arXiv:2501.17590 (v1), https://arxiv.org/abs/2501.17590v1, DOI:
   https://doi.org/10.1007/978-3-319-63082-3_6. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2501_17590.ExtrapolationOperators

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth Extrapolation Accuracy, Global Weight Asymptotics, and Regularity Sharpness

This module formalizes the smooth-regime accuracy, global average weight asymptotics, and
regularity sharpness of the weighted least-squares boundary extrapolation operator from Section
3 and Section 4 of Antonio Baeza, Pep Mulet, and David Zorío,
*High Order Extrapolation Techniques for WENO Finite-Difference Schemes Applied to NACA Airfoil
Profiles* (`arXiv:2501.17590v1`), proved under standard Lean axioms.

On a uniform `(R + 1)`-point stencil `x_j = x₀ + j h` (`0 < h`), we establish:
1. Scale-invariant `ℓ¹` Lebesgue stability and quantitative `(r + 1)`-st order Taylor accuracy of
   the discrete least-squares polynomial `leastSquaresPoly`.
2. Sharpness of `C^{r₀ + 1}` regularity for the smooth global weight expansion via an explicit
   globally `C^2` counterexample `u(x) = x + x^2 \sqrt{|x|}` on `(R, r, r₀) = (8, 4, 2)` whose
   global weight satisfies `1 - ω(h) ≥ c h^3` rather than `O(h^4)`.
3. Sharp repaired smooth weight asymptotics `1 - ω(h) = O(h^{2 c_s})` (`c_s = \max(r₀ - s, 0)`)
   under `C^{\max(r₀ + 1, s + 1)}` regularity near an `s`-th order derivative zero.
4. High-order smooth accuracy `O(h^{\min(r + 1, 2 c_s + s + 1)})` of `weightedExtrapolation`,
   specializing on `(R, r, r₀) = (8, 4, 2)` with `u'(x₀) ≠ 0` to fifth-order spatial boundary
   extrapolation accuracy `O(h^5)`.

## Main declarations

* **Least-squares Lebesgue constant and smooth Taylor accuracy**: `leastSquaresLebesgueConst`,
  `leastSquaresLebesgueConst_nonneg`, `leastSquaresPoly_eq_sum_single`,
  `abs_leastSquaresPoly_eval_le_lebesgueConst`, `exists_leastSquaresPoly_taylor_error_bound`.
* **`C^{r₀}` regularity counterexample on `(R, r, r₀) = (8, 4, 2)`**:
  `erratumSmoothCounterexample`, `deriv_erratumSmoothCounterexample`,
  `deriv_erratumSmoothCounterexample_zero`, `iteratedDeriv_two_erratumSmoothCounterexample`,
  `contDiff_two_erratumSmoothCounterexample`, `smoothnessIndicator_erratumSmoothCounterexample_pos`,
  `smoothnessIndicator_erratumSmoothCounterexample_sub_zero_one`,
  `exists_stencilGlobalWeight_erratumSmoothCounterexample_cubic_lower`,
  `not_exists_stencilGlobalWeight_erratumSmoothCounterexample_quartic_bound`.
* **Repaired smooth global weight asymptotics**: `exists_smooth_stencilGlobalWeight_asymptotics`,
  `exists_smooth_stencilGlobalWeight_asymptotics_of_deriv_ne_zero`.
* **Blended smooth extrapolation accuracy and fifth-order specialization**:
  `weightedExtrapolation_sub_eq`, `exists_weightedExtrapolation_smooth_error_bound`,
  `exists_weightedExtrapolation_fifth_order_bound`.

## Source correspondence

* `BMZ18.tex`, Section 3 (lines 285–311):
  degree-`r` least-squares polynomial accuracy (lines 285–288, where `"r-th order"` refers to
  polynomial degree `r`, i.e., truncation error `O(h^{r+1})` as confirmed by `r = 4` giving fifth
  order in Section 4, lines 316–320), global weight smooth asymptotics `ω = 1 - O(h^{2 c_s})` with
  `c_s = \max\{r_0 - s, 0\}` (lines 296–298, 302), and blended extrapolation `u_*` (line 305).
* `BMZ18.tex`, Section 4 (lines 316–320) and
  Section 5 (lines 349–350): fifth-order spatial accuracy on smooth problems for
  `(R, r, r_0) = (8, 4, 2)`.

## Formalization Notes

* **Insufficient `C^{r_0}` regularity in the smooth global weight asymptotic (`BMZ18.tex`,
  Section 3, lines 296–298, `arXiv:2501.17590v1`)**: Lines 296–298 state that
  `ω = 1 - O(h^{2 c_s})` whenever *"the stencil is `C^{r_0}` with a `s`-th order zero
  derivative."* Cancelling the common leading Taylor polynomial across distinct substencils in
  `I_k - I_j` requires an `(r_0 + 1)`-st order Taylor remainder `O(h^{r_0 + 1})`. On the Section 4
  parameters `(R, r, r_0) = (8, 4, 2)` at `x_0 = 0`, the function
  `u(x) = x + x^2 \sqrt{|x|}` (`erratumSmoothCounterexample`) belongs to `C^2(\mathbb{R})`
  (`contDiff_two_erratumSmoothCounterexample`) with `u'(0) = 1 \neq 0` (`s = 0`, `c_0 = 2`,
  claimed exponent `2 c_0 = 4`), yet `I_1(h) - I_0(h) = (3 + 9\sqrt{3} - 12\sqrt{2}) h^{7/2} +
  O(h^5)` yields `1 - ω(h) ≥ c h^3`, refuting `O(h^4)`
  (`not_exists_stencilGlobalWeight_erratumSmoothCounterexample_quartic_bound`). Strengthening
  regularity to `C^{\max(r_0 + 1, s + 1)}` restores `1 - ω(h) = O(h^{2 c_s})`
  (`exists_smooth_stencilGlobalWeight_asymptotics`).
-/

public section

open scoped ContDiff Polynomial Topology

namespace Papers.arxiv_2501_17590

/-! ### Private Taylor Polynomial and Polynomial Derivative Helpers -/

private noncomputable def taylorPoly (u : ℝ → ℝ) (n : ℕ) (x₀ : ℝ) : ℝ[X] :=
  ∑ m ∈ Finset.range (n + 1),
    Polynomial.C (iteratedDeriv m u x₀ / (m.factorial : ℝ)) *
      (Polynomial.X - Polynomial.C x₀) ^ m

private theorem taylorPoly_eval (u : ℝ → ℝ) (n : ℕ) (x₀ y : ℝ) :
    (taylorPoly u n x₀).eval y =
      ∑ m ∈ Finset.range (n + 1),
        (iteratedDeriv m u x₀ / (m.factorial : ℝ)) * (y - x₀) ^ m := by
  simp [taylorPoly, Polynomial.eval_finsetSum]

private theorem taylorPoly_eval_self (u : ℝ → ℝ) (n : ℕ) (x₀ : ℝ) :
    (taylorPoly u n x₀).eval x₀ = u x₀ := by
  rw [taylorPoly_eval, Finset.sum_eq_single 0]
  · simp
  · intro m _ hm0; simp [zero_pow hm0]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ n)) h0

private theorem C_mul_X_sub_C_pow_mem_degreeLE {n m : ℕ} (hm : m ≤ n) (c x₀ : ℝ) :
    Polynomial.C c * (Polynomial.X - Polynomial.C x₀) ^ m ∈ Polynomial.degreeLE ℝ n := by
  rw [Polynomial.mem_degreeLE]
  have hlin : (Polynomial.X - Polynomial.C x₀).degree ≤ 1 := by
    rw [sub_eq_add_neg, ← Polynomial.C_neg]
    exact (Polynomial.degree_add_le _ _).trans
      (max_le Polynomial.degree_X_le (Polynomial.degree_C_le.trans (by decide)))
  have hpow : ((Polynomial.X - Polynomial.C x₀) ^ m).degree ≤ (m : WithBot ℕ) :=
    (Polynomial.degree_pow_le _ m).trans
      (by simpa only [nsmul_eq_mul, mul_one] using nsmul_le_nsmul_right hlin m)
  refine (Polynomial.degree_mul_le _ _).trans ((add_le_add Polynomial.degree_C_le hpow).trans ?_)
  rw [zero_add]
  exact WithBot.coe_le_coe.mpr hm

private theorem taylorPoly_mem_degreeLE (u : ℝ → ℝ) (n : ℕ) (x₀ : ℝ) :
    taylorPoly u n x₀ ∈ Polynomial.degreeLE ℝ n :=
  Submodule.sum_mem (Polynomial.degreeLE ℝ n) fun _ hm ↦
    C_mul_X_sub_C_pow_mem_degreeLE (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) _ _

private theorem taylorWithinEval_uIcc_eq_taylorPoly_eval {u : ℝ → ℝ} {n : ℕ} {x₀ y : ℝ}
    (hxy : x₀ ≠ y) (hu : ContDiff ℝ (n + 1 : ℕ) u) :
    taylorWithinEval u n (Set.uIcc x₀ y) x₀ y = (taylorPoly u n x₀).eval y := by
  rw [taylor_within_apply, taylorPoly_eval]
  have hu_uniq : UniqueDiffOn ℝ (Set.uIcc x₀ y) := uniqueDiffOn_uIcc hxy
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_le : (m : ℕ∞ω) ≤ ((n + 1 : ℕ) : ℕ∞ω) := by
    exact_mod_cast Nat.le_succ_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
  rw [iteratedDerivWithin_eq_iteratedDeriv hu_uniq (hu.of_le hm_le).contDiffAt Set.left_mem_uIcc,
    smul_eq_mul]
  ring

private theorem exists_taylorPoly_remainder_bound {u : ℝ → ℝ} (n : ℕ)
    (hu : ContDiff ℝ (n + 1 : ℕ) u) {a b x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc a b) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y ∈ Set.Icc a b,
      |u y - (taylorPoly u n x₀).eval y| ≤ K * |y - x₀| ^ (n + 1) := by
  have hcont : Continuous fun z ↦ |iteratedDeriv (n + 1) u z| :=
    (hu.continuous_iteratedDeriv (n + 1) le_rfl).abs
  obtain ⟨zMax, _, hzMax⟩ := isCompact_Icc.exists_isMaxOn ⟨x₀, hx₀⟩ hcont.continuousOn
  let M : ℝ := |iteratedDeriv (n + 1) u zMax|
  have hfact_pos : (0 : ℝ) < ((n + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  refine ⟨M / ((n + 1).factorial : ℝ), div_nonneg (abs_nonneg _) hfact_pos.le, fun y hy ↦ ?_⟩
  by_cases hxy : x₀ = y
  · subst hxy; rw [taylorPoly_eval_self, sub_self, abs_zero]; positivity
  · obtain ⟨x', hx'_mem, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hxy hu.contDiffOn
    rw [taylorWithinEval_uIcc_eq_taylorPoly_eval hxy hu] at hrem
    have hx'_Icc : x' ∈ Set.Icc a b :=
      (Set.uIcc_subset_Icc hx₀ hy) (Set.Ioo_subset_Icc_self hx'_mem)
    rw [hrem, abs_div, abs_mul, abs_pow, abs_of_pos hfact_pos, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hzMax hx'_Icc) (pow_nonneg (abs_nonneg _) _)) hfact_pos.le

private theorem taylorPoly_eval_of_iteratedDeriv_eq_zero {u : ℝ → ℝ} {s : ℕ} {x₀ : ℝ}
    (hzero : ∀ m ∈ Finset.Icc 1 s, iteratedDeriv m u x₀ = 0) (y : ℝ) :
    (taylorPoly u s x₀).eval y = u x₀ := by
  rw [taylorPoly_eval, Finset.sum_eq_single 0]
  · simp
  · intro m hm hm0
    rw [hzero m (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hm0,
      Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)⟩), zero_div, zero_mul]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ s)) h0

private theorem pi_eq_sum_single {N : ℕ} (u : Fin N → ℝ) :
    u = ∑ i : Fin N, u i • Pi.single i (1 : ℝ) := by ext j; simp [Pi.single_apply]

private theorem iterate_derivative_add {ℓ : ℕ} (p q : ℝ[X]) :
    Polynomial.derivative^[ℓ] (p + q) =
      Polynomial.derivative^[ℓ] p + Polynomial.derivative^[ℓ] q := by
  induction ℓ with
  | zero => rfl
  | succ ℓ ih =>
    rw [Function.iterate_succ_apply', ih, Polynomial.derivative_add,
      Function.iterate_succ_apply', Function.iterate_succ_apply']

private theorem uniformStencilNode_mem_enclosing_Icc {R : ℕ} {x₀ θ H h : ℝ}
    (hh : h ∈ Set.Ioo 0 H) (i : Fin (R + 1)) :
    uniformStencilNode R x₀ h i ∈
      Set.Icc (x₀ + min 0 θ * H) (x₀ + max (R : ℝ) θ * H) := by
  rw [uniformStencilNode_def]
  have hH : 0 < H := hh.1.trans hh.2
  have hmin : min 0 θ * H ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (min_le_left 0 θ) hH.le
  have hij_nn : 0 ≤ (i : ℝ) * h := mul_nonneg (Nat.cast_nonneg i) hh.1.le
  have hij_le : (i : ℝ) * h ≤ max (R : ℝ) θ * H :=
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Fin.le_last i)) hh.1.le).trans
      (mul_le_mul_of_nonneg_left hh.2.le (Nat.cast_nonneg R))).trans
      (mul_le_mul_of_nonneg_right (le_max_left (R : ℝ) θ) hH.le)
  exact ⟨by linarith, by linarith⟩

private theorem extrapPoint_mem_enclosing_Icc {R : ℕ} {x₀ θ H h : ℝ} (hh : h ∈ Set.Ioo 0 H) :
    x₀ + θ * h ∈ Set.Icc (x₀ + min 0 θ * H) (x₀ + max (R : ℝ) θ * H) := by
  have hH : 0 < H := hh.1.trans hh.2
  refine ⟨?_, ?_⟩
  · by_cases hθ : 0 ≤ θ
    · linarith [mul_nonpos_of_nonpos_of_nonneg (min_le_left 0 θ) hH.le, mul_nonneg hθ hh.1.le]
    · push Not at hθ; rw [min_eq_right hθ.le]; linarith [mul_lt_mul_of_neg_left hh.2 hθ]
  · by_cases hθ : 0 ≤ θ
    · linarith [(mul_le_mul_of_nonneg_left hh.2.le hθ).trans
        (mul_le_mul_of_nonneg_right (le_max_right (R : ℝ) θ) hH.le)]
    · push Not at hθ
      linarith [mul_neg_of_neg_of_pos hθ hh.1,
        mul_nonneg ((Nat.cast_nonneg R).trans (le_max_left (R : ℝ) θ)) hH.le]

private theorem center_mem_enclosing_Icc (R : ℕ) (x₀ θ : ℝ) {H : ℝ} (hH : 0 < H) :
    x₀ ∈ Set.Icc (x₀ + min 0 θ * H) (x₀ + max (R : ℝ) θ * H) :=
  ⟨by linarith [mul_nonpos_of_nonpos_of_nonneg (min_le_left 0 θ) hH.le],
    by linarith [mul_nonneg ((Nat.cast_nonneg R).trans (le_max_left (R : ℝ) θ)) hH.le]⟩

/-! ### 1. Least-Squares Lebesgue Stability and `(r + 1)`-st Order Smooth Accuracy -/

/-- Reference `ℓ¹` Lebesgue constant for degree-`r` discrete least-squares extrapolation on the
canonical `(R + 1)`-point unit stencil at relative offset `θ`. -/
noncomputable def leastSquaresLebesgueConst (R r : ℕ) (θ : ℝ) : ℝ :=
  ∑ i : Fin (R + 1),
    |(leastSquaresPoly r (uniformStencilNode R 0 1) (Pi.single i 1)).eval θ|

/-- Definitional formula for `leastSquaresLebesgueConst`. -/
theorem leastSquaresLebesgueConst_def (R r : ℕ) (θ : ℝ) :
    leastSquaresLebesgueConst R r θ =
      ∑ i : Fin (R + 1),
        |(leastSquaresPoly r (uniformStencilNode R 0 1) (Pi.single i 1)).eval θ| := by
  unfold leastSquaresLebesgueConst; rfl

/-- Nonnegativity of `leastSquaresLebesgueConst`. -/
theorem leastSquaresLebesgueConst_nonneg (R r : ℕ) (θ : ℝ) :
    0 ≤ leastSquaresLebesgueConst R r θ :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

private theorem leastSquaresPoly_zero {R : ℕ} (r : ℕ) (x : Fin (R + 1) → ℝ) :
    leastSquaresPoly r x 0 = 0 := by
  simpa using leastSquaresPoly_smul r x 0 (0 : Fin (R + 1) → ℝ)

private theorem leastSquaresPoly_finsetSum {R : ℕ} {ι : Type*} (r : ℕ) (x : Fin (R + 1) → ℝ)
    (s : Finset ι) (f : ι → Fin (R + 1) → ℝ) :
    leastSquaresPoly r x (∑ a ∈ s, f a) = ∑ a ∈ s, leastSquaresPoly r x (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [leastSquaresPoly_zero]
  | @insert a s ha ih => rw [Finset.sum_insert ha, leastSquaresPoly_add, ih, Finset.sum_insert ha]

private theorem leastSquaresPoly_sub {R : ℕ} (r : ℕ) (x u v : Fin (R + 1) → ℝ) :
    leastSquaresPoly r x (u - v) = leastSquaresPoly r x u - leastSquaresPoly r x v := by
  rw [sub_eq_add_neg, leastSquaresPoly_add, leastSquaresPoly_neg, sub_eq_add_neg]

/-- Basis expansion of `leastSquaresPoly r x u` along the nodal unit vectors `Pi.single i 1`. -/
theorem leastSquaresPoly_eq_sum_single {R : ℕ} (r : ℕ) (x u : Fin (R + 1) → ℝ) :
    leastSquaresPoly r x u =
      ∑ i : Fin (R + 1), u i • leastSquaresPoly r x (Pi.single i 1) := by
  conv_lhs => rw [pi_eq_sum_single u]
  rw [leastSquaresPoly_finsetSum]
  exact Finset.sum_congr rfl fun i _ ↦ leastSquaresPoly_smul r x (u i) (Pi.single i 1)

/-- Scale- and translation-invariant `ℓ∞`-to-pointwise stability bound for `leastSquaresPoly` on a
uniform stencil (`r ≤ R`, `0 < h`). -/
theorem abs_leastSquaresPoly_eval_le_lebesgueConst {R r : ℕ} (hr : r ≤ R) (x₀ : ℝ) {h : ℝ}
    (hh : 0 < h) (u : Fin (R + 1) → ℝ) (θ : ℝ) {M : ℝ} (hu : ∀ i : Fin (R + 1), |u i| ≤ M) :
    |(leastSquaresPoly r (uniformStencilNode R x₀ h) u).eval (x₀ + θ * h)| ≤
      leastSquaresLebesgueConst R r θ * M := by
  rw [leastSquaresPoly_uniformStencilNode_eval_affine hr x₀ hh u θ,
    leastSquaresPoly_eq_sum_single, Polynomial.eval_finsetSum]
  refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)).trans
    (by rw [← Finset.mul_sum, leastSquaresLebesgueConst_def, mul_comm])
  rw [Polynomial.eval_smul, smul_eq_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (hu i) (abs_nonneg _)

/-- Quantitative `(r + 1)`-st order smooth Taylor accuracy of `leastSquaresPoly` on uniform
stencils (`r ≤ R`, `0 < h < H`) for `C^{r + 1}` functions `u : ℝ → ℝ`. -/
theorem exists_leastSquaresPoly_taylor_error_bound {R r : ℕ} (hr : r ≤ R) (θ x₀ : ℝ) {H : ℝ}
    (hH : 0 < H) {u : ℝ → ℝ} (hu : ContDiff ℝ (r + 1) u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Set.Ioo 0 H,
      |(leastSquaresPoly r (uniformStencilNode R x₀ h)
          (fun i ↦ u (uniformStencilNode R x₀ h i))).eval (x₀ + θ * h) -
        u (x₀ + θ * h)| ≤ C * h ^ (r + 1) := by
  have hu' : ContDiff ℝ (r + 1 : ℕ) u := by simpa using hu
  obtain ⟨K, hK_nn, hK_bound⟩ :=
    exists_taylorPoly_remainder_bound r hu' (center_mem_enclosing_Icc R x₀ θ hH)
  let Λ := leastSquaresLebesgueConst R r θ
  have hΛ_nn : 0 ≤ Λ := leastSquaresLebesgueConst_nonneg R r θ
  let C : ℝ := Λ * (K * (R : ℝ) ^ (r + 1)) + K * |θ| ^ (r + 1)
  refine ⟨C, by positivity, fun h hh ↦ ?_⟩
  let x_h := uniformStencilNode R x₀ h
  let u_h : Fin (R + 1) → ℝ := fun i ↦ u (x_h i)
  let T := taylorPoly u r x₀
  let t_h : Fin (R + 1) → ℝ := fun i ↦ T.eval (x_h i)
  have hT_ls : leastSquaresPoly r x_h t_h = T :=
    leastSquaresPoly_poly_reproduction hr (injective_uniformStencilNode R x₀ hh.1)
      (taylorPoly_mem_degreeLE u r x₀)
  have hdecomp :
      (leastSquaresPoly r x_h u_h).eval (x₀ + θ * h) - u (x₀ + θ * h) =
        (leastSquaresPoly r x_h (u_h - t_h)).eval (x₀ + θ * h) +
          (T.eval (x₀ + θ * h) - u (x₀ + θ * h)) := by
    rw [leastSquaresPoly_sub, hT_ls, Polynomial.eval_sub]; ring
  have hnodal : ∀ i : Fin (R + 1), |(u_h - t_h) i| ≤ (K * (R : ℝ) ^ (r + 1)) * h ^ (r + 1) := by
    intro i
    have hrem := hK_bound (x_h i) (uniformStencilNode_mem_enclosing_Icc hh i)
    have hdist : |x_h i - x₀| ≤ (R : ℝ) * h := by
      dsimp only [x_h]
      rw [uniformStencilNode_def, add_sub_cancel_left,
        abs_of_nonneg (mul_nonneg (Nat.cast_nonneg i) hh.1.le)]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Fin.le_last i)) hh.1.le
    exact hrem.trans
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hdist _) hK_nn).trans_eq
        (by ring))
  have hls_err := abs_leastSquaresPoly_eval_le_lebesgueConst hr x₀ hh.1 (u_h - t_h) θ hnodal
  have hpt_err : |T.eval (x₀ + θ * h) - u (x₀ + θ * h)| ≤ (K * |θ| ^ (r + 1)) * h ^ (r + 1) := by
    rw [abs_sub_comm]
    have hrem := hK_bound (x₀ + θ * h) (extrapPoint_mem_enclosing_Icc (R := R) hh)
    rwa [add_sub_cancel_left, abs_mul, abs_of_pos hh.1, mul_pow, ← mul_assoc] at hrem
  rw [hdecomp]
  exact (abs_add_le _ _).trans ((add_le_add hls_err hpt_err).trans_eq (by dsimp only [C]; ring))

/-! ### 2. `C^{r₀}` Regularity Counterexample at `(R, r, r₀) = (8, 4, 2)` -/

/-- Explicit globally `C^2` counterexample `x + x^2 \sqrt{|x|}` demonstrating that `C^{r₀}`
regularity at `r₀ = 2` does not yield `1 - ω(h) = O(h^4)`. -/
noncomputable def erratumSmoothCounterexample (x : ℝ) : ℝ :=
  x + x ^ 2 * Real.sqrt |x|

/-- Definitional formula for `erratumSmoothCounterexample`. -/
theorem erratumSmoothCounterexample_def (x : ℝ) :
    erratumSmoothCounterexample x = x + x ^ 2 * Real.sqrt |x| := by
  unfold erratumSmoothCounterexample; rfl

/-- Evaluating `erratumSmoothCounterexample` at `0` gives `0`. -/
@[simp, grind =]
theorem erratumSmoothCounterexample_zero : erratumSmoothCounterexample 0 = 0 := by
  simp [erratumSmoothCounterexample]

private theorem hasDerivAt_mul_zero_of_continuous {φ : ℝ → ℝ} (hφ : Continuous φ) (hφ0 : φ 0 = 0) :
    HasDerivAt (fun t ↦ t * φ t) 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hcongr :
      (fun t : ℝ ↦ t⁻¹ • ((0 + t) * φ (0 + t) - 0 * φ 0)) =ᶠ[𝓝[≠] (0 : ℝ)] φ := by
    refine Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ ?_
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ht
    simp [smul_eq_mul, inv_mul_cancel_left₀ ht]
  refine (Filter.tendsto_congr' hcongr.symm).mp ?_
  simpa [hφ0] using (hφ.continuousAt (x := 0)).mono_left nhdsWithin_le_nhds

private noncomputable def fracTerm (x : ℝ) : ℝ := x ^ 2 * Real.sqrt |x|
private noncomputable def fracDeriv1 (x : ℝ) : ℝ := (5 / 2 : ℝ) * x * Real.sqrt |x|
private noncomputable def fracDeriv2 (x : ℝ) : ℝ := (15 / 4 : ℝ) * Real.sqrt |x|

private theorem hasDerivAt_fracTerm_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt fracTerm (fracDeriv1 x) x := by
  have heq : (fun y : ℝ ↦ y ^ 2 * Real.sqrt y) =ᶠ[𝓝 x] fracTerm := by
    filter_upwards [lt_mem_nhds hx] with y hy; simp [fracTerm, abs_of_pos hy]
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq.symm
  have hd_pow : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  refine (hd_pow.mul (Real.hasDerivAt_sqrt hx.ne')).congr_deriv ?_
  have hsqrt_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have hsq : x ^ 2 = x * (Real.sqrt x) ^ 2 := by rw [Real.sq_sqrt hx.le]; ring
  dsimp only [fracDeriv1]; rw [abs_of_pos hx, hsq]; field_simp [hsqrt_ne]; ring

private theorem hasDerivAt_fracTerm (x : ℝ) : HasDerivAt fracTerm (fracDeriv1 x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hcomp := (hasDerivAt_fracTerm_pos (neg_pos.mpr hx)).comp x (hasDerivAt_neg x)
    have heven : fracTerm ∘ Neg.neg = fracTerm := by ext y; simp [fracTerm]
    rw [heven] at hcomp; exact hcomp.congr_deriv (by simp only [fracDeriv1, abs_neg]; ring)
  · have hfun : fracTerm = fun t ↦ t * (t * Real.sqrt |t|) := by ext t; simp [fracTerm]; ring
    rw [hfun]
    simpa [fracDeriv1] using hasDerivAt_mul_zero_of_continuous
      (continuous_id.mul (Real.continuous_sqrt.comp continuous_abs)) (by simp)
  · exact hasDerivAt_fracTerm_pos hx

private theorem hasDerivAt_fracDeriv1_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt fracDeriv1 (fracDeriv2 x) x := by
  have heq : (fun y : ℝ ↦ (5 / 2 : ℝ) * y * Real.sqrt y) =ᶠ[𝓝 x] fracDeriv1 := by
    filter_upwards [lt_mem_nhds hx] with y hy; simp [fracDeriv1, abs_of_pos hy]
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq.symm
  have hd_lin : HasDerivAt (fun y : ℝ ↦ (5 / 2 : ℝ) * y) (5 / 2 : ℝ) x := by
    simpa using (hasDerivAt_id x).const_mul (5 / 2 : ℝ)
  refine (hd_lin.mul (Real.hasDerivAt_sqrt hx.ne')).congr_deriv ?_
  have hsqrt_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have hdiv : (5 / 2 : ℝ) * x * (1 / (2 * Real.sqrt x)) = (5 / 4 : ℝ) * Real.sqrt x := by
    field_simp [hsqrt_ne]; nlinarith [Real.sq_sqrt hx.le]
  dsimp only [fracDeriv2]; rw [abs_of_pos hx, hdiv]; ring

private theorem hasDerivAt_fracDeriv1 (x : ℝ) : HasDerivAt fracDeriv1 (fracDeriv2 x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hcomp := ((hasDerivAt_fracDeriv1_pos (neg_pos.mpr hx)).comp x (hasDerivAt_neg x)).neg
    have hodd : -(fracDeriv1 ∘ Neg.neg) = fracDeriv1 := by
      ext y; simp only [Pi.neg_apply, Function.comp_apply, fracDeriv1, abs_neg]; ring
    rw [hodd] at hcomp; exact hcomp.congr_deriv (by simp only [fracDeriv2, abs_neg]; ring)
  · have hfun : fracDeriv1 = fun t ↦ t * ((5 / 2 : ℝ) * Real.sqrt |t|) := by
      ext t; simp only [fracDeriv1]; ring
    rw [hfun]
    simpa [fracDeriv2] using hasDerivAt_mul_zero_of_continuous
      (continuous_const.mul (Real.continuous_sqrt.comp continuous_abs)) (by simp)
  · exact hasDerivAt_fracDeriv1_pos hx

/-- Exact first derivative of `erratumSmoothCounterexample` on all of `ℝ`. -/
theorem deriv_erratumSmoothCounterexample (x : ℝ) :
    deriv erratumSmoothCounterexample x = 1 + (5 / 2 : ℝ) * x * Real.sqrt |x| :=
  ((hasDerivAt_id x).add (hasDerivAt_fracTerm x)).deriv

/-- At `x = 0`, `erratumSmoothCounterexample` has nonvanishing first derivative `1` (`s = 0`). -/
@[simp, grind =]
theorem deriv_erratumSmoothCounterexample_zero : deriv erratumSmoothCounterexample 0 = 1 := by
  rw [deriv_erratumSmoothCounterexample]; simp

/-- Nonvanishing first derivative `deriv erratumSmoothCounterexample 0 ≠ 0`. -/
theorem deriv_erratumSmoothCounterexample_zero_ne_zero :
    deriv erratumSmoothCounterexample 0 ≠ 0 := by
  rw [deriv_erratumSmoothCounterexample_zero]; exact one_ne_zero

private theorem hasDerivAt_one_add_fracDeriv1 (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ 1 + fracDeriv1 y) (fracDeriv2 x) x := by
  simpa using (hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_fracDeriv1 x)

/-- Exact second iterated derivative `(15 / 4) * \sqrt{|x|}` of `erratumSmoothCounterexample`. -/
theorem iteratedDeriv_two_erratumSmoothCounterexample (x : ℝ) :
    iteratedDeriv 2 erratumSmoothCounterexample x = (15 / 4 : ℝ) * Real.sqrt |x| := by
  have hd1 : deriv erratumSmoothCounterexample = fun y ↦ 1 + fracDeriv1 y :=
    funext deriv_erratumSmoothCounterexample
  rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one, hd1]
  exact (hasDerivAt_one_add_fracDeriv1 x).deriv

/-- Global `C^2` regularity of `erratumSmoothCounterexample` on `ℝ`. -/
theorem contDiff_two_erratumSmoothCounterexample :
    ContDiff ℝ 2 erratumSmoothCounterexample := by
  have hd1 : deriv erratumSmoothCounterexample = fun y ↦ 1 + fracDeriv1 y :=
    funext deriv_erratumSmoothCounterexample
  have hc1 : ContDiff ℝ 1 (deriv erratumSmoothCounterexample) := by
    rw [hd1, contDiff_one_iff_deriv]
    refine ⟨fun x ↦ (hasDerivAt_one_add_fracDeriv1 x).differentiableAt, ?_⟩
    rw [funext fun x ↦ (hasDerivAt_one_add_fracDeriv1 x).deriv]
    exact continuous_const.mul (Real.continuous_sqrt.comp continuous_abs)
  rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 from rfl, contDiff_succ_iff_deriv]
  exact ⟨fun x ↦ ((hasDerivAt_id x).add (hasDerivAt_fracTerm x)).differentiableAt,
    fun hω ↦ absurd hω (by decide), hc1⟩

/-- `erratumSmoothCounterexample` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_Ici_erratumSmoothCounterexample :
    StrictMonoOn erratumSmoothCounterexample (Set.Ici 0) := by
  intro x hx y hy hxy
  rw [Set.mem_Ici] at hx hy
  rw [erratumSmoothCounterexample_def, erratumSmoothCounterexample_def,
    abs_of_nonneg hx, abs_of_nonneg hy]
  linarith [mul_le_mul (pow_le_pow_left₀ hx hxy.le 2) (Real.sqrt_le_sqrt hxy.le)
    (Real.sqrt_nonneg x) (sq_nonneg y)]

/-- Strict positivity of every substencil smoothness indicator `I_k` (`k : Fin 7`) for
`erratumSmoothCounterexample` on `(R, r, r₀) = (8, 4, 2)` at `x₀ = 0` (`0 < h`). -/
theorem smoothnessIndicator_erratumSmoothCounterexample_pos {h : ℝ} (hh : 0 < h) (k : Fin 7) :
    0 < smoothnessIndicator 8 4 2 (by decide) 0 h
      (fun j ↦ erratumSmoothCounterexample (uniformStencilNode 8 0 h j)) k := by
  let hr₀ : 2 ≤ 8 := by decide
  let u_h : Fin 9 → ℝ := fun j ↦ erratumSmoothCounterexample (uniformStencilNode 8 0 h j)
  refine lt_of_le_of_ne (smoothnessIndicator_nonneg 8 4 2 hr₀ 0 hh.le u_h k) fun hzero ↦ ?_
  have hj := (smoothnessIndicator_eq_zero_iff 8 4 2 hr₀ 0 hh (by decide) (by decide) u_h k).mp
    hzero.symm 1
  have h0_nn : 0 ≤ uniformStencilNode 8 0 h (substencilIndex hr₀ k 0) := by
    rw [uniformStencilNode_def]; positivity
  have h1_nn : 0 ≤ uniformStencilNode 8 0 h (substencilIndex hr₀ k 1) := by
    rw [uniformStencilNode_def]; positivity
  have hlt_idx : substencilIndex hr₀ k 0 < substencilIndex hr₀ k 1 := by
    simp [Fin.lt_def, val_substencilIndex]
  exact (strictMonoOn_Ici_erratumSmoothCounterexample h0_nn h1_nn
    (strictMono_uniformStencilNode 8 0 hh hlt_idx)).ne hj.symm

private noncomputable def counterexampleFracVec : Fin 9 → ℝ :=
  fun j ↦ (j : ℝ) ^ 2 * Real.sqrt (j : ℝ)

private theorem erratum_nodal_decomp {h : ℝ} (hh : 0 < h) :
    (fun j : Fin 9 ↦ erratumSmoothCounterexample (uniformStencilNode 8 0 h j)) =
      h • uniformStencilNode 8 0 1 + (h ^ 2 * Real.sqrt h) • counterexampleFracVec := by
  ext j
  have hj_nn : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
  have hjh_nn : 0 ≤ (j : ℝ) * h := mul_nonneg hj_nn hh.le
  simp only [erratumSmoothCounterexample_def, uniformStencilNode_def, zero_add, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, counterexampleFracVec, abs_of_nonneg hjh_nn, Real.sqrt_mul hj_nn]
  ring

private theorem integral_polynomial_derivative (q : ℝ[X]) (a b : ℝ) :
    ∫ x in a..b, q.derivative.eval x = q.eval b - q.eval a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ q.hasDerivAt x)
    (q.derivative.continuous.intervalIntegrable a b)

private noncomputable def counterexampleQuadCoeff (k : Fin 7) : ℝ :=
  let q := substencilPoly 8 2 (by decide) 0 1 counterexampleFracVec k
  (1 / 4 : ℝ) * ((∫ x in (0 : ℝ)..4, (q.derivative.eval x) ^ 2) +
    (∫ x in (0 : ℝ)..4, ((Polynomial.derivative^[2] q).eval x) ^ 2))

private theorem smoothnessIndicator_erratum_formula {h : ℝ} (hh : 0 < h) (k : Fin 7) :
    let q := substencilPoly 8 2 (by decide) 0 1 counterexampleFracVec k
    smoothnessIndicator 8 4 2 (by decide) 0 h
        (fun j ↦ erratumSmoothCounterexample (uniformStencilNode 8 0 h j)) k =
      h ^ 2 + ((1 / 2 : ℝ) * (q.eval 4 - q.eval 0)) * (h ^ 3 * Real.sqrt h) +
        counterexampleQuadCoeff k * h ^ 5 := by
  intro q
  rw [smoothnessIndicator_eq_zero_one 8 4 2 (by decide) 0 hh, erratum_nodal_decomp hh,
    smoothnessIndicator_eq_sum_derivative]
  have hX_mem : (Polynomial.X : ℝ[X]) ∈ Polynomial.degreeLE ℝ 2 :=
    Polynomial.mem_degreeLE.mpr (Polynomial.degree_X_le.trans (by decide))
  have hp_lin : substencilPoly 8 2 (by decide) 0 1 (uniformStencilNode 8 0 1) k = Polynomial.X := by
    simpa only [Polynomial.eval_X] using
      substencilPoly_poly_reproduction 8 2 (by decide) 0 zero_lt_one hX_mem k
  have hp_eq :
      substencilPoly 8 2 (by decide) 0 1
          (h • uniformStencilNode 8 0 1 + (h ^ 2 * Real.sqrt h) • counterexampleFracVec) k =
        h • Polynomial.X + (h ^ 2 * Real.sqrt h) • q := by
    rw [substencilPoly_add, substencilPoly_smul, substencilPoly_smul, hp_lin]
  rw [hp_eq, show Finset.Icc (1 : ℕ) 2 = {1, 2} from rfl, Finset.sum_pair (by decide)]
  simp only [zero_add, Nat.cast_ofNat, mul_one, one_pow, one_mul, Function.iterate_one]
  have hsq5 : (h ^ 2 * Real.sqrt h) ^ 2 = h ^ 5 :=
    (by ring : (h ^ 2 * Real.sqrt h) ^ 2 = h ^ 4 * (Real.sqrt h) ^ 2).trans
      (by rw [Real.sq_sqrt hh.le]; ring)
  have hd1 : ∀ x : ℝ,
      ((Polynomial.derivative (h • Polynomial.X + (h ^ 2 * Real.sqrt h) • q)).eval x) ^ 2 =
        h ^ 2 + (2 * (h ^ 3 * Real.sqrt h)) * q.derivative.eval x +
          h ^ 5 * (q.derivative.eval x) ^ 2 := fun x ↦ by
    rw [Polynomial.derivative_add, Polynomial.derivative_smul, Polynomial.derivative_smul,
      Polynomial.derivative_X, Polynomial.eval_add, Polynomial.eval_smul, Polynomial.eval_smul,
      Polynomial.eval_one, smul_eq_mul, smul_eq_mul, mul_one]
    exact (by ring : (h + h ^ 2 * Real.sqrt h * q.derivative.eval x) ^ 2 =
      h ^ 2 + (2 * (h ^ 3 * Real.sqrt h)) * q.derivative.eval x +
        (h ^ 2 * Real.sqrt h) ^ 2 * (q.derivative.eval x) ^ 2).trans (by rw [hsq5])
  have hd2 : ∀ x : ℝ,
      ((Polynomial.derivative^[2] (h • Polynomial.X + (h ^ 2 * Real.sqrt h) • q)).eval x) ^ 2 =
        h ^ 5 * ((Polynomial.derivative^[2] q).eval x) ^ 2 := fun x ↦ by
    rw [iterate_derivative_add, Polynomial.iterate_derivative_smul,
      Polynomial.iterate_derivative_smul, Polynomial.iterate_derivative_X (by decide), smul_zero,
      zero_add, Polynomial.eval_smul, smul_eq_mul, mul_pow, hsq5]
  simp_rw [hd1, hd2]
  have hi_a : IntervalIntegrable (fun _ : ℝ ↦ h ^ 2) MeasureTheory.volume 0 4 :=
    continuous_const.intervalIntegrable 0 4
  have hi_b : IntervalIntegrable (fun x : ℝ ↦ (2 * (h ^ 3 * Real.sqrt h)) * q.derivative.eval x)
      MeasureTheory.volume 0 4 :=
    (continuous_const.mul q.derivative.continuous).intervalIntegrable 0 4
  have hi_c : IntervalIntegrable (fun x : ℝ ↦ h ^ 5 * (q.derivative.eval x) ^ 2)
      MeasureTheory.volume 0 4 :=
    (continuous_const.mul (q.derivative.continuous.pow 2)).intervalIntegrable 0 4
  rw [intervalIntegral.integral_add (hi_a.add hi_b) hi_c, intervalIntegral.integral_add hi_a hi_b,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_polynomial_derivative,
    intervalIntegral.integral_const_mul, smul_eq_mul]
  dsimp only [counterexampleQuadCoeff, q]; ring

private theorem substencilPoly_counterexampleFracVec_zero :
    substencilPoly 8 2 (by decide) 0 1 counterexampleFracVec 0 =
      Polynomial.C (2 * Real.sqrt 2 - 1) * Polynomial.X ^ 2 +
        Polynomial.C (2 - 2 * Real.sqrt 2) * Polynomial.X := by
  symm
  refine substencilPoly_eq_of_eval 8 2 (by decide) 0 zero_lt_one counterexampleFracVec 0 ?_ ?_
  · refine Submodule.add_mem _ (Polynomial.mem_degreeLE.mpr (Polynomial.degree_C_mul_X_pow_le 2 _))
      ?_
    simpa only [pow_one] using
      Polynomial.mem_degreeLE.mpr ((Polynomial.degree_C_mul_X_pow_le 1 _).trans (by decide))
  · intro j; fin_cases j <;> simp [substencilNode_apply, val_substencilIndex, counterexampleFracVec]
      <;> ring

private theorem substencilPoly_counterexampleFracVec_one :
    substencilPoly 8 2 (by decide) 0 1 counterexampleFracVec 1 =
      Polynomial.C ((1 - 8 * Real.sqrt 2 + 9 * Real.sqrt 3) / 2) * Polynomial.X ^ 2 +
        Polynomial.C (-(5 - 32 * Real.sqrt 2 + 27 * Real.sqrt 3) / 2) * Polynomial.X +
        Polynomial.C (3 - 12 * Real.sqrt 2 + 9 * Real.sqrt 3) := by
  symm
  refine substencilPoly_eq_of_eval 8 2 (by decide) 0 zero_lt_one counterexampleFracVec 1 ?_ ?_
  · refine Submodule.add_mem _ (Submodule.add_mem _
      (Polynomial.mem_degreeLE.mpr (Polynomial.degree_C_mul_X_pow_le 2 _)) ?_)
      (Polynomial.mem_degreeLE.mpr (Polynomial.degree_C_le.trans (by decide)))
    simpa only [pow_one] using
      Polynomial.mem_degreeLE.mpr ((Polynomial.degree_C_mul_X_pow_le 1 _).trans (by decide))
  · intro j; fin_cases j <;> simp [substencilNode_apply, val_substencilIndex, counterexampleFracVec]
      <;> ring

/-- Exact `h ^ (7 / 2)` (`h ^ 3 * \sqrt{h}`) leading difference between substencil smoothness
indicators `I_1(h)` and `I_0(h)` for `erratumSmoothCounterexample` on `(R, r, r₀) = (8, 4, 2)`. -/
theorem smoothnessIndicator_erratumSmoothCounterexample_sub_zero_one :
    ∃ B : ℝ, ∀ {h : ℝ}, 0 < h →
      smoothnessIndicator 8 4 2 (by decide) 0 h
          (fun j ↦ erratumSmoothCounterexample (uniformStencilNode 8 0 h j)) 1 -
        smoothnessIndicator 8 4 2 (by decide) 0 h
          (fun j ↦ erratumSmoothCounterexample (uniformStencilNode 8 0 h j)) 0 =
        (3 + 9 * Real.sqrt 3 - 12 * Real.sqrt 2) * (h ^ 3 * Real.sqrt h) + B * h ^ 5 := by
  refine ⟨counterexampleQuadCoeff 1 - counterexampleQuadCoeff 0, fun {h} hh ↦ ?_⟩
  have h0 := smoothnessIndicator_erratum_formula hh 0
  have h1 := smoothnessIndicator_erratum_formula hh 1
  dsimp only at h0 h1
  rw [h1, h0, substencilPoly_counterexampleFracVec_zero, substencilPoly_counterexampleFracVec_one]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_X]
  ring

private theorem one_lt_erratum_leading_diff :
    (1 : ℝ) < 3 + 9 * Real.sqrt 3 - 12 * Real.sqrt 2 := by
  have hsqrt3 : (17 / 10 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by positivity)]; norm_num
  have hsqrt2 : Real.sqrt 2 < (71 / 50 : ℝ) := by rw [Real.sqrt_lt' (by positivity)]; norm_num
  linarith

private noncomputable def counterexampleLinCoeff (k : Fin 7) : ℝ :=
  (1 / 2 : ℝ) *
    ((substencilPoly 8 2 (by decide) 0 1 counterexampleFracVec k).eval 4 -
      (substencilPoly 8 2 (by decide) 0 1 counterexampleFracVec k).eval 0)

private theorem exists_counterexample_coeff_bound (B : ℝ) :
    ∃ M : ℝ, 0 < M ∧ |B| ≤ M ∧
      ∀ k : Fin 7, |counterexampleLinCoeff k| + |counterexampleQuadCoeff k| ≤ M := by
  let S : ℝ := ∑ k : Fin 7, (|counterexampleLinCoeff k| + |counterexampleQuadCoeff k|)
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ by positivity
  refine ⟨1 + |B| + S, by linarith [abs_nonneg B], by linarith, fun k ↦ ?_⟩
  have hk : |counterexampleLinCoeff k| + |counterexampleQuadCoeff k| ≤ S :=
    Finset.single_le_sum
      (f := fun m : Fin 7 ↦ |counterexampleLinCoeff m| + |counterexampleQuadCoeff m|)
      (fun _ _ ↦ by positivity) (Finset.mem_univ k)
  linarith [abs_nonneg B]

private theorem cubic_lower_of_indicator_bounds {I : Fin 7 → ℝ} {h : ℝ} (hh0 : 0 < h)
    (hI_pos : ∀ k : Fin 7, 0 < I k)
    (hI_bounds : ∀ k : Fin 7, (1 / 2 : ℝ) * h ^ 2 ≤ I k ∧ I k ≤ 2 * h ^ 2)
    (hdiff_lower : (1 / 2 : ℝ) * (h ^ 3 * Real.sqrt h) ≤ I 1 - I 0) :
    1 / 6272 ≤ (1 - globalAverageWeight I) / h ^ 3 := by
  have hsq_diff : (1 / 4 : ℝ) * h ^ 7 ≤ (I 1 - I 0) ^ 2 := by
    have hsq_lhs : ((1 / 2 : ℝ) * (h ^ 3 * Real.sqrt h)) ^ 2 = (1 / 4 : ℝ) * h ^ 7 :=
      (by ring : ((1 / 2 : ℝ) * (h ^ 3 * Real.sqrt h)) ^ 2 =
        (1 / 4 : ℝ) * h ^ 6 * (Real.sqrt h) ^ 2).trans (by rw [Real.sq_sqrt hh0.le]; ring)
    rw [← hsq_lhs]; exact pow_le_pow_left₀ (by positivity) hdiff_lower 2
  let S : ℝ := (1 / 2 : ℝ) * ∑ j : Fin 7, ∑ k : Fin 7, (I k - I j) ^ 2 / (I j * I k)
  have hS_lower : (1 / 32 : ℝ) * h ^ 3 ≤ S := by
    have hterm_le : (I 1 - I 0) ^ 2 / (I 0 * I 1) ≤
        ∑ j : Fin 7, ∑ k : Fin 7, (I k - I j) ^ 2 / (I j * I k) :=
      (Finset.single_le_sum (f := fun k : Fin 7 ↦ (I k - I 0) ^ 2 / (I 0 * I k))
        (fun k _ ↦ div_nonneg (sq_nonneg _) (mul_nonneg (hI_pos 0).le (hI_pos k).le))
        (Finset.mem_univ (1 : Fin 7))).trans
        (Finset.single_le_sum (f := fun j : Fin 7 ↦ ∑ k : Fin 7, (I k - I j) ^ 2 / (I j * I k))
          (fun j _ ↦ Finset.sum_nonneg fun k _ ↦
            div_nonneg (sq_nonneg _) (mul_nonneg (hI_pos j).le (hI_pos k).le))
          (Finset.mem_univ (0 : Fin 7)))
    have hprod_upper : I 0 * I 1 ≤ 4 * h ^ 4 :=
      (mul_le_mul (hI_bounds 0).2 (hI_bounds 1).2 (hI_pos 1).le (by positivity)).trans_eq (by ring)
    have hquot : (1 / 16 : ℝ) * h ^ 3 ≤ (I 1 - I 0) ^ 2 / (I 0 * I 1) :=
      ((by field_simp [hh0.ne']; ring :
        (1 / 16 : ℝ) * h ^ 3 = ((1 / 4 : ℝ) * h ^ 7) / (4 * h ^ 4)).trans_le
        (div_le_div_of_nonneg_right hsq_diff (by positivity))).trans
        (div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos (hI_pos 0) (hI_pos 1)) hprod_upper)
    dsimp only [S]; linarith
  let D : ℝ := (∑ k : Fin 7, I k) * (∑ k : Fin 7, (I k)⁻¹)
  have hD_pos : 0 < D :=
    mul_pos (Finset.sum_pos (fun k _ ↦ hI_pos k) Finset.univ_nonempty)
      (Finset.sum_pos (fun k _ ↦ inv_pos.mpr (hI_pos k)) Finset.univ_nonempty)
  have hD_upper : D ≤ 196 := by
    have hsum1 : ∑ k : Fin 7, I k ≤ 14 * h ^ 2 :=
      (Finset.sum_le_sum fun k _ ↦ (hI_bounds k).2).trans_eq (by simp; ring)
    have hsum2 : ∑ k : Fin 7, (I k)⁻¹ ≤ 14 * (h ^ 2)⁻¹ :=
      (Finset.sum_le_sum fun k _ ↦ inv_anti₀ (by positivity) (hI_bounds k).1).trans_eq
        (by simp; ring)
    exact (mul_le_mul hsum1 hsum2 (Finset.sum_nonneg fun k _ ↦ inv_nonneg.mpr (hI_pos k).le)
      (by positivity)).trans_eq (by field_simp [hh0.ne']; ring)
  have hD_eq : D = (7 : ℝ) ^ 2 + S := globalAverageWeight_denom_eq_sq_add_dispersion hI_pos
  have h1_sub : 1 - globalAverageWeight I = S / D := by
    rw [globalAverageWeight_def]
    change 1 - (7 : ℝ) ^ 2 / D = S / D
    rw [one_sub_div hD_pos.ne', hD_eq]; ring
  have hS_nn : 0 ≤ S := by linarith [show 0 ≤ (1 / 32 : ℝ) * h ^ 3 by positivity]
  refine (le_div_iff₀ (pow_pos hh0 3)).mpr ?_
  rw [h1_sub]
  exact (by ring : (1 / 6272 : ℝ) * h ^ 3 = ((1 / 32 : ℝ) * h ^ 3) / 196).trans_le
    ((div_le_div_of_nonneg_right hS_lower (by positivity)).trans
      (div_le_div_of_nonneg_left hS_nn hD_pos hD_upper))

/-- Cubic lower bound `c ≤ (1 - ω(h)) / h^3` (`c > 0`) for small `h > 0` on
`erratumSmoothCounterexample` at `(R, r, r₀) = (8, 4, 2)`. -/
theorem exists_stencilGlobalWeight_erratumSmoothCounterexample_cubic_lower :
    ∃ c > 0, ∃ δ > 0, ∀ h ∈ Set.Ioo 0 δ,
      c ≤ (1 - stencilGlobalWeight 8 4 2 (by decide) 0 h
        (fun j ↦ erratumSmoothCounterexample (uniformStencilNode 8 0 h j))) / h ^ 3 := by
  obtain ⟨B, hB_diff⟩ := smoothnessIndicator_erratumSmoothCounterexample_sub_zero_one
  obtain ⟨M_coeff, hM_pos, hB_le, hk_le⟩ := exists_counterexample_coeff_bound B
  let δ : ℝ := min 1 (1 / (2 * M_coeff))
  refine ⟨1 / 6272, by positivity, δ, lt_min zero_lt_one (by positivity), fun h hh ↦ ?_⟩
  have hh0 : 0 < h := hh.1
  have hh1 : h < 1 := hh.2.trans_le (min_le_left _ _)
  have hmulM : h * M_coeff < 1 / 2 := by
    have hlt := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * M_coeff)).mp
      (hh.2.trans_le (min_le_right _ _))
    linarith
  have hsqrt_le_one : Real.sqrt h ≤ 1 := by simpa using Real.sqrt_le_sqrt hh1.le
  rw [stencilGlobalWeight_def]
  refine cubic_lower_of_indicator_bounds hh0
    (fun k ↦ smoothnessIndicator_erratumSmoothCounterexample_pos hh0 k) (fun k ↦ ?_) ?_
  · have hform := smoothnessIndicator_erratum_formula hh0 k
    dsimp only at hform
    have hpow_sqrt : h * Real.sqrt h ≤ h := mul_le_of_le_one_right hh0.le hsqrt_le_one
    have hpow3 : h ^ 3 ≤ h := by
      simpa only [mul_one, ← pow_succ'] using
        mul_le_mul_of_nonneg_left (pow_le_one₀ hh0.le hh1.le (n := 2)) hh0.le
    have herr :
        |counterexampleLinCoeff k * (h ^ 3 * Real.sqrt h) + counterexampleQuadCoeff k * h ^ 5| ≤
          (1 / 2 : ℝ) * h ^ 2 := calc
      |counterexampleLinCoeff k * (h ^ 3 * Real.sqrt h) + counterexampleQuadCoeff k * h ^ 5|
          ≤ |counterexampleLinCoeff k| * (h ^ 3 * Real.sqrt h) +
              |counterexampleQuadCoeff k| * h ^ 5 := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul (counterexampleLinCoeff k), abs_mul (counterexampleQuadCoeff k),
              abs_of_pos (a := h ^ 3 * Real.sqrt h) (by positivity),
              abs_of_pos (a := h ^ 5) (by positivity)]
      _ = h ^ 2 * (|counterexampleLinCoeff k| * (h * Real.sqrt h) +
            |counterexampleQuadCoeff k| * h ^ 3) := by ring
      _ ≤ h ^ 2 * (h * (|counterexampleLinCoeff k| + |counterexampleQuadCoeff k|)) := by
            have h1 := mul_le_mul_of_nonneg_left hpow_sqrt (abs_nonneg (counterexampleLinCoeff k))
            have h2 := mul_le_mul_of_nonneg_left hpow3 (abs_nonneg (counterexampleQuadCoeff k))
            exact (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (sq_nonneg h)).trans_eq (by ring)
      _ ≤ h ^ 2 * (h * M_coeff) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hk_le k) hh0.le) (sq_nonneg h)
      _ ≤ (1 / 2 : ℝ) * h ^ 2 :=
            (mul_le_mul_of_nonneg_left hmulM.le (sq_nonneg h)).trans_eq (by ring)
    have hI_eq :
        smoothnessIndicator 8 4 2 (by decide) 0 h
            (fun j ↦ erratumSmoothCounterexample (uniformStencilNode 8 0 h j)) k =
          h ^ 2 + (counterexampleLinCoeff k * (h ^ 3 * Real.sqrt h) +
            counterexampleQuadCoeff k * h ^ 5) := by
      dsimp only [counterexampleLinCoeff] at *; linarith
    have habs := abs_le.mp herr
    exact ⟨by linarith, by linarith⟩
  · have hh_le_sqrt : h ≤ Real.sqrt h :=
      (Real.mul_self_sqrt hh0.le).symm.trans_le
        ((mul_le_mul_of_nonneg_right hsqrt_le_one (Real.sqrt_nonneg h)).trans_eq (one_mul _))
    have hB_err : |B * h ^ 5| ≤ (1 / 2 : ℝ) * (h ^ 3 * Real.sqrt h) := calc
      |B * h ^ 5| = (h ^ 3 * h) * (h * |B|) := by
          rw [abs_mul, abs_of_pos (a := h ^ 5) (by positivity)]; ring
      _ ≤ (h ^ 3 * Real.sqrt h) * (h * M_coeff) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hh_le_sqrt (by positivity))
            (mul_le_mul_of_nonneg_left hB_le hh0.le) (by positivity) (by positivity)
      _ ≤ (1 / 2 : ℝ) * (h ^ 3 * Real.sqrt h) :=
          (mul_le_mul_of_nonneg_left hmulM.le (by positivity)).trans_eq (by ring)
    have h1_lead := mul_le_mul_of_nonneg_right one_lt_erratum_leading_diff.le
      (by positivity : 0 ≤ h ^ 3 * Real.sqrt h)
    linarith [(abs_le.mp hB_err).1, hB_diff hh0]

/-- Counterexample refuting `|ω(h) - 1| = O(h^4)` under `C^{r₀}` regularity at
`(R, r, r₀) = (8, 4, 2)` and `s = 0` (`u'(0) = 1 ≠ 0`, `2 c_0 = 4`). -/
theorem not_exists_stencilGlobalWeight_erratumSmoothCounterexample_quartic_bound :
    ¬ ∃ C > 0, ∃ δ > 0, ∀ h ∈ Set.Ioo 0 δ,
      |stencilGlobalWeight 8 4 2 (by decide) 0 h
          (fun j ↦ erratumSmoothCounterexample (uniformStencilNode 8 0 h j)) - 1| ≤
        C * h ^ 4 := by
  rintro ⟨C, hC_pos, δ, hδ_pos, hquart⟩
  obtain ⟨c, hc_pos, δ₀, hδ₀_pos, hcubic⟩ :=
    exists_stencilGlobalWeight_erratumSmoothCounterexample_cubic_lower
  let h : ℝ := min (min (δ / 2) (δ₀ / 2)) (c / (2 * C))
  have hh_pos : 0 < h := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hh_lt_δ : h < δ :=
    (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ_pos))
  have hh_lt_δ₀ : h < δ₀ :=
    (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ₀_pos))
  let u_h : Fin 9 → ℝ := fun j ↦ erratumSmoothCounterexample (uniformStencilNode 8 0 h j)
  have hω_le_one : stencilGlobalWeight 8 4 2 (by decide) 0 h u_h ≤ 1 := by
    rw [stencilGlobalWeight_def]
    exact globalAverageWeight_le_one
      (fun k ↦ smoothnessIndicator_erratumSmoothCounterexample_pos hh_pos k)
  have hlo : c * h ^ 3 ≤ 1 - stencilGlobalWeight 8 4 2 (by decide) 0 h u_h :=
    (le_div_iff₀ (pow_pos hh_pos 3)).mp (hcubic h ⟨hh_pos, hh_lt_δ₀⟩)
  have hhi : 1 - stencilGlobalWeight 8 4 2 (by decide) 0 h u_h ≤ C * h ^ 4 := by
    have hq := hquart h ⟨hh_pos, hh_lt_δ⟩
    rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hω_le_one)] at hq
  have hmul : c * h ^ 3 ≤ (C * h) * h ^ 3 := by
    linarith [show C * h ^ 4 = (C * h) * h ^ 3 by ring]
  have hc_le : c ≤ C * h := le_of_mul_le_mul_right hmul (pow_pos hh_pos 3)
  have hCh_le : C * h ≤ c / 2 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hC_pos.le).trans_eq (by field_simp [hC_pos.ne'])
  linarith

/-! ### 3. Repaired Smooth Global Weight Asymptotics `ω = 1 - O(h^{2 c_s})` -/

private theorem succ_pow_sub_pow_ge_one {x : ℝ} (hx : 0 ≤ x) :
    ∀ n : ℕ, 1 ≤ (x + 1) ^ (n + 1) - x ^ (n + 1)
  | 0 => by simp
  | n + 1 => by
    have h1 : x ^ (n + 1) + 1 ≤ (x + 1) ^ (n + 1) := by linarith [succ_pow_sub_pow_ge_one hx n]
    have hmul : (x ^ (n + 1) + 1) * (x + 1) ≤ (x + 1) ^ (n + 2) := by
      simpa [pow_succ] using mul_le_mul_of_nonneg_right h1 (by linarith)
    nlinarith [add_nonneg (pow_nonneg hx (n + 1)) hx,
      show (x ^ (n + 1) + 1) * (x + 1) = x ^ (n + 2) + x ^ (n + 1) + x + 1 by ring]

private theorem exists_smoothnessIndicator_pos_of_iteratedDeriv_ne_zero (R r r₀ s : ℕ)
    (hr : 1 ≤ r) (hr₀_pos : 1 ≤ r₀) (hr₀ : r₀ ≤ R) (x₀ : ℝ) {u : ℝ → ℝ}
    (hu : ContDiff ℝ (s + 1 : ℕ) u) (hzero : ∀ m ∈ Finset.Icc 1 s, iteratedDeriv m u x₀ = 0)
    (hne : iteratedDeriv (s + 1) u x₀ ≠ 0) :
    ∃ δ > 0, ∀ h ∈ Set.Ioo 0 δ,
      ∀ k : Fin (R - r₀ + 1),
        0 < smoothnessIndicator R r r₀ hr₀ x₀ h
          (fun j ↦ u (uniformStencilNode R x₀ h j)) k := by
  let a := iteratedDeriv (s + 1) u x₀
  have ha_pos : 0 < |a| := abs_pos.mpr hne
  let ε : ℝ := |a| / (4 * ((R : ℝ) ^ (s + 1) + 1))
  have hε_pos : 0 < ε := by positivity
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    Metric.continuousAt_iff.mp ((hu.continuous_iteratedDeriv (s + 1) le_rfl).continuousAt) ε hε_pos
  refine ⟨δ₁ / ((R : ℝ) + 1), by positivity, fun h hh k ↦ ?_⟩
  have hh_pos : 0 < h := hh.1
  let u_h : Fin (R + 1) → ℝ := fun j ↦ u (uniformStencilNode R x₀ h j)
  refine lt_of_le_of_ne (smoothnessIndicator_nonneg R r r₀ hr₀ x₀ hh_pos.le u_h k) fun hI0 ↦ ?_
  have hj1 := (smoothnessIndicator_eq_zero_iff R r r₀ hr₀ x₀ hh_pos hr hr₀_pos u_h k).mp
    hI0.symm ⟨1, by omega⟩
  have hfact_pos : (0 : ℝ) < ((s + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hpoint_approx : ∀ m : ℕ, m ≤ R →
      |(u (x₀ + (m : ℝ) * h) - u x₀) -
          (a / ((s + 1).factorial : ℝ)) * (m : ℝ) ^ (s + 1) * h ^ (s + 1)| ≤
        (ε / ((s + 1).factorial : ℝ)) * (m : ℝ) ^ (s + 1) * h ^ (s + 1) := by
    intro m hm
    by_cases hm0 : m = 0
    · subst hm0; simp [zero_pow (Nat.succ_ne_zero s)]
    · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
      have hxy : x₀ ≠ x₀ + (m : ℝ) * h := by linarith [mul_pos hm_pos hh_pos]
      obtain ⟨x', hx'_mem, hrem⟩ :=
        taylor_mean_remainder_lagrange_iteratedDeriv hxy hu.contDiffOn
      rw [taylorWithinEval_uIcc_eq_taylorPoly_eval hxy hu,
        taylorPoly_eval_of_iteratedDeriv_eq_zero hzero] at hrem
      have hx'_Ioo : x' ∈ Set.Ioo x₀ (x₀ + (m : ℝ) * h) := by
        simpa [Set.uIoo_of_lt (by linarith [mul_pos hm_pos hh_pos] : x₀ < x₀ + (m : ℝ) * h)] using
          hx'_mem
      have hdist_lt : dist x' x₀ < δ₁ := by
        rw [Real.dist_eq, abs_of_pos (by linarith [hx'_Ioo.1] : 0 < x' - x₀)]
        have hmR := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hh_pos.le
        have hRh := (lt_div_iff₀ (by positivity : (0 : ℝ) < (R : ℝ) + 1)).mp hh.2
        linarith [hx'_Ioo.2]
      have hdiff_eq :
          (u (x₀ + (m : ℝ) * h) - u x₀) -
              (a / ((s + 1).factorial : ℝ)) * (m : ℝ) ^ (s + 1) * h ^ (s + 1) =
            ((iteratedDeriv (s + 1) u x' - a) / ((s + 1).factorial : ℝ)) *
              ((m : ℝ) ^ (s + 1) * h ^ (s + 1)) := by rw [hrem]; ring
      rw [hdiff_eq, abs_mul, abs_div, abs_of_pos hfact_pos,
        abs_of_pos (mul_pos (pow_pos hm_pos _) (pow_pos hh_pos _)), mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (hδ₁ hdist_lt).le hfact_pos.le) (by positivity)
  have hk1_le : k.1 + 1 ≤ R := by omega
  have hk0_le : k.1 ≤ R := by omega
  let d1 : ℝ := u (x₀ + ((k.1 + 1 : ℕ) : ℝ) * h) - u x₀
  let d0 : ℝ := u (x₀ + (k.1 : ℝ) * h) - u x₀
  have hd_eq : d1 - d0 = 0 := by
    have hj1' : u (x₀ + ((k.1 + 1 : ℕ) : ℝ) * h) = u (x₀ + (k.1 : ℝ) * h) := by
      simpa [u_h, uniformStencilNode_def, substencilIndex_def] using hj1
    dsimp only [d1, d0]; linarith
  let mainTerm : ℝ :=
    (a / ((s + 1).factorial : ℝ)) *
      (((k.1 + 1 : ℕ) : ℝ) ^ (s + 1) - (k.1 : ℝ) ^ (s + 1)) * h ^ (s + 1)
  have hgap : 1 ≤ ((k.1 + 1 : ℕ) : ℝ) ^ (s + 1) - (k.1 : ℝ) ^ (s + 1) := by
    rw [Nat.cast_add, Nat.cast_one]; exact succ_pow_sub_pow_ge_one (Nat.cast_nonneg k.1) s
  have hmain_lb : (|a| / ((s + 1).factorial : ℝ)) * h ^ (s + 1) ≤ |mainTerm| := by
    dsimp only [mainTerm]
    rw [abs_mul, abs_mul, abs_div, abs_of_pos hfact_pos,
      abs_of_pos (a := ((k.1 + 1 : ℕ) : ℝ) ^ (s + 1) - (k.1 : ℝ) ^ (s + 1)) (by linarith),
      abs_of_pos (a := h ^ (s + 1)) (pow_pos hh_pos _)]
    exact (by ring : (|a| / ((s + 1).factorial : ℝ)) * h ^ (s + 1) =
      (|a| / ((s + 1).factorial : ℝ)) * 1 * h ^ (s + 1)).trans_le
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hgap (div_nonneg ha_pos.le hfact_pos.le))
        (pow_nonneg hh_pos.le _))
  have herr_ub :
      |(d1 - d0) - mainTerm| ≤ (|a| / (2 * ((s + 1).factorial : ℝ))) * h ^ (s + 1) := by
    have hsplit :
        (d1 - d0) - mainTerm =
          (d1 - (a / ((s + 1).factorial : ℝ)) * ((k.1 + 1 : ℕ) : ℝ) ^ (s + 1) * h ^ (s + 1)) -
            (d0 - (a / ((s + 1).factorial : ℝ)) * (k.1 : ℝ) ^ (s + 1) * h ^ (s + 1)) := by
      dsimp only [mainTerm]; ring
    have hpow1 : ((k.1 + 1 : ℕ) : ℝ) ^ (s + 1) ≤ (R : ℝ) ^ (s + 1) :=
      pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hk1_le) (s + 1)
    have hpow0 : (k.1 : ℝ) ^ (s + 1) ≤ (R : ℝ) ^ (s + 1) :=
      pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hk0_le) (s + 1)
    have hε_bound : ε * (2 * (R : ℝ) ^ (s + 1)) ≤ |a| / 2 :=
      (mul_le_mul_of_nonneg_left (by linarith : 2 * (R : ℝ) ^ (s + 1) ≤ 2 * ((R : ℝ) ^ (s + 1) + 1))
        hε_pos.le).trans_eq
        (by dsimp only [ε]; field_simp [show (R : ℝ) ^ (s + 1) + 1 ≠ 0 by positivity]; ring)
    rw [hsplit]
    calc
      |(d1 - (a / ((s + 1).factorial : ℝ)) * ((k.1 + 1 : ℕ) : ℝ) ^ (s + 1) * h ^ (s + 1)) -
          (d0 - (a / ((s + 1).factorial : ℝ)) * (k.1 : ℝ) ^ (s + 1) * h ^ (s + 1))|
          ≤ (ε / ((s + 1).factorial : ℝ)) * ((k.1 + 1 : ℕ) : ℝ) ^ (s + 1) * h ^ (s + 1) +
              (ε / ((s + 1).factorial : ℝ)) * (k.1 : ℝ) ^ (s + 1) * h ^ (s + 1) :=
            (abs_sub _ _).trans (add_le_add (hpoint_approx _ hk1_le) (hpoint_approx _ hk0_le))
      _ ≤ ((ε * (2 * (R : ℝ) ^ (s + 1))) / ((s + 1).factorial : ℝ)) * h ^ (s + 1) := by
            exact (add_le_add
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hpow1 (div_nonneg hε_pos.le hfact_pos.le))
                (pow_nonneg hh_pos.le (s + 1)))
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hpow0 (div_nonneg hε_pos.le hfact_pos.le))
                (pow_nonneg hh_pos.le (s + 1)))).trans_eq (by ring)
      _ ≤ (|a| / (2 * ((s + 1).factorial : ℝ))) * h ^ (s + 1) :=
            (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hε_bound hfact_pos.le)
              (pow_nonneg hh_pos.le _)).trans_eq (by ring)
  rw [hd_eq, zero_sub, abs_neg] at herr_ub
  have hpos_term : 0 < (|a| / (2 * ((s + 1).factorial : ℝ))) * h ^ (s + 1) := by positivity
  linarith [show (|a| / ((s + 1).factorial : ℝ)) * h ^ (s + 1) =
    2 * ((|a| / (2 * ((s + 1).factorial : ℝ))) * h ^ (s + 1)) by ring]

private noncomputable def polyBoundOn (r : ℕ) (p : ℝ[X]) : ℝ :=
  ∑ d ∈ Finset.range (p.natDegree + 1), |p.coeff d| * (r : ℝ) ^ d

private theorem polyBoundOn_nonneg (r : ℕ) (p : ℝ[X]) : 0 ≤ polyBoundOn r p :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

private theorem abs_eval_le_polyBoundOn {r : ℕ} (p : ℝ[X]) {τ : ℝ} (hτ : τ ∈ Set.Icc 0 (r : ℝ)) :
    |p.eval τ| ≤ polyBoundOn r p := by
  rw [Polynomial.eval_eq_sum_range, polyBoundOn]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ ↦ ?_)
  rw [abs_mul, abs_pow, abs_of_nonneg hτ.1]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hτ.1 hτ.2 d) (abs_nonneg _)

private theorem substencilPoly_zero (R r₀ : ℕ) (hr₀ : r₀ ≤ R) (x₀ h : ℝ)
    (k : Fin (R - r₀ + 1)) : substencilPoly R r₀ hr₀ x₀ h 0 k = 0 := by
  simpa using substencilPoly_smul R r₀ hr₀ x₀ h 0 (0 : Fin (R + 1) → ℝ) k

private theorem substencilPoly_finsetSum {ι : Type*} (R r₀ : ℕ) (hr₀ : r₀ ≤ R) (x₀ h : ℝ)
    (s : Finset ι) (f : ι → Fin (R + 1) → ℝ) (k : Fin (R - r₀ + 1)) :
    substencilPoly R r₀ hr₀ x₀ h (∑ a ∈ s, f a) k =
      ∑ a ∈ s, substencilPoly R r₀ hr₀ x₀ h (f a) k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [substencilPoly_zero]
  | @insert a s ha ih => rw [Finset.sum_insert ha, substencilPoly_add, ih, Finset.sum_insert ha]

private theorem exists_substencilPoly_unit_deriv_bound (R r r₀ : ℕ) (hr₀ : r₀ ≤ R) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (u : Fin (R + 1) → ℝ) {B : ℝ}, 0 ≤ B → (∀ i, |u i| ≤ B) →
      ∀ (k : Fin (R - r₀ + 1)), ∀ ℓ ∈ Finset.Icc 1 r₀, ∀ τ ∈ Set.Icc (0 : ℝ) (r : ℝ),
        |(Polynomial.derivative^[ℓ] (substencilPoly R r₀ hr₀ 0 1 u k)).eval τ| ≤ L * B := by
  let g : Fin (R - r₀ + 1) → ℕ → ℝ := fun k ℓ ↦
    ∑ i : Fin (R + 1),
      polyBoundOn r (Polynomial.derivative^[ℓ] (substencilPoly R r₀ hr₀ 0 1 (Pi.single i 1) k))
  have hg_nn : ∀ k ℓ, 0 ≤ g k ℓ :=
    fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ polyBoundOn_nonneg _ _
  let L : ℝ := ∑ k : Fin (R - r₀ + 1), ∑ ℓ ∈ Finset.Icc 1 r₀, g k ℓ
  refine ⟨L, Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun ℓ _ ↦ hg_nn k ℓ,
    fun u {B} hB_nn hu k ℓ hℓ τ hτ ↦ ?_⟩
  have hexp : substencilPoly R r₀ hr₀ 0 1 u k =
      ∑ i : Fin (R + 1), u i • substencilPoly R r₀ hr₀ 0 1 (Pi.single i 1) k := by
    conv_lhs => rw [pi_eq_sum_single u]
    rw [substencilPoly_finsetSum]
    exact Finset.sum_congr rfl fun i _ ↦ substencilPoly_smul R r₀ hr₀ 0 1 (u i) _ k
  have hg_le : g k ℓ ≤ L :=
    (Finset.single_le_sum (fun ℓ' _ ↦ hg_nn k ℓ') hℓ).trans
      (Finset.single_le_sum (f := fun k' ↦ ∑ ℓ' ∈ Finset.Icc 1 r₀, g k' ℓ')
        (fun k' _ ↦ Finset.sum_nonneg fun ℓ' _ ↦ hg_nn k' ℓ') (Finset.mem_univ k))
  rw [hexp, Polynomial.iterate_derivative_sum, Polynomial.eval_finsetSum]
  have hsum_le :
      |∑ i : Fin (R + 1),
          (Polynomial.derivative^[ℓ]
            (u i • substencilPoly R r₀ hr₀ 0 1 (Pi.single i 1) k)).eval τ| ≤ B * g k ℓ := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [Polynomial.iterate_derivative_smul, Polynomial.eval_smul, smul_eq_mul, abs_mul]
    exact mul_le_mul (hu i) (abs_eval_le_polyBoundOn _ hτ) (abs_nonneg _) hB_nn
  exact hsum_le.trans ((mul_le_mul_of_nonneg_left hg_le hB_nn).trans_eq (mul_comm _ _))

private noncomputable def truncatedTaylorUnitPoly (u : ℝ → ℝ) (x₀ : ℝ) (s m : ℕ) (h : ℝ) : ℝ[X] :=
  ∑ d ∈ Finset.Icc (s + 1) m,
    Polynomial.C (iteratedDeriv d u x₀ / (d.factorial : ℝ) * h ^ d) * Polynomial.X ^ d

private theorem truncatedTaylorUnitPoly_mem_degreeLE (u : ℝ → ℝ) (x₀ : ℝ) {s m r₀ : ℕ}
    (hmr₀ : m ≤ r₀) (h : ℝ) :
    truncatedTaylorUnitPoly u x₀ s m h ∈ Polynomial.degreeLE ℝ r₀ :=
  Submodule.sum_mem _ fun d hd ↦ Polynomial.mem_degreeLE.mpr <|
    (Polynomial.degree_C_mul_X_pow_le d _).trans
      (WithBot.coe_le_coe.mpr ((Finset.mem_Icc.mp hd).2.trans hmr₀))

private theorem truncatedTaylorUnitPoly_eval_eq_shift (u : ℝ → ℝ) (x₀ : ℝ) {s m : ℕ}
    (hzero : ∀ j ∈ Finset.Icc 1 s, iteratedDeriv j u x₀ = 0) (h τ : ℝ) :
    (truncatedTaylorUnitPoly u x₀ s m h).eval τ =
      (taylorPoly u m x₀).eval (x₀ + τ * h) - u x₀ := by
  rw [taylorPoly_eval]
  have hsplit : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
    ext d; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  simp only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one,
    add_sub_cancel_left]
  have hIcc_split :
      ∑ d ∈ Finset.Icc 1 m, (iteratedDeriv d u x₀ / (d.factorial : ℝ)) * (τ * h) ^ d =
        ∑ d ∈ Finset.Icc (s + 1) m,
          (iteratedDeriv d u x₀ / (d.factorial : ℝ)) * (τ * h) ^ d := by
    symm
    refine Finset.sum_subset
      (fun d hd ↦ by have := Finset.mem_Icc.mp hd; exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩)
      fun d hd hnot ↦ ?_
    have hd_s : d ∈ Finset.Icc 1 s := by
      have := Finset.mem_Icc.mp hd
      refine Finset.mem_Icc.mpr ⟨this.1, ?_⟩
      by_contra hc; exact hnot (Finset.mem_Icc.mpr ⟨by omega, this.2⟩)
    rw [hzero d hd_s, zero_div, zero_mul]
  rw [hIcc_split, truncatedTaylorUnitPoly, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  ring

private theorem abs_sum_descFactorial_pow_le {I : Finset ℕ} {d₀ : ℕ}
    (hd₀ : ∀ d ∈ I, d₀ ≤ d) (u : ℝ → ℝ) (x₀ : ℝ) (ℓ r : ℕ) {h τ : ℝ}
    (hh : h ∈ Set.Ioo (0 : ℝ) 1) (hτ : τ ∈ Set.Icc (0 : ℝ) (r : ℝ)) :
    |∑ d ∈ I, (iteratedDeriv d u x₀ / (d.factorial : ℝ) * h ^ d) *
        (Nat.descFactorial d ℓ : ℝ) * τ ^ (d - ℓ)| ≤
      (∑ d ∈ I, |iteratedDeriv d u x₀ / (d.factorial : ℝ)| *
        (Nat.descFactorial d ℓ : ℝ) * (r : ℝ) ^ (d - ℓ)) * h ^ d₀ := by
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d hd ↦ ?_)
  have hh_pow : h ^ d ≤ h ^ d₀ := pow_le_pow_of_le_one hh.1.le hh.2.le (hd₀ d hd)
  have hτ_pow : τ ^ (d - ℓ) ≤ (r : ℝ) ^ (d - ℓ) := pow_le_pow_left₀ hτ.1 hτ.2 _
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (a := h ^ d) (pow_pos hh.1 d),
    abs_of_nonneg (a := (Nat.descFactorial d ℓ : ℝ)) (Nat.cast_nonneg _),
    abs_of_nonneg (a := τ ^ (d - ℓ)) (pow_nonneg hτ.1 _)]
  exact ((by ring : |iteratedDeriv d u x₀ / (d.factorial : ℝ)| * h ^ d *
    (Nat.descFactorial d ℓ : ℝ) * τ ^ (d - ℓ) =
    (|iteratedDeriv d u x₀ / (d.factorial : ℝ)| * (Nat.descFactorial d ℓ : ℝ)) *
      (τ ^ (d - ℓ) * h ^ d)).trans_le (mul_le_mul_of_nonneg_left
      (mul_le_mul hτ_pow hh_pow (pow_nonneg hh.1.le _) (by positivity)) (by positivity))).trans_eq
    (by ring)

private theorem exists_truncatedTaylorUnitPoly_deriv_bounds (u : ℝ → ℝ) (x₀ : ℝ)
    {r r₀ s m : ℕ} (hsm : s < m) :
    ∃ M_q M_tail : ℝ, 0 ≤ M_q ∧ 0 ≤ M_tail ∧
      ∀ {h : ℝ}, h ∈ Set.Ioo (0 : ℝ) 1 → ∀ {τ : ℝ}, τ ∈ Set.Icc (0 : ℝ) (r : ℝ) →
        (∀ ℓ ∈ Finset.Icc 1 r₀,
          |(Polynomial.derivative^[ℓ] (truncatedTaylorUnitPoly u x₀ s m h)).eval τ| ≤
            M_q * h ^ (s + 1)) ∧
        |(Polynomial.derivative^[s + 1] (truncatedTaylorUnitPoly u x₀ s m h)).eval τ -
            iteratedDeriv (s + 1) u x₀ * h ^ (s + 1)| ≤ M_tail * h ^ (s + 2) := by
  let term : ℕ → ℕ → ℝ := fun d ℓ ↦
    |iteratedDeriv d u x₀ / (d.factorial : ℝ)| * (Nat.descFactorial d ℓ : ℝ) * (r : ℝ) ^ (d - ℓ)
  have hterm_nn : ∀ d ℓ, 0 ≤ term d ℓ := fun _ _ ↦ by positivity
  let M_q : ℝ := ∑ d ∈ Finset.Icc (s + 1) m, ∑ ℓ ∈ Finset.Icc 1 r₀, term d ℓ
  let M_tail : ℝ := ∑ d ∈ Finset.Icc (s + 2) m, term d (s + 1)
  refine ⟨M_q, M_tail,
    Finset.sum_nonneg fun d _ ↦ Finset.sum_nonneg fun ℓ _ ↦ hterm_nn d ℓ,
    Finset.sum_nonneg fun d _ ↦ hterm_nn d (s + 1),
    fun {h} hh {τ} hτ ↦ ?_⟩
  have heval : ∀ ℓ : ℕ,
      (Polynomial.derivative^[ℓ] (truncatedTaylorUnitPoly u x₀ s m h)).eval τ =
        ∑ d ∈ Finset.Icc (s + 1) m,
          (iteratedDeriv d u x₀ / (d.factorial : ℝ) * h ^ d) *
            (Nat.descFactorial d ℓ : ℝ) * τ ^ (d - ℓ) := fun ℓ ↦ by
    rw [truncatedTaylorUnitPoly, Polynomial.iterate_derivative_sum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Polynomial.iterate_derivative_C_mul, Polynomial.iterate_derivative_X_pow_eq_C_mul]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    ring
  refine ⟨fun ℓ hℓ ↦ ?_, ?_⟩
  · rw [heval ℓ]
    refine (abs_sum_descFactorial_pow_le (fun d hd ↦ (Finset.mem_Icc.mp hd).1) u x₀ ℓ r hh
      hτ).trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hh.1.le _))
    exact Finset.sum_le_sum fun d _ ↦ Finset.single_le_sum (fun ℓ' _ ↦ hterm_nn d ℓ') hℓ
  · rw [heval (s + 1)]
    have hsplit : Finset.Icc (s + 1) m = insert (s + 1) (Finset.Icc (s + 2) m) := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hhead :
        (iteratedDeriv (s + 1) u x₀ / ((s + 1).factorial : ℝ) * h ^ (s + 1)) *
            (Nat.descFactorial (s + 1) (s + 1) : ℝ) * τ ^ ((s + 1) - (s + 1)) =
          iteratedDeriv (s + 1) u x₀ * h ^ (s + 1) := by
      rw [Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one]
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (s + 1))]
    rw [hhead, add_sub_cancel_left]
    exact abs_sum_descFactorial_pow_le (fun d hd ↦ (Finset.mem_Icc.mp hd).1) u x₀ (s + 1) r hh hτ

private theorem exists_stencilGlobalWeight_defect_of_taylor_order (R r r₀ s m : ℕ)
    (hr : 1 ≤ r) (hr₀_pos : 1 ≤ r₀) (hr₀ : r₀ ≤ R) (hsm : s < m) (hmr₀ : m ≤ r₀) (x₀ : ℝ)
    {u : ℝ → ℝ} (hu : ContDiff ℝ (m + 1 : ℕ) u)
    (hzero : ∀ j ∈ Finset.Icc 1 s, iteratedDeriv j u x₀ = 0)
    (hne : iteratedDeriv (s + 1) u x₀ ≠ 0) :
    ∃ δ > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Set.Ioo 0 δ,
      let u_h := fun j ↦ u (uniformStencilNode R x₀ h j)
      (∀ k : Fin (R - r₀ + 1), 0 < smoothnessIndicator R r r₀ hr₀ x₀ h u_h k) ∧
      (0 < stencilGlobalWeight R r r₀ hr₀ x₀ h u_h ∧
        stencilGlobalWeight R r r₀ hr₀ x₀ h u_h ≤ 1) ∧
      1 - stencilGlobalWeight R r r₀ hr₀ x₀ h u_h ≤ C * h ^ (2 * (m - s)) := by
  have hx₀_mem : x₀ ∈ Set.Icc x₀ (x₀ + (R : ℝ)) := ⟨le_rfl, le_add_of_nonneg_right (by positivity)⟩
  obtain ⟨K, hK_nn, hK_bound⟩ := exists_taylorPoly_remainder_bound m hu hx₀_mem
  obtain ⟨L_sub, hL_sub_nn, hL_sub_bound⟩ := exists_substencilPoly_unit_deriv_bound R r r₀ hr₀
  obtain ⟨M_q, M_tail, hM_q_nn, hM_tail_nn, hq_bounds⟩ :=
    exists_truncatedTaylorUnitPoly_deriv_bounds (r := r) (r₀ := r₀) u x₀ hsm
  let M_rem : ℝ := L_sub * (K * (R : ℝ) ^ (m + 1))
  have hM_rem_nn : 0 ≤ M_rem := by positivity
  let a : ℝ := |iteratedDeriv (s + 1) u x₀|
  have ha_pos : 0 < a := abs_pos.mpr hne
  let δ : ℝ := min 1 (a / (2 * (M_tail + M_rem + 1)))
  let B_diff : ℝ := (r₀ : ℝ) * (4 * M_rem * (M_q + M_rem))
  have hB_diff_nn : 0 ≤ B_diff := by positivity
  let C : ℝ := 8 * B_diff ^ 2 / a ^ 4
  refine ⟨δ, lt_min zero_lt_one (by positivity), C, by positivity, fun h hh ↦ ?_⟩
  have hh0 : 0 < h := hh.1
  have hh1 : h < 1 := hh.2.trans_le (min_le_left _ _)
  have hh_Ioo : h ∈ Set.Ioo (0 : ℝ) 1 := ⟨hh0, hh1⟩
  have hh_small : (M_tail + M_rem) * h ≤ a / 2 := by
    have hlt := (lt_div_iff₀ (by positivity : 0 < 2 * (M_tail + M_rem + 1))).mp
      (hh.2.trans_le (min_le_right _ _))
    linarith
  let u_h : Fin (R + 1) → ℝ := fun j ↦ u (uniformStencilNode R x₀ h j)
  let rem_h : Fin (R + 1) → ℝ := fun i ↦
    u (uniformStencilNode R x₀ h i) - (taylorPoly u m x₀).eval (uniformStencilNode R x₀ h i)
  have hrem_bound : ∀ i : Fin (R + 1), |rem_h i| ≤ (K * (R : ℝ) ^ (m + 1)) * h ^ (m + 1) := by
    intro i
    have hi_le : (i : ℝ) ≤ (R : ℝ) := Nat.cast_le.mpr (Fin.le_last i)
    have hi_mem : uniformStencilNode R x₀ h i ∈ Set.Icc x₀ (x₀ + (R : ℝ)) := by
      rw [uniformStencilNode_def]
      refine ⟨le_add_of_nonneg_right (by positivity), add_le_add_right ?_ x₀⟩
      exact (mul_le_mul_of_nonneg_right hi_le hh0.le).trans
        ((mul_le_mul_of_nonneg_left hh1.le (Nat.cast_nonneg R)).trans_eq (mul_one _))
    have hdist : |uniformStencilNode R x₀ h i - x₀| ≤ (R : ℝ) * h := by
      rw [uniformStencilNode_def, add_sub_cancel_left, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right hi_le hh0.le
    exact (hK_bound _ hi_mem).trans
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hdist _) hK_nn).trans_eq
        (by ring))
  let q_h : ℝ[X] := truncatedTaylorUnitPoly u x₀ s m h
  let e_k : Fin (R - r₀ + 1) → ℝ[X] := fun k ↦ substencilPoly R r₀ hr₀ 0 1 rem_h k
  have hp_decomp : ∀ k : Fin (R - r₀ + 1),
      substencilPoly R r₀ hr₀ 0 1 (fun i ↦ u_h i - u x₀) k = q_h + e_k k := fun k ↦ by
    have hvec : (fun i : Fin (R + 1) ↦ u_h i - u x₀) =
        (fun i ↦ q_h.eval (uniformStencilNode R 0 1 i)) + rem_h := by
      ext i
      simp only [Pi.add_apply, q_h, truncatedTaylorUnitPoly_eval_eq_shift u x₀ hzero, u_h, rem_h,
        uniformStencilNode_def, zero_add, mul_one]
      ring
    rw [hvec, substencilPoly_add,
      substencilPoly_poly_reproduction R r₀ hr₀ 0 zero_lt_one
        (truncatedTaylorUnitPoly_mem_degreeLE u x₀ hmr₀ h) k]
  have he_bound : ∀ (k : Fin (R - r₀ + 1)), ∀ ℓ ∈ Finset.Icc 1 r₀, ∀ τ ∈ Set.Icc (0 : ℝ) (r : ℝ),
      |(Polynomial.derivative^[ℓ] (e_k k)).eval τ| ≤ M_rem * h ^ (m + 1) :=
    fun k ℓ hℓ τ hτ ↦
      (hL_sub_bound rem_h (by positivity) hrem_bound k ℓ hℓ τ hτ).trans_eq
        (by dsimp only [M_rem]; ring)
  have hI_shift : ∀ k : Fin (R - r₀ + 1),
      smoothnessIndicator R r r₀ hr₀ x₀ h u_h k =
        smoothnessIndicator R r r₀ hr₀ 0 1 (fun i ↦ u_h i - u x₀) k := fun k ↦ by
    rw [smoothnessIndicator_eq_zero_one R r r₀ hr₀ x₀ hh0 u_h k,
      ← smoothnessIndicator_add_const R r r₀ hr₀ 0 zero_lt_one u_h (-u x₀) k]
    rfl
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hs1_mem : s + 1 ∈ Finset.Icc 1 r₀ := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hI_lower : ∀ k : Fin (R - r₀ + 1),
      (a ^ 2 / 4) * h ^ (2 * s + 2) ≤ smoothnessIndicator R r r₀ hr₀ x₀ h u_h k := fun k ↦ by
    rw [hI_shift k, smoothnessIndicator_eq_sum_derivative, hp_decomp k]
    simp only [zero_add, mul_one, one_pow, one_mul]
    have hpt : ∀ τ ∈ Set.Icc (0 : ℝ) (r : ℝ),
        (a ^ 2 / 4) * h ^ (2 * s + 2) ≤
          ((Polynomial.derivative^[s + 1] (q_h + e_k k)).eval τ) ^ 2 := fun τ hτ ↦ by
      rw [iterate_derivative_add, Polynomial.eval_add]
      have hm_pow := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hh0.le hh1.le (by omega : s + 2 ≤ m + 1)) hM_rem_nn
      have herr :
          |((Polynomial.derivative^[s + 1] q_h).eval τ - iteratedDeriv (s + 1) u x₀ * h ^ (s + 1)) +
              (Polynomial.derivative^[s + 1] (e_k k)).eval τ| ≤ (a / 2) * h ^ (s + 1) :=
        ((abs_add_le _ _).trans (add_le_add (hq_bounds hh_Ioo hτ).2
          (he_bound k (s + 1) hs1_mem τ hτ))).trans
          ((add_le_add_right hm_pow _).trans
            ((by ring : M_tail * h ^ (s + 2) + M_rem * h ^ (s + 2) =
              ((M_tail + M_rem) * h) * h ^ (s + 1)).trans_le
              (mul_le_mul_of_nonneg_right hh_small (pow_nonneg hh0.le _))))
      have htri := abs_sub_abs_le_abs_sub (iteratedDeriv (s + 1) u x₀ * h ^ (s + 1))
        (-(((Polynomial.derivative^[s + 1] q_h).eval τ -
            iteratedDeriv (s + 1) u x₀ * h ^ (s + 1)) +
            (Polynomial.derivative^[s + 1] (e_k k)).eval τ))
      have hmain_abs : |iteratedDeriv (s + 1) u x₀ * h ^ (s + 1)| = a * h ^ (s + 1) := by
        rw [abs_mul, abs_of_pos (a := h ^ (s + 1)) (pow_pos hh0 _)]
      rw [abs_neg, hmain_abs, sub_neg_eq_add,
        show iteratedDeriv (s + 1) u x₀ * h ^ (s + 1) +
          (((Polynomial.derivative^[s + 1] q_h).eval τ -
            iteratedDeriv (s + 1) u x₀ * h ^ (s + 1)) +
            (Polynomial.derivative^[s + 1] (e_k k)).eval τ) =
          (Polynomial.derivative^[s + 1] q_h).eval τ +
            (Polynomial.derivative^[s + 1] (e_k k)).eval τ by ring] at htri
      have habs_lb : (a / 2) * h ^ (s + 1) ≤
          |(Polynomial.derivative^[s + 1] q_h).eval τ +
            (Polynomial.derivative^[s + 1] (e_k k)).eval τ| := by linarith
      have hsq := pow_le_pow_left₀ (by positivity) habs_lb 2
      rw [sq_abs] at hsq
      exact (by ring : (a ^ 2 / 4) * h ^ (2 * s + 2) = ((a / 2) * h ^ (s + 1)) ^ 2).trans_le hsq
    have hint_lb : (r : ℝ) * ((a ^ 2 / 4) * h ^ (2 * s + 2)) ≤
        ∫ τ in (0 : ℝ)..(r : ℝ), ((Polynomial.derivative^[s + 1] (q_h + e_k k)).eval τ) ^ 2 := by
      have hconst_int : ∫ _τ in (0 : ℝ)..(r : ℝ), ((a ^ 2 / 4) * h ^ (2 * s + 2)) =
          (r : ℝ) * ((a ^ 2 / 4) * h ^ (2 * s + 2)) := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      rw [← hconst_int]
      exact intervalIntegral.integral_mono_on hr_pos.le (continuous_const.intervalIntegrable _ _)
        (((continuous_pow 2).comp
          (Polynomial.derivative^[s + 1] (q_h + e_k k)).continuous).intervalIntegrable _ _) hpt
    have hsum_lb := Finset.single_le_sum
      (f := fun ℓ ↦ ∫ τ in (0 : ℝ)..(r : ℝ), ((Polynomial.derivative^[ℓ] (q_h + e_k k)).eval τ) ^ 2)
      (fun _ _ ↦ intervalIntegral.integral_nonneg hr_pos.le fun _ _ ↦ sq_nonneg _) hs1_mem
    exact (by field_simp [hr_pos.ne'] :
      (a ^ 2 / 4) * h ^ (2 * s + 2) = (1 / (r : ℝ)) * ((r : ℝ) * ((a ^ 2 / 4) * h ^ (2 * s + 2))))
      |>.trans_le (mul_le_mul_of_nonneg_left (hint_lb.trans hsum_lb) (by positivity))
  have hI_pos : ∀ k : Fin (R - r₀ + 1), 0 < smoothnessIndicator R r r₀ hr₀ x₀ h u_h k :=
    fun k ↦ lt_of_lt_of_le (by positivity) (hI_lower k)
  have hω_pos : 0 < stencilGlobalWeight R r r₀ hr₀ x₀ h u_h := by
    rw [stencilGlobalWeight_def]; exact globalAverageWeight_pos hI_pos
  have hω_le_one : stencilGlobalWeight R r r₀ hr₀ x₀ h u_h ≤ 1 := by
    rw [stencilGlobalWeight_def]; exact globalAverageWeight_le_one hI_pos
  refine ⟨hI_pos, ⟨hω_pos, hω_le_one⟩, ?_⟩
  have hI_diff : ∀ j k : Fin (R - r₀ + 1),
      |smoothnessIndicator R r r₀ hr₀ x₀ h u_h k -
          smoothnessIndicator R r r₀ hr₀ x₀ h u_h j| ≤ B_diff * h ^ (m + s + 2) := fun j k ↦ by
    rw [hI_shift k, hI_shift j, smoothnessIndicator_eq_sum_derivative,
      smoothnessIndicator_eq_sum_derivative, hp_decomp k, hp_decomp j]
    simp only [zero_add, mul_one, one_pow, one_mul]
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (one_div_pos.mpr hr_pos)]
    have hterm : ∀ ℓ ∈ Finset.Icc 1 r₀,
        |(∫ τ in (0 : ℝ)..(r : ℝ), ((Polynomial.derivative^[ℓ] (q_h + e_k k)).eval τ) ^ 2) -
          (∫ τ in (0 : ℝ)..(r : ℝ), ((Polynomial.derivative^[ℓ] (q_h + e_k j)).eval τ) ^ 2)| ≤
          (r : ℝ) * (4 * M_rem * (M_q + M_rem) * h ^ (m + s + 2)) := fun ℓ hℓ ↦ by
      have hck : Continuous fun τ ↦ ((Polynomial.derivative^[ℓ] (q_h + e_k k)).eval τ) ^ 2 :=
        (continuous_pow 2).comp (Polynomial.derivative^[ℓ] (q_h + e_k k)).continuous
      have hcj : Continuous fun τ ↦ ((Polynomial.derivative^[ℓ] (q_h + e_k j)).eval τ) ^ 2 :=
        (continuous_pow 2).comp (Polynomial.derivative^[ℓ] (q_h + e_k j)).continuous
      rw [← intervalIntegral.integral_sub (hck.intervalIntegrable _ _) (hcj.intervalIntegrable _ _)]
      have hint_abs :
          |∫ τ in (0 : ℝ)..(r : ℝ),
              (((Polynomial.derivative^[ℓ] (q_h + e_k k)).eval τ) ^ 2 -
                ((Polynomial.derivative^[ℓ] (q_h + e_k j)).eval τ) ^ 2)| ≤
            ∫ _τ in (0 : ℝ)..(r : ℝ), (4 * M_rem * (M_q + M_rem) * h ^ (m + s + 2)) := by
        refine (intervalIntegral.abs_integral_le_integral_abs hr_pos.le).trans
          (intervalIntegral.integral_mono_on hr_pos.le ((hck.sub hcj).abs.intervalIntegrable _ _)
            (continuous_const.intervalIntegrable _ _) fun τ hτ ↦ ?_)
        rw [iterate_derivative_add, iterate_derivative_add, Polynomial.eval_add,
          Polynomial.eval_add]
        let Q := (Polynomial.derivative^[ℓ] q_h).eval τ
        let Ek := (Polynomial.derivative^[ℓ] (e_k k)).eval τ
        let Ej := (Polynomial.derivative^[ℓ] (e_k j)).eval τ
        change |(Q + Ek) ^ 2 - (Q + Ej) ^ 2| ≤ _
        rw [show (Q + Ek) ^ 2 - (Q + Ej) ^ 2 = (Ek - Ej) * (2 * Q + Ek + Ej) by ring, abs_mul]
        have hEk := he_bound k ℓ hℓ τ hτ
        have hEj := he_bound j ℓ hℓ τ hτ
        have hQ := (hq_bounds hh_Ioo hτ).1 ℓ hℓ
        have hm_s := mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hh0.le hh1.le (by omega : s + 1 ≤ m + 1)) hM_rem_nn
        have h1 : |Ek - Ej| ≤ 2 * M_rem * h ^ (m + 1) := by linarith [abs_sub Ek Ej]
        have h2 : |2 * Q + Ek + Ej| ≤ 2 * (M_q + M_rem) * h ^ (s + 1) := by
          have h2Q : |2 * Q| = 2 * |Q| := by rw [abs_mul, abs_of_pos two_pos]
          linarith [abs_add_le (2 * Q + Ek) Ej, abs_add_le (2 * Q) Ek]
        exact (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans_eq
          (by rw [show h ^ (m + s + 2) = h ^ (m + 1) * h ^ (s + 1) by
            rw [← pow_add]; congr 1; omega]; ring)
      simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using hint_abs
    have hcalc : (1 / (r : ℝ)) *
        ∑ _ℓ ∈ Finset.Icc 1 r₀, (r : ℝ) * (4 * M_rem * (M_q + M_rem) * h ^ (m + s + 2)) =
        B_diff * h ^ (m + s + 2) := by
      simp only [Finset.sum_const, Nat.card_Icc, show r₀ + 1 - 1 = r₀ by omega, nsmul_eq_mul]
      dsimp only [B_diff]; field_simp [hr_pos.ne']
    exact (mul_le_mul_of_nonneg_left
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm))
      (one_div_nonneg.mpr hr_pos.le)).trans_eq hcalc
  rw [stencilGlobalWeight_def]
  have hpair : ∀ j k : Fin (R - r₀ + 1),
      (smoothnessIndicator R r r₀ hr₀ x₀ h u_h k -
          smoothnessIndicator R r r₀ hr₀ x₀ h u_h j) ^ 2 /
        (smoothnessIndicator R r r₀ hr₀ x₀ h u_h j *
          smoothnessIndicator R r r₀ hr₀ x₀ h u_h k) ≤
        (16 * B_diff ^ 2 / a ^ 4) * h ^ (2 * (m - s)) := fun j k ↦ by
    have hnum : (smoothnessIndicator R r r₀ hr₀ x₀ h u_h k -
        smoothnessIndicator R r r₀ hr₀ x₀ h u_h j) ^ 2 ≤ B_diff ^ 2 * h ^ (2 * m + 2 * s + 4) := by
      have hsq := pow_le_pow_left₀ (abs_nonneg _) (hI_diff j k) 2
      rw [sq_abs] at hsq
      exact hsq.trans_eq (by rw [mul_pow, ← pow_mul]; congr 2; omega)
    have hden : (a ^ 4 / 16) * h ^ (4 * s + 4) ≤
        smoothnessIndicator R r r₀ hr₀ x₀ h u_h j * smoothnessIndicator R r r₀ hr₀ x₀ h u_h k :=
      (by rw [show 4 * s + 4 = (2 * s + 2) + (2 * s + 2) by omega, pow_add]; ring :
        (a ^ 4 / 16) * h ^ (4 * s + 4) =
          ((a ^ 2 / 4) * h ^ (2 * s + 2)) * ((a ^ 2 / 4) * h ^ (2 * s + 2))).trans_le
        (mul_le_mul (hI_lower j) (hI_lower k) (by positivity) (hI_pos j).le)
    have hexp : h ^ (2 * m + 2 * s + 4) = h ^ (2 * (m - s)) * h ^ (4 * s + 4) := by
      rw [← pow_add]; congr 1; omega
    exact (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden).trans
      ((div_le_div_of_nonneg_right hnum (by positivity)).trans_eq
        (by rw [hexp]; field_simp [ha_pos.ne', hh0.ne']))
  have hM_ne : ((R - r₀ + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  refine (one_sub_globalAverageWeight_le_dispersion hI_pos).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ hpair j k) (by positivity)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, C]
  field_simp [hM_ne, ha_pos.ne']; ring

/-- Sharp repaired smooth global weight asymptotics `1 - ω = O(h^{2 c_s})` (`c_s = \max(r₀ - s, 0)`)
under `C^{\max(r₀ + 1, s + 1)}` regularity near an `s`-th order derivative zero. -/
theorem exists_smooth_stencilGlobalWeight_asymptotics (R r r₀ s : ℕ) (hr : 1 ≤ r)
    (hr₀_pos : 1 ≤ r₀) (hr₀ : r₀ ≤ R) (x₀ : ℝ) {u : ℝ → ℝ}
    (hu : ContDiff ℝ (max (r₀ + 1) (s + 1)) u)
    (hzero : ∀ m ∈ Finset.Icc 1 s, iteratedDeriv m u x₀ = 0)
    (hne : iteratedDeriv (s + 1) u x₀ ≠ 0) :
    ∃ δ > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Set.Ioo 0 δ,
      let u_h := fun j ↦ u (uniformStencilNode R x₀ h j)
      (∀ k : Fin (R - r₀ + 1), 0 < smoothnessIndicator R r r₀ hr₀ x₀ h u_h k) ∧
      (0 < stencilGlobalWeight R r r₀ hr₀ x₀ h u_h ∧
        stencilGlobalWeight R r r₀ hr₀ x₀ h u_h ≤ 1) ∧
      1 - stencilGlobalWeight R r r₀ hr₀ x₀ h u_h ≤
        C * h ^ (2 * (critOrder r₀ s).toNat) := by
  by_cases hs : r₀ ≤ s
  · have hu_s : ContDiff ℝ (s + 1 : ℕ) u := by simpa using hu.of_le (le_max_right _ _)
    obtain ⟨δ, hδ_pos, hI_pos⟩ :=
      exists_smoothnessIndicator_pos_of_iteratedDeriv_ne_zero R r r₀ s hr hr₀_pos hr₀ x₀
        hu_s hzero hne
    refine ⟨δ, hδ_pos, 1, zero_le_one, fun h hh ↦ ?_⟩
    have hI := hI_pos h hh
    have hω_pos :
        0 < stencilGlobalWeight R r r₀ hr₀ x₀ h (fun j ↦ u (uniformStencilNode R x₀ h j)) := by
      rw [stencilGlobalWeight_def]; exact globalAverageWeight_pos hI
    have hω_le :
        stencilGlobalWeight R r r₀ hr₀ x₀ h (fun j ↦ u (uniformStencilNode R x₀ h j)) ≤ 1 := by
      rw [stencilGlobalWeight_def]; exact globalAverageWeight_le_one hI
    rw [critOrder_of_ge hs]; simp only [Int.toNat_zero, mul_zero, pow_zero, mul_one]
    exact ⟨hI, ⟨hω_pos, hω_le⟩, by linarith⟩
  · push Not at hs
    have hu_r₀ : ContDiff ℝ (r₀ + 1 : ℕ) u := by simpa using hu.of_le (le_max_left _ _)
    obtain ⟨δ, hδ_pos, C, hC_nn, hasymp⟩ :=
      exists_stencilGlobalWeight_defect_of_taylor_order R r r₀ s r₀ hr hr₀_pos hr₀ hs le_rfl x₀
        hu_r₀ hzero hne
    have hcrit : (critOrder r₀ s).toNat = r₀ - s := by rw [critOrder_of_le hs.le]; omega
    rw [hcrit]; exact ⟨δ, hδ_pos, C, hC_nn, hasymp⟩

/-- Non-critical specialization (`s = 0`, `deriv u x₀ ≠ 0`) of smooth global weight asymptotics:
for `C^{r₀ + 1}` data, `1 - ω(h) ≤ C * h ^ (2 * r₀)`. -/
theorem exists_smooth_stencilGlobalWeight_asymptotics_of_deriv_ne_zero (R r r₀ : ℕ) (hr : 1 ≤ r)
    (hr₀_pos : 1 ≤ r₀) (hr₀ : r₀ ≤ R) (x₀ : ℝ) {u : ℝ → ℝ} (hu : ContDiff ℝ (r₀ + 1) u)
    (hne : deriv u x₀ ≠ 0) :
    ∃ δ > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Set.Ioo 0 δ,
      let u_h := fun j ↦ u (uniformStencilNode R x₀ h j)
      (∀ k : Fin (R - r₀ + 1), 0 < smoothnessIndicator R r r₀ hr₀ x₀ h u_h k) ∧
      (0 < stencilGlobalWeight R r r₀ hr₀ x₀ h u_h ∧
        stencilGlobalWeight R r r₀ hr₀ x₀ h u_h ≤ 1) ∧
      1 - stencilGlobalWeight R r r₀ hr₀ x₀ h u_h ≤ C * h ^ (2 * r₀) := by
  have hle : (0 : ℕ∞ω) + 1 ≤ (r₀ : ℕ∞ω) + 1 := by
    exact_mod_cast Nat.add_le_add_right (Nat.zero_le r₀) 1
  have hu_max : ContDiff ℝ (max (r₀ + 1) (0 + 1)) u := by rwa [max_eq_left hle]
  have hne' : iteratedDeriv (0 + 1) u x₀ ≠ 0 := by simpa using hne
  obtain ⟨δ, hδ_pos, C, hC_nn, hasymp⟩ :=
    exists_smooth_stencilGlobalWeight_asymptotics R r r₀ 0 hr hr₀_pos hr₀ x₀ hu_max (by simp) hne'
  have hcrit : (critOrder r₀ 0).toNat = r₀ := by rw [critOrder_of_le (Nat.zero_le r₀)]; omega
  rw [hcrit] at hasymp; exact ⟨δ, hδ_pos, C, hC_nn, hasymp⟩

/-! ### 4. High-Order Smooth Accuracy of Full Blended Extrapolation -/

/-- Exact convex-combination error decomposition of `weightedExtrapolation` into the least-squares
extrapolation error and the closest-node fallback error. -/
theorem weightedExtrapolation_sub_eq (R r r₀ : ℕ) (hr₀ : r₀ ≤ R) (x₀ h : ℝ)
    (u : Fin (R + 1) → ℝ) (xStar uExact : ℝ) :
    weightedExtrapolation R r r₀ hr₀ x₀ h u xStar - uExact =
      let w := stencilGlobalWeight R r r₀ hr₀ x₀ h u
      w * ((leastSquaresPoly r (uniformStencilNode R x₀ h) u).eval xStar - uExact) +
        (1 - w) * (u (closestStencilIndex (uniformStencilNode R x₀ h) xStar) - uExact) := by
  rw [weightedExtrapolation_def]; dsimp only; ring

private theorem abs_weightedExtrapolation_sub_le (R r r₀ : ℕ) (hr₀ : r₀ ≤ R) (x₀ h : ℝ)
    (u : Fin (R + 1) → ℝ) (xStar uExact : ℝ)
    (hω0 : 0 ≤ stencilGlobalWeight R r r₀ hr₀ x₀ h u)
    (hω1 : stencilGlobalWeight R r r₀ hr₀ x₀ h u ≤ 1) :
    |weightedExtrapolation R r r₀ hr₀ x₀ h u xStar - uExact| ≤
      |(leastSquaresPoly r (uniformStencilNode R x₀ h) u).eval xStar - uExact| +
        (1 - stencilGlobalWeight R r r₀ hr₀ x₀ h u) *
          |u (closestStencilIndex (uniformStencilNode R x₀ h) xStar) - uExact| := by
  rw [weightedExtrapolation_sub_eq]; dsimp only
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hω0, abs_of_nonneg (sub_nonneg.mpr hω1)]
  exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) hω1) le_rfl

/-- High-order smooth accuracy `O(h^{\min(r + 1, 2 c_s + s + 1)})` of the full blended boundary
extrapolation operator `weightedExtrapolation` under `C^{\max(r + 1, s + 1)}` regularity. -/
theorem exists_weightedExtrapolation_smooth_error_bound (R r r₀ s : ℕ) (hr₀_pos : 1 ≤ r₀)
    (hr_pos : 1 ≤ r) (hr₀ : r₀ ≤ R) (hr : r ≤ R) (θ x₀ : ℝ) {u : ℝ → ℝ}
    (hu : ContDiff ℝ (max (r + 1) (s + 1)) u)
    (hzero : ∀ m ∈ Finset.Icc 1 s, iteratedDeriv m u x₀ = 0)
    (hne : iteratedDeriv (s + 1) u x₀ ≠ 0) :
    ∃ δ > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Set.Ioo 0 δ,
      |weightedExtrapolation R r r₀ hr₀ x₀ h
          (fun j ↦ u (uniformStencilNode R x₀ h j)) (x₀ + θ * h) -
        u (x₀ + θ * h)| ≤
        C * h ^ (min (r + 1) (2 * (critOrder r₀ s).toNat + s + 1)) := by
  have hu_r : ContDiff ℝ (r + 1) u := hu.of_le (le_max_left _ _)
  have hu_s : ContDiff ℝ (s + 1 : ℕ) u := by simpa using hu.of_le (le_max_right _ _)
  obtain ⟨C_ls, hC_ls_nn, hls_bound⟩ :=
    exists_leastSquaresPoly_taylor_error_bound (R := R) hr θ x₀ zero_lt_one hu_r
  obtain ⟨K_s, hK_s_nn, hK_s_bound⟩ :=
    exists_taylorPoly_remainder_bound s hu_s (center_mem_enclosing_Icc R x₀ θ zero_lt_one)
  let C_near : ℝ := K_s * ((R : ℝ) ^ (s + 1) + |θ| ^ (s + 1))
  have hC_near_nn : 0 ≤ C_near := by positivity
  have hnear_bound : ∀ h ∈ Set.Ioo (0 : ℝ) 1, ∀ j : Fin (R + 1),
      |u (uniformStencilNode R x₀ h j) - u (x₀ + θ * h)| ≤ C_near * h ^ (s + 1) := by
    intro h hh j
    have hj_err : |u (uniformStencilNode R x₀ h j) - u x₀| ≤ K_s * ((R : ℝ) * h) ^ (s + 1) := by
      have hrem := hK_s_bound _ (uniformStencilNode_mem_enclosing_Icc (θ := θ) hh j)
      rw [taylorPoly_eval_of_iteratedDeriv_eq_zero hzero] at hrem
      have hdist : |uniformStencilNode R x₀ h j - x₀| ≤ (R : ℝ) * h := by
        rw [uniformStencilNode_def, add_sub_cancel_left,
          abs_of_nonneg (mul_nonneg (Nat.cast_nonneg j) hh.1.le)]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Fin.le_last j)) hh.1.le
      exact hrem.trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hdist _) hK_s_nn)
    have hθ_err : |u (x₀ + θ * h) - u x₀| ≤ K_s * (|θ| * h) ^ (s + 1) := by
      have hrem := hK_s_bound _ (extrapPoint_mem_enclosing_Icc (R := R) hh)
      rwa [taylorPoly_eval_of_iteratedDeriv_eq_zero hzero, add_sub_cancel_left, abs_mul,
        abs_of_pos hh.1] at hrem
    exact ((by ring_nf : |u (uniformStencilNode R x₀ h j) - u (x₀ + θ * h)| =
      |(u (uniformStencilNode R x₀ h j) - u x₀) - (u (x₀ + θ * h) - u x₀)|).trans_le
      ((abs_sub _ _).trans (add_le_add hj_err hθ_err))).trans_eq (by dsimp only [C_near]; ring)
  let e : ℕ := min (r + 1) (2 * (critOrder r₀ s).toNat + s + 1)
  have he_le_r1 : e ≤ r + 1 := min_le_left _ _
  by_cases hcase : s < min r₀ r
  · let m : ℕ := min r₀ r
    have hmr₀ : m ≤ r₀ := min_le_left r₀ r
    have hu_m : ContDiff ℝ (m + 1 : ℕ) u := by
      have hm_le : ((m + 1 : ℕ) : ℕ∞ω) ≤ ((r + 1 : ℕ) : ℕ∞ω) := by
        exact_mod_cast Nat.add_le_add_right (min_le_right r₀ r) 1
      exact (by simpa using hu_r : ContDiff ℝ (r + 1 : ℕ) u).of_le hm_le
    obtain ⟨δ_ω, hδ_ω_pos, C_ω, hC_ω_nn, hω_asymp⟩ :=
      exists_stencilGlobalWeight_defect_of_taylor_order R r r₀ s m hr_pos hr₀_pos hr₀ hcase hmr₀
        x₀ hu_m hzero hne
    refine ⟨min 1 δ_ω, lt_min zero_lt_one hδ_ω_pos, C_ls + C_ω * C_near, by positivity,
      fun h hh ↦ ?_⟩
    have hh1 : h ∈ Set.Ioo (0 : ℝ) 1 := ⟨hh.1, hh.2.trans_le (min_le_left _ _)⟩
    obtain ⟨_, ⟨hω_pos, hω_le⟩, hω_def⟩ :=
      hω_asymp h ⟨hh.1, hh.2.trans_le (min_le_right _ _)⟩
    have he_le_comb : e ≤ 2 * (m - s) + s + 1 := by
      have hs_r₀ : s < r₀ := lt_of_lt_of_le hcase hmr₀
      have hcrit : (critOrder r₀ s).toNat = r₀ - s := by rw [critOrder_of_le hs_r₀.le]; omega
      dsimp only [e, m]; rw [hcrit]
      by_cases hrr₀ : r₀ ≤ r
      · rw [min_eq_left hrr₀]; exact min_le_right _ _
      · rw [min_eq_right (le_of_not_ge hrr₀)]; exact (min_le_left _ _).trans (by omega)
    refine (abs_weightedExtrapolation_sub_le R r r₀ hr₀ x₀ h _ _ _ hω_pos.le hω_le).trans ?_
    refine (add_le_add (hls_bound h hh1)
      (mul_le_mul hω_def (hnear_bound h hh1 _) (abs_nonneg _)
        (mul_nonneg hC_ω_nn (pow_nonneg hh1.1.le _)))).trans ?_
    rw [show (C_ω * h ^ (2 * (m - s))) * (C_near * h ^ (s + 1)) =
      (C_ω * C_near) * h ^ (2 * (m - s) + s + 1) by
        rw [show 2 * (m - s) + s + 1 = 2 * (m - s) + (s + 1) by omega, pow_add]; ring]
    exact (add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hh1.1.le hh1.2.le he_le_r1) hC_ls_nn)
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hh1.1.le hh1.2.le he_le_comb)
        (mul_nonneg hC_ω_nn hC_near_nn))).trans_eq (by ring)
  · obtain ⟨δ_I, hδ_I_pos, hI_pos_all⟩ :=
      exists_smoothnessIndicator_pos_of_iteratedDeriv_ne_zero R r r₀ s hr_pos hr₀_pos hr₀ x₀
        hu_s hzero hne
    refine ⟨min 1 δ_I, lt_min zero_lt_one hδ_I_pos, C_ls + C_near, by positivity, fun h hh ↦ ?_⟩
    have hh1 : h ∈ Set.Ioo (0 : ℝ) 1 := ⟨hh.1, hh.2.trans_le (min_le_left _ _)⟩
    have hI := hI_pos_all h ⟨hh.1, hh.2.trans_le (min_le_right _ _)⟩
    let u_h : Fin (R + 1) → ℝ := fun j ↦ u (uniformStencilNode R x₀ h j)
    have hω_pos : 0 < stencilGlobalWeight R r r₀ hr₀ x₀ h u_h := by
      rw [stencilGlobalWeight_def]; exact globalAverageWeight_pos hI
    have hω_le : stencilGlobalWeight R r r₀ hr₀ x₀ h u_h ≤ 1 := by
      rw [stencilGlobalWeight_def]; exact globalAverageWeight_le_one hI
    have he_le_s1 : e ≤ s + 1 := by
      dsimp only [e]
      rcases min_le_iff.mp (le_of_not_gt hcase) with hr₀_s | hr_s
      · rw [critOrder_of_ge hr₀_s]; exact (min_le_right _ _).trans (by simp)
      · exact (min_le_left _ _).trans (by omega)
    refine (abs_weightedExtrapolation_sub_le R r r₀ hr₀ x₀ h u_h _ _ hω_pos.le hω_le).trans ?_
    refine (add_le_add (hls_bound h hh1)
      (mul_le_mul (by linarith) (hnear_bound h hh1 _) (abs_nonneg _) zero_le_one)).trans ?_
    rw [one_mul]
    exact (add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hh1.1.le hh1.2.le he_le_r1) hC_ls_nn)
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hh1.1.le hh1.2.le he_le_s1)
        hC_near_nn)).trans_eq (by ring)

/-- Fifth-order smooth spatial boundary extrapolation accuracy `O(h^5)` on `(R, r, r₀) = (8, 4, 2)`
for `C^5` data with nonvanishing first derivative `deriv u x₀ ≠ 0`. -/
theorem exists_weightedExtrapolation_fifth_order_bound (θ x₀ : ℝ) {u : ℝ → ℝ}
    (hu : ContDiff ℝ 5 u) (hne : deriv u x₀ ≠ 0) :
    ∃ δ > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Set.Ioo 0 δ,
      |weightedExtrapolation 8 4 2 (by decide) x₀ h
          (fun j ↦ u (uniformStencilNode 8 x₀ h j)) (x₀ + θ * h) -
        u (x₀ + θ * h)| ≤ C * h ^ 5 := by
  have hu_max : ContDiff ℝ (max (4 + 1) (0 + 1)) u := hu.of_le (by norm_num)
  have hne' : iteratedDeriv (0 + 1) u x₀ ≠ 0 := by simpa using hne
  obtain ⟨δ, hδ_pos, C, hC_nn, hbound⟩ :=
    exists_weightedExtrapolation_smooth_error_bound 8 4 2 0 (by decide) (by decide) (by decide)
      (by decide) θ x₀ hu_max (by simp) hne'
  have hexp : min (4 + 1) (2 * (critOrder 2 0).toNat + 0 + 1) = 5 := by
    rw [critOrder_of_le (by decide)]; decide
  rw [hexp] at hbound
  exact ⟨δ, hδ_pos, C, hC_nn, hbound⟩

end Papers.arxiv_2501_17590
