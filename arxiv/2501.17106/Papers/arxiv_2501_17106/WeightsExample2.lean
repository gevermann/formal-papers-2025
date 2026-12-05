module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Baeza, Pep Mulet, David Zorío,
   "High Order Weighted Extrapolation for Boundary Conditions for Finite Difference Methods on
   Complex Domains with Cartesian Meshes", arXiv:2501.17106 (arXiv:2501.17106v1),
   https://arxiv.org/abs/2501.17106, DOI: https://doi.org/10.1007/s10915-016-0188-7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2501_17106.WeightsUniformGrid

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.ComputeDegree

/-!
# Weighted Boundary Extrapolation and WLS Stencils: Example 2

Formalization of the second trigonometric-jump benchmark (Example 2) setup, smoothness indicator
bounds, extrapolation polynomial error estimates, first-order order decay of unregularized
improved weights (IW), and restoration of third-order accuracy via $\beta = h^2$ regularization
(`arXiv:2501.17106v1`, Baeza–Mulet–Zorío, Section 4.4), under standard Lean axioms.

## Main declarations

- **Setup**: `ex2Func`, `ex2Nodes`, `ex2Target`, `ex2Data`, `ex2WeightsIW`, `ex2WeightsBeta`,
  `ex2_greedyStencil_eq`, `ex2_greedyLeft_eq`, `ex2_minSubSmoothInd_eq_zero`.
- **Smoothness and polynomial error bounds**: `ex2_globalSmoothInd_smooth_bounds`,
  `ex2_globalSmoothInd_jump_ge`, `ex2_poly_errors`.
- **Asymptotic accuracy**: `ex2_iw_unreg_first_order`, `ex2_iw_not_third_order_of`,
  `ex2_iw_not_third_order`, `ex2_iw_beta_third_order`.

## Source correspondence

- `weights_open.tex` (`arXiv:2501.17106v1`, Section 4.4,
  Example 2, lines 819–898).

## Formalization Notes

None.
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2501_17106

/-! ### Second Benchmark: Sine-to-Constant Jump at $x = 0$ -/

section ExampleTwo

/-- Piecewise trigonometric-constant benchmark function with jump at `x = 0`:
`Real.sin x` for `x ≤ 0` and `1` for `0 < x`. -/
noncomputable def ex2Func (x : ℝ) : ℝ := if x ≤ 0 then Real.sin x else 1

theorem ex2Func_def (x : ℝ) : ex2Func x = if x ≤ 0 then Real.sin x else 1 := by rfl

@[simp, grind =] theorem ex2Func_of_le_zero {x : ℝ} (hx : x ≤ 0) : ex2Func x = Real.sin x := by
  rw [ex2Func_def]; split_ifs; rfl

@[simp, grind =] theorem ex2Func_of_zero_lt {x : ℝ} (hx : 0 < x) : ex2Func x = 1 := by
  rw [ex2Func_def]; split_ifs with h; exacts [absurd h (not_le.mpr hx), rfl]

/-- Uniform six-point stencil nodes `x_i = (-5/2 + i) * h` centered at `x = 0`. -/
noncomputable def ex2Nodes (h : ℝ) (i : ℕ) : ℝ := (-5 / 2 + (i : ℝ)) * h

theorem ex2Nodes_def (h : ℝ) (i : ℕ) : ex2Nodes h i = (-5 / 2 + (i : ℝ)) * h := by rfl

@[simp, grind =] theorem ex2Nodes_apply (h : ℝ) (i : ℕ) :
    ex2Nodes h i = (-5 / 2 + (i : ℝ)) * h := by rfl

/-- Extrapolation target point `x_* = -(7/2) * h`. -/
noncomputable def ex2Target (h : ℝ) : ℝ := -(7 / 2) * h

theorem ex2Target_def (h : ℝ) : ex2Target h = -(7 / 2) * h := by rfl

@[simp, grind =] theorem ex2Target_apply (h : ℝ) : ex2Target h = -(7 / 2) * h := by rfl

/-- Nodal evaluations `u_i = ex2Func (ex2Nodes h i)`. -/
noncomputable def ex2Data (h : ℝ) (i : ℕ) : ℝ := ex2Func (ex2Nodes h i)

theorem ex2Data_def (h : ℝ) (i : ℕ) : ex2Data h i = ex2Func (ex2Nodes h i) := by rfl

@[simp, grind =] theorem ex2Data_apply (h : ℝ) (i : ℕ) :
    ex2Data h i = ex2Func (ex2Nodes h i) := by rfl

/-- Unregularized improved weights (`r = 5, r₀ = 1, d = 3`) for Example 2. -/
noncomputable def ex2WeightsIW (h ε : ℝ) (k : ℕ) : ℝ :=
  let IS1 := minSubSmoothInd (ex2Nodes h) (ex2Data h) 5 1 1
  let Ik := globalSmoothInd (ex2Nodes h) (ex2Data h) 5 (ex2Target h) k
  let I5 := globalSmoothInd (ex2Nodes h) (ex2Data h) 5 (ex2Target h) 5
  iwWeight (iwRho (iwSigma IS1 Ik ε) (iwTau Ik I5) 3)

theorem ex2WeightsIW_def (h ε : ℝ) (k : ℕ) :
    ex2WeightsIW h ε k =
      iwWeight (iwRho
        (iwSigma (minSubSmoothInd (ex2Nodes h) (ex2Data h) 5 1 1)
          (globalSmoothInd (ex2Nodes h) (ex2Data h) 5 (ex2Target h) k) ε)
        (iwTau (globalSmoothInd (ex2Nodes h) (ex2Data h) 5 (ex2Target h) k)
          (globalSmoothInd (ex2Nodes h) (ex2Data h) 5 (ex2Target h) 5)) 3) := by rfl

/-- Regularized improved weights (`r = 5, r₀ = 1, d = 3`) with parameter `β` for Example 2. -/
noncomputable def ex2WeightsBeta (h β : ℝ) (k : ℕ) : ℝ :=
  let IS1 := minSubSmoothInd (ex2Nodes h) (ex2Data h) 5 1 1
  let Ik := globalSmoothInd (ex2Nodes h) (ex2Data h) 5 (ex2Target h) k
  let I5 := globalSmoothInd (ex2Nodes h) (ex2Data h) 5 (ex2Target h) 5
  iwWeight (iwRho (iwSigmaBeta IS1 Ik β) (iwTau Ik I5) 3)

theorem ex2WeightsBeta_def (h β : ℝ) (k : ℕ) :
    ex2WeightsBeta h β k =
      iwWeight (iwRho
        (iwSigmaBeta (minSubSmoothInd (ex2Nodes h) (ex2Data h) 5 1 1)
          (globalSmoothInd (ex2Nodes h) (ex2Data h) 5 (ex2Target h) k) β)
        (iwTau (globalSmoothInd (ex2Nodes h) (ex2Data h) 5 (ex2Target h) k)
          (globalSmoothInd (ex2Nodes h) (ex2Data h) 5 (ex2Target h) 5)) 3) := by rfl

/-- Strict monotonicity of `ex2Nodes h` for `0 < h`. -/
theorem ex2Nodes_strictMono {h : ℝ} (hh : 0 < h) : StrictMono (ex2Nodes h) := fun i j hij ↦ by
  simp only [ex2Nodes_apply]; nlinarith [show (i : ℝ) < (j : ℝ) from Nat.cast_lt.mpr hij]

/-- Nodes `i ≤ 2` lie on the left branch `x ≤ 0`. -/
theorem ex2Nodes_le_zero {h : ℝ} (hh : 0 < h) {i : ℕ} (hi : i ≤ 2) : ex2Nodes h i ≤ 0 := by
  simp only [ex2Nodes_apply]; nlinarith [show (i : ℝ) ≤ 2 from by exact_mod_cast hi]

/-- Nodes `3 ≤ i` lie strictly on the right branch `0 < x`. -/
theorem zero_lt_ex2Nodes {h : ℝ} (hh : 0 < h) {i : ℕ} (hi : 3 ≤ i) : 0 < ex2Nodes h i := by
  simp only [ex2Nodes_apply]; nlinarith [show (3 : ℝ) ≤ (i : ℝ) from by exact_mod_cast hi]

/-- Nodal data for `i ≤ 2` evaluates `Real.sin`. -/
theorem ex2Data_of_le_two {h : ℝ} (hh : 0 < h) {i : ℕ} (hi : i ≤ 2) :
    ex2Data h i = Real.sin (ex2Nodes h i) := by
  rw [ex2Data_apply, ex2Func_of_le_zero (ex2Nodes_le_zero hh hi)]

/-- Nodal data for `3 ≤ i` equals `1`. -/
theorem ex2Data_of_three_le {h : ℝ} (hh : 0 < h) {i : ℕ} (hi : 3 ≤ i) : ex2Data h i = 1 := by
  rw [ex2Data_apply, ex2Func_of_zero_lt (zero_lt_ex2Nodes hh hi)]

/-- Exact target value `ex2Func (ex2Target h) = Real.sin (ex2Target h)` for `0 < h`. -/
theorem ex2Func_ex2Target {h : ℝ} (hh : 0 < h) :
    ex2Func (ex2Target h) = Real.sin (ex2Target h) := by
  rw [ex2Func_of_le_zero (by simp only [ex2Target_apply]; linarith)]

/-- Greedy stencils select the leftmost `k + 1` nodes `Finset.Icc 0 k`. -/
theorem ex2_greedyStencil_eq {h : ℝ} (hh : 0 < h) {k : ℕ} (hk : k ≤ 5) :
    greedyStencil (ex2Nodes h) 5 (ex2Target h) k = Finset.Icc 0 k := by
  refine greedyStencil_of_lt_zero ((ex2Nodes_strictMono hh).strictMonoOn _) ?_ k hk
  simp only [ex2Nodes_apply, ex2Target_apply]; linarith

/-- Greedy leftmost index equals `0` for all `k ≤ 5`. -/
theorem ex2_greedyLeft_eq {h : ℝ} (hh : 0 < h) {k : ℕ} (hk : k ≤ 5) :
    greedyLeft (ex2Nodes h) 5 (ex2Target h) k = 0 := by
  refine greedyLeft_of_lt_zero ((ex2Nodes_strictMono hh).strictMonoOn _) ?_ hk
  simp only [ex2Nodes_apply, ex2Target_apply]; linarith

/-- The minimum substencil smoothness indicator `IS_1` vanishes identically for `0 < h` because
the right substencil `{3, 4}` takes constant value `1`. -/
theorem ex2_minSubSmoothInd_eq_zero {h : ℝ} (hh : 0 < h) (r0 : ℕ) :
    minSubSmoothInd (ex2Nodes h) (ex2Data h) 5 r0 1 = 0 := by
  refine le_antisymm ?_ (minSubSmoothInd_nonneg _ 5 r0 1
    ((ex2Nodes_strictMono hh).monotone (by decide))
    ((ex2Nodes_strictMono hh).monotone (by decide)))
  refine (minSubSmoothInd_le (ex2Nodes h) (ex2Data h) (by decide) (j := 3) (by decide)).trans ?_
  have hx_inj : Set.InjOn (ex2Nodes h) (Finset.Icc 3 (3 + 1)) :=
    (ex2Nodes_strictMono hh).injective.injOn
  have hu : ∀ j ∈ Finset.Icc 3 (3 + 1), ex2Data h j = 1 := fun j hj ↦
    ex2Data_of_three_le hh (Finset.mem_Icc.mp hj).1
  rw [subSmoothInd_def, extrapPoly_const hx_inj hu, jiangShuInd_const]

private noncomputable def zeroQuadPoly (A B D : ℝ) : ℝ[X] :=
  Polynomial.C A + Polynomial.C B * Polynomial.X + Polynomial.C D * Polynomial.X ^ 2

private lemma zeroQuadPoly_eval (A B D x : ℝ) :
    (zeroQuadPoly A B D).eval x = A + B * x + D * x ^ 2 := by simp [zeroQuadPoly]

private lemma zeroQuadPoly_natDegree_le_two (A B D : ℝ) :
    (zeroQuadPoly A B D).natDegree ≤ 2 := by dsimp [zeroQuadPoly]; compute_degree!

private lemma zeroQuadPoly_linear_natDegree_le_one (A B : ℝ) :
    (zeroQuadPoly A B 0).natDegree ≤ 1 := by
  simp only [zeroQuadPoly, map_zero, zero_mul, add_zero]; compute_degree!

private lemma zeroQuadPoly_deriv1 (A B D : ℝ) :
    Polynomial.derivative (zeroQuadPoly A B D) =
      Polynomial.C B + Polynomial.C (2 * D) * Polynomial.X := by
  dsimp [zeroQuadPoly]
  simp only [Polynomial.derivative_add, Polynomial.derivative_C, zero_add,
    Polynomial.derivative_C_mul, Polynomial.derivative_X, mul_one, Polynomial.derivative_pow,
    Nat.cast_ofNat, map_mul, map_ofNat]
  ring

private lemma zeroQuadPoly_deriv2 (A B D : ℝ) :
    Polynomial.derivative^[2] (zeroQuadPoly A B D) = Polynomial.C (2 * D) := by
  rw [Function.iterate_succ_apply', Function.iterate_one, zeroQuadPoly_deriv1]; simp

private lemma jiangShuInd_zeroQuadPoly_two (h A B D : ℝ) :
    jiangShuInd 5 (-(5 / 2) * h) ((5 / 2) * h) h (zeroQuadPoly A B D) 2 =
      h ^ 2 * B ^ 2 + (37 / 3) * h ^ 4 * D ^ 2 := by
  rw [jiangShuInd_def, show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide,
    Finset.sum_pair (by decide)]
  simp only [Nat.mul_one, Nat.add_one_sub_one, pow_one, Function.iterate_one,
    zeroQuadPoly_deriv1, zeroQuadPoly_deriv2]
  have hint1 : ∫ t in (-(5 / 2) * h)..((5 / 2) * h),
      h * ((Polynomial.C B + Polynomial.C (2 * D) * Polynomial.X).eval t) ^ 2 =
      5 * h ^ 2 * B ^ 2 + (125 / 3) * h ^ 4 * D ^ 2 := by
    let F : ℝ → ℝ := fun t ↦ h * (B ^ 2 * t + 2 * B * D * t ^ 2 + (4 / 3) * D ^ 2 * t ^ 3)
    have hF : ∀ t ∈ Set.uIcc (-(5 / 2) * h) ((5 / 2) * h),
        HasDerivAt F (h * ((Polynomial.C B +
          Polynomial.C (2 * D) * Polynomial.X).eval t) ^ 2) t := by
      intro t _
      have hd1 : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
      have hd2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by convert hd1.pow 2 using 1; ring
      have hd3 : HasDerivAt (fun s : ℝ ↦ s ^ 3) (3 * t ^ 2) t := by convert hd1.pow 3 using 1; ring
      convert (((hd1.const_mul (B ^ 2)).add (hd2.const_mul (2 * B * D))).add
        (hd3.const_mul ((4 / 3) * D ^ 2))).const_mul h using 1
      simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF ((by fun_prop : Continuous fun t : ℝ ↦
      h * ((Polynomial.C B + Polynomial.C (2 * D) * Polynomial.X).eval t) ^ 2
      ).intervalIntegrable (-(5 / 2) * h) ((5 / 2) * h))]
    dsimp [F]; ring
  have hint2 : ∫ t in (-(5 / 2) * h)..((5 / 2) * h),
      h ^ (2 * 2 - 1) * ((Polynomial.C (2 * D)).eval t) ^ 2 = 20 * h ^ 4 * D ^ 2 := by
    simp only [Polynomial.eval_C, intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [hint1, hint2]; ring

private lemma jiangShuInd_zeroQuadPoly_one (h A B : ℝ) :
    jiangShuInd 5 (-(5 / 2) * h) ((5 / 2) * h) h (zeroQuadPoly A B 0) 1 = h ^ 2 * B ^ 2 := by
  rw [jiangShuInd_def]
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.mul_one, Nat.add_one_sub_one, pow_one,
    Function.iterate_one, zeroQuadPoly_deriv1, mul_zero, map_zero, zero_mul, add_zero,
    Polynomial.eval_C, intervalIntegral.integral_const, smul_eq_mul]
  ring

private lemma ex2_nodes_endpoints (h : ℝ) :
    ex2Nodes h 0 = -(5 / 2) * h ∧ ex2Nodes h 5 = (5 / 2) * h ∧
      ex2Nodes h 1 - ex2Nodes h 0 = h := by
  simp only [ex2Nodes_apply]; constructor <;> [ring; constructor <;> ring]

private lemma sin_diff_slope_bounds {a b : ℝ} (hab : a < b) (ha : -1 ≤ a) (hb : b ≤ 0) :
    1 / 2 ≤ (Real.sin b - Real.sin a) / (b - a) ∧
      (Real.sin b - Real.sin a) / (b - a) ≤ 1 := by
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos hab
    Real.continuous_sin.continuousOn (fun x _ ↦ Real.hasDerivAt_sin x)
  rw [← hslope]
  have hcos_lb : 1 / 2 ≤ Real.cos ξ := by
    have hξ_sq : ξ ^ 2 ≤ 1 := by
      have : -1 ≤ ξ ∧ ξ ≤ 0 := ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
      nlinarith
    linarith [Real.one_sub_sq_div_two_le_cos (x := ξ)]
  exact ⟨hcos_lb, Real.cos_le_one ξ⟩

private lemma abs_step_diff_le {f f' : ℝ → ℝ} {a h K : ℝ} (hh : 0 < h)
    (hf : ∀ s : ℝ, HasDerivAt f (f' s) s) (hK : ∀ s : ℝ, |f' s| ≤ K) :
    |f (a + h) - f a| ≤ K * h := by
  obtain ⟨ξ, _, hslope⟩ := exists_hasDerivAt_eq_slope f f' (by linarith : a < a + h)
    (fun s _ ↦ (hf s).continuousAt.continuousWithinAt) (fun s _ ↦ hf s)
  have hdiff : f (a + h) - f a = f' ξ * h := by rw [hslope]; field_simp [hh.ne']; ring
  rw [hdiff, abs_mul, abs_of_pos hh]
  exact mul_le_mul_of_nonneg_right (hK ξ) hh.le

private lemma hasDerivAt_sin_add (c s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ Real.sin (r + c)) (Real.cos (s + c)) s := by
  simpa [Function.comp_def] using
    (Real.hasDerivAt_sin (s + c)).comp s ((hasDerivAt_id s).add_const c)

private lemma hasDerivAt_cos_add (c s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ Real.cos (r + c)) (-Real.sin (s + c)) s := by
  simpa [Function.comp_def] using
    (Real.hasDerivAt_cos (s + c)).comp s ((hasDerivAt_id s).add_const c)

private lemma abs_sin_second_diff_le (t : ℝ) {h : ℝ} (hh : 0 < h) :
    |Real.sin (t + 2 * h) - 2 * Real.sin (t + h) + Real.sin t| ≤ h ^ 2 := by
  have hle := abs_step_diff_le (f := fun s ↦ Real.sin (s + h) - Real.sin s)
    (f' := fun s ↦ Real.cos (s + h) - Real.cos s) (a := t) (K := h) hh
    (fun s ↦ (hasDerivAt_sin_add h s).sub (Real.hasDerivAt_sin s))
    (fun s ↦ (Real.abs_cos_sub_cos_le (s + h) s).trans_eq
      (by rw [add_sub_cancel_left, abs_of_pos hh]))
  refine le_trans (le_of_eq ?_) (hle.trans_eq (sq h).symm)
  congr 1; rw [show t + h + h = t + 2 * h by ring]; ring

private lemma abs_cos_second_diff_le (t : ℝ) {h : ℝ} (hh : 0 < h) :
    |Real.cos (t + 2 * h) - 2 * Real.cos (t + h) + Real.cos t| ≤ h ^ 2 := by
  have hle := abs_step_diff_le (f := fun s ↦ Real.cos (s + h) - Real.cos s)
    (f' := fun s ↦ -Real.sin (s + h) - (-Real.sin s)) (a := t) (K := h) hh
    (fun s ↦ (hasDerivAt_cos_add h s).sub (Real.hasDerivAt_cos s))
    (fun s ↦ by
      rw [show -Real.sin (s + h) - -Real.sin s = -(Real.sin (s + h) - Real.sin s) by ring, abs_neg]
      exact (Real.abs_sin_sub_sin_le (s + h) s).trans_eq
        (by rw [add_sub_cancel_left, abs_of_pos hh]))
  refine le_trans (le_of_eq ?_) (hle.trans_eq (sq h).symm)
  congr 1; rw [show t + h + h = t + 2 * h by ring]; ring

private lemma abs_sin_third_diff_le (t : ℝ) {h : ℝ} (hh : 0 < h) :
    |Real.sin (t + 3 * h) - 3 * Real.sin (t + 2 * h) + 3 * Real.sin (t + h) - Real.sin t| ≤
      h ^ 3 := by
  have hle := abs_step_diff_le
    (f := fun s ↦ Real.sin (s + 2 * h) - 2 * Real.sin (s + h) + Real.sin s)
    (f' := fun s ↦ Real.cos (s + 2 * h) - 2 * Real.cos (s + h) + Real.cos s)
    (a := t) (K := h ^ 2) hh
    (fun s ↦ ((hasDerivAt_sin_add (2 * h) s).sub
      ((hasDerivAt_sin_add h s).const_mul 2)).add (Real.hasDerivAt_sin s))
    (fun s ↦ abs_cos_second_diff_le s hh)
  refine le_trans (le_of_eq ?_) (hle.trans_eq (by ring))
  congr 1; rw [show t + h + 2 * h = t + 3 * h by ring, show t + h + h = t + 2 * h by ring]; ring

/-- Smooth-regime global smoothness indicator bounds `(1 / 20) * h ^ 2 ≤ I_k ≤ 5 * h ^ 2` for
`k ∈ {1, 2}` and `0 < h ≤ 1 / 10`. -/
theorem ex2_globalSmoothInd_smooth_bounds {h : ℝ} (hh : 0 < h) (hh10 : h ≤ 1 / 10)
    {k : ℕ} (hk : k ∈ ({1, 2} : Finset ℕ)) :
    (1 / 20) * h ^ 2 ≤ globalSmoothInd (ex2Nodes h) (ex2Data h) 5 (ex2Target h) k ∧
      globalSmoothInd (ex2Nodes h) (ex2Data h) 5 (ex2Target h) k ≤ 5 * h ^ 2 := by
  obtain ⟨hx0, hx5, hstep⟩ := ex2_nodes_endpoints h
  have hslope1 : 1 / 2 ≤ (ex2Data h 1 - ex2Data h 0) / h ∧
      (ex2Data h 1 - ex2Data h 0) / h ≤ 1 := by
    rw [ex2Data_of_le_two hh (i := 1) (by decide), ex2Data_of_le_two hh (i := 0) (by decide)]
    simpa only [hstep] using sin_diff_slope_bounds (ex2Nodes_strictMono hh Nat.zero_lt_one)
      (by simp only [ex2Nodes_apply]; linarith) (ex2Nodes_le_zero hh (i := 1) (by decide))
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl
  · let B : ℝ := (ex2Data h 1 - ex2Data h 0) / h
    let A : ℝ := ex2Data h 0 - B * ex2Nodes h 0
    have hp1 : extrapPoly (ex2Nodes h) (ex2Data h) 0 1 = zeroQuadPoly A B 0 := by
      have hx_inj : Set.InjOn (ex2Nodes h) (Finset.Icc 0 1) :=
        (ex2Nodes_strictMono hh).injective.injOn
      have hcongr : extrapPoly (ex2Nodes h) (ex2Data h) 0 1 =
          extrapPoly (ex2Nodes h) (fun m ↦ (zeroQuadPoly A B 0).eval (ex2Nodes h m)) 0 1 := by
        rw [extrapPoly_def, extrapPoly_def]
        refine Lagrange.interpolate_eq_of_values_eq_on _ _ fun m hm ↦ ?_
        have := Finset.mem_Icc.mp hm
        rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl <;>
          simp only [zeroQuadPoly_eval, zero_mul, add_zero, A, B, ex2Nodes_apply] <;>
          field_simp [hh.ne'] <;> ring
      rw [hcongr]
      exact extrapPoly_eq_of_natDegree_le hx_inj (zeroQuadPoly_linear_natDegree_le_one A B)
    rw [globalSmoothInd_def, ex2_greedyLeft_eq hh (by decide), hstep, hx0, hx5, hp1,
      jiangShuInd_zeroQuadPoly_one]
    have hB_sq : 1 / 4 ≤ B ^ 2 ∧ B ^ 2 ≤ 1 :=
      ⟨by nlinarith [hslope1.1], by nlinarith [hslope1.1, hslope1.2]⟩
    constructor <;> nlinarith [sq_nonneg h, hB_sq.1, hB_sq.2]
  · have hlb : (1 / 20) * h ^ 2 ≤ globalSmoothInd (ex2Nodes h) (ex2Data h) 5 (ex2Target h) 2 := by
      rw [globalSmoothInd_def, ex2_greedyLeft_eq hh (by decide), hstep, hx0, hx5]
      have hge := jiangShuInd_ge_sq_diff 5 (m := 2) (by decide) (by decide) hh
        (a := -(5 / 2) * h) (b := (5 / 2) * h) (u := ex2Nodes h 0)
        (by simp [ex2Nodes_apply]; linarith) (by simp [ex2Nodes_apply]; linarith)
        (extrapPoly (ex2Nodes h) (ex2Data h) 0 2)
      have hx_inj : Set.InjOn (ex2Nodes h) (Finset.Icc 0 (0 + 2)) :=
        (ex2Nodes_strictMono hh).injective.injOn
      have hx0h : ex2Nodes h 0 + h = ex2Nodes h 1 := by simp [ex2Nodes_apply]; ring
      have hp0 : (extrapPoly (ex2Nodes h) (ex2Data h) 0 2).eval (ex2Nodes h 0) = ex2Data h 0 :=
        eval_extrapPoly_node hx_inj (by decide)
      have hp1 : (extrapPoly (ex2Nodes h) (ex2Data h) 0 2).eval (ex2Nodes h 1) = ex2Data h 1 :=
        eval_extrapPoly_node hx_inj (by decide)
      rw [hx0h, hp0, hp1] at hge
      have hdiff_lb : (1 / 2) * h ≤ ex2Data h 1 - ex2Data h 0 := by
        have := mul_le_mul_of_nonneg_right hslope1.1 hh.le
        rwa [div_mul_cancel₀ _ hh.ne'] at this
      have hsq : ((1 / 2) * h) ^ 2 ≤ (ex2Data h 1 - ex2Data h 0) ^ 2 := by
        nlinarith [sq_nonneg ((ex2Data h 1 - ex2Data h 0) - (1 / 2) * h), hh.le]
      nlinarith
    let D : ℝ := (ex2Data h 2 - 2 * ex2Data h 1 + ex2Data h 0) / (2 * h ^ 2)
    let B : ℝ := (ex2Data h 2 - ex2Data h 0) / (2 * h) - 2 * D * ex2Nodes h 1
    let A : ℝ := ex2Data h 1 - B * ex2Nodes h 1 - D * (ex2Nodes h 1) ^ 2
    have hp2 : extrapPoly (ex2Nodes h) (ex2Data h) 0 2 = zeroQuadPoly A B D := by
      have hx_inj : Set.InjOn (ex2Nodes h) (Finset.Icc 0 2) :=
        (ex2Nodes_strictMono hh).injective.injOn
      have hcongr : extrapPoly (ex2Nodes h) (ex2Data h) 0 2 =
          extrapPoly (ex2Nodes h) (fun m ↦ (zeroQuadPoly A B D).eval (ex2Nodes h m)) 0 2 := by
        rw [extrapPoly_def, extrapPoly_def]
        refine Lagrange.interpolate_eq_of_values_eq_on _ _ fun m hm ↦ ?_
        have := Finset.mem_Icc.mp hm
        rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl <;>
          simp only [zeroQuadPoly_eval, A, B, D, ex2Nodes_apply] <;>
          field_simp [hh.ne'] <;> ring
      rw [hcongr]
      exact extrapPoly_eq_of_natDegree_le hx_inj (zeroQuadPoly_natDegree_le_two A B D)
    have hD_abs : |D| ≤ 1 / 2 := by
      have h2diff : |ex2Data h 2 - 2 * ex2Data h 1 + ex2Data h 0| ≤ h ^ 2 := by
        rw [ex2Data_of_le_two hh (i := 2) le_rfl, ex2Data_of_le_two hh (i := 1) (by decide),
          ex2Data_of_le_two hh (i := 0) (by decide),
          show ex2Nodes h 1 = ex2Nodes h 0 + h by simp [ex2Nodes_apply]; ring,
          show ex2Nodes h 2 = ex2Nodes h 0 + 2 * h by simp [ex2Nodes_apply]; ring]
        exact abs_sin_second_diff_le (ex2Nodes h 0) hh
      dsimp [D]
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * h ^ 2), div_le_iff₀ (by positivity)]
      linarith
    have hB_abs : |B| ≤ 2 := by
      have h1diff : |ex2Data h 2 - ex2Data h 0| ≤ 2 * h := by
        rw [ex2Data_of_le_two hh (i := 2) le_rfl, ex2Data_of_le_two hh (i := 0) (by decide)]
        refine (Real.abs_sin_sub_sin_le _ _).trans_eq ?_
        rw [show ex2Nodes h 2 - ex2Nodes h 0 = 2 * h by simp [ex2Nodes_apply]; ring,
          abs_of_pos (by positivity)]
      have hterm1 : |(ex2Data h 2 - ex2Data h 0) / (2 * h)| ≤ 1 := by
        rw [abs_div, abs_of_pos (by positivity : 0 < 2 * h), div_le_one (by positivity)]
        exact h1diff
      have hterm2 : |2 * D * ex2Nodes h 1| ≤ 1 := by
        rw [abs_mul, abs_mul, abs_of_pos zero_lt_two,
          show |ex2Nodes h 1| = (3 / 2) * h by
            simp only [ex2Nodes_apply, Nat.cast_one]
            rw [abs_of_nonpos (by nlinarith)]; ring]
        nlinarith [abs_nonneg D]
      exact (abs_sub _ _).trans (by linarith)
    have hub : globalSmoothInd (ex2Nodes h) (ex2Data h) 5 (ex2Target h) 2 ≤ 5 * h ^ 2 := by
      rw [globalSmoothInd_def, ex2_greedyLeft_eq hh (by decide), hstep, hx0, hx5, hp2,
        jiangShuInd_zeroQuadPoly_two]
      have hB_sq : B ^ 2 ≤ 4 := by nlinarith [sq_abs B, abs_nonneg B]
      have hD_sq : D ^ 2 ≤ 1 / 4 := by nlinarith [sq_abs D, abs_nonneg D]
      have hh2 : h ^ 2 ≤ 1 / 100 := by nlinarith
      have h4 : h ^ 4 ≤ (1 / 100) * h ^ 2 := by nlinarith [sq_nonneg h]
      nlinarith [sq_nonneg h, pow_nonneg hh.le 4]
    exact ⟨hlb, hub⟩

/-- Any global smoothness indicator `I_k` with `3 ≤ k ≤ 5` crosses the jump at `x = 0` and
satisfies `1 / 5 ≤ I_k` for `0 < h ≤ 1`. -/
theorem ex2_globalSmoothInd_jump_ge {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) {k : ℕ}
    (hk3 : 3 ≤ k) (hk5 : k ≤ 5) :
    1 / 5 ≤ globalSmoothInd (ex2Nodes h) (ex2Data h) 5 (ex2Target h) k := by
  obtain ⟨hx0, hx5, hstep⟩ := ex2_nodes_endpoints h
  rw [globalSmoothInd_def, ex2_greedyLeft_eq hh hk5, hstep, hx0, hx5]
  have hge := jiangShuInd_ge_sq_diff 5 (by decide) (by omega : 1 ≤ k) hh
    (a := -(5 / 2) * h) (b := (5 / 2) * h) (u := ex2Nodes h 2)
    (by simp [ex2Nodes_apply]; linarith) (by simp [ex2Nodes_apply]; linarith)
    (extrapPoly (ex2Nodes h) (ex2Data h) 0 k)
  have hx_inj : Set.InjOn (ex2Nodes h) (Finset.Icc 0 (0 + k)) :=
    (ex2Nodes_strictMono hh).injective.injOn
  have hx2h : ex2Nodes h 2 + h = ex2Nodes h 3 := by simp [ex2Nodes_apply]; ring
  have hp2 : (extrapPoly (ex2Nodes h) (ex2Data h) 0 k).eval (ex2Nodes h 2) = ex2Data h 2 :=
    eval_extrapPoly_node hx_inj (Finset.mem_Icc.mpr ⟨Nat.zero_le 2, by omega⟩)
  have hp3 : (extrapPoly (ex2Nodes h) (ex2Data h) 0 k).eval (ex2Nodes h 3) = ex2Data h 3 :=
    eval_extrapPoly_node hx_inj (Finset.mem_Icc.mpr ⟨Nat.zero_le 3, by omega⟩)
  rw [hx2h, hp2, hp3, ex2Data_of_le_two hh (i := 2) le_rfl,
    ex2Data_of_three_le hh (i := 3) le_rfl] at hge
  have hsin_np : Real.sin (ex2Nodes h 2) ≤ 0 := by
    refine Real.sin_nonpos_of_nonpos_of_neg_pi_le (ex2Nodes_le_zero hh (i := 2) le_rfl) ?_
    have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    simp only [ex2Nodes_apply, Nat.cast_ofNat]
    linarith
  have hdiff_ge : (1 : ℝ) ≤ 1 - Real.sin (ex2Nodes h 2) := by linarith
  exact (by nlinarith : (1 : ℝ) / 5 ≤ (1 / (5 : ℝ)) * (1 - Real.sin (ex2Nodes h 2)) ^ 2).trans hge

private lemma ex2_data_abs_le_one (h : ℝ) (i : ℕ) : |ex2Data h i| ≤ 1 := by
  rw [ex2Data_apply, ex2Func_def]
  split_ifs <;> [exact Real.abs_sin_le_one _; norm_num]

/-- Extrapolation polynomial error bounds for `k = 0, 1, 2` and uniform Lebesgue-constant bound
across all `k ≤ 5` on Example 2 for `0 < h ≤ 1 / 10`. -/
theorem ex2_poly_errors {h : ℝ} (hh : 0 < h) (hh10 : h ≤ 1 / 10) :
    ((1 / 2) * h ≤
      (extrapPoly (ex2Nodes h) (ex2Data h) (greedyLeft (ex2Nodes h) 5 (ex2Target h) 0) 0).eval
        (ex2Target h) - ex2Func (ex2Target h) ∧
      |(extrapPoly (ex2Nodes h) (ex2Data h) (greedyLeft (ex2Nodes h) 5 (ex2Target h) 0) 0).eval
        (ex2Target h) - ex2Func (ex2Target h)| ≤ h) ∧
    |(extrapPoly (ex2Nodes h) (ex2Data h) (greedyLeft (ex2Nodes h) 5 (ex2Target h) 1) 1).eval
      (ex2Target h) - ex2Func (ex2Target h)| ≤ h ^ 2 ∧
    |(extrapPoly (ex2Nodes h) (ex2Data h) (greedyLeft (ex2Nodes h) 5 (ex2Target h) 2) 2).eval
      (ex2Target h) - ex2Func (ex2Target h)| ≤ h ^ 3 ∧
    ∀ k ≤ 5,
      |(extrapPoly (ex2Nodes h) (ex2Data h) (greedyLeft (ex2Nodes h) 5 (ex2Target h) k) k).eval
        (ex2Target h) - ex2Func (ex2Target h)| ≤
        (∑ m ∈ Finset.Icc 0 5, lebesgueConstUnif 0 m (-1)) * 1 + 1 := by
  have hx_unif : ∀ m, ex2Nodes h m = -(5 / 2) * h + (m : ℝ) * h := fun m ↦ by
    simp only [ex2Nodes_apply]; ring
  have htar : ex2Target h = -(5 / 2) * h + (-1 : ℝ) * h := by
    simp only [ex2Target_apply]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ex2_greedyLeft_eq hh (by decide), extrapPoly_zero, Polynomial.eval_C,
      ex2Data_of_le_two hh (i := 0) (by decide), ex2Func_ex2Target hh]
    have hslope := sin_diff_slope_bounds (a := ex2Target h) (b := ex2Nodes h 0)
      (by simp only [ex2Target_apply, ex2Nodes_apply]; linarith)
      (by simp only [ex2Target_apply]; linarith) (ex2Nodes_le_zero hh (i := 0) (by decide))
    have hdiff : ex2Nodes h 0 - ex2Target h = h := by
      simp only [ex2Nodes_apply, ex2Target_apply]; ring
    rw [hdiff] at hslope
    have hlb : (1 / 2) * h ≤ Real.sin (ex2Nodes h 0) - Real.sin (ex2Target h) := by
      have := mul_le_mul_of_nonneg_right hslope.1 hh.le
      rwa [div_mul_cancel₀ _ hh.ne'] at this
    exact ⟨hlb, (Real.abs_sin_sub_sin_le _ _).trans_eq (by rw [hdiff, abs_of_pos hh])⟩
  · rw [ex2_greedyLeft_eq hh (by decide), htar, eval_extrapPoly_unif_eq hh.ne' hx_unif 0 1,
      show Finset.Icc 0 1 = ({0, 1} : Finset ℕ) by decide, Finset.sum_pair (by decide),
      lagrangeUnifWeight_def, lagrangeUnifWeight_def,
      show (Finset.Icc 0 1).erase 0 = {1} by decide,
      show (Finset.Icc 0 1).erase 1 = {0} by decide,
      Finset.prod_singleton, Finset.prod_singleton]
    have hw0 : ((-1 : ℝ) - (1 : ℕ)) / ((0 : ℕ) - (1 : ℕ)) = 2 := by norm_num
    have hw1 : ((-1 : ℝ) - (0 : ℕ)) / ((1 : ℕ) - (0 : ℕ)) = -1 := by norm_num
    rw [hw0, hw1, ← htar, ex2Data_of_le_two hh (i := 0) (by decide),
      ex2Data_of_le_two hh (i := 1) (by decide), ex2Func_ex2Target hh,
      show ex2Nodes h 0 = ex2Target h + h by simp [ex2Nodes_apply, ex2Target_apply]; ring,
      show ex2Nodes h 1 = ex2Target h + 2 * h by simp [ex2Nodes_apply, ex2Target_apply]; ring,
      show Real.sin (ex2Target h + h) * 2 + Real.sin (ex2Target h + 2 * h) * -1 -
        Real.sin (ex2Target h) = -(Real.sin (ex2Target h + 2 * h) -
          2 * Real.sin (ex2Target h + h) + Real.sin (ex2Target h)) by ring,
      abs_neg]
    exact abs_sin_second_diff_le (ex2Target h) hh
  · rw [ex2_greedyLeft_eq hh (by decide), htar, eval_extrapPoly_unif_eq hh.ne' hx_unif 0 2,
      show Finset.Icc 0 2 = insert 0 {1, 2} by decide, Finset.sum_insert (by decide),
      Finset.sum_pair (by decide), lagrangeUnifWeight_def, lagrangeUnifWeight_def,
      lagrangeUnifWeight_def, show (Finset.Icc 0 2).erase 0 = {1, 2} by decide,
      show (Finset.Icc 0 2).erase 1 = {0, 2} by decide,
      show (Finset.Icc 0 2).erase 2 = {0, 1} by decide,
      Finset.prod_pair (by decide), Finset.prod_pair (by decide), Finset.prod_pair (by decide)]
    have hw0 : (((-1 : ℝ) - (1 : ℕ)) / ((0 : ℕ) - (1 : ℕ))) *
        (((-1 : ℝ) - (2 : ℕ)) / ((0 : ℕ) - (2 : ℕ))) = 3 := by norm_num
    have hw1 : (((-1 : ℝ) - (0 : ℕ)) / ((1 : ℕ) - (0 : ℕ))) *
        (((-1 : ℝ) - (2 : ℕ)) / ((1 : ℕ) - (2 : ℕ))) = -3 := by norm_num
    have hw2 : (((-1 : ℝ) - (0 : ℕ)) / ((2 : ℕ) - (0 : ℕ))) *
        (((-1 : ℝ) - (1 : ℕ)) / ((2 : ℕ) - (1 : ℕ))) = 1 := by norm_num
    rw [hw0, hw1, hw2, ← htar, ex2Data_of_le_two hh (i := 0) (by decide),
      ex2Data_of_le_two hh (i := 1) (by decide), ex2Data_of_le_two hh (i := 2) le_rfl,
      ex2Func_ex2Target hh,
      show ex2Nodes h 0 = ex2Target h + h by simp [ex2Nodes_apply, ex2Target_apply]; ring,
      show ex2Nodes h 1 = ex2Target h + 2 * h by simp [ex2Nodes_apply, ex2Target_apply]; ring,
      show ex2Nodes h 2 = ex2Target h + 3 * h by simp [ex2Nodes_apply, ex2Target_apply]; ring,
      show Real.sin (ex2Target h + h) * 3 + (Real.sin (ex2Target h + 2 * h) * -3 +
        Real.sin (ex2Target h + 3 * h) * 1) - Real.sin (ex2Target h) =
        Real.sin (ex2Target h + 3 * h) - 3 * Real.sin (ex2Target h + 2 * h) +
          3 * Real.sin (ex2Target h + h) - Real.sin (ex2Target h) by ring]
    exact abs_sin_third_diff_le (ex2Target h) hh
  · intro k hk
    rw [ex2_greedyLeft_eq hh hk, htar]
    have heval := abs_eval_extrapPoly_unif_le (α := -1) hh.ne' hx_unif 0 k
      fun i _ ↦ ex2_data_abs_le_one h i
    have hLk : lebesgueConstUnif 0 k (-1) ≤ ∑ m ∈ Finset.Icc 0 5, lebesgueConstUnif 0 m (-1) :=
      Finset.single_le_sum (fun m _ ↦ lebesgueConstUnif_nonneg 0 m (-1))
        (Finset.mem_Icc.mpr ⟨Nat.zero_le k, hk⟩)
    have htrue : |ex2Func (-(5 / 2) * h + (-1 : ℝ) * h)| ≤ 1 := by
      rw [← htar, ex2Func_ex2Target hh]; exact Real.abs_sin_le_one _
    exact (abs_sub _ _).trans (by linarith [heval, htrue])

private lemma ex2_globalSmoothInd_nonneg {h : ℝ} (hh : 0 < h) (k : ℕ) :
    0 ≤ globalSmoothInd (ex2Nodes h) (ex2Data h) 5 (ex2Target h) k :=
  globalSmoothInd_nonneg _ 5 (ex2Target h) k
    ((ex2Nodes_strictMono hh).monotone (by decide))
    ((ex2Nodes_strictMono hh).monotone (by decide))

private lemma ex2_I5_ub {C₅ : ℝ}
    (hI5_top : ∀ {x u : ℕ → ℝ} {c h xStar M : ℝ}, 0 < h → (∀ m, x m = c + (m : ℝ) * h) →
      greedyLeft x 5 xStar 5 = 0 → 0 ≤ M → (∀ m ≤ 5, |u m| ≤ M) →
      globalSmoothInd x u 5 xStar 5 ≤ C₅ * M ^ 2) {h : ℝ} (hh : 0 < h) :
    globalSmoothInd (ex2Nodes h) (ex2Data h) 5 (ex2Target h) 5 ≤ C₅ := by
  have h := hI5_top (x := ex2Nodes h) (u := ex2Data h) (c := -(5 / 2) * h) (xStar := ex2Target h)
    hh (fun m ↦ by simp [ex2Nodes_apply]; ring) (ex2_greedyLeft_eq hh le_rfl) zero_le_one
    fun m _ ↦ ex2_data_abs_le_one h m
  simpa only [one_pow, mul_one] using h

private lemma iwSigma_zero_left {Ik ε : ℝ} (hIk : 0 ≤ Ik) (hε : 0 < ε) :
    (1 - iwSigma 0 Ik ε) / iwSigma 0 Ik ε = Ik / ε := by
  have hden : 0 < Ik + ε := by linarith
  have hσ : iwSigma 0 Ik ε = ε / (Ik + ε) := by
    rw [iwSigma_def, zero_add]; exact min_eq_left ((div_le_one hden).mpr (by linarith))
  rw [hσ]; field_simp [hden.ne', hε.ne']; ring

private lemma iwSigmaBeta_zero_left {Ik β : ℝ} (hIk : 0 ≤ Ik) (hβ : 0 < β) :
    (1 - iwSigmaBeta 0 Ik β) / iwSigmaBeta 0 Ik β = Ik / β := by
  have hden : 0 < Ik + β := by linarith
  rw [iwSigmaBeta_def, zero_add]; field_simp [hden.ne', hβ.ne']; ring

/-- Unregularized improved weights (`r = 5, r₀ = 1, d = 3`) degrade to first-order `Θ(h)`
accuracy on Example 2 for every `ε ∈ (0, h^3]`. -/
theorem ex2_iw_unreg_first_order :
    ∃ c₁ > 0, ∃ C₁ > 0, ∃ h₀ > 0, ∀ h ∈ Set.Ioo 0 h₀, ∀ ε ∈ Set.Ioc 0 (h ^ 3),
      c₁ * h ≤ |weightedExtrap (ex2Nodes h) (ex2Data h) 5 (ex2Target h) (ex2WeightsIW h ε) -
          ex2Func (ex2Target h)| ∧
        |weightedExtrap (ex2Nodes h) (ex2Data h) 5 (ex2Target h) (ex2WeightsIW h ε) -
          ex2Func (ex2Target h)| ≤ C₁ * h := by
  obtain ⟨C₅, hC₅, hI5_top⟩ := globalSmoothInd_top_le_const 5 (by decide)
  obtain ⟨M, hM_eq⟩ :
      ∃ M : ℝ, M = (∑ m ∈ Finset.Icc 0 5, lebesgueConstUnif 0 m (-1)) * 1 + 1 := ⟨_, rfl⟩
  have hM : 0 ≤ M := by
    rw [hM_eq]; exact add_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ ↦
      lebesgueConstUnif_nonneg _ _ _) zero_le_one) zero_le_one
  refine ⟨1 / 16, by norm_num, 3, by norm_num,
    min (1 / 32) (min (1 / (320000 * C₅)) (1 / (32 * (3750 * M * C₅ + 1)))),
    by positivity, ?_⟩
  intro h ⟨hh, hh_top⟩ ε ⟨hε, hε_hi⟩
  have hh32 : h ≤ 1 / 32 := hh_top.le.trans (min_le_left _ _)
  have hh10 : h ≤ 1 / 10 := hh32.trans (by norm_num)
  have hh1 : h ≤ 1 := hh32.trans (by norm_num)
  have hIS1 := ex2_minSubSmoothInd_eq_zero hh 1
  have hI5_ub := ex2_I5_ub hI5_top hh
  have hI5_pos : 0 < globalSmoothInd (ex2Nodes h) (ex2Data h) 5 (ex2Target h) 5 :=
    lt_of_lt_of_le (by norm_num) (ex2_globalSmoothInd_jump_ge hh hh1 (by decide) le_rfl)
  have hρ_all : ∀ k, 0 ≤ iwRho
      (iwSigma (minSubSmoothInd (ex2Nodes h) (ex2Data h) 5 1 1)
        (globalSmoothInd (ex2Nodes h) (ex2Data h) 5 (ex2Target h) k) ε)
      (iwTau (globalSmoothInd (ex2Nodes h) (ex2Data h) 5 (ex2Target h) k)
        (globalSmoothInd (ex2Nodes h) (ex2Data h) 5 (ex2Target h) 5)) 3 := fun k ↦ by
    rw [iwRho_def, hIS1, iwSigma_zero_left (ex2_globalSmoothInd_nonneg hh k) hε, iwTau_def]
    have := ex2_globalSmoothInd_nonneg hh k
    positivity
  have hω_all : ∀ k ∈ Finset.Icc 1 5, ex2WeightsIW h ε k ∈ Set.Icc 0 1 := fun k _ ↦ by
    rw [ex2WeightsIW_def]
    exact ⟨(iwWeight_mem_Ioc (hρ_all k)).1.le, (iwWeight_mem_Ioc (hρ_all k)).2⟩
  have hρ_lb_of : ∀ {k : ℕ} {L : ℝ}, 0 ≤ L →
      L ≤ globalSmoothInd (ex2Nodes h) (ex2Data h) 5 (ex2Target h) k →
      L ^ 4 / (C₅ * (h ^ 3) ^ 3) ≤
        iwRho (iwSigma (minSubSmoothInd (ex2Nodes h) (ex2Data h) 5 1 1)
          (globalSmoothInd (ex2Nodes h) (ex2Data h) 5 (ex2Target h) k) ε)
          (iwTau (globalSmoothInd (ex2Nodes h) (ex2Data h) 5 (ex2Target h) k)
            (globalSmoothInd (ex2Nodes h) (ex2Data h) 5 (ex2Target h) 5)) 3 := by
    intro k L hL0 hIk_lb
    set Ik := globalSmoothInd (ex2Nodes h) (ex2Data h) 5 (ex2Target h) k
    set I5 := globalSmoothInd (ex2Nodes h) (ex2Data h) 5 (ex2Target h) 5
    have hIk_nn : 0 ≤ Ik := hL0.trans hIk_lb
    rw [iwRho_def, hIS1, iwSigma_zero_left hIk_nn hε, iwTau_def,
      show (Ik / I5) * (Ik / ε) ^ 3 = (Ik * Ik ^ 3) / (I5 * ε ^ 3) by ring]
    exact div_le_div₀ (by positivity)
      ((by ring : L ^ 4 = L * L ^ 3).trans_le
        (mul_le_mul hIk_lb (pow_le_pow_left₀ hL0 hIk_lb 3) (by positivity) hIk_nn))
      (mul_pos hI5_pos (pow_pos hε 3))
      (mul_le_mul hI5_ub (pow_le_pow_left₀ hε.le hε_hi 3) (by positivity) hC₅.le)
  have hw_smooth : ∀ k ∈ ({1, 2} : Finset ℕ), ex2WeightsIW h ε k ≤ 1 / 2 := by
    intro k hk
    have hρ_lb : 1 / (160000 * C₅ * h) ≤
        iwRho (iwSigma (minSubSmoothInd (ex2Nodes h) (ex2Data h) 5 1 1)
          (globalSmoothInd (ex2Nodes h) (ex2Data h) 5 (ex2Target h) k) ε)
          (iwTau (globalSmoothInd (ex2Nodes h) (ex2Data h) 5 (ex2Target h) k)
            (globalSmoothInd (ex2Nodes h) (ex2Data h) 5 (ex2Target h) 5)) 3 := by
      refine le_trans ?_ (hρ_lb_of (by positivity) (ex2_globalSmoothInd_smooth_bounds hh hh10 hk).1)
      field_simp [hh.ne', hC₅.ne']; norm_num
    have hh_c : h ≤ 1 / (320000 * C₅) :=
      hh_top.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at hh_c
    have h1 : 1 ≤ 1 / (160000 * C₅ * h) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith [hh, hC₅]
    rw [ex2WeightsIW_def, iwWeight_def, div_le_iff₀ (by linarith [hρ_lb])]
    linarith
  have hw_jump : ∀ k ∈ Finset.Icc 3 5, ex2WeightsIW h ε k ≤ 625 * C₅ * h ^ 9 := by
    intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk3, hk5⟩
    have hρ_lb : 1 / (625 * C₅ * h ^ 9) ≤
        iwRho (iwSigma (minSubSmoothInd (ex2Nodes h) (ex2Data h) 5 1 1)
          (globalSmoothInd (ex2Nodes h) (ex2Data h) 5 (ex2Target h) k) ε)
          (iwTau (globalSmoothInd (ex2Nodes h) (ex2Data h) 5 (ex2Target h) k)
            (globalSmoothInd (ex2Nodes h) (ex2Data h) 5 (ex2Target h) 5)) 3 := by
      refine le_trans ?_ (hρ_lb_of (by norm_num) (ex2_globalSmoothInd_jump_ge hh hh1 hk3 hk5))
      field_simp [hh.ne', hC₅.ne']; norm_num
    rw [ex2WeightsIW_def, iwWeight_def]
    exact (one_div_le_one_div_of_le (by positivity) (by linarith)).trans_eq (one_div_one_div _)
  obtain ⟨⟨hp0_lb, hp0_abs⟩, hp1_abs, hp2_abs, hpM⟩ := ex2_poly_errors hh hh10
  let p : ℕ → ℝ := fun k ↦
    (extrapPoly (ex2Nodes h) (ex2Data h) (greedyLeft (ex2Nodes h) 5 (ex2Target h) k) k).eval
      (ex2Target h)
  let uTrue : ℝ := ex2Func (ex2Target h)
  have hM'_le : ∀ k ≤ 5, |p k - uTrue| ≤ M := fun k hk ↦ (hpM k hk).trans_eq hM_eq.symm
  have hrec5 := weightedExtrapRec_five_sub_two_le (by positivity : 0 ≤ 625 * C₅ * h ^ 9)
    hω_all hM'_le (hw_jump 3 (by decide)) (hw_jump 4 (by decide)) (hw_jump 5 (by decide))
  have hw1_mem := hω_all 1 (by decide)
  have hw2_mem := hω_all 2 (by decide)
  have hw1_le := hw_smooth 1 (by decide)
  have hw2_le := hw_smooth 2 (by decide)
  have hrec2_eq : weightedExtrapRec p (ex2WeightsIW h ε) 2 - uTrue =
      (1 - ex2WeightsIW h ε 2) * (1 - ex2WeightsIW h ε 1) * (p 0 - uTrue) +
        (1 - ex2WeightsIW h ε 2) * ex2WeightsIW h ε 1 * (p 1 - uTrue) +
        ex2WeightsIW h ε 2 * (p 2 - uTrue) := by
    rw [weightedExtrapRec_succ, weightedExtrapRec_succ, weightedExtrapRec_zero]; ring
  have ht1_lb : (1 / 8) * h ≤ (1 - ex2WeightsIW h ε 2) * (1 - ex2WeightsIW h ε 1) * (p 0 - uTrue) :=
    (by linarith : (1 / 8) * h = (1 / 4) * ((1 / 2) * h)).trans_le
      (mul_le_mul (by nlinarith [hw1_le, hw2_le]) hp0_lb (by positivity)
        (by nlinarith [hw1_le, hw2_le]))
  have ht2_abs :
      |(1 - ex2WeightsIW h ε 2) * ex2WeightsIW h ε 1 * (p 1 - uTrue)| ≤ (1 / 2) * h ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hw2_mem.2), abs_of_nonneg hw1_mem.1]
    exact mul_le_mul (by nlinarith [hw1_le, hw2_mem.1]) hp1_abs (abs_nonneg _) (by norm_num)
  have ht3_abs : |ex2WeightsIW h ε 2 * (p 2 - uTrue)| ≤ (1 / 2) * h ^ 3 := by
    rw [abs_mul, abs_of_nonneg hw2_mem.1]
    exact mul_le_mul hw2_le hp2_abs (abs_nonneg _) (by norm_num)
  have hh2_le : h ^ 2 ≤ (1 / 32) * h := (sq h).trans_le (mul_le_mul_of_nonneg_right hh32 hh.le)
  have hh3_le : h ^ 3 ≤ (1 / 1024) * h := (by ring : h ^ 3 = h * h ^ 2).trans_le
    ((mul_le_mul hh32 hh2_le (sq_nonneg h) (by norm_num)).trans_eq (by ring))
  have hrec2_lb : (3 / 32) * h ≤ weightedExtrapRec p (ex2WeightsIW h ε) 2 - uTrue := by
    rw [hrec2_eq]
    linarith [ht1_lb, (neg_abs_le _).trans' (neg_le_neg ht2_abs),
      (neg_abs_le _).trans' (neg_le_neg ht3_abs), hh2_le, hh3_le]
  have hrec2_ub : |weightedExtrapRec p (ex2WeightsIW h ε) 2 - uTrue| ≤ 2 * h := by
    rw [hrec2_eq]
    have ht1_abs : |(1 - ex2WeightsIW h ε 2) * (1 - ex2WeightsIW h ε 1) * (p 0 - uTrue)| ≤ h := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hw2_mem.2),
        abs_of_nonneg (sub_nonneg.mpr hw1_mem.2)]
      exact (mul_le_mul (by nlinarith [hw1_mem.1, hw1_mem.2, hw2_mem.1, hw2_mem.2])
        hp0_abs (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have := abs_add_le ((1 - ex2WeightsIW h ε 2) * (1 - ex2WeightsIW h ε 1) * (p 0 - uTrue))
      ((1 - ex2WeightsIW h ε 2) * ex2WeightsIW h ε 1 * (p 1 - uTrue))
    have := abs_add_le ((1 - ex2WeightsIW h ε 2) * (1 - ex2WeightsIW h ε 1) * (p 0 - uTrue) +
      (1 - ex2WeightsIW h ε 2) * ex2WeightsIW h ε 1 * (p 1 - uTrue))
      (ex2WeightsIW h ε 2 * (p 2 - uTrue))
    linarith [ht1_abs, ht2_abs, ht3_abs, hh2_le, hh3_le]
  have hh9_small : 6 * M * (625 * C₅ * h ^ 9) ≤ (1 / 32) * h := by
    have hh_c : h ≤ 1 / (32 * (3750 * M * C₅ + 1)) :=
      hh_top.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hh8 : h ^ 8 ≤ h := by
      rw [show (8 : ℕ) = 1 + 7 by rfl, pow_add, pow_one]
      exact mul_le_of_le_one_right hh.le (pow_le_one₀ hh.le hh1)
    rw [le_div_iff₀ (by positivity)] at hh_c
    have hcoeff : (3750 * M * C₅) * h ≤ 1 / 32 := by linarith [hh_c, hh]
    calc 6 * M * (625 * C₅ * h ^ 9) = (3750 * M * C₅) * h ^ 8 * h := by ring
      _ ≤ (3750 * M * C₅) * h * h :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh8 (by positivity)) hh.le
      _ ≤ (1 / 32) * h := mul_le_mul_of_nonneg_right hcoeff hh.le
  rw [weightedExtrap_def]
  change (1 / 16) * h ≤ |weightedExtrapRec p (ex2WeightsIW h ε) 5 - uTrue| ∧
    |weightedExtrapRec p (ex2WeightsIW h ε) 5 - uTrue| ≤ 3 * h
  change |weightedExtrapRec p (ex2WeightsIW h ε) 5 -
      weightedExtrapRec p (ex2WeightsIW h ε) 2| ≤ 6 * M * (625 * C₅ * h ^ 9) at hrec5
  have h52_lb : -(6 * M * (625 * C₅ * h ^ 9)) ≤
      weightedExtrapRec p (ex2WeightsIW h ε) 5 - weightedExtrapRec p (ex2WeightsIW h ε) 2 :=
    (neg_abs_le _).trans' (neg_le_neg hrec5)
  have hsplit : weightedExtrapRec p (ex2WeightsIW h ε) 5 - uTrue =
      (weightedExtrapRec p (ex2WeightsIW h ε) 2 - uTrue) +
      (weightedExtrapRec p (ex2WeightsIW h ε) 5 - weightedExtrapRec p (ex2WeightsIW h ε) 2) := by
    ring
  exact ⟨(by linarith : (1 / 16) * h ≤ weightedExtrapRec p (ex2WeightsIW h ε) 5 - uTrue).trans
      (le_abs_self _),
    (hsplit ▸ abs_add_le _ _).trans (by linarith [hrec2_ub, hrec5, hh9_small])⟩

/-- Unregularized improved weights fail to achieve third-order `O(h^3)` accuracy for any
admissible schedule `ε h ∈ (0, h ^ 3]`. -/
theorem ex2_iw_not_third_order_of {ε : ℝ → ℝ} {h₁ : ℝ} (hh₁ : 0 < h₁)
    (hε : ∀ h ∈ Set.Ioo 0 h₁, ε h ∈ Set.Ioc 0 (h ^ 3)) :
    ¬ (∃ C : ℝ, ∃ h₀ > 0, ∀ h ∈ Set.Ioo 0 h₀,
      |weightedExtrap (ex2Nodes h) (ex2Data h) 5 (ex2Target h) (ex2WeightsIW h (ε h)) -
        ex2Func (ex2Target h)| ≤ C * h ^ 3) := by
  rintro ⟨C, h₀, hh₀, hbound⟩
  obtain ⟨c₁, hc₁, _, _, h₂, hh₂, hsub⟩ := ex2_iw_unreg_first_order
  let m : ℝ := min (min h₀ h₁) (min h₂ (min 1 (c₁ / (2 * (|C| + 1)))))
  let h : ℝ := m / 2
  have hh_pos : 0 < h := by dsimp [h, m]; positivity
  have hm0 : m ≤ h₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hm1 : m ≤ h₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hm2 : m ≤ h₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hm_one : m ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hmc : m ≤ c₁ / (2 * (|C| + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have h1 := (hsub h ⟨hh_pos, by dsimp [h] at hh_pos ⊢; linarith⟩
    (ε h) (hε h ⟨hh_pos, by dsimp [h] at hh_pos ⊢; linarith⟩)).1
  have h2 := hbound h ⟨hh_pos, by dsimp [h] at hh_pos ⊢; linarith⟩
  have hC : C * h ^ 3 ≤ (|C| + 1) * h ^ 3 :=
    mul_le_mul_of_nonneg_right ((le_abs_self C).trans (by linarith)) (pow_nonneg hh_pos.le 3)
  have hquad : (|C| + 1) * h ^ 2 ≤ c₁ / 2 := by
    have hh_le_c : h ≤ c₁ / (2 * (|C| + 1)) := by dsimp [h] at hh_pos ⊢; linarith
    have hh1' : h ≤ 1 := by dsimp [h] at hh_pos ⊢; linarith
    rw [le_div_iff₀ (by positivity)] at hh_le_c
    have hsq : h ^ 2 ≤ h := (sq h).trans_le (mul_le_of_le_one_left hh_pos.le hh1')
    nlinarith [hh_le_c, hsq, abs_nonneg C]
  have hcub : (|C| + 1) * h ^ 3 ≤ (c₁ / 2) * h :=
    (by ring : (|C| + 1) * h ^ 3 = ((|C| + 1) * h ^ 2) * h).trans_le
      (mul_le_mul_of_nonneg_right hquad hh_pos.le)
  nlinarith [h1, h2, hC, hcub, hc₁, hh_pos]

/-- Unregularized improved weights fail to achieve uniform third-order `O(h^3)` accuracy over
`ε ∈ (0, h ^ 3]` on Example 2. -/
theorem ex2_iw_not_third_order :
    ¬ (∃ C : ℝ, ∃ h₀ > 0, ∀ h ∈ Set.Ioo 0 h₀, ∀ ε ∈ Set.Ioc 0 (h ^ 3),
      |weightedExtrap (ex2Nodes h) (ex2Data h) 5 (ex2Target h) (ex2WeightsIW h ε) -
        ex2Func (ex2Target h)| ≤ C * h ^ 3) := by
  rintro ⟨C, h₀, hh₀, hbound⟩
  refine ex2_iw_not_third_order_of (ε := fun h ↦ h ^ 3) zero_lt_one
    (fun h hh ↦ ⟨pow_pos hh.1 3, le_rfl⟩) ⟨C, h₀, hh₀, fun h hh ↦ ?_⟩
  exact hbound h hh (h ^ 3) ⟨pow_pos hh.1 3, le_rfl⟩

/-- Regularized improved weights (`r = 5, r₀ = 1, d = 3, β = h ^ 2`) restore optimal third-order
`O(h^3)` accuracy on Example 2. -/
theorem ex2_iw_beta_third_order :
    ∃ C > 0, ∃ h₀ > 0, ∀ h ∈ Set.Ioo 0 h₀,
      |weightedExtrap (ex2Nodes h) (ex2Data h) 5 (ex2Target h) (ex2WeightsBeta h (h ^ 2)) -
        ex2Func (ex2Target h)| ≤ C * h ^ 3 := by
  obtain ⟨C₅, hC₅, hI5_top⟩ := globalSmoothInd_top_le_const 5 (by decide)
  obtain ⟨A₃, hA₃_eq⟩ :
      ∃ A₃ : ℝ, A₃ = (∑ m ∈ Finset.Icc 0 5, lebesgueConstUnif 0 m (-1)) * 1 + 1 := ⟨_, rfl⟩
  have hA₃ : 0 ≤ A₃ := by
    rw [hA₃_eq]; exact add_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ ↦
      lebesgueConstUnif_nonneg _ _ _) zero_le_one) zero_le_one
  let B₁ : ℝ := 3125
  let B₂ : ℝ := 625 * C₅
  refine ⟨B₁ ^ 2 * 1 + B₁ * 1 + 1 + 3 * B₂ * (1 + 1 + 1 + 2 * A₃), by positivity,
    1 / 10, by norm_num, ?_⟩
  intro h ⟨hh, hh10⟩
  have hh1 : h ≤ 1 := by linarith
  have hh2_pos : 0 < h ^ 2 := sq_pos_of_pos hh
  have hIS1 := ex2_minSubSmoothInd_eq_zero hh 1
  have hI5_lb : 1 / 5 ≤ globalSmoothInd (ex2Nodes h) (ex2Data h) 5 (ex2Target h) 5 :=
    ex2_globalSmoothInd_jump_ge hh hh1 (by decide) le_rfl
  have hI5_ub := ex2_I5_ub hI5_top hh
  have hρ_all : ∀ k, 0 ≤ iwRho
      (iwSigmaBeta (minSubSmoothInd (ex2Nodes h) (ex2Data h) 5 1 1)
        (globalSmoothInd (ex2Nodes h) (ex2Data h) 5 (ex2Target h) k) (h ^ 2))
      (iwTau (globalSmoothInd (ex2Nodes h) (ex2Data h) 5 (ex2Target h) k)
        (globalSmoothInd (ex2Nodes h) (ex2Data h) 5 (ex2Target h) 5)) 3 := fun k ↦ by
    rw [iwRho_def, hIS1, iwSigmaBeta_zero_left (ex2_globalSmoothInd_nonneg hh k) hh2_pos, iwTau_def]
    have := ex2_globalSmoothInd_nonneg hh k
    positivity
  have hω_all : ∀ k ∈ Finset.Icc 1 5, ex2WeightsBeta h (h ^ 2) k ∈ Set.Icc 0 1 := fun k _ ↦ by
    rw [ex2WeightsBeta_def]
    exact ⟨(iwWeight_mem_Ioc (hρ_all k)).1.le, (iwWeight_mem_Ioc (hρ_all k)).2⟩
  have hsmooth_w : ∀ k ∈ ({1, 2} : Finset ℕ), 1 - ex2WeightsBeta h (h ^ 2) k ≤ B₁ * h ^ 2 := by
    intro k hk
    have hIk_ub := (ex2_globalSmoothInd_smooth_bounds hh hh10.le hk).2
    have hIk_nn := ex2_globalSmoothInd_nonneg hh k
    rw [ex2WeightsBeta_def]
    set Ik := globalSmoothInd (ex2Nodes h) (ex2Data h) 5 (ex2Target h) k
    set I5 := globalSmoothInd (ex2Nodes h) (ex2Data h) 5 (ex2Target h) 5
    have hquot_ub : Ik / h ^ 2 ≤ 5 := (div_le_iff₀ hh2_pos).mpr (by linarith)
    have hτ_ub : Ik / I5 ≤ 25 * h ^ 2 := (div_le_iff₀ (by linarith)).mpr
      (by nlinarith [hIk_ub, hI5_lb, sq_nonneg h])
    have hρ_ub : iwRho (iwSigmaBeta (minSubSmoothInd (ex2Nodes h) (ex2Data h) 5 1 1) Ik (h ^ 2))
        (iwTau Ik I5) 3 ≤ B₁ * h ^ 2 := by
      rw [iwRho_def, hIS1, iwSigmaBeta_zero_left hIk_nn hh2_pos, iwTau_def]
      exact (mul_le_mul hτ_ub (pow_le_pow_left₀ (by positivity) hquot_ub 3) (by positivity)
        (by positivity)).trans_eq (by dsimp [B₁]; ring)
    have hρ_nn := hρ_all k
    rw [iwWeight_def, one_sub_div (by linarith), add_sub_cancel_left]
    exact (div_le_self hρ_nn (by linarith)).trans hρ_ub
  have hjump_w : ∀ k ∈ Finset.Icc 3 5, ex2WeightsBeta h (h ^ 2) k ≤ B₂ * h ^ 6 := by
    intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk3, hk5⟩
    have hIk_lb := ex2_globalSmoothInd_jump_ge hh hh1 hk3 hk5
    rw [ex2WeightsBeta_def]
    set Ik := globalSmoothInd (ex2Nodes h) (ex2Data h) 5 (ex2Target h) k
    set I5 := globalSmoothInd (ex2Nodes h) (ex2Data h) 5 (ex2Target h) 5
    have hquot_lb : 1 / (5 * h ^ 2) ≤ Ik / h ^ 2 := by
      rw [show (1 : ℝ) / (5 * h ^ 2) = (1 / 5) / h ^ 2 by ring, div_le_div_iff_of_pos_right hh2_pos]
      exact hIk_lb
    have hτ_lb : 1 / (5 * C₅) ≤ Ik / I5 := by
      rw [le_div_iff₀ (by linarith)]
      exact ((mul_le_mul_of_nonneg_left hI5_ub (by positivity)).trans_eq
        (by field_simp [hC₅.ne'])).trans hIk_lb
    have hρ_lb : 1 / (B₂ * h ^ 6) ≤
        iwRho (iwSigmaBeta (minSubSmoothInd (ex2Nodes h) (ex2Data h) 5 1 1) Ik (h ^ 2))
          (iwTau Ik I5) 3 := by
      rw [iwRho_def, hIS1, iwSigmaBeta_zero_left (by linarith) hh2_pos, iwTau_def]
      calc 1 / (B₂ * h ^ 6) = (1 / (5 * C₅)) * (1 / (5 * h ^ 2)) ^ 3 := by
            dsimp [B₂]; field_simp [hC₅.ne', hh.ne']; ring
        _ ≤ (Ik / I5) * (Ik / h ^ 2) ^ 3 := mul_le_mul hτ_lb
            (pow_le_pow_left₀ (by positivity) hquot_lb 3) (by positivity) (by positivity)
    rw [iwWeight_def]
    exact (one_div_le_one_div_of_le (by dsimp [B₂]; positivity)
      (by linarith)).trans_eq (one_div_one_div _)
  obtain ⟨⟨_, hp0_abs⟩, hp1_abs, hp2_abs, hpM⟩ := ex2_poly_errors hh hh10.le
  rw [weightedExtrap_def]
  exact weightedExtrapRec_five_error_le hh.le hh1 zero_le_one zero_le_one zero_le_one hA₃
    (by positivity) (by positivity) hω_all
    (by simpa only [one_mul] using hp0_abs)
    (by simpa only [one_mul] using hp1_abs)
    (by simpa only [one_mul] using hp2_abs)
    ((hpM 3 (by decide)).trans_eq hA₃_eq.symm)
    ((hpM 4 (by decide)).trans_eq hA₃_eq.symm)
    ((hpM 5 (by decide)).trans_eq hA₃_eq.symm)
    (hsmooth_w 1 (by decide)) (hsmooth_w 2 (by decide))
    (hjump_w 3 (by decide)) (hjump_w 4 (by decide)) (hjump_w 5 (by decide))

end ExampleTwo

end Papers.arxiv_2501_17106
