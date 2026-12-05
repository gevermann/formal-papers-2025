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
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.ComputeDegree
import Mathlib.Topology.Algebra.Order.Field

/-!
# Weighted Boundary Extrapolation and WLS Stencils: Example 1 Indicators and SW Limit

Formalization of the piecewise-polynomial discontinuous benchmark (Example 1) setup, exact
smoothness indicators, polynomial extrapolation error identities, and exact simple-weight (SW)
asymptotic limits (`arXiv:2501.17106v1`, Baeza–Mulet–Zorío, Section 4.4), under standard Lean
axioms.

## Main declarations

- **Setup**: `ex1Func`, `ex1Nodes`, `ex1Target`, `ex1Data`, `ex1_greedyStencil_eq`,
  `ex1_greedyLeft_eq`.
- **Smoothness indicators**: `ex1_subSmoothInd_two_one_zero`, `ex1_subSmoothInd_two_one_one`,
  `ex1_subSmoothInd_two_one_three`, `ex1_subSmoothInd_two_one_four`, `ex1_globalSmoothInd_one`,
  `ex1_subSmoothInd_two_two_zero`, `ex1_subSmoothInd_two_two_three`, `ex1_globalSmoothInd_two`,
  `ex1_globalSmoothInd_jump_ge`, `ex1_minSubSmoothInd_two_one`, `ex1_minSubSmoothInd_one_one`,
  `ex1_minSubSmoothInd_two_two`.
- **Simple weights limit & polynomial errors**: `ex1WeightsSW`, `ex1_swWeight_tendsto_of_div_sq`,
  `ex1_swWeight_tendsto`, `ex1_swWeight_tendsto_zero`, `ex1_swWeight_limit_ne_paper`,
  `ex1_data_le_50`, `ex1_poly_errors`.

## Source correspondence

- `weights_open.tex` (`arXiv:2501.17106v1`, Section 4.4, lines 718–787).

## Formalization Notes

- Section 4.4 (`weights_open.tex:784-786`): in the first benchmark with $s_1 = s_2 = 3$ and
  $r_0 = 2$, the prose states that $\omega_1, \omega_2 \to (1 - (2 / 3)^3)^3$ as $h \to 0^+$.
  Because the smoothness indicators square the first derivative ($IS_k / I_k \to 4 / 9$) and the
  outer map in `\eqref{pesos}` is $q \mapsto 1 - (1 - q^3)^3$, the actual limit is
  $1 - (1 - (4 / 9)^3)^3 = 1 - (665 / 729)^3$ (`ex1_swWeight_tendsto`,
  `ex1_swWeight_limit_ne_paper`).
-/

public section

open scoped Polynomial Topology
open Filter

namespace Papers.arxiv_2501_17106

/-! ### First Benchmark: Piecewise Polynomial with Jump at $x = 1$ -/

section ExampleOne

/-- Piecewise polynomial benchmark function with jump discontinuity at `x = 1`:
`x ^ 2` for `x ≤ 1` and `1 + x ^ 3` for `1 < x`. -/
noncomputable def ex1Func (x : ℝ) : ℝ := if x ≤ 1 then x ^ 2 else 1 + x ^ 3

theorem ex1Func_def (x : ℝ) : ex1Func x = if x ≤ 1 then x ^ 2 else 1 + x ^ 3 := by rfl

@[simp, grind =] theorem ex1Func_of_le_one {x : ℝ} (hx : x ≤ 1) : ex1Func x = x ^ 2 := by
  rw [ex1Func_def]; split_ifs; rfl

@[simp, grind =] theorem ex1Func_of_one_lt {x : ℝ} (hx : 1 < x) : ex1Func x = 1 + x ^ 3 := by
  rw [ex1Func_def]; split_ifs with h; exacts [absurd h (not_le.mpr hx), rfl]

/-- Uniform six-point stencil nodes `x_i = 1 + (-5/2 + i) * h` centered at `x = 1`. -/
noncomputable def ex1Nodes (h : ℝ) (i : ℕ) : ℝ := 1 + (-5 / 2 + (i : ℝ)) * h

theorem ex1Nodes_def (h : ℝ) (i : ℕ) : ex1Nodes h i = 1 + (-5 / 2 + (i : ℝ)) * h := by rfl

@[simp, grind =] theorem ex1Nodes_apply (h : ℝ) (i : ℕ) :
    ex1Nodes h i = 1 + (-5 / 2 + (i : ℝ)) * h := by rfl

/-- Extrapolation target point `x_* = 1 + (7/2) * h`. -/
noncomputable def ex1Target (h : ℝ) : ℝ := 1 + (7 / 2) * h

theorem ex1Target_def (h : ℝ) : ex1Target h = 1 + (7 / 2) * h := by rfl

@[simp, grind =] theorem ex1Target_apply (h : ℝ) : ex1Target h = 1 + (7 / 2) * h := by rfl

/-- Nodal evaluations `u_i = ex1Func (ex1Nodes h i)`. -/
noncomputable def ex1Data (h : ℝ) (i : ℕ) : ℝ := ex1Func (ex1Nodes h i)

theorem ex1Data_def (h : ℝ) (i : ℕ) : ex1Data h i = ex1Func (ex1Nodes h i) := by rfl

@[simp, grind =] theorem ex1Data_apply (h : ℝ) (i : ℕ) :
    ex1Data h i = ex1Func (ex1Nodes h i) := by rfl

/-- Strict monotonicity of `ex1Nodes h` for `0 < h`. -/
theorem ex1Nodes_strictMono {h : ℝ} (hh : 0 < h) : StrictMono (ex1Nodes h) := fun i j hij ↦ by
  simp only [ex1Nodes_apply]; nlinarith [show (i : ℝ) < (j : ℝ) from Nat.cast_lt.mpr hij]

/-- Nodes `i ≤ 2` lie to the left of the jump `x = 1`. -/
theorem ex1Nodes_le_one {h : ℝ} (hh : 0 < h) {i : ℕ} (hi : i ≤ 2) : ex1Nodes h i ≤ 1 := by
  simp only [ex1Nodes_apply]; nlinarith [show (i : ℝ) ≤ 2 from by exact_mod_cast hi]

/-- Nodes `3 ≤ i` lie strictly to the right of the jump `x = 1`. -/
theorem one_lt_ex1Nodes {h : ℝ} (hh : 0 < h) {i : ℕ} (hi : 3 ≤ i) : 1 < ex1Nodes h i := by
  simp only [ex1Nodes_apply]; nlinarith [show (3 : ℝ) ≤ (i : ℝ) from by exact_mod_cast hi]

/-- Nodal data for `i ≤ 2` evaluates `x ^ 2`. -/
theorem ex1Data_of_le_two {h : ℝ} (hh : 0 < h) {i : ℕ} (hi : i ≤ 2) :
    ex1Data h i = (ex1Nodes h i) ^ 2 := by
  rw [ex1Data_apply, ex1Func_of_le_one (ex1Nodes_le_one hh hi)]

/-- Nodal data for `3 ≤ i` evaluates `1 + x ^ 3`. -/
theorem ex1Data_of_three_le {h : ℝ} (hh : 0 < h) {i : ℕ} (hi : 3 ≤ i) :
    ex1Data h i = 1 + (ex1Nodes h i) ^ 3 := by
  rw [ex1Data_apply, ex1Func_of_one_lt (one_lt_ex1Nodes hh hi)]

/-- Exact target value `ex1Func (ex1Target h) = 1 + (1 + (7/2) * h) ^ 3` for `0 < h`. -/
theorem ex1Func_ex1Target {h : ℝ} (hh : 0 < h) :
    ex1Func (ex1Target h) = 1 + (1 + (7 / 2) * h) ^ 3 := by
  rw [ex1Func_of_one_lt (by simp only [ex1Target_apply]; linarith)]; simp only [ex1Target_apply]

/-- Greedy stencils select the rightmost `k + 1` nodes `Finset.Icc (5 - k) 5`. -/
theorem ex1_greedyStencil_eq {h : ℝ} (hh : 0 < h) {k : ℕ} (hk : k ≤ 5) :
    greedyStencil (ex1Nodes h) 5 (ex1Target h) k = Finset.Icc (5 - k) 5 := by
  refine greedyStencil_of_gt_top ((ex1Nodes_strictMono hh).strictMonoOn _) ?_ k hk
  simp only [ex1Nodes_apply, ex1Target_apply]; linarith

/-- Greedy leftmost index equals `5 - k` for all `k ≤ 5`. -/
theorem ex1_greedyLeft_eq {h : ℝ} (hh : 0 < h) {k : ℕ} (hk : k ≤ 5) :
    greedyLeft (ex1Nodes h) 5 (ex1Target h) k = 5 - k := by
  refine greedyLeft_of_gt_top ((ex1Nodes_strictMono hh).strictMonoOn _) ?_ hk
  simp only [ex1Nodes_apply, ex1Target_apply]; linarith

private noncomputable def shiftQuadPoly (A B D : ℝ) : ℝ[X] :=
  Polynomial.C A + Polynomial.C B * (Polynomial.X - Polynomial.C 1) +
    Polynomial.C D * (Polynomial.X - Polynomial.C 1) ^ 2

private lemma shiftQuadPoly_eval (A B D x : ℝ) :
    (shiftQuadPoly A B D).eval x = A + B * (x - 1) + D * (x - 1) ^ 2 := by
  simp [shiftQuadPoly]

private lemma shiftQuadPoly_natDegree_le_two (A B D : ℝ) :
    (shiftQuadPoly A B D).natDegree ≤ 2 := by dsimp [shiftQuadPoly]; compute_degree!

private lemma shiftQuadPoly_linear_natDegree_le_one (A B : ℝ) :
    (shiftQuadPoly A B 0).natDegree ≤ 1 := by
  simp only [shiftQuadPoly, map_zero, zero_mul, add_zero]; compute_degree!

private lemma shiftQuadPoly_deriv1 (A B D : ℝ) :
    Polynomial.derivative (shiftQuadPoly A B D) =
      Polynomial.C B + Polynomial.C (2 * D) * (Polynomial.X - Polynomial.C 1) := by
  dsimp [shiftQuadPoly]
  simp only [Polynomial.derivative_add, Polynomial.derivative_C, zero_add,
    Polynomial.derivative_C_mul, Polynomial.derivative_sub, Polynomial.derivative_X, sub_zero,
    mul_one, Polynomial.derivative_pow, Nat.cast_ofNat, map_mul, map_ofNat]
  ring

private lemma shiftQuadPoly_deriv2 (A B D : ℝ) :
    Polynomial.derivative^[2] (shiftQuadPoly A B D) = Polynomial.C (2 * D) := by
  rw [Function.iterate_succ_apply', Function.iterate_one, shiftQuadPoly_deriv1]; simp

private lemma jiangShuInd_shiftQuadPoly_two (h A B D : ℝ) :
    jiangShuInd 5 (1 - (5 / 2) * h) (1 + (5 / 2) * h) h (shiftQuadPoly A B D) 2 =
      h ^ 2 * B ^ 2 + (37 / 3) * h ^ 4 * D ^ 2 := by
  rw [jiangShuInd_def, show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide,
    Finset.sum_pair (by decide)]
  simp only [Nat.mul_one, Nat.add_one_sub_one, pow_one, Function.iterate_one,
    shiftQuadPoly_deriv1, shiftQuadPoly_deriv2]
  have hint1 : ∫ t in (1 - (5 / 2) * h)..(1 + (5 / 2) * h),
      h * ((Polynomial.C B + Polynomial.C (2 * D) * (Polynomial.X - Polynomial.C 1)).eval t) ^ 2 =
      5 * h ^ 2 * B ^ 2 + (125 / 3) * h ^ 4 * D ^ 2 := by
    let F : ℝ → ℝ := fun t ↦
      h * (B ^ 2 * (t - 1) + 2 * B * D * (t - 1) ^ 2 + (4 / 3) * D ^ 2 * (t - 1) ^ 3)
    have hF : ∀ t ∈ Set.uIcc (1 - (5 / 2) * h) (1 + (5 / 2) * h),
        HasDerivAt F (h * ((Polynomial.C B +
          Polynomial.C (2 * D) * (Polynomial.X - Polynomial.C 1)).eval t) ^ 2) t := by
      intro t _
      have hd1 : HasDerivAt (fun s : ℝ ↦ s - 1) 1 t := (hasDerivAt_id t).sub_const 1
      have hd2 : HasDerivAt (fun s : ℝ ↦ (s - 1) ^ 2) (2 * (t - 1)) t := by
        convert hd1.pow 2 using 1; ring
      have hd3 : HasDerivAt (fun s : ℝ ↦ (s - 1) ^ 3) (3 * (t - 1) ^ 2) t := by
        convert hd1.pow 3 using 1; ring
      convert (((hd1.const_mul (B ^ 2)).add (hd2.const_mul (2 * B * D))).add
        (hd3.const_mul ((4 / 3) * D ^ 2))).const_mul h using 1
      simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_X]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF ((by fun_prop : Continuous fun t : ℝ ↦
      h * ((Polynomial.C B + Polynomial.C (2 * D) * (Polynomial.X - Polynomial.C 1)).eval t) ^ 2
      ).intervalIntegrable (1 - (5 / 2) * h) (1 + (5 / 2) * h))]
    dsimp [F]; ring
  have hint2 : ∫ t in (1 - (5 / 2) * h)..(1 + (5 / 2) * h),
      h ^ (2 * 2 - 1) * ((Polynomial.C (2 * D)).eval t) ^ 2 = 20 * h ^ 4 * D ^ 2 := by
    simp only [Polynomial.eval_C, intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [hint1, hint2]; ring

private lemma jiangShuInd_shiftQuadPoly_one (h A B : ℝ) :
    jiangShuInd 5 (1 - (5 / 2) * h) (1 + (5 / 2) * h) h (shiftQuadPoly A B 0) 1 =
      h ^ 2 * B ^ 2 := by
  rw [jiangShuInd_def]
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.mul_one, Nat.add_one_sub_one, pow_one,
    Function.iterate_one, shiftQuadPoly_deriv1, map_zero, mul_zero, zero_mul, add_zero,
    Polynomial.eval_C, intervalIntegral.integral_const, smul_eq_mul]
  ring

private lemma ex1_extrapPoly_eq_shiftQuad {h : ℝ} (hh : 0 < h) {j k : ℕ} (A B D : ℝ)
    (hdeg : (shiftQuadPoly A B D).natDegree ≤ k)
    (hval : ∀ m, j ≤ m → m ≤ j + k →
      ex1Data h m = A + B * (ex1Nodes h m - 1) + D * (ex1Nodes h m - 1) ^ 2) :
    extrapPoly (ex1Nodes h) (ex1Data h) j k = shiftQuadPoly A B D := by
  have hx : Set.InjOn (ex1Nodes h) (Finset.Icc j (j + k)) :=
    (ex1Nodes_strictMono hh).injective.injOn
  have hcongr : extrapPoly (ex1Nodes h) (ex1Data h) j k =
      extrapPoly (ex1Nodes h) (fun m ↦ (shiftQuadPoly A B D).eval (ex1Nodes h m)) j k := by
    rw [extrapPoly_def, extrapPoly_def]
    refine Lagrange.interpolate_eq_of_values_eq_on _ _ fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm; rw [hval m hm.1 hm.2, shiftQuadPoly_eval]
  rw [hcongr]; exact extrapPoly_eq_of_natDegree_le hx hdeg

private lemma ex1_extrapPoly_one_zero {h : ℝ} (hh : 0 < h) :
    extrapPoly (ex1Nodes h) (ex1Data h) 0 1 =
      shiftQuadPoly (1 - (15 / 4) * h ^ 2) (2 - 4 * h) 0 := by
  refine ex1_extrapPoly_eq_shiftQuad hh _ _ 0 (shiftQuadPoly_linear_natDegree_le_one _ _)
    fun m _ hm2 ↦ ?_
  interval_cases m <;> rw [ex1Data_of_le_two hh (by decide)] <;> simp <;> ring

private lemma ex1_extrapPoly_one_one {h : ℝ} (hh : 0 < h) :
    extrapPoly (ex1Nodes h) (ex1Data h) 1 1 =
      shiftQuadPoly (1 - (3 / 4) * h ^ 2) (2 - 2 * h) 0 := by
  refine ex1_extrapPoly_eq_shiftQuad hh _ _ 0 (shiftQuadPoly_linear_natDegree_le_one _ _)
    fun m hm1 hm2 ↦ ?_
  interval_cases m <;> rw [ex1Data_of_le_two hh (by decide)] <;> simp <;> ring

private lemma ex1_extrapPoly_one_three {h : ℝ} (hh : 0 < h) :
    extrapPoly (ex1Nodes h) (ex1Data h) 3 1 =
      shiftQuadPoly (2 - (9 / 4) * h ^ 2 - (3 / 2) * h ^ 3)
        (3 + 6 * h + (13 / 4) * h ^ 2) 0 := by
  refine ex1_extrapPoly_eq_shiftQuad hh _ _ 0 (shiftQuadPoly_linear_natDegree_le_one _ _)
    fun m hm1 hm2 ↦ ?_
  interval_cases m <;> rw [ex1Data_of_three_le hh (by decide)] <;> simp <;> ring

private lemma ex1_extrapPoly_one_four {h : ℝ} (hh : 0 < h) :
    extrapPoly (ex1Nodes h) (ex1Data h) 4 1 =
      shiftQuadPoly (2 - (45 / 4) * h ^ 2 - 15 * h ^ 3)
        (3 + 12 * h + (49 / 4) * h ^ 2) 0 := by
  refine ex1_extrapPoly_eq_shiftQuad hh _ _ 0 (shiftQuadPoly_linear_natDegree_le_one _ _)
    fun m hm1 hm2 ↦ ?_
  interval_cases m <;> rw [ex1Data_of_three_le hh (by decide)] <;> simp <;> ring

private lemma ex1_extrapPoly_two_zero {h : ℝ} (hh : 0 < h) :
    extrapPoly (ex1Nodes h) (ex1Data h) 0 2 = shiftQuadPoly 1 2 1 := by
  refine ex1_extrapPoly_eq_shiftQuad hh _ _ _ (shiftQuadPoly_natDegree_le_two _ _ _)
    fun m _ hm2 ↦ ?_
  interval_cases m <;> rw [ex1Data_of_le_two hh (by decide)] <;> simp <;> ring

private lemma ex1_extrapPoly_two_three {h : ℝ} (hh : 0 < h) :
    extrapPoly (ex1Nodes h) (ex1Data h) 3 2 =
      shiftQuadPoly (2 + (15 / 8) * h ^ 3) (3 - (23 / 4) * h ^ 2) (3 + (9 / 2) * h) := by
  refine ex1_extrapPoly_eq_shiftQuad hh _ _ _ (shiftQuadPoly_natDegree_le_two _ _ _)
    fun m hm1 hm2 ↦ ?_
  interval_cases m <;> rw [ex1Data_of_three_le hh (by decide)] <;> simp <;> ring

private lemma ex1_nodes_endpoints (h : ℝ) :
    ex1Nodes h 0 = 1 - (5 / 2) * h ∧ ex1Nodes h 5 = 1 + (5 / 2) * h ∧
      ex1Nodes h 1 - ex1Nodes h 0 = h := by
  simp only [ex1Nodes_apply]; constructor <;> [ring; constructor <;> ring]

/-- Exact substencil smoothness indicator for `r = 5, r0 = 2, k = 1, j = 0`. -/
theorem ex1_subSmoothInd_two_one_zero {h : ℝ} (hh : 0 < h) :
    subSmoothInd (ex1Nodes h) (ex1Data h) 5 2 1 0 = 4 * h ^ 2 * (1 - 2 * h) ^ 2 := by
  obtain ⟨hx0, hx5, hstep⟩ := ex1_nodes_endpoints h
  rw [subSmoothInd_def, hstep, hx0, hx5, ex1_extrapPoly_one_zero hh, jiangShuInd_shiftQuadPoly_two]
  ring

/-- Exact substencil smoothness indicator for `r = 5, r0 = 2, k = 1, j = 1`. -/
theorem ex1_subSmoothInd_two_one_one {h : ℝ} (hh : 0 < h) :
    subSmoothInd (ex1Nodes h) (ex1Data h) 5 2 1 1 = 4 * h ^ 2 * (1 - h) ^ 2 := by
  obtain ⟨hx0, hx5, hstep⟩ := ex1_nodes_endpoints h
  rw [subSmoothInd_def, hstep, hx0, hx5, ex1_extrapPoly_one_one hh, jiangShuInd_shiftQuadPoly_two]
  ring

/-- Exact substencil smoothness indicator for `r = 5, r0 = 2, k = 1, j = 3`. -/
theorem ex1_subSmoothInd_two_one_three {h : ℝ} (hh : 0 < h) :
    subSmoothInd (ex1Nodes h) (ex1Data h) 5 2 1 3 =
      h ^ 2 * (3 + 6 * h + (13 / 4) * h ^ 2) ^ 2 := by
  obtain ⟨hx0, hx5, hstep⟩ := ex1_nodes_endpoints h
  rw [subSmoothInd_def, hstep, hx0, hx5, ex1_extrapPoly_one_three hh,
    jiangShuInd_shiftQuadPoly_two]; ring

/-- Exact substencil smoothness indicator for `r = 5, r0 = 2, k = 1, j = 4`. -/
theorem ex1_subSmoothInd_two_one_four {h : ℝ} (hh : 0 < h) :
    subSmoothInd (ex1Nodes h) (ex1Data h) 5 2 1 4 =
      h ^ 2 * (3 + 12 * h + (49 / 4) * h ^ 2) ^ 2 := by
  obtain ⟨hx0, hx5, hstep⟩ := ex1_nodes_endpoints h
  rw [subSmoothInd_def, hstep, hx0, hx5, ex1_extrapPoly_one_four hh, jiangShuInd_shiftQuadPoly_two]
  ring

/-- Exact global smoothness indicator `I_1` for `r = 5`. -/
theorem ex1_globalSmoothInd_one {h : ℝ} (hh : 0 < h) :
    globalSmoothInd (ex1Nodes h) (ex1Data h) 5 (ex1Target h) 1 =
      h ^ 2 * (3 + 12 * h + (49 / 4) * h ^ 2) ^ 2 := by
  obtain ⟨hx0, hx5, hstep⟩ := ex1_nodes_endpoints h
  rw [globalSmoothInd_def, ex1_greedyLeft_eq hh (by decide), hstep, hx0, hx5,
    ex1_extrapPoly_one_four hh, jiangShuInd_shiftQuadPoly_one]

/-- Exact substencil smoothness indicator for `r = 5, r0 = 2, k = 2, j = 0`. -/
theorem ex1_subSmoothInd_two_two_zero {h : ℝ} (hh : 0 < h) :
    subSmoothInd (ex1Nodes h) (ex1Data h) 5 2 2 0 = 4 * h ^ 2 + (37 / 3) * h ^ 4 := by
  obtain ⟨hx0, hx5, hstep⟩ := ex1_nodes_endpoints h
  rw [subSmoothInd_def, hstep, hx0, hx5, ex1_extrapPoly_two_zero hh, jiangShuInd_shiftQuadPoly_two]
  ring

/-- Exact substencil smoothness indicator for `r = 5, r0 = 2, k = 2, j = 3`. -/
theorem ex1_subSmoothInd_two_two_three {h : ℝ} (hh : 0 < h) :
    subSmoothInd (ex1Nodes h) (ex1Data h) 5 2 2 3 =
      h ^ 2 * (3 - (23 / 4) * h ^ 2) ^ 2 + (37 / 3) * h ^ 4 * (3 + (9 / 2) * h) ^ 2 := by
  obtain ⟨hx0, hx5, hstep⟩ := ex1_nodes_endpoints h
  rw [subSmoothInd_def, hstep, hx0, hx5, ex1_extrapPoly_two_three hh,
    jiangShuInd_shiftQuadPoly_two]

/-- Exact global smoothness indicator `I_2` for `r = 5`. -/
theorem ex1_globalSmoothInd_two {h : ℝ} (hh : 0 < h) :
    globalSmoothInd (ex1Nodes h) (ex1Data h) 5 (ex1Target h) 2 =
      h ^ 2 * (3 - (23 / 4) * h ^ 2) ^ 2 + (37 / 3) * h ^ 4 * (3 + (9 / 2) * h) ^ 2 := by
  rw [globalSmoothInd_def, ex1_greedyLeft_eq hh (by decide), ← subSmoothInd_def]
  exact ex1_subSmoothInd_two_two_three hh

private lemma ex1_jump_subSmoothInd_ge {h : ℝ} (hh : 0 < h) {r0 k j : ℕ} (hr0 : 1 ≤ r0)
    (hj2 : j ≤ 2) (h3jk : 3 ≤ j + k) :
    1 / 5 ≤ subSmoothInd (ex1Nodes h) (ex1Data h) 5 r0 k j := by
  obtain ⟨hx0, hx5, hstep⟩ := ex1_nodes_endpoints h
  rw [subSmoothInd_def, hstep, hx0, hx5]
  have hx2h : ex1Nodes h 2 + h = ex1Nodes h 3 := by simp [ex1Nodes_apply]; ring
  have hge := jiangShuInd_ge_sq_diff 5 (by decide) hr0 hh
    (a := 1 - (5 / 2) * h) (b := 1 + (5 / 2) * h) (u := ex1Nodes h 2)
    (by simp [ex1Nodes_apply]; linarith) (by simp [ex1Nodes_apply]; linarith)
    (extrapPoly (ex1Nodes h) (ex1Data h) j k)
  have hx_inj : Set.InjOn (ex1Nodes h) (Finset.Icc j (j + k)) :=
    (ex1Nodes_strictMono hh).injective.injOn
  have hp2 : (extrapPoly (ex1Nodes h) (ex1Data h) j k).eval (ex1Nodes h 2) = ex1Data h 2 :=
    eval_extrapPoly_node hx_inj (Finset.mem_Icc.mpr ⟨hj2, by omega⟩)
  have hp3 : (extrapPoly (ex1Nodes h) (ex1Data h) j k).eval (ex1Nodes h 3) = ex1Data h 3 :=
    eval_extrapPoly_node hx_inj (Finset.mem_Icc.mpr ⟨by omega, h3jk⟩)
  rw [hx2h, hp2, hp3, ex1Data_of_le_two hh le_rfl, ex1Data_of_three_le hh le_rfl] at hge
  have hu_diff : (1 : ℝ) ≤ (1 + (ex1Nodes h 3) ^ 3) - (ex1Nodes h 2) ^ 2 := by
    simp only [ex1Nodes_apply]; nlinarith [sq_nonneg h, pow_nonneg hh.le 3]
  exact (by nlinarith : (1 : ℝ) / 5 ≤
    (1 / (5 : ℝ)) * ((1 + (ex1Nodes h 3) ^ 3) - (ex1Nodes h 2) ^ 2) ^ 2).trans hge

/-- Any global smoothness indicator `I_k` with `3 ≤ k ≤ 5` crosses the jump and is at least
`1/5`. -/
theorem ex1_globalSmoothInd_jump_ge {h : ℝ} (hh : 0 < h) {k : ℕ} (hk3 : 3 ≤ k) (hk5 : k ≤ 5) :
    1 / 5 ≤ globalSmoothInd (ex1Nodes h) (ex1Data h) 5 (ex1Target h) k := by
  rw [globalSmoothInd_def, ex1_greedyLeft_eq hh hk5]
  have hge := ex1_jump_subSmoothInd_ge hh (by omega : 1 ≤ k) (j := 5 - k) (k := k)
    (by omega) (by omega)
  rwa [subSmoothInd_def] at hge

private lemma ex1_minSubSmoothInd_one_of_eqs {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1 / 5) {r0 : ℕ}
    (hr0 : 1 ≤ r0)
    (h0 : subSmoothInd (ex1Nodes h) (ex1Data h) 5 r0 1 0 = 4 * h ^ 2 * (1 - 2 * h) ^ 2)
    (h1 : subSmoothInd (ex1Nodes h) (ex1Data h) 5 r0 1 1 = 4 * h ^ 2 * (1 - h) ^ 2)
    (h3 : subSmoothInd (ex1Nodes h) (ex1Data h) 5 r0 1 3 =
      h ^ 2 * (3 + 6 * h + (13 / 4) * h ^ 2) ^ 2)
    (h4 : subSmoothInd (ex1Nodes h) (ex1Data h) 5 r0 1 4 =
      h ^ 2 * (3 + 12 * h + (49 / 4) * h ^ 2) ^ 2) :
    minSubSmoothInd (ex1Nodes h) (ex1Data h) 5 r0 1 = 4 * h ^ 2 * (1 - 2 * h) ^ 2 := by
  refine le_antisymm ((minSubSmoothInd_le _ _ (by decide) (by decide)).trans_eq h0)
    (le_minSubSmoothInd (by decide) fun j hj ↦ ?_)
  have hsq1 : (1 - 2 * h) ^ 2 ≤ 1 := by nlinarith
  have hh2 : h ^ 2 ≤ 1 / 25 := by nlinarith
  interval_cases j
  · rw [h0]
  · rw [h1]; nlinarith [sq_nonneg h, (by nlinarith : (1 - 2 * h) ^ 2 ≤ (1 - h) ^ 2)]
  · exact (by nlinarith : 4 * h ^ 2 * (1 - 2 * h) ^ 2 ≤ 1 / 5).trans
      (ex1_jump_subSmoothInd_ge hh hr0 (by decide) (by decide))
  · rw [h3]; have : (4 : ℝ) ≤ (3 + 6 * h + (13 / 4) * h ^ 2) ^ 2 := by nlinarith [sq_nonneg h]
    nlinarith [sq_nonneg h]
  · rw [h4]; have : (4 : ℝ) ≤ (3 + 12 * h + (49 / 4) * h ^ 2) ^ 2 := by nlinarith [sq_nonneg h]
    nlinarith [sq_nonneg h]

/-- Exact minimum substencil smoothness indicator `IS_1` (`r_0 = 2`) for `0 < h ≤ 1/5`. -/
theorem ex1_minSubSmoothInd_two_one {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1 / 5) :
    minSubSmoothInd (ex1Nodes h) (ex1Data h) 5 2 1 = 4 * h ^ 2 * (1 - 2 * h) ^ 2 :=
  ex1_minSubSmoothInd_one_of_eqs hh hh1 (by decide) (ex1_subSmoothInd_two_one_zero hh)
    (ex1_subSmoothInd_two_one_one hh) (ex1_subSmoothInd_two_one_three hh)
    (ex1_subSmoothInd_two_one_four hh)

/-- Exact minimum substencil smoothness indicator `IS_1` (`r_0 = 1`) for `0 < h ≤ 1/5`. -/
theorem ex1_minSubSmoothInd_one_one {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1 / 5) :
    minSubSmoothInd (ex1Nodes h) (ex1Data h) 5 1 1 = 4 * h ^ 2 * (1 - 2 * h) ^ 2 := by
  obtain ⟨hx0, hx5, hstep⟩ := ex1_nodes_endpoints h
  refine ex1_minSubSmoothInd_one_of_eqs hh hh1 le_rfl ?_ ?_ ?_ ?_
  · rw [subSmoothInd_def, hstep, hx0, hx5, ex1_extrapPoly_one_zero hh,
      jiangShuInd_shiftQuadPoly_one]; ring
  · rw [subSmoothInd_def, hstep, hx0, hx5, ex1_extrapPoly_one_one hh,
      jiangShuInd_shiftQuadPoly_one]; ring
  · rw [subSmoothInd_def, hstep, hx0, hx5, ex1_extrapPoly_one_three hh,
      jiangShuInd_shiftQuadPoly_one]
  · rw [subSmoothInd_def, hstep, hx0, hx5, ex1_extrapPoly_one_four hh,
      jiangShuInd_shiftQuadPoly_one]

/-- Exact minimum substencil smoothness indicator `IS_2` (`r_0 = 2`) for `0 < h ≤ 1/10`. -/
theorem ex1_minSubSmoothInd_two_two {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1 / 10) :
    minSubSmoothInd (ex1Nodes h) (ex1Data h) 5 2 2 = 4 * h ^ 2 + (37 / 3) * h ^ 4 := by
  refine le_antisymm
    ((minSubSmoothInd_le _ _ (by decide) (by decide)).trans_eq (ex1_subSmoothInd_two_two_zero hh))
    (le_minSubSmoothInd (by decide) fun j hj ↦ ?_)
  have hh2 : h ^ 2 ≤ 1 / 100 := by nlinarith
  have hh4 : h ^ 4 ≤ 1 / 10000 := by nlinarith [sq_nonneg h]
  interval_cases j
  · rw [ex1_subSmoothInd_two_two_zero hh]
  · exact (by nlinarith : 4 * h ^ 2 + (37 / 3) * h ^ 4 ≤ 1 / 5).trans
      (ex1_jump_subSmoothInd_ge hh (by decide) (by decide) (by decide))
  · exact (by nlinarith : 4 * h ^ 2 + (37 / 3) * h ^ 4 ≤ 1 / 5).trans
      (ex1_jump_subSmoothInd_ge hh (by decide) (by decide) (by decide))
  · rw [ex1_subSmoothInd_two_two_three hh]
    have h8 : 8 ≤ (3 - (23 / 4) * h ^ 2) ^ 2 := by nlinarith [sq_nonneg h]
    nlinarith [sq_nonneg h, pow_nonneg hh.le 4]

/-- Simple weights (`s₁ = s₂ = 3, r₀ = 2`) for the six-point piecewise-polynomial benchmark. -/
noncomputable def ex1WeightsSW (h ε : ℝ) (k : ℕ) : ℝ :=
  if k ≤ 2 then
    swWeight false (minSubSmoothInd (ex1Nodes h) (ex1Data h) 5 2 k)
      (globalSmoothInd (ex1Nodes h) (ex1Data h) 5 (ex1Target h) k) ε 3 3
  else
    swWeight true (minSubSmoothInd (ex1Nodes h) (ex1Data h) 5 2 2)
      (globalSmoothInd (ex1Nodes h) (ex1Data h) 5 (ex1Target h) k) ε 3 3

theorem ex1WeightsSW_def (h ε : ℝ) (k : ℕ) :
    ex1WeightsSW h ε k =
      if k ≤ 2 then
        swWeight false (minSubSmoothInd (ex1Nodes h) (ex1Data h) 5 2 k)
          (globalSmoothInd (ex1Nodes h) (ex1Data h) 5 (ex1Target h) k) ε 3 3
      else
        swWeight true (minSubSmoothInd (ex1Nodes h) (ex1Data h) 5 2 2)
          (globalSmoothInd (ex1Nodes h) (ex1Data h) 5 (ex1Target h) k) ε 3 3 := by rfl

private lemma tendsto_nhdsGT_zero_of_cont {f : ℝ → ℝ} {L : ℝ} (hc : Continuous f) (h0 : f 0 = L) :
    Tendsto f (𝓝[>] 0) (𝓝 L) :=
  h0 ▸ tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto 0)

/-- Exact asymptotic limit `1 - (1 - (4 / 9) ^ 3) ^ 3` of the simple weights `ω_1` and `ω_2`
as `h → 0+` whenever `ε(h) / h ^ 2 → 0`. -/
theorem ex1_swWeight_tendsto_of_div_sq {ε : ℝ → ℝ}
    (hε : Tendsto (fun h ↦ ε h / h ^ 2) (𝓝[>] 0) (𝓝 0)) {k : ℕ}
    (hk : k ∈ ({1, 2} : Finset ℕ)) :
    Tendsto (fun h ↦ swWeight false
      (minSubSmoothInd (ex1Nodes h) (ex1Data h) 5 2 k)
      (globalSmoothInd (ex1Nodes h) (ex1Data h) 5 (ex1Target h) k) (ε h) 3 3)
      (𝓝[>] 0) (𝓝 (1 - (1 - (4 / 9 : ℝ) ^ 3) ^ 3)) := by
  have houter : Continuous (fun q : ℝ ↦ 1 - (1 - q ^ 3) ^ 3) := by fun_prop
  have hratio : Tendsto (fun h ↦
      (minSubSmoothInd (ex1Nodes h) (ex1Data h) 5 2 k + ε h) /
        (globalSmoothInd (ex1Nodes h) (ex1Data h) 5 (ex1Target h) k + ε h))
      (𝓝[>] 0) (𝓝 (4 / 9)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · have hnum : Tendsto (fun h ↦ 4 * (1 - 2 * h) ^ 2 + ε h / h ^ 2) (𝓝[>] 0) (𝓝 4) := by
        simpa using (tendsto_nhdsGT_zero_of_cont (f := fun h : ℝ ↦ 4 * (1 - 2 * h) ^ 2) (L := 4)
          (by fun_prop) (by norm_num)).add hε
      have hden : Tendsto (fun h ↦ (3 + 12 * h + (49 / 4) * h ^ 2) ^ 2 + ε h / h ^ 2)
          (𝓝[>] 0) (𝓝 9) := by
        simpa using (tendsto_nhdsGT_zero_of_cont (L := 9)
          (f := fun h : ℝ ↦ (3 + 12 * h + (49 / 4) * h ^ 2) ^ 2)
          (by fun_prop) (by norm_num)).add hε
      refine (hnum.div hden (by norm_num)).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 10)] with h hh
      simp only [Pi.div_apply]
      rw [ex1_minSubSmoothInd_two_one hh.1 (by linarith [hh.2]), ex1_globalSmoothInd_one hh.1]
      have hhne : h ^ 2 ≠ 0 := pow_ne_zero 2 hh.1.ne'
      rw [← mul_div_mul_right _ _ hhne]; congr 1 <;> · rw [add_mul, div_mul_cancel₀ _ hhne]; ring
    · have hnum : Tendsto (fun h ↦ (4 + (37 / 3) * h ^ 2) + ε h / h ^ 2) (𝓝[>] 0) (𝓝 4) := by
        simpa using (tendsto_nhdsGT_zero_of_cont (f := fun h : ℝ ↦ 4 + (37 / 3) * h ^ 2) (L := 4)
          (by fun_prop) (by norm_num)).add hε
      have hden : Tendsto (fun h ↦
          ((3 - (23 / 4) * h ^ 2) ^ 2 + (37 / 3) * h ^ 2 * (3 + (9 / 2) * h) ^ 2) + ε h / h ^ 2)
          (𝓝[>] 0) (𝓝 9) := by
        simpa using (tendsto_nhdsGT_zero_of_cont (L := 9)
          (f := fun h : ℝ ↦ (3 - (23 / 4) * h ^ 2) ^ 2 +
            (37 / 3) * h ^ 2 * (3 + (9 / 2) * h) ^ 2) (by fun_prop) (by norm_num)).add hε
      refine (hnum.div hden (by norm_num)).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 10)] with h hh
      simp only [Pi.div_apply]
      rw [ex1_minSubSmoothInd_two_two hh.1 hh.2.le, ex1_globalSmoothInd_two hh.1]
      have hhne : h ^ 2 ≠ 0 := pow_ne_zero 2 hh.1.ne'
      rw [← mul_div_mul_right _ _ hhne]; congr 1 <;> · rw [add_mul, div_mul_cancel₀ _ hhne]; ring
  rw [show (fun h ↦ swWeight false (minSubSmoothInd (ex1Nodes h) (ex1Data h) 5 2 k)
        (globalSmoothInd (ex1Nodes h) (ex1Data h) 5 (ex1Target h) k) (ε h) 3 3) =
      (fun q : ℝ ↦ 1 - (1 - q ^ 3) ^ 3) ∘ (fun h ↦
        (minSubSmoothInd (ex1Nodes h) (ex1Data h) 5 2 k + ε h) /
          (globalSmoothInd (ex1Nodes h) (ex1Data h) 5 (ex1Target h) k + ε h)) by
    ext h; simp [swWeight_def]]
  exact (houter.tendsto (4 / 9)).comp hratio

/-- Asymptotic limit of the simple weights `ω_1` and `ω_2` under `0 ≤ ε(h) ≤ C * h ^ 3`. -/
theorem ex1_swWeight_tendsto {ε : ℝ → ℝ} {C h₀ : ℝ} (hh₀ : 0 < h₀)
    (hε0 : ∀ h ∈ Set.Ioo 0 h₀, 0 ≤ ε h) (hεC : ∀ h ∈ Set.Ioo 0 h₀, ε h ≤ C * h ^ 3)
    {k : ℕ} (hk : k ∈ ({1, 2} : Finset ℕ)) :
    Tendsto (fun h ↦ swWeight false
      (minSubSmoothInd (ex1Nodes h) (ex1Data h) 5 2 k)
      (globalSmoothInd (ex1Nodes h) (ex1Data h) 5 (ex1Target h) k) (ε h) 3 3)
      (𝓝[>] 0) (𝓝 (1 - (1 - (4 / 9 : ℝ) ^ 3) ^ 3)) := by
  refine ex1_swWeight_tendsto_of_div_sq ?_ hk
  have hCh : Tendsto (fun h : ℝ ↦ C * h) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsGT_zero_of_cont (by fun_prop) (mul_zero C)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hCh ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT hh₀] with h hh; exact div_nonneg (hε0 h hh) (sq_nonneg h)
  · filter_upwards [Ioo_mem_nhdsGT hh₀] with h hh
    have hhne : h ≠ 0 := hh.1.ne'
    exact (div_le_div_of_nonneg_right (hεC h hh) (sq_nonneg h)).trans_eq (by field_simp [hhne])

/-- Asymptotic limit of the simple weights `ω_1` and `ω_2` at `ε = 0`. -/
theorem ex1_swWeight_tendsto_zero {k : ℕ} (hk : k ∈ ({1, 2} : Finset ℕ)) :
    Tendsto (fun h ↦ swWeight false
      (minSubSmoothInd (ex1Nodes h) (ex1Data h) 5 2 k)
      (globalSmoothInd (ex1Nodes h) (ex1Data h) 5 (ex1Target h) k) 0 3 3)
      (𝓝[>] 0) (𝓝 (1 - (1 - (4 / 9 : ℝ) ^ 3) ^ 3)) :=
  ex1_swWeight_tendsto_of_div_sq (by simp) hk

/-- The true simple-weight limit `1 - (1 - (4 / 9) ^ 3) ^ 3` differs from the value
`(1 - (2 / 3) ^ 3) ^ 3` stated in the source prose. -/
theorem ex1_swWeight_limit_ne_paper :
    (1 - (2 / 3 : ℝ) ^ 3) ^ 3 ≠ 1 - (1 - (4 / 9 : ℝ) ^ 3) ^ 3 := by norm_num

/-- Uniform data bound `|ex1Data h m| ≤ 50` for `0 < h ≤ 1` and `m ≤ 5`. -/
theorem ex1_data_le_50 {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) {m : ℕ} (hm : m ≤ 5) :
    |ex1Data h m| ≤ 50 := by
  have hxm : |ex1Nodes h m| ≤ 7 / 2 := by
    simp only [ex1Nodes_apply]
    have hmR : (0 : ℝ) ≤ (m : ℝ) ∧ (m : ℝ) ≤ 5 := ⟨Nat.cast_nonneg m, by exact_mod_cast hm⟩
    rw [abs_le]; constructor <;> nlinarith
  rw [ex1Data_apply, ex1Func_def]
  split_ifs
  · rw [abs_pow]; nlinarith [abs_nonneg (ex1Nodes h m)]
  · refine (abs_add_le _ _).trans ?_; rw [abs_one, abs_pow]
    linarith [pow_le_pow_left₀ (abs_nonneg (ex1Nodes h m)) hxm 3]

/-- Exact extrapolation polynomial errors for `k = 0, 1, 2` and uniform Lebesgue-constant bound
across all `k ≤ 5` on Example 1 for `0 < h ≤ 1`. -/
theorem ex1_poly_errors {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) :
    (extrapPoly (ex1Nodes h) (ex1Data h) (greedyLeft (ex1Nodes h) 5 (ex1Target h) 0) 0).eval
        (ex1Target h) - ex1Func (ex1Target h) =
        -3 * h - 18 * h ^ 2 - (109 / 4) * h ^ 3 ∧
      (extrapPoly (ex1Nodes h) (ex1Data h) (greedyLeft (ex1Nodes h) 5 (ex1Target h) 1) 1).eval
        (ex1Target h) - ex1Func (ex1Target h) = -6 * h ^ 2 - 15 * h ^ 3 ∧
      (extrapPoly (ex1Nodes h) (ex1Data h) (greedyLeft (ex1Nodes h) 5 (ex1Target h) 2) 2).eval
        (ex1Target h) - ex1Func (ex1Target h) = -6 * h ^ 3 ∧
      ∀ k ≤ 5,
        |(extrapPoly (ex1Nodes h) (ex1Data h) (greedyLeft (ex1Nodes h) 5 (ex1Target h) k) k).eval
          (ex1Target h) - ex1Func (ex1Target h)| ≤
          (∑ m ∈ Finset.Icc 0 5, lebesgueConstUnif (5 - m) m 6) * 50 + 100 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ex1_greedyLeft_eq hh (by decide), Nat.sub_zero, extrapPoly_zero, Polynomial.eval_C,
      ex1Data_of_three_le hh (by decide), ex1Func_ex1Target hh]
    simp only [ex1Nodes_apply]; ring
  · rw [ex1_greedyLeft_eq hh (by decide), ex1_extrapPoly_one_four hh, shiftQuadPoly_eval,
      ex1Func_ex1Target hh]
    simp only [ex1Target_apply]; ring
  · rw [ex1_greedyLeft_eq hh (by decide), ex1_extrapPoly_two_three hh, shiftQuadPoly_eval,
      ex1Func_ex1Target hh]
    simp only [ex1Target_apply]; ring
  · intro k hk
    rw [ex1_greedyLeft_eq hh hk]
    have hx_eq : ∀ m, ex1Nodes h m = (1 - (5 / 2) * h) + (m : ℝ) * h := fun m ↦ by
      simp only [ex1Nodes_apply]; ring
    have htar : ex1Target h = (1 - (5 / 2) * h) + 6 * h := by simp only [ex1Target_apply]; ring
    rw [htar]
    have heval := abs_eval_extrapPoly_unif_le (u := ex1Data h) (α := 6) hh.ne' hx_eq (5 - k) k
      fun i hi ↦ ex1_data_le_50 hh hh1 (m := i) (by have := (Finset.mem_Icc.mp hi).2; omega)
    have hLk : lebesgueConstUnif (5 - k) k 6 ≤
        ∑ m ∈ Finset.Icc 0 5, lebesgueConstUnif (5 - m) m 6 :=
      Finset.single_le_sum (fun m _ ↦ lebesgueConstUnif_nonneg (5 - m) m 6)
        (Finset.mem_Icc.mpr ⟨Nat.zero_le k, hk⟩)
    have htrue : |ex1Func ((1 - (5 / 2) * h) + 6 * h)| ≤ 100 := by
      rw [← htar, ex1Func_ex1Target hh, abs_of_pos (by positivity)]
      linarith [pow_le_pow_left₀ (by positivity) (show (1 : ℝ) + (7 / 2) * h ≤ 9 / 2 by linarith) 3]
    exact (abs_sub _ _).trans
      (by linarith [heval, htrue, mul_le_mul_of_nonneg_right hLk (by norm_num : (0 : ℝ) ≤ 50)])

end ExampleOne

end Papers.arxiv_2501_17106
