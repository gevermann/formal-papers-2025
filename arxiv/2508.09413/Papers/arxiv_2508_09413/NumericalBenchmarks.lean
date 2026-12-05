module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaorong Zou, "Trigonometric Interpolation
   Based Approach for Second Order Fredholm Integro-Differential Equations",
   arXiv:2508.09413 (v1), https://arxiv.org/abs/2508.09413v1. Original paper copyright (c) 2025
   Xiaorong Zou, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Collocation.SineInterpolation
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2508_09413.AnsatzCollocation
public import Papers.arxiv_2508_09413.SingularKernel
public import Papers.arxiv_2508_09413.TrigInterpolation

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-!
# Section 4 Numerical Benchmark Kernels, Boundary Matrices, Manufactured Solutions, and Witness

This module formalizes under standard Lean axioms the benchmark components from Table 1 and
Section 4 of Xiaorong Zou's paper: the four test kernels (`K₁`, `K₂`, `Exp`, `Sin`) with continuity
and interval integrability (including weakly singular exponents `γ > -1`), the four Table-5
boundary condition matrices with full-rank (`rank = 2`) proofs and boundary-jet evaluations, the
four smooth Section 4 target functions with explicit first and second derivatives, manufactured
FIDE solution consistency across all combinations of target functions, boundary matrices, and
kernels, the normalized 1D maximum error metric `max_e`, and both a continuous and an infinitely
smooth (`C^K` for every `K : ℕ`) cut-off joint intended-domain non-vacuity witness on `[0, 4]`
restricting to `[1, 3]`.

## Main declarations

* **Table 1 test kernels**: `Papers.arxiv_2508_09413.testKernelK1`,
  `Papers.arxiv_2508_09413.testKernelK2`, `Papers.arxiv_2508_09413.testKernelExp`,
  `Papers.arxiv_2508_09413.testKernelSin`, joint continuity theorems for `0 ≤ γ`, and
  `IntervalIntegrable` theorems against arbitrary continuous functions (for all `γ > -1`).
* **Table 5 boundary matrices**: `Papers.arxiv_2508_09413.bcNeumann`,
  `Papers.arxiv_2508_09413.bcDirichlet`, `Papers.arxiv_2508_09413.bcMix1`,
  `Papers.arxiv_2508_09413.bcMix2`, full-rank theorems `rank_bc* : D.rank = 2`, and
  `bc*_mulVec_boundaryJet` evaluation identities.
* **Section 4 target functions and manufactured FIDE solutions**:
  `Papers.arxiv_2508_09413.testFuncCosHalf`, `Papers.arxiv_2508_09413.testFuncCosThreeHalves`,
  `Papers.arxiv_2508_09413.testFuncExp`, `Papers.arxiv_2508_09413.testFuncSq`, smoothness and
  derivative identities, and `Papers.arxiv_2508_09413.section4_manufactured_fide_solutions`.
* **Normalized 1D maximum error and joint non-vacuity witnesses**:
  `Papers.arxiv_2508_09413.solutionEvalGrid`, `Papers.arxiv_2508_09413.solutionMaxError`,
  `Papers.arxiv_2508_09413.solutionMaxError_nonneg`,
  `Papers.arxiv_2508_09413.solutionMaxError_self_eq_zero`,
  `Papers.arxiv_2508_09413.solutionMaxError_eq_zero_of_eq_on_grid`,
  `Papers.arxiv_2508_09413.extended_fide_joint_nonvacuity_witness`, and
  `Papers.arxiv_2508_09413.extended_fide_smooth_extension_nonvacuity_witness`.

## Source correspondence

* `IDE_Fredholm.tex` (`arXiv:2508.09413v1`):
  * Section 2, Table 1 (`\label{tab:labels_test_dim2}`, lines 158–166): `testKernelK1`,
    `testKernelK2`, `testKernelExp`, `testKernelSin`.
  * Section 4, Equations (29)–(32) (lines 486–509): `testFuncCosHalf`, `testFuncCosThreeHalves`,
    `testFuncExp`, `testFuncSq`, `section4_manufactured_fide_solutions`.
  * Section 4, Table 5 (`\label{tab:test}`, lines 511–522): `bcNeumann`, `bcDirichlet`, `bcMix1`,
    `bcMix2`, `rank_bc*`, `bc*_mulVec_boundaryJet`.
  * Section 4, error metric `max_e` (lines 523–527): `solutionEvalGrid`, `solutionMaxError`.

## Source notes

None.
-/

public section

open scoped ContDiff

namespace Papers.arxiv_2508_09413

/-! ### 1. Benchmark Test Kernels: Continuity and Interval Integrability -/

/-- Power-law difference kernel `K₁(x, y) = |x - y|^γ`, unifying with `powerKernel`. -/
public noncomputable abbrev testKernelK1 : ℝ → ℝ → ℝ → ℝ := powerKernel

/-- Definitional unfolding of `testKernelK1`. -/
theorem testKernelK1_def (γ : ℝ) : testKernelK1 γ = fun x y ↦ |x - y| ^ γ := by
  ext x y; exact powerKernel_apply γ x y

/-- Pointwise evaluation formula for `testKernelK1`. -/
@[grind =]
theorem testKernelK1_apply (γ x y : ℝ) : testKernelK1 γ x y = |x - y| ^ γ :=
  powerKernel_apply γ x y

/-- Symmetry of `testKernelK1`: `K₁(x, y) = K₁(y, x)`. -/
theorem testKernelK1_symm (γ x y : ℝ) : testKernelK1 γ x y = testKernelK1 γ y x := by
  simp only [testKernelK1_apply, abs_sub_comm]

/-- Quadratic power-law kernel `K₂(x, y) = |x² - y²|^γ`. -/
noncomputable def testKernelK2 (γ x y : ℝ) : ℝ := |x ^ 2 - y ^ 2| ^ γ

/-- Definitional unfolding of `testKernelK2`. -/
theorem testKernelK2_def (γ : ℝ) : testKernelK2 γ = fun x y ↦ |x ^ 2 - y ^ 2| ^ γ := by rfl

/-- Pointwise evaluation formula for `testKernelK2`. -/
@[simp, grind =]
theorem testKernelK2_apply (γ x y : ℝ) : testKernelK2 γ x y = |x ^ 2 - y ^ 2| ^ γ := by rfl

/-- Symmetry of `testKernelK2`: `K₂(x, y) = K₂(y, x)`. -/
theorem testKernelK2_symm (γ x y : ℝ) : testKernelK2 γ x y = testKernelK2 γ y x := by
  simp only [testKernelK2_apply, abs_sub_comm]

/-- Exponential kernel `Exp(x, y) = exp(x + y)`. -/
noncomputable def testKernelExp (x y : ℝ) : ℝ := Real.exp (x + y)

/-- Definitional unfolding of `testKernelExp`. -/
theorem testKernelExp_def : testKernelExp = fun x y ↦ Real.exp (x + y) := by rfl

/-- Pointwise evaluation formula for `testKernelExp`. -/
@[simp, grind =]
theorem testKernelExp_apply (x y : ℝ) : testKernelExp x y = Real.exp (x + y) := by rfl

/-- Symmetry of `testKernelExp`: `Exp(x, y) = Exp(y, x)`. -/
theorem testKernelExp_symm (x y : ℝ) : testKernelExp x y = testKernelExp y x := by
  simp only [testKernelExp_apply, add_comm]

/-- Trigonometric kernel `Sin(x, y) = sin(x + y)`. -/
noncomputable def testKernelSin (x y : ℝ) : ℝ := Real.sin (x + y)

/-- Definitional unfolding of `testKernelSin`. -/
theorem testKernelSin_def : testKernelSin = fun x y ↦ Real.sin (x + y) := by rfl

/-- Pointwise evaluation formula for `testKernelSin`. -/
@[simp, grind =]
theorem testKernelSin_apply (x y : ℝ) : testKernelSin x y = Real.sin (x + y) := by rfl

/-- Symmetry of `testKernelSin`: `Sin(x, y) = Sin(y, x)`. -/
theorem testKernelSin_symm (x y : ℝ) : testKernelSin x y = testKernelSin y x := by
  simp only [testKernelSin_apply, add_comm]

/-- Joint continuity of `testKernelK1 γ` on `ℝ × ℝ` whenever `0 ≤ γ`. -/
theorem continuous_testKernelK1 {γ : ℝ} (hγ : 0 ≤ γ) :
    Continuous (fun p : ℝ × ℝ ↦ testKernelK1 γ p.1 p.2) := by
  have h : Continuous (fun p : ℝ × ℝ ↦ |p.1 - p.2|) := by fun_prop
  simpa only [testKernelK1_apply] using h.rpow_const fun _ ↦ Or.inr hγ

/-- Joint continuity of `testKernelK2 γ` on `ℝ × ℝ` whenever `0 ≤ γ`. -/
theorem continuous_testKernelK2 {γ : ℝ} (hγ : 0 ≤ γ) :
    Continuous (fun p : ℝ × ℝ ↦ testKernelK2 γ p.1 p.2) := by
  have h : Continuous (fun p : ℝ × ℝ ↦ |p.1 ^ 2 - p.2 ^ 2|) := by fun_prop
  simpa only [testKernelK2_apply] using h.rpow_const fun _ ↦ Or.inr hγ

/-- Joint continuity of `testKernelExp` on `ℝ × ℝ`. -/
theorem continuous_testKernelExp : Continuous (fun p : ℝ × ℝ ↦ testKernelExp p.1 p.2) := by
  simp only [testKernelExp_apply]; fun_prop

/-- Joint continuity of `testKernelSin` on `ℝ × ℝ`. -/
theorem continuous_testKernelSin : Continuous (fun p : ℝ × ℝ ↦ testKernelSin p.1 p.2) := by
  simp only [testKernelSin_apply]; fun_prop

/-- Interval integrability of the weakly singular kernel slice `t ↦ |x - t|^γ` on any interval
`s..e` whenever `-1 < γ`. -/
theorem intervalIntegrable_testKernelK1 {γ : ℝ} (hγ : -1 < γ) (x s e : ℝ) :
    IntervalIntegrable (fun t ↦ testKernelK1 γ x t) MeasureTheory.volume s e :=
  intervalIntegrable_powerKernel hγ x s e

/-- Interval integrability of `t ↦ testKernelK1 γ x t * f t` on any interval `s..e` for `-1 < γ`
and any function `f` continuous on `Set.uIcc s e`. -/
theorem intervalIntegrable_testKernelK1_mul {γ : ℝ} (hγ : -1 < γ) {f : ℝ → ℝ} {x s e : ℝ}
    (hf : ContinuousOn f (Set.uIcc s e)) :
    IntervalIntegrable (fun t ↦ testKernelK1 γ x t * f t) MeasureTheory.volume s e :=
  intervalIntegrable_powerKernel_mul hγ x s e hf

/-- Interval integrability of `t ↦ testKernelK2 γ x t * f t` on `[s, e]` for all `-1 < γ` when
`0 < s ≤ e`, `x ∈ [s, e]`, and `f` is continuous on `[s, e]`, via the factorization
`|x² - t²|^γ = |x - t|^γ * (x + t)^γ` with `x + t ≥ 2 s > 0`. -/
theorem intervalIntegrable_testKernelK2_mul {γ : ℝ} (hγ : -1 < γ) {f : ℝ → ℝ} {s e x : ℝ}
    (hs : 0 < s) (hse : s ≤ e) (hx : x ∈ Set.Icc s e) (hf : ContinuousOn f (Set.Icc s e)) :
    IntervalIntegrable (fun t ↦ testKernelK2 γ x t * f t) MeasureTheory.volume s e := by
  have hpos : ∀ t ∈ Set.Icc s e, 0 < x + t := fun t ht ↦ by linarith [hx.1, ht.1]
  have hcont_sum : ContinuousOn (fun t : ℝ ↦ (x + t) ^ γ) (Set.Icc s e) :=
    (continuousOn_const.add continuousOn_id).rpow_const fun t ht ↦ Or.inl (hpos t ht).ne'
  have hcont_prod : ContinuousOn (fun t : ℝ ↦ (x + t) ^ γ * f t) (Set.uIcc s e) := by
    rw [Set.uIcc_of_le hse]; exact hcont_sum.mul hf
  refine ((intervalIntegrable_testKernelK1 hγ x s e).mul_continuousOn hcont_prod).congr
    fun t ht ↦ ?_
  rw [Set.uIoc_of_le hse] at ht
  have hxt : 0 ≤ x + t := (hpos t ⟨ht.1.le, ht.2⟩).le
  have hfac : |x ^ 2 - t ^ 2| ^ γ = |x - t| ^ γ * (x + t) ^ γ := by
    rw [show x ^ 2 - t ^ 2 = (x - t) * (x + t) by ring, abs_mul, abs_of_nonneg hxt,
      Real.mul_rpow (abs_nonneg _) hxt]
  simp only [testKernelK1_apply, testKernelK2_apply, hfac, mul_assoc]

/-- Interval integrability of `t ↦ testKernelExp x t * f t` on any interval `s..e` for any `f`
continuous on `Set.uIcc s e`. -/
theorem intervalIntegrable_testKernelExp_mul {f : ℝ → ℝ} {x s e : ℝ}
    (hf : ContinuousOn f (Set.uIcc s e)) :
    IntervalIntegrable (fun t ↦ testKernelExp x t * f t) MeasureTheory.volume s e :=
  ((Real.continuous_exp.comp (continuous_const.add continuous_id)).continuousOn.mul
    hf).intervalIntegrable

/-- Interval integrability of `t ↦ testKernelSin x t * f t` on any interval `s..e` for any `f`
continuous on `Set.uIcc s e`. -/
theorem intervalIntegrable_testKernelSin_mul {f : ℝ → ℝ} {x s e : ℝ}
    (hf : ContinuousOn f (Set.uIcc s e)) :
    IntervalIntegrable (fun t ↦ testKernelSin x t * f t) MeasureTheory.volume s e :=
  ((Real.continuous_sin.comp (continuous_const.add continuous_id)).continuousOn.mul
    hf).intervalIntegrable

/-! ### 2. Boundary Condition Matrices and Rank-2 Verification -/

/-- Boundary matrix enforcing `(v(s), v'(s))` (Cauchy/initial-value boundary data). -/
def bcNeumann : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0]]

/-- Definitional unfolding of `bcNeumann`. -/
theorem bcNeumann_def : bcNeumann = Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0]] := by rfl

/-- Dirichlet boundary matrix enforcing `(v(s), v(e))`. -/
def bcDirichlet : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of ![![1, 0, 0, 0], ![0, 0, 1, 0]]

/-- Definitional unfolding of `bcDirichlet`. -/
theorem bcDirichlet_def : bcDirichlet = Matrix.of ![![1, 0, 0, 0], ![0, 0, 1, 0]] := by rfl

/-- Mixed boundary matrix `Mix₁` enforcing `(v(s), v'(e))`. -/
def bcMix1 : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of ![![1, 0, 0, 0], ![0, 0, 0, 1]]

/-- Definitional unfolding of `bcMix1`. -/
theorem bcMix1_def : bcMix1 = Matrix.of ![![1, 0, 0, 0], ![0, 0, 0, 1]] := by rfl

/-- Mixed boundary matrix `Mix₂` enforcing `(v(s) + v'(s), v(e) + v'(e))`. -/
def bcMix2 : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of ![![1, 1, 0, 0], ![0, 0, 1, 1]]

/-- Definitional unfolding of `bcMix2`. -/
theorem bcMix2_def : bcMix2 = Matrix.of ![![1, 1, 0, 0], ![0, 0, 1, 1]] := by rfl

private lemma rank_eq_two_of_mul_transpose_det_ne_zero {D : Matrix (Fin 2) (Fin 4) ℝ}
    (hdet : (D * D.transpose).det ≠ 0) : D.rank = 2 := by
  rw [← Matrix.rank_self_mul_transpose]
  exact Matrix.rank_of_det_ne_zero hdet

/-- `bcNeumann` has full row rank `2`. -/
theorem rank_bcNeumann : bcNeumann.rank = 2 := by
  refine rank_eq_two_of_mul_transpose_det_ne_zero ?_
  rw [Matrix.det_fin_two]
  simp [bcNeumann, Matrix.mul_apply, Fin.sum_univ_four]

/-- `bcDirichlet` has full row rank `2`. -/
theorem rank_bcDirichlet : bcDirichlet.rank = 2 := by
  refine rank_eq_two_of_mul_transpose_det_ne_zero ?_
  rw [Matrix.det_fin_two]
  simp [bcDirichlet, Matrix.mul_apply, Fin.sum_univ_four]

/-- `bcMix1` has full row rank `2`. -/
theorem rank_bcMix1 : bcMix1.rank = 2 := by
  refine rank_eq_two_of_mul_transpose_det_ne_zero ?_
  rw [Matrix.det_fin_two]
  simp [bcMix1, Matrix.mul_apply, Fin.sum_univ_four]

/-- `bcMix2` has full row rank `2`. -/
theorem rank_bcMix2 : bcMix2.rank = 2 := by
  refine rank_eq_two_of_mul_transpose_det_ne_zero ?_
  rw [Matrix.det_fin_two]
  simp [bcMix2, Matrix.mul_apply, Fin.sum_univ_four]

/-- Action of `bcNeumann` on `boundaryJet s e y`: extracts `(y(s), y'(s))ᵀ`. -/
theorem bcNeumann_mulVec_boundaryJet (s e : ℝ) (y : ℝ → ℝ) :
    bcNeumann.mulVec (boundaryJet s e y) = ![y s, derivWithin y (Set.Icc s e) s] := by
  ext i; fin_cases i <;>
    simp [bcNeumann, boundaryJet_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- Action of `bcDirichlet` on `boundaryJet s e y`: extracts `(y(s), y(e))ᵀ`. -/
theorem bcDirichlet_mulVec_boundaryJet (s e : ℝ) (y : ℝ → ℝ) :
    bcDirichlet.mulVec (boundaryJet s e y) = ![y s, y e] := by
  ext i; fin_cases i <;>
    simp [bcDirichlet, boundaryJet_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- Action of `bcMix1` on `boundaryJet s e y`: extracts `(y(s), y'(e))ᵀ`. -/
theorem bcMix1_mulVec_boundaryJet (s e : ℝ) (y : ℝ → ℝ) :
    bcMix1.mulVec (boundaryJet s e y) = ![y s, derivWithin y (Set.Icc s e) e] := by
  ext i; fin_cases i <;>
    simp [bcMix1, boundaryJet_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- Action of `bcMix2` on `boundaryJet s e y`: extracts `(y(s) + y'(s), y(e) + y'(e))ᵀ`. -/
theorem bcMix2_mulVec_boundaryJet (s e : ℝ) (y : ℝ → ℝ) :
    bcMix2.mulVec (boundaryJet s e y) =
      ![y s + derivWithin y (Set.Icc s e) s, y e + derivWithin y (Set.Icc s e) e] := by
  ext i; fin_cases i <;>
    simp [bcMix2, boundaryJet_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-! ### 3. Target Test Functions and Manufactured FIDE Solutions -/

/-- First benchmark target test function `f₁(x) = cos(π x / 2)`. -/
noncomputable def testFuncCosHalf (x : ℝ) : ℝ := Real.cos (Real.pi * x / 2)

/-- Definitional unfolding of `testFuncCosHalf`. -/
theorem testFuncCosHalf_def : testFuncCosHalf = fun x ↦ Real.cos (Real.pi * x / 2) := by rfl

/-- Pointwise evaluation formula for `testFuncCosHalf`. -/
@[simp, grind =]
theorem testFuncCosHalf_apply (x : ℝ) : testFuncCosHalf x = Real.cos (Real.pi * x / 2) := by rfl

/-- Second benchmark target test function `f₂(x) = cos(3 π x / 2)`. -/
noncomputable def testFuncCosThreeHalves (x : ℝ) : ℝ := Real.cos (3 * Real.pi * x / 2)

/-- Definitional unfolding of `testFuncCosThreeHalves`. -/
theorem testFuncCosThreeHalves_def :
    testFuncCosThreeHalves = fun x ↦ Real.cos (3 * Real.pi * x / 2) := by rfl

/-- Pointwise evaluation formula for `testFuncCosThreeHalves`. -/
@[simp, grind =]
theorem testFuncCosThreeHalves_apply (x : ℝ) :
    testFuncCosThreeHalves x = Real.cos (3 * Real.pi * x / 2) := by rfl

/-- Third benchmark target test function `f₃(x) = exp(x)`. -/
noncomputable def testFuncExp (x : ℝ) : ℝ := Real.exp x

/-- Definitional unfolding of `testFuncExp`. -/
theorem testFuncExp_def : testFuncExp = Real.exp := by rfl

/-- Pointwise evaluation formula for `testFuncExp`. -/
@[simp, grind =]
theorem testFuncExp_apply (x : ℝ) : testFuncExp x = Real.exp x := by rfl

/-- Fourth benchmark target test function `f₄(x) = x²`. -/
def testFuncSq (x : ℝ) : ℝ := x ^ 2

/-- Definitional unfolding of `testFuncSq`. -/
theorem testFuncSq_def : testFuncSq = fun x : ℝ ↦ x ^ 2 := by rfl

/-- Pointwise evaluation formula for `testFuncSq`. -/
@[simp, grind =]
theorem testFuncSq_apply (x : ℝ) : testFuncSq x = x ^ 2 := by rfl

/-- `testFuncCosHalf` is `C^∞` on `ℝ`. -/
theorem contDiff_testFuncCosHalf : ContDiff ℝ ⊤ testFuncCosHalf := by
  rw [testFuncCosHalf_def]
  exact Real.contDiff_cos.comp ((contDiff_const.mul contDiff_id).div_const 2)

/-- `testFuncCosHalf` is `C²` on `[1, 3]`. -/
theorem contDiffOn_two_testFuncCosHalf : ContDiffOn ℝ 2 testFuncCosHalf (Set.Icc (1 : ℝ) 3) :=
  (contDiff_testFuncCosHalf.of_le le_top).contDiffOn

/-- Derivative of `testFuncCosHalf` at any point `x : ℝ`. -/
theorem hasDerivAt_testFuncCosHalf (x : ℝ) :
    HasDerivAt testFuncCosHalf (-(Real.pi / 2) * Real.sin (Real.pi * x / 2)) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ Real.pi * t / 2) (Real.pi / 2) x := by
    simpa [mul_div_assoc] using ((hasDerivAt_id x).const_mul Real.pi).div_const 2
  simpa [testFuncCosHalf_def, neg_mul, mul_comm] using hlin.cos

/-- Explicit first derivative formula for `testFuncCosHalf`. -/
theorem deriv_testFuncCosHalf (x : ℝ) :
    deriv testFuncCosHalf x = -(Real.pi / 2) * Real.sin (Real.pi * x / 2) :=
  (hasDerivAt_testFuncCosHalf x).deriv

/-- Explicit second derivative formula for `testFuncCosHalf`. -/
theorem iteratedDeriv_two_testFuncCosHalf (x : ℝ) :
    iteratedDeriv 2 testFuncCosHalf x = -(Real.pi / 2) ^ 2 * Real.cos (Real.pi * x / 2) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv testFuncCosHalf = fun t ↦ -(Real.pi / 2) * Real.sin (Real.pi * t / 2) from
      funext deriv_testFuncCosHalf]
  have hlin : HasDerivAt (fun t : ℝ ↦ Real.pi * t / 2) (Real.pi / 2) x := by
    simpa [mul_div_assoc] using ((hasDerivAt_id x).const_mul Real.pi).div_const 2
  rw [(hlin.sin.const_mul (-(Real.pi / 2))).deriv]; ring

/-- `testFuncCosThreeHalves` is `C^∞` on `ℝ`. -/
theorem contDiff_testFuncCosThreeHalves : ContDiff ℝ ⊤ testFuncCosThreeHalves := by
  rw [testFuncCosThreeHalves_def]
  exact Real.contDiff_cos.comp ((contDiff_const.mul contDiff_id).div_const 2)

/-- `testFuncCosThreeHalves` is `C²` on `[1, 3]`. -/
theorem contDiffOn_two_testFuncCosThreeHalves :
    ContDiffOn ℝ 2 testFuncCosThreeHalves (Set.Icc (1 : ℝ) 3) :=
  (contDiff_testFuncCosThreeHalves.of_le le_top).contDiffOn

/-- Derivative of `testFuncCosThreeHalves` at any point `x : ℝ`. -/
theorem hasDerivAt_testFuncCosThreeHalves (x : ℝ) :
    HasDerivAt testFuncCosThreeHalves (-(3 * Real.pi / 2) * Real.sin (3 * Real.pi * x / 2)) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ 3 * Real.pi * t / 2) (3 * Real.pi / 2) x := by
    simpa [mul_div_assoc] using ((hasDerivAt_id x).const_mul (3 * Real.pi)).div_const 2
  simpa [testFuncCosThreeHalves_def, neg_mul, mul_comm] using hlin.cos

/-- Explicit first derivative formula for `testFuncCosThreeHalves`. -/
theorem deriv_testFuncCosThreeHalves (x : ℝ) :
    deriv testFuncCosThreeHalves x = -(3 * Real.pi / 2) * Real.sin (3 * Real.pi * x / 2) :=
  (hasDerivAt_testFuncCosThreeHalves x).deriv

/-- Explicit second derivative formula for `testFuncCosThreeHalves`. -/
theorem iteratedDeriv_two_testFuncCosThreeHalves (x : ℝ) :
    iteratedDeriv 2 testFuncCosThreeHalves x =
      -(3 * Real.pi / 2) ^ 2 * Real.cos (3 * Real.pi * x / 2) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv testFuncCosThreeHalves =
      fun t ↦ -(3 * Real.pi / 2) * Real.sin (3 * Real.pi * t / 2) from
      funext deriv_testFuncCosThreeHalves]
  have hlin : HasDerivAt (fun t : ℝ ↦ 3 * Real.pi * t / 2) (3 * Real.pi / 2) x := by
    simpa [mul_div_assoc] using ((hasDerivAt_id x).const_mul (3 * Real.pi)).div_const 2
  rw [(hlin.sin.const_mul (-(3 * Real.pi / 2))).deriv]; ring

/-- `testFuncExp` is `C^∞` on `ℝ`. -/
theorem contDiff_testFuncExp : ContDiff ℝ ⊤ testFuncExp := by
  rw [testFuncExp_def]; exact Real.contDiff_exp

/-- `testFuncExp` is `C²` on `[1, 3]`. -/
theorem contDiffOn_two_testFuncExp : ContDiffOn ℝ 2 testFuncExp (Set.Icc (1 : ℝ) 3) :=
  (contDiff_testFuncExp.of_le le_top).contDiffOn

/-- Derivative of `testFuncExp` at any point `x : ℝ`. -/
theorem hasDerivAt_testFuncExp (x : ℝ) : HasDerivAt testFuncExp (Real.exp x) x := by
  rw [testFuncExp_def]; exact Real.hasDerivAt_exp x

/-- Explicit first derivative formula for `testFuncExp`. -/
theorem deriv_testFuncExp (x : ℝ) : deriv testFuncExp x = Real.exp x :=
  (hasDerivAt_testFuncExp x).deriv

/-- Explicit second derivative formula for `testFuncExp`. -/
theorem iteratedDeriv_two_testFuncExp (x : ℝ) : iteratedDeriv 2 testFuncExp x = Real.exp x := by
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv testFuncExp = Real.exp from funext deriv_testFuncExp, Real.deriv_exp]

/-- `testFuncSq` is `C^∞` on `ℝ`. -/
theorem contDiff_testFuncSq : ContDiff ℝ ⊤ testFuncSq := by
  rw [testFuncSq_def]; exact contDiff_id.pow 2

/-- `testFuncSq` is `C²` on `[1, 3]`. -/
theorem contDiffOn_two_testFuncSq : ContDiffOn ℝ 2 testFuncSq (Set.Icc (1 : ℝ) 3) :=
  (contDiff_testFuncSq.of_le le_top).contDiffOn

/-- Derivative of `testFuncSq` at any point `x : ℝ`. -/
theorem hasDerivAt_testFuncSq (x : ℝ) : HasDerivAt testFuncSq (2 * x) x := by
  rw [testFuncSq_def]; simpa using hasDerivAt_pow 2 x

/-- Explicit first derivative formula for `testFuncSq`. -/
theorem deriv_testFuncSq (x : ℝ) : deriv testFuncSq x = 2 * x :=
  (hasDerivAt_testFuncSq x).deriv

/-- Explicit second derivative formula for `testFuncSq`. -/
theorem iteratedDeriv_two_testFuncSq (x : ℝ) : iteratedDeriv 2 testFuncSq x = 2 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv testFuncSq = fun t : ℝ ↦ 2 * t from funext deriv_testFuncSq]
  exact (by simpa using (hasDerivAt_id x).const_mul (2 : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x).deriv

private lemma derivWithin_Icc_eq_deriv_of_contDiff {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ⊤ f) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    derivWithin f (Set.Icc a b) x = deriv f x := by
  simpa only [iteratedDerivWithin_one, iteratedDeriv_one] using
    iteratedDerivWithin_eq_iteratedDeriv (n := 1) (uniqueDiffOn_Icc hab)
      (hf.contDiffAt.of_le le_top) hx

/-- General manufactured-solution bridge: instantiates `isFIDESolution_manufactured` on
`[s, e] = [1, 3]` with `p ≡ 1/10`, `q ≡ 1`, `μ ≡ 1` for any `C^∞` target function `f`, rewriting
restricted derivatives on `[1, 3]` to global `deriv` and `iteratedDeriv 2`. -/
theorem section4_manufactured_fide_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f)
    {k : ℝ → ℝ → ℝ}
    (hint : ∀ x ∈ Set.Icc (1 : ℝ) 3,
      IntervalIntegrable (fun t ↦ k x t * f t) MeasureTheory.volume 1 3)
    (D : Matrix (Fin 2) (Fin 4) ℝ) :
    IsFIDESolution 1 3 (fun _ ↦ (1 : ℝ) / 10) (fun _ ↦ 1)
      (fun x ↦ iteratedDeriv 2 f x - ((1 : ℝ) / 10) * deriv f x - f x -
        fredholmIntegralComponent 1 3 (fun _ ↦ 1) k f x)
      (fun _ ↦ 1) k D
      (D.mulVec ![f 1, deriv f 1, f 3, deriv f 3] 0)
      (D.mulVec ![f 1, deriv f 1, f 3, deriv f 3] 1) f := by
  have h13 : (1 : ℝ) < 3 := by norm_num
  have hd1 : ∀ x ∈ Set.Icc (1 : ℝ) 3, derivWithin f (Set.Icc (1 : ℝ) 3) x = deriv f x :=
    fun _ hx ↦ derivWithin_Icc_eq_deriv_of_contDiff h13 hf hx
  have hd2 : ∀ x ∈ Set.Icc (1 : ℝ) 3,
      iteratedDerivWithin 2 f (Set.Icc (1 : ℝ) 3) x = iteratedDeriv 2 f x :=
    fun _ hx ↦ iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc h13)
      (hf.contDiffAt.of_le le_top) hx
  have hjet : boundaryJet 1 3 f = ![f 1, deriv f 1, f 3, deriv f 3] := by
    rw [boundaryJet_def, hd1 1 (by norm_num), hd1 3 (by norm_num)]
  have hman := isFIDESolution_manufactured (s := 1) (e := 3)
    (fun _ ↦ (1 : ℝ) / 10) (fun _ ↦ 1) (fun _ ↦ 1) k D ((hf.of_le le_top).contDiffOn) hint
  rw [isFIDESolution_iff] at hman ⊢
  rcases hman with ⟨hcd, hint', heq, hbd⟩
  refine ⟨hcd, hint', fun x hx ↦ ?_, by simpa only [hjet] using hbd⟩
  have hx' := heq x hx
  simp only [odeComponent_apply] at hx' ⊢
  rw [hd1 x hx, hd2 x hx] at hx' ⊢
  linarith

/-- Manufactured FIDE solutions on `[1, 3]` with `p ≡ 1/10`, `q ≡ 1`, `μ ≡ 1`: every combination
of the four benchmark target functions, four boundary matrices, and four benchmark kernels (with
`γ > -1` for `K₁, K₂`) has `D.rank = 2` and satisfies `IsFIDESolution` with the manufactured
forcing `r` and boundary targets `(α, β)`. -/
theorem section4_manufactured_fide_solutions
    {f : ℝ → ℝ}
    (hf : f = testFuncCosHalf ∨ f = testFuncCosThreeHalves ∨ f = testFuncExp ∨ f = testFuncSq)
    {D : Matrix (Fin 2) (Fin 4) ℝ}
    (hD : D = bcNeumann ∨ D = bcDirichlet ∨ D = bcMix1 ∨ D = bcMix2)
    {k : ℝ → ℝ → ℝ}
    (hk : (∃ γ : ℝ, -1 < γ ∧ k = testKernelK1 γ) ∨
      (∃ γ : ℝ, -1 < γ ∧ k = testKernelK2 γ) ∨
      k = testKernelExp ∨ k = testKernelSin) :
    D.rank = 2 ∧
    IsFIDESolution 1 3 (fun _ ↦ (1 : ℝ) / 10) (fun _ ↦ 1)
      (fun x ↦ iteratedDeriv 2 f x - ((1 : ℝ) / 10) * deriv f x - f x -
        fredholmIntegralComponent 1 3 (fun _ ↦ 1) k f x)
      (fun _ ↦ 1) k D
      (D.mulVec ![f 1, deriv f 1, f 3, deriv f 3] 0)
      (D.mulVec ![f 1, deriv f 1, f 3, deriv f 3] 1) f := by
  have hrank : D.rank = 2 := by
    rcases hD with rfl | rfl | rfl | rfl
    · exact rank_bcNeumann
    · exact rank_bcDirichlet
    · exact rank_bcMix1
    · exact rank_bcMix2
  have hsmooth : ContDiff ℝ ⊤ f := by
    rcases hf with rfl | rfl | rfl | rfl
    · exact contDiff_testFuncCosHalf
    · exact contDiff_testFuncCosThreeHalves
    · exact contDiff_testFuncExp
    · exact contDiff_testFuncSq
  have hint : ∀ x ∈ Set.Icc (1 : ℝ) 3,
      IntervalIntegrable (fun t ↦ k x t * f t) MeasureTheory.volume 1 3 := by
    intro x hx
    rcases hk with ⟨γ, hγ, rfl⟩ | ⟨γ, hγ, rfl⟩ | rfl | rfl
    · exact intervalIntegrable_testKernelK1_mul hγ hsmooth.continuous.continuousOn
    · exact intervalIntegrable_testKernelK2_mul hγ (by norm_num) (by norm_num) hx
        hsmooth.continuous.continuousOn
    · exact intervalIntegrable_testKernelExp_mul hsmooth.continuous.continuousOn
    · exact intervalIntegrable_testKernelSin_mul hsmooth.continuous.continuousOn
  exact ⟨hrank, section4_manufactured_fide_of_contDiff hsmooth hint D⟩

/-- Homogeneous Dirichlet boundary values `α = 0, β = 0` for the benchmark function
`testFuncCosThreeHalves(x) = cos(3 π x / 2)` on `[1, 3]`. -/
theorem section4_dirichlet_cosThreeHalves_boundary_targets :
    bcDirichlet.mulVec (boundaryJet 1 3 testFuncCosThreeHalves) = ![0, 0] := by
  rw [bcDirichlet_mulVec_boundaryJet]
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero, testFuncCosThreeHalves_apply]
    rw [show 3 * Real.pi * 1 / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_two, neg_zero]
  · simp only [Fin.mk_one, Matrix.cons_val_one, testFuncCosThreeHalves_apply]
    rw [show 3 * Real.pi * 3 / 2 = Real.pi / 2 + (2 : ℕ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_nat_mul_two_pi, Real.cos_pi_div_two]

/-- Closed-form specialization of `section4_manufactured_fide_solutions` to
`f(x) = cos(3 π x / 2)`, `bcDirichlet`, and `testKernelK1 γ` (`γ > -1`) with homogeneous Dirichlet
targets `α = 0, β = 0`. -/
theorem section4_manufactured_fide_cosThreeHalves_dirichlet_K1 {γ : ℝ} (hγ : -1 < γ) :
    IsFIDESolution 1 3 (fun _ ↦ (1 : ℝ) / 10) (fun _ ↦ 1)
      (fun x ↦ -(3 * Real.pi / 2) ^ 2 * Real.cos (3 * Real.pi * x / 2) +
        ((1 : ℝ) / 10) * (3 * Real.pi / 2) * Real.sin (3 * Real.pi * x / 2) -
        Real.cos (3 * Real.pi * x / 2) -
        ∫ t in (1 : ℝ)..3, |x - t| ^ γ * Real.cos (3 * Real.pi * t / 2))
      (fun _ ↦ 1) (testKernelK1 γ) bcDirichlet 0 0 testFuncCosThreeHalves := by
  have hsol := (section4_manufactured_fide_solutions (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))
    (Or.inl ⟨γ, hγ, rfl⟩)).2
  have hd1 := fun x hx ↦ derivWithin_Icc_eq_deriv_of_contDiff (by norm_num : (1 : ℝ) < 3)
    contDiff_testFuncCosThreeHalves (x := x) hx
  have hbd : bcDirichlet.mulVec
      ![testFuncCosThreeHalves 1, deriv testFuncCosThreeHalves 1,
        testFuncCosThreeHalves 3, deriv testFuncCosThreeHalves 3] = ![0, 0] := by
    rw [← hd1 1 (by norm_num), ← hd1 3 (by norm_num), ← boundaryJet_def]
    exact section4_dirichlet_cosThreeHalves_boundary_targets
  rw [hbd] at hsol
  simpa only [iteratedDeriv_two_testFuncCosThreeHalves, deriv_testFuncCosThreeHalves,
    testFuncCosThreeHalves_apply, fredholmIntegralComponent_apply, testKernelK1_apply, one_mul,
    mul_neg, neg_mul, sub_neg_eq_add, mul_assoc, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons] using hsol

/-! ### 4. Normalized 1D Maximum Error Metric `max_e` -/

/-- Finite evaluation index set `S_e = {k ∈ {0, ..., 2 * M} | o + x_k^p ∈ [s, e]}`, where
`x_k^p = periodicGrid b (2 * M) k` are the `2 * M + 1` evenly spaced nodes on `[-b, b]` (with
`o = cutoffOrigin s δ = 0` whenever `s = δ`, and `M = 2^10` giving `2 * M = 2^11`). -/
noncomputable def solutionEvalGrid (s e δ : ℝ) (M : ℕ) : Finset ℕ :=
  let o := cutoffOrigin s δ
  let b := cutoffHalfPeriod s e δ
  have := Classical.decPred fun k : ℕ ↦ o + periodicGrid b (2 * M) k ∈ Set.Icc s e
  (Finset.Iic (2 * M)).filter fun k ↦ o + periodicGrid b (2 * M) k ∈ Set.Icc s e

/-- Definitional unfolding of `solutionEvalGrid`. -/
theorem solutionEvalGrid_def (s e δ : ℝ) (M : ℕ) :
    solutionEvalGrid s e δ M =
      let o := cutoffOrigin s δ
      let b := cutoffHalfPeriod s e δ
      have := Classical.decPred fun k : ℕ ↦ o + periodicGrid b (2 * M) k ∈ Set.Icc s e
      (Finset.Iic (2 * M)).filter fun k ↦ o + periodicGrid b (2 * M) k ∈ Set.Icc s e := by rfl

/-- Membership characterization for `solutionEvalGrid`. -/
@[simp]
theorem mem_solutionEvalGrid_iff {s e δ : ℝ} {M k : ℕ} :
    k ∈ solutionEvalGrid s e δ M ↔
      k ≤ 2 * M ∧
        cutoffOrigin s δ + periodicGrid (cutoffHalfPeriod s e δ) (2 * M) k ∈ Set.Icc s e := by
  simp only [solutionEvalGrid, Finset.mem_filter, Finset.mem_Iic]

/-- Midpoint index `1536` belongs to the benchmark evaluation grid `solutionEvalGrid 1 3 1 (2 ^ 10)`
(corresponding to evaluation node `x = 2 ∈ [1, 3]` on `2^11 + 1` points over `[-4, 4]`). -/
theorem solutionEvalGrid_section4_midpoint_mem : 1536 ∈ solutionEvalGrid 1 3 1 (2 ^ 10) := by
  rw [mem_solutionEvalGrid_iff]
  norm_num [cutoffOrigin_def, cutoffHalfPeriod_def, periodicGrid_def]

/-- The benchmark evaluation grid `solutionEvalGrid 1 3 1 (2 ^ 10)` is nonempty. -/
theorem solutionEvalGrid_section4_nonempty : (solutionEvalGrid 1 3 1 (2 ^ 10)).Nonempty :=
  ⟨1536, solutionEvalGrid_section4_midpoint_mem⟩

/-- Normalized 1D maximum error `max_e = max_{x ∈ S_e} |f(x) - v(x)| / max_{x ∈ S_e} |f(x)|`
over `solutionEvalGrid s e δ M` (totalized to `0` if `S_e` is empty). -/
noncomputable def solutionMaxError (s e δ : ℝ) (M : ℕ) (f v : ℝ → ℝ) : ℝ :=
  if hSe : (solutionEvalGrid s e δ M).Nonempty then
    ((solutionEvalGrid s e δ M).sup' hSe fun k ↦
      let x := cutoffOrigin s δ + periodicGrid (cutoffHalfPeriod s e δ) (2 * M) k
      |f x - v x|) /
    ((solutionEvalGrid s e δ M).sup' hSe fun k ↦
      let x := cutoffOrigin s δ + periodicGrid (cutoffHalfPeriod s e δ) (2 * M) k
      |f x|)
  else 0

/-- Definitional unfolding of `solutionMaxError`. -/
theorem solutionMaxError_def (s e δ : ℝ) (M : ℕ) (f v : ℝ → ℝ) :
    solutionMaxError s e δ M f v =
      if hSe : (solutionEvalGrid s e δ M).Nonempty then
        ((solutionEvalGrid s e δ M).sup' hSe fun k ↦
          let x := cutoffOrigin s δ + periodicGrid (cutoffHalfPeriod s e δ) (2 * M) k
          |f x - v x|) /
        ((solutionEvalGrid s e δ M).sup' hSe fun k ↦
          let x := cutoffOrigin s δ + periodicGrid (cutoffHalfPeriod s e δ) (2 * M) k
          |f x|)
      else 0 := by rfl

/-- Nonnegativity of `solutionMaxError`. -/
theorem solutionMaxError_nonneg (s e δ : ℝ) (M : ℕ) (f v : ℝ → ℝ) :
    0 ≤ solutionMaxError s e δ M f v := by
  rw [solutionMaxError_def]
  split_ifs with hSe
  · rcases hSe with ⟨k₀, hk₀⟩
    exact div_nonneg
      (le_trans (abs_nonneg _) (Finset.le_sup' (fun k : ℕ ↦
        |f (cutoffOrigin s δ + periodicGrid (cutoffHalfPeriod s e δ) (2 * M) k) -
          v (cutoffOrigin s δ + periodicGrid (cutoffHalfPeriod s e δ) (2 * M) k)|) hk₀))
      (le_trans (abs_nonneg _) (Finset.le_sup' (fun k : ℕ ↦
        |f (cutoffOrigin s δ + periodicGrid (cutoffHalfPeriod s e δ) (2 * M) k)|) hk₀))
  · exact le_rfl

/-- Exact vanishing of `solutionMaxError` whenever `v` agrees with `f` at every node of
`solutionEvalGrid s e δ M`. -/
theorem solutionMaxError_eq_zero_of_eq_on_grid {s e δ : ℝ} {M : ℕ} {f v : ℝ → ℝ}
    (heq : ∀ k ∈ solutionEvalGrid s e δ M,
      v (cutoffOrigin s δ + periodicGrid (cutoffHalfPeriod s e δ) (2 * M) k) =
        f (cutoffOrigin s δ + periodicGrid (cutoffHalfPeriod s e δ) (2 * M) k)) :
    solutionMaxError s e δ M f v = 0 := by
  rw [solutionMaxError_def]
  split_ifs with hSe
  · have hnum : ((solutionEvalGrid s e δ M).sup' hSe fun k ↦
        let x := cutoffOrigin s δ + periodicGrid (cutoffHalfPeriod s e δ) (2 * M) k
        |f x - v x|) = 0 := by
      refine le_antisymm (Finset.sup'_le hSe _ fun k hk ↦ ?_) ?_
      · dsimp only; rw [heq k hk, sub_self, abs_zero]
      · rcases hSe with ⟨k₀, hk₀⟩
        exact le_trans (abs_nonneg _) (Finset.le_sup' (fun k : ℕ ↦
          |f (cutoffOrigin s δ + periodicGrid (cutoffHalfPeriod s e δ) (2 * M) k) -
            v (cutoffOrigin s δ + periodicGrid (cutoffHalfPeriod s e δ) (2 * M) k)|) hk₀)
    rw [hnum, zero_div]
  · rfl

/-- Exact vanishing `solutionMaxError s e δ M f f = 0` when evaluating `f` against itself. -/
theorem solutionMaxError_self_eq_zero (s e δ : ℝ) (M : ℕ) (f : ℝ → ℝ) :
    solutionMaxError s e δ M f f = 0 :=
  solutionMaxError_eq_zero_of_eq_on_grid fun _ _ ↦ rfl

/-- Strict positivity of `solutionMaxError` whenever `f` and `v` disagree at some evaluation grid
node and `f` is nonzero at some evaluation grid node. -/
theorem solutionMaxError_pos_of_ne_on_grid {s e δ : ℝ} {M : ℕ} {f v : ℝ → ℝ}
    {k₁ k₂ : ℕ} (hk₁ : k₁ ∈ solutionEvalGrid s e δ M) (hk₂ : k₂ ∈ solutionEvalGrid s e δ M)
    (hne : f (cutoffOrigin s δ + periodicGrid (cutoffHalfPeriod s e δ) (2 * M) k₁) ≠
      v (cutoffOrigin s δ + periodicGrid (cutoffHalfPeriod s e δ) (2 * M) k₁))
    (hfz : f (cutoffOrigin s δ + periodicGrid (cutoffHalfPeriod s e δ) (2 * M) k₂) ≠ 0) :
    0 < solutionMaxError s e δ M f v := by
  have hSe : (solutionEvalGrid s e δ M).Nonempty := ⟨k₁, hk₁⟩
  rw [solutionMaxError_def]
  simp only [hSe, ↓reduceDIte]
  exact div_pos
    (lt_of_lt_of_le (abs_pos.mpr (sub_ne_zero.mpr hne)) (Finset.le_sup' (fun k : ℕ ↦
      |f (cutoffOrigin s δ + periodicGrid (cutoffHalfPeriod s e δ) (2 * M) k) -
        v (cutoffOrigin s δ + periodicGrid (cutoffHalfPeriod s e δ) (2 * M) k)|) hk₁))
    (lt_of_lt_of_le (abs_pos.mpr hfz) (Finset.le_sup' (fun k : ℕ ↦
      |f (cutoffOrigin s δ + periodicGrid (cutoffHalfPeriod s e δ) (2 * M) k)|) hk₂))

/-! ### 5. Joint Intended-Domain Non-Vacuity Witness for the Extended FIDE -/

/-- Continuous cut-off function `h(x) = max(0, min(1, √2 sin(π x / 4)))` on `[0, 4]` with
`h = 1` on `[1, 3]` and `h(0) = h(4) = 0`. -/
private noncomputable def witnessCutoff04 (x : ℝ) : ℝ :=
  max 0 (min 1 (Real.sqrt 2 * Real.sin (Real.pi * x / 4)))

private lemma witnessCutoff04_mul_max_eq_sin {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 4) :
    witnessCutoff04 x * max (Real.sqrt 2 / 2) (Real.sin (Real.pi * x / 4)) =
      Real.sin (Real.pi * x / 4) := by
  have hsin_nn : 0 ≤ Real.sin (Real.pi * x / 4) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos, hx.1])
      (by nlinarith [Real.pi_pos, hx.2])
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  by_cases hcmp : Real.sin (Real.pi * x / 4) ≤ Real.sqrt 2 / 2
  · have hle1 : Real.sqrt 2 * Real.sin (Real.pi * x / 4) ≤ 1 := by
      have h1 := mul_le_mul_of_nonneg_left hcmp (Real.sqrt_nonneg 2); linarith
    rw [witnessCutoff04, min_eq_right hle1,
      max_eq_right (mul_nonneg (Real.sqrt_nonneg 2) hsin_nn), max_eq_left hcmp]
    calc Real.sqrt 2 * Real.sin (Real.pi * x / 4) * (Real.sqrt 2 / 2)
        = (Real.sqrt 2 * Real.sqrt 2) / 2 * Real.sin (Real.pi * x / 4) := by ring
      _ = Real.sin (Real.pi * x / 4) := by rw [hsq2]; ring
  · push Not at hcmp
    have hge1 : 1 ≤ Real.sqrt 2 * Real.sin (Real.pi * x / 4) := by
      have h1 := mul_le_mul_of_nonneg_left hcmp.le (Real.sqrt_nonneg 2); linarith
    rw [witnessCutoff04, min_eq_left hge1, max_eq_right (by norm_num : (0 : ℝ) ≤ 1),
      max_eq_right hcmp.le, one_mul]

private lemma witnessCutoff04_eq_one {x : ℝ} (hx : x ∈ Set.Icc (1 : ℝ) 3) :
    witnessCutoff04 x = 1 := by
  have hsin_ge : Real.sqrt 2 / 2 ≤ Real.sin (Real.pi * x / 4) := by
    by_cases hx2 : x ≤ 2
    · rw [← Real.sin_pi_div_four]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two
        (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos, hx2])
        (by nlinarith [Real.pi_pos, hx.1])
    · push Not at hx2
      rw [← Real.sin_pi_div_four,
        show Real.sin (Real.pi * x / 4) = Real.sin (Real.pi * (4 - x) / 4) by
          rw [show Real.pi * (4 - x) / 4 = Real.pi - Real.pi * x / 4 by ring, Real.sin_pi_sub]]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two
        (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos, hx2])
        (by nlinarith [Real.pi_pos, hx.2])
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hge1 : 1 ≤ Real.sqrt 2 * Real.sin (Real.pi * x / 4) := by
    have h1 := mul_le_mul_of_nonneg_left hsin_ge (Real.sqrt_nonneg 2); linarith
  rw [witnessCutoff04, min_eq_left hge1, max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]

/-- Joint intended-domain non-vacuity witness for the cut-off extended FIDE system on `[0, 4]`
with subinterval `[1, 3]`, `p ≡ 1/10`, `q ≡ 1`, `μ ≡ 1`, smooth exponential kernel
`testKernelExp`, rank-2 Dirichlet matrix `bcDirichlet`, and nontrivial `C^∞` solution
`v(x) = sin(π x / 4)`: there exist continuous `h, r : ℝ → ℝ` with `h = 1` on `[1, 3]` and
`h(0) = h(4) = 0` such that `v` solves `IsExtendedFIDESolution` on `[0, 4]`, restricts via
`isFIDESolution_of_isExtendedFIDESolution` to `IsFIDESolution` on `[1, 3]`, satisfies the boundary
vanishing `v''(0) = v''(4) = 0`, and is genuinely non-affine (`v''(2) ≠ 0`). -/
theorem extended_fide_joint_nonvacuity_witness :
    let v : ℝ → ℝ := fun x ↦ Real.sin (Real.pi * x / 4)
    ∃ h r : ℝ → ℝ,
      Continuous h ∧ Continuous r ∧
      h 0 = 0 ∧ h 4 = 0 ∧ (∀ x ∈ Set.Icc (1 : ℝ) 3, h x = 1) ∧
      bcDirichlet.rank = 2 ∧
      IsExtendedFIDESolution 1 3 4 (fun _ ↦ (1 : ℝ) / 10) (fun _ ↦ 1) r (fun _ ↦ 1) h
        testKernelExp bcDirichlet (Real.sqrt 2 / 2) (Real.sqrt 2 / 2) v ∧
      IsFIDESolution 1 3 (fun _ ↦ (1 : ℝ) / 10) (fun _ ↦ 1) r (fun _ ↦ 1)
        testKernelExp bcDirichlet (Real.sqrt 2 / 2) (Real.sqrt 2 / 2) v ∧
      iteratedDerivWithin 2 v (Set.Icc (0 : ℝ) 4) 0 = 0 ∧
      iteratedDerivWithin 2 v (Set.Icc (0 : ℝ) 4) 4 = 0 ∧
      iteratedDeriv 2 v 2 ≠ 0 ∧
      iteratedDerivWithin 2 v (Set.Icc (1 : ℝ) 3) 2 ≠ 0 := by
  intro v
  let r : ℝ → ℝ := fun x ↦
    -(Real.pi / 4) ^ 2 * max (Real.sqrt 2 / 2) (Real.sin (Real.pi * x / 4)) -
      ((1 : ℝ) / 10) * ((Real.pi / 4) * Real.cos (Real.pi * x / 4)) -
      Real.sin (Real.pi * x / 4) -
      fredholmIntegralComponent 1 3 (fun _ ↦ 1) testKernelExp v x
  have hv_smooth : ContDiff ℝ ⊤ v :=
    Real.contDiff_sin.comp ((contDiff_const.mul contDiff_id).div_const 4)
  have hv_d1 : ∀ x : ℝ, deriv v x = (Real.pi / 4) * Real.cos (Real.pi * x / 4) := fun x ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ Real.pi * t / 4) (Real.pi / 4) x := by
      simpa [mul_div_assoc] using ((hasDerivAt_id x).const_mul Real.pi).div_const 4
    exact (by simpa [v, mul_comm] using hlin.sin :
      HasDerivAt v ((Real.pi / 4) * Real.cos (Real.pi * x / 4)) x).deriv
  have hv_d2 : ∀ x : ℝ, iteratedDeriv 2 v x = -(Real.pi / 4) ^ 2 * Real.sin (Real.pi * x / 4) := by
    intro x
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      show deriv v = fun t ↦ (Real.pi / 4) * Real.cos (Real.pi * t / 4) from funext hv_d1]
    have hlin : HasDerivAt (fun t : ℝ ↦ Real.pi * t / 4) (Real.pi / 4) x := by
      simpa [mul_div_assoc] using ((hasDerivAt_id x).const_mul Real.pi).div_const 4
    rw [(hlin.cos.const_mul (Real.pi / 4)).deriv]; ring
  have hcont_h : Continuous witnessCutoff04 := by unfold witnessCutoff04; fun_prop
  have hfred_eq : fredholmIntegralComponent 1 3 (fun _ ↦ 1) testKernelExp v =
      fun x ↦ Real.exp x * ∫ t in (1 : ℝ)..3, Real.exp t * v t := by
    ext x
    simp only [fredholmIntegralComponent_apply, testKernelExp_apply, one_mul]
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ by rw [Real.exp_add, mul_assoc]
  have hcont_r : Continuous r := by
    have hcont_fred : Continuous (fredholmIntegralComponent 1 3 (fun _ ↦ 1) testKernelExp v) := by
      rw [hfred_eq]; fun_prop
    dsimp only [r]; fun_prop
  have hh0 : witnessCutoff04 0 = 0 := by simp [witnessCutoff04]
  have hh4 : witnessCutoff04 4 = 0 := by
    simp [witnessCutoff04, show Real.pi * 4 / 4 = Real.pi by ring]
  have hhone : ∀ x ∈ Set.Icc (1 : ℝ) 3, witnessCutoff04 x = 1 :=
    fun _ hx ↦ witnessCutoff04_eq_one hx
  have hext : IsExtendedFIDESolution 1 3 4 (fun _ ↦ (1 : ℝ) / 10) (fun _ ↦ 1) r (fun _ ↦ 1)
      witnessCutoff04 testKernelExp bcDirichlet (Real.sqrt 2 / 2) (Real.sqrt 2 / 2) v := by
    rw [isExtendedFIDESolution_iff]
    refine ⟨(hv_smooth.of_le le_top).contDiffOn,
      fun _ _ ↦ intervalIntegrable_testKernelExp_mul hv_smooth.continuous.continuousOn,
      fun x hx ↦ ?_, ?_⟩
    · rw [derivWithin_Icc_eq_deriv_of_contDiff (by norm_num) hv_smooth hx,
        iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num))
          (hv_smooth.contDiffAt.of_le le_top) hx, hv_d1 x, hv_d2 x]
      have hcomb : witnessCutoff04 x * odeComponent (fun _ ↦ (1 : ℝ) / 10) (fun _ ↦ 1) r x (v x)
            ((Real.pi / 4) * Real.cos (Real.pi * x / 4)) +
          witnessCutoff04 x * fredholmIntegralComponent 1 3 (fun _ ↦ 1) testKernelExp v x =
          -(Real.pi / 4) ^ 2 *
            (witnessCutoff04 x * max (Real.sqrt 2 / 2) (Real.sin (Real.pi * x / 4))) := by
        simp only [odeComponent_apply, r, v]; ring
      rw [hcomb, witnessCutoff04_mul_max_eq_sin hx]
    · have hv1 : v 1 = Real.sqrt 2 / 2 := by
        simp only [v, mul_one, Real.sin_pi_div_four]
      have hv3 : v 3 = Real.sqrt 2 / 2 := by
        simp only [v]
        rw [show Real.pi * 3 / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
          Real.sin_pi_div_four]
      ext i; fin_cases i <;>
        simp [bcDirichlet, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hv1, hv3]
  have hfide := isFIDESolution_of_isExtendedFIDESolution (by norm_num) (by norm_num) (by norm_num)
    hhone hext
  have hend := iteratedDerivWithin_two_endpoints_of_isExtendedFIDESolution (by norm_num)
    hext hh0 hh4
  have hne2 : iteratedDeriv 2 v 2 ≠ 0 := by
    rw [hv_d2 2, show Real.pi * 2 / 4 = Real.pi / 2 by ring, Real.sin_pi_div_two, mul_one]
    exact neg_ne_zero.mpr (pow_ne_zero 2 (div_ne_zero Real.pi_ne_zero (by norm_num)))
  have hne2_within : iteratedDerivWithin 2 v (Set.Icc (1 : ℝ) 3) 2 ≠ 0 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num))
      (hv_smooth.contDiffAt.of_le le_top) (by norm_num)]
    exact hne2
  exact ⟨witnessCutoff04, r, hcont_h, hcont_r, hh0, hh4, hhone, rank_bcDirichlet,
    hext, hfide, hend.1, hend.2, hne2, hne2_within⟩

private lemma smoothCutoff_iteratedDerivWithin_zero_four (j : ℕ) :
    iteratedDerivWithin j (SineCollocation.smoothCutoff 1 3 1) (Set.Icc (0 : ℝ) 4) 0 = 0 ∧
      iteratedDerivWithin j (SineCollocation.smoothCutoff 1 3 1) (Set.Icc (0 : ℝ) 4) 4 = 0 := by
  let h := SineCollocation.smoothCutoff 1 3 1
  have hh_cd : ContDiff ℝ (⊤ : ℕ∞) h := SineCollocation.contDiff_smoothCutoff (n := ⊤) 1 3 1
  have hcont_j : Continuous (iteratedDeriv j h) :=
    hh_cd.continuous_iteratedDeriv j (WithTop.coe_le_coe.mpr le_top)
  have h0_eq : iteratedDerivWithin j h (Set.Icc (0 : ℝ) 4) 0 = iteratedDeriv j h 0 :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num))
      (hh_cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) (by norm_num)
  have h4_eq : iteratedDerivWithin j h (Set.Icc (0 : ℝ) 4) 4 = iteratedDeriv j h 4 :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num))
      (hh_cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) (by norm_num)
  have hneg : ∀ x < (0 : ℝ), iteratedDeriv j h x = 0 := fun x hx ↦ by
    have hev : h =ᶠ[nhds x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hx] with t ht
      exact SineCollocation.smoothCutoff_eq_zero_of_le (s := 1) (e := 3) (δ := 1)
        zero_lt_one (by linarith [Set.mem_Iio.mp ht])
    rw [hev.iteratedDeriv_eq j, iteratedDeriv_const, ite_self]
  have hpos : ∀ x > (4 : ℝ), iteratedDeriv j h x = 0 := fun x hx ↦ by
    have hev : h =ᶠ[nhds x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hx] with t ht
      exact SineCollocation.smoothCutoff_eq_zero_of_ge (s := 1) (e := 3) (δ := 1)
        zero_lt_one (by linarith [Set.mem_Ioi.mp ht])
    rw [hev.iteratedDeriv_eq j, iteratedDeriv_const, ite_self]
  have hnb0 : (nhdsWithin (0 : ℝ) (Set.Iio 0)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Iio]; exact le_rfl)
  have hnb4 : (nhdsWithin (4 : ℝ) (Set.Ioi 4)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioi]; exact le_rfl)
  have ht0 : Filter.Tendsto (iteratedDeriv j h) (nhdsWithin (0 : ℝ) (Set.Iio 0)) (nhds 0) :=
    Filter.Tendsto.congr'
      (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx ↦ (hneg x hx).symm)
      tendsto_const_nhds
  have ht4 : Filter.Tendsto (iteratedDeriv j h) (nhdsWithin (4 : ℝ) (Set.Ioi 4)) (nhds 0) :=
    Filter.Tendsto.congr'
      (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx ↦ (hpos x hx).symm)
      tendsto_const_nhds
  exact ⟨h0_eq.trans (tendsto_nhds_unique ((hcont_j.continuousAt (x := 0)).tendsto.mono_left
    nhdsWithin_le_nhds) ht0),
    h4_eq.trans (tendsto_nhds_unique ((hcont_j.continuousAt (x := 4)).tendsto.mono_left
      nhdsWithin_le_nhds) ht4)⟩

private lemma contDiff_integral_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, f t) := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun u : ℝ ↦ ∫ t in (0 : ℝ)..u, f t) (f x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hf.continuous.intervalIntegrable 0 x)
      (hf.continuous.stronglyMeasurableAtFilter _ _) hf.continuous.continuousAt
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x ↦ (hderiv x).differentiableAt, ?_⟩
  rwa [show deriv (fun u : ℝ ↦ ∫ t in (0 : ℝ)..u, f t) = f from funext fun x ↦ (hderiv x).deriv]

/-- Infinitely smooth (`C^K` for every `K : ℕ`) cut-off joint intended-domain non-vacuity witness
for the extended FIDE system on `[0, 4]` with subinterval `[1, 3]`, `p ≡ 1/10`, `q ≡ 1`, `μ ≡ 1`,
`k = testKernelExp`, rank-2 Dirichlet matrix `bcDirichlet`, and `C^∞` smooth cut-off
`h = SineCollocation.smoothCutoff 1 3 1`: its doubly integrated solution `v` satisfies
`IsExtendedFIDESolution` on `[0, 4]`, restricts to `IsFIDESolution` on `[1, 3]`, admits a globally
`C^K` odd `8`-periodic extension of `v''` via
`exists_contDiff_odd_periodic_extension_of_isExtendedFIDESolution`, and satisfies `v''(2) ≠ 0`. -/
theorem extended_fide_smooth_extension_nonvacuity_witness (K : ℕ) :
    ∃ h r v α β,
      ContDiff ℝ (⊤ : ℕ∞) h ∧
      ContDiff ℝ (⊤ : ℕ∞) v ∧
      ContDiffOn ℝ K r (Set.Icc (0 : ℝ) 4) ∧
      h 0 = 0 ∧ h 4 = 0 ∧ (∀ x ∈ Set.Icc (1 : ℝ) 3, h x = 1) ∧
      (∀ j ≤ K, iteratedDerivWithin j h (Set.Icc (0 : ℝ) 4) 0 = 0 ∧
        iteratedDerivWithin j h (Set.Icc (0 : ℝ) 4) 4 = 0) ∧
      bcDirichlet.rank = 2 ∧
      IsExtendedFIDESolution 1 3 4 (fun _ ↦ (1 : ℝ) / 10) (fun _ ↦ 1) r (fun _ ↦ 1) h
        testKernelExp bcDirichlet α β v ∧
      IsFIDESolution 1 3 (fun _ ↦ (1 : ℝ) / 10) (fun _ ↦ 1) r (fun _ ↦ 1)
        testKernelExp bcDirichlet α β v ∧
      (let Z := oddPeriodicExtension 4 (iteratedDerivWithin 2 v (Set.Icc (0 : ℝ) 4))
       ContDiff ℝ K Z ∧ Function.Periodic Z (2 * 4) ∧ (∀ x, Z (-x) = -Z x) ∧
         Set.EqOn Z (iteratedDerivWithin 2 v (Set.Icc (0 : ℝ) 4)) (Set.Icc (0 : ℝ) 4)) ∧
      iteratedDeriv 2 v 2 ≠ 0 := by
  let h : ℝ → ℝ := SineCollocation.smoothCutoff 1 3 1
  let u₀ : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, h t
  let v : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, u₀ t
  let r : ℝ → ℝ := fun x ↦
    1 - (1 : ℝ) / 10 * u₀ x - v x - fredholmIntegralComponent 1 3 (fun _ ↦ 1) testKernelExp v x
  let α : ℝ := v 1
  let β : ℝ := v 3
  have hh_cd : ContDiff ℝ (⊤ : ℕ∞) h := SineCollocation.contDiff_smoothCutoff (n := ⊤) 1 3 1
  have hu₀_cd : ContDiff ℝ (⊤ : ℕ∞) u₀ := contDiff_integral_of_contDiff hh_cd
  have hv_cd : ContDiff ℝ (⊤ : ℕ∞) v := contDiff_integral_of_contDiff hu₀_cd
  have hu₀_deriv : ∀ x : ℝ, HasDerivAt u₀ (h x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hh_cd.continuous.intervalIntegrable 0 x)
      (hh_cd.continuous.stronglyMeasurableAtFilter _ _) hh_cd.continuous.continuousAt
  have hv_deriv : ∀ x : ℝ, HasDerivAt v (u₀ x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hu₀_cd.continuous.intervalIntegrable 0 x)
      (hu₀_cd.continuous.stronglyMeasurableAtFilter _ _) hu₀_cd.continuous.continuousAt
  have hv_d1 : deriv v = u₀ := funext fun x ↦ (hv_deriv x).deriv
  have hv_d2 : iteratedDeriv 2 v = h := by
    ext x
    rw [iteratedDeriv_succ, iteratedDeriv_one, hv_d1, (hu₀_deriv x).deriv]
  have hfred_eq : fredholmIntegralComponent 1 3 (fun _ ↦ 1) testKernelExp v =
      fun x ↦ Real.exp x * ∫ t in (1 : ℝ)..3, Real.exp t * v t := by
    ext x
    simp only [fredholmIntegralComponent_apply, testKernelExp_apply, one_mul]
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ by rw [Real.exp_add, mul_assoc]
  have hfred_cd : ContDiff ℝ (⊤ : ℕ∞)
      (fredholmIntegralComponent 1 3 (fun _ ↦ 1) testKernelExp v) := by
    rw [hfred_eq]
    exact Real.contDiff_exp.mul contDiff_const
  have hr_cd_inf : ContDiff ℝ (⊤ : ℕ∞) r := by
    dsimp [r]
    exact (((contDiff_const.sub (contDiff_const.mul hu₀_cd)).sub hv_cd).sub hfred_cd)
  have hr_cd : ContDiffOn ℝ K r (Set.Icc (0 : ℝ) 4) :=
    (hr_cd_inf.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn
  have hh0 : h 0 = 0 :=
    SineCollocation.smoothCutoff_eq_zero_of_le (s := 1) (e := 3) (δ := 1) zero_lt_one (by norm_num)
  have hh4 : h 4 = 0 :=
    SineCollocation.smoothCutoff_eq_zero_of_ge (s := 1) (e := 3) (δ := 1) zero_lt_one (by norm_num)
  have hhone : ∀ x ∈ Set.Icc (1 : ℝ) 3, h x = 1 := fun x hx ↦
    SineCollocation.smoothCutoff_eq_one_of_mem_Icc zero_lt_one hx
  have hh_zero : ∀ j ≤ K, iteratedDerivWithin j h (Set.Icc (0 : ℝ) 4) 0 = 0 ∧
      iteratedDerivWithin j h (Set.Icc (0 : ℝ) 4) 4 = 0 := fun j _ ↦
    smoothCutoff_iteratedDerivWithin_zero_four j
  have hv_cd2 : ContDiff ℝ 2 v := hv_cd.of_le (WithTop.coe_le_coe.mpr le_top)
  have hd1_Icc : ∀ x ∈ Set.Icc (0 : ℝ) 4, derivWithin v (Set.Icc (0 : ℝ) 4) x = u₀ x :=
    fun x hx ↦ by
    rw [← iteratedDerivWithin_one,
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num))
        (hv_cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) hx,
      iteratedDeriv_one, hv_d1]
  have hd2_Icc : ∀ x ∈ Set.Icc (0 : ℝ) 4, iteratedDerivWithin 2 v (Set.Icc (0 : ℝ) 4) x = h x :=
    fun x hx ↦ by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num))
        hv_cd2.contDiffAt hx, hv_d2]
  have hext : IsExtendedFIDESolution 1 3 4 (fun _ ↦ (1 : ℝ) / 10) (fun _ ↦ 1) r (fun _ ↦ 1) h
      testKernelExp bcDirichlet α β v := by
    rw [isExtendedFIDESolution_iff]
    refine ⟨hv_cd2.contDiffOn,
      fun _ _ ↦ intervalIntegrable_testKernelExp_mul hv_cd.continuous.continuousOn,
      fun x hx ↦ ?_, ?_⟩
    · rw [hd2_Icc x hx, hd1_Icc x hx]
      simp only [odeComponent_apply, r]
      ring
    · ext i; fin_cases i <;>
        simp [bcDirichlet, Matrix.mulVec, dotProduct, Fin.sum_univ_four, α, β]
  have hfide := isFIDESolution_of_isExtendedFIDESolution (by norm_num) (by norm_num) (by norm_num)
    hhone hext
  have hF_cd : ContDiffOn ℝ K
      (fun x ↦ odeComponent (fun _ ↦ (1 : ℝ) / 10) (fun _ ↦ 1) r x (v x)
          (derivWithin v (Set.Icc (0 : ℝ) 4) x) +
        fredholmIntegralComponent 1 3 (fun _ ↦ 1) testKernelExp v x)
      (Set.Icc (0 : ℝ) 4) := by
    refine (contDiffOn_const (c := (1 : ℝ))).congr fun x hx ↦ ?_
    rw [hd1_Icc x hx]
    simp only [odeComponent_apply, r]
    ring
  have hZ := exists_contDiff_odd_periodic_extension_of_isExtendedFIDESolution (by norm_num) hext
    ((hh_cd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn) hF_cd hh_zero
  have hne2 : iteratedDeriv 2 v 2 ≠ 0 := by
    rw [hv_d2, hhone 2 (by norm_num)]
    exact one_ne_zero
  exact ⟨h, r, v, α, β, hh_cd, hv_cd, hr_cd, hh0, hh4, hhone, hh_zero, rank_bcDirichlet,
    hext, hfide, hZ, hne2⟩

end Papers.arxiv_2508_09413

end
