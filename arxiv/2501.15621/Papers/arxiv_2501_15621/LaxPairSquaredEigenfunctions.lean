module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shikun Cui and Dmitry E. Pelinovsky, "Instability bands for periodic traveling waves in the
modified Korteweg-de Vries equation", arXiv:2501.15621 (v1), https://arxiv.org/abs/2501.15621.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2501_15621.TravelingWaves

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Connected.Clopen

/-!
# AKNS Lax Pair, Characteristic Polynomial, Squared Eigenfunctions, and Spectral Symmetries

This module formalizes Section 3 and Proposition 4 of Section 4 of Cui and Pelinovsky
(`arXiv:2501.15621v1`) for periodic traveling waves of the focusing modified Korteweg-de Vries
(mKdV) equation `u_t + 6 u^2 u_x + u_{xxx} = 0`, proved under standard Lean axioms.

## Source correspondence

* `\label{lax_1}`: `laxL`, `laxM`, `laxZeroCurvature`, `laxZeroCurvature_eq_zero_iff`,
  `laxL_of_fun`, `laxM_of_fun`, `hasDerivAt_laxL_of_fun_t`, `hasDerivAt_laxM_of_fun_x`,
  `laxZeroCurvature_differential_eq_zero_iff`.
* `\label{eig_1}`: `travelingLaxA`, `IsLaxODESolution`, `IsSeparatedLaxEigenfunction`,
  `isSeparatedLaxEigenfunction_iff_timeDependentLax`.
* `\label{pro_omega_1}`, `\label{p_1}`: `charPolyP`, `neg_det_travelingLaxA_eq_charPolyP`,
  `travelingLaxA_sq_eq_charPolyP_smul_one`, `omega_sq_eq_charPolyP_of_mulVec_eq`,
  `exists_nonzero_eigenvector_travelingLaxA_iff`, `det_travelingLaxA_ne_charPolyP_counterexample`.
* `\label{line_11}`: `memLp_top_iff_exists_norm_le`, `laxSpectrum`, `mem_laxSpectrum_iff_bounded`,
  `IsStabilityEigenfunction`, `isStabilityEigenfunction_iff_deriv_mul`, `stabilitySpectrum`,
  `mem_stabilitySpectrum_iff_bounded`, `conj_mem_stabilitySpectrum_iff`,
  `neg_mem_stabilitySpectrum_of_even`.
* `\label{prop-squared}`, `\label{Lambda}`: `squaredEigenfunction`,
  `IsLaxODESolution.contDiff_three`, `isStabilityEigenfunction_squaredEigenfunction`,
  `squaredEigenfunction_ne_zero_of_nonconst`, `two_mul_omega_mem_stabilitySpectrum`,
  `two_mul_omega_sq_eq_four_mul_charPolyP`.
* `\label{proposition_11}`: `IsLaxODESolution.neg`, `IsLaxODESolution.conj`,
  `neg_mem_laxSpectrum_iff`, `conj_mem_laxSpectrum_iff`, `IsLaxODESolution.even_flip`,
  `IsSeparatedLaxEigenfunction.even_flip`.

## Formalization Notes

* In `MKDVstabilityPerWave.tex:413` (`arXiv:2501.15621v1`), the proof of Proposition 2 writes
  `Ω^2 = P(λ) := det(A)` instead of `-det(A)` (while the expanded formula on lines 415–416 and
  `\label{p_1}` correctly equal `-det(A)`). See `det_travelingLaxA_ne_charPolyP_counterexample`
  and `neg_det_travelingLaxA_eq_charPolyP`.
-/

public section

namespace Papers.arxiv_2501_15621

open Matrix

/-! ### 1. AKNS Lax Pair and Zero-Curvature Compatibility Condition -/

/-- The `2 × 2` spatial AKNS Lax matrix `L(u, λ) = [[λ, u], [-u, -λ]]`. -/
def laxL (u lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![lam, u], ![-u, -lam]]

lemma laxL_def (u lam : ℂ) : laxL u lam = Matrix.of ![![lam, u], ![-u, -lam]] := by rfl
@[simp, grind =] lemma laxL_apply_zero_zero (u lam : ℂ) : laxL u lam 0 0 = lam := by rfl
@[simp, grind =] lemma laxL_apply_zero_one (u lam : ℂ) : laxL u lam 0 1 = u := by rfl
@[simp, grind =] lemma laxL_apply_one_zero (u lam : ℂ) : laxL u lam 1 0 = -u := by rfl
@[simp, grind =] lemma laxL_apply_one_one (u lam : ℂ) : laxL u lam 1 1 = -lam := by rfl

/-- The spatial AKNS Lax matrix `L(u, λ)` has trace zero. -/
@[simp] theorem trace_laxL (u lam : ℂ) : (laxL u lam).trace = 0 := by simp [Matrix.trace_fin_two]

/-- The determinant of the spatial AKNS Lax matrix `L(u, λ)` is `-λ^2 + u^2`. -/
@[simp] theorem det_laxL (u lam : ℂ) : (laxL u lam).det = -lam ^ 2 + u ^ 2 := by
  simp [Matrix.det_fin_two]; ring

@[simp] lemma laxL_mulVec (u lam p q : ℂ) :
    laxL u lam *ᵥ ![p, q] = ![lam * p + u * q, -u * p - lam * q] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]

/-- The `2 × 2` temporal AKNS Lax matrix `M(u, u_x, u_{xx}, λ)`. -/
def laxM (u ux uxx lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of
    ![![-4 * lam ^ 3 - 2 * lam * u ^ 2, -4 * lam ^ 2 * u - 2 * lam * ux - 2 * u ^ 3 - uxx],
      ![4 * lam ^ 2 * u - 2 * lam * ux + 2 * u ^ 3 + uxx, 4 * lam ^ 3 + 2 * lam * u ^ 2]]

lemma laxM_def (u ux uxx lam : ℂ) :
    laxM u ux uxx lam = Matrix.of
      ![![-4 * lam ^ 3 - 2 * lam * u ^ 2, -4 * lam ^ 2 * u - 2 * lam * ux - 2 * u ^ 3 - uxx],
        ![4 * lam ^ 2 * u - 2 * lam * ux + 2 * u ^ 3 + uxx, 4 * lam ^ 3 + 2 * lam * u ^ 2]] := by
  rfl

@[simp, grind =] lemma laxM_apply_zero_zero (u ux uxx lam : ℂ) :
    laxM u ux uxx lam 0 0 = -4 * lam ^ 3 - 2 * lam * u ^ 2 := by rfl
@[simp, grind =] lemma laxM_apply_zero_one (u ux uxx lam : ℂ) :
    laxM u ux uxx lam 0 1 = -4 * lam ^ 2 * u - 2 * lam * ux - 2 * u ^ 3 - uxx := by rfl
@[simp, grind =] lemma laxM_apply_one_zero (u ux uxx lam : ℂ) :
    laxM u ux uxx lam 1 0 = 4 * lam ^ 2 * u - 2 * lam * ux + 2 * u ^ 3 + uxx := by rfl
@[simp, grind =] lemma laxM_apply_one_one (u ux uxx lam : ℂ) :
    laxM u ux uxx lam 1 1 = 4 * lam ^ 3 + 2 * lam * u ^ 2 := by rfl

/-- The temporal AKNS Lax matrix `M(u, u_x, u_{xx}, λ)` has trace zero. -/
@[simp] theorem trace_laxM (u ux uxx lam : ℂ) : (laxM u ux uxx lam).trace = 0 := by
  simp [Matrix.trace_fin_two]

/-- The zero-curvature compatibility tensor `L_t - M_x + (L M - M L)` evaluated on a jet
`(u, u_t, u_x, u_{xx}, u_{xxx})` and spectral parameter `λ`. -/
def laxZeroCurvature (u ut ux uxx uxxx lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![0, ut], ![-ut, 0]] -
    Matrix.of
      ![![-4 * lam * u * ux, -4 * lam ^ 2 * ux - 2 * lam * uxx - 6 * u ^ 2 * ux - uxxx],
        ![4 * lam ^ 2 * ux - 2 * lam * uxx + 6 * u ^ 2 * ux + uxxx, 4 * lam * u * ux]] +
    (laxL u lam * laxM u ux uxx lam - laxM u ux uxx lam * laxL u lam)

lemma laxZeroCurvature_def (u ut ux uxx uxxx lam : ℂ) :
    laxZeroCurvature u ut ux uxx uxxx lam =
      Matrix.of ![![0, ut], ![-ut, 0]] -
        Matrix.of
          ![![-4 * lam * u * ux, -4 * lam ^ 2 * ux - 2 * lam * uxx - 6 * u ^ 2 * ux - uxxx],
            ![4 * lam ^ 2 * ux - 2 * lam * uxx + 6 * u ^ 2 * ux + uxxx, 4 * lam * u * ux]] +
        (laxL u lam * laxM u ux uxx lam - laxM u ux uxx lam * laxL u lam) := by rfl

@[simp, grind =] lemma laxZeroCurvature_apply_zero_zero (u ut ux uxx uxxx lam : ℂ) :
    laxZeroCurvature u ut ux uxx uxxx lam 0 0 = 0 := by
  simp [laxZeroCurvature, Matrix.mul_apply, Fin.sum_univ_two]; ring
@[simp, grind =] lemma laxZeroCurvature_apply_zero_one (u ut ux uxx uxxx lam : ℂ) :
    laxZeroCurvature u ut ux uxx uxxx lam 0 1 = ut + 6 * u ^ 2 * ux + uxxx := by
  simp [laxZeroCurvature, Matrix.mul_apply, Fin.sum_univ_two]; ring
@[simp, grind =] lemma laxZeroCurvature_apply_one_zero (u ut ux uxx uxxx lam : ℂ) :
    laxZeroCurvature u ut ux uxx uxxx lam 1 0 = -(ut + 6 * u ^ 2 * ux + uxxx) := by
  simp [laxZeroCurvature, Matrix.mul_apply, Fin.sum_univ_two]; ring
@[simp, grind =] lemma laxZeroCurvature_apply_one_one (u ut ux uxx uxxx lam : ℂ) :
    laxZeroCurvature u ut ux uxx uxxx lam 1 1 = 0 := by
  simp [laxZeroCurvature, Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- The AKNS zero-curvature tensor simplifies for all `λ` to the off-diagonal mKdV residual. -/
theorem laxZeroCurvature_eq (u ut ux uxx uxxx lam : ℂ) :
    laxZeroCurvature u ut ux uxx uxxx lam =
      Matrix.of ![![0, ut + 6 * u ^ 2 * ux + uxxx], ![-(ut + 6 * u ^ 2 * ux + uxxx), 0]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The AKNS zero-curvature condition `L_t - M_x + [L, M] = 0` holds iff
`u_t + 6 u^2 u_x + u_{xxx} = 0`. -/
theorem laxZeroCurvature_eq_zero_iff (u ut ux uxx uxxx lam : ℂ) :
    laxZeroCurvature u ut ux uxx uxxx lam = 0 ↔ ut + 6 * u ^ 2 * ux + uxxx = 0 := by
  refine ⟨fun h ↦ by simpa using congr_fun (congr_fun h 0) 1, fun h ↦ ?_⟩
  rw [laxZeroCurvature_eq, h, neg_zero]; ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- The spatial AKNS Lax matrix evaluated on a real-valued spacetime field `u(x, t)`. -/
def laxL_of_fun (u : ℝ → ℝ → ℝ) (lam : ℂ) (x t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  laxL (u x t : ℂ) lam

lemma laxL_of_fun_def (u : ℝ → ℝ → ℝ) (lam : ℂ) (x t : ℝ) :
    laxL_of_fun u lam x t = laxL (u x t : ℂ) lam := by rfl
@[simp, grind =] lemma laxL_of_fun_apply (u : ℝ → ℝ → ℝ) (lam : ℂ) (x t : ℝ) :
    laxL_of_fun u lam x t = laxL (u x t : ℂ) lam := by rfl

/-- The temporal AKNS Lax matrix evaluated on `u(x, t)` and its first two spatial derivatives. -/
noncomputable def laxM_of_fun (u : ℝ → ℝ → ℝ) (lam : ℂ) (x t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  laxM (u x t : ℂ) ((deriv (fun y ↦ u y t) x : ℝ) : ℂ)
    ((iteratedDeriv 2 (fun y ↦ u y t) x : ℝ) : ℂ) lam

lemma laxM_of_fun_def (u : ℝ → ℝ → ℝ) (lam : ℂ) (x t : ℝ) :
    laxM_of_fun u lam x t = laxM (u x t : ℂ) ((deriv (fun y ↦ u y t) x : ℝ) : ℂ)
      ((iteratedDeriv 2 (fun y ↦ u y t) x : ℝ) : ℂ) lam := by rfl
@[simp, grind =] lemma laxM_of_fun_apply (u : ℝ → ℝ → ℝ) (lam : ℂ) (x t : ℝ) :
    laxM_of_fun u lam x t = laxM (u x t : ℂ) ((deriv (fun y ↦ u y t) x : ℝ) : ℂ)
      ((iteratedDeriv 2 (fun y ↦ u y t) x : ℝ) : ℂ) lam := by rfl

private lemma hasDerivAt_sq_of_hasDerivAt {f : ℝ → ℂ} {f' : ℂ} {x : ℝ}
    (hf : HasDerivAt f f' x) : HasDerivAt (fun y : ℝ ↦ f y ^ 2) (2 * f x * f') x := by
  convert hf.pow 2 using 1; simp [mul_comm]

private lemma contDiff_two_hasDerivAt {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    (∀ x : ℝ, HasDerivAt f (deriv f x) x) ∧
      (∀ x : ℝ, HasDerivAt (deriv f) (iteratedDeriv 2 f x) x) := by
  have h1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hd1 : ContDiff ℝ 1 (deriv f) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp (by norm_num; exact hf)).2.2
  have h2 : Differentiable ℝ (deriv f) := hd1.differentiable (by norm_num)
  refine ⟨fun x ↦ (h1 x).hasDerivAt, fun x ↦ ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one]; exact (h2 x).hasDerivAt

private lemma contDiff_three_hasDerivAt {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) :
    (∀ x : ℝ, HasDerivAt f (deriv f x) x) ∧
      (∀ x : ℝ, HasDerivAt (deriv f) (iteratedDeriv 2 f x) x) ∧
      (∀ x : ℝ, HasDerivAt (iteratedDeriv 2 f) (iteratedDeriv 3 f x) x) := by
  have h12 := contDiff_two_hasDerivAt (hf.of_le (by norm_num))
  have hd1 : ContDiff ℝ 2 (deriv f) :=
    ((contDiff_succ_iff_deriv (n := 2)).mp (by norm_num; exact hf)).2.2
  have hd2 : ContDiff ℝ 1 (deriv (deriv f)) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp (by norm_num; exact hd1)).2.2
  have h2eq : iteratedDeriv 2 f = deriv (deriv f) := by
    ext y; rw [iteratedDeriv_succ, iteratedDeriv_one]
  have h3 : Differentiable ℝ (iteratedDeriv 2 f) := by
    rw [h2eq]; exact hd2.differentiable (by norm_num)
  refine ⟨h12.1, h12.2, fun x ↦ ?_⟩
  have h3eq : iteratedDeriv 3 f x = deriv (iteratedDeriv 2 f) x :=
    congr_fun (iteratedDeriv_succ (n := 2) (f := f)) x
  rw [h3eq]; exact (h3 x).hasDerivAt

/-- Entrywise time derivative of `laxL_of_fun u lam x t` for a field differentiable in `t`. -/
theorem hasDerivAt_laxL_of_fun_t {u : ℝ → ℝ → ℝ} (lam : ℂ) {x t : ℝ}
    (ht : DifferentiableAt ℝ (fun s ↦ u x s) t) (i j : Fin 2) :
    HasDerivAt (fun s ↦ laxL_of_fun u lam x s i j)
      (Matrix.of ![![0, ((deriv (fun s ↦ u x s) t : ℝ) : ℂ)],
        ![-((deriv (fun s ↦ u x s) t : ℝ) : ℂ), 0]] i j) t := by
  have hut : HasDerivAt (fun s ↦ (u x s : ℂ)) ((deriv (fun s ↦ u x s) t : ℝ) : ℂ) t :=
    ht.hasDerivAt.ofReal_comp
  match i, j with
  | 0, 0 =>
    simp only [laxL_of_fun_apply, laxL_apply_zero_zero, Matrix.of_apply, Matrix.cons_val_zero]
    exact hasDerivAt_const t lam
  | 0, 1 =>
    simp only [laxL_of_fun_apply, laxL_apply_zero_one, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]; exact hut
  | 1, 0 =>
    simp only [laxL_of_fun_apply, laxL_apply_one_zero, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]; exact hut.neg
  | 1, 1 =>
    simp only [laxL_of_fun_apply, laxL_apply_one_one, Matrix.of_apply, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; exact hasDerivAt_const t (-lam)

/-- Entrywise spatial derivative of `laxM_of_fun u lam x t` for a field `C^3` in `x`. -/
theorem hasDerivAt_laxM_of_fun_x {u : ℝ → ℝ → ℝ} (lam : ℂ) {x t : ℝ}
    (hx : ContDiff ℝ 3 (fun y ↦ u y t)) (i j : Fin 2) :
    HasDerivAt (fun y ↦ laxM_of_fun u lam y t i j)
      (Matrix.of
        ![![-4 * lam * (u x t : ℂ) * ((deriv (fun y ↦ u y t) x : ℝ) : ℂ),
            -4 * lam ^ 2 * ((deriv (fun y ↦ u y t) x : ℝ) : ℂ) -
              2 * lam * ((iteratedDeriv 2 (fun y ↦ u y t) x : ℝ) : ℂ) -
              6 * (u x t : ℂ) ^ 2 * ((deriv (fun y ↦ u y t) x : ℝ) : ℂ) -
              ((iteratedDeriv 3 (fun y ↦ u y t) x : ℝ) : ℂ)],
          ![4 * lam ^ 2 * ((deriv (fun y ↦ u y t) x : ℝ) : ℂ) -
              2 * lam * ((iteratedDeriv 2 (fun y ↦ u y t) x : ℝ) : ℂ) +
              6 * (u x t : ℂ) ^ 2 * ((deriv (fun y ↦ u y t) x : ℝ) : ℂ) +
              ((iteratedDeriv 3 (fun y ↦ u y t) x : ℝ) : ℂ),
            4 * lam * (u x t : ℂ) * ((deriv (fun y ↦ u y t) x : ℝ) : ℂ)]] i j) x := by
  obtain ⟨hd1, hd2, hd3⟩ := contDiff_three_hasDerivAt hx
  have hu : HasDerivAt (fun y ↦ (u y t : ℂ)) ((deriv (fun y ↦ u y t) x : ℝ) : ℂ) x :=
    (hd1 x).ofReal_comp
  have hux : HasDerivAt (fun y ↦ ((deriv (fun z ↦ u z t) y : ℝ) : ℂ))
      ((iteratedDeriv 2 (fun y ↦ u y t) x : ℝ) : ℂ) x := (hd2 x).ofReal_comp
  have huxx : HasDerivAt (fun y ↦ ((iteratedDeriv 2 (fun z ↦ u z t) y : ℝ) : ℂ))
      ((iteratedDeriv 3 (fun y ↦ u y t) x : ℝ) : ℂ) x := (hd3 x).ofReal_comp
  have hu2 := hasDerivAt_sq_of_hasDerivAt hu
  have hu3 : HasDerivAt (fun y ↦ (u y t : ℂ) ^ 3)
      (3 * (u x t : ℂ) ^ 2 * ((deriv (fun y ↦ u y t) x : ℝ) : ℂ)) x := by
    convert hu.pow 3 using 1
  match i, j with
  | 0, 0 =>
    simp only [laxM_of_fun_apply, laxM_apply_zero_zero, Matrix.of_apply, Matrix.cons_val_zero]
    convert (hasDerivAt_const x (-4 * lam ^ 3)).sub (hu2.const_mul (2 * lam)) using 1; ring
  | 0, 1 =>
    simp only [laxM_of_fun_apply, laxM_apply_zero_one, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    convert (((hu.const_mul (-4 * lam ^ 2)).sub (hux.const_mul (2 * lam))).sub
      (hu3.const_mul 2)).sub huxx using 1; ring
  | 1, 0 =>
    simp only [laxM_of_fun_apply, laxM_apply_one_zero, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    convert (((hu.const_mul (4 * lam ^ 2)).sub (hux.const_mul (2 * lam))).add
      (hu3.const_mul 2)).add huxx using 1; ring
  | 1, 1 =>
    simp only [laxM_of_fun_apply, laxM_apply_one_one, Matrix.of_apply, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    convert (hasDerivAt_const x (4 * lam ^ 3)).add (hu2.const_mul (2 * lam)) using 1; ring

/-- Genuine differential AKNS zero-curvature compatibility: for a field `u(x, t)` differentiable
in `t` and `C^3` in `x`, `∂_t L - ∂_x M + [L, M] = 0` holds everywhere iff `IsMKdVSolution u`. -/
theorem laxZeroCurvature_differential_eq_zero_iff {u : ℝ → ℝ → ℝ} (lam : ℂ)
    (ht : ∀ x : ℝ, Differentiable ℝ (fun s ↦ u x s))
    (hx : ∀ t : ℝ, ContDiff ℝ 3 (fun y ↦ u y t)) :
    (∀ x t : ℝ,
      Matrix.of (fun i j ↦
          deriv (fun s ↦ laxL_of_fun u lam x s i j) t -
            deriv (fun y ↦ laxM_of_fun u lam y t i j) x) +
        (laxL_of_fun u lam x t * laxM_of_fun u lam x t -
          laxM_of_fun u lam x t * laxL_of_fun u lam x t) = 0) ↔
      IsMKdVSolution u := by
  have heq : ∀ x t : ℝ,
      Matrix.of (fun i j ↦
          deriv (fun s ↦ laxL_of_fun u lam x s i j) t -
            deriv (fun y ↦ laxM_of_fun u lam y t i j) x) +
        (laxL_of_fun u lam x t * laxM_of_fun u lam x t -
          laxM_of_fun u lam x t * laxL_of_fun u lam x t) =
        laxZeroCurvature (u x t : ℂ) ((deriv (fun s ↦ u x s) t : ℝ) : ℂ)
          ((deriv (fun y ↦ u y t) x : ℝ) : ℂ)
          ((iteratedDeriv 2 (fun y ↦ u y t) x : ℝ) : ℂ)
          ((iteratedDeriv 3 (fun y ↦ u y t) x : ℝ) : ℂ) lam := by
    intro x t; ext i j
    have hLt := (hasDerivAt_laxL_of_fun_t lam (ht x t) i j).deriv
    have hMx := (hasDerivAt_laxM_of_fun_x lam (x := x) (hx t) i j).deriv
    rw [Matrix.add_apply, Matrix.of_apply, hLt, hMx]
    simp only [laxZeroCurvature_def, laxL_of_fun_apply, laxM_of_fun_apply,
      Matrix.add_apply, Matrix.sub_apply, Matrix.of_apply]
  simp_rw [heq, laxZeroCurvature_eq_zero_iff]
  rw [isMKdVSolution_iff]
  refine ⟨fun h ↦ ⟨ht, hx, fun x t ↦ ?_⟩, fun ⟨_, _, hres⟩ x t ↦ ?_⟩
  · exact Complex.ofReal_eq_zero.mp (by simpa [mKdVResidual_apply] using h x t)
  · have hc : ((mKdVResidual u x t : ℝ) : ℂ) = 0 := by rw [hres x t, Complex.ofReal_zero]
    simpa [mKdVResidual_apply] using hc

/-! ### 2. Separated Traveling-Wave System and Characteristic Polynomial -/

/-- The separated traveling-wave Lax matrix `A := M(U, U', U'', λ) + c L(U, λ)`. -/
def travelingLaxA (c U U' U'' lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  laxM U U' U'' lam + c • laxL U lam

lemma travelingLaxA_def (c U U' U'' lam : ℂ) :
    travelingLaxA c U U' U'' lam = laxM U U' U'' lam + c • laxL U lam := by rfl

@[simp, grind =] lemma travelingLaxA_apply_zero_zero (c U U' U'' lam : ℂ) :
    travelingLaxA c U U' U'' lam 0 0 = -4 * lam ^ 3 - 2 * lam * U ^ 2 + c * lam := by
  simp [travelingLaxA]
@[simp, grind =] lemma travelingLaxA_apply_zero_one (c U U' U'' lam : ℂ) :
    travelingLaxA c U U' U'' lam 0 1 =
      -(4 * lam ^ 2 * U + 2 * U ^ 3 + U'' - c * U + 2 * lam * U') := by simp [travelingLaxA]; ring
@[simp, grind =] lemma travelingLaxA_apply_one_zero (c U U' U'' lam : ℂ) :
    travelingLaxA c U U' U'' lam 1 0 =
      4 * lam ^ 2 * U + 2 * U ^ 3 + U'' - c * U - 2 * lam * U' := by simp [travelingLaxA]; ring
@[simp, grind =] lemma travelingLaxA_apply_one_one (c U U' U'' lam : ℂ) :
    travelingLaxA c U U' U'' lam 1 1 = 4 * lam ^ 3 + 2 * lam * U ^ 2 - c * lam := by
  simp [travelingLaxA]; ring

/-- The separated traveling-wave Lax matrix `A = M(U, λ) + c L(U, λ)` has trace zero. -/
@[simp] theorem trace_travelingLaxA (c U U' U'' lam : ℂ) :
    (travelingLaxA c U U' U'' lam).trace = 0 := by simp [Matrix.trace_fin_two]

/-- The degree-6 characteristic polynomial `P(λ) = 16 λ^6 - 8 c λ^4 + (c^2 + 4 d) λ^2 - b^2`. -/
def charPolyP (c d b lam : ℂ) : ℂ :=
  16 * lam ^ 6 - 8 * c * lam ^ 4 + (c ^ 2 + 4 * d) * lam ^ 2 - b ^ 2

lemma charPolyP_def (c d b lam : ℂ) :
    charPolyP c d b lam = 16 * lam ^ 6 - 8 * c * lam ^ 4 + (c ^ 2 + 4 * d) * lam ^ 2 - b ^ 2 := by
  rfl
@[simp, grind =] lemma charPolyP_apply (c d b lam : ℂ) :
    charPolyP c d b lam = 16 * lam ^ 6 - 8 * c * lam ^ 4 + (c ^ 2 + 4 * d) * lam ^ 2 - b ^ 2 := by
  rfl

/-- The characteristic polynomial `P(λ)` is an even function of `λ`. -/
theorem charPolyP_neg (c d b lam : ℂ) : charPolyP c d b (-lam) = charPolyP c d b lam := by
  simp [charPolyP]; ring

/-- Evaluation of the characteristic polynomial `P(λ)` at `λ = 0`. -/
theorem charPolyP_zero (c d b : ℂ) : charPolyP c d b 0 = -b ^ 2 := by simp [charPolyP]

/-- Expansion of `-det(A)` in powers of `λ` for `A = M(U, U', U'', λ) + c L(U, λ)`. -/
theorem neg_det_travelingLaxA (c U U' U'' lam : ℂ) :
    -(travelingLaxA c U U' U'' lam).det =
      16 * lam ^ 6 - 8 * c * lam ^ 4 -
        (12 * U ^ 4 + 8 * U * U'' - 4 * c * U ^ 2 - 4 * U' ^ 2 - c ^ 2) * lam ^ 2 -
        (2 * U ^ 3 + U'' - c * U) ^ 2 := by
  simp [Matrix.det_fin_two]; ring

/-- Cayley-Hamilton identity `A^2 = (-det(A)) I_2` for the traceless matrix `A`. -/
theorem travelingLaxA_mul_self (c U U' U'' lam : ℂ) :
    travelingLaxA c U U' U'' lam * travelingLaxA c U U' U'' lam =
      (-(travelingLaxA c U U' U'' lam).det) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    · simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two]; ring

/-- Under the integrated traveling-wave ODEs, `-det(A) = P(λ)`. -/
theorem neg_det_travelingLaxA_eq_charPolyP {c d b U U' U'' : ℂ} (lam : ℂ)
    (h4 : U'' + 2 * U ^ 3 - c * U = b) (h5 : U' ^ 2 + U ^ 4 - c * U ^ 2 - 2 * b * U = d) :
    -(travelingLaxA c U U' U'' lam).det = charPolyP c d b lam := by
  rw [neg_det_travelingLaxA, charPolyP]
  linear_combination -(8 * U * lam ^ 2 + 2 * U ^ 3 + U'' - c * U + b) * h4 + 4 * lam ^ 2 * h5

/-- Under the integrated traveling-wave ODEs, `A^2 = P(λ) I_2`. -/
theorem travelingLaxA_sq_eq_charPolyP_smul_one {c d b U U' U'' : ℂ} (lam : ℂ)
    (h4 : U'' + 2 * U ^ 3 - c * U = b) (h5 : U' ^ 2 + U ^ 4 - c * U ^ 2 - 2 * b * U = d) :
    travelingLaxA c U U' U'' lam * travelingLaxA c U U' U'' lam =
      charPolyP c d b lam • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [travelingLaxA_mul_self, neg_det_travelingLaxA_eq_charPolyP lam h4 h5]

/-- Any eigenvalue `Ω` of `A` with nonzero eigenvector satisfies `Ω^2 = P(λ)`. -/
theorem omega_sq_eq_charPolyP_of_mulVec_eq {c d b U U' U'' lam Ω : ℂ} {Ψ : Fin 2 → ℂ}
    (h4 : U'' + 2 * U ^ 3 - c * U = b) (h5 : U' ^ 2 + U ^ 4 - c * U ^ 2 - 2 * b * U = d)
    (hΨ : Ψ ≠ 0) (hA : travelingLaxA c U U' U'' lam *ᵥ Ψ = Ω • Ψ) :
    Ω ^ 2 = charPolyP c d b lam := by
  have hsq : (travelingLaxA c U U' U'' lam * travelingLaxA c U U' U'' lam) *ᵥ Ψ = (Ω ^ 2) • Ψ := by
    rw [← Matrix.mulVec_mulVec, hA, Matrix.mulVec_smul, hA, smul_smul, sq]
  rw [travelingLaxA_sq_eq_charPolyP_smul_one lam h4 h5,
    Matrix.smul_mulVec, Matrix.one_mulVec] at hsq
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, Ψ i ≠ 0 := Function.ne_iff.mp hΨ
  exact (mul_left_inj' hi).mp (congr_fun hsq i).symm

/-- Full eigenvalue characterization for `A`: under the integrated traveling-wave ODEs, `A` admits
a nonzero eigenvector with eigenvalue `Ω` if and only if `Ω^2 = P(λ)`. -/
theorem exists_nonzero_eigenvector_travelingLaxA_iff {c d b U U' U'' lam Ω : ℂ}
    (h4 : U'' + 2 * U ^ 3 - c * U = b) (h5 : U' ^ 2 + U ^ 4 - c * U ^ 2 - 2 * b * U = d) :
    (∃ Ψ : Fin 2 → ℂ, Ψ ≠ 0 ∧ travelingLaxA c U U' U'' lam *ᵥ Ψ = Ω • Ψ) ↔
      Ω ^ 2 = charPolyP c d b lam := by
  refine ⟨fun ⟨Ψ, hΨ, hA⟩ ↦ omega_sq_eq_charPolyP_of_mulVec_eq h4 h5 hΨ hA, fun hΩ ↦ ?_⟩
  set A := travelingLaxA c U U' U'' lam
  have hAsq : A * A = (Ω ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [hΩ]; exact travelingLaxA_sq_eq_charPolyP_smul_one lam h4 h5
  have hmul : ∀ v : Fin 2 → ℂ, A *ᵥ ((A + Ω • 1) *ᵥ v) = Ω • ((A + Ω • 1) *ᵥ v) := fun v ↦ by
    rw [Matrix.mulVec_mulVec, Matrix.mul_add, hAsq, Matrix.mul_smul, Matrix.mul_one,
      sq, ← smul_smul, ← smul_add, add_comm (Ω • (1 : Matrix (Fin 2) (Fin 2) ℂ)) A,
      Matrix.smul_mulVec]
  by_cases h0 : (A + Ω • 1) *ᵥ ![1, 0] ≠ 0
  · exact ⟨_, h0, hmul ![1, 0]⟩
  · by_cases h1 : (A + Ω • 1) *ᵥ ![0, 1] ≠ 0
    · exact ⟨_, h1, hmul ![0, 1]⟩
    · push Not at h0 h1
      have h00 : A 0 0 + Ω = 0 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun h0 0
      have h10 : A 1 0 = 0 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun h0 1
      have h11 : A 1 1 + Ω = 0 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun h1 1
      have htr : A 0 0 + A 1 1 = 0 := by
        rw [← Matrix.trace_fin_two]; exact trace_travelingLaxA c U U' U'' lam
      have hΩ0 : Ω = 0 :=
        (mul_eq_zero.mp (show (2 : ℂ) * Ω = 0 by linear_combination h00 + h11 - htr)).resolve_left
          two_ne_zero
      refine ⟨![1, 0], fun h ↦ one_ne_zero (congr_fun h 0), ?_⟩
      ext i; match i with
      | 0 =>
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.smul_apply, smul_eq_mul, hΩ0]
        linear_combination h00 - hΩ0
      | 1 => simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h10, hΩ0]

/-- Sign counterexample showing `det(A) ≠ P(λ)` (rather, `-det(A) = P(λ)`) at `c = d = b = U = U' =
U'' = 0` and `λ = 1`, where `det(A) = -16` while `P(1) = 16`. -/
theorem det_travelingLaxA_ne_charPolyP_counterexample :
    (travelingLaxA 0 0 0 0 1).det = -16 ∧
      charPolyP 0 0 0 1 = 16 ∧
      (travelingLaxA 0 0 0 0 1).det ≠ charPolyP 0 0 0 1 := by
  have hdet : (travelingLaxA 0 0 0 0 1).det = -16 := by simp [Matrix.det_fin_two]; norm_num
  have hP : charPolyP 0 0 0 1 = 16 := by simp [charPolyP]
  exact ⟨hdet, hP, by rw [hdet, hP]; norm_num⟩

/-! ### 3. Lax Spectrum, Floquet Quasi-Periodicity, and Linearized Stability Spectrum -/

/-- For a continuous function `f : ℝ → E`, membership in `L^∞(ℝ, E)` with respect to Lebesgue
measure is equivalent to uniform boundedness of `‖f x‖` on `ℝ`. -/
theorem memLp_top_iff_exists_norm_le {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : Continuous f) :
    MeasureTheory.MemLp f ⊤ MeasureTheory.volume ↔ ∃ C : ℝ, ∀ x : ℝ, ‖f x‖ ≤ C := by
  constructor
  · intro h
    have hlt : MeasureTheory.eLpNormEssSup f MeasureTheory.volume ≠ ⊤ := by
      have htop := h.eLpNorm_lt_top
      rw [MeasureTheory.eLpNorm_exponent_top h.aestronglyMeasurable] at htop
      exact htop.ne
    set C : ℝ := (MeasureTheory.eLpNormEssSup f MeasureTheory.volume).toReal
    have hae : ∀ᵐ x ∂MeasureTheory.volume, ‖f x‖ ≤ C := by
      filter_upwards [MeasureTheory.ae_le_eLpNormEssSup (f := f) (μ := MeasureTheory.volume)]
        with x hx
      simpa [C] using ENNReal.toReal_mono hlt hx
    have hopen : IsOpen {x : ℝ | C < ‖f x‖} :=
      isOpen_lt continuous_const (continuous_norm.comp hf)
    have hmeas : MeasureTheory.volume {x : ℝ | C < ‖f x‖} = 0 := by
      rw [show {x : ℝ | C < ‖f x‖} = {x : ℝ | ¬ ‖f x‖ ≤ C} by ext x; simp [not_le]]
      exact MeasureTheory.ae_iff.mp hae
    refine ⟨C, fun x ↦ ?_⟩
    by_contra hx
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen x (not_le.mp hx)
    have hpos : (0 : ENNReal) < MeasureTheory.volume (Metric.ball x δ) := by
      rw [Real.ball_eq_Ioo, Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (by linarith)
    exact (hpos.trans_le ((MeasureTheory.measure_mono hball).trans hmeas.le)).ne rfl
  · rintro ⟨C, hC⟩
    exact MeasureTheory.memLp_top_of_bound hf.aestronglyMeasurable C
      (Filter.Eventually.of_forall hC)

/-- Componentwise uniform boundedness on `ℝ` for a `ℂ^2`-valued function. -/
def IsBoundedVec2 (Ψ : ℝ → Fin 2 → ℂ) : Prop :=
  ∃ C : ℝ, ∀ x : ℝ, ‖Ψ x 0‖ ≤ C ∧ ‖Ψ x 1‖ ≤ C

lemma isBoundedVec2_def (Ψ : ℝ → Fin 2 → ℂ) :
    IsBoundedVec2 Ψ = ∃ C : ℝ, ∀ x : ℝ, ‖Ψ x 0‖ ≤ C ∧ ‖Ψ x 1‖ ≤ C := by rfl
@[simp, grind =] lemma isBoundedVec2_iff (Ψ : ℝ → Fin 2 → ℂ) :
    IsBoundedVec2 Ψ ↔ ∃ C : ℝ, ∀ x : ℝ, ‖Ψ x 0‖ ≤ C ∧ ‖Ψ x 1‖ ≤ C := by rfl

/-- Uniform boundedness on `ℝ` for a scalar function `u : ℝ → ℂ`. -/
def IsBoundedScalar (u : ℝ → ℂ) : Prop := ∃ C : ℝ, ∀ x : ℝ, ‖u x‖ ≤ C

lemma isBoundedScalar_def (u : ℝ → ℂ) :
    IsBoundedScalar u = ∃ C : ℝ, ∀ x : ℝ, ‖u x‖ ≤ C := by rfl
@[simp, grind =] lemma isBoundedScalar_iff (u : ℝ → ℂ) :
    IsBoundedScalar u ↔ ∃ C : ℝ, ∀ x : ℝ, ‖u x‖ ≤ C := by rfl

/-- `x ↦ ![p x, q x]` is uniformly bounded iff both `p` and `q` are uniformly bounded. -/
theorem isBoundedVec2_pair_iff (p q : ℝ → ℂ) :
    IsBoundedVec2 (fun x ↦ ![p x, q x]) ↔ IsBoundedScalar p ∧ IsBoundedScalar q := by
  refine ⟨fun ⟨C, hC⟩ ↦ ⟨⟨C, fun x ↦ (hC x).1⟩, ⟨C, fun x ↦ (hC x).2⟩⟩, ?_⟩
  rintro ⟨⟨Cp, hCp⟩, ⟨Cq, hCq⟩⟩
  exact ⟨max Cp Cq, fun x ↦ ⟨(hCp x).trans (le_max_left _ _), (hCq x).trans (le_max_right _ _)⟩⟩

/-- Negation preserves uniform boundedness. -/
theorem IsBoundedScalar.neg {u : ℝ → ℂ} (hu : IsBoundedScalar u) :
    IsBoundedScalar (fun x ↦ -u x) := by
  rcases hu with ⟨C, hC⟩; exact ⟨C, fun x ↦ by simpa using hC x⟩

/-- Complex conjugation preserves uniform boundedness. -/
theorem IsBoundedScalar.conj {u : ℝ → ℂ} (hu : IsBoundedScalar u) :
    IsBoundedScalar (fun x ↦ starRingEnd ℂ (u x)) := by
  rcases hu with ⟨C, hC⟩; exact ⟨C, fun x ↦ by simpa using hC x⟩

/-- Spatial reflection `x ↦ -x` preserves uniform boundedness. -/
theorem IsBoundedScalar.comp_neg {u : ℝ → ℂ} (hu : IsBoundedScalar u) :
    IsBoundedScalar (fun x ↦ u (-x)) := by rcases hu with ⟨C, hC⟩; exact ⟨C, fun x ↦ hC (-x)⟩

/-- Pointwise solution predicate for the spatial AKNS Lax ODE `Ψ' = L(U, λ) Ψ`. -/
def IsLaxODESolution (U : ℝ → ℝ) (lam : ℂ) (p q : ℝ → ℂ) : Prop :=
  ∀ x : ℝ, HasDerivAt p (lam * p x + (U x : ℂ) * q x) x ∧
    HasDerivAt q (-(U x : ℂ) * p x - lam * q x) x

lemma isLaxODESolution_def (U : ℝ → ℝ) (lam : ℂ) (p q : ℝ → ℂ) :
    IsLaxODESolution U lam p q = (∀ x : ℝ, HasDerivAt p (lam * p x + (U x : ℂ) * q x) x ∧
      HasDerivAt q (-(U x : ℂ) * p x - lam * q x) x) := by rfl
@[simp, grind =] lemma isLaxODESolution_iff (U : ℝ → ℝ) (lam : ℂ) (p q : ℝ → ℂ) :
    IsLaxODESolution U lam p q ↔ ∀ x : ℝ, HasDerivAt p (lam * p x + (U x : ℂ) * q x) x ∧
      HasDerivAt q (-(U x : ℂ) * p x - lam * q x) x := by rfl

/-- The Lax spectrum `Σ ⊂ ℂ` of a wave profile `U`: parameters `λ ∈ ℂ` for which `Ψ' = L(U, λ) Ψ`
admits a nontrivial solution `Ψ = (p, q)^T ∈ L^∞(ℝ, ℂ^2)`. -/
def laxSpectrum (U : ℝ → ℝ) : Set ℂ :=
  {lam : ℂ | ∃ p q : ℝ → ℂ, (∃ x : ℝ, p x ≠ 0 ∨ q x ≠ 0) ∧
    MeasureTheory.MemLp (fun x ↦ ![p x, q x]) ⊤ MeasureTheory.volume ∧ IsLaxODESolution U lam p q}

lemma laxSpectrum_def (U : ℝ → ℝ) :
    laxSpectrum U = {lam : ℂ | ∃ p q : ℝ → ℂ, (∃ x : ℝ, p x ≠ 0 ∨ q x ≠ 0) ∧
      MeasureTheory.MemLp (fun x ↦ ![p x, q x]) ⊤ MeasureTheory.volume ∧
      IsLaxODESolution U lam p q} := by rfl
@[simp, grind =] lemma mem_laxSpectrum_iff (U : ℝ → ℝ) (lam : ℂ) :
    lam ∈ laxSpectrum U ↔ ∃ p q : ℝ → ℂ, (∃ x : ℝ, p x ≠ 0 ∨ q x ≠ 0) ∧
      MeasureTheory.MemLp (fun x ↦ ![p x, q x]) ⊤ MeasureTheory.volume ∧
      IsLaxODESolution U lam p q := by rfl

/-- Membership in `laxSpectrum U` is equivalent to existence of a nontrivial uniformly bounded
solution `(p, q)` of `Ψ' = L(U, λ) Ψ`. -/
theorem mem_laxSpectrum_iff_bounded (U : ℝ → ℝ) (lam : ℂ) :
    lam ∈ laxSpectrum U ↔
      ∃ p q : ℝ → ℂ, (∃ x : ℝ, p x ≠ 0 ∨ q x ≠ 0) ∧
        IsBoundedScalar p ∧ IsBoundedScalar q ∧ IsLaxODESolution U lam p q := by
  rw [mem_laxSpectrum_iff]
  refine exists₂_congr fun p q ↦ ?_
  have hcont_of : IsLaxODESolution U lam p q →
      Continuous (fun x : ℝ ↦ (![p x, q x] : Fin 2 → ℂ)) := fun hpq ↦
    continuous_pi fun i ↦ by
      fin_cases i
      · exact continuous_iff_continuousAt.mpr fun x ↦ (hpq x).1.continuousAt
      · exact continuous_iff_continuousAt.mpr fun x ↦ (hpq x).2.continuousAt
  refine ⟨fun ⟨hne, hlp, hpq⟩ ↦ ?_, fun ⟨hne, ⟨Cp, hCp⟩, ⟨Cq, hCq⟩, hpq⟩ ↦ ?_⟩
  · obtain ⟨C, hC⟩ := (memLp_top_iff_exists_norm_le (hcont_of hpq)).mp hlp
    exact ⟨hne, ⟨C, fun x ↦ (norm_le_pi_norm ![p x, q x] 0).trans (hC x)⟩,
      ⟨C, fun x ↦ (norm_le_pi_norm ![p x, q x] 1).trans (hC x)⟩, hpq⟩
  · refine ⟨hne, (memLp_top_iff_exists_norm_le (hcont_of hpq)).mpr
      ⟨max (max Cp Cq) 0, fun x ↦ ?_⟩, hpq⟩
    rw [pi_norm_le_iff_of_nonneg (le_max_right _ _)]
    intro i; fin_cases i
    · exact (hCp x).trans ((le_max_left _ _).trans (le_max_left _ _))
    · exact (hCq x).trans ((le_max_right _ _).trans (le_max_left _ _))

/-- Floquet quasi-periodicity `f(x + L) = f(x) e^{i θ L}` with period `L` and real exponent `θ`. -/
def IsFloquetQuasiPeriodic (L θ : ℝ) (f : ℝ → ℂ) : Prop :=
  ∀ x : ℝ, f (x + L) = f x * Complex.exp (Complex.I * (θ : ℂ) * (L : ℂ))

lemma isFloquetQuasiPeriodic_def (L θ : ℝ) (f : ℝ → ℂ) :
    IsFloquetQuasiPeriodic L θ f =
      ∀ x : ℝ, f (x + L) = f x * Complex.exp (Complex.I * (θ : ℂ) * (L : ℂ)) := by rfl
@[simp, grind =] lemma isFloquetQuasiPeriodic_iff (L θ : ℝ) (f : ℝ → ℂ) :
    IsFloquetQuasiPeriodic L θ f ↔
      ∀ x : ℝ, f (x + L) = f x * Complex.exp (Complex.I * (θ : ℂ) * (L : ℂ)) := by rfl

/-- The pointwise norm of a Floquet quasi-periodic function with real `L, θ` is `L`-periodic. -/
theorem IsFloquetQuasiPeriodic.periodic_norm {L θ : ℝ} {f : ℝ → ℂ}
    (hf : IsFloquetQuasiPeriodic L θ f) : Function.Periodic (fun x ↦ ‖f x‖) L := by
  intro x; dsimp; rw [hf x, norm_mul]
  have hexp : Complex.I * (θ : ℂ) * (L : ℂ) = ((θ * L : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hexp, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Every continuous Floquet quasi-periodic function with `L > 0` and `θ ∈ ℝ` is bounded on `ℝ`. -/
theorem IsFloquetQuasiPeriodic.isBoundedScalar {L θ : ℝ} {f : ℝ → ℂ}
    (hf : IsFloquetQuasiPeriodic L θ f) (hL : 0 < L) (hcont : Continuous f) :
    IsBoundedScalar f := by
  rcases isCompact_Icc.bddAbove_image (continuous_norm.comp hcont).continuousOn with ⟨C, hC⟩
  refine ⟨C, fun x ↦ ?_⟩
  let y : ℝ := x - ⌊x / L⌋ * L
  have hy_eq : ‖f y‖ = ‖f x‖ := hf.periodic_norm.sub_int_mul_eq ⌊x / L⌋
  have hy_mem : y ∈ Set.Icc 0 L := by
    have hy_fract : y = Int.fract (x / L) * L := by
      dsimp [y]; rw [Int.fract, sub_mul, div_mul_cancel₀ x hL.ne']
    rw [hy_fract]
    exact ⟨mul_nonneg (Int.fract_nonneg _) hL.le,
      mul_le_of_le_one_left hL.le (le_of_lt (Int.fract_lt_one _))⟩
  rw [← hy_eq]; exact hC ⟨y, hy_mem, rfl⟩

/-- Pointwise solution predicate for the separated traveling-wave Lax system
`Ψ' = L(U, λ) Ψ` and `[M(U, λ) + c L(U, λ)] Ψ = Ω Ψ`. -/
def IsSeparatedLaxEigenfunction (c : ℝ) (U : ℝ → ℝ) (lam Ω : ℂ) (p q : ℝ → ℂ) : Prop :=
  IsLaxODESolution U lam p q ∧
    ∀ x : ℝ, travelingLaxA (c : ℂ) (U x : ℂ) ((deriv U x : ℝ) : ℂ)
      ((iteratedDeriv 2 U x : ℝ) : ℂ) lam *ᵥ ![p x, q x] = Ω • ![p x, q x]

lemma isSeparatedLaxEigenfunction_def (c : ℝ) (U : ℝ → ℝ) (lam Ω : ℂ) (p q : ℝ → ℂ) :
    IsSeparatedLaxEigenfunction c U lam Ω p q =
      (IsLaxODESolution U lam p q ∧ ∀ x : ℝ, travelingLaxA (c : ℂ) (U x : ℂ)
        ((deriv U x : ℝ) : ℂ) ((iteratedDeriv 2 U x : ℝ) : ℂ) lam *ᵥ ![p x, q x] =
          Ω • ![p x, q x]) := by rfl
@[simp, grind =] lemma isSeparatedLaxEigenfunction_iff (c : ℝ) (U : ℝ → ℝ) (lam Ω : ℂ)
    (p q : ℝ → ℂ) :
    IsSeparatedLaxEigenfunction c U lam Ω p q ↔
      IsLaxODESolution U lam p q ∧ ∀ x : ℝ, travelingLaxA (c : ℂ) (U x : ℂ)
        ((deriv U x : ℝ) : ℂ) ((iteratedDeriv 2 U x : ℝ) : ℂ) lam *ᵥ ![p x, q x] =
          Ω • ![p x, q x] := by rfl

/-- Separation of variables for the time-dependent AKNS Lax pair on `u(x, t) = U(x - c t)`:
`(p, q)` solves `IsSeparatedLaxEigenfunction` iff `ψ(x, t) = ![p (x - c t) e^{Ω t},
q (x - c t) e^{Ω t}]` solves `∂_x ψ = L ψ` and `∂_t ψ = M ψ` everywhere on `ℝ^2`. -/
theorem isSeparatedLaxEigenfunction_iff_timeDependentLax
    (c : ℝ) (U : ℝ → ℝ) (lam Ω : ℂ) (p q : ℝ → ℂ) :
    IsSeparatedLaxEigenfunction c U lam Ω p q ↔
      let ψ : ℝ → ℝ → Fin 2 → ℂ := fun x t ↦
        ![p (x - c * t) * Complex.exp (Ω * (t : ℂ)),
          q (x - c * t) * Complex.exp (Ω * (t : ℂ))]
      ∀ x t : ℝ,
        HasDerivAt (fun y ↦ ψ y t) (laxL (U (x - c * t) : ℂ) lam *ᵥ ψ x t) x ∧
          HasDerivAt (fun s ↦ ψ x s)
            (laxM (U (x - c * t) : ℂ) ((deriv U (x - c * t) : ℝ) : ℂ)
              ((iteratedDeriv 2 U (x - c * t) : ℝ) : ℂ) lam *ᵥ ψ x t) t := by
  dsimp only
  let ψ : ℝ → ℝ → Fin 2 → ℂ := fun x t ↦
    ![p (x - c * t) * Complex.exp (Ω * (t : ℂ)),
      q (x - c * t) * Complex.exp (Ω * (t : ℂ))]
  have hexp : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Complex.exp (Ω * (s : ℂ)))
      (Ω * Complex.exp (Ω * (t : ℂ))) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ Ω * (s : ℂ)) Ω t := by
      simpa using ((hasDerivAt_id t).ofReal_comp).const_mul Ω
    simpa [mul_comm] using h1.cexp
  have hlin_t : ∀ x t : ℝ, HasDerivAt (fun s : ℝ ↦ x - c * s) (-c) t := fun x t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
      have h := (hasDerivAt_id t).const_mul c; rwa [mul_one] at h
    exact h1.const_sub x
  constructor
  · rintro ⟨hpq, hA⟩ x t
    let z := x - c * t
    have hlin_x : HasDerivAt (fun y : ℝ ↦ y - c * t) 1 x := (hasDerivAt_id x).sub_const (c * t)
    have hpx : HasDerivAt (fun y ↦ p (y - c * t)) (lam * p z + (U z : ℂ) * q z) x := by
      rw [← one_smul ℝ (lam * p z + (U z : ℂ) * q z)]; exact HasDerivAt.scomp x (hpq z).1 hlin_x
    have hqx : HasDerivAt (fun y ↦ q (y - c * t)) (-(U z : ℂ) * p z - lam * q z) x := by
      rw [← one_smul ℝ (-(U z : ℂ) * p z - lam * q z)]; exact HasDerivAt.scomp x (hpq z).2 hlin_x
    have hpt : HasDerivAt (fun s ↦ p (x - c * s))
        ((-c : ℝ) • (lam * p z + (U z : ℂ) * q z)) t := HasDerivAt.scomp t (hpq z).1 (hlin_t x t)
    have hqt : HasDerivAt (fun s ↦ q (x - c * s))
        ((-c : ℝ) • (-(U z : ℂ) * p z - lam * q z)) t := HasDerivAt.scomp t (hpq z).2 (hlin_t x t)
    have hM : laxM (U z : ℂ) ((deriv U z : ℝ) : ℂ) ((iteratedDeriv 2 U z : ℝ) : ℂ) lam *ᵥ
        ![p z, q z] = Ω • ![p z, q z] - (c : ℂ) • (laxL (U z : ℂ) lam *ᵥ ![p z, q z]) := by
      have hAz := hA z; rw [travelingLaxA_def, Matrix.add_mulVec, Matrix.smul_mulVec] at hAz
      exact eq_sub_of_add_eq hAz
    refine ⟨hasDerivAt_pi.mpr fun i ↦ ?_, hasDerivAt_pi.mpr fun i ↦ ?_⟩
    · match i with
      | 0 =>
        have hval : (laxL (U z : ℂ) lam *ᵥ ψ x t) 0 =
            (lam * p z + (U z : ℂ) * q z) * Complex.exp (Ω * (t : ℂ)) := by
          dsimp only [ψ]; rw [laxL_mulVec, Matrix.cons_val_zero]; ring
        rw [hval]; exact hpx.mul_const (Complex.exp (Ω * (t : ℂ)))
      | 1 =>
        have hval : (laxL (U z : ℂ) lam *ᵥ ψ x t) 1 =
            (-(U z : ℂ) * p z - lam * q z) * Complex.exp (Ω * (t : ℂ)) := by
          dsimp only [ψ]; rw [laxL_mulVec, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
        rw [hval]; exact hqx.mul_const (Complex.exp (Ω * (t : ℂ)))
    · match i with
      | 0 =>
        have h0 := congr_fun hM 0
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          laxL_apply_zero_zero, laxL_apply_zero_one] at h0
        have hval : (laxM (U z : ℂ) ((deriv U z : ℝ) : ℂ)
            ((iteratedDeriv 2 U z : ℝ) : ℂ) lam *ᵥ ψ x t) 0 =
            ((-c : ℝ) • (lam * p z + (U z : ℂ) * q z)) * Complex.exp (Ω * (t : ℂ)) +
              p z * (Ω * Complex.exp (Ω * (t : ℂ))) := by
          simp only [ψ, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
            Matrix.cons_val_one, Complex.real_smul, Complex.ofReal_neg]
          linear_combination Complex.exp (Ω * (t : ℂ)) * h0
        rw [hval]; exact hpt.mul (hexp t)
      | 1 =>
        have h1 := congr_fun hM 1
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          laxL_apply_one_zero, laxL_apply_one_one] at h1
        have hval : (laxM (U z : ℂ) ((deriv U z : ℝ) : ℂ)
            ((iteratedDeriv 2 U z : ℝ) : ℂ) lam *ᵥ ψ x t) 1 =
            ((-c : ℝ) • (-(U z : ℂ) * p z - lam * q z)) * Complex.exp (Ω * (t : ℂ)) +
              q z * (Ω * Complex.exp (Ω * (t : ℂ))) := by
          simp only [ψ, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
            Matrix.cons_val_one, Complex.real_smul, Complex.ofReal_neg]
          linear_combination Complex.exp (Ω * (t : ℂ)) * h1
        rw [hval]; exact hqt.mul (hexp t)
  · intro h
    have hpq : IsLaxODESolution U lam p q := fun x ↦ by
      have hx := hasDerivAt_pi.mp (h x 0).1
      exact ⟨by simpa [ψ, laxL_mulVec] using hx 0, by simpa [ψ, laxL_mulVec] using hx 1⟩
    refine ⟨hpq, fun x ↦ ?_⟩
    have ht := hasDerivAt_pi.mp (h x 0).2
    have hpx0 : HasDerivAt p (lam * p x + (U x : ℂ) * q x) (x - c * 0) := by simpa using (hpq x).1
    have hqx0 : HasDerivAt q (-(U x : ℂ) * p x - lam * q x) (x - c * 0) := by simpa using (hpq x).2
    have hpt := (HasDerivAt.scomp 0 hpx0 (hlin_t x 0)).fun_mul (hexp 0)
    have hqt := (HasDerivAt.scomp 0 hqx0 (hlin_t x 0)).fun_mul (hexp 0)
    have heq0 := hpt.unique (by simpa [ψ] using ht 0)
    have heq1 := hqt.unique (by simpa [ψ] using ht 1)
    simp only [Function.comp_apply, mul_zero, sub_zero, Complex.ofReal_zero, Complex.exp_zero,
      Complex.real_smul, Complex.ofReal_neg, mul_one] at heq0 heq1
    ext i; match i with
    | 0 =>
      simp only [travelingLaxA_def, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, laxL_mulVec, Matrix.cons_val_zero]
      linear_combination -heq0
    | 1 =>
      simp only [travelingLaxA_def, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, laxL_mulVec, Matrix.cons_val_one, Matrix.cons_val_zero]
      linear_combination -heq1

/-- Classical `C^3` solution predicate for the linearized mKdV spectral stability problem
`Λ u + u''' + 12 U U' u + 6 U^2 u' - c u' = 0`. -/
def IsStabilityEigenfunction (c : ℝ) (U : ℝ → ℝ) (Λ : ℂ) (u : ℝ → ℂ) : Prop :=
  ContDiff ℝ 3 u ∧ ∀ x : ℝ,
    Λ * u x + iteratedDeriv 3 u x + 12 * (U x : ℂ) * ((deriv U x : ℝ) : ℂ) * u x +
      6 * (U x : ℂ) ^ 2 * deriv u x - (c : ℂ) * deriv u x = 0

lemma isStabilityEigenfunction_def (c : ℝ) (U : ℝ → ℝ) (Λ : ℂ) (u : ℝ → ℂ) :
    IsStabilityEigenfunction c U Λ u = (ContDiff ℝ 3 u ∧ ∀ x : ℝ,
      Λ * u x + iteratedDeriv 3 u x + 12 * (U x : ℂ) * ((deriv U x : ℝ) : ℂ) * u x +
        6 * (U x : ℂ) ^ 2 * deriv u x - (c : ℂ) * deriv u x = 0) := by rfl
@[simp, grind =] lemma isStabilityEigenfunction_iff (c : ℝ) (U : ℝ → ℝ) (Λ : ℂ) (u : ℝ → ℂ) :
    IsStabilityEigenfunction c U Λ u ↔ ContDiff ℝ 3 u ∧ ∀ x : ℝ,
      Λ * u x + iteratedDeriv 3 u x + 12 * (U x : ℂ) * ((deriv U x : ℝ) : ℂ) * u x +
        6 * (U x : ℂ) ^ 2 * deriv u x - (c : ℂ) * deriv u x = 0 := by rfl

/-- For differentiable `U`, the expanded stability equation is equivalent to the conservative
form `Λ u + u''' + 6 (U^2 u)' - c u' = 0` on `C^3` functions `u`. -/
theorem isStabilityEigenfunction_iff_deriv_mul {c : ℝ} {U : ℝ → ℝ} {Λ : ℂ} {u : ℝ → ℂ}
    (hU : Differentiable ℝ U) :
    IsStabilityEigenfunction c U Λ u ↔
      ContDiff ℝ 3 u ∧ ∀ x : ℝ,
        Λ * u x + iteratedDeriv 3 u x +
          6 * deriv (fun y : ℝ ↦ (U y : ℂ) ^ 2 * u y) x - (c : ℂ) * deriv u x = 0 := by
  rw [isStabilityEigenfunction_iff]
  refine and_congr_right fun hu3 ↦ ?_
  have hu : Differentiable ℝ u := hu3.differentiable (by norm_num)
  have hderiv : ∀ x : ℝ,
      deriv (fun y : ℝ ↦ (U y : ℂ) ^ 2 * u y) x =
        2 * (U x : ℂ) * ((deriv U x : ℝ) : ℂ) * u x + (U x : ℂ) ^ 2 * deriv u x := fun x ↦
    ((hasDerivAt_sq_of_hasDerivAt ((hU x).hasDerivAt.ofReal_comp)).mul (hu x).hasDerivAt).deriv
  refine forall_congr' fun x ↦ ?_; rw [hderiv x]; ring_nf

/-- The linearized spectral stability spectrum of a traveling wave profile `U` with wave speed `c`:
values `Λ ∈ ℂ` admitting a nontrivial `C^3` eigenfunction `u ∈ L^∞(ℝ, ℂ)`. -/
def stabilitySpectrum (c : ℝ) (U : ℝ → ℝ) : Set ℂ :=
  {Λ : ℂ | ∃ u : ℝ → ℂ, (∃ x : ℝ, u x ≠ 0) ∧
    MeasureTheory.MemLp u ⊤ MeasureTheory.volume ∧ IsStabilityEigenfunction c U Λ u}

lemma stabilitySpectrum_def (c : ℝ) (U : ℝ → ℝ) :
    stabilitySpectrum c U = {Λ : ℂ | ∃ u : ℝ → ℂ, (∃ x : ℝ, u x ≠ 0) ∧
      MeasureTheory.MemLp u ⊤ MeasureTheory.volume ∧ IsStabilityEigenfunction c U Λ u} := by rfl
@[simp, grind =] lemma mem_stabilitySpectrum_iff (c : ℝ) (U : ℝ → ℝ) (Λ : ℂ) :
    Λ ∈ stabilitySpectrum c U ↔ ∃ u : ℝ → ℂ, (∃ x : ℝ, u x ≠ 0) ∧
      MeasureTheory.MemLp u ⊤ MeasureTheory.volume ∧ IsStabilityEigenfunction c U Λ u := by rfl

/-- Membership in `stabilitySpectrum c U` is equivalent to existence of a nontrivial uniformly
bounded `C^3` solution of the linearized mKdV spectral stability equation. -/
theorem mem_stabilitySpectrum_iff_bounded (c : ℝ) (U : ℝ → ℝ) (Λ : ℂ) :
    Λ ∈ stabilitySpectrum c U ↔
      ∃ u : ℝ → ℂ, (∃ x : ℝ, u x ≠ 0) ∧ IsBoundedScalar u ∧ IsStabilityEigenfunction c U Λ u := by
  rw [mem_stabilitySpectrum_iff]
  refine exists_congr fun u ↦ ⟨?_, ?_⟩
  · rintro ⟨hne, hlp, hu⟩; exact ⟨hne, (memLp_top_iff_exists_norm_le hu.1.continuous).mp hlp, hu⟩
  · rintro ⟨hne, hbdd, hu⟩; exact ⟨hne, (memLp_top_iff_exists_norm_le hu.1.continuous).mpr hbdd, hu⟩

private lemma deriv_conj_eq {f : ℝ → ℂ} (hf : Differentiable ℝ f) (x : ℝ) :
    deriv (fun y ↦ starRingEnd ℂ (f y)) x = starRingEnd ℂ (deriv f x) := by
  simpa [RCLike.star_def] using (hf x).hasDerivAt.star.deriv

private lemma iteratedDeriv_three_conj_eq {u : ℝ → ℂ} (hu : ContDiff ℝ 3 u) (x : ℝ) :
    iteratedDeriv 3 (fun y ↦ starRingEnd ℂ (u y)) x = starRingEnd ℂ (iteratedDeriv 3 u x) := by
  have hu1 : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hd1 : ContDiff ℝ 2 (deriv u) :=
    ((contDiff_succ_iff_deriv (n := 2)).mp (by norm_num; exact hu)).2.2
  have hu2 : Differentiable ℝ (deriv u) := hd1.differentiable (by norm_num)
  have hd2 : ContDiff ℝ 1 (deriv (deriv u)) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp (by norm_num; exact hd1)).2.2
  have h1 : deriv (fun y ↦ starRingEnd ℂ (u y)) = fun y ↦ starRingEnd ℂ (deriv u y) :=
    funext (deriv_conj_eq hu1)
  have h2 : deriv (deriv (fun y ↦ starRingEnd ℂ (u y))) =
      fun y ↦ starRingEnd ℂ (deriv (deriv u) y) := by rw [h1]; exact funext (deriv_conj_eq hu2)
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
    iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, h2]
  exact deriv_conj_eq (hd2.differentiable (by norm_num)) x

/-- Complex-conjugation symmetry of the stability spectrum for a real profile `U`. -/
theorem conj_mem_stabilitySpectrum_iff (c : ℝ) (U : ℝ → ℝ) (Λ : ℂ) :
    starRingEnd ℂ Λ ∈ stabilitySpectrum c U ↔ Λ ∈ stabilitySpectrum c U := by
  have hdir : ∀ {μ : ℂ}, μ ∈ stabilitySpectrum c U → starRingEnd ℂ μ ∈ stabilitySpectrum c U := by
    intro μ hμ; rw [mem_stabilitySpectrum_iff_bounded] at hμ ⊢
    rcases hμ with ⟨u, ⟨x₀, hx₀⟩, hbdd, hu3, hode⟩
    refine ⟨fun x ↦ starRingEnd ℂ (u x), ⟨x₀, (map_ne_zero (starRingEnd ℂ)).mpr hx₀⟩,
      hbdd.conj, Complex.conjCLE.contDiff.comp hu3, fun x ↦ ?_⟩
    rw [iteratedDeriv_three_conj_eq hu3 x, deriv_conj_eq (hu3.differentiable (by norm_num)) x]
    simpa only [map_add, map_sub, map_mul, map_pow, map_zero, map_ofNat, Complex.conj_ofReal]
      using congr_arg (starRingEnd ℂ) (hode x)
  exact ⟨fun h ↦ by simpa using hdir h, hdir⟩

/-- Reflection symmetry of the stability spectrum for an even profile `U(-x) = U(x)`. -/
theorem neg_mem_stabilitySpectrum_of_even {c : ℝ} {U : ℝ → ℝ}
    (hU_even : ∀ x : ℝ, U (-x) = U x) (Λ : ℂ) :
    -Λ ∈ stabilitySpectrum c U ↔ Λ ∈ stabilitySpectrum c U := by
  have hderiv_even : ∀ x : ℝ, deriv U (-x) = -deriv U x := fun x ↦ by
    have hfun : (fun y ↦ U (-y)) = U := funext hU_even
    have h1 : deriv U x = -deriv U (-x) := by simpa [hfun] using deriv_comp_neg (f := U) (x := x)
    linarith
  have hdir : ∀ {μ : ℂ}, μ ∈ stabilitySpectrum c U → -μ ∈ stabilitySpectrum c U := by
    intro μ hμ; rw [mem_stabilitySpectrum_iff_bounded] at hμ ⊢
    rcases hμ with ⟨u, ⟨x₀, hx₀⟩, hbdd, hu3, hode⟩
    refine ⟨fun x ↦ u (-x), ⟨-x₀, by simpa using hx₀⟩, hbdd.comp_neg,
      hu3.comp contDiff_neg, fun x ↦ ?_⟩
    have hd1 : deriv (fun y ↦ u (-y)) x = -deriv u (-x) := deriv_comp_neg u x
    have hd3 : iteratedDeriv 3 (fun y ↦ u (-y)) x = -iteratedDeriv 3 u (-x) := by
      rw [iteratedDeriv_comp_neg 3 u x]; norm_num
    rw [hd1, hd3, ← hU_even x, show deriv U x = -deriv U (-x) by linarith [hderiv_even x]]
    push_cast; linear_combination -(hode (-x))
  exact ⟨fun h ↦ by simpa using hdir h, hdir⟩

/-! ### 4. Squared Eigenfunction Relation -/

/-- The squared eigenfunction `u(x) := p(x)^2 - q(x)^2`. -/
def squaredEigenfunction (p q : ℝ → ℂ) (x : ℝ) : ℂ := p x ^ 2 - q x ^ 2

lemma squaredEigenfunction_def (p q : ℝ → ℂ) :
    squaredEigenfunction p q = fun x ↦ p x ^ 2 - q x ^ 2 := by rfl
@[simp, grind =] lemma squaredEigenfunction_apply (p q : ℝ → ℂ) (x : ℝ) :
    squaredEigenfunction p q x = p x ^ 2 - q x ^ 2 := by rfl

/-- If `p` and `q` are uniformly bounded on `ℝ`, then `p^2 - q^2` is uniformly bounded on `ℝ`. -/
nonrec theorem IsBoundedScalar.squaredEigenfunction {p q : ℝ → ℂ}
    (hp : IsBoundedScalar p) (hq : IsBoundedScalar q) :
    IsBoundedScalar (squaredEigenfunction p q) := by
  rcases hp with ⟨Cp, hCp⟩; rcases hq with ⟨Cq, hCq⟩
  refine ⟨Cp ^ 2 + Cq ^ 2, fun x ↦ ?_⟩
  calc ‖squaredEigenfunction p q x‖ = ‖p x ^ 2 - q x ^ 2‖ := rfl
    _ ≤ ‖p x ^ 2‖ + ‖q x ^ 2‖ := norm_sub_le _ _
    _ = ‖p x‖ ^ 2 + ‖q x‖ ^ 2 := by simp [norm_pow]
    _ ≤ Cp ^ 2 + Cq ^ 2 := add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hCp x) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (hCq x) 2)

/-- Bootstrapping regularity: for a `C^2` profile `U`, any Lax ODE solution `(p, q)` is `C^3`. -/
theorem IsLaxODESolution.contDiff_three {U : ℝ → ℝ} {lam : ℂ} {p q : ℝ → ℂ}
    (hpq : IsLaxODESolution U lam p q) (hU : ContDiff ℝ 2 U) :
    ContDiff ℝ 3 p ∧ ContDiff ℝ 3 q := by
  have hp_diff : Differentiable ℝ p := fun x ↦ (hpq x).1.differentiableAt
  have hq_diff : Differentiable ℝ q := fun x ↦ (hpq x).2.differentiableAt
  have hdp : deriv p = fun x ↦ lam * p x + (U x : ℂ) * q x := funext fun x ↦ (hpq x).1.deriv
  have hdq : deriv q = fun x ↦ -(U x : ℂ) * p x - lam * q x := funext fun x ↦ (hpq x).2.deriv
  have hUc : ContDiff ℝ 2 (fun x ↦ (U x : ℂ)) := Complex.ofRealCLM.contDiff.comp hU
  have step : ∀ {n : ℕ}, (n : ℕ∞) ≤ 2 → ContDiff ℝ n p → ContDiff ℝ n q →
      ContDiff ℝ (n + 1 : ℕ) p ∧ ContDiff ℝ (n + 1 : ℕ) q := fun {n} hn hp hq ↦ by
    have hUn : ContDiff ℝ n (fun x ↦ (U x : ℂ)) := hUc.of_le (by exact_mod_cast hn)
    exact ⟨(contDiff_succ_iff_deriv (n := n)).mpr
        ⟨hp_diff, by simp, by rw [hdp]; exact (contDiff_const.mul hp).add (hUn.mul hq)⟩,
      (contDiff_succ_iff_deriv (n := n)).mpr
        ⟨hq_diff, by simp, by rw [hdq]; exact (hUn.neg.mul hp).sub (contDiff_const.mul hq)⟩⟩
  have h1 := step (n := 0) (by norm_num)
    (contDiff_zero.mpr hp_diff.continuous) (contDiff_zero.mpr hq_diff.continuous)
  have h2 := step (n := 1) (by norm_num) h1.1 h1.2
  exact step (n := 2) (by norm_num) h2.1 h2.2

/-- For a `C^2` profile `U`, the first component `p` of a Lax ODE solution is `C^3`. -/
theorem IsLaxODESolution.contDiff_three_p {U : ℝ → ℝ} {lam : ℂ} {p q : ℝ → ℂ}
    (hpq : IsLaxODESolution U lam p q) (hU : ContDiff ℝ 2 U) : ContDiff ℝ 3 p :=
  (hpq.contDiff_three hU).1

/-- For a `C^2` profile `U`, the second component `q` of a Lax ODE solution is `C^3`. -/
theorem IsLaxODESolution.contDiff_three_q {U : ℝ → ℝ} {lam : ℂ} {p q : ℝ → ℂ}
    (hpq : IsLaxODESolution U lam p q) (hU : ContDiff ℝ 2 U) : ContDiff ℝ 3 q :=
  (hpq.contDiff_three hU).2

private lemma iteratedDeriv_three_sq {f f' f'' f''' : ℝ → ℂ}
    (hf1 : ∀ x : ℝ, HasDerivAt f (f' x) x) (hf2 : ∀ x : ℝ, HasDerivAt f' (f'' x) x)
    (hf3 : ∀ x : ℝ, HasDerivAt f'' (f''' x) x) (x : ℝ) :
    iteratedDeriv 3 (fun y : ℝ ↦ f y ^ 2) x = 2 * f x * f''' x + 6 * f' x * f'' x := by
  have hd1_eq : deriv (fun y : ℝ ↦ f y ^ 2) = fun y : ℝ ↦ 2 * f y * f' y :=
    funext fun y ↦ (hasDerivAt_sq_of_hasDerivAt (hf1 y)).deriv
  have hd2_eq : iteratedDeriv 2 (fun y : ℝ ↦ f y ^ 2) =
      fun y : ℝ ↦ 2 * f' y ^ 2 + 2 * f y * f'' y := by
    ext y; rw [iteratedDeriv_succ, iteratedDeriv_one, hd1_eq]
    have hd2 : HasDerivAt (fun z : ℝ ↦ 2 * f z * f' z) (2 * f' y ^ 2 + 2 * f y * f'' y) y := by
      convert ((hf1 y).const_mul 2).mul (hf2 y) using 1; ring
    exact hd2.deriv
  have hd3 : HasDerivAt (fun y : ℝ ↦ 2 * f' y ^ 2 + 2 * f y * f'' y)
      (2 * f x * f''' x + 6 * f' x * f'' x) x := by
    convert ((hasDerivAt_sq_of_hasDerivAt (hf2 x)).const_mul 2).add
      (((hf1 x).const_mul 2).mul (hf3 x)) using 1; ring
  rw [iteratedDeriv_succ, hd2_eq]; exact hd3.deriv

/-- Second derivative formula `p'' = λ^2 p + U' q - U^2 p` for a Lax ODE solution. -/
theorem IsLaxODESolution.hasDerivAt_deriv_p {U : ℝ → ℝ} {lam : ℂ} {p q : ℝ → ℂ}
    (hpq : IsLaxODESolution U lam p q) (hU1 : ∀ x : ℝ, HasDerivAt U (deriv U x) x) (x : ℝ) :
    HasDerivAt (deriv p)
      (lam ^ 2 * p x + ((deriv U x : ℝ) : ℂ) * q x - (U x : ℂ) ^ 2 * p x) x := by
  rw [show deriv p = fun y : ℝ ↦ lam * p y + (U y : ℂ) * q y from funext fun y ↦ (hpq y).1.deriv]
  convert ((hpq x).1.const_mul lam).add (((hU1 x).ofReal_comp).mul (hpq x).2) using 1; ring

/-- Second derivative formula `q'' = λ^2 q - U^2 q - U' p` for a Lax ODE solution. -/
theorem IsLaxODESolution.hasDerivAt_deriv_q {U : ℝ → ℝ} {lam : ℂ} {p q : ℝ → ℂ}
    (hpq : IsLaxODESolution U lam p q) (hU1 : ∀ x : ℝ, HasDerivAt U (deriv U x) x) (x : ℝ) :
    HasDerivAt (deriv q)
      (lam ^ 2 * q x - (U x : ℂ) ^ 2 * q x - ((deriv U x : ℝ) : ℂ) * p x) x := by
  rw [show deriv q = fun y : ℝ ↦ -(U y : ℂ) * p y - lam * q y from funext fun y ↦ (hpq y).2.deriv]
  have h1 : HasDerivAt (fun y : ℝ ↦ -(U y : ℂ) * p y)
      (-((deriv U x : ℝ) : ℂ) * p x + -(U x : ℂ) * (lam * p x + (U x : ℂ) * q x)) x :=
    (((hU1 x).ofReal_comp).neg).mul (hpq x).1
  convert h1.sub ((hpq x).2.const_mul lam) using 1; ring

/-- Third derivative formula for the first component `p` of a Lax ODE solution. -/
theorem IsLaxODESolution.hasDerivAt_iteratedDeriv_two_p {U : ℝ → ℝ} {lam : ℂ} {p q : ℝ → ℂ}
    (hpq : IsLaxODESolution U lam p q) (hU1 : ∀ x : ℝ, HasDerivAt U (deriv U x) x)
    (hU2 : ∀ x : ℝ, HasDerivAt (deriv U) (iteratedDeriv 2 U x) x) (x : ℝ) :
    HasDerivAt (iteratedDeriv 2 p)
      (lam ^ 3 * p x + lam ^ 2 * (U x : ℂ) * q x + ((iteratedDeriv 2 U x : ℝ) : ℂ) * q x -
        3 * (U x : ℂ) * ((deriv U x : ℝ) : ℂ) * p x - lam * ((deriv U x : ℝ) : ℂ) * q x -
        lam * (U x : ℂ) ^ 2 * p x - (U x : ℂ) ^ 3 * q x) x := by
  have hd2p : iteratedDeriv 2 p =
      fun y : ℝ ↦ lam ^ 2 * p y + ((deriv U y : ℝ) : ℂ) * q y - (U y : ℂ) ^ 2 * p y := by
    ext y; rw [iteratedDeriv_succ, iteratedDeriv_one]; exact (hpq.hasDerivAt_deriv_p hU1 y).deriv
  rw [hd2p]
  convert (((hpq x).1.const_mul (lam ^ 2)).add (((hU2 x).ofReal_comp).mul (hpq x).2)).sub
    ((hasDerivAt_sq_of_hasDerivAt (hU1 x).ofReal_comp).mul (hpq x).1) using 1; ring

/-- Third derivative formula for the second component `q` of a Lax ODE solution. -/
theorem IsLaxODESolution.hasDerivAt_iteratedDeriv_two_q {U : ℝ → ℝ} {lam : ℂ} {p q : ℝ → ℂ}
    (hpq : IsLaxODESolution U lam p q) (hU1 : ∀ x : ℝ, HasDerivAt U (deriv U x) x)
    (hU2 : ∀ x : ℝ, HasDerivAt (deriv U) (iteratedDeriv 2 U x) x) (x : ℝ) :
    HasDerivAt (iteratedDeriv 2 q)
      (-lam ^ 3 * q x - lam ^ 2 * (U x : ℂ) * p x - ((iteratedDeriv 2 U x : ℝ) : ℂ) * p x -
        3 * (U x : ℂ) * ((deriv U x : ℝ) : ℂ) * q x - lam * ((deriv U x : ℝ) : ℂ) * p x +
        lam * (U x : ℂ) ^ 2 * q x + (U x : ℂ) ^ 3 * p x) x := by
  have hd2q : iteratedDeriv 2 q =
      fun y : ℝ ↦ lam ^ 2 * q y - (U y : ℂ) ^ 2 * q y - ((deriv U y : ℝ) : ℂ) * p y := by
    ext y; rw [iteratedDeriv_succ, iteratedDeriv_one]; exact (hpq.hasDerivAt_deriv_q hU1 y).deriv
  rw [hd2q]
  convert (((hpq x).2.const_mul (lam ^ 2)).sub
    ((hasDerivAt_sq_of_hasDerivAt (hU1 x).ofReal_comp).mul (hpq x).2)).sub
      (((hU2 x).ofReal_comp).mul (hpq x).1) using 1; ring

/-- Explicit expansion of `(p^2)'''` for a solution `(p, q)` of `Ψ' = L(U, λ) Ψ`. -/
theorem IsLaxODESolution.iteratedDeriv_three_sq_p {U : ℝ → ℝ} {lam : ℂ} {p q : ℝ → ℂ}
    (hpq : IsLaxODESolution U lam p q) (hU1 : ∀ x : ℝ, HasDerivAt U (deriv U x) x)
    (hU2 : ∀ x : ℝ, HasDerivAt (deriv U) (iteratedDeriv 2 U x) x) (x : ℝ) :
    iteratedDeriv 3 (fun y : ℝ ↦ p y ^ 2) x =
      8 * lam ^ 3 * p x ^ 2 + 8 * lam ^ 2 * (U x : ℂ) * p x * q x +
        4 * lam * ((deriv U x : ℝ) : ℂ) * p x * q x - 8 * lam * (U x : ℂ) ^ 2 * p x ^ 2 -
        8 * (U x : ℂ) ^ 3 * p x * q x + 6 * (U x : ℂ) * ((deriv U x : ℝ) : ℂ) * q x ^ 2 -
        6 * (U x : ℂ) * ((deriv U x : ℝ) : ℂ) * p x ^ 2 +
        2 * ((iteratedDeriv 2 U x : ℝ) : ℂ) * p x * q x := by
  have hp1 : ∀ y : ℝ, HasDerivAt p (deriv p y) y := fun y ↦ by rw [(hpq y).1.deriv]; exact (hpq y).1
  have hp2 : ∀ y : ℝ, HasDerivAt (deriv p) (iteratedDeriv 2 p y) y := fun y ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, (hpq.hasDerivAt_deriv_p hU1 y).deriv]
    exact hpq.hasDerivAt_deriv_p hU1 y
  have hd2p : iteratedDeriv 2 p x =
      lam ^ 2 * p x + ((deriv U x : ℝ) : ℂ) * q x - (U x : ℂ) ^ 2 * p x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]; exact (hpq.hasDerivAt_deriv_p hU1 x).deriv
  rw [iteratedDeriv_three_sq hp1 hp2 (hpq.hasDerivAt_iteratedDeriv_two_p hU1 hU2) x,
    (hpq x).1.deriv, hd2p]; ring

/-- Explicit expansion of `(q^2)'''` for a solution `(p, q)` of `Ψ' = L(U, λ) Ψ`. -/
theorem IsLaxODESolution.iteratedDeriv_three_sq_q {U : ℝ → ℝ} {lam : ℂ} {p q : ℝ → ℂ}
    (hpq : IsLaxODESolution U lam p q) (hU1 : ∀ x : ℝ, HasDerivAt U (deriv U x) x)
    (hU2 : ∀ x : ℝ, HasDerivAt (deriv U) (iteratedDeriv 2 U x) x) (x : ℝ) :
    iteratedDeriv 3 (fun y : ℝ ↦ q y ^ 2) x =
      -8 * lam ^ 3 * q x ^ 2 - 8 * lam ^ 2 * (U x : ℂ) * p x * q x +
        4 * lam * ((deriv U x : ℝ) : ℂ) * p x * q x + 8 * lam * (U x : ℂ) ^ 2 * q x ^ 2 +
        8 * (U x : ℂ) ^ 3 * p x * q x - 6 * (U x : ℂ) * ((deriv U x : ℝ) : ℂ) * q x ^ 2 +
        6 * (U x : ℂ) * ((deriv U x : ℝ) : ℂ) * p x ^ 2 -
        2 * ((iteratedDeriv 2 U x : ℝ) : ℂ) * p x * q x := by
  have hq1 : ∀ y : ℝ, HasDerivAt q (deriv q y) y := fun y ↦ by rw [(hpq y).2.deriv]; exact (hpq y).2
  have hq2 : ∀ y : ℝ, HasDerivAt (deriv q) (iteratedDeriv 2 q y) y := fun y ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, (hpq.hasDerivAt_deriv_q hU1 y).deriv]
    exact hpq.hasDerivAt_deriv_q hU1 y
  have hd2q : iteratedDeriv 2 q x =
      lam ^ 2 * q x - (U x : ℂ) ^ 2 * q x - ((deriv U x : ℝ) : ℂ) * p x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]; exact (hpq.hasDerivAt_deriv_q hU1 x).deriv
  rw [iteratedDeriv_three_sq hq1 hq2 (hpq.hasDerivAt_iteratedDeriv_two_q hU1 hU2) x,
    (hpq x).2.deriv, hd2q]; ring

/-- Identity `(p^2)''' + 12 U U' p^2 + 6 U^2 (p^2)' - c (p^2)' = -2 Ω p^2 + 6 U U' (p^2 + q^2)`. -/
theorem iteratedDeriv_three_sq_p_lhs_eq {c : ℝ} {U : ℝ → ℝ} {lam Ω : ℂ} {p q : ℝ → ℂ}
    (hsep : IsSeparatedLaxEigenfunction c U lam Ω p q)
    (hU1 : ∀ x : ℝ, HasDerivAt U (deriv U x) x)
    (hU2 : ∀ x : ℝ, HasDerivAt (deriv U) (iteratedDeriv 2 U x) x) (x : ℝ) :
    iteratedDeriv 3 (fun y : ℝ ↦ p y ^ 2) x +
        12 * (U x : ℂ) * ((deriv U x : ℝ) : ℂ) * p x ^ 2 +
        6 * (U x : ℂ) ^ 2 * deriv (fun y : ℝ ↦ p y ^ 2) x -
        (c : ℂ) * deriv (fun y : ℝ ↦ p y ^ 2) x =
      -2 * Ω * p x ^ 2 +
        6 * (U x : ℂ) * ((deriv U x : ℝ) : ℂ) * (p x ^ 2 + q x ^ 2) := by
  have hdp2 := (hasDerivAt_sq_of_hasDerivAt (hsep.1 x).1).deriv
  have h0 := congr_fun (hsep.2 x) 0
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, travelingLaxA_apply_zero_zero,
    travelingLaxA_apply_zero_one, Pi.smul_apply, smul_eq_mul] at h0
  rw [hsep.1.iteratedDeriv_three_sq_p hU1 hU2 x, hdp2]
  linear_combination -2 * p x * h0

/-- Identity `(q^2)''' + 12 U U' q^2 + 6 U^2 (q^2)' - c (q^2)' = -2 Ω q^2 + 6 U U' (p^2 + q^2)`. -/
theorem iteratedDeriv_three_sq_q_lhs_eq {c : ℝ} {U : ℝ → ℝ} {lam Ω : ℂ} {p q : ℝ → ℂ}
    (hsep : IsSeparatedLaxEigenfunction c U lam Ω p q)
    (hU1 : ∀ x : ℝ, HasDerivAt U (deriv U x) x)
    (hU2 : ∀ x : ℝ, HasDerivAt (deriv U) (iteratedDeriv 2 U x) x) (x : ℝ) :
    iteratedDeriv 3 (fun y : ℝ ↦ q y ^ 2) x +
        12 * (U x : ℂ) * ((deriv U x : ℝ) : ℂ) * q x ^ 2 +
        6 * (U x : ℂ) ^ 2 * deriv (fun y : ℝ ↦ q y ^ 2) x -
        (c : ℂ) * deriv (fun y : ℝ ↦ q y ^ 2) x =
      -2 * Ω * q x ^ 2 +
        6 * (U x : ℂ) * ((deriv U x : ℝ) : ℂ) * (p x ^ 2 + q x ^ 2) := by
  have hdq2 := (hasDerivAt_sq_of_hasDerivAt (hsep.1 x).2).deriv
  have h1 := congr_fun (hsep.2 x) 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, travelingLaxA_apply_one_zero,
    travelingLaxA_apply_one_one, Pi.smul_apply, smul_eq_mul] at h1
  rw [hsep.1.iteratedDeriv_three_sq_q hU1 hU2 x, hdq2]
  linear_combination -2 * q x * h1

/-- For a `C^2` profile `U` and a separated Lax eigenfunction `(p, q)` with temporal eigenvalue
`Ω`, the squared eigenfunction `u = p^2 - q^2` is `C^3` and solves the linearized mKdV stability
problem with eigenvalue `Λ = 2 Ω`. -/
theorem isStabilityEigenfunction_squaredEigenfunction {c : ℝ} {U : ℝ → ℝ} {lam Ω : ℂ}
    {p q : ℝ → ℂ} (hsep : IsSeparatedLaxEigenfunction c U lam Ω p q) (hU : ContDiff ℝ 2 U) :
    IsStabilityEigenfunction c U (2 * Ω) (squaredEigenfunction p q) := by
  obtain ⟨hp3, hq3⟩ := hsep.1.contDiff_three hU
  obtain ⟨hU1, hU2⟩ := contDiff_two_hasDerivAt hU
  have hp2_c3 : ContDiff ℝ 3 (fun y : ℝ ↦ p y ^ 2) := hp3.pow 2
  have hq2_c3 : ContDiff ℝ 3 (fun y : ℝ ↦ q y ^ 2) := hq3.pow 2
  refine ⟨by rw [squaredEigenfunction_def]; exact hp2_c3.sub hq2_c3, fun x ↦ ?_⟩
  have hdu : deriv (squaredEigenfunction p q) x =
      deriv (fun y : ℝ ↦ p y ^ 2) x - deriv (fun y : ℝ ↦ q y ^ 2) x := by
    rw [squaredEigenfunction_def]
    exact deriv_fun_sub (hp2_c3.differentiable (by norm_num) x)
      (hq2_c3.differentiable (by norm_num) x)
  have hd3u : iteratedDeriv 3 (squaredEigenfunction p q) x =
      iteratedDeriv 3 (fun y : ℝ ↦ p y ^ 2) x - iteratedDeriv 3 (fun y : ℝ ↦ q y ^ 2) x :=
    iteratedDeriv_sub hp2_c3.contDiffAt hq2_c3.contDiffAt
  rw [hd3u, hdu, squaredEigenfunction_apply]
  linear_combination iteratedDeriv_three_sq_p_lhs_eq hsep hU1 hU2 x -
    iteratedDeriv_three_sq_q_lhs_eq hsep hU1 hU2 x

/-- Nontriviality of the squared eigenfunction for non-constant potentials: if `U` is not
constant and `(p, q)` is a nontrivial solution of `Ψ' = L(U, λ) Ψ`, then `p^2 - q^2 ≠ 0`. -/
theorem squaredEigenfunction_ne_zero_of_nonconst {U : ℝ → ℝ} {lam : ℂ} {p q : ℝ → ℂ}
    (hnc : ∃ x₁ x₂ : ℝ, U x₁ ≠ U x₂) (hpq : IsLaxODESolution U lam p q)
    (hne : ∃ x₀ : ℝ, p x₀ ≠ 0 ∨ q x₀ ≠ 0) :
    ∃ x : ℝ, squaredEigenfunction p q x ≠ 0 := by
  by_contra hzero; push Not at hzero
  set r : ℝ → ℂ := fun x ↦ p x - q x
  set s : ℝ → ℂ := fun x ↦ p x + q x
  have hrs : ∀ x : ℝ, r x * s x = 0 := fun x ↦ by
    have hx : p x ^ 2 - q x ^ 2 = 0 := by simpa [squaredEigenfunction_apply] using hzero x
    linear_combination hx
  have hdr : ∀ x : ℝ, HasDerivAt r ((lam + (U x : ℂ)) * s x) x := fun x ↦ by
    convert (hpq x).1.sub (hpq x).2 using 1; simp [s]; ring
  have hds : ∀ x : ℝ, HasDerivAt s ((lam - (U x : ℂ)) * r x) x := fun x ↦ by
    convert (hpq x).1.add (hpq x).2 using 1; simp [r]; ring
  have hr_cont : Continuous r := continuous_iff_continuousAt.mpr fun x ↦ (hdr x).continuousAt
  obtain ⟨x₁, x₂, hx12⟩ := hnc
  by_cases hr_nz : ∃ y₀ : ℝ, r y₀ ≠ 0
  · obtain ⟨y₀, hy₀⟩ := hr_nz
    set T : Set ℝ := {x : ℝ | r x = r y₀}
    have hT_open : IsOpen T := by
      rw [Metric.isOpen_iff]; intro x hx
      have hopen_nz : IsOpen {z : ℝ | r z ≠ 0} := isOpen_ne_fun hr_cont continuous_const
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen_nz x (show r x ≠ 0 by rwa [hx])
      refine ⟨δ, hδ, fun y hy ↦ (Metric.isOpen_ball.is_const_of_deriv_eq_zero
        (convex_ball x δ).isPreconnected
        (fun z _ ↦ (hdr z).differentiableAt.differentiableWithinAt) (fun z hz ↦ by
          have hsz : s z = 0 := (mul_eq_zero.mp (hrs z)).resolve_left (hball hz)
          simpa [hsz] using (hdr z).deriv) hy (Metric.mem_ball_self hδ)).trans hx⟩
    have hT_univ : T = Set.univ := (isClopen_iff.mp ⟨isClosed_eq hr_cont continuous_const,
      hT_open⟩).resolve_left (Set.nonempty_iff_ne_empty.mp ⟨y₀, rfl⟩)
    have hr_const : ∀ x : ℝ, r x = r y₀ := fun x ↦ by have : x ∈ T := by rw [hT_univ]; trivial
                                                      exact this
    have hs_zero : s = fun _ ↦ (0 : ℂ) := funext fun x ↦
      (mul_eq_zero.mp (hrs x)).resolve_left (by rw [hr_const x]; exact hy₀)
    have hU_eq : ∀ x : ℝ, (U x : ℂ) = lam := fun x ↦ by
      have huniq : (lam - (U x : ℂ)) * r y₀ = 0 := by
        rw [← hr_const x]; exact (hds x).unique (by rw [hs_zero]; exact hasDerivAt_const x 0)
      exact (sub_eq_zero.mp ((mul_eq_zero.mp huniq).resolve_right hy₀)).symm
    exact hx12 (Complex.ofReal_injective ((hU_eq x₁).trans (hU_eq x₂).symm))
  · push Not at hr_nz
    obtain ⟨x₀, hx₀⟩ := hne
    have hsx₀ : s x₀ ≠ 0 := by
      have hpq0 : p x₀ = q x₀ := sub_eq_zero.mp (hr_nz x₀)
      rw [show s x₀ = 2 * p x₀ by dsimp [s]; rw [hpq0]; ring]
      exact mul_ne_zero two_ne_zero (hx₀.elim id fun hq0 ↦ by rwa [hpq0])
    have hs_const : ∀ x : ℝ, s x = s x₀ := fun x ↦ is_const_of_deriv_eq_zero
      (fun y ↦ (hds y).differentiableAt) (fun y ↦ by simpa [hr_nz y] using (hds y).deriv) x x₀
    have hr_zero : r = fun _ ↦ (0 : ℂ) := funext hr_nz
    have hU_eq : ∀ x : ℝ, (U x : ℂ) = -lam := fun x ↦ by
      have huniq : (lam + (U x : ℂ)) * s x₀ = 0 := by
        rw [← hs_const x]; exact (hdr x).unique (by rw [hr_zero]; exact hasDerivAt_const x 0)
      exact eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp huniq).resolve_right hsx₀)
    exact hx12 (Complex.ofReal_injective ((hU_eq x₁).trans (hU_eq x₂).symm))

/-- For a non-constant `C^2` profile `U`, any nontrivial bounded separated Lax eigenfunction with
temporal eigenvalue `Ω` yields `2 Ω ∈ stabilitySpectrum c U`. -/
theorem two_mul_omega_mem_stabilitySpectrum {c : ℝ} {U : ℝ → ℝ} {lam Ω : ℂ} {p q : ℝ → ℂ}
    (hU : ContDiff ℝ 2 U) (hnc : ∃ x₁ x₂ : ℝ, U x₁ ≠ U x₂)
    (hsep : IsSeparatedLaxEigenfunction c U lam Ω p q)
    (hne : ∃ x₀ : ℝ, p x₀ ≠ 0 ∨ q x₀ ≠ 0) (hp : IsBoundedScalar p) (hq : IsBoundedScalar q) :
    2 * Ω ∈ stabilitySpectrum c U := by
  rw [mem_stabilitySpectrum_iff_bounded]
  exact ⟨squaredEigenfunction p q, squaredEigenfunction_ne_zero_of_nonconst hnc hsep.1 hne,
    hp.squaredEigenfunction hq, isStabilityEigenfunction_squaredEigenfunction hsep hU⟩

/-- For any nontrivial separated Lax eigenfunction on a profile satisfying the integrated ODEs at
`x₀`, the stability eigenvalue `Λ = 2 Ω` satisfies `(2 Ω)^2 = 4 P(λ)`. -/
theorem two_mul_omega_sq_eq_four_mul_charPolyP {c d b : ℝ} {U : ℝ → ℝ} {lam Ω : ℂ}
    {p q : ℝ → ℂ} {x₀ : ℝ} (hsep : IsSeparatedLaxEigenfunction c U lam Ω p q)
    (h4 : iteratedDeriv 2 U x₀ + 2 * U x₀ ^ 3 - c * U x₀ = b)
    (h5 : deriv U x₀ ^ 2 + U x₀ ^ 4 - c * U x₀ ^ 2 - 2 * b * U x₀ = d)
    (hne : p x₀ ≠ 0 ∨ q x₀ ≠ 0) :
    (2 * Ω) ^ 2 = 4 * charPolyP (c : ℂ) (d : ℂ) (b : ℂ) lam := by
  have h4c : ((iteratedDeriv 2 U x₀ : ℝ) : ℂ) + 2 * (U x₀ : ℂ) ^ 3 - (c : ℂ) * (U x₀ : ℂ) =
      (b : ℂ) := by exact_mod_cast h4
  have h5c : ((deriv U x₀ : ℝ) : ℂ) ^ 2 + (U x₀ : ℂ) ^ 4 - (c : ℂ) * (U x₀ : ℂ) ^ 2 -
      2 * (b : ℂ) * (U x₀ : ℂ) = (d : ℂ) := by exact_mod_cast h5
  have hΨ : (![p x₀, q x₀] : Fin 2 → ℂ) ≠ 0 := fun h0 ↦
    hne.elim (fun hp ↦ hp (congr_fun h0 0)) (fun hq ↦ hq (congr_fun h0 1))
  linear_combination 4 * omega_sq_eq_charPolyP_of_mulVec_eq h4c h5c hΨ (hsep.2 x₀)

/-! ### 5. Symmetries of the Lax Spectrum and Even-Profile Involution -/

/-- Reflection symmetry of the spatial Lax ODE: `(p, q)` for `λ` maps to `(q, -p)` for `-λ`. -/
theorem IsLaxODESolution.neg {U : ℝ → ℝ} {lam : ℂ} {p q : ℝ → ℂ}
    (hpq : IsLaxODESolution U lam p q) : IsLaxODESolution U (-lam) q (fun x ↦ -p x) := fun x ↦
  ⟨by convert (hpq x).2 using 1; ring, by convert (hpq x).1.neg using 1; ring⟩

/-- Complex-conjugation symmetry of the spatial Lax ODE for a real wave profile `U`. -/
theorem IsLaxODESolution.conj {U : ℝ → ℝ} {lam : ℂ} {p q : ℝ → ℂ}
    (hpq : IsLaxODESolution U lam p q) :
    IsLaxODESolution U (starRingEnd ℂ lam)
      (fun x ↦ starRingEnd ℂ (p x)) (fun x ↦ starRingEnd ℂ (q x)) := fun x ↦
  ⟨by simpa [RCLike.star_def] using (hpq x).1.star,
   by simpa [RCLike.star_def] using (hpq x).2.star⟩

/-- If `λ ∈ laxSpectrum U`, then `-λ ∈ laxSpectrum U`. -/
theorem neg_mem_laxSpectrum {U : ℝ → ℝ} {lam : ℂ} (hlam : lam ∈ laxSpectrum U) :
    -lam ∈ laxSpectrum U := by
  rw [mem_laxSpectrum_iff_bounded] at hlam ⊢
  rcases hlam with ⟨p, q, ⟨x₀, hx₀⟩, hp, hq, hpq⟩
  exact ⟨q, fun x ↦ -p x, ⟨x₀, hx₀.elim (fun h ↦ Or.inr (neg_ne_zero.mpr h)) Or.inl⟩,
    hq, hp.neg, hpq.neg⟩

/-- Reflection symmetry of the Lax spectrum about `λ = 0`. -/
theorem neg_mem_laxSpectrum_iff (U : ℝ → ℝ) (lam : ℂ) :
    -lam ∈ laxSpectrum U ↔ lam ∈ laxSpectrum U :=
  ⟨fun h ↦ by simpa using neg_mem_laxSpectrum h, neg_mem_laxSpectrum⟩

/-- If `λ ∈ laxSpectrum U`, then `\bar{λ} ∈ laxSpectrum U`. -/
theorem conj_mem_laxSpectrum {U : ℝ → ℝ} {lam : ℂ} (hlam : lam ∈ laxSpectrum U) :
    starRingEnd ℂ lam ∈ laxSpectrum U := by
  rw [mem_laxSpectrum_iff_bounded] at hlam ⊢
  rcases hlam with ⟨p, q, ⟨x₀, hx₀⟩, hp, hq, hpq⟩
  exact ⟨fun x ↦ starRingEnd ℂ (p x), fun x ↦ starRingEnd ℂ (q x),
    ⟨x₀, hx₀.elim (fun h ↦ Or.inl ((map_ne_zero (starRingEnd ℂ)).mpr h))
      (fun h ↦ Or.inr ((map_ne_zero (starRingEnd ℂ)).mpr h))⟩, hp.conj, hq.conj, hpq.conj⟩

/-- Complex-conjugation symmetry of the Lax spectrum about the real axis. -/
theorem conj_mem_laxSpectrum_iff (U : ℝ → ℝ) (lam : ℂ) :
    starRingEnd ℂ lam ∈ laxSpectrum U ↔ lam ∈ laxSpectrum U :=
  ⟨fun h ↦ by simpa using conj_mem_laxSpectrum h, conj_mem_laxSpectrum⟩

/-- Even-profile involution on the spatial Lax ODE: if `U(-x) = U(x)` and `(p, q)` solves
`Ψ' = L(U, λ) Ψ`, then `(x ↦ q (-x), x ↦ p (-x))` also solves `Ψ' = L(U, λ) Ψ`. -/
theorem IsLaxODESolution.even_flip {U : ℝ → ℝ} {lam : ℂ} {p q : ℝ → ℂ}
    (hU_even : ∀ x : ℝ, U (-x) = U x) (hpq : IsLaxODESolution U lam p q) :
    IsLaxODESolution U lam (fun x ↦ q (-x)) (fun x ↦ p (-x)) := fun x ↦ by
  have hneg : HasDerivAt (fun y : ℝ ↦ -y) (-1 : ℝ) x := hasDerivAt_neg x
  refine ⟨?_, ?_⟩
  · rw [show lam * q (-x) + (U x : ℂ) * p (-x) =
      (-1 : ℝ) • (-(U (-x) : ℂ) * p (-x) - lam * q (-x)) by
        rw [Complex.real_smul, hU_even x]; push_cast; ring]
    exact HasDerivAt.scomp x (hpq (-x)).2 hneg
  · rw [show -(U x : ℂ) * q (-x) - lam * p (-x) =
      (-1 : ℝ) • (lam * p (-x) + (U (-x) : ℂ) * q (-x)) by
        rw [Complex.real_smul, hU_even x]; push_cast; ring]
    exact HasDerivAt.scomp x (hpq (-x)).1 hneg

/-- Even-profile involution on the separated traveling-wave Lax system: if `U(-x) = U(x)` and
`(p, q)` is a separated eigenfunction with eigenvalue `Ω`, then `(x ↦ q (-x), x ↦ p (-x))` is a
separated eigenfunction with eigenvalue `-Ω`. -/
theorem IsSeparatedLaxEigenfunction.even_flip {c : ℝ} {U : ℝ → ℝ} {lam Ω : ℂ} {p q : ℝ → ℂ}
    (hU_even : ∀ x : ℝ, U (-x) = U x) (hsep : IsSeparatedLaxEigenfunction c U lam Ω p q) :
    IsSeparatedLaxEigenfunction c U lam (-Ω) (fun x ↦ q (-x)) (fun x ↦ p (-x)) := by
  have hfun : (fun y ↦ U (-y)) = U := funext hU_even
  have hd1 : ∀ x : ℝ, deriv U (-x) = -deriv U x := fun x ↦ by
    have h1 : deriv U x = -deriv U (-x) := by simpa [hfun] using deriv_comp_neg (f := U) (x := x)
    linarith
  have hd2 : ∀ x : ℝ, iteratedDeriv 2 U (-x) = iteratedDeriv 2 U x := fun x ↦
    (by simpa [hfun] using iteratedDeriv_comp_neg 2 U x : iteratedDeriv 2 U x = _).symm
  refine ⟨hsep.1.even_flip hU_even, fun x ↦ ?_⟩
  have h0 := congr_fun (hsep.2 (-x)) 0
  have h1 := congr_fun (hsep.2 (-x)) 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, travelingLaxA_apply_zero_zero,
    travelingLaxA_apply_zero_one, travelingLaxA_apply_one_zero, travelingLaxA_apply_one_one,
    Pi.smul_apply, smul_eq_mul, hU_even x, hd1 x, hd2 x, Complex.ofReal_neg] at h0 h1
  ext i; match i with
  | 0 =>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, travelingLaxA_apply_zero_zero,
      travelingLaxA_apply_zero_one, Pi.smul_apply, smul_eq_mul]; linear_combination -h1
  | 1 =>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, travelingLaxA_apply_one_zero,
      travelingLaxA_apply_one_one, Pi.smul_apply, smul_eq_mul]; linear_combination -h0

end Papers.arxiv_2501_15621
