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

public import Mathlib.Data.Matrix.Basis
public import Papers.arxiv_2508_09413.LinearSystem
public import Papers.arxiv_2508_09413.TrigInterpolation

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Continuous-Kernel Fredholm Integral Discretization and Linear System Specialization

This module formalizes under standard Lean axioms the discretization of the Fredholm integral
component with a continuous kernel interpolated by a two-dimensional sine trigonometric polynomial,
its exact closed-form mode integration weights `(w_{-1}, w_0, W)`, its linear grid-value
representation `G = C_0 v_0 + C_M v_M + C_{rest} V`, the concrete counterexample for the
Kronecker-delta typo in the source preprint's weight matrix formula, the continuous-kernel
specialization of Algorithm `Alg:FIDE`, and a nonsingular Section-4-aligned witness.

## Main declarations

* `Papers.arxiv_2508_09413.sineKernel2D`,
  `Papers.arxiv_2508_09413.sineKernel2D_eq_sinePoly2D`,
  `Papers.arxiv_2508_09413.continuous_sineKernel2D_right`,
  `Papers.arxiv_2508_09413.intervalIntegrable_sineKernel2D_mul`,
  `Papers.arxiv_2508_09413.nonperiodicSineInterp2D_eq_sineKernel2D_of_origin_zero`,
  `Papers.arxiv_2508_09413.exists_sineKernel2D_eq_nonperiodicSineInterp2D_of_origin_zero`,
  `Papers.arxiv_2508_09413.sineKernel2D_stage2SineCoeff2D_collocNode`: two-dimensional
  sine-polynomial kernel `K(x, t)`, bridge from Section 2.2 `nonperiodicSineInterp2D` under `δ = s`
  (`cutoffOrigin s s = 0`, `cutoffHalfPeriod s e s = e + s`), continuity, and interval
  integrability.
* `Papers.arxiv_2508_09413.contWeightNeg1`, `Papers.arxiv_2508_09413.contWeightZero`,
  `Papers.arxiv_2508_09413.contWeightMat`,
  `Papers.arxiv_2508_09413.contIntegral_sin_eq_contWeightNeg1`,
  `Papers.arxiv_2508_09413.contIntegral_mul_sin_eq_contWeightZero`,
  `Papers.arxiv_2508_09413.contIntegral_sin_mul_sin_div_sq_eq_contWeightMat`: closed-form
  trigonometric weights and exact interval integrals on `[x_m, x_{m+n}]`.
* `Papers.arxiv_2508_09413.kernelEtaMat`, `Papers.arxiv_2508_09413.kernelEtaHatMat`,
  `Papers.arxiv_2508_09413.contIntegralVec`,
  `Papers.arxiv_2508_09413.contIntegralVec_eq_mode_form`: kernel matrices `η`, `η̂` and the
  mode-space representation of the discretized Fredholm integral vector `G`.
* `Papers.arxiv_2508_09413.contHMatrix`, `Papers.arxiv_2508_09413.contCM`,
  `Papers.arxiv_2508_09413.contC0`, `Papers.arxiv_2508_09413.contCrest`,
  `Papers.arxiv_2508_09413.contIntegralVec_eq_linear`: grid-value linearization
  `G = v_0 C_0 + v_M C_M + C_{rest} V`.
* `Papers.arxiv_2508_09413.contWeightMatLiteral`,
  `Papers.arxiv_2508_09413.counterexample_contWeightMatLiteral`: literal source weight formula
  with `δ_{n ≠ l}` and concrete counterexample on `[s, e] = [1, 3], b = 4, M = 8`.
* `Papers.arxiv_2508_09413.contFideMatrix`,
  `Papers.arxiv_2508_09413.contFideSystem_iff_colloc_and_bc`,
  `Papers.arxiv_2508_09413.contFideSystem_iff_recovered_ansatz`,
  `Papers.arxiv_2508_09413.contFideSystem_existsUnique_of_isUnit_det`,
  `Papers.arxiv_2508_09413.contFideSystem_nonsingular_witness`: continuous-kernel specialization
  of Algorithm `Alg:FIDE` and concrete nonsingular Dirichlet-problem witness on `M = 4, b = 4`.

## Source correspondence

* `IDE_Fredholm.tex` (`arXiv:2508.09413v1`):
  * Section 2.2 & Section 3 (lines 125–155, 244):
    `nonperiodicSineInterp2D_eq_sineKernel2D_of_origin_zero`,
    `exists_sineKernel2D_eq_nonperiodicSineInterp2D_of_origin_zero`,
    `sineKernel2D_stage2SineCoeff2D_collocNode`.
  * Subsection 3.1, Equations (21)–(23) (lines 344–392): `sineKernel2D`, `contWeightNeg1`,
    `contWeightZero`, `contWeightMat`, `kernelEtaMat`, `kernelEtaHatMat`, `contIntegralVec`,
    `contIntegralVec_eq_mode_form`, `contHMatrix`, `contCM`, `contC0`, `contCrest`,
    `contIntegralVec_eq_linear`.
  * Subsection 3.3, Algorithm `Alg:FIDE` (lines 442–483): `contFideMatrix`,
    `contFideSystem_iff_colloc_and_bc`, `contFideSystem_iff_recovered_ansatz`,
    `contFideSystem_existsUnique_of_isUnit_det`, `contFideSystem_nonsingular_witness`.

## Source notes

* Line 360 of `arXiv:2508.09413v1` writes the off-diagonal weight guard as `δ_{n ≠ l}` instead of
  `δ_{j ≠ l}`, which drops the `(j - l)`-difference sine term whenever `l = n` and `j ≠ l`; see
  `contWeightMatLiteral` and `counterexample_contWeightMatLiteral`.
* Intermediate display typos in `IDE_Fredholm.tex`: line 351 writes the integrand's affine term
  as `a_1 + a_0` for `a_{-1} + a_0 t` (immediately corrected in line 352 to
  `w^j_{-1} a_{-1} + w^j_0 a_0`), and line 388 places a stray dot on `\dot W` in
  `H = \eta \cdot \dot W \cdot \mathrm{diag}(K^2) \cdot S` for the weight matrix `W`.
-/

public section

namespace Papers.arxiv_2508_09413

/-! ### 1. Two-Dimensional Sine-Polynomial Kernel -/

/-- Two-dimensional sine-polynomial kernel
`K(x, t) = ∑_{i, j} c_{i, j} sin((i + 1) π x / b) sin((j + 1) π t / b)`, specialized from
`sinePoly2D b b M M c`. -/
public noncomputable abbrev sineKernel2D (b : ℝ) (M : ℕ)
    (c : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) : ℝ → ℝ → ℝ :=
  sinePoly2D b b M M c

/-- Definitional unfolding of `sineKernel2D`. -/
theorem sineKernel2D_def (b : ℝ) (M : ℕ)
    (c : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) :
    sineKernel2D b M c = fun x t ↦
      ∑ i : Fin (M - 1), ∑ j : Fin (M - 1),
        c i j * Real.sin (((i.1 + 1 : ℕ) : ℝ) * Real.pi * x / b) *
          Real.sin (((j.1 + 1 : ℕ) : ℝ) * Real.pi * t / b) :=
  sinePoly2D_def b b M M c

/-- Pointwise evaluation formula for `sineKernel2D`. -/
@[grind =]
theorem sineKernel2D_apply (b : ℝ) (M : ℕ)
    (c : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) (x t : ℝ) :
    sineKernel2D b M c x t =
      ∑ i : Fin (M - 1), ∑ j : Fin (M - 1),
        c i j * Real.sin (((i.1 + 1 : ℕ) : ℝ) * Real.pi * x / b) *
          Real.sin (((j.1 + 1 : ℕ) : ℝ) * Real.pi * t / b) :=
  sinePoly2D_apply b b M M c x t

/-- Identification of `sineKernel2D b M c` with the square-grid 2D sine polynomial
`sinePoly2D b b M M c`. -/
theorem sineKernel2D_eq_sinePoly2D (b : ℝ) (M : ℕ)
    (c : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) (x t : ℝ) :
    sineKernel2D b M c x t = sinePoly2D b b M M c x t := by
  rfl

/-- For fixed `x`, `t ↦ sineKernel2D b M c x t` is continuous on `ℝ`. -/
theorem continuous_sineKernel2D_right (b : ℝ) (M : ℕ)
    (c : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) (x : ℝ) :
    Continuous (fun t ↦ sineKernel2D b M c x t) := by
  rw [sineKernel2D_def]
  exact continuous_finsetSum _ fun _ _ ↦ continuous_finsetSum _ fun _ _ ↦
    continuous_const.mul
      (Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const b))

/-- For any function `v` continuous on `Set.uIcc s e`, the product
`t ↦ sineKernel2D b M c x t * v t` is interval-integrable on `s..e`. -/
theorem intervalIntegrable_sineKernel2D_mul (b : ℝ) (M : ℕ)
    (c : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) (x s e : ℝ) {v : ℝ → ℝ}
    (hv : ContinuousOn v (Set.uIcc s e)) :
    IntervalIntegrable (fun t ↦ sineKernel2D b M c x t * v t) MeasureTheory.volume s e :=
  ((continuous_sineKernel2D_right b M c x).continuousOn.mul hv).intervalIntegrable

/-- Direct bridge connecting Section 2.2's `nonperiodicSineInterp2D` under the parallel-shift
convention `δ = s` (`cutoffOrigin s s = 0` and `cutoffHalfPeriod s e s = e + s`) to
`sineKernel2D`: `nonperiodicSineInterp2D s e s s e s M M h₁ h₂ k` equals
`sineKernel2D (e + s) M c` with explicit two-stage sine coefficient matrix `c`. -/
theorem nonperiodicSineInterp2D_eq_sineKernel2D_of_origin_zero (s e : ℝ) (M : ℕ)
    (h₁ h₂ : ℝ → ℝ) (k : ℝ → ℝ → ℝ) :
    let b := e + s
    let Fext := oddPeriodicExtend2D b b (fun u v ↦ h₁ u * h₂ v * k u v)
    let c := stage2SineCoeff2D M M
      (fun m n ↦ Fext (periodicGrid b (2 * M) m) (periodicGrid b (2 * M) n))
    nonperiodicSineInterp2D s e s s e s M M h₁ h₂ k = sineKernel2D b M c := by
  ext x y
  simp only [nonperiodicSineInterp2D_def, cutoffOrigin_apply, sub_self,
    cutoffHalfPeriod_apply, sub_zero, add_zero]

/-- Existential form of `nonperiodicSineInterp2D_eq_sineKernel2D_of_origin_zero`: under `δ = s`
(`cutoffOrigin s s = 0` and `cutoffHalfPeriod s e s = e + s`), `nonperiodicSineInterp2D`
reduces to `sineKernel2D (e + s) M c` for some coefficient matrix `c`. -/
theorem exists_sineKernel2D_eq_nonperiodicSineInterp2D_of_origin_zero (s e : ℝ) (M : ℕ)
    (h₁ h₂ : ℝ → ℝ) (k : ℝ → ℝ → ℝ) :
    ∃ c : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ,
      nonperiodicSineInterp2D s e s s e s M M h₁ h₂ k = sineKernel2D (e + s) M c :=
  ⟨_, nonperiodicSineInterp2D_eq_sineKernel2D_of_origin_zero s e M h₁ h₂ k⟩

/-- Nodal interpolation corollary of `nonperiodicSineInterp2D_eq_sineKernel2D_of_origin_zero`:
when `0 < s < e` (`δ = s`, `b = e + s`) and cut-off functions `h₁, h₂` vanish at `{0, e + s}` and
equal `1` on `[s, e]`, the explicit `sineKernel2D (e + s) M c` interpolant agrees with `k` at
every collocation node pair `(collocNode (e + s) M m, collocNode (e + s) M n)` in `[s, e]²`. -/
theorem sineKernel2D_stage2SineCoeff2D_collocNode {s e : ℝ} (hs : 0 < s) (hse : s < e)
    {M : ℕ} (hM : 1 ≤ M) {h₁ h₂ : ℝ → ℝ}
    (hh₁_left : h₁ 0 = 0) (hh₁_right : h₁ (e + s) = 0)
    (hh₁_one : ∀ x ∈ Set.Icc s e, h₁ x = 1)
    (hh₂_left : h₂ 0 = 0) (hh₂_right : h₂ (e + s) = 0)
    (hh₂_one : ∀ y ∈ Set.Icc s e, h₂ y = 1)
    (k : ℝ → ℝ → ℝ) {m n : ℕ} (hm : m ≤ M) (hn : n ≤ M)
    (hxm : collocNode (e + s) M m ∈ Set.Icc s e)
    (hyn : collocNode (e + s) M n ∈ Set.Icc s e) :
    let b := e + s
    let Fext := oddPeriodicExtend2D b b (fun u v ↦ h₁ u * h₂ v * k u v)
    let c := stage2SineCoeff2D M M
      (fun r q ↦ Fext (periodicGrid b (2 * M) r) (periodicGrid b (2 * M) q))
    sineKernel2D b M c (collocNode b M m) (collocNode b M n) =
      k (collocNode b M m) (collocNode b M n) := by
  intro b Fext c
  have hbridge := congr_fun (congr_fun
    (nonperiodicSineInterp2D_eq_sineKernel2D_of_origin_zero s e M h₁ h₂ k)
    (collocNode b M m)) (collocNode b M n)
  rw [← hbridge]
  have ho : cutoffOrigin s s = 0 := by rw [cutoffOrigin_apply, sub_self]
  have hb : cutoffHalfPeriod s e s = b := by rw [cutoffHalfPeriod_apply, ho, sub_zero]
  have hxm' : cutoffOrigin s s + (m : ℝ) * (cutoffHalfPeriod s e s / (M : ℝ)) ∈
      Set.Icc s e := by
    rwa [ho, hb, zero_add, ← collocNode_apply]
  have hyn' : cutoffOrigin s s + (n : ℝ) * (cutoffHalfPeriod s e s / (M : ℝ)) ∈
      Set.Icc s e := by
    rwa [ho, hb, zero_add, ← collocNode_apply]
  have hinterp := nonperiodicSineInterp2D_eq_at_half_grid hse hs hse hs hM hM
    (by simpa only [sub_self] using hh₁_left) hh₁_right hh₁_one
    (by simpa only [sub_self] using hh₂_left) hh₂_right hh₂_one
    k hm hn hxm' hyn'
  simpa only [ho, hb, zero_add, ← collocNode_apply] using hinterp

/-! ### 2. Exact Closed-Form Trigonometric Weights and Interval Integrals -/

private lemma mul_pi_collocNode_div_ck {b : ℝ} (hb : b ≠ 0) {M : ℕ} (hM : 1 ≤ M)
    (a : ℝ) (k : ℕ) :
    a * Real.pi * collocNode b M k / b = 2 * Real.pi * a * (k : ℝ) / (2 * (M : ℝ)) := by
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  rw [collocNode_apply]; field_simp

private lemma integral_sin_mul_pi_div {b : ℝ} (hb : b ≠ 0) {a : ℝ} (ha : a ≠ 0) (s e : ℝ) :
    ∫ t in s..e, Real.sin (a * Real.pi * t / b) =
      (b / (Real.pi * a)) * (Real.cos (a * Real.pi * s / b) - Real.cos (a * Real.pi * e / b)) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  let F : ℝ → ℝ := fun t ↦ -(b / (Real.pi * a)) * Real.cos (a * Real.pi * t / b)
  have hderiv : ∀ t ∈ Set.uIcc s e, HasDerivAt F (Real.sin (a * Real.pi * t / b)) t := by
    intro t _
    have hin : HasDerivAt (fun u : ℝ ↦ a * Real.pi * u / b) (a * Real.pi / b) t := by
      simpa [mul_one] using ((hasDerivAt_id t).const_mul (a * Real.pi)).div_const b
    refine (hin.cos.const_mul (-(b / (Real.pi * a)))).congr_deriv ?_
    field_simp
  have hint : IntervalIntegrable (fun t ↦ Real.sin (a * Real.pi * t / b))
      MeasureTheory.volume s e :=
    (Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const b)).intervalIntegrable
      s e
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]; ring

private lemma integral_cos_mul_pi_div {b : ℝ} (hb : b ≠ 0) {a : ℝ} (ha : a ≠ 0) (s e : ℝ) :
    ∫ t in s..e, Real.cos (a * Real.pi * t / b) =
      (b / (Real.pi * a)) * (Real.sin (a * Real.pi * e / b) - Real.sin (a * Real.pi * s / b)) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  let F : ℝ → ℝ := fun t ↦ (b / (Real.pi * a)) * Real.sin (a * Real.pi * t / b)
  have hderiv : ∀ t ∈ Set.uIcc s e, HasDerivAt F (Real.cos (a * Real.pi * t / b)) t := by
    intro t _
    have hin : HasDerivAt (fun u : ℝ ↦ a * Real.pi * u / b) (a * Real.pi / b) t := by
      simpa [mul_one] using ((hasDerivAt_id t).const_mul (a * Real.pi)).div_const b
    refine (hin.sin.const_mul (b / (Real.pi * a))).congr_deriv ?_
    field_simp
  have hint : IntervalIntegrable (fun t ↦ Real.cos (a * Real.pi * t / b))
      MeasureTheory.volume s e :=
    (Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const b)).intervalIntegrable
      s e
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]; ring

private lemma integral_id_mul_sin_mul_pi_div {b : ℝ} (hb : b ≠ 0) {a : ℝ} (ha : a ≠ 0) (s e : ℝ) :
    ∫ t in s..e, t * Real.sin (a * Real.pi * t / b) =
      (b / (Real.pi * a)) *
        (s * Real.cos (a * Real.pi * s / b) - e * Real.cos (a * Real.pi * e / b) +
          (b / (Real.pi * a)) *
            (Real.sin (a * Real.pi * e / b) - Real.sin (a * Real.pi * s / b))) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  let c : ℝ := b / (Real.pi * a)
  let F : ℝ → ℝ := fun t ↦
    -(c * t * Real.cos (a * Real.pi * t / b)) + c ^ 2 * Real.sin (a * Real.pi * t / b)
  have hderiv : ∀ t ∈ Set.uIcc s e, HasDerivAt F (t * Real.sin (a * Real.pi * t / b)) t := by
    intro t _
    have hin : HasDerivAt (fun u : ℝ ↦ a * Real.pi * u / b) (a * Real.pi / b) t := by
      simpa [mul_one] using ((hasDerivAt_id t).const_mul (a * Real.pi)).div_const b
    have h1 : HasDerivAt (fun u : ℝ ↦ c * u) c t := by
      simpa [mul_one] using (hasDerivAt_id t).const_mul c
    have hprod := (h1.mul hin.cos).neg
    have hsin := hin.sin.const_mul (c ^ 2)
    refine (hprod.add hsin).congr_deriv ?_
    dsimp only [c]; field_simp; ring
  have hint : IntervalIntegrable (fun t ↦ t * Real.sin (a * Real.pi * t / b))
      MeasureTheory.volume s e :=
    (continuous_id.mul
      (Real.continuous_sin.comp
        ((continuous_const.mul continuous_id).div_const b))).intervalIntegrable s e
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F, c]; ring

/-- Closed-form constant-mode weight vector `w_{-1}` with `j`-th entry
`cos(2 π (j + 1) m / (2 M)) - cos(2 π (j + 1) (m + n) / (2 M))`. -/
noncomputable def contWeightNeg1 (M m n : ℕ) : Fin (M - 1) → ℝ :=
  fun j ↦
    Real.cos (2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) * (m : ℝ) / (2 * (M : ℝ))) -
      Real.cos (2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) * ((m + n : ℕ) : ℝ) / (2 * (M : ℝ)))

/-- Definitional unfolding of `contWeightNeg1`. -/
theorem contWeightNeg1_def (M m n : ℕ) :
    contWeightNeg1 M m n = fun j ↦
      Real.cos (2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) * (m : ℝ) / (2 * (M : ℝ))) -
        Real.cos (2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) * ((m + n : ℕ) : ℝ) / (2 * (M : ℝ))) := by rfl

/-- Component formula for `contWeightNeg1`. -/
@[simp, grind =]
theorem contWeightNeg1_apply (M m n : ℕ) (j : Fin (M - 1)) :
    contWeightNeg1 M m n j =
      Real.cos (2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) * (m : ℝ) / (2 * (M : ℝ))) -
        Real.cos (2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) * ((m + n : ℕ) : ℝ) / (2 * (M : ℝ))) := by rfl

/-- Closed-form linear-mode weight vector `w_0` on `[collocNode b M m, collocNode b M (m + n)]`. -/
noncomputable def contWeightZero (b : ℝ) (M m n : ℕ) : Fin (M - 1) → ℝ :=
  fun j ↦
    collocNode b M m * Real.cos (2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) * (m : ℝ) / (2 * (M : ℝ))) -
      collocNode b M (m + n) *
        Real.cos (2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) * ((m + n : ℕ) : ℝ) / (2 * (M : ℝ))) +
      (b / (Real.pi * ((j.1 + 1 : ℕ) : ℝ))) *
        (Real.sin (2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) * ((m + n : ℕ) : ℝ) / (2 * (M : ℝ))) -
          Real.sin (2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) * (m : ℝ) / (2 * (M : ℝ))))

/-- Definitional unfolding of `contWeightZero`. -/
theorem contWeightZero_def (b : ℝ) (M m n : ℕ) :
    contWeightZero b M m n = fun j ↦
      collocNode b M m * Real.cos (2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) * (m : ℝ) / (2 * (M : ℝ))) -
        collocNode b M (m + n) *
          Real.cos (2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) * ((m + n : ℕ) : ℝ) / (2 * (M : ℝ))) +
        (b / (Real.pi * ((j.1 + 1 : ℕ) : ℝ))) *
          (Real.sin (2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) * ((m + n : ℕ) : ℝ) / (2 * (M : ℝ))) -
            Real.sin (2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) * (m : ℝ) / (2 * (M : ℝ)))) := by rfl

/-- Component formula for `contWeightZero`. -/
@[simp, grind =]
theorem contWeightZero_apply (b : ℝ) (M m n : ℕ) (j : Fin (M - 1)) :
    contWeightZero b M m n j =
      collocNode b M m * Real.cos (2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) * (m : ℝ) / (2 * (M : ℝ))) -
        collocNode b M (m + n) *
          Real.cos (2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) * ((m + n : ℕ) : ℝ) / (2 * (M : ℝ))) +
        (b / (Real.pi * ((j.1 + 1 : ℕ) : ℝ))) *
          (Real.sin (2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) * ((m + n : ℕ) : ℝ) / (2 * (M : ℝ))) -
            Real.sin (2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) * (m : ℝ) / (2 * (M : ℝ)))) := by rfl

/-- Closed-form mode-coupling weight matrix `W = (w_{j, l})` with the repaired off-diagonal guard
`j ≠ l` in place of the source preprint's literal `n ≠ l`. -/
noncomputable def contWeightMat (M m n : ℕ) : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ :=
  Matrix.of fun j l ↦
    let jl : ℝ := (j.1 : ℝ) - (l.1 : ℝ)
    let jpl : ℝ := ((j.1 + l.1 + 2 : ℕ) : ℝ)
    let lsq : ℝ := ((l.1 + 1 : ℕ) : ℝ) ^ 2
    (if j ≠ l then
      (Real.sin (2 * Real.pi * jl * ((m + n : ℕ) : ℝ) / (2 * (M : ℝ))) -
        Real.sin (2 * Real.pi * jl * (m : ℝ) / (2 * (M : ℝ)))) / (jl * lsq)
    else
      2 * Real.pi * (n : ℝ) / (lsq * (2 * (M : ℝ)))) -
      (Real.sin (2 * Real.pi * jpl * ((m + n : ℕ) : ℝ) / (2 * (M : ℝ))) -
        Real.sin (2 * Real.pi * jpl * (m : ℝ) / (2 * (M : ℝ)))) / (jpl * lsq)

/-- Definitional unfolding of `contWeightMat`. -/
theorem contWeightMat_def (M m n : ℕ) :
    contWeightMat M m n = Matrix.of fun j l ↦
      let jl : ℝ := (j.1 : ℝ) - (l.1 : ℝ)
      let jpl : ℝ := ((j.1 + l.1 + 2 : ℕ) : ℝ)
      let lsq : ℝ := ((l.1 + 1 : ℕ) : ℝ) ^ 2
      (if j ≠ l then
        (Real.sin (2 * Real.pi * jl * ((m + n : ℕ) : ℝ) / (2 * (M : ℝ))) -
          Real.sin (2 * Real.pi * jl * (m : ℝ) / (2 * (M : ℝ)))) / (jl * lsq)
      else
        2 * Real.pi * (n : ℝ) / (lsq * (2 * (M : ℝ)))) -
        (Real.sin (2 * Real.pi * jpl * ((m + n : ℕ) : ℝ) / (2 * (M : ℝ))) -
          Real.sin (2 * Real.pi * jpl * (m : ℝ) / (2 * (M : ℝ)))) / (jpl * lsq) := by rfl

/-- Entry formula for `contWeightMat`. -/
@[simp, grind =]
theorem contWeightMat_apply (M m n : ℕ) (j l : Fin (M - 1)) :
    contWeightMat M m n j l =
      let jl : ℝ := (j.1 : ℝ) - (l.1 : ℝ)
      let jpl : ℝ := ((j.1 + l.1 + 2 : ℕ) : ℝ)
      let lsq : ℝ := ((l.1 + 1 : ℕ) : ℝ) ^ 2
      (if j ≠ l then
        (Real.sin (2 * Real.pi * jl * ((m + n : ℕ) : ℝ) / (2 * (M : ℝ))) -
          Real.sin (2 * Real.pi * jl * (m : ℝ) / (2 * (M : ℝ)))) / (jl * lsq)
      else
        2 * Real.pi * (n : ℝ) / (lsq * (2 * (M : ℝ)))) -
        (Real.sin (2 * Real.pi * jpl * ((m + n : ℕ) : ℝ) / (2 * (M : ℝ))) -
          Real.sin (2 * Real.pi * jpl * (m : ℝ) / (2 * (M : ℝ)))) / (jpl * lsq) := by rfl

/-- Exact integral of `sin((j + 1) π t / b)` over `[collocNode b M m, collocNode b M (m + n)]`. -/
theorem contIntegral_sin_eq_contWeightNeg1 {b : ℝ} (hb : b ≠ 0) {M : ℕ} (hM : 1 ≤ M)
    (m n : ℕ) (j : Fin (M - 1)) :
    ∫ t in collocNode b M m..collocNode b M (m + n),
      Real.sin (((j.1 + 1 : ℕ) : ℝ) * Real.pi * t / b) =
      (b / (Real.pi * ((j.1 + 1 : ℕ) : ℝ))) * contWeightNeg1 M m n j := by
  have hj : ((j.1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [integral_sin_mul_pi_div hb hj, mul_pi_collocNode_div_ck hb hM,
    mul_pi_collocNode_div_ck hb hM, contWeightNeg1_apply]

/-- Exact integral of `t * sin((j + 1) π t / b)` over
`[collocNode b M m, collocNode b M (m + n)]`. -/
theorem contIntegral_mul_sin_eq_contWeightZero {b : ℝ} (hb : b ≠ 0) {M : ℕ} (hM : 1 ≤ M)
    (m n : ℕ) (j : Fin (M - 1)) :
    ∫ t in collocNode b M m..collocNode b M (m + n),
      t * Real.sin (((j.1 + 1 : ℕ) : ℝ) * Real.pi * t / b) =
      (b / (Real.pi * ((j.1 + 1 : ℕ) : ℝ))) * contWeightZero b M m n j := by
  have hj : ((j.1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [integral_id_mul_sin_mul_pi_div hb hj, mul_pi_collocNode_div_ck hb hM,
    mul_pi_collocNode_div_ck hb hM, contWeightZero_apply]

/-- Exact mode-coupling integral of `sin((j + 1) π t / b) * (sin((l + 1) π t / b) / (l + 1)²)`
over `[collocNode b M m, collocNode b M (m + n)]`. -/
theorem contIntegral_sin_mul_sin_div_sq_eq_contWeightMat {b : ℝ} (hb : b ≠ 0) {M : ℕ} (hM : 1 ≤ M)
    (m n : ℕ) (j l : Fin (M - 1)) :
    ∫ t in collocNode b M m..collocNode b M (m + n),
      Real.sin (((j.1 + 1 : ℕ) : ℝ) * Real.pi * t / b) *
        (Real.sin (((l.1 + 1 : ℕ) : ℝ) * Real.pi * t / b) / ((l.1 + 1 : ℕ) : ℝ) ^ 2) =
      (b / (2 * Real.pi)) * contWeightMat M m n j l := by
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  let jl : ℝ := (j.1 : ℝ) - (l.1 : ℝ)
  let jpl : ℝ := ((j.1 + l.1 + 2 : ℕ) : ℝ)
  let lsq : ℝ := ((l.1 + 1 : ℕ) : ℝ) ^ 2
  have hjpl : jpl ≠ 0 := by dsimp [jpl]; positivity
  have hlsq : lsq ≠ 0 := by dsimp [lsq]; positivity
  have hrew : ∀ t : ℝ,
      Real.sin (((j.1 + 1 : ℕ) : ℝ) * Real.pi * t / b) *
        (Real.sin (((l.1 + 1 : ℕ) : ℝ) * Real.pi * t / b) / lsq) =
      (1 / (2 * lsq)) *
        (Real.cos (jl * Real.pi * t / b) - Real.cos (jpl * Real.pi * t / b)) := by
    intro t
    have hprod := Real.two_mul_sin_mul_sin
      (((j.1 + 1 : ℕ) : ℝ) * Real.pi * t / b) (((l.1 + 1 : ℕ) : ℝ) * Real.pi * t / b)
    have hsub : ((j.1 + 1 : ℕ) : ℝ) * Real.pi * t / b - ((l.1 + 1 : ℕ) : ℝ) * Real.pi * t / b =
        jl * Real.pi * t / b := by
      dsimp only [jl]; push_cast; ring
    have hadd : ((j.1 + 1 : ℕ) : ℝ) * Real.pi * t / b + ((l.1 + 1 : ℕ) : ℝ) * Real.pi * t / b =
        jpl * Real.pi * t / b := by
      dsimp only [jpl]; push_cast; ring
    rw [hsub, hadd] at hprod
    have hsin : Real.sin (((j.1 + 1 : ℕ) : ℝ) * Real.pi * t / b) *
        Real.sin (((l.1 + 1 : ℕ) : ℝ) * Real.pi * t / b) =
        (Real.cos (jl * Real.pi * t / b) - Real.cos (jpl * Real.pi * t / b)) / 2 := by
      linarith
    rw [← mul_div_assoc, hsin]; ring
  simp_rw [show ((l.1 + 1 : ℕ) : ℝ) ^ 2 = lsq from rfl, hrew]
  rw [intervalIntegral.integral_const_mul]
  have hint1 : IntervalIntegrable (fun t ↦ Real.cos (jl * Real.pi * t / b))
      MeasureTheory.volume (collocNode b M m) (collocNode b M (m + n)) :=
    (Real.continuous_cos.comp
      ((continuous_const.mul continuous_id).div_const b)).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun t ↦ Real.cos (jpl * Real.pi * t / b))
      MeasureTheory.volume (collocNode b M m) (collocNode b M (m + n)) :=
    (Real.continuous_cos.comp
      ((continuous_const.mul continuous_id).div_const b)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hint1 hint2,
    integral_cos_mul_pi_div hb hjpl, mul_pi_collocNode_div_ck hb hM,
    mul_pi_collocNode_div_ck hb hM, contWeightMat_apply]
  dsimp only
  by_cases hjl : j ≠ l
  · have hjl_ne : jl ≠ 0 := by
      dsimp only [jl]
      intro h
      apply hjl
      exact Fin.ext (by exact_mod_cast sub_eq_zero.mp h)
    rw [ite_eq_left_iff.mpr fun hc ↦ (hc hjl).elim, integral_cos_mul_pi_div hb hjl_ne,
      mul_pi_collocNode_div_ck hb hM, mul_pi_collocNode_div_ck hb hM]
    dsimp only [jl, jpl, lsq] at hjl_ne hjpl hlsq ⊢
    field_simp
  · have heq : j = l := not_not.mp hjl
    have hjl0 : jl = 0 := by dsimp only [jl]; rw [heq, sub_self]
    rw [ite_eq_right_iff.mpr fun hc ↦ (hjl hc).elim]
    have hcos0 : (∫ t in collocNode b M m..collocNode b M (m + n),
        Real.cos (jl * Real.pi * t / b)) = (n : ℝ) * (b / (M : ℝ)) := by
      simp_rw [hjl0, zero_mul, zero_div, Real.cos_zero]
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one,
        collocNode_apply, collocNode_apply]
      push_cast; ring
    rw [hcos0]
    dsimp only [jpl, lsq] at hjpl hlsq ⊢
    field_simp

/-! ### 3. Kernel Matrices `η`, `η̂` and Mode-Space Integral Representation (Eq. (19)) -/

/-- Kernel sine-transform matrix `η` with `(k, j)`-entry
`∑ i, c i j * sin(2 π (i + 1) (k + 1) / (2 M))`. -/
noncomputable def kernelEtaMat (M : ℕ)
    (c : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ :=
  Matrix.of fun k j ↦
    ∑ i : Fin (M - 1),
      c i j * Real.sin (2 * Real.pi * ((i.1 + 1 : ℕ) : ℝ) * ((k.1 + 1 : ℕ) : ℝ) / (2 * (M : ℝ)))

/-- Definitional unfolding of `kernelEtaMat`. -/
theorem kernelEtaMat_def (M : ℕ) (c : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) :
    kernelEtaMat M c = Matrix.of fun k j ↦
      ∑ i : Fin (M - 1),
        c i j *
          Real.sin (2 * Real.pi * ((i.1 + 1 : ℕ) : ℝ) * ((k.1 + 1 : ℕ) : ℝ) / (2 * (M : ℝ))) :=
  by rfl

/-- Entry formula for `kernelEtaMat`. -/
@[simp, grind =]
theorem kernelEtaMat_apply (M : ℕ) (c : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ)
    (k j : Fin (M - 1)) :
    kernelEtaMat M c k j =
      ∑ i : Fin (M - 1),
        c i j *
          Real.sin (2 * Real.pi * ((i.1 + 1 : ℕ) : ℝ) * ((k.1 + 1 : ℕ) : ℝ) / (2 * (M : ℝ))) :=
  by rfl

/-- Matrix factorization `η = S * c` of `kernelEtaMat`. -/
theorem kernelEtaMat_eq_sineMatrix_mul (M : ℕ)
    (c : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) :
    kernelEtaMat M c = sineMatrix M * c := by
  ext k j
  rw [kernelEtaMat_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sineMatrix_apply, mul_comm]; congr 2; ring

/-- Mode-scaled kernel sine-transform matrix `η̂` with `(k, j)`-entry
`∑ i, (c i j / (j + 1)) * sin(2 π (i + 1) (k + 1) / (2 M))`. -/
noncomputable def kernelEtaHatMat (M : ℕ)
    (c : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ :=
  Matrix.of fun k j ↦
    ∑ i : Fin (M - 1),
      (c i j / ((j.1 + 1 : ℕ) : ℝ)) *
        Real.sin (2 * Real.pi * ((i.1 + 1 : ℕ) : ℝ) * ((k.1 + 1 : ℕ) : ℝ) / (2 * (M : ℝ)))

/-- Definitional unfolding of `kernelEtaHatMat`. -/
theorem kernelEtaHatMat_def (M : ℕ) (c : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) :
    kernelEtaHatMat M c = Matrix.of fun k j ↦
      ∑ i : Fin (M - 1),
        (c i j / ((j.1 + 1 : ℕ) : ℝ)) *
          Real.sin (2 * Real.pi * ((i.1 + 1 : ℕ) : ℝ) * ((k.1 + 1 : ℕ) : ℝ) / (2 * (M : ℝ))) :=
  by rfl

/-- Entry formula for `kernelEtaHatMat`. -/
@[simp, grind =]
theorem kernelEtaHatMat_apply (M : ℕ) (c : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ)
    (k j : Fin (M - 1)) :
    kernelEtaHatMat M c k j =
      ∑ i : Fin (M - 1),
        (c i j / ((j.1 + 1 : ℕ) : ℝ)) *
          Real.sin (2 * Real.pi * ((i.1 + 1 : ℕ) : ℝ) * ((k.1 + 1 : ℕ) : ℝ) / (2 * (M : ℝ))) :=
  by rfl

/-- Column-scaling relation `η̂_{k, j} = η_{k, j} / (j + 1)`. -/
theorem kernelEtaHatMat_eq_div (M : ℕ) (c : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ)
    (k j : Fin (M - 1)) :
    kernelEtaHatMat M c k j = kernelEtaMat M c k j / ((j.1 + 1 : ℕ) : ℝ) := by
  rw [kernelEtaHatMat_apply, kernelEtaMat_apply, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Grid evaluation of `sineKernel2D` at the `k`-th interior collocation node `x_{k+1}` in terms of
`kernelEtaMat`. -/
theorem sineKernel2D_collocNode {b : ℝ} (hb : b ≠ 0) {M : ℕ} (hM : 1 ≤ M)
    (c : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) (k : Fin (M - 1)) (t : ℝ) :
    sineKernel2D b M c (collocNode b M (k.1 + 1)) t =
      ∑ j : Fin (M - 1),
        kernelEtaMat M c k j * Real.sin (((j.1 + 1 : ℕ) : ℝ) * Real.pi * t / b) := by
  rw [sineKernel2D_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [kernelEtaMat_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_pi_collocNode_div_ck hb hM]

/-- Continuous-kernel Fredholm integral vector `G` evaluated at the interior collocation nodes
`x_1, …, x_{M-1}` for the integrated trigonometric ansatz `ansatzV b M aNeg1 a₀ B`. -/
noncomputable def contIntegralVec (b : ℝ) (M m n : ℕ) (ν : Fin (M - 1) → ℝ)
    (c : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) (aNeg1 a₀ : ℝ) (B : Fin (M - 1) → ℝ) :
    Fin (M - 1) → ℝ :=
  fun k ↦ ν k * ∫ t in collocNode b M m..collocNode b M (m + n),
    sineKernel2D b M c (collocNode b M (k.1 + 1)) t * ansatzV b M aNeg1 a₀ B t

/-- Definitional unfolding of `contIntegralVec`. -/
theorem contIntegralVec_def (b : ℝ) (M m n : ℕ) (ν : Fin (M - 1) → ℝ)
    (c : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) (aNeg1 a₀ : ℝ) (B : Fin (M - 1) → ℝ) :
    contIntegralVec b M m n ν c aNeg1 a₀ B = fun k ↦
      ν k * ∫ t in collocNode b M m..collocNode b M (m + n),
        sineKernel2D b M c (collocNode b M (k.1 + 1)) t * ansatzV b M aNeg1 a₀ B t := by rfl

/-- Component formula for `contIntegralVec`. -/
@[simp, grind =]
theorem contIntegralVec_apply (b : ℝ) (M m n : ℕ) (ν : Fin (M - 1) → ℝ)
    (c : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) (aNeg1 a₀ : ℝ) (B : Fin (M - 1) → ℝ)
    (k : Fin (M - 1)) :
    contIntegralVec b M m n ν c aNeg1 a₀ B k =
      ν k * ∫ t in collocNode b M m..collocNode b M (m + n),
        sineKernel2D b M c (collocNode b M (k.1 + 1)) t * ansatzV b M aNeg1 a₀ B t := by rfl

/-- Mode-space closed form for the continuous-kernel Fredholm integral vector `G`, stated without
dividing by potentially zero entries of `ν`. -/
theorem contIntegralVec_eq_mode_form {b : ℝ} (hb : b ≠ 0) {M : ℕ} (hM : 1 ≤ M)
    (m n : ℕ) (ν : Fin (M - 1) → ℝ) (c : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ)
    (aNeg1 a₀ : ℝ) (B : Fin (M - 1) → ℝ) :
    contIntegralVec b M m n ν c aNeg1 a₀ B =
      hadamardVec ν
        ((aNeg1 * (b / Real.pi)) • (kernelEtaHatMat M c).mulVec (contWeightNeg1 M m n) +
          (a₀ * (b / Real.pi)) • (kernelEtaHatMat M c).mulVec (contWeightZero b M m n) -
          (b ^ 3 / (2 * Real.pi ^ 3)) • (kernelEtaMat M c * contWeightMat M m n).mulVec B) := by
  ext k
  rw [contIntegralVec_apply, hadamardVec_apply]
  congr 1
  let s := collocNode b M m
  let e := collocNode b M (m + n)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hcont_sin : ∀ j : Fin (M - 1),
      Continuous (fun t : ℝ ↦ Real.sin (((j.1 + 1 : ℕ) : ℝ) * Real.pi * t / b)) := fun j ↦
    Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const b)
  have hstep1 :
      (∫ t in s..e, sineKernel2D b M c (collocNode b M (k.1 + 1)) t * ansatzV b M aNeg1 a₀ B t) =
      ∑ j : Fin (M - 1), kernelEtaMat M c k j *
        (∫ t in s..e, Real.sin (((j.1 + 1 : ℕ) : ℝ) * Real.pi * t / b) *
          ansatzV b M aNeg1 a₀ B t) := by
    have hfun : (fun t : ℝ ↦ sineKernel2D b M c (collocNode b M (k.1 + 1)) t *
          ansatzV b M aNeg1 a₀ B t) =
        fun t ↦ ∑ j : Fin (M - 1),
          kernelEtaMat M c k j *
            (Real.sin (((j.1 + 1 : ℕ) : ℝ) * Real.pi * t / b) * ansatzV b M aNeg1 a₀ B t) := by
      ext t
      rw [sineKernel2D_collocNode hb hM, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hfun, intervalIntegral.integral_finsetSum]
    · exact Finset.sum_congr rfl fun j _ ↦ intervalIntegral.integral_const_mul _ _
    · intro j _
      exact (continuous_const.mul
        ((hcont_sin j).mul (contDiff_ansatzV b M aNeg1 a₀ B).continuous)).intervalIntegrable s e
  have hmode : ∀ j : Fin (M - 1),
      (∫ t in s..e, Real.sin (((j.1 + 1 : ℕ) : ℝ) * Real.pi * t / b) *
          ansatzV b M aNeg1 a₀ B t) =
      aNeg1 * (b / (Real.pi * ((j.1 + 1 : ℕ) : ℝ))) * contWeightNeg1 M m n j +
        a₀ * (b / (Real.pi * ((j.1 + 1 : ℕ) : ℝ))) * contWeightZero b M m n j -
        (b ^ 3 / (2 * Real.pi ^ 3)) * ∑ l : Fin (M - 1), contWeightMat M m n j l * B l := by
    intro j
    have hsplit : (fun t : ℝ ↦ Real.sin (((j.1 + 1 : ℕ) : ℝ) * Real.pi * t / b) *
          ansatzV b M aNeg1 a₀ B t) =
        fun t ↦
          (aNeg1 * Real.sin (((j.1 + 1 : ℕ) : ℝ) * Real.pi * t / b) +
            a₀ * (t * Real.sin (((j.1 + 1 : ℕ) : ℝ) * Real.pi * t / b))) -
          (b / Real.pi) ^ 2 * ∑ l : Fin (M - 1),
            B l * (Real.sin (((j.1 + 1 : ℕ) : ℝ) * Real.pi * t / b) *
              (Real.sin (((l.1 + 1 : ℕ) : ℝ) * Real.pi * t / b) / ((l.1 + 1 : ℕ) : ℝ) ^ 2)) := by
      ext t
      rw [ansatzV_apply, mul_sub, mul_add]
      congr 1
      · ring
      · rw [mul_left_comm]
        congr 1
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hsplit]
    have hi1 : IntervalIntegrable
        (fun t ↦ aNeg1 * Real.sin (((j.1 + 1 : ℕ) : ℝ) * Real.pi * t / b))
        MeasureTheory.volume s e :=
      (continuous_const.mul (hcont_sin j)).intervalIntegrable s e
    have hi2 : IntervalIntegrable
        (fun t ↦ a₀ * (t * Real.sin (((j.1 + 1 : ℕ) : ℝ) * Real.pi * t / b)))
        MeasureTheory.volume s e :=
      (continuous_const.mul (continuous_id.mul (hcont_sin j))).intervalIntegrable s e
    have hi3 : IntervalIntegrable
        (fun t ↦ (b / Real.pi) ^ 2 * ∑ l : Fin (M - 1),
          B l * (Real.sin (((j.1 + 1 : ℕ) : ℝ) * Real.pi * t / b) *
            (Real.sin (((l.1 + 1 : ℕ) : ℝ) * Real.pi * t / b) / ((l.1 + 1 : ℕ) : ℝ) ^ 2)))
        MeasureTheory.volume s e :=
      (continuous_const.mul (continuous_finsetSum _ fun l _ ↦
        continuous_const.mul ((hcont_sin j).mul ((hcont_sin l).div_const _)))).intervalIntegrable
        s e
    rw [intervalIntegral.integral_sub (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
    · simp_rw [intervalIntegral.integral_const_mul]
      dsimp only [s, e]
      rw [contIntegral_sin_eq_contWeightNeg1 hb hM m n j,
        contIntegral_mul_sin_eq_contWeightZero hb hM m n j]
      simp_rw [contIntegral_sin_mul_sin_div_sq_eq_contWeightMat hb hM m n j]
      rw [← mul_assoc, ← mul_assoc]
      congr 1
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    · intro l _
      exact (continuous_const.mul
        ((hcont_sin j).mul ((hcont_sin l).div_const _))).intervalIntegrable s e
  rw [hstep1]
  simp_rw [hmode, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hterm1 :
      (∑ j : Fin (M - 1), kernelEtaMat M c k j *
        (aNeg1 * (b / (Real.pi * ((j.1 + 1 : ℕ) : ℝ))) * contWeightNeg1 M m n j)) =
      aNeg1 * (b / Real.pi) * (kernelEtaHatMat M c).mulVec (contWeightNeg1 M m n) k := by
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [kernelEtaHatMat_eq_div]
    have hj : ((j.1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  have hterm2 :
      (∑ j : Fin (M - 1), kernelEtaMat M c k j *
        (a₀ * (b / (Real.pi * ((j.1 + 1 : ℕ) : ℝ))) * contWeightZero b M m n j)) =
      a₀ * (b / Real.pi) * (kernelEtaHatMat M c).mulVec (contWeightZero b M m n) k := by
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [kernelEtaHatMat_eq_div]
    have hj : ((j.1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  have hterm3 :
      (∑ j : Fin (M - 1), kernelEtaMat M c k j *
        (b ^ 3 / (2 * Real.pi ^ 3) * ∑ l : Fin (M - 1), contWeightMat M m n j l * B l)) =
      b ^ 3 / (2 * Real.pi ^ 3) * (kernelEtaMat M c * contWeightMat M m n).mulVec B k := by
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    simp_rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hterm1, hterm2, hterm3]

/-! ### 4. Grid-Value Linearization of the Continuous-Kernel Integral -/

/-- Auxiliary continuous-kernel spectral matrix `H = η · W · diag(K²) · S`. -/
noncomputable def contHMatrix (M m n : ℕ)
    (c : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ :=
  kernelEtaMat M c * contWeightMat M m n * Matrix.diagonal (modeSqVec M) * sineMatrix M

/-- Definitional unfolding of `contHMatrix`. -/
theorem contHMatrix_def (M m n : ℕ) (c : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) :
    contHMatrix M m n c =
      kernelEtaMat M c * contWeightMat M m n * Matrix.diagonal (modeSqVec M) * sineMatrix M :=
  by rfl

/-- Entry formula for `contHMatrix`. -/
@[simp, grind =]
theorem contHMatrix_apply (M m n : ℕ) (c : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ)
    (k j : Fin (M - 1)) :
    contHMatrix M m n c k j =
      (kernelEtaMat M c * contWeightMat M m n * Matrix.diagonal (modeSqVec M) *
        sineMatrix M) k j := by rfl

/-- Right-endpoint coefficient vector `C_M` for the continuous-kernel grid-value linearization. -/
noncomputable def contCM (b : ℝ) (M m n : ℕ) (ν : Fin (M - 1) → ℝ)
    (c : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) : Fin (M - 1) → ℝ :=
  (b / Real.pi) • hadamardVec ν
    ((1 / b) • (kernelEtaHatMat M c).mulVec (contWeightZero b M m n) -
      (1 / ((M : ℝ) ^ 2)) • (contHMatrix M m n c).mulVec (modeIdxVec M))

/-- Definitional unfolding of `contCM`. -/
theorem contCM_def (b : ℝ) (M m n : ℕ) (ν : Fin (M - 1) → ℝ)
    (c : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) :
    contCM b M m n ν c =
      (b / Real.pi) • hadamardVec ν
        ((1 / b) • (kernelEtaHatMat M c).mulVec (contWeightZero b M m n) -
          (1 / ((M : ℝ) ^ 2)) • (contHMatrix M m n c).mulVec (modeIdxVec M)) := by rfl

/-- Component formula for `contCM`. -/
@[simp, grind =]
theorem contCM_apply (b : ℝ) (M m n : ℕ) (ν : Fin (M - 1) → ℝ)
    (c : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) (k : Fin (M - 1)) :
    contCM b M m n ν c k =
      (b / Real.pi) * (ν k *
        ((1 / b) * (kernelEtaHatMat M c).mulVec (contWeightZero b M m n) k -
          (1 / ((M : ℝ) ^ 2)) * (contHMatrix M m n c).mulVec (modeIdxVec M) k)) := by
  simp only [contCM_def, Pi.smul_apply, hadamardVec_apply, Pi.sub_apply, smul_eq_mul]

/-- Left-endpoint coefficient vector `C_0` for the continuous-kernel grid-value linearization. -/
noncomputable def contC0 (b : ℝ) (M m n : ℕ) (ν : Fin (M - 1) → ℝ)
    (c : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) : Fin (M - 1) → ℝ :=
  (b / Real.pi) • hadamardVec ν
      ((kernelEtaHatMat M c).mulVec (contWeightNeg1 M m n) -
        (1 / (M : ℝ)) • (contHMatrix M m n c).mulVec (onesVec M)) -
    contCM b M m n ν c

/-- Definitional unfolding of `contC0`. -/
theorem contC0_def (b : ℝ) (M m n : ℕ) (ν : Fin (M - 1) → ℝ)
    (c : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) :
    contC0 b M m n ν c =
      (b / Real.pi) • hadamardVec ν
          ((kernelEtaHatMat M c).mulVec (contWeightNeg1 M m n) -
            (1 / (M : ℝ)) • (contHMatrix M m n c).mulVec (onesVec M)) -
        contCM b M m n ν c := by rfl

/-- Component formula for `contC0`. -/
@[simp, grind =]
theorem contC0_apply (b : ℝ) (M m n : ℕ) (ν : Fin (M - 1) → ℝ)
    (c : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) (k : Fin (M - 1)) :
    contC0 b M m n ν c k =
      (b / Real.pi) * (ν k *
        ((kernelEtaHatMat M c).mulVec (contWeightNeg1 M m n) k -
          (1 / (M : ℝ)) * (contHMatrix M m n c).mulVec (onesVec M) k)) -
        contCM b M m n ν c k := by
  simp only [contC0_def, Pi.sub_apply, Pi.smul_apply, hadamardVec_apply, smul_eq_mul]

/-- Interior grid-value coupling matrix `C_{rest} = (b / (π M)) diag(ν) H`. -/
noncomputable def contCrest (b : ℝ) (M m n : ℕ) (ν : Fin (M - 1) → ℝ)
    (c : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ :=
  (b / (Real.pi * (M : ℝ))) • (Matrix.diagonal ν * contHMatrix M m n c)

/-- Definitional unfolding of `contCrest`. -/
theorem contCrest_def (b : ℝ) (M m n : ℕ) (ν : Fin (M - 1) → ℝ)
    (c : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) :
    contCrest b M m n ν c =
      (b / (Real.pi * (M : ℝ))) • (Matrix.diagonal ν * contHMatrix M m n c) := by rfl

/-- Entry formula for `contCrest`. -/
@[simp, grind =]
theorem contCrest_apply (b : ℝ) (M m n : ℕ) (ν : Fin (M - 1) → ℝ)
    (c : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) (k j : Fin (M - 1)) :
    contCrest b M m n ν c k j =
      (b / (Real.pi * (M : ℝ))) * (Matrix.diagonal ν * contHMatrix M m n c) k j := by rfl

/-- Linearization identity: for `b ≠ 0` and `1 ≤ M`, the continuous-kernel Fredholm integral
vector `G` of an integrated trigonometric ansatz is an exact linear function
`v_0 C_0 + v_M C_M + C_{rest} V` of its extended grid vector `V_e`. -/
theorem contIntegralVec_eq_linear {b : ℝ} (hb : b ≠ 0) {M : ℕ} (hM : 1 ≤ M)
    (m n : ℕ) (ν : Fin (M - 1) → ℝ) (c : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ)
    (aNeg1 a₀ : ℝ) (B : Fin (M - 1) → ℝ) :
    let Ve := ansatzExtVec b M aNeg1 a₀ B
    contIntegralVec b M m n ν c aNeg1 a₀ B =
      Ve 0 • contC0 b M m n ν c + Ve (Fin.last M) • contCM b M m n ν c +
        (contCrest b M m n ν c).mulVec (interiorVec Ve) := by
  intro Ve
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hv0 : Ve 0 = aNeg1 := by
    dsimp only [Ve]
    rw [ansatzExtVec_apply]
    exact ansatzV_collocNode_zero b M aNeg1 a₀ B
  have hvM : Ve (Fin.last M) = aNeg1 + a₀ * b := by
    dsimp only [Ve]
    rw [ansatzExtVec_apply]
    exact ansatzV_collocNode_M hb hM aNeg1 a₀ B
  have hB : B = recoverModeB b M aNeg1 a₀ (interiorVec Ve) :=
    (recoverModeB_ansatzV hb hM aNeg1 a₀ B).symm
  have hHB : (kernelEtaMat M c * contWeightMat M m n).mulVec B =
      ((2 * aNeg1 * Real.pi ^ 2) / ((M : ℝ) * b ^ 2)) •
          (contHMatrix M m n c).mulVec (onesVec M) +
        ((2 * a₀ * Real.pi ^ 2) / (b * (M : ℝ) ^ 2)) •
          (contHMatrix M m n c).mulVec (modeIdxVec M) -
        ((2 * Real.pi ^ 2) / ((M : ℝ) * b ^ 2)) •
          (contHMatrix M m n c).mulVec (interiorVec Ve) := by
    rw [hB, recoverModeB_def, Matrix.mulVec_mulVec]
    have hmul : (kernelEtaMat M c * contWeightMat M m n) *
        (Matrix.diagonal (modeSqVec M) * sineMatrix M) = contHMatrix M m n c := by
      rw [contHMatrix_def]; simp only [Matrix.mul_assoc]
    rw [hmul, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_smul]
  rw [contIntegralVec_eq_mode_form hb hM, hHB]
  ext k
  simp only [hadamardVec_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    contC0_apply, contCM_apply, contCrest_def, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_diagonal, hv0, hvM]
  field_simp; ring

/-! ### 5. Literal `δ_{n ≠ l}` Guard and Concrete Counterexample -/

/-- Unrepaired continuous-kernel weight matrix using the guard `δ_{n ≠ l}` (`n ≠ l + 1` in 0-based
indexing) on the difference-frequency term together with the diagonal guard `δ_{j = l}`. -/
noncomputable def contWeightMatLiteral (M m n : ℕ) : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ :=
  Matrix.of fun j l ↦
    let jl : ℝ := (j.1 : ℝ) - (l.1 : ℝ)
    let jpl : ℝ := ((j.1 + l.1 + 2 : ℕ) : ℝ)
    let lsq : ℝ := ((l.1 + 1 : ℕ) : ℝ) ^ 2
    (if n ≠ l.1 + 1 then
      (Real.sin (2 * Real.pi * jl * ((m + n : ℕ) : ℝ) / (2 * (M : ℝ))) -
        Real.sin (2 * Real.pi * jl * (m : ℝ) / (2 * (M : ℝ)))) / (jl * lsq)
    else 0) +
      (if j = l then 2 * Real.pi * (n : ℝ) / (lsq * (2 * (M : ℝ))) else 0) -
      (Real.sin (2 * Real.pi * jpl * ((m + n : ℕ) : ℝ) / (2 * (M : ℝ))) -
        Real.sin (2 * Real.pi * jpl * (m : ℝ) / (2 * (M : ℝ)))) / (jpl * lsq)

/-- Definitional unfolding of `contWeightMatLiteral`. -/
theorem contWeightMatLiteral_def (M m n : ℕ) :
    contWeightMatLiteral M m n = Matrix.of fun j l ↦
      let jl : ℝ := (j.1 : ℝ) - (l.1 : ℝ)
      let jpl : ℝ := ((j.1 + l.1 + 2 : ℕ) : ℝ)
      let lsq : ℝ := ((l.1 + 1 : ℕ) : ℝ) ^ 2
      (if n ≠ l.1 + 1 then
        (Real.sin (2 * Real.pi * jl * ((m + n : ℕ) : ℝ) / (2 * (M : ℝ))) -
          Real.sin (2 * Real.pi * jl * (m : ℝ) / (2 * (M : ℝ)))) / (jl * lsq)
      else 0) +
        (if j = l then 2 * Real.pi * (n : ℝ) / (lsq * (2 * (M : ℝ))) else 0) -
        (Real.sin (2 * Real.pi * jpl * ((m + n : ℕ) : ℝ) / (2 * (M : ℝ))) -
          Real.sin (2 * Real.pi * jpl * (m : ℝ) / (2 * (M : ℝ)))) / (jpl * lsq) := by rfl

/-- Entry formula for `contWeightMatLiteral`. -/
@[simp, grind =]
theorem contWeightMatLiteral_apply (M m n : ℕ) (j l : Fin (M - 1)) :
    contWeightMatLiteral M m n j l =
      let jl : ℝ := (j.1 : ℝ) - (l.1 : ℝ)
      let jpl : ℝ := ((j.1 + l.1 + 2 : ℕ) : ℝ)
      let lsq : ℝ := ((l.1 + 1 : ℕ) : ℝ) ^ 2
      (if n ≠ l.1 + 1 then
        (Real.sin (2 * Real.pi * jl * ((m + n : ℕ) : ℝ) / (2 * (M : ℝ))) -
          Real.sin (2 * Real.pi * jl * (m : ℝ) / (2 * (M : ℝ)))) / (jl * lsq)
      else 0) +
        (if j = l then 2 * Real.pi * (n : ℝ) / (lsq * (2 * (M : ℝ))) else 0) -
        (Real.sin (2 * Real.pi * jpl * ((m + n : ℕ) : ℝ) / (2 * (M : ℝ))) -
          Real.sin (2 * Real.pi * jpl * (m : ℝ) / (2 * (M : ℝ)))) / (jpl * lsq) := by rfl

private lemma sin_three_pi_div_two : Real.sin (3 * Real.pi / 2) = -1 := by
  rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_two]

private lemma cos_three_pi_div_two : Real.cos (3 * Real.pi / 2) = 0 := by
  rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_two,
    neg_zero]

private lemma sin_nine_pi_div_two : Real.sin (9 * Real.pi / 2) = 1 := by
  rw [show 9 * Real.pi / 2 = Real.pi / 2 + (2 : ℕ) * (2 * Real.pi) by push_cast; ring,
    Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]

/-- Counterexample to the `δ_{n ≠ l}` guard on `[s, e] = [1, 3]`, `b = 4`, `M = 8`
(`q = 3, N = 16, m = 2, n = 4`): for mode pair `(j, l) = (1, 3)` (1-based `(2, 4)`, where `j ≠ l`
yet `l + 1 = 4 = n`), `contWeightMatLiteral` evaluates to `-1 / 48` whereas the exact weight is
`-1 / 12`, causing the mode-space integral formula for `K(x, t) = sin(π x / 4) sin(π t / 2)` and
`B = e_3` at `x_4 = 2` to fail (`2 / (3 π³) ≠ 8 / (3 π³)`). -/
theorem counterexample_contWeightMatLiteral :
    let j : Fin 7 := ⟨1, by decide⟩
    let l : Fin 7 := ⟨3, by decide⟩
    let c : Matrix (Fin 7) (Fin 7) ℝ := Matrix.single ⟨0, by decide⟩ j 1
    let B : Fin 7 → ℝ := Pi.single l 1
    let k : Fin 7 := ⟨3, by decide⟩
    collocNode 4 8 2 = 1 ∧
      collocNode 4 8 (2 + 4) = 3 ∧
      contWeightMatLiteral 8 2 4 j l ≠ contWeightMat 8 2 4 j l ∧
      contIntegralVec 4 8 2 4 (onesVec 8) c 0 0 B k ≠
        hadamardVec (onesVec 8)
          ((0 * ((4 : ℝ) / Real.pi)) • (kernelEtaHatMat 8 c).mulVec (contWeightNeg1 8 2 4) +
            (0 * ((4 : ℝ) / Real.pi)) • (kernelEtaHatMat 8 c).mulVec (contWeightZero 4 8 2 4) -
            ((4 : ℝ) ^ 3 / (2 * Real.pi ^ 3)) •
              (kernelEtaMat 8 c * contWeightMatLiteral 8 2 4).mulVec B) k := by
  intro j l c B k
  have hs : collocNode 4 8 2 = 1 := by rw [collocNode_apply]; norm_num
  have he : collocNode 4 8 (2 + 4) = 3 := by rw [collocNode_apply]; norm_num
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hjl : j ≠ l := by decide
  have hw_true : contWeightMat 8 2 4 j l = -1 / 12 := by
    rw [contWeightMat_apply]
    dsimp only
    rw [ite_eq_left_iff.mpr fun hc ↦ (hc hjl).elim]
    dsimp only [j, l]
    have ha1 : 2 * Real.pi * (((1 : ℕ) : ℝ) - ((3 : ℕ) : ℝ)) * ((2 + 4 : ℕ) : ℝ) /
        (2 * ((8 : ℕ) : ℝ)) = -(3 * Real.pi / 2) := by push_cast; ring
    have ha2 : 2 * Real.pi * (((1 : ℕ) : ℝ) - ((3 : ℕ) : ℝ)) * ((2 : ℕ) : ℝ) /
        (2 * ((8 : ℕ) : ℝ)) = -(Real.pi / 2) := by push_cast; ring
    have ha3 : 2 * Real.pi * ((1 + 3 + 2 : ℕ) : ℝ) * ((2 + 4 : ℕ) : ℝ) / (2 * ((8 : ℕ) : ℝ)) =
        9 * Real.pi / 2 := by push_cast; ring
    have ha4 : 2 * Real.pi * ((1 + 3 + 2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) / (2 * ((8 : ℕ) : ℝ)) =
        3 * Real.pi / 2 := by push_cast; ring
    rw [ha1, ha2, ha3, ha4, Real.sin_neg, Real.sin_neg, sin_three_pi_div_two, Real.sin_pi_div_two,
      sin_nine_pi_div_two]
    norm_num
  have hw_lit : contWeightMatLiteral 8 2 4 j l = -1 / 48 := by
    rw [contWeightMatLiteral_apply]
    dsimp only [j, l]
    have h4 : ¬(4 ≠ 3 + 1) := by omega
    have hne : ¬((⟨1, by decide⟩ : Fin 7) = ⟨3, by decide⟩) := by decide
    simp only [h4, hne, ite_false]
    have ha3 : 2 * Real.pi * ((1 + 3 + 2 : ℕ) : ℝ) * ((2 + 4 : ℕ) : ℝ) / (2 * ((8 : ℕ) : ℝ)) =
        9 * Real.pi / 2 := by push_cast; ring
    have ha4 : 2 * Real.pi * ((1 + 3 + 2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) / (2 * ((8 : ℕ) : ℝ)) =
        3 * Real.pi / 2 := by push_cast; ring
    rw [ha3, ha4, sin_nine_pi_div_two, sin_three_pi_div_two]
    norm_num
  have heta : ∀ r : Fin 7, kernelEtaMat 8 c k r = if r = j then 1 else 0 := by
    intro r
    rw [kernelEtaMat_apply]
    have hsum : ∀ i : Fin 7,
        c i r * Real.sin (2 * Real.pi * ((i.1 + 1 : ℕ) : ℝ) * ((k.1 + 1 : ℕ) : ℝ) /
          (2 * ((8 : ℕ) : ℝ))) =
        if i = 0 then (if r = j then 1 else 0) * Real.sin (Real.pi / 2) else 0 := by
      intro i
      by_cases hi : i = 0
      · subst hi
        simp only [c, Matrix.single_apply, Fin.zero_eta, Fin.val_zero, true_and, ite_true, k]
        have hang : 2 * Real.pi * ((0 + 1 : ℕ) : ℝ) * ((3 + 1 : ℕ) : ℝ) / (2 * ((8 : ℕ) : ℝ)) =
            Real.pi / 2 := by push_cast; ring
        rw [hang]
        by_cases hr : j = r
        · subst hr; simp
        · simp [hr, Ne.symm hr]
      · have hi' : (⟨0, by decide⟩ : Fin 7) ≠ i := fun h ↦ hi h.symm
        simp only [c, Matrix.single_apply, hi', hi, false_and, ite_false, zero_mul]
    simp_rw [hsum, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Real.sin_pi_div_two, mul_one]
  have hmul : ∀ W : Matrix (Fin 7) (Fin 7) ℝ,
      (kernelEtaMat 8 c * W).mulVec B k = W j l := by
    intro W
    rw [Matrix.mulVec, dotProduct]
    have hBterm : ∀ r : Fin 7, (kernelEtaMat 8 c * W) k r * B r =
        if r = l then (kernelEtaMat 8 c * W) k l else 0 := by
      intro r
      by_cases hr : r = l
      · subst hr; simp [B]
      · simp [B, hr]
    simp_rw [hBterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.mul_apply, heta,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine ⟨hs, he, ?_, ?_⟩
  · rw [hw_lit, hw_true]; norm_num
  · rw [contIntegralVec_eq_mode_form (by norm_num : (4 : ℝ) ≠ 0) (by omega : 1 ≤ 8)]
    simp only [hadamardVec_apply, onesVec_apply, one_mul, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, zero_mul, zero_add, zero_sub, hmul, hw_true, hw_lit]
    intro h
    have h1 : (4 : ℝ) ^ 3 / (2 * Real.pi ^ 3) * (-1 / 12) =
        (4 : ℝ) ^ 3 / (2 * Real.pi ^ 3) * (-1 / 48) := neg_inj.mp h
    have hpos : (4 : ℝ) ^ 3 / (2 * Real.pi ^ 3) ≠ 0 := by positivity
    have h2 : (-1 / 12 : ℝ) = -1 / 48 := mul_left_cancel₀ hpos h1
    norm_num at h2

/-! ### 6. Continuous-Kernel `Alg:FIDE` Specialization and Nonsingular Witness -/

/-- Continuous-kernel `(M + 1) × (M + 1)` FIDE linear system matrix `Φ` (Algorithm `Alg:FIDE`
with the continuous-kernel integral linearization `(contC0, contCM, contCrest)` and zero
interior-node column updates). -/
noncomputable def contFideMatrix (b : ℝ) (M : ℕ) (mIdx mnIdx : Fin (M + 1)) (m n : ℕ)
    (D : Matrix (Fin 2) (Fin 4) ℝ) (P Q ν : Fin (M - 1) → ℝ)
    (c : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ :=
  fideBaseMatrix b M mIdx mnIdx D P Q (contC0 b M m n ν c) (contCM b M m n ν c)
    (contCrest b M m n ν c)

/-- Definitional unfolding of `contFideMatrix`. -/
theorem contFideMatrix_def (b : ℝ) (M : ℕ) (mIdx mnIdx : Fin (M + 1)) (m n : ℕ)
    (D : Matrix (Fin 2) (Fin 4) ℝ) (P Q ν : Fin (M - 1) → ℝ)
    (c : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) :
    contFideMatrix b M mIdx mnIdx m n D P Q ν c =
      fideBaseMatrix b M mIdx mnIdx D P Q (contC0 b M m n ν c) (contCM b M m n ν c)
        (contCrest b M m n ν c) := by rfl

/-- Entry formula for `contFideMatrix`. -/
@[simp, grind =]
theorem contFideMatrix_apply (b : ℝ) (M : ℕ) (mIdx mnIdx : Fin (M + 1)) (m n : ℕ)
    (D : Matrix (Fin 2) (Fin 4) ℝ) (P Q ν : Fin (M - 1) → ℝ)
    (c : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) (i k : Fin (M + 1)) :
    contFideMatrix b M mIdx mnIdx m n D P Q ν c i k =
      fideBaseMatrix b M mIdx mnIdx D P Q (contC0 b M m n ν c) (contCM b M m n ν c)
        (contCrest b M m n ν c) i k := by rfl

private lemma contFideMatrix_eq_fideSystemMatrix (b : ℝ) (M : ℕ) (mIdx mnIdx : Fin (M + 1))
    (m n : ℕ) (D : Matrix (Fin 2) (Fin 4) ℝ) (P Q ν : Fin (M - 1) → ℝ)
    (c : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) :
    contFideMatrix b M mIdx mnIdx m n D P Q ν c =
      fideSystemMatrix b M mIdx mnIdx D P Q (contC0 b M m n ν c) (contCM b M m n ν c) 0 0
        (contCrest b M m n ν c) := by
  rw [fideSystemMatrix_def, fideColUpdateMatrix_zero, fideColUpdateMatrix_zero, add_zero, add_zero,
    contFideMatrix_def]

private lemma contIntegralVec_eq_fideLinearIntegral {b : ℝ} (hb : b ≠ 0) {M : ℕ} (hM : 1 ≤ M)
    (mIdx mnIdx : Fin (M + 1)) (m n : ℕ) (ν : Fin (M - 1) → ℝ)
    (c : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) (aNeg1 a₀ : ℝ) (B : Fin (M - 1) → ℝ) :
    contIntegralVec b M m n ν c aNeg1 a₀ B =
      fideLinearIntegral mIdx mnIdx (contC0 b M m n ν c) (contCM b M m n ν c) 0 0
        (contCrest b M m n ν c) (ansatzExtVec b M aNeg1 a₀ B) := by
  rw [contIntegralVec_eq_linear hb hM, fideLinearIntegral_def, smul_zero, smul_zero, add_zero,
    add_zero]

/-- Exact Algorithm `Alg:FIDE` equivalence for continuous sine-polynomial kernels: an integrated
trigonometric ansatz `(aNeg1, a₀, B)` satisfies the interior collocation balance with
`contIntegralVec` and the linear boundary conditions `D` if and only if its extended grid vector
`V_e` solves `contFideMatrix.mulVec V_e = fideRhsVec M α β R`. -/
theorem contFideSystem_iff_colloc_and_bc {b : ℝ} (hb : b ≠ 0) {M : ℕ} (hM : 2 ≤ M)
    (heven : Even M) (mIdx mnIdx : Fin (M + 1)) (m n : ℕ) (D : Matrix (Fin 2) (Fin 4) ℝ)
    (α β : ℝ) (P Q R ν : Fin (M - 1) → ℝ) (c : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ)
    (aNeg1 a₀ : ℝ) (B : Fin (M - 1) → ℝ) :
    let Ve := ansatzExtVec b M aNeg1 a₀ B
    let Ue := ansatzDerivExtVec b M a₀ B
    (ansatzSecondDerivVec b M B =
        (R + hadamardVec Q (interiorVec Ve) + hadamardVec P (interiorVec Ue)) +
          contIntegralVec b M m n ν c aNeg1 a₀ B ∧
      D.mulVec ![Ve mIdx, Ue mIdx, Ve mnIdx, Ue mnIdx] = ![α, β]) ↔
      (contFideMatrix b M mIdx mnIdx m n D P Q ν c).mulVec Ve = fideRhsVec M α β R := by
  intro Ve Ue
  rw [contFideMatrix_eq_fideSystemMatrix,
    contIntegralVec_eq_fideLinearIntegral hb (by omega : 1 ≤ M) mIdx mnIdx]
  exact fideSystem_iff_colloc_and_bc hb hM heven mIdx mnIdx D α β P Q R
    (contC0 b M m n ν c) (contCM b M m n ν c) 0 0 (contCrest b M m n ν c) aNeg1 a₀ B

/-- Mode-recovery equivalence for continuous sine-polynomial kernels: an extended grid vector `Ve`
solves `contFideMatrix.mulVec Ve = fideRhsVec M α β R` if and only if its canonically recovered
integrated trigonometric ansatz satisfies the interior continuous-kernel collocation equation and
boundary conditions. -/
theorem contFideSystem_iff_recovered_ansatz {b : ℝ} (hb : b ≠ 0) {M : ℕ} (hM : 2 ≤ M)
    (heven : Even M) (mIdx mnIdx : Fin (M + 1)) (m n : ℕ) (D : Matrix (Fin 2) (Fin 4) ℝ)
    (α β : ℝ) (P Q R ν : Fin (M - 1) → ℝ) (c : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ)
    (Ve : Fin (M + 1) → ℝ) :
    let a₀ := recoverA0 b (Ve 0) (Ve (Fin.last M))
    let B := recoverModeB b M (Ve 0) a₀ (interiorVec Ve)
    let Ue := ansatzDerivExtVec b M a₀ B
    (contFideMatrix b M mIdx mnIdx m n D P Q ν c).mulVec Ve = fideRhsVec M α β R ↔
      (ansatzSecondDerivVec b M B =
          (R + hadamardVec Q (interiorVec Ve) + hadamardVec P (interiorVec Ue)) +
            contIntegralVec b M m n ν c (Ve 0) a₀ B ∧
        D.mulVec ![Ve mIdx, Ue mIdx, Ve mnIdx, Ue mnIdx] = ![α, β]) := by
  intro a₀ B Ue
  have hrec : ansatzExtVec b M (Ve 0) a₀ B = Ve :=
    ansatzExtVec_recoverModeB hb (by omega : 1 ≤ M) Ve
  have hiff := contFideSystem_iff_colloc_and_bc hb hM heven mIdx mnIdx m n D α β P Q R ν c
    (Ve 0) a₀ B
  dsimp only at hiff
  rw [hrec] at hiff
  exact hiff.symm

/-- Unique existence of the continuous-kernel discrete FIDE trigonometric ansatz whenever the
system matrix `contFideMatrix` is nonsingular (`IsUnit Φ.det`). -/
theorem contFideSystem_existsUnique_of_isUnit_det {b : ℝ} (hb : b ≠ 0) {M : ℕ} (hM : 2 ≤ M)
    (heven : Even M) (mIdx mnIdx : Fin (M + 1)) (m n : ℕ) (D : Matrix (Fin 2) (Fin 4) ℝ)
    (α β : ℝ) (P Q R ν : Fin (M - 1) → ℝ) (c : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ)
    (hdet : IsUnit (contFideMatrix b M mIdx mnIdx m n D P Q ν c).det) :
    ∃! p : ℝ × ℝ × (Fin (M - 1) → ℝ),
      let Ve := ansatzExtVec b M p.1 p.2.1 p.2.2
      let Ue := ansatzDerivExtVec b M p.2.1 p.2.2
      ansatzSecondDerivVec b M p.2.2 =
          (R + hadamardVec Q (interiorVec Ve) + hadamardVec P (interiorVec Ue)) +
            contIntegralVec b M m n ν c p.1 p.2.1 p.2.2 ∧
        D.mulVec ![Ve mIdx, Ue mIdx, Ve mnIdx, Ue mnIdx] = ![α, β] := by
  rw [contFideMatrix_eq_fideSystemMatrix] at hdet
  have h := existsUnique_ansatz_of_isUnit_det hb hM heven mIdx mnIdx D α β P Q R
    (contC0 b M m n ν c) (contCM b M m n ν c) 0 0 (contCrest b M m n ν c) hdet
  convert h using 2 with p
  dsimp only
  rw [contIntegralVec_eq_fideLinearIntegral hb (by omega : 1 ≤ M) mIdx mnIdx]

private lemma sineMatrix_mulVec_injective {M : ℕ} (hM : 1 ≤ M) :
    Function.Injective (sineMatrix M).mulVec := by
  intro x y hxy
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  have h := congr_arg (sineMatrix M).mulVec hxy
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, sineMatrix_mul_self hM, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.one_mulVec] at h
  exact smul_right_injective (Fin (M - 1) → ℝ) (by positivity : ((M : ℝ) / 2) ≠ 0) h

/-- Concrete nonsingularity witness: on `M = 4, b = 4, s = 1, e = 3` (`m = 1, n = 2`), Dirichlet
boundary matrix `D` on `(v_1, v_3)`, `P = Q = 0`, `ν = onesVec 4`, and nonzero smooth kernel
`K(x, t) = sin(π x / 2) sin(π t / 2)` (`c = Matrix.single 1 1 1`), the `5 × 5` system matrix `Φ`
has `IsUnit Φ.det`, and for every boundary datum `(α, β)` and forcing vector `R`, the
continuous-kernel FIDE collocation + Dirichlet boundary-value system admits a unique integrated
trigonometric ansatz solution. -/
theorem contFideSystem_nonsingular_witness :
    let D : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of ![![1, 0, 0, 0], ![0, 0, 1, 0]]
    let c : Matrix (Fin 3) (Fin 3) ℝ := Matrix.single (1 : Fin 3) (1 : Fin 3) 1
    let Φ := contFideMatrix 4 4 ⟨1, by decide⟩ ⟨3, by decide⟩ 1 2 D 0 0 (onesVec 4) c
    IsUnit Φ.det ∧
      ∀ (α β : ℝ) (R : Fin 3 → ℝ),
        ∃! p : ℝ × ℝ × (Fin 3 → ℝ),
          let Ve := ansatzExtVec 4 4 p.1 p.2.1 p.2.2
          let Ue := ansatzDerivExtVec 4 4 p.2.1 p.2.2
          ansatzSecondDerivVec 4 4 p.2.2 =
              R + contIntegralVec 4 4 1 2 (onesVec 4) c p.1 p.2.1 p.2.2 ∧
            D.mulVec ![Ve ⟨1, by decide⟩, Ue ⟨1, by decide⟩,
              Ve ⟨3, by decide⟩, Ue ⟨3, by decide⟩] = ![α, β] := by
  intro D c Φ
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hdet_ne : Φ.det ≠ 0 := by
    intro hdet0
    obtain ⟨Ve, hVe_ne, hΦVe⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := Φ)).mpr hdet0
    have hrhs0 : fideRhsVec 4 0 0 0 = 0 := by
      ext i
      rw [fideRhsVec_apply, Pi.zero_apply]
      split_ifs <;> simp
    have hsys : Φ.mulVec Ve = fideRhsVec 4 0 0 0 := by rw [hΦVe, hrhs0]
    have hrec_iff := (contFideSystem_iff_recovered_ansatz (b := 4) (by norm_num)
      (M := 4) (by omega) ⟨2, rfl⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ 1 2 D 0 0 0 0 0
      (onesVec 4) c Ve).mp hsys
    set aNeg1 : ℝ := Ve 0
    set a₀ : ℝ := recoverA0 4 aNeg1 (Ve (Fin.last 4))
    set B : Fin 3 → ℝ := recoverModeB 4 4 aNeg1 a₀ (interiorVec Ve)
    have hVe_rec : ansatzExtVec 4 4 aNeg1 a₀ B = Ve :=
      ansatzExtVec_recoverModeB (b := 4) (by norm_num) (M := 4) (by omega) Ve
    rcases hrec_iff with ⟨hcolloc, hbc⟩
    have hcolloc' : ansatzSecondDerivVec 4 4 B =
        contIntegralVec 4 4 1 2 (onesVec 4) c aNeg1 a₀ B := by
      have h0 : (0 : Fin 3 → ℝ) + hadamardVec 0 (interiorVec Ve) +
          hadamardVec 0 (interiorVec (ansatzDerivExtVec 4 4 a₀ B)) = 0 := by
        ext i; simp [hadamardVec_apply]
      rw [h0, zero_add] at hcolloc
      exact hcolloc
    have heta : ∀ k j : Fin 3, kernelEtaMat 4 c k j =
        if j = (1 : Fin 3) then sineMatrix 4 k 1 else 0 := by
      intro k j
      rw [kernelEtaMat_eq_sineMatrix_mul, Matrix.mul_apply]
      have hterm : ∀ i : Fin 3, sineMatrix 4 k i * c i j =
          if i = 1 then (if j = 1 then sineMatrix 4 k 1 else 0) else 0 := by
        intro i
        by_cases hi : i = 1
        · subst hi
          by_cases hj : j = 1
          · subst hj; simp [c]
          · simp [c, hj, Ne.symm hj]
        · have hi' : (1 : Fin 3) ≠ i := fun h ↦ hi h.symm
          simp only [c, Matrix.single_apply, hi', hi, false_and, ite_false, mul_zero]
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    let Ival : ℝ :=
      aNeg1 * ((4 : ℝ) / Real.pi) * (contWeightNeg1 4 1 2 1 / 2) +
        a₀ * ((4 : ℝ) / Real.pi) * (contWeightZero 4 4 1 2 1 / 2) -
        ((4 : ℝ) ^ 3 / (2 * Real.pi ^ 3)) * ∑ l : Fin 3, contWeightMat 4 1 2 1 l * B l
    have hI_eq :
        contIntegralVec 4 4 1 2 (onesVec 4) c aNeg1 a₀ B =
          (sineMatrix 4).mulVec (Pi.single (1 : Fin 3) Ival) := by
      rw [contIntegralVec_eq_mode_form (by norm_num : (4 : ℝ) ≠ 0) (by omega : 1 ≤ 4)]
      ext k
      simp only [hadamardVec_apply, onesVec_apply, one_mul, Pi.sub_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      have hhat : ∀ w : Fin 3 → ℝ,
          (kernelEtaHatMat 4 c).mulVec w k = sineMatrix 4 k 1 * (w 1 / 2) := by
        intro w
        rw [Matrix.mulVec, dotProduct]
        have ht : ∀ j : Fin 3, kernelEtaHatMat 4 c k j * w j =
            if j = 1 then sineMatrix 4 k 1 * (w 1 / 2) else 0 := by
          intro j
          rw [kernelEtaHatMat_eq_div, heta]
          by_cases hj : j = 1
          · subst hj; norm_num; ring
          · simp [hj]
        simp_rw [ht, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hW : (kernelEtaMat 4 c * contWeightMat 4 1 2).mulVec B k =
          sineMatrix 4 k 1 * ∑ l : Fin 3, contWeightMat 4 1 2 1 l * B l := by
        rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Matrix.mul_apply]
        simp_rw [heta, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        ring
      have hrhs_s : (sineMatrix 4).mulVec (Pi.single (1 : Fin 3) Ival) k =
          sineMatrix 4 k 1 * Ival := by
        rw [Matrix.mulVec, dotProduct]
        have ht : ∀ j : Fin 3, sineMatrix 4 k j * (Pi.single (1 : Fin 3) Ival : Fin 3 → ℝ) j =
            if j = 1 then sineMatrix 4 k 1 * Ival else 0 := by
          intro j
          by_cases hj : j = 1
          · subst hj; simp
          · simp [hj]
        simp_rw [ht, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hhat, hhat, hW, hrhs_s]; dsimp only [Ival]; ring
    set I₀ : ℝ := Ival with hI_val
    rw [ansatzSecondDerivVec_eq_sineMatrix_mulVec (by norm_num) (by omega), hI_eq] at hcolloc'
    have hB_single : B = Pi.single (1 : Fin 3) I₀ := sineMatrix_mulVec_injective (by omega) hcolloc'
    have hB0 : B 0 = 0 := by
      rw [hB_single]; exact Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1) I₀
    have hB2 : B 2 = 0 := by
      rw [hB_single]; exact Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1) I₀
    have hB1 : B 1 = I₀ := by rw [hB_single, Pi.single_eq_same]
    have hbc1 : Ve ⟨1, by decide⟩ = 0 := by
      have h0 := congr_fun hbc 0
      simpa [D, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using h0
    have hbc3 : Ve ⟨3, by decide⟩ = 0 := by
      have h1 := congr_fun hbc 1
      simpa [D, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using h1
    have hv1 : aNeg1 + a₀ - (4 / Real.pi ^ 2) * I₀ = 0 := by
      have hv := congr_fun hVe_rec ⟨1, by decide⟩
      rw [hbc1, ansatzExtVec_apply, ansatzV_apply, Fin.sum_univ_three] at hv
      have hnode1 : collocNode 4 4 1 = 1 := by rw [collocNode_apply]; norm_num
      have hsin1 : Real.sin (((1 + 1 : ℕ) : ℝ) * Real.pi * 1 / 4) = 1 := by
        rw [show ((1 + 1 : ℕ) : ℝ) * Real.pi * 1 / 4 = Real.pi / 2 by push_cast; ring,
          Real.sin_pi_div_two]
      change aNeg1 + a₀ * collocNode 4 4 1 - ((4 : ℝ) / Real.pi) ^ 2 * _ = 0 at hv
      rw [hnode1, hB0, hB2, hB1] at hv
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hsin1] at hv
      norm_num at hv
      linear_combination hv
    have hv3 : aNeg1 + 3 * a₀ + (4 / Real.pi ^ 2) * I₀ = 0 := by
      have hv := congr_fun hVe_rec ⟨3, by decide⟩
      rw [hbc3, ansatzExtVec_apply, ansatzV_apply, Fin.sum_univ_three] at hv
      have hnode3 : collocNode 4 4 3 = 3 := by rw [collocNode_apply]; norm_num
      have hsin3 : Real.sin (((1 + 1 : ℕ) : ℝ) * Real.pi * 3 / 4) = -1 := by
        rw [show ((1 + 1 : ℕ) : ℝ) * Real.pi * 3 / 4 = 3 * Real.pi / 2 by push_cast; ring,
          sin_three_pi_div_two]
      change aNeg1 + a₀ * collocNode 4 4 3 - ((4 : ℝ) / Real.pi) ^ 2 * _ = 0 at hv
      rw [hnode3, hB0, hB2, hB1] at hv
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hsin3] at hv
      norm_num at hv
      linear_combination hv
    have hwNeg1 : contWeightNeg1 4 1 2 1 = 0 := by
      rw [contWeightNeg1_apply]
      simp only [Fin.val_one]
      rw [show 2 * Real.pi * ((1 + 1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) / (2 * ((4 : ℕ) : ℝ)) =
            Real.pi / 2 by push_cast; ring,
          show 2 * Real.pi * ((1 + 1 : ℕ) : ℝ) * ((1 + 2 : ℕ) : ℝ) / (2 * ((4 : ℕ) : ℝ)) =
            3 * Real.pi / 2 by push_cast; ring,
          Real.cos_pi_div_two, cos_three_pi_div_two, sub_self]
    have hwZero : contWeightZero 4 4 1 2 1 = -(4 / Real.pi) := by
      rw [contWeightZero_apply]
      simp only [Fin.val_one]
      rw [show 2 * Real.pi * ((1 + 1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) / (2 * ((4 : ℕ) : ℝ)) =
            Real.pi / 2 by push_cast; ring,
          show 2 * Real.pi * ((1 + 1 : ℕ) : ℝ) * ((1 + 2 : ℕ) : ℝ) / (2 * ((4 : ℕ) : ℝ)) =
            3 * Real.pi / 2 by push_cast; ring,
          Real.cos_pi_div_two, cos_three_pi_div_two, Real.sin_pi_div_two, sin_three_pi_div_two]
      push_cast; field_simp; ring
    have hwMat : contWeightMat 4 1 2 1 1 = Real.pi / 8 := by
      rw [contWeightMat_apply]
      simp only [ne_eq, not_true_eq_false, ite_false, Fin.val_one]
      rw [show 2 * Real.pi * ((1 + 1 + 2 : ℕ) : ℝ) * ((1 + 2 : ℕ) : ℝ) / (2 * ((4 : ℕ) : ℝ)) =
            ((3 : ℕ) : ℝ) * Real.pi by push_cast; ring,
          show 2 * Real.pi * ((1 + 1 + 2 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) / (2 * ((4 : ℕ) : ℝ)) =
            Real.pi by push_cast; ring,
          Real.sin_nat_mul_pi, Real.sin_pi]
      push_cast; ring
    have hsumB : (∑ l : Fin 3, contWeightMat 4 1 2 1 l * B l) = (Real.pi / 8) * I₀ := by
      rw [Fin.sum_univ_three, hB0, hB2, hB1, hwMat]; ring
    dsimp only [Ival] at hI_val
    rw [hwNeg1, hwZero, hsumB] at hI_val
    have ha0_eq : a₀ = -(4 / Real.pi ^ 2) * I₀ := by linarith
    have haNeg1_eq : aNeg1 = (8 / Real.pi ^ 2) * I₀ := by linear_combination hv1 - ha0_eq
    have hI0_eq : I₀ * (Real.pi ^ 4 + 4 * Real.pi ^ 2 - 32) = 0 := by
      rw [ha0_eq] at hI_val
      have hclear : I₀ * Real.pi ^ 4 = (32 - 4 * Real.pi ^ 2) * I₀ := by
        have h := congr_arg (· * Real.pi ^ 4) hI_val
        field_simp at h
        linarith
      linarith
    have hfac_pos : 0 < Real.pi ^ 4 + 4 * Real.pi ^ 2 - 32 := by
      have h3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have h9 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
      nlinarith
    have hI0 : I₀ = 0 := (mul_eq_zero.mp hI0_eq).resolve_right (ne_of_gt hfac_pos)
    have ha0_0 : a₀ = 0 := by rw [ha0_eq, hI0, mul_zero]
    have haNeg1_0 : aNeg1 = 0 := by rw [haNeg1_eq, hI0, mul_zero]
    have hB_0 : B = 0 := by rw [hB_single, hI0, Pi.single_zero]
    have hVe0 : Ve = 0 := by
      rw [← hVe_rec, haNeg1_0, ha0_0, hB_0]
      ext i
      simp [ansatzExtVec_apply]
    exact hVe_ne hVe0
  have hdet : IsUnit Φ.det := isUnit_iff_ne_zero.mpr hdet_ne
  refine ⟨hdet, fun α β R ↦ ?_⟩
  have huniq := contFideSystem_existsUnique_of_isUnit_det (b := 4) (by norm_num) (M := 4)
    (by omega) ⟨2, rfl⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ 1 2 D α β 0 0 R (onesVec 4) c hdet
  convert huniq using 2 with p
  dsimp only
  have h0 : R + hadamardVec 0 (interiorVec (ansatzExtVec 4 4 p.1 p.2.1 p.2.2)) +
      hadamardVec 0 (interiorVec (ansatzDerivExtVec 4 4 p.2.1 p.2.2)) = R := by
    ext i; simp [hadamardVec_apply]
  rw [h0]

end Papers.arxiv_2508_09413
