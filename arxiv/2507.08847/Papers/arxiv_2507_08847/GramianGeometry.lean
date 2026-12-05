module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel R. de Andrade Silva, "From
   Controllability to Information: A Unified Analysis via Gramian, Minimum Energy, Fisher
   Information Matrix and Entropy", arXiv:2507.08847, https://arxiv.org/abs/2507.08847. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Asymptotic.WaldWilks.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2507_08847.ControllabilityGramian

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gramian Geometry, Undamped Oscillator Divergence, and Reachable Ellipsoid Volume

This module formalizes the geometric and finite-horizon controllability Gramian results of
Sections 3, 3.1, 3.2, 4.2, 5.2, and 5.3 of Gabriel R. de Andrade Silva, *From Controllability to
Information: A Unified Analysis via Gramian, Minimum Energy, Fisher Information Matrix and Entropy*
(`arXiv:2507.08847`).

## Main declarations

- `isSymm_continuousControllabilityGramian`, `posSemidef_continuousControllabilityGramian`,
  `posDef_continuousControllabilityGramian_iff_isControllable`,
  `existsUnique_lyapunov_of_isHurwitzStable`, `infiniteControllabilityGramian_lyapunov_properties`,
  `posDef_continuousControllabilityGramian_oscillator`, `oscillator_finiteHorizon_minEnergy`,
  `exists_minEnergy_steering_witness`: finite- and infinite-horizon Gramian properties, Lyapunov
  uniqueness, oscillator minimum-energy instantiation, and non-vacuity.
- `not_isHurwitzStable_oscillatorA_zero`, `exp_smul_oscillatorA_zero`,
  `continuousControllabilityGramian_oscillator_zero_apply`,
  `tendsto_continuousControllabilityGramian_oscillator_zero_one_one_atTop`,
  `not_tendsto_continuousControllabilityGramian_oscillator_zero`,
  `tendsto_timeAveraged_continuousControllabilityGramian_oscillator_zero`: closed-form matrix
  exponential and finite-horizon Gramian for the undamped oscillator ($\zeta = 0$), divergence as
  $T \to \infty$, and Cesàro time-averaged limit `undampedOscillatorGramian`.
- `unitEnergyEllipsoid`, `volume_unitEnergyEllipsoid`,
  `volume_unitEnergyEllipsoid_dampedOscillator`, `volume_unitEnergyEllipsoid_undampedOscillator`:
  Lebesgue volume $\mathrm{vol}(\{x \mid x^T W^{-1} x \le 1\}) = \sqrt{\det W}\,\mathrm{vol}(B_1)$
  of the unit-energy reachable ellipsoid.
- `oscillatorMinControlEnergy_unitSphere_max_attained`,
  `oscillatorMinControlEnergy_unitSphere_min_attained`,
  `oscillatorMinControlEnergy_unitCircle_average`,
  `oscillatorMinControlEnergy_unitCircle_average_eq_half_trace`: unit-sphere extremum attainment
  and harmonic-mean / half-trace average energy on the unit circle.
- `det_dampedOscillatorGramian_lt_undamped_iff`: exact determinant comparison threshold
  $\det(W_c) < \det(W_c(\zeta = 0)) \iff 1 < 4\zeta\omega_n$.

## Source correspondence

- Section 3 & Section 3.1: finite-horizon symmetry/definiteness, Hurwitz Lyapunov uniqueness,
  and finite-horizon minimum-energy instantiation for the oscillator.
- Section 3.2 & Equation (16): undamped matrix exponential, finite-horizon Gramian divergence
  as $T \to \infty$, and time-averaged limit $(2/T) W_T \to W_c(\zeta = 0)$.
- Section 4.2 & Section 5.2: unit-energy reachable ellipsoid volume proportional to
  $\sqrt{\det W_c}$, unit-sphere extremum attainment, and harmonic-mean average energy.
- Section 5.3: exact determinant comparison threshold between damped and undamped Gramians.

## Formalization Notes

- Section 5.3 remarks without qualification that for a given $\omega_n > 0$ the undamped Gramian
  determinant $1/\omega_n^2$ is larger than the damped determinant $1/(16\zeta^2\omega_n^4)$.
  Theorem `det_dampedOscillatorGramian_lt_undamped_iff` establishes the exact threshold
  $1 < 4\zeta\omega_n$.
-/

namespace Papers.arxiv_2507_08847

open scoped Matrix Matrix.Norms.L2Operator

public section

section GeneralGramian

/-- The finite-horizon controllability Gramian $W_T(A, B)$ is symmetric for every horizon $T$. -/
theorem isSymm_continuousControllabilityGramian {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (T : ℝ) :
    (Matrix.continuousControllabilityGramian A B T).IsSymm :=
  Matrix.isSymm_continuousControllabilityGramian A B T

/-- The finite-horizon controllability Gramian $W_T(A, B)$ is positive semidefinite for
$T \ge 0$. -/
theorem posSemidef_continuousControllabilityGramian {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) {T : ℝ} (hT : 0 ≤ T) :
    (Matrix.continuousControllabilityGramian A B T).PosSemidef :=
  Matrix.posSemidef_continuousControllabilityGramian A B hT

/-- For any positive horizon $T > 0$, the finite-horizon controllability Gramian $W_T(A, B)$ is
positive definite if and only if $(A, B)$ is Kalman controllable. -/
theorem posDef_continuousControllabilityGramian_iff_isControllable {n m : Type*} [Fintype n]
    [DecidableEq n] [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) {T : ℝ} (hT : 0 < T) :
    (Matrix.continuousControllabilityGramian A B T).PosDef ↔ A.IsControllable B :=
  Matrix.posDef_continuousControllabilityGramian_iff A B hT

/-- For a Hurwitz-stable matrix $A$, the continuous-time controllability Lyapunov equation
$A W + W A^T = -B B^T$ admits a unique solution in `Matrix n n ℝ`. -/
theorem existsUnique_lyapunov_of_isHurwitzStable {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (B : Matrix n m ℝ) :
    ∃! W : Matrix n n ℝ, A * W + W * Aᵀ = -(B * Bᵀ) :=
  hA.existsUnique_mul_add_mul_transpose_eq_neg_mul_transpose B

/-- For a Hurwitz-stable matrix $A$, the unique Lyapunov solution is
`Matrix.infiniteControllabilityGramian A B`, which is symmetric, positive semidefinite, and
positive definite if and only if $(A, B)$ is controllable. -/
theorem infiniteControllabilityGramian_lyapunov_properties {n m : Type*} [Fintype n]
    [DecidableEq n] [Fintype m] {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (B : Matrix n m ℝ) :
    (A * Matrix.infiniteControllabilityGramian A B +
        Matrix.infiniteControllabilityGramian A B * Aᵀ = -(B * Bᵀ)) ∧
      (Matrix.infiniteControllabilityGramian A B).IsSymm ∧
      (Matrix.infiniteControllabilityGramian A B).PosSemidef ∧
      ((Matrix.infiniteControllabilityGramian A B).PosDef ↔ A.IsControllable B) :=
  ⟨hA.mul_infiniteControllabilityGramian_add_mul_transpose B,
    Matrix.isSymm_infiniteControllabilityGramian A B,
    Matrix.posSemidef_infiniteControllabilityGramian A B,
    hA.posDef_infiniteControllabilityGramian_iff B⟩

/-- For any parameters $\omega_n, \zeta \in \mathbb{R}$ and any horizon $T > 0$, the finite-horizon
controllability Gramian of the harmonic oscillator is positive definite. -/
theorem posDef_continuousControllabilityGramian_oscillator (ω_n ζ : ℝ) {T : ℝ} (hT : 0 < T) :
    (Matrix.continuousControllabilityGramian (oscillatorA ω_n ζ) oscillatorB T).PosDef :=
  (isControllable_oscillator ω_n ζ).posDef_continuousControllabilityGramian hT

/-- Finite-horizon minimum-energy steering theorem instantiated for the harmonic oscillator
`(oscillatorA ω_n ζ, oscillatorB)` at any positive horizon $T > 0$. -/
theorem oscillator_finiteHorizon_minEnergy (ω_n ζ : ℝ) {T : ℝ} (hT : 0 < T)
    (x_f : Fin 2 → ℝ) :
    Matrix.linearVariationOfConstants (oscillatorA ω_n ζ)
        (fun t ↦ oscillatorB *ᵥ minEnergyControl (oscillatorA ω_n ζ) oscillatorB T x_f t)
        0 0 T = x_f ∧
      ∫ t in (0 : ℝ)..T,
          minEnergyControl (oscillatorA ω_n ζ) oscillatorB T x_f t ⬝ᵥ
            minEnergyControl (oscillatorA ω_n ζ) oscillatorB T x_f t =
        x_f ⬝ᵥ ((Matrix.continuousControllabilityGramian (oscillatorA ω_n ζ) oscillatorB T)⁻¹ *ᵥ
          x_f) ∧
      ∀ u : ℝ → Fin 1 → ℝ, ContinuousOn u (Set.Icc 0 T) →
        Matrix.linearVariationOfConstants (oscillatorA ω_n ζ)
          (fun t ↦ oscillatorB *ᵥ u t) 0 0 T = x_f →
        x_f ⬝ᵥ ((Matrix.continuousControllabilityGramian (oscillatorA ω_n ζ) oscillatorB T)⁻¹ *ᵥ
          x_f) ≤ ∫ t in (0 : ℝ)..T, u t ⬝ᵥ u t := by
  have hW := posDef_continuousControllabilityGramian_oscillator ω_n ζ hT
  exact ⟨linearVariationOfConstants_minEnergyControl hW x_f,
    energy_minEnergyControl hW x_f,
    fun u hu hsteer ↦ minEnergy_le_energy_of_steers hT.le hW x_f hu hsteer⟩

private lemma continuous_minEnergyControl {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (T : ℝ) (x_f : n → ℝ) :
    Continuous (minEnergyControl A B T x_f) := by
  have hfun : minEnergyControl A B T x_f =
      fun t : ℝ ↦ Bᵀ *ᵥ (NormedSpace.exp ((T - t) • Aᵀ) *ᵥ
        ((Matrix.continuousControllabilityGramian A B T)⁻¹ *ᵥ x_f)) := by
    ext t i
    rw [minEnergyControl_def]
  rw [hfun]
  have hexp : Continuous fun t : ℝ ↦ NormedSpace.exp ((T - t) • Aᵀ) :=
    (continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_exp_smul_const Aᵀ s).continuousAt).comp
      (continuous_const.sub continuous_id)
  set η : n → ℝ := (Matrix.continuousControllabilityGramian A B T)⁻¹ *ᵥ x_f
  have hmulVec : Continuous fun M : Matrix n n ℝ ↦ M *ᵥ η := by
    refine continuous_pi fun j ↦ ?_
    change Continuous fun M : Matrix n n ℝ ↦ ∑ k : n, M j k * η k
    fun_prop
  have hB : Continuous fun v : n → ℝ ↦ Bᵀ *ᵥ v := by
    refine continuous_pi fun i ↦ ?_
    change Continuous fun v : n → ℝ ↦ ∑ j : n, Bᵀ i j * v j
    fun_prop
  exact hB.comp (hmulVec.comp hexp)

/-- Concrete non-degenerate joint-hypothesis witness for `minEnergy_le_energy_of_steers` at
$\omega_n = 1$, $\zeta = 1$, $T = 1$, and $x_f = [1, 0]^T$. -/
theorem exists_minEnergy_steering_witness :
    ∃ (ω_n ζ T : ℝ) (x_f : Fin 2 → ℝ) (u : ℝ → Fin 1 → ℝ),
      0 < T ∧
      (Matrix.continuousControllabilityGramian (oscillatorA ω_n ζ) oscillatorB T).PosDef ∧
      ContinuousOn u (Set.Icc 0 T) ∧
      Matrix.linearVariationOfConstants (oscillatorA ω_n ζ)
        (fun t ↦ oscillatorB *ᵥ u t) 0 0 T = x_f ∧
      x_f ≠ 0 ∧
      x_f ⬝ᵥ ((Matrix.continuousControllabilityGramian (oscillatorA ω_n ζ) oscillatorB T)⁻¹ *ᵥ
        x_f) = ∫ t in (0 : ℝ)..T, u t ⬝ᵥ u t := by
  refine ⟨1, 1, 1, stateVec 1 0,
    minEnergyControl (oscillatorA 1 1) oscillatorB 1 (stateVec 1 0),
    zero_lt_one,
    posDef_continuousControllabilityGramian_oscillator 1 1 zero_lt_one,
    (continuous_minEnergyControl _ _ _ _).continuousOn,
    (oscillator_finiteHorizon_minEnergy 1 1 zero_lt_one (stateVec 1 0)).1,
    ?_,
    (oscillator_finiteHorizon_minEnergy 1 1 zero_lt_one (stateVec 1 0)).2.1.symm⟩
  intro h
  have h0 := congrFun h 0
  simp at h0

end GeneralGramian

section UndampedOscillator

/-- For $\zeta = 0$, the harmonic oscillator dynamics matrix `oscillatorA ω_n 0` is never
Hurwitz-stable. -/
theorem not_isHurwitzStable_oscillatorA_zero (ω_n : ℝ) :
    ¬ (oscillatorA ω_n 0).IsHurwitzStable := by
  rw [isHurwitzStable_oscillatorA_iff]
  simp

private noncomputable def undampedFlow (ω_n t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then Real.cos (ω_n * t) else Real.sin (ω_n * t) / ω_n)
    else (if j = 0 then -ω_n * Real.sin (ω_n * t) else Real.cos (ω_n * t))

private lemma undampedFlow_zero_zero (ω_n t : ℝ) :
    undampedFlow ω_n t 0 0 = Real.cos (ω_n * t) := rfl

private lemma undampedFlow_zero_one (ω_n t : ℝ) :
    undampedFlow ω_n t 0 1 = Real.sin (ω_n * t) / ω_n := rfl

private lemma undampedFlow_one_zero (ω_n t : ℝ) :
    undampedFlow ω_n t 1 0 = -ω_n * Real.sin (ω_n * t) := rfl

private lemma undampedFlow_one_one (ω_n t : ℝ) :
    undampedFlow ω_n t 1 1 = Real.cos (ω_n * t) := rfl

private lemma undampedFlow_zero (ω_n : ℝ) : undampedFlow ω_n 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [undampedFlow]

private lemma hasDerivAt_matrix_of_entries
    {F : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {F' : Matrix (Fin 2) (Fin 2) ℝ} {t : ℝ}
    (h : ∀ i j, HasDerivAt (fun s ↦ F s i j) (F' i j) t) :
    HasDerivAt F F' t := by
  have hF : F = fun s ↦ ∑ i : Fin 2, ∑ j : Fin 2, F s i j • Matrix.single i j (1 : ℝ) := by
    ext s a b
    conv_lhs => rw [Matrix.matrix_eq_sum_single (F s)]
    simp [Matrix.smul_single]
  have hF' : F' = ∑ i : Fin 2, ∑ j : Fin 2, F' i j • Matrix.single i j (1 : ℝ) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single F']
    simp [Matrix.smul_single]
  rw [hF, hF']
  refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ ?_
  exact (h i j).smul_const (Matrix.single i j (1 : ℝ))

private lemma hasDerivAt_undampedFlow {ω_n : ℝ} (hω : ω_n ≠ 0) (t : ℝ) :
    HasDerivAt (undampedFlow ω_n) (oscillatorA ω_n 0 * undampedFlow ω_n t) t := by
  refine hasDerivAt_matrix_of_entries fun i j ↦ ?_
  have hmul : HasDerivAt (fun s : ℝ ↦ ω_n * s) ω_n t := by
    simpa using (hasDerivAt_id t).const_mul ω_n
  have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (ω_n * s)) (-Real.sin (ω_n * t) * ω_n) t :=
    (Real.hasDerivAt_cos (ω_n * t)).comp t hmul
  have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (ω_n * s)) (Real.cos (ω_n * t) * ω_n) t :=
    (Real.hasDerivAt_sin (ω_n * t)).comp t hmul
  match i, j with
  | 0, 0 =>
    simp only [undampedFlow_zero_zero, Matrix.mul_apply, Fin.sum_univ_two, oscillatorA_zero_zero,
      oscillatorA_zero_one, undampedFlow_one_zero, zero_mul, one_mul, zero_add]
    convert hcos using 1
    ring
  | 0, 1 =>
    simp only [undampedFlow_zero_one, Matrix.mul_apply, Fin.sum_univ_two, oscillatorA_zero_zero,
      oscillatorA_zero_one, undampedFlow_one_one, zero_mul, one_mul, zero_add]
    convert hsin.div_const ω_n using 1
    field_simp [hω]
  | 1, 0 =>
    simp only [undampedFlow_one_zero, Matrix.mul_apply, Fin.sum_univ_two, oscillatorA_one_zero,
      oscillatorA_one_one, undampedFlow_zero_zero, mul_zero, zero_mul, add_zero]
    convert hsin.const_mul (-ω_n) using 1
    ring
  | 1, 1 =>
    simp only [undampedFlow_one_one, Matrix.mul_apply, Fin.sum_univ_two, oscillatorA_one_zero,
      oscillatorA_one_one, undampedFlow_zero_one, mul_zero, zero_mul, add_zero]
    convert hcos using 1
    field_simp [hω]

/-- Closed-form matrix exponential of the undamped harmonic oscillator ($\zeta = 0$,
$\omega_n \neq 0$):
$$e^{t A(\omega_n, 0)} = \begin{bmatrix} \cos(\omega_n t) & \frac{\sin(\omega_n t)}{\omega_n} \\
-\omega_n \sin(\omega_n t) & \cos(\omega_n t) \end{bmatrix}.$$ -/
theorem exp_smul_oscillatorA_zero {ω_n : ℝ} (hω : ω_n ≠ 0) (t : ℝ) :
    NormedSpace.exp (t • oscillatorA ω_n 0) =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then Real.cos (ω_n * t) else Real.sin (ω_n * t) / ω_n)
        else (if j = 0 then -ω_n * Real.sin (ω_n * t) else Real.cos (ω_n * t)) := by
  change NormedSpace.exp (t • oscillatorA ω_n 0) = undampedFlow ω_n t
  set A := oscillatorA ω_n 0
  let g : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦ NormedSpace.exp ((-s) • A) * undampedFlow ω_n s
  have hderiv : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦ by
    have hexp : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp ((-r) • A))
        (-(NormedSpace.exp ((-s) • A) * A)) s := by
      have h1 : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • A))
          (NormedSpace.exp ((-s) • A) * A) (-s) := by
        simpa [Algebra.commutes] using hasDerivAt_exp_smul_const A (-s)
      have h2 : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp ((-r) • A))
          ((-1 : ℝ) • (NormedSpace.exp ((-s) • A) * A)) s :=
        h1.scomp s (hasDerivAt_neg s)
      simpa using h2
    have hflow : HasDerivAt (undampedFlow ω_n) (A * undampedFlow ω_n s) s :=
      hasDerivAt_undampedFlow hω s
    convert hexp.mul hflow using 1
    simp [Matrix.mul_assoc]
  have hconst : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt) (fun s ↦ (hderiv s).deriv) t 0
  have hgt : NormedSpace.exp ((-t) • A) * undampedFlow ω_n t = 1 :=
    hconst.trans (by simp [g, undampedFlow_zero])
  have hcomm : Commute (t • A) ((-t) • A) := ((Commute.refl A).smul_left t).smul_right (-t)
  calc
    NormedSpace.exp (t • A)
        = NormedSpace.exp (t • A) * (NormedSpace.exp ((-t) • A) * undampedFlow ω_n t) := by
            rw [hgt, mul_one]
    _ = (NormedSpace.exp (t • A) * NormedSpace.exp ((-t) • A)) * undampedFlow ω_n t := by
          rw [Matrix.mul_assoc]
    _ = NormedSpace.exp (t • A + (-t) • A) * undampedFlow ω_n t := by
          rw [← Matrix.exp_add_of_commute (t • A) ((-t) • A) hcomm]
    _ = undampedFlow ω_n t := by
          rw [← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero, one_mul]

private lemma gramianIntegrand_oscillator_zero {ω_n : ℝ} (hω : ω_n ≠ 0) (v : ℝ) :
    (NormedSpace.exp (v • oscillatorA ω_n 0) * (oscillatorB * oscillatorBᵀ) *
        NormedSpace.exp (v • (oscillatorA ω_n 0)ᵀ)) =
      Matrix.of fun i j ↦
        if i = 0 then
          (if j = 0 then (Real.sin (ω_n * v) / ω_n) ^ 2
           else Real.sin (ω_n * v) * Real.cos (ω_n * v) / ω_n)
        else
          (if j = 0 then Real.sin (ω_n * v) * Real.cos (ω_n * v) / ω_n
           else (Real.cos (ω_n * v)) ^ 2) := by
  have htrans : NormedSpace.exp (v • (oscillatorA ω_n 0)ᵀ) =
      (NormedSpace.exp (v • oscillatorA ω_n 0))ᵀ := by
    rw [← Matrix.transpose_smul, Matrix.exp_transpose]
  rw [htrans, exp_smul_oscillatorA_zero hω v]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] <;> ring

private lemma cos_two_mul_eq_one_sub_two_sin_sq (x : ℝ) :
    Real.cos (2 * x) = 1 - 2 * Real.sin x ^ 2 := by
  rw [Real.cos_two_mul']
  linarith [Real.sin_sq_add_cos_sq x]

/-- Entry $(0, 0)$ of the finite-horizon controllability Gramian for the undamped harmonic
oscillator ($\zeta = 0$, $\omega_n \neq 0$). -/
theorem continuousControllabilityGramian_oscillator_zero_zero_zero {ω_n : ℝ} (hω : ω_n ≠ 0)
    (T : ℝ) :
    Matrix.continuousControllabilityGramian (oscillatorA ω_n 0) oscillatorB T 0 0 =
      (1 / ω_n ^ 2) * (T / 2 - Real.sin (2 * ω_n * T) / (4 * ω_n)) := by
  rw [Matrix.continuousControllabilityGramian_apply]
  have hcongr :
      (fun v : ℝ ↦ (NormedSpace.exp (v • oscillatorA ω_n 0) * (oscillatorB * oscillatorBᵀ) *
        NormedSpace.exp (v • (oscillatorA ω_n 0)ᵀ)) 0 0) =
      fun v : ℝ ↦ (Real.sin (ω_n * v) / ω_n) ^ 2 := by
    ext v; rw [gramianIntegrand_oscillator_zero hω v]; simp
  rw [hcongr]
  let F : ℝ → ℝ := fun v ↦ (1 / ω_n ^ 2) * (v / 2 - Real.sin (2 * ω_n * v) / (4 * ω_n))
  have hderiv : ∀ v ∈ Set.uIcc (0 : ℝ) T, HasDerivAt F ((Real.sin (ω_n * v) / ω_n) ^ 2) v := by
    intro v _
    have hmul : HasDerivAt (fun s : ℝ ↦ 2 * ω_n * s) (2 * ω_n) v := by
      simpa using (hasDerivAt_id v).const_mul (2 * ω_n)
    have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * ω_n * s))
        (Real.cos (2 * ω_n * v) * (2 * ω_n)) v :=
      (Real.hasDerivAt_sin (2 * ω_n * v)).comp v hmul
    have hF : HasDerivAt F
        ((1 / ω_n ^ 2) * (1 / 2 - (Real.cos (2 * ω_n * v) * (2 * ω_n)) / (4 * ω_n))) v :=
      (((hasDerivAt_id v).div_const 2).sub (hsin.div_const (4 * ω_n))).const_mul (1 / ω_n ^ 2)
    convert hF using 1
    have harg : 2 * ω_n * v = 2 * (ω_n * v) := by ring
    rw [harg, cos_two_mul_eq_one_sub_two_sin_sq]
    field_simp [hω]
    ring
  have hint : IntervalIntegrable (fun v : ℝ ↦ (Real.sin (ω_n * v) / ω_n) ^ 2)
      MeasureTheory.volume 0 T := Continuous.intervalIntegrable (by fun_prop) 0 T
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [F]

/-- Entry $(0, 1)$ of the finite-horizon controllability Gramian for the undamped harmonic
oscillator ($\zeta = 0$, $\omega_n \neq 0$). -/
theorem continuousControllabilityGramian_oscillator_zero_zero_one {ω_n : ℝ} (hω : ω_n ≠ 0)
    (T : ℝ) :
    Matrix.continuousControllabilityGramian (oscillatorA ω_n 0) oscillatorB T 0 1 =
      (Real.sin (ω_n * T)) ^ 2 / (2 * ω_n ^ 2) := by
  rw [Matrix.continuousControllabilityGramian_apply]
  have hcongr :
      (fun v : ℝ ↦ (NormedSpace.exp (v • oscillatorA ω_n 0) * (oscillatorB * oscillatorBᵀ) *
        NormedSpace.exp (v • (oscillatorA ω_n 0)ᵀ)) 0 1) =
      fun v : ℝ ↦ Real.sin (ω_n * v) * Real.cos (ω_n * v) / ω_n := by
    ext v; rw [gramianIntegrand_oscillator_zero hω v]; simp
  rw [hcongr]
  let F : ℝ → ℝ := fun v ↦ (Real.sin (ω_n * v)) ^ 2 / (2 * ω_n ^ 2)
  have hderiv : ∀ v ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt F (Real.sin (ω_n * v) * Real.cos (ω_n * v) / ω_n) v := by
    intro v _
    have hmul : HasDerivAt (fun s : ℝ ↦ ω_n * s) ω_n v := by
      simpa using (hasDerivAt_id v).const_mul ω_n
    have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (ω_n * s)) (Real.cos (ω_n * v) * ω_n) v :=
      (Real.hasDerivAt_sin (ω_n * v)).comp v hmul
    have hF : HasDerivAt F
        ((2 * Real.sin (ω_n * v) ^ (2 - 1) * (Real.cos (ω_n * v) * ω_n)) / (2 * ω_n ^ 2)) v :=
      (hsin.pow 2).div_const (2 * ω_n ^ 2)
    convert hF using 1
    field_simp [hω]
    ring
  have hint : IntervalIntegrable (fun v : ℝ ↦ Real.sin (ω_n * v) * Real.cos (ω_n * v) / ω_n)
      MeasureTheory.volume 0 T := Continuous.intervalIntegrable (by fun_prop) 0 T
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [F]

/-- Entry $(1, 0)$ of the finite-horizon controllability Gramian for the undamped harmonic
oscillator ($\zeta = 0$, $\omega_n \neq 0$). -/
theorem continuousControllabilityGramian_oscillator_zero_one_zero {ω_n : ℝ} (hω : ω_n ≠ 0)
    (T : ℝ) :
    Matrix.continuousControllabilityGramian (oscillatorA ω_n 0) oscillatorB T 1 0 =
      (Real.sin (ω_n * T)) ^ 2 / (2 * ω_n ^ 2) := by
  have hsymm := isSymm_continuousControllabilityGramian (oscillatorA ω_n 0) oscillatorB T
  have h10 : Matrix.continuousControllabilityGramian (oscillatorA ω_n 0) oscillatorB T 1 0 =
      Matrix.continuousControllabilityGramian (oscillatorA ω_n 0) oscillatorB T 0 1 := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hsymm.eq 0) 1
  rw [h10, continuousControllabilityGramian_oscillator_zero_zero_one hω T]

/-- Entry $(1, 1)$ of the finite-horizon controllability Gramian for the undamped harmonic
oscillator ($\zeta = 0$, $\omega_n \neq 0$). -/
theorem continuousControllabilityGramian_oscillator_zero_one_one {ω_n : ℝ} (hω : ω_n ≠ 0)
    (T : ℝ) :
    Matrix.continuousControllabilityGramian (oscillatorA ω_n 0) oscillatorB T 1 1 =
      T / 2 + Real.sin (2 * ω_n * T) / (4 * ω_n) := by
  rw [Matrix.continuousControllabilityGramian_apply]
  have hcongr :
      (fun v : ℝ ↦ (NormedSpace.exp (v • oscillatorA ω_n 0) * (oscillatorB * oscillatorBᵀ) *
        NormedSpace.exp (v • (oscillatorA ω_n 0)ᵀ)) 1 1) =
      fun v : ℝ ↦ (Real.cos (ω_n * v)) ^ 2 := by
    ext v; rw [gramianIntegrand_oscillator_zero hω v]; simp
  rw [hcongr]
  let F : ℝ → ℝ := fun v ↦ v / 2 + Real.sin (2 * ω_n * v) / (4 * ω_n)
  have hderiv : ∀ v ∈ Set.uIcc (0 : ℝ) T, HasDerivAt F ((Real.cos (ω_n * v)) ^ 2) v := by
    intro v _
    have hmul : HasDerivAt (fun s : ℝ ↦ 2 * ω_n * s) (2 * ω_n) v := by
      simpa using (hasDerivAt_id v).const_mul (2 * ω_n)
    have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * ω_n * s))
        (Real.cos (2 * ω_n * v) * (2 * ω_n)) v :=
      (Real.hasDerivAt_sin (2 * ω_n * v)).comp v hmul
    have hF : HasDerivAt F
        (1 / 2 + (Real.cos (2 * ω_n * v) * (2 * ω_n)) / (4 * ω_n)) v :=
      ((hasDerivAt_id v).div_const 2).add (hsin.div_const (4 * ω_n))
    convert hF using 1
    have harg : 2 * ω_n * v = 2 * (ω_n * v) := by ring
    rw [harg, Real.cos_two_mul]
    field_simp [hω]
    ring
  have hint : IntervalIntegrable (fun v : ℝ ↦ (Real.cos (ω_n * v)) ^ 2)
      MeasureTheory.volume 0 T := Continuous.intervalIntegrable (by fun_prop) 0 T
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [F]

/-- Complete closed-form entry formula for the finite-horizon controllability Gramian of the
undamped harmonic oscillator ($\zeta = 0$, $\omega_n \neq 0$). -/
theorem continuousControllabilityGramian_oscillator_zero_apply {ω_n : ℝ} (hω : ω_n ≠ 0)
    (T : ℝ) (i j : Fin 2) :
    Matrix.continuousControllabilityGramian (oscillatorA ω_n 0) oscillatorB T i j =
      if i = 0 then
        (if j = 0 then (1 / ω_n ^ 2) * (T / 2 - Real.sin (2 * ω_n * T) / (4 * ω_n))
         else (Real.sin (ω_n * T)) ^ 2 / (2 * ω_n ^ 2))
      else
        (if j = 0 then (Real.sin (ω_n * T)) ^ 2 / (2 * ω_n ^ 2)
         else T / 2 + Real.sin (2 * ω_n * T) / (4 * ω_n)) := by
  fin_cases i <;> fin_cases j
  · simpa using continuousControllabilityGramian_oscillator_zero_zero_zero hω T
  · simpa using continuousControllabilityGramian_oscillator_zero_zero_one hω T
  · simpa using continuousControllabilityGramian_oscillator_zero_one_zero hω T
  · simpa using continuousControllabilityGramian_oscillator_zero_one_one hω T

/-- Divergence of the $(1, 1)$ entry of the finite-horizon controllability Gramian for the
undamped harmonic oscillator ($\zeta = 0$, $\omega_n \neq 0$) as $T \to \infty$. -/
theorem tendsto_continuousControllabilityGramian_oscillator_zero_one_one_atTop {ω_n : ℝ}
    (hω : ω_n ≠ 0) :
    Filter.Tendsto
      (fun T ↦ Matrix.continuousControllabilityGramian (oscillatorA ω_n 0) oscillatorB T 1 1)
      Filter.atTop Filter.atTop := by
  have hcongr :
      (fun T : ℝ ↦ Matrix.continuousControllabilityGramian (oscillatorA ω_n 0) oscillatorB T 1 1) =
      fun T : ℝ ↦ T / 2 + Real.sin (2 * ω_n * T) / (4 * ω_n) := by
    ext T; exact continuousControllabilityGramian_oscillator_zero_one_one hω T
  rw [hcongr]
  have hlow : Filter.Tendsto (fun T : ℝ ↦ T / 2 - 1 / (4 * |ω_n|)) Filter.atTop Filter.atTop :=
    (Filter.Tendsto.atTop_div_const zero_lt_two Filter.tendsto_id).atTop_add tendsto_const_nhds
  refine Filter.tendsto_atTop_mono (fun T ↦ ?_) hlow
  have habs : |Real.sin (2 * ω_n * T) / (4 * ω_n)| ≤ 1 / (4 * |ω_n|) := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
  linarith [neg_abs_le (Real.sin (2 * ω_n * T) / (4 * ω_n))]

/-- For the undamped harmonic oscillator ($\zeta = 0$, $\omega_n \neq 0$), the finite-horizon
controllability Gramian $W_T$ does not converge to any finite matrix limit as $T \to \infty$. -/
theorem not_tendsto_continuousControllabilityGramian_oscillator_zero {ω_n : ℝ} (hω : ω_n ≠ 0) :
    ¬ ∃ W : Matrix (Fin 2) (Fin 2) ℝ,
      Filter.Tendsto (Matrix.continuousControllabilityGramian (oscillatorA ω_n 0) oscillatorB)
        Filter.atTop (nhds W) := by
  rintro ⟨W, hW⟩
  have h11 : Filter.Tendsto
      (fun T ↦ Matrix.continuousControllabilityGramian (oscillatorA ω_n 0) oscillatorB T 1 1)
      Filter.atTop (nhds (W 1 1)) :=
    ((continuous_apply 1).comp
      (continuous_apply 1 : Continuous fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1)
      |>.continuousAt.tendsto).comp hW
  exact not_tendsto_atTop_of_tendsto_nhds h11
    (tendsto_continuousControllabilityGramian_oscillator_zero_one_one_atTop hω)

private lemma tendsto_const_div_atTop_zero (c : ℝ) :
    Filter.Tendsto (fun T : ℝ ↦ c / T) Filter.atTop (nhds 0) := by
  simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := c)).mul tendsto_inv_atTop_zero

private lemma tendsto_offdiag_timeAvg {ω_n : ℝ} (hω : ω_n ≠ 0) :
    Filter.Tendsto (fun T : ℝ ↦ 2 / T * (Real.sin (ω_n * T) ^ 2 / (2 * ω_n ^ 2)))
      Filter.atTop (nhds 0) := by
  refine squeeze_zero_norm' (a := fun T : ℝ ↦ (1 / ω_n ^ 2) / T) ?_
    (tendsto_const_div_atTop_zero _)
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
  have heq : 2 / T * (Real.sin (ω_n * T) ^ 2 / (2 * ω_n ^ 2)) =
      Real.sin (ω_n * T) ^ 2 / (ω_n ^ 2 * T) := by field_simp [hω, hT.ne']
  rw [heq, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    Real.sin (ω_n * T) ^ 2 / (ω_n ^ 2 * T)
        ≤ 1 / (ω_n ^ 2 * T) :=
          div_le_div_of_nonneg_right (Real.sin_sq_le_one _) (by positivity)
    _ = (1 / ω_n ^ 2) / T := by ring

/-- Time-averaged Cesàro limit connecting the finite-horizon Gramian $W_T$ of the undamped
harmonic oscillator ($\zeta = 0$, $\omega_n \neq 0$) to `undampedOscillatorGramian ω_n`:
$$\lim_{T \to \infty} \frac{2}{T} W_T =
  \begin{bmatrix} \frac{1}{\omega_n^2} & 0 \\ 0 & 1 \end{bmatrix}.$$ -/
theorem tendsto_timeAveraged_continuousControllabilityGramian_oscillator_zero {ω_n : ℝ}
    (hω : ω_n ≠ 0) :
    Filter.Tendsto
      (fun T : ℝ ↦ (2 / T) • Matrix.continuousControllabilityGramian (oscillatorA ω_n 0)
        oscillatorB T)
      Filter.atTop (nhds (undampedOscillatorGramian ω_n)) := by
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  match i, j with
  | 0, 0 =>
    simp only [Matrix.smul_apply, smul_eq_mul, undampedOscillatorGramian_zero_zero,
      continuousControllabilityGramian_oscillator_zero_zero_zero hω]
    have hrem : Filter.Tendsto (fun T : ℝ ↦ -(Real.sin (2 * ω_n * T) / (2 * ω_n ^ 3 * T)))
        Filter.atTop (nhds 0) := by
      refine squeeze_zero_norm' (a := fun T : ℝ ↦ (1 / (2 * |ω_n| ^ 3)) / T) ?_
        (tendsto_const_div_atTop_zero _)
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
      rw [Real.norm_eq_abs, abs_neg, abs_div, abs_mul, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow, abs_of_pos hT]
      calc
        |Real.sin (2 * ω_n * T)| / (2 * |ω_n| ^ 3 * T)
            ≤ 1 / (2 * |ω_n| ^ 3 * T) :=
              div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
        _ = (1 / (2 * |ω_n| ^ 3)) / T := by ring
    refine (by simpa using tendsto_const_nhds.add hrem : Filter.Tendsto
      (fun T : ℝ ↦ 1 / ω_n ^ 2 + -(Real.sin (2 * ω_n * T) / (2 * ω_n ^ 3 * T)))
      Filter.atTop (nhds (1 / ω_n ^ 2))).congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
    field_simp [hω, hT.ne']; ring
  | 0, 1 =>
    simp only [Matrix.smul_apply, smul_eq_mul, undampedOscillatorGramian_zero_one,
      continuousControllabilityGramian_oscillator_zero_zero_one hω]
    exact tendsto_offdiag_timeAvg hω
  | 1, 0 =>
    simp only [Matrix.smul_apply, smul_eq_mul, undampedOscillatorGramian_one_zero,
      continuousControllabilityGramian_oscillator_zero_one_zero hω]
    exact tendsto_offdiag_timeAvg hω
  | 1, 1 =>
    simp only [Matrix.smul_apply, smul_eq_mul, undampedOscillatorGramian_one_one,
      continuousControllabilityGramian_oscillator_zero_one_one hω]
    have hrem : Filter.Tendsto (fun T : ℝ ↦ Real.sin (2 * ω_n * T) / (2 * ω_n * T))
        Filter.atTop (nhds 0) := by
      refine squeeze_zero_norm' (a := fun T : ℝ ↦ (1 / (2 * |ω_n|)) / T) ?_
        (tendsto_const_div_atTop_zero _)
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hT]
      calc
        |Real.sin (2 * ω_n * T)| / (2 * |ω_n| * T)
            ≤ 1 / (2 * |ω_n| * T) :=
              div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
        _ = (1 / (2 * |ω_n|)) / T := by ring
    refine (by simpa using tendsto_const_nhds.add hrem : Filter.Tendsto
      (fun T : ℝ ↦ 1 + Real.sin (2 * ω_n * T) / (2 * ω_n * T))
      Filter.atTop (nhds 1)).congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
    field_simp [hω, hT.ne']; ring

end UndampedOscillator

section ReachableEllipsoid

open scoped MatrixOrder

/-- The unit-energy reachable ellipsoid $\{x \in \mathbb{R}^\iota \mid x^T W^{-1} x \le 1\}$
associated with a controllability Gramian $W$. -/
noncomputable def unitEnergyEllipsoid {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℝ) : Set (EuclideanSpace ℝ ι) :=
  {x | ProbabilityTheory.mahalanobisForm W x ≤ 1}

/-- Unfolding lemma for `unitEnergyEllipsoid`. -/
theorem unitEnergyEllipsoid_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℝ) :
    unitEnergyEllipsoid W = {x | ProbabilityTheory.mahalanobisForm W x ≤ 1} := by
  unfold unitEnergyEllipsoid
  rfl

@[simp]
theorem mem_unitEnergyEllipsoid_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    x ∈ unitEnergyEllipsoid W ↔ ProbabilityTheory.mahalanobisForm W x ≤ 1 := by
  rw [unitEnergyEllipsoid_def, Set.mem_ofPred_eq]

private lemma det_toEuclideanLin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) :
    LinearMap.det A.toEuclideanLin = A.det := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun ι ℝ).toBasis]
  congr 1
  ext i j
  have h0 : (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ ι)).symm
      (EuclideanSpace.single j (1 : ℝ)) = EuclideanSpace.single j (1 : ℝ) := rfl
  simp [Matrix.toEuclideanLin, LinearMap.toMatrix_apply, EuclideanSpace.basisFun,
    Matrix.mulVec, dotProduct, h0, Pi.single_apply]

private lemma toEuclideanLin_mul_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    A.toEuclideanLin (B.toEuclideanLin x) = (A * B).toEuclideanLin x := by
  ext i
  simp [Matrix.toEuclideanLin, Matrix.mulVec_mulVec]

private lemma toEuclideanLin_one_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : EuclideanSpace ℝ ι) :
    (1 : Matrix ι ι ℝ).toEuclideanLin x = x := by
  ext i
  simp [Matrix.toEuclideanLin]

private lemma unitEnergyEllipsoid_eq_image_closedBall {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hW : W.PosDef) :
    unitEnergyEllipsoid W =
      (CFC.sqrt W).toEuclideanLin '' Metric.closedBall (0 : EuclideanSpace ℝ ι) 1 := by
  set S : Matrix ι ι ℝ := CFC.sqrt W
  have hS_sq : S * S = W := CFC.sqrt_mul_sqrt_self W hW.posSemidef.nonneg
  have hS_unit : IsUnit S.det := isUnit_iff_ne_zero.mpr fun h0 ↦ by
    have hW0 : W.det = 0 := by rw [← hS_sq, Matrix.det_mul, h0, mul_zero]
    exact hW.det_pos.ne' hW0
  have hS_mul_inv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS_unit
  have hinv_mul_S : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hS_unit
  ext x
  simp only [mem_unitEnergyEllipsoid_iff, Set.mem_image, Metric.mem_closedBall, dist_zero_right]
  rw [ProbabilityTheory.mahalanobisForm_eq_norm_sq_inv_cfcSqrt hW]
  constructor
  · intro hx
    refine ⟨(S⁻¹).toEuclideanLin x, by nlinarith [norm_nonneg ((S⁻¹).toEuclideanLin x)], ?_⟩
    rw [toEuclideanLin_mul_apply, hS_mul_inv, toEuclideanLin_one_apply]
  · rintro ⟨y, hy, rfl⟩
    rw [toEuclideanLin_mul_apply, hinv_mul_S, toEuclideanLin_one_apply]
    nlinarith [norm_nonneg y]

/-- Exact Lebesgue volume of the unit-energy reachable ellipsoid for any positive definite Gramian
$W$: $\mathrm{vol}(\{x \mid x^T W^{-1} x \le 1\}) = \sqrt{\det W} \cdot \mathrm{vol}(B_1)$. -/
theorem volume_unitEnergyEllipsoid {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hW : W.PosDef) :
    MeasureTheory.volume (unitEnergyEllipsoid W) =
      ENNReal.ofReal (Real.sqrt W.det) *
        MeasureTheory.volume (Metric.closedBall (0 : EuclideanSpace ℝ ι) 1) := by
  rw [unitEnergyEllipsoid_eq_image_closedBall hW, MeasureTheory.Measure.addHaar_image_linearMap,
    det_toEuclideanLin]
  have hsq : (CFC.sqrt W).det ^ 2 = W.det := by
    rw [sq, ← Matrix.det_mul, CFC.sqrt_mul_sqrt_self W hW.posSemidef.nonneg]
  rw [← hsq, Real.sqrt_sq_eq_abs]

/-- Lebesgue volume of the unit-energy reachable ellipsoid for the damped harmonic oscillator
($\omega_n > 0$, $\zeta > 0$). -/
theorem volume_unitEnergyEllipsoid_dampedOscillator {ω_n ζ : ℝ} (hω : 0 < ω_n) (hζ : 0 < ζ) :
    MeasureTheory.volume (unitEnergyEllipsoid (dampedOscillatorGramian ω_n ζ)) =
      ENNReal.ofReal (1 / (4 * ζ * ω_n ^ 2)) *
        MeasureTheory.volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  rw [volume_unitEnergyEllipsoid (posDef_dampedOscillatorGramian hω hζ),
    det_dampedOscillatorGramian]
  have hsq : 1 / (16 * ζ ^ 2 * ω_n ^ 4) = (1 / (4 * ζ * ω_n ^ 2)) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq (by positivity)]

/-- Lebesgue volume of the unit-energy reachable ellipsoid for the undamped harmonic oscillator
($\omega_n > 0$, $\zeta = 0$). -/
theorem volume_unitEnergyEllipsoid_undampedOscillator {ω_n : ℝ} (hω : 0 < ω_n) :
    MeasureTheory.volume (unitEnergyEllipsoid (undampedOscillatorGramian ω_n)) =
      ENNReal.ofReal (1 / ω_n) *
        MeasureTheory.volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  rw [volume_unitEnergyEllipsoid (posDef_undampedOscillatorGramian hω.ne'),
    det_undampedOscillatorGramian]
  have hsq : 1 / ω_n ^ 2 = (1 / ω_n) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq (by positivity)]

end ReachableEllipsoid

section UnitSphereEnergy

/-- Attainment of the maximum minimum-control energy on the unit circle, equal to the inverse of
the smallest eigenvalue of $W_c$. -/
theorem oscillatorMinControlEnergy_unitSphere_max_attained {ω_n ζ : ℝ}
    (hω : 0 < ω_n) (hζ : 0 < ζ) :
    ∃ x_f : Fin 2 → ℝ, (x_f 0) ^ 2 + (x_f 1) ^ 2 = 1 ∧
      oscillatorMinControlEnergy ω_n ζ x_f = max (4 * ζ * ω_n ^ 3) (4 * ζ * ω_n) ∧
      max (4 * ζ * ω_n ^ 3) (4 * ζ * ω_n) =
        (min (dampedOscillatorGramian ω_n ζ 0 0) (dampedOscillatorGramian ω_n ζ 1 1))⁻¹ := by
  have ha : 0 < 4 * ζ * ω_n ^ 3 := by positivity
  have hb : 0 < 4 * ζ * ω_n := by positivity
  have hmax_inv : max (4 * ζ * ω_n ^ 3) (4 * ζ * ω_n) =
      (min (dampedOscillatorGramian ω_n ζ 0 0) (dampedOscillatorGramian ω_n ζ 1 1))⁻¹ := by
    simp only [dampedOscillatorGramian_zero_zero, dampedOscillatorGramian_one_one, one_div]
    rcases le_total (4 * ζ * ω_n ^ 3) (4 * ζ * ω_n) with hle | hle
    · rw [max_eq_right hle, min_eq_right ((inv_le_inv₀ hb ha).mpr hle), inv_inv]
    · rw [max_eq_left hle, min_eq_left ((inv_le_inv₀ ha hb).mpr hle), inv_inv]
  rcases le_total (4 * ζ * ω_n ^ 3) (4 * ζ * ω_n) with hle | hle
  · refine ⟨stateVec 0 1, by simp, ?_, hmax_inv⟩
    rw [oscillatorMinControlEnergy_eq hω.ne' hζ.ne', max_eq_right hle]; simp
  · refine ⟨stateVec 1 0, by simp, ?_, hmax_inv⟩
    rw [oscillatorMinControlEnergy_eq hω.ne' hζ.ne', max_eq_left hle]; simp

/-- Attainment of the minimum control energy on the unit circle, equal to the inverse of the
largest eigenvalue of $W_c$. -/
theorem oscillatorMinControlEnergy_unitSphere_min_attained {ω_n ζ : ℝ}
    (hω : 0 < ω_n) (hζ : 0 < ζ) :
    ∃ x_f : Fin 2 → ℝ, (x_f 0) ^ 2 + (x_f 1) ^ 2 = 1 ∧
      oscillatorMinControlEnergy ω_n ζ x_f = min (4 * ζ * ω_n ^ 3) (4 * ζ * ω_n) ∧
      min (4 * ζ * ω_n ^ 3) (4 * ζ * ω_n) =
        (max (dampedOscillatorGramian ω_n ζ 0 0) (dampedOscillatorGramian ω_n ζ 1 1))⁻¹ := by
  have ha : 0 < 4 * ζ * ω_n ^ 3 := by positivity
  have hb : 0 < 4 * ζ * ω_n := by positivity
  have hmin_inv : min (4 * ζ * ω_n ^ 3) (4 * ζ * ω_n) =
      (max (dampedOscillatorGramian ω_n ζ 0 0) (dampedOscillatorGramian ω_n ζ 1 1))⁻¹ := by
    simp only [dampedOscillatorGramian_zero_zero, dampedOscillatorGramian_one_one, one_div]
    rcases le_total (4 * ζ * ω_n ^ 3) (4 * ζ * ω_n) with hle | hle
    · rw [min_eq_left hle, max_eq_left ((inv_le_inv₀ hb ha).mpr hle), inv_inv]
    · rw [min_eq_right hle, max_eq_right ((inv_le_inv₀ ha hb).mpr hle), inv_inv]
  rcases le_total (4 * ζ * ω_n ^ 3) (4 * ζ * ω_n) with hle | hle
  · refine ⟨stateVec 1 0, by simp, ?_, hmin_inv⟩
    rw [oscillatorMinControlEnergy_eq hω.ne' hζ.ne', min_eq_left hle]; simp
  · refine ⟨stateVec 0 1, by simp, ?_, hmin_inv⟩
    rw [oscillatorMinControlEnergy_eq hω.ne' hζ.ne', min_eq_right hle]; simp

private lemma integral_cos_sq_two_pi :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos θ) ^ 2 = Real.pi := by
  let F : ℝ → ℝ := fun θ ↦ θ / 2 + Real.sin (2 * θ) / 4
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt F ((Real.cos θ) ^ 2) θ := by
    intro θ _
    have h2 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 θ := by
      simpa using (hasDerivAt_id θ).const_mul 2
    have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * s)) (Real.cos (2 * θ) * 2) θ :=
      (Real.hasDerivAt_sin (2 * θ)).comp θ h2
    have hF : HasDerivAt F (1 / 2 + (Real.cos (2 * θ) * 2) / 4) θ :=
      ((hasDerivAt_id θ).div_const 2).add (hsin.div_const 4)
    convert hF using 1
    rw [Real.cos_two_mul]; ring
  have hint : IntervalIntegrable (fun θ : ℝ ↦ (Real.cos θ) ^ 2)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (Continuous.pow Real.continuous_cos 2).intervalIntegrable 0 (2 * Real.pi)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hsin4pi : Real.sin (2 * (2 * Real.pi)) = 0 := by
    have : 2 * (2 * Real.pi) = (4 : ℕ) * Real.pi := by ring
    rw [this, Real.sin_nat_mul_pi]
  simp [F, hsin4pi]

private lemma integral_sin_sq_two_pi :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.sin θ) ^ 2 = Real.pi := by
  let F : ℝ → ℝ := fun θ ↦ θ / 2 - Real.sin (2 * θ) / 4
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt F ((Real.sin θ) ^ 2) θ := by
    intro θ _
    have h2 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 θ := by
      simpa using (hasDerivAt_id θ).const_mul 2
    have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * s)) (Real.cos (2 * θ) * 2) θ :=
      (Real.hasDerivAt_sin (2 * θ)).comp θ h2
    have hF : HasDerivAt F (1 / 2 - (Real.cos (2 * θ) * 2) / 4) θ :=
      ((hasDerivAt_id θ).div_const 2).sub (hsin.div_const 4)
    convert hF using 1
    rw [cos_two_mul_eq_one_sub_two_sin_sq]; ring
  have hint : IntervalIntegrable (fun θ : ℝ ↦ (Real.sin θ) ^ 2)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (Continuous.pow Real.continuous_sin 2).intervalIntegrable 0 (2 * Real.pi)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hsin4pi : Real.sin (2 * (2 * Real.pi)) = 0 := by
    have : 2 * (2 * Real.pi) = (4 : ℕ) * Real.pi := by ring
    rw [this, Real.sin_nat_mul_pi]
  simp [F, hsin4pi]

/-- Average minimum control energy over the unit circle equals the inverse of the harmonic mean
of the eigenvalues of `dampedOscillatorGramian ω_n ζ`. -/
theorem oscillatorMinControlEnergy_unitCircle_average {ω_n ζ : ℝ}
    (hω : 0 < ω_n) (hζ : 0 < ζ) :
    (1 / (2 * Real.pi)) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          oscillatorMinControlEnergy ω_n ζ (stateVec (Real.cos θ) (Real.sin θ)) =
      ((2 : ℝ) / ((dampedOscillatorGramian ω_n ζ 0 0)⁻¹ +
        (dampedOscillatorGramian ω_n ζ 1 1)⁻¹))⁻¹ := by
  have hcongr :
      (fun θ : ℝ ↦ oscillatorMinControlEnergy ω_n ζ (stateVec (Real.cos θ) (Real.sin θ))) =
      fun θ : ℝ ↦ 4 * ζ * ω_n ^ 3 * (Real.cos θ) ^ 2 + 4 * ζ * ω_n * (Real.sin θ) ^ 2 := by
    ext θ; rw [oscillatorMinControlEnergy_eq hω.ne' hζ.ne', stateVec_zero, stateVec_one]
  rw [hcongr]
  have hintC : IntervalIntegrable (fun θ : ℝ ↦ 4 * ζ * ω_n ^ 3 * (Real.cos θ) ^ 2)
      MeasureTheory.volume 0 (2 * Real.pi) := Continuous.intervalIntegrable (by fun_prop) 0 _
  have hintS : IntervalIntegrable (fun θ : ℝ ↦ 4 * ζ * ω_n * (Real.sin θ) ^ 2)
      MeasureTheory.volume 0 (2 * Real.pi) := Continuous.intervalIntegrable (by fun_prop) 0 _
  rw [intervalIntegral.integral_add hintC hintS, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_cos_sq_two_pi, integral_sin_sq_two_pi]
  simp only [dampedOscillatorGramian_zero_zero, dampedOscillatorGramian_one_one, one_div, inv_inv]
  field_simp [Real.pi_pos.ne']

/-- Equivalently, the average minimum control energy over the unit circle equals
$\frac{1}{2} \mathrm{tr}(W_c^{-1}) = \frac{1}{2}(4\zeta\omega_n^3 + 4\zeta\omega_n)$. -/
theorem oscillatorMinControlEnergy_unitCircle_average_eq_half_trace {ω_n ζ : ℝ}
    (hω : 0 < ω_n) (hζ : 0 < ζ) :
    (1 / (2 * Real.pi)) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          oscillatorMinControlEnergy ω_n ζ (stateVec (Real.cos θ) (Real.sin θ)) =
      (1 / 2 : ℝ) * (dampedOscillatorGramian ω_n ζ)⁻¹.trace := by
  rw [oscillatorMinControlEnergy_unitCircle_average hω hζ,
    inv_dampedOscillatorGramian hω.ne' hζ.ne', Matrix.trace_fin_two]
  simp only [dampedOscillatorGramian_zero_zero, dampedOscillatorGramian_one_one,
    Matrix.of_apply, Fin.isValue, ite_true, one_ne_zero, ite_false, one_div, inv_inv, inv_div]
  ring

end UnitSphereEnergy

section DeterminantThreshold

/-- Exact determinant comparison threshold between the damped ($\zeta > 0$) and undamped
($\zeta = 0$) harmonic oscillator Gramians:
$\det(W_c) < \det(W_c(\zeta = 0)) \iff 1 < 4 \zeta \omega_n$. -/
theorem det_dampedOscillatorGramian_lt_undamped_iff {ω_n ζ : ℝ} (hω : 0 < ω_n) (hζ : 0 < ζ) :
    (dampedOscillatorGramian ω_n ζ).det < (undampedOscillatorGramian ω_n).det ↔
      1 < 4 * ζ * ω_n := by
  rw [det_dampedOscillatorGramian, det_undampedOscillatorGramian]
  have h1 : 0 < 16 * ζ ^ 2 * ω_n ^ 4 := by positivity
  have h2 : 0 < ω_n ^ 2 := by positivity
  rw [div_lt_div_iff₀ h1 h2, one_mul, one_mul]
  constructor
  · intro hlt
    have hsq : 1 < (4 * ζ * ω_n) ^ 2 := by
      have : ω_n ^ 2 * 1 < ω_n ^ 2 * (4 * ζ * ω_n) ^ 2 := by linarith
      exact lt_of_mul_lt_mul_left this h2.le
    nlinarith [mul_pos hζ hω]
  · intro hlt
    have hsq : 1 < (4 * ζ * ω_n) ^ 2 := by nlinarith
    have : ω_n ^ 2 * 1 < ω_n ^ 2 * (4 * ζ * ω_n) ^ 2 := mul_lt_mul_of_pos_left hsq h2
    linarith

end DeterminantThreshold

end

end Papers.arxiv_2507_08847
