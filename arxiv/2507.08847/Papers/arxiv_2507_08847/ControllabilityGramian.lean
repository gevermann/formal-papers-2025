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

public import PaperLib.Analysis.Matrix.HurwitzLyapunov
public import PaperLib.Optimization.Control.Controllability.ContinuousGramian
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2507_08847.HarmonicOscillator

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Controllability Gramian, Minimum Control Energy, and Determinant Analysis

This module formalizes Sections 3 and 4 of Gabriel R. de Andrade Silva, *From Controllability to
Information: A Unified Analysis via Gramian, Minimum Energy, Fisher Information Matrix and Entropy*
(`arXiv:2507.08847`).

## Main declarations

- `Papers.arxiv_2507_08847.minEnergyControl`,
  `Papers.arxiv_2507_08847.linearVariationOfConstants_minEnergyControl`,
  `Papers.arxiv_2507_08847.energy_minEnergyControl`,
  `Papers.arxiv_2507_08847.minEnergy_le_energy_of_steers`: minimum-norm steering control
  $u^*(t) = B^T e^{(T-t)A^T} W_T^{-1} x_f$ on `Matrix.continuousControllabilityGramian` and
  variational optimality $E^*(T, x_f) = x_f^T W_T^{-1} x_f$.
- `Papers.arxiv_2507_08847.dampedOscillatorGramian`,
  `Papers.arxiv_2507_08847.lyapunov_dampedOscillatorGramian`,
  `Papers.arxiv_2507_08847.eq_dampedOscillatorGramian_of_lyapunov`,
  `Papers.arxiv_2507_08847.infiniteControllabilityGramian_oscillator`,
  `Papers.arxiv_2507_08847.tendsto_continuousControllabilityGramian_oscillator`,
  `Papers.arxiv_2507_08847.undampedOscillatorGramian`: exact analytical Gramians for the
  damped ($\zeta > 0$) and undamped ($\zeta = 0$) harmonic oscillator and their identification with
  `Matrix.infiniteControllabilityGramian`.
- `Papers.arxiv_2507_08847.det_dampedOscillatorGramian`,
  `Papers.arxiv_2507_08847.det_undampedOscillatorGramian`,
  `Papers.arxiv_2507_08847.oscillatorMinControlEnergy`: determinant formulas
  $\det(W_c) = 1/(16\zeta^2\omega_n^4)$ and $1/\omega_n^2$, parameter monotonicity, $\zeta \to 0^+$
  divergence, and minimum control energy quadratic form with Rayleigh-quotient bounds.

## Source correspondence

- Section 3, Equations (7)–(8): `minEnergyControl`, `linearVariationOfConstants_minEnergyControl`,
  `energy_minEnergyControl`, and `minEnergy_le_energy_of_steers` (paired with canonical
  `Matrix.continuousControllabilityGramian`).
- Section 3.1–3.2, Equations (9)–(15): `dampedOscillatorGramian`,
  `lyapunov_dampedOscillatorGramian`, `eq_dampedOscillatorGramian_of_lyapunov`,
  `infiniteControllabilityGramian_oscillator`,
  `tendsto_continuousControllabilityGramian_oscillator`, `posDef_dampedOscillatorGramian`, and
  `undampedOscillatorGramian`.
- Section 4, Equations (16)–(19): `det_dampedOscillatorGramian`, `det_undampedOscillatorGramian`,
  `det_dampedOscillatorGramian_strictAnti_zeta`, `det_dampedOscillatorGramian_strictAnti_omega`,
  `tendsto_det_dampedOscillatorGramian_nhdsWithin_zero`, `oscillatorMinControlEnergy_eq`, and
  `oscillatorMinControlEnergy_unitSphere_bounds`.
-/

namespace Papers.arxiv_2507_08847

open scoped Matrix Matrix.Norms.L2Operator

public section

section MinimumEnergy

private lemma continuous_exp_smul {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) :
    Continuous fun s : ℝ ↦ NormedSpace.exp (s • M) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_exp_smul_const M t).continuousAt

private lemma continuous_exp_entry {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (i j : n) :
    Continuous fun s : ℝ ↦ NormedSpace.exp (s • M) i j :=
  ((continuous_apply j).comp (continuous_apply i : Continuous fun N : Matrix n n ℝ ↦ N i)).comp
    (continuous_exp_smul M)

private lemma continuous_mulVec_mat {p q : Type*} [Fintype q] (M : Matrix p q ℝ) :
    Continuous fun v : q → ℝ ↦ M *ᵥ v := by
  refine continuous_pi fun i ↦ ?_
  change Continuous fun v : q → ℝ ↦ ∑ j, M i j * v j
  fun_prop

private lemma continuous_mulVec_pair {r q : Type*} [Fintype q] :
    Continuous fun p : Matrix r q ℝ × (q → ℝ) ↦ p.1 *ᵥ p.2 := by
  refine continuous_pi fun i ↦ ?_
  change Continuous fun p : Matrix r q ℝ × (q → ℝ) ↦ ∑ j, p.1 i j * p.2 j
  fun_prop

private lemma continuous_matrix_mul_const_mul {n : Type*} [Fintype n]
    {F G : ℝ → Matrix n n ℝ} (Q : Matrix n n ℝ)
    (hF : ∀ i j, Continuous fun s ↦ F s i j)
    (hG : ∀ i j, Continuous fun s ↦ G s i j) :
    Continuous fun s : ℝ ↦ F s * Q * G s := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  have hsum : (fun s : ℝ ↦ (F s * Q * G s) i j) =
      fun s : ℝ ↦ ∑ k : n, ∑ l : n, F s i k * (Q k l * G s l j) := by
    ext s
    simp only [Matrix.mul_apply, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  rw [hsum]
  fun_prop

private lemma continuous_gramianIntegrand {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Continuous fun s : ℝ ↦ NormedSpace.exp (φ s • A) * B * Bᵀ * NormedSpace.exp (φ s • Aᵀ) := by
  have hrew : (fun s : ℝ ↦ NormedSpace.exp (φ s • A) * B * Bᵀ * NormedSpace.exp (φ s • Aᵀ)) =
      fun s : ℝ ↦ NormedSpace.exp (φ s • A) * (B * Bᵀ) * NormedSpace.exp (φ s • Aᵀ) := by
    ext s
    simp only [Matrix.mul_assoc]
  rw [hrew]
  exact continuous_matrix_mul_const_mul (B * Bᵀ)
    (fun i k ↦ (continuous_exp_entry A i k).comp hφ)
    (fun l j ↦ (continuous_exp_entry Aᵀ l j).comp hφ)

private lemma transpose_mulVec_dotProduct {p q : Type*} [Fintype p] [Fintype q]
    (M : Matrix p q ℝ) (v : p → ℝ) (w : q → ℝ) :
    (Mᵀ *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (M *ᵥ w) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The minimum-energy control input
$u^*(t) = B^T e^{(T - t) A^T} W_T(A, B)^{-1} x_f$
steering $\mathbf{x}(0) = \mathbf{0}$ to $\mathbf{x}(T) = x_f$. -/
noncomputable def minEnergyControl {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (T : ℝ) (x_f : n → ℝ) (t : ℝ) : m → ℝ :=
  Bᵀ *ᵥ (NormedSpace.exp ((T - t) • Aᵀ) *ᵥ
    ((Matrix.continuousControllabilityGramian A B T)⁻¹ *ᵥ x_f))

/-- Unfolding lemma for `minEnergyControl`. -/
theorem minEnergyControl_def {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (T : ℝ) (x_f : n → ℝ) (t : ℝ) :
    minEnergyControl A B T x_f t =
      Bᵀ *ᵥ (NormedSpace.exp ((T - t) • Aᵀ) *ᵥ
        ((Matrix.continuousControllabilityGramian A B T)⁻¹ *ᵥ x_f)) := by
  unfold minEnergyControl
  rfl

private noncomputable def mulVecRightCLM {n : Type*} [Fintype n] (v : n → ℝ) :
    Matrix n n ℝ →L[ℝ] (n → ℝ) where
  toLinearMap :=
    { toFun := fun M ↦ M *ᵥ v
      map_add' := fun M N ↦ Matrix.add_mulVec M N v
      map_smul' := fun c M ↦ Matrix.smul_mulVec c M v }
  cont := by
    refine continuous_pi fun i ↦ ?_
    change Continuous fun M : Matrix n n ℝ ↦ ∑ j, M i j * v j
    fun_prop

private lemma mulVec_continuousControllabilityGramian_eq_reversed {n m : Type*} [Fintype n]
    [DecidableEq n] [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (T : ℝ) (v : n → ℝ) :
    Matrix.continuousControllabilityGramian A B T *ᵥ v =
      ∫ t in (0 : ℝ)..T,
        (NormedSpace.exp ((T - t) • A) * B * Bᵀ * NormedSpace.exp ((T - t) • Aᵀ)) *ᵥ v := by
  rw [Matrix.continuousControllabilityGramian_def]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun t ↦ NormedSpace.exp (t • A) * (B * Bᵀ) * NormedSpace.exp (t • Aᵀ)) T (a := 0) (b := T)
  rw [sub_self, sub_zero] at hsub
  rw [← hsub]
  have hrev : Continuous (fun t : ℝ ↦ T - t) := continuous_const.sub continuous_id
  have hcont := continuous_gramianIntegrand A B hrev
  have hcongr :
      (fun t : ℝ ↦ NormedSpace.exp ((T - t) • A) * (B * Bᵀ) * NormedSpace.exp ((T - t) • Aᵀ)) =
      fun t : ℝ ↦ NormedSpace.exp ((T - t) • A) * B * Bᵀ * NormedSpace.exp ((T - t) • Aᵀ) := by
    ext t
    simp only [Matrix.mul_assoc]
  rw [hcongr]
  exact ((mulVecRightCLM v).intervalIntegral_comp_comm (hcont.intervalIntegrable 0 T)).symm

/-- The minimum-energy control $u^*(t)$ steers the zero initial state $\mathbf{x}(0) = \mathbf{0}$
to $\mathbf{x}(T) = x_f$ at horizon $T$. -/
theorem linearVariationOfConstants_minEnergyControl {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {T : ℝ} (hW : (Matrix.continuousControllabilityGramian A B T).PosDef) (x_f : n → ℝ) :
    Matrix.linearVariationOfConstants A (fun t ↦ B *ᵥ minEnergyControl A B T x_f t) 0 0 T =
      x_f := by
  rw [Matrix.linearVariationOfConstants_def]
  simp only [sub_zero, Matrix.mulVec_zero, zero_add]
  have hcongr :
      (fun t ↦ NormedSpace.exp ((T - t) • A) *ᵥ (B *ᵥ minEnergyControl A B T x_f t)) =
        fun t ↦ (NormedSpace.exp ((T - t) • A) * B * Bᵀ * NormedSpace.exp ((T - t) • Aᵀ)) *ᵥ
          ((Matrix.continuousControllabilityGramian A B T)⁻¹ *ᵥ x_f) := by
    ext t
    rw [minEnergyControl_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_assoc, Matrix.mul_assoc]
  have hWdet : IsUnit (Matrix.continuousControllabilityGramian A B T).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hW.isUnit
  rw [hcongr, ← mulVec_continuousControllabilityGramian_eq_reversed, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hWdet, Matrix.one_mulVec]

/-- Exact control energy of $u^*(t)$ on $[0, T]$:
$\int_0^T \|u^*(t)\|_2^2\,dt = x_f^T W_T(A, B)^{-1} x_f$. -/
theorem energy_minEnergyControl {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {T : ℝ} (hW : (Matrix.continuousControllabilityGramian A B T).PosDef) (x_f : n → ℝ) :
    ∫ t in (0 : ℝ)..T, minEnergyControl A B T x_f t ⬝ᵥ minEnergyControl A B T x_f t =
      x_f ⬝ᵥ ((Matrix.continuousControllabilityGramian A B T)⁻¹ *ᵥ x_f) := by
  set η : n → ℝ := (Matrix.continuousControllabilityGramian A B T)⁻¹ *ᵥ x_f
  have hcongr :
      (fun t ↦ minEnergyControl A B T x_f t ⬝ᵥ minEnergyControl A B T x_f t) =
        fun t ↦ η ⬝ᵥ ((NormedSpace.exp ((T - t) • A) * B * Bᵀ *
          NormedSpace.exp ((T - t) • Aᵀ)) *ᵥ η) := by
    ext t
    rw [minEnergyControl_def]
    have htrans : (NormedSpace.exp ((T - t) • A) * B)ᵀ =
        Bᵀ * NormedSpace.exp ((T - t) • Aᵀ) := by
      rw [Matrix.transpose_mul, ← Matrix.exp_transpose, Matrix.transpose_smul]
    calc
      (Bᵀ *ᵥ (NormedSpace.exp ((T - t) • Aᵀ) *ᵥ η)) ⬝ᵥ
          (Bᵀ *ᵥ (NormedSpace.exp ((T - t) • Aᵀ) *ᵥ η))
          = ((Bᵀ * NormedSpace.exp ((T - t) • Aᵀ)) *ᵥ η) ⬝ᵥ
              ((Bᵀ * NormedSpace.exp ((T - t) • Aᵀ)) *ᵥ η) := by
              rw [Matrix.mulVec_mulVec]
      _ = ((NormedSpace.exp ((T - t) • A) * B)ᵀ *ᵥ η) ⬝ᵥ
            ((Bᵀ * NormedSpace.exp ((T - t) • Aᵀ)) *ᵥ η) := by
              rw [htrans]
      _ = η ⬝ᵥ ((NormedSpace.exp ((T - t) • A) * B) *ᵥ
            ((Bᵀ * NormedSpace.exp ((T - t) • Aᵀ)) *ᵥ η)) :=
              transpose_mulVec_dotProduct _ _ _
      _ = η ⬝ᵥ ((NormedSpace.exp ((T - t) • A) * B * Bᵀ *
            NormedSpace.exp ((T - t) • Aᵀ)) *ᵥ η) := by
              rw [Matrix.mulVec_mulVec]
              simp only [Matrix.mul_assoc]
  rw [hcongr]
  let L : (n → ℝ) →L[ℝ] ℝ :=
    { toLinearMap :=
        { toFun := fun v : n → ℝ ↦ η ⬝ᵥ v
          map_add' := fun v w ↦ dotProduct_add η v w
          map_smul' := fun c v ↦ dotProduct_smul c η v }
      cont := by
        change Continuous fun v : n → ℝ ↦ ∑ i, η i * v i
        fun_prop }
  have hrev : Continuous (fun t : ℝ ↦ T - t) := continuous_const.sub continuous_id
  have hcont : Continuous
      (fun t : ℝ ↦
        (NormedSpace.exp ((T - t) • A) * B * Bᵀ * NormedSpace.exp ((T - t) • Aᵀ)) *ᵥ η) :=
    continuous_mulVec_pair.comp
      ((continuous_gramianIntegrand A B hrev).prodMk continuous_const)
  change ∫ t in (0 : ℝ)..T, L ((NormedSpace.exp ((T - t) • A) * B * Bᵀ *
      NormedSpace.exp ((T - t) • Aᵀ)) *ᵥ η) = _
  rw [L.intervalIntegral_comp_comm (hcont.intervalIntegrable 0 T)]
  change η ⬝ᵥ (∫ t in (0 : ℝ)..T, (NormedSpace.exp ((T - t) • A) * B * Bᵀ *
      NormedSpace.exp ((T - t) • Aᵀ)) *ᵥ η) = _
  rw [← mulVec_continuousControllabilityGramian_eq_reversed]
  have hWdet : IsUnit (Matrix.continuousControllabilityGramian A B T).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hW.isUnit
  have hWη : Matrix.continuousControllabilityGramian A B T *ᵥ η = x_f := by
    dsimp only [η]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hWdet, Matrix.one_mulVec]
  rw [hWη, dotProduct_comm]

/-- Variational minimum-energy theorem: for any continuous control input $u$ on $[0, T]$
steering $\mathbf{x}(0) = \mathbf{0}$ to $\mathbf{x}(T) = x_f$, its control energy satisfies
$x_f^T W_T(A, B)^{-1} x_f \le \int_0^T \|u(t)\|_2^2\,dt$. -/
theorem minEnergy_le_energy_of_steers {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {T : ℝ} (hT : 0 ≤ T) (hW : (Matrix.continuousControllabilityGramian A B T).PosDef)
    (x_f : n → ℝ) {u : ℝ → m → ℝ} (hu : ContinuousOn u (Set.Icc 0 T))
    (hsteer : Matrix.linearVariationOfConstants A (fun t ↦ B *ᵥ u t) 0 0 T = x_f) :
    x_f ⬝ᵥ ((Matrix.continuousControllabilityGramian A B T)⁻¹ *ᵥ x_f) ≤
      ∫ t in (0 : ℝ)..T, u t ⬝ᵥ u t := by
  let uStar := minEnergyControl A B T x_f
  let v : ℝ → m → ℝ := fun t ↦ u t - uStar t
  have hrev : Continuous (fun t : ℝ ↦ T - t) := continuous_const.sub continuous_id
  have huStarCont : Continuous uStar :=
    (continuous_mulVec_mat Bᵀ).comp
      (continuous_mulVec_pair.comp
        (((continuous_exp_smul Aᵀ).comp hrev).prodMk continuous_const))
  have hvCont : ContinuousOn v (Set.Icc 0 T) := hu.sub huStarCont.continuousOn
  have hvSteer : ∫ t in (0 : ℝ)..T, NormedSpace.exp ((T - t) • A) *ᵥ (B *ᵥ v t) = 0 := by
    have h1 := hsteer
    have h2 := linearVariationOfConstants_minEnergyControl hW x_f
    rw [Matrix.linearVariationOfConstants_def] at h1 h2
    simp only [sub_zero, Matrix.mulVec_zero, zero_add] at h1 h2
    have hcontExp : Continuous (fun t : ℝ ↦ NormedSpace.exp ((T - t) • A)) :=
      (continuous_exp_smul A).comp hrev
    have hint1 : IntervalIntegrable
        (fun t ↦ NormedSpace.exp ((T - t) • A) *ᵥ (B *ᵥ u t)) MeasureTheory.volume 0 T :=
      (continuous_mulVec_pair.comp_continuousOn
        (hcontExp.continuousOn.prodMk
          ((continuous_mulVec_mat B).comp_continuousOn hu))).intervalIntegrable_of_Icc hT
    have hint2 : IntervalIntegrable
        (fun t ↦ NormedSpace.exp ((T - t) • A) *ᵥ (B *ᵥ uStar t)) MeasureTheory.volume 0 T :=
      (continuous_mulVec_pair.comp
        (hcontExp.prodMk ((continuous_mulVec_mat B).comp huStarCont))).intervalIntegrable 0 T
    have hcongr : (fun t ↦ NormedSpace.exp ((T - t) • A) *ᵥ (B *ᵥ v t)) =
        fun t ↦ NormedSpace.exp ((T - t) • A) *ᵥ (B *ᵥ u t) -
          NormedSpace.exp ((T - t) • A) *ᵥ (B *ᵥ uStar t) := by
      ext t
      simp [v, Matrix.mulVec_sub]
    rw [hcongr, intervalIntegral.integral_sub hint1 hint2, h1, h2, sub_self]
  set η : n → ℝ := (Matrix.continuousControllabilityGramian A B T)⁻¹ *ᵥ x_f
  have horth : ∫ t in (0 : ℝ)..T, uStar t ⬝ᵥ v t = 0 := by
    have hcongr : (fun t ↦ uStar t ⬝ᵥ v t) =
        fun t ↦ η ⬝ᵥ (NormedSpace.exp ((T - t) • A) *ᵥ (B *ᵥ v t)) := by
      ext t
      have htrans : (NormedSpace.exp ((T - t) • A) * B)ᵀ =
          Bᵀ * NormedSpace.exp ((T - t) • Aᵀ) := by
        rw [Matrix.transpose_mul, ← Matrix.exp_transpose, Matrix.transpose_smul]
      have huStarEq : uStar t = (Bᵀ * NormedSpace.exp ((T - t) • Aᵀ)) *ᵥ η := by
        change Bᵀ *ᵥ (NormedSpace.exp ((T - t) • Aᵀ) *ᵥ η) = _
        rw [Matrix.mulVec_mulVec]
      calc
        uStar t ⬝ᵥ v t
            = ((Bᵀ * NormedSpace.exp ((T - t) • Aᵀ)) *ᵥ η) ⬝ᵥ v t := by rw [huStarEq]
        _ = ((NormedSpace.exp ((T - t) • A) * B)ᵀ *ᵥ η) ⬝ᵥ v t := by rw [htrans]
        _ = η ⬝ᵥ ((NormedSpace.exp ((T - t) • A) * B) *ᵥ v t) :=
              transpose_mulVec_dotProduct _ _ _
        _ = η ⬝ᵥ (NormedSpace.exp ((T - t) • A) *ᵥ (B *ᵥ v t)) := by
              rw [Matrix.mulVec_mulVec]
    rw [hcongr]
    let L : (n → ℝ) →L[ℝ] ℝ :=
      { toLinearMap :=
          { toFun := fun w : n → ℝ ↦ η ⬝ᵥ w
            map_add' := fun w₁ w₂ ↦ dotProduct_add η w₁ w₂
            map_smul' := fun c w ↦ dotProduct_smul c η w }
        cont := by
          change Continuous fun w : n → ℝ ↦ ∑ i, η i * w i
          fun_prop }
    have hcontExp : Continuous (fun t : ℝ ↦ NormedSpace.exp ((T - t) • A)) :=
      (continuous_exp_smul A).comp hrev
    have hintV : IntervalIntegrable
        (fun t ↦ NormedSpace.exp ((T - t) • A) *ᵥ (B *ᵥ v t)) MeasureTheory.volume 0 T :=
      (continuous_mulVec_pair.comp_continuousOn
        (hcontExp.continuousOn.prodMk
          ((continuous_mulVec_mat B).comp_continuousOn hvCont))).intervalIntegrable_of_Icc hT
    change ∫ t in (0 : ℝ)..T, L (NormedSpace.exp ((T - t) • A) *ᵥ (B *ᵥ v t)) = 0
    rw [L.intervalIntegral_comp_comm hintV, hvSteer, map_zero]
  have hintUU : IntervalIntegrable (fun t ↦ uStar t ⬝ᵥ uStar t) MeasureTheory.volume 0 T := by
    refine Continuous.intervalIntegrable ?_ 0 T
    change Continuous fun t ↦ ∑ j, uStar t j * uStar t j
    fun_prop
  have hintUV : IntervalIntegrable (fun t ↦ 2 * (uStar t ⬝ᵥ v t)) MeasureTheory.volume 0 T := by
    refine ContinuousOn.intervalIntegrable_of_Icc hT ?_
    change ContinuousOn (fun t ↦ 2 * ∑ j, uStar t j * v t j) (Set.Icc 0 T)
    fun_prop
  have hintVV : IntervalIntegrable (fun t ↦ v t ⬝ᵥ v t) MeasureTheory.volume 0 T := by
    refine ContinuousOn.intervalIntegrable_of_Icc hT ?_
    change ContinuousOn (fun t ↦ ∑ j, v t j * v t j) (Set.Icc 0 T)
    fun_prop
  have hexpand : (fun t ↦ u t ⬝ᵥ u t) =
      fun t ↦ (uStar t ⬝ᵥ uStar t + 2 * (uStar t ⬝ᵥ v t)) + v t ⬝ᵥ v t := by
    ext t
    have hu_eq : u t = uStar t + v t := by simp [v]
    rw [hu_eq, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm (v t) (uStar t)]
    ring
  rw [← energy_minEnergyControl hW x_f, hexpand,
    intervalIntegral.integral_add (hintUU.add hintUV) hintVV,
    intervalIntegral.integral_add hintUU hintUV,
    intervalIntegral.integral_const_mul, horth, mul_zero, add_zero]
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..T, v t ⬝ᵥ v t := by
    refine intervalIntegral.integral_nonneg hT fun t _ ↦ ?_
    exact Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (v t j)
  linarith

end MinimumEnergy

section OscillatorGramian

/-- The infinite-horizon controllability Gramian
$W_c = \begin{bmatrix} \frac{1}{4\zeta\omega_n^3} & 0 \\ 0 & \frac{1}{4\zeta\omega_n} \end{bmatrix}$
of the damped harmonic oscillator for $\zeta > 0$ and $\omega_n > 0$. -/
noncomputable def dampedOscillatorGramian (ω_n ζ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = j then (if i = 0 then 1 / (4 * ζ * ω_n ^ 3) else 1 / (4 * ζ * ω_n)) else 0

@[simp]
lemma dampedOscillatorGramian_zero_zero (ω_n ζ : ℝ) :
    dampedOscillatorGramian ω_n ζ 0 0 = 1 / (4 * ζ * ω_n ^ 3) := by
  unfold dampedOscillatorGramian
  rfl

@[simp]
lemma dampedOscillatorGramian_zero_one (ω_n ζ : ℝ) :
    dampedOscillatorGramian ω_n ζ 0 1 = 0 := by
  unfold dampedOscillatorGramian
  rfl

@[simp]
lemma dampedOscillatorGramian_one_zero (ω_n ζ : ℝ) :
    dampedOscillatorGramian ω_n ζ 1 0 = 0 := by
  unfold dampedOscillatorGramian
  rfl

@[simp]
lemma dampedOscillatorGramian_one_one (ω_n ζ : ℝ) :
    dampedOscillatorGramian ω_n ζ 1 1 = 1 / (4 * ζ * ω_n) := by
  unfold dampedOscillatorGramian
  rfl

/-- Exact algebraic verification that `dampedOscillatorGramian ω_n ζ` solves the continuous-time
Lyapunov equation $A W_c + W_c A^T = -B B^T$ for all $\omega_n \neq 0$ and $\zeta \neq 0$. -/
theorem lyapunov_dampedOscillatorGramian {ω_n ζ : ℝ} (hω : ω_n ≠ 0) (hζ : ζ ≠ 0) :
    oscillatorA ω_n ζ * dampedOscillatorGramian ω_n ζ +
      dampedOscillatorGramian ω_n ζ * (oscillatorA ω_n ζ)ᵀ =
      -(oscillatorB * oscillatorBᵀ) := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    field_simp [hω, hζ]
    ring
  · simp [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    field_simp [hω, hζ]
    ring
  · simp [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    field_simp [hω, hζ]
    ring

/-- The damped harmonic oscillator Gramian is positive definite for $\omega_n > 0$ and
$\zeta > 0$. -/
theorem posDef_dampedOscillatorGramian {ω_n ζ : ℝ} (hω : 0 < ω_n) (hζ : 0 < ζ) :
    (dampedOscillatorGramian ω_n ζ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · have hquad : star x ⬝ᵥ (dampedOscillatorGramian ω_n ζ *ᵥ x) =
        (1 / (4 * ζ * ω_n ^ 3)) * (x 0) ^ 2 + (1 / (4 * ζ * ω_n)) * (x 1) ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    rw [hquad]
    have h0 : 0 < 1 / (4 * ζ * ω_n ^ 3) := by positivity
    have h1 : 0 < 1 / (4 * ζ * ω_n) := by positivity
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply hx
      ext i
      fin_cases i <;> simp [hcon.1, hcon.2]
    rcases hne with h0x | h1x
    · have : 0 < (x 0) ^ 2 := sq_pos_of_ne_zero h0x
      nlinarith [sq_nonneg (x 1)]
    · have : 0 < (x 1) ^ 2 := sq_pos_of_ne_zero h1x
      nlinarith [sq_nonneg (x 0)]

/-- Uniqueness of the Lyapunov solution for the damped harmonic oscillator in the Hurwitz
regime ($\omega_n > 0$ and $\zeta > 0$). -/
theorem eq_dampedOscillatorGramian_of_lyapunov {ω_n ζ : ℝ} (hω : 0 < ω_n) (hζ : 0 < ζ)
    {W : Matrix (Fin 2) (Fin 2) ℝ}
    (hW : oscillatorA ω_n ζ * W + W * (oscillatorA ω_n ζ)ᵀ = -(oscillatorB * oscillatorBᵀ)) :
    W = dampedOscillatorGramian ω_n ζ :=
  ((isHurwitzStable_oscillatorA_iff_of_pos hω ζ).mpr hζ).eq_of_mul_add_mul_transpose_eq
    (hW.trans (lyapunov_dampedOscillatorGramian hω.ne' hζ.ne').symm)

/-- Exact identification of the infinite-horizon controllability Gramian $W_\infty$ of the damped
harmonic oscillator ($\omega_n > 0$, $\zeta > 0$) with `dampedOscillatorGramian ω_n ζ`. -/
theorem infiniteControllabilityGramian_oscillator {ω_n ζ : ℝ} (hω : 0 < ω_n) (hζ : 0 < ζ) :
    Matrix.infiniteControllabilityGramian (oscillatorA ω_n ζ) oscillatorB =
      dampedOscillatorGramian ω_n ζ :=
  (((isHurwitzStable_oscillatorA_iff_of_pos hω ζ).mpr hζ)
    |>.eq_infiniteControllabilityGramian_of_mul_add_mul_transpose_eq
      (lyapunov_dampedOscillatorGramian hω.ne' hζ.ne')).symm

/-- Infinite-horizon convergence $W_T \to W_c$ as $T \to \infty$ for the damped harmonic
oscillator ($\omega_n > 0$, $\zeta > 0$). -/
theorem tendsto_continuousControllabilityGramian_oscillator {ω_n ζ : ℝ}
    (hω : 0 < ω_n) (hζ : 0 < ζ) :
    Filter.Tendsto (Matrix.continuousControllabilityGramian (oscillatorA ω_n ζ) oscillatorB)
      Filter.atTop (nhds (dampedOscillatorGramian ω_n ζ)) := by
  rw [← infiniteControllabilityGramian_oscillator hω hζ]
  exact ((isHurwitzStable_oscillatorA_iff_of_pos hω ζ).mpr hζ)
    |>.tendsto_continuousControllabilityGramian oscillatorB

/-- The undamped case ($\zeta = 0$) Gramian matrix
$W_c(\zeta = 0) = \begin{bmatrix} \frac{1}{\omega_n^2} & 0 \\ 0 & 1 \end{bmatrix}$. -/
noncomputable def undampedOscillatorGramian (ω_n : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = j then (if i = 0 then 1 / ω_n ^ 2 else 1) else 0

@[simp]
lemma undampedOscillatorGramian_zero_zero (ω_n : ℝ) :
    undampedOscillatorGramian ω_n 0 0 = 1 / ω_n ^ 2 := by
  unfold undampedOscillatorGramian
  rfl

@[simp]
lemma undampedOscillatorGramian_zero_one (ω_n : ℝ) :
    undampedOscillatorGramian ω_n 0 1 = 0 := by
  unfold undampedOscillatorGramian
  rfl

@[simp]
lemma undampedOscillatorGramian_one_zero (ω_n : ℝ) :
    undampedOscillatorGramian ω_n 1 0 = 0 := by
  unfold undampedOscillatorGramian
  rfl

@[simp]
lemma undampedOscillatorGramian_one_one (ω_n : ℝ) :
    undampedOscillatorGramian ω_n 1 1 = 1 := by
  unfold undampedOscillatorGramian
  rfl

/-- For $\zeta = 0$ and $\omega_n \neq 0$, `undampedOscillatorGramian ω_n` satisfies the
homogeneous Lyapunov equation $A(\omega_n, 0) W + W A(\omega_n, 0)^T = 0$. -/
theorem homogeneous_lyapunov_undampedOscillatorGramian {ω_n : ℝ} (hω : ω_n ≠ 0) :
    oscillatorA ω_n 0 * undampedOscillatorGramian ω_n +
      undampedOscillatorGramian ω_n * (oscillatorA ω_n 0)ᵀ = 0 := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    field_simp [hω]
    ring
  · simp [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    field_simp [hω]
    ring
  · simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- For $\omega_n \neq 0$, `undampedOscillatorGramian ω_n` is positive definite. -/
theorem posDef_undampedOscillatorGramian {ω_n : ℝ} (hω : ω_n ≠ 0) :
    (undampedOscillatorGramian ω_n).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · have hquad : star x ⬝ᵥ (undampedOscillatorGramian ω_n *ᵥ x) =
        (1 / ω_n ^ 2) * (x 0) ^ 2 + (x 1) ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    rw [hquad]
    have h0 : 0 < 1 / ω_n ^ 2 := div_pos zero_lt_one (sq_pos_of_ne_zero hω)
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply hx
      ext i
      fin_cases i <;> simp [hcon.1, hcon.2]
    rcases hne with h0x | h1x
    · have : 0 < (x 0) ^ 2 := sq_pos_of_ne_zero h0x
      nlinarith [sq_nonneg (x 1)]
    · have : 0 < (x 1) ^ 2 := sq_pos_of_ne_zero h1x
      nlinarith [sq_nonneg (x 0)]

/-- Exact Gramian determinant in the damped regime ($\zeta > 0$):
$\det(W_c) = \frac{1}{16 \zeta^2 \omega_n^4}$. -/
theorem det_dampedOscillatorGramian (ω_n ζ : ℝ) :
    (dampedOscillatorGramian ω_n ζ).det = 1 / (16 * ζ ^ 2 * ω_n ^ 4) := by
  rw [Matrix.det_fin_two]
  simp only [dampedOscillatorGramian_zero_zero, dampedOscillatorGramian_one_one,
    dampedOscillatorGramian_zero_one, dampedOscillatorGramian_one_zero, mul_zero, sub_zero]
  ring

/-- Exact Gramian determinant in the undamped regime ($\zeta = 0$):
$\det(W_c(\zeta = 0)) = \frac{1}{\omega_n^2}$. -/
theorem det_undampedOscillatorGramian (ω_n : ℝ) :
    (undampedOscillatorGramian ω_n).det = 1 / ω_n ^ 2 := by
  rw [Matrix.det_fin_two]
  simp

/-- Positivity of $\det(W_c)$ for $\omega_n \neq 0$ and $\zeta \neq 0$. -/
theorem det_dampedOscillatorGramian_pos {ω_n ζ : ℝ} (hω : ω_n ≠ 0) (hζ : ζ ≠ 0) :
    0 < (dampedOscillatorGramian ω_n ζ).det := by
  rw [det_dampedOscillatorGramian]
  have hζ2 : 0 < ζ ^ 2 := sq_pos_of_ne_zero hζ
  have hω4 : 0 < ω_n ^ 4 := pow_pos (sq_pos_of_ne_zero hω) 2 |>.trans_eq (by ring)
  positivity

/-- For fixed $\omega_n > 0$, $\det(W_c)$ is strictly decreasing in the damping factor
$\zeta > 0$: higher damping yields a smaller Gramian determinant and higher control effort. -/
theorem det_dampedOscillatorGramian_strictAnti_zeta {ω_n ζ₁ ζ₂ : ℝ}
    (hω : 0 < ω_n) (hζ₁ : 0 < ζ₁) (hζ : ζ₁ < ζ₂) :
    (dampedOscillatorGramian ω_n ζ₂).det < (dampedOscillatorGramian ω_n ζ₁).det := by
  rw [det_dampedOscillatorGramian, det_dampedOscillatorGramian]
  have hζ₂ : 0 < ζ₂ := hζ₁.trans hζ
  refine div_lt_div_of_pos_left zero_lt_one (by positivity) ?_
  have hsq : ζ₁ ^ 2 < ζ₂ ^ 2 := sq_lt_sq.mpr (by
    rw [abs_of_pos hζ₁, abs_of_pos hζ₂]
    exact hζ)
  have hω4 : 0 < ω_n ^ 4 := pow_pos hω 4
  nlinarith

/-- For fixed $\zeta > 0$, $\det(W_c)$ is strictly decreasing in the natural frequency
$\omega_n > 0$. -/
theorem det_dampedOscillatorGramian_strictAnti_omega {ω₁ ω₂ ζ : ℝ}
    (hζ : 0 < ζ) (hω₁ : 0 < ω₁) (hω : ω₁ < ω₂) :
    (dampedOscillatorGramian ω₂ ζ).det < (dampedOscillatorGramian ω₁ ζ).det := by
  rw [det_dampedOscillatorGramian, det_dampedOscillatorGramian]
  have hω₂ : 0 < ω₂ := hω₁.trans hω
  refine div_lt_div_of_pos_left zero_lt_one (by positivity) ?_
  have hpow : ω₁ ^ 4 < ω₂ ^ 4 := pow_lt_pow_left₀ hω hω₁.le (by decide)
  have hζ2 : 0 < ζ ^ 2 := sq_pos_of_ne_zero hζ.ne'
  nlinarith

/-- Discontinuity at $\zeta = 0$: for fixed $\omega_n > 0$, $\det(W_c) \to +\infty$ as
$\zeta \to 0^+$, whereas $\det(W_c(\zeta = 0)) = 1 / \omega_n^2$ is finite. -/
theorem tendsto_det_dampedOscillatorGramian_nhdsWithin_zero {ω_n : ℝ} (hω : 0 < ω_n) :
    Filter.Tendsto (fun ζ : ℝ ↦ (dampedOscillatorGramian ω_n ζ).det)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have hcongr : (fun ζ : ℝ ↦ (dampedOscillatorGramian ω_n ζ).det) =
      fun ζ : ℝ ↦ (16 * ζ ^ 2 * ω_n ^ 4)⁻¹ := by
    ext ζ
    rw [det_dampedOscillatorGramian, one_div]
  rw [hcongr]
  refine Filter.Tendsto.inv_tendsto_nhdsGT_zero ?_
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · have hcont : Continuous (fun ζ : ℝ ↦ 16 * ζ ^ 2 * ω_n ^ 4) := by fun_prop
    simpa using hcont.tendsto 0 |>.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with ζ (hζ : 0 < ζ)
    change 0 < 16 * ζ ^ 2 * ω_n ^ 4
    positivity

/-- Explicit inverse of `dampedOscillatorGramian ω_n ζ` for $\omega_n \neq 0$ and $\zeta \neq 0$:
$W_c^{-1} = \begin{bmatrix} 4\zeta\omega_n^3 & 0 \\ 0 & 4\zeta\omega_n \end{bmatrix}$. -/
theorem inv_dampedOscillatorGramian {ω_n ζ : ℝ} (hω : ω_n ≠ 0) (hζ : ζ ≠ 0) :
    (dampedOscillatorGramian ω_n ζ)⁻¹ =
      Matrix.of fun i j ↦
        if i = j then (if i = 0 then 4 * ζ * ω_n ^ 3 else 4 * ζ * ω_n) else 0 := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j
  · simp [Matrix.mul_apply]
    field_simp [hω, hζ]
  · simp [Matrix.mul_apply]
  · simp [Matrix.mul_apply]
  · simp [Matrix.mul_apply]
    field_simp [hω, hζ]

/-- Infinite-horizon minimum control energy $E^*_\infty(x_f) = x_f^T W_c^{-1} x_f$ required to
steer the damped harmonic oscillator to target state $x_f \in \mathbb{R}^2$. -/
noncomputable def oscillatorMinControlEnergy (ω_n ζ : ℝ) (x_f : Fin 2 → ℝ) : ℝ :=
  x_f ⬝ᵥ ((dampedOscillatorGramian ω_n ζ)⁻¹ *ᵥ x_f)

/-- Unfolding lemma for `oscillatorMinControlEnergy`. -/
theorem oscillatorMinControlEnergy_def (ω_n ζ : ℝ) (x_f : Fin 2 → ℝ) :
    oscillatorMinControlEnergy ω_n ζ x_f = x_f ⬝ᵥ ((dampedOscillatorGramian ω_n ζ)⁻¹ *ᵥ x_f) := by
  unfold oscillatorMinControlEnergy
  rfl

/-- Explicit quadratic form for the infinite-horizon minimum control energy:
$E^*_\infty(x_f) = 4 \zeta \omega_n^3 x_{f,1}^2 + 4 \zeta \omega_n x_{f,2}^2$. -/
theorem oscillatorMinControlEnergy_eq {ω_n ζ : ℝ} (hω : ω_n ≠ 0) (hζ : ζ ≠ 0)
    (x_f : Fin 2 → ℝ) :
    oscillatorMinControlEnergy ω_n ζ x_f =
      4 * ζ * ω_n ^ 3 * (x_f 0) ^ 2 + 4 * ζ * ω_n * (x_f 1) ^ 2 := by
  rw [oscillatorMinControlEnergy_def, inv_dampedOscillatorGramian hω hζ]
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  ring

/-- Rayleigh-quotient bounds on the unit sphere $x_{f,1}^2 + x_{f,2}^2 = 1$: the minimum control
energy lies between the inverse eigenvalues $\min(4\zeta\omega_n^3, 4\zeta\omega_n)$ and
$\max(4\zeta\omega_n^3, 4\zeta\omega_n)$ of $W_c$. -/
theorem oscillatorMinControlEnergy_unitSphere_bounds {ω_n ζ : ℝ} (hω : 0 < ω_n) (hζ : 0 < ζ)
    {x_f : Fin 2 → ℝ} (hunit : (x_f 0) ^ 2 + (x_f 1) ^ 2 = 1) :
    min (4 * ζ * ω_n ^ 3) (4 * ζ * ω_n) ≤ oscillatorMinControlEnergy ω_n ζ x_f ∧
      oscillatorMinControlEnergy ω_n ζ x_f ≤ max (4 * ζ * ω_n ^ 3) (4 * ζ * ω_n) := by
  rw [oscillatorMinControlEnergy_eq hω.ne' hζ.ne']
  have hx0 : 0 ≤ (x_f 0) ^ 2 := sq_nonneg (x_f 0)
  have hx1 : 0 ≤ (x_f 1) ^ 2 := sq_nonneg (x_f 1)
  set a := 4 * ζ * ω_n ^ 3
  set b := 4 * ζ * ω_n
  refine ⟨?_, ?_⟩
  · calc
      min a b = min a b * ((x_f 0) ^ 2 + (x_f 1) ^ 2) := by rw [hunit, mul_one]
      _ = min a b * (x_f 0) ^ 2 + min a b * (x_f 1) ^ 2 := by ring
      _ ≤ a * (x_f 0) ^ 2 + b * (x_f 1) ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_right (min_le_left a b) hx0)
              (mul_le_mul_of_nonneg_right (min_le_right a b) hx1)
  · calc
      a * (x_f 0) ^ 2 + b * (x_f 1) ^ 2
          ≤ max a b * (x_f 0) ^ 2 + max a b * (x_f 1) ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_right (le_max_left a b) hx0)
              (mul_le_mul_of_nonneg_right (le_max_right a b) hx1)
      _ = max a b * ((x_f 0) ^ 2 + (x_f 1) ^ 2) := by ring
      _ = max a b := by rw [hunit, mul_one]

end OscillatorGramian

end

end Papers.arxiv_2507_08847
