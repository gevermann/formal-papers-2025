module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shikun Cui and Dmitry E. Pelinovsky, "Instability bands for periodic traveling waves in the
modified Korteweg-de Vries equation", arXiv:2501.15621 (v1), https://arxiv.org/abs/2501.15621.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2501_15621.TravelingWaves
public import Papers.arxiv_2501_15621.LaxPairSquaredEigenfunctions

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.LinearCombination
import TauCeti.Analysis.ODE.DysonSeries

/-!
# Wronskian, Lax Hierarchy, and ODE Uniqueness for Reverse Spectral Inclusion

This module provides the matrix-ODE uniqueness, upper-triangular Floquet shift unboundedness,
cubic Vieta root factorization of `charPolyP`, and higher-order Lax hierarchy jet identities at
`x = 0` used in the reverse spectral inclusion of Section 3 of Cui and Pelinovsky
(`arXiv:2501.15621v1`). All proofs use standard Lean axioms.

## Source correspondence

* `MKDVstabilityPerWave.tex` (`arXiv:2501.15621v1`):
  - Section 3:
    `wronskianAt0`, `exists_linear_comb_of_wronskian_det_ne_zero`,
    `linearIndependent_of_wronskian_det_ne_zero`,
    `not_isBoundedScalar_of_upperTriangular_shift`, `exists_cubic_roots_charPolyP`,
    `det_basisV_distinct`, `det_basisV_double`, `det_basisV_triple`.

## Formalization Notes

None in the results formalized in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_15621

open Matrix

/-! ### 1. Calculus, Periodicity, and Matrix-ODE Helpers -/

private lemma rev_contDiff_two_hasDerivAt {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    (∀ x : ℝ, HasDerivAt f (deriv f x) x) ∧
      (∀ x : ℝ, HasDerivAt (deriv f) (iteratedDeriv 2 f x) x) := by
  have h1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hd1 : ContDiff ℝ 1 (deriv f) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp (by norm_num; exact hf)).2.2
  have h2 : Differentiable ℝ (deriv f) := hd1.differentiable (by norm_num)
  exact ⟨fun x ↦ (h1 x).hasDerivAt, fun x ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one]; exact (h2 x).hasDerivAt⟩

private lemma rev_isBoundedScalar_of_periodic_norm {L : ℝ} {f : ℝ → ℂ}
    (hL : 0 < L) (hcont : Continuous f) (hper : Function.Periodic (fun x ↦ ‖f x‖) L) :
    IsBoundedScalar f := by
  rcases isCompact_Icc.bddAbove_image (continuous_norm.comp hcont).continuousOn with ⟨C, hC⟩
  rw [isBoundedScalar_iff]
  refine ⟨C, fun x ↦ ?_⟩
  let y : ℝ := x - ⌊x / L⌋ * L
  have hy_eq : ‖f y‖ = ‖f x‖ := hper.sub_int_mul_eq ⌊x / L⌋
  have hy_mem : y ∈ Set.Icc 0 L := by
    have hfr : y = Int.fract (x / L) * L := by
      dsimp [y]; rw [Int.fract, sub_mul, div_mul_cancel₀ x hL.ne']
    rw [hfr]
    exact ⟨mul_nonneg (Int.fract_nonneg _) hL.le,
      mul_le_of_le_one_left hL.le (le_of_lt (Int.fract_lt_one _))⟩
  rw [← hy_eq]; exact hC ⟨y, hy_mem, rfl⟩

private lemma rev_periodic_deriv_of_periodic {L : ℝ} {U : ℝ → ℝ} (hper : Function.Periodic U L) :
    Function.Periodic (deriv U) L := fun x ↦ by
  have hfun : (fun y ↦ U (y + L)) = U := funext hper
  simpa [hfun] using (deriv_comp_add_const U L x).symm

private lemma rev_hasDerivAt_matMulVec {B : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {B' : Matrix (Fin 2) (Fin 2) ℂ} {v : ℝ → Fin 2 → ℂ} {v' : Fin 2 → ℂ} {x : ℝ}
    (hB : ∀ i j : Fin 2, HasDerivAt (fun y ↦ B y i j) (B' i j) x) (hv : HasDerivAt v v' x) :
    HasDerivAt (fun y ↦ B y *ᵥ v y) (B' *ᵥ v x + B x *ᵥ v') x := by
  have hv0 := hasDerivAt_pi.mp hv 0; have hv1 := hasDerivAt_pi.mp hv 1
  refine hasDerivAt_pi.mpr fun i ↦ ?_
  have heq : (fun y ↦ (B y *ᵥ v y) i) = fun y ↦ B y i 0 * v y 0 + B y i 1 * v y 1 := by
    ext y; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [heq]
  convert ((hB i 0).mul hv0).fun_add ((hB i 1).mul hv1) using 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

private lemma rev_hasDerivAt_travelingLaxA_entry {c b : ℝ} {U : ℝ → ℝ}
    (hprof : IsTravelingProfile2 c b U) (lam : ℂ) (x : ℝ) (i j : Fin 2) :
    HasDerivAt
      (fun y : ℝ ↦ travelingLaxA (c : ℂ) (U y : ℂ) ((deriv U y : ℝ) : ℂ)
        ((iteratedDeriv 2 U y : ℝ) : ℂ) lam i j)
      ((laxL (U x : ℂ) lam *
          travelingLaxA (c : ℂ) (U x : ℂ) ((deriv U x : ℝ) : ℂ)
            ((iteratedDeriv 2 U x : ℝ) : ℂ) lam -
        travelingLaxA (c : ℂ) (U x : ℂ) ((deriv U x : ℝ) : ℂ)
            ((iteratedDeriv 2 U x : ℝ) : ℂ) lam *
          laxL (U x : ℂ) lam) i j) x := by
  rw [isTravelingProfile2_iff] at hprof
  obtain ⟨hU1, hU2⟩ := rev_contDiff_two_hasDerivAt hprof.1
  have hu : HasDerivAt (fun y : ℝ ↦ (U y : ℂ)) ((deriv U x : ℝ) : ℂ) x := (hU1 x).ofReal_comp
  have hu' : HasDerivAt (fun y : ℝ ↦ ((deriv U y : ℝ) : ℂ))
      ((iteratedDeriv 2 U x : ℝ) : ℂ) x := (hU2 x).ofReal_comp
  have hUeq : ∀ y : ℝ,
      2 * (U y : ℂ) ^ 3 + ((iteratedDeriv 2 U y : ℝ) : ℂ) - (c : ℂ) * (U y : ℂ) = (b : ℂ) := by
    intro y
    have hyc : ((iteratedDeriv 2 U y : ℝ) : ℂ) + 2 * (U y : ℂ) ^ 3 - (c : ℂ) * (U y : ℂ) =
        (b : ℂ) := by exact_mod_cast hprof.2 y
    linear_combination hyc
  have hu2 : HasDerivAt (fun y : ℝ ↦ (U y : ℂ) ^ 2)
      (2 * (U x : ℂ) * ((deriv U x : ℝ) : ℂ)) x := by
    convert hu.pow 2 using 1; simp [mul_comm]
  match i, j with
  | 0, 0 =>
    have hfun : (fun y ↦ travelingLaxA (c : ℂ) (U y : ℂ) ((deriv U y : ℝ) : ℂ)
        ((iteratedDeriv 2 U y : ℝ) : ℂ) lam 0 0) =
        fun y ↦ -4 * lam ^ 3 - 2 * lam * (U y : ℂ) ^ 2 + (c : ℂ) * lam := by ext y; simp
    rw [hfun]
    convert ((hasDerivAt_const x (-4 * lam ^ 3)).fun_sub (hu2.const_mul (2 * lam))).fun_add
      (hasDerivAt_const x ((c : ℂ) * lam)) using 1
    simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  | 0, 1 =>
    have hfun : (fun y ↦ travelingLaxA (c : ℂ) (U y : ℂ) ((deriv U y : ℝ) : ℂ)
        ((iteratedDeriv 2 U y : ℝ) : ℂ) lam 0 1) =
        fun y ↦ -(4 * lam ^ 2 * (U y : ℂ) + (b : ℂ) + 2 * lam * ((deriv U y : ℝ) : ℂ)) := by
      ext y; simp only [travelingLaxA_apply_zero_one]; linear_combination -(hUeq y)
    rw [hfun]
    convert (((hu.const_mul (4 * lam ^ 2)).fun_add (hasDerivAt_const x (b : ℂ))).fun_add
      (hu'.const_mul (2 * lam))).neg using 1
    simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  | 1, 0 =>
    have hfun : (fun y ↦ travelingLaxA (c : ℂ) (U y : ℂ) ((deriv U y : ℝ) : ℂ)
        ((iteratedDeriv 2 U y : ℝ) : ℂ) lam 1 0) =
        fun y ↦ 4 * lam ^ 2 * (U y : ℂ) + (b : ℂ) - 2 * lam * ((deriv U y : ℝ) : ℂ) := by
      ext y; simp only [travelingLaxA_apply_one_zero]; linear_combination hUeq y
    rw [hfun]
    convert ((hu.const_mul (4 * lam ^ 2)).fun_add (hasDerivAt_const x (b : ℂ))).fun_sub
      (hu'.const_mul (2 * lam)) using 1
    simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  | 1, 1 =>
    have hfun : (fun y ↦ travelingLaxA (c : ℂ) (U y : ℂ) ((deriv U y : ℝ) : ℂ)
        ((iteratedDeriv 2 U y : ℝ) : ℂ) lam 1 1) =
        fun y ↦ 4 * lam ^ 3 + 2 * lam * (U y : ℂ) ^ 2 - (c : ℂ) * lam := by ext y; simp
    rw [hfun]
    convert ((hasDerivAt_const x (4 * lam ^ 3)).fun_add (hu2.const_mul (2 * lam))).fun_sub
      (hasDerivAt_const x ((c : ℂ) * lam)) using 1
    simp [Matrix.mul_apply, Fin.sum_univ_two]; ring

/-! ### 2. ODE Uniqueness and Upper-Triangular Shift Unboundedness -/

/-- View a complex `n × n` matrix as an `ℝ`-continuous linear operator on `Fin n → ℂ`. -/
def matCLM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) :=
  ((Matrix.mulVecLin A).restrictScalars ℝ).toContinuousLinearMap

lemma matCLM_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    matCLM A = ((Matrix.mulVecLin A).restrictScalars ℝ).toContinuousLinearMap := by rfl

@[simp]
lemma matCLM_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    matCLM A v = A *ᵥ v := by rfl

/-- Entrywise continuity of a matrix-valued curve implies continuity of `matCLM ∘ A`. -/
lemma continuous_matCLM {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i j : Fin n, Continuous (fun x : ℝ ↦ A x i j)) :
    Continuous (fun x : ℝ ↦ matCLM (A x)) := by
  let L : (Fin n → Fin n → ℂ) →ₗ[ℝ] ((Fin n → ℂ) →L[ℝ] (Fin n → ℂ)) :=
    { toFun := fun M ↦ matCLM (Matrix.of M)
      map_add' := fun _ _ ↦ by
        ext v i; simp [matCLM_apply, Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r M ↦ by
        ext v i
        simp only [matCLM_apply, RingHom.id_apply, FunLike.coe_smul, Pi.smul_apply,
          Matrix.mulVec, dotProduct, Finset.mul_sum, Complex.real_smul, Matrix.of_apply]
        congr 1; ext j; ring }
  exact L.continuous_of_finiteDimensional.comp (continuous_pi fun i ↦ continuous_pi fun j ↦ hA i j)

private def stabilityMat (c : ℝ) (U : ℝ → ℝ) (Λ : ℂ) (x : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of
    ![![0, 1, 0], ![0, 0, 1],
      ![-(Λ + 12 * (U x : ℂ) * ((deriv U x : ℝ) : ℂ)), (c : ℂ) - 6 * (U x : ℂ) ^ 2, 0]]

private lemma continuous_stabilityCLM {c : ℝ} {U : ℝ → ℝ} (hU : ContDiff ℝ 2 U) (Λ : ℂ) :
    Continuous (fun x : ℝ ↦ matCLM (stabilityMat c U Λ x)) := by
  have hUc : Continuous (fun x : ℝ ↦ (U x : ℂ)) := Complex.continuous_ofReal.comp hU.continuous
  have hU'c : Continuous (fun x : ℝ ↦ ((deriv U x : ℝ) : ℂ)) := Complex.continuous_ofReal.comp
    (((contDiff_succ_iff_deriv (n := 1)).mp (by norm_num; exact hU)).2.2.continuous)
  refine continuous_matCLM fun i j ↦ ?_
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 2 => exact continuous_const
  | 2, 0 =>
    change Continuous (fun x : ℝ ↦ -(Λ + 12 * (U x : ℂ) * ((deriv U x : ℝ) : ℂ)))
    fun_prop
  | 2, 1 =>
    change Continuous (fun x : ℝ ↦ (c : ℂ) - 6 * (U x : ℂ) ^ 2)
    fun_prop

private lemma hasDerivAt_jet3_of_isStabilityEigenfunction {c : ℝ} {U : ℝ → ℝ} {Λ : ℂ}
    {u : ℝ → ℂ} (hu : IsStabilityEigenfunction c U Λ u) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (![u y, deriv u y, iteratedDeriv 2 u y] : Fin 3 → ℂ))
      (matCLM (stabilityMat c U Λ x) ![u x, deriv u x, iteratedDeriv 2 u x]) x := by
  rw [isStabilityEigenfunction_iff] at hu
  have hu1 : Differentiable ℝ u := hu.1.differentiable (by norm_num)
  have hd1 : ContDiff ℝ 2 (deriv u) :=
    ((contDiff_succ_iff_deriv (n := 2)).mp (by norm_num; exact hu.1)).2.2
  have hu2 : Differentiable ℝ (deriv u) := hd1.differentiable (by norm_num)
  have h2eq : iteratedDeriv 2 u = deriv (deriv u) := by
    ext y; rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hu3 : Differentiable ℝ (iteratedDeriv 2 u) := by
    rw [h2eq]
    exact (((contDiff_succ_iff_deriv (n := 1)).mp (by norm_num; exact hd1)).2.2).differentiable
      (by norm_num)
  refine hasDerivAt_pi.mpr fun i ↦ ?_
  fin_cases i
  · simpa [matCLM_apply, stabilityMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
      (hu1 x).hasDerivAt
  · have h := (hu2 x).hasDerivAt; rw [← congr_fun h2eq x] at h
    simpa [matCLM_apply, stabilityMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h
  · have h : HasDerivAt (iteratedDeriv 2 u) (iteratedDeriv 3 u x) x := by
      rw [congr_fun (iteratedDeriv_succ (n := 2) (f := u)) x]; exact (hu3 x).hasDerivAt
    have hval : (matCLM (stabilityMat c U Λ x) ![u x, deriv u x, iteratedDeriv 2 u x]) 2 =
        iteratedDeriv 3 u x := by
      simp only [matCLM_apply, stabilityMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination -(hu.2 x)
    simpa [hval] using h

/-- The `3 × 3` Wronskian matrix of three functions `(u₀, u₁, u₂)` evaluated at `x = 0`. -/
def wronskianAt0 (u₀ u₁ u₂ : ℝ → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of
    ![![u₀ 0, u₁ 0, u₂ 0],
      ![deriv u₀ 0, deriv u₁ 0, deriv u₂ 0],
      ![iteratedDeriv 2 u₀ 0, iteratedDeriv 2 u₁ 0, iteratedDeriv 2 u₂ 0]]

lemma wronskianAt0_def (u₀ u₁ u₂ : ℝ → ℂ) :
    wronskianAt0 u₀ u₁ u₂ =
      Matrix.of
        ![![u₀ 0, u₁ 0, u₂ 0],
          ![deriv u₀ 0, deriv u₁ 0, deriv u₂ 0],
          ![iteratedDeriv 2 u₀ 0, iteratedDeriv 2 u₁ 0, iteratedDeriv 2 u₂ 0]] := by rfl

/-- Construct `wronskianAt0 u₀ u₁ u₂` from explicit column jet vectors at `x = 0`. -/
lemma wronskianAt0_eq_of_jets {u₀ u₁ u₂ : ℝ → ℂ} {v₀ v₁ v₂ : Fin 3 → ℂ}
    (h0 : ![u₀ 0, deriv u₀ 0, iteratedDeriv 2 u₀ 0] = v₀)
    (h1 : ![u₁ 0, deriv u₁ 0, iteratedDeriv 2 u₁ 0] = v₁)
    (h2 : ![u₂ 0, deriv u₂ 0, iteratedDeriv 2 u₂ 0] = v₂) :
    wronskianAt0 u₀ u₁ u₂ = Matrix.of (fun i j : Fin 3 ↦ ![v₀, v₁, v₂] j i) := by
  rw [← h0, ← h1, ← h2]
  ext i j; fin_cases j <;> fin_cases i <;> rfl

private lemma jet3_linear_comb_at0 {u₀ u₁ u₂ : ℝ → ℂ} (α : Fin 3 → ℂ)
    (hc0 : ContDiff ℝ 2 u₀) (hc1 : ContDiff ℝ 2 u₁) (hc2 : ContDiff ℝ 2 u₂) :
    let v : ℝ → ℂ := fun x ↦ α 0 * u₀ x + α 1 * u₁ x + α 2 * u₂ x
    ![v 0, deriv v 0, iteratedDeriv 2 v 0] = wronskianAt0 u₀ u₁ u₂ *ᵥ α := by
  ext i; fin_cases i
  · simp [wronskianAt0, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm]
  · have hd := ((((hc0.differentiable (by norm_num) 0).hasDerivAt.const_mul (α 0)).fun_add
      ((hc1.differentiable (by norm_num) 0).hasDerivAt.const_mul (α 1))).fun_add
      ((hc2.differentiable (by norm_num) 0).hasDerivAt.const_mul (α 2))).deriv
    simpa [wronskianAt0, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm] using hd
  · have ha0 : ContDiffAt ℝ 2 (fun y ↦ α 0 * u₀ y) 0 := (contDiff_const.mul hc0).contDiffAt
    have ha1 : ContDiffAt ℝ 2 (fun y ↦ α 1 * u₁ y) 0 := (contDiff_const.mul hc1).contDiffAt
    have ha2 : ContDiffAt ℝ 2 (fun y ↦ α 2 * u₂ y) 0 := (contDiff_const.mul hc2).contDiffAt
    have hd2 : iteratedDeriv 2 (fun y ↦ α 0 * u₀ y + α 1 * u₁ y + α 2 * u₂ y) 0 =
        α 0 * iteratedDeriv 2 u₀ 0 + α 1 * iteratedDeriv 2 u₁ 0 + α 2 * iteratedDeriv 2 u₂ 0 := by
      rw [iteratedDeriv_fun_add (ha0.add ha1) ha2, iteratedDeriv_fun_add ha0 ha1,
        iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
    simpa [wronskianAt0, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm] using hd2

/-- Any stability eigenfunction is a linear combination of three stability eigenfunctions whose
Wronskian determinant at `x = 0` is nonzero. -/
lemma exists_linear_comb_of_wronskian_det_ne_zero {c : ℝ} {U : ℝ → ℝ} {Λ : ℂ}
    (hU : ContDiff ℝ 2 U) {u₀ u₁ u₂ u : ℝ → ℂ}
    (h0 : IsStabilityEigenfunction c U Λ u₀) (h1 : IsStabilityEigenfunction c U Λ u₁)
    (h2 : IsStabilityEigenfunction c U Λ u₂) (hu : IsStabilityEigenfunction c U Λ u)
    (hdet : (wronskianAt0 u₀ u₁ u₂).det ≠ 0) :
    ∃ α : Fin 3 → ℂ, u = fun x ↦ α 0 * u₀ x + α 1 * u₁ x + α 2 * u₂ x := by
  let W := wronskianAt0 u₀ u₁ u₂
  let α : Fin 3 → ℂ := W⁻¹ *ᵥ ![u 0, deriv u 0, iteratedDeriv 2 u 0]
  have hWα : W *ᵥ α = ![u 0, deriv u 0, iteratedDeriv 2 u 0] := by
    dsimp only [α]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv W (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec]
  refine ⟨α, ?_⟩
  have h0' := (isStabilityEigenfunction_iff ..).mp h0
  have h1' := (isStabilityEigenfunction_iff ..).mp h1
  have h2' := (isStabilityEigenfunction_iff ..).mp h2
  have hv : IsStabilityEigenfunction c U Λ (fun x ↦ α 0 * u₀ x + α 1 * u₁ x + α 2 * u₂ x) := by
    rw [isStabilityEigenfunction_iff]
    refine ⟨((contDiff_const.mul h0'.1).add (contDiff_const.mul h1'.1)).add
      (contDiff_const.mul h2'.1), fun x ↦ ?_⟩
    have hd := ((((h0'.1.differentiable (by norm_num) x).hasDerivAt.const_mul (α 0)).fun_add
      ((h1'.1.differentiable (by norm_num) x).hasDerivAt.const_mul (α 1))).fun_add
      ((h2'.1.differentiable (by norm_num) x).hasDerivAt.const_mul (α 2))).deriv
    have ha0 : ContDiffAt ℝ 3 (fun y ↦ α 0 * u₀ y) x := (contDiff_const.mul h0'.1).contDiffAt
    have ha1 : ContDiffAt ℝ 3 (fun y ↦ α 1 * u₁ y) x := (contDiff_const.mul h1'.1).contDiffAt
    have ha2 : ContDiffAt ℝ 3 (fun y ↦ α 2 * u₂ y) x := (contDiff_const.mul h2'.1).contDiffAt
    have hd3 : iteratedDeriv 3 (fun y ↦ α 0 * u₀ y + α 1 * u₁ y + α 2 * u₂ y) x =
        α 0 * iteratedDeriv 3 u₀ x + α 1 * iteratedDeriv 3 u₁ x + α 2 * iteratedDeriv 3 u₂ x := by
      rw [iteratedDeriv_fun_add (ha0.add ha1) ha2, iteratedDeriv_fun_add ha0 ha1,
        iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
    rw [hd, hd3]; linear_combination α 0 * h0'.2 x + α 1 * h1'.2 x + α 2 * h2'.2 x
  have hinit : (![u 0, deriv u 0, iteratedDeriv 2 u 0] : Fin 3 → ℂ) =
      ![α 0 * u₀ 0 + α 1 * u₁ 0 + α 2 * u₂ 0,
        deriv (fun x ↦ α 0 * u₀ x + α 1 * u₁ x + α 2 * u₂ x) 0,
        iteratedDeriv 2 (fun x ↦ α 0 * u₀ x + α 1 * u₁ x + α 2 * u₂ x) 0] := by
    rw [jet3_linear_comb_at0 α (h0'.1.of_le (by norm_num)) (h1'.1.of_le (by norm_num))
      (h2'.1.of_le (by norm_num)), hWα]
  have hM := continuous_stabilityCLM (c := c) hU Λ
  ext x
  have eu := TauCeti.eq_dysonSeriesLeft_apply hM (hasDerivAt_jet3_of_isStabilityEigenfunction hu) x
  have ev := TauCeti.eq_dysonSeriesLeft_apply hM (hasDerivAt_jet3_of_isStabilityEigenfunction hv) x
  have hwx : (![u x, deriv u x, iteratedDeriv 2 u x] : Fin 3 → ℂ) =
      ![α 0 * u₀ x + α 1 * u₁ x + α 2 * u₂ x,
        deriv (fun y ↦ α 0 * u₀ y + α 1 * u₁ y + α 2 * u₂ y) x,
        iteratedDeriv 2 (fun y ↦ α 0 * u₀ y + α 1 * u₁ y + α 2 * u₂ y) x] := by
    rw [eu, ev, hinit]
  simpa using congr_fun hwx 0

/-- Linear independence of `C^2` functions with nonvanishing Wronskian determinant at `x = 0`. -/
lemma linearIndependent_of_wronskian_det_ne_zero {u₀ u₁ u₂ : ℝ → ℂ}
    (hc0 : ContDiff ℝ 2 u₀) (hc1 : ContDiff ℝ 2 u₁) (hc2 : ContDiff ℝ 2 u₂)
    (hdet : (wronskianAt0 u₀ u₁ u₂).det ≠ 0) :
    ∀ α : Fin 3 → ℂ, (∀ x : ℝ, α 0 * u₀ x + α 1 * u₁ x + α 2 * u₂ x = 0) → α = 0 := by
  intro α hzero
  have hW0 : wronskianAt0 u₀ u₁ u₂ *ᵥ α = 0 := by
    rw [← jet3_linear_comb_at0 α hc0 hc1 hc2, show (fun x ↦ α 0 * u₀ x + α 1 * u₁ x + α 2 * u₂ x) =
      fun _ ↦ (0 : ℂ) from funext hzero]
    ext i; fin_cases i <;> simp
  have hinv := congr_arg (fun v ↦ (wronskianAt0 u₀ u₁ u₂)⁻¹ *ᵥ v) hW0
  rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
    Matrix.one_mulVec, Matrix.mulVec_zero] at hinv

private lemma exists_eval_matrix_det_ne_zero {u₀ u₁ u₂ : ℝ → ℂ}
    (hli : ∀ α : Fin 3 → ℂ, (∀ x : ℝ, α 0 * u₀ x + α 1 * u₁ x + α 2 * u₂ x = 0) → α = 0) :
    ∃ x : Fin 3 → ℝ, (Matrix.of (fun i j : Fin 3 ↦ ![u₀, u₁, u₂] j (x i))).det ≠ 0 := by
  have hx0_ex : ∃ x₀ : ℝ, u₀ x₀ ≠ 0 := by
    by_contra h; push Not at h
    exact one_ne_zero (congr_fun (hli ![1, 0, 0] fun y ↦ by simp [h y]) 0)
  obtain ⟨x₀, hx₀⟩ := hx0_ex
  let r₀ : ℂ := u₁ x₀ / u₀ x₀
  have hx1_ex : ∃ x₁ : ℝ, u₁ x₁ - r₀ * u₀ x₁ ≠ 0 := by
    by_contra h; push Not at h
    exact one_ne_zero (congr_fun (hli ![-r₀, 1, 0] fun y ↦ by simp; linear_combination h y) 1)
  obtain ⟨x₁, hx₁⟩ := hx1_ex
  have hdet2 : u₀ x₀ * u₁ x₁ - u₀ x₁ * u₁ x₀ ≠ 0 := by
    rw [show u₀ x₀ * u₁ x₁ - u₀ x₁ * u₁ x₀ = u₀ x₀ * (u₁ x₁ - r₀ * u₀ x₁) by
      dsimp only [r₀]; field_simp [hx₀]]
    exact mul_ne_zero hx₀ hx₁
  let a : ℂ := (u₂ x₀ * u₁ x₁ - u₂ x₁ * u₁ x₀) / (u₀ x₀ * u₁ x₁ - u₀ x₁ * u₁ x₀)
  let b : ℂ := (u₀ x₀ * u₂ x₁ - u₀ x₁ * u₂ x₀) / (u₀ x₀ * u₁ x₁ - u₀ x₁ * u₁ x₀)
  have ha_mul : (u₀ x₀ * u₁ x₁ - u₀ x₁ * u₁ x₀) * a = u₂ x₀ * u₁ x₁ - u₂ x₁ * u₁ x₀ :=
    mul_div_cancel₀ _ hdet2
  have hb_mul : (u₀ x₀ * u₁ x₁ - u₀ x₁ * u₁ x₀) * b = u₀ x₀ * u₂ x₁ - u₀ x₁ * u₂ x₀ :=
    mul_div_cancel₀ _ hdet2
  have hx2_ex : ∃ x₂ : ℝ, u₂ x₂ - a * u₀ x₂ - b * u₁ x₂ ≠ 0 := by
    by_contra h; push Not at h
    exact one_ne_zero (congr_fun (hli ![-a, -b, 1] fun y ↦ by simp; linear_combination h y) 2)
  obtain ⟨x₂, hx₂⟩ := hx2_ex
  refine ⟨![x₀, x₁, x₂], ?_⟩
  have hdet3 : (Matrix.of (fun i j : Fin 3 ↦ ![u₀, u₁, u₂] j (![x₀, x₁, x₂] i))).det =
      (u₀ x₀ * u₁ x₁ - u₀ x₁ * u₁ x₀) * (u₂ x₂ - a * u₀ x₂ - b * u₁ x₂) := by
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination u₀ x₂ * ha_mul + u₁ x₂ * hb_mul
  rw [hdet3]; exact mul_ne_zero hdet2 hx₂

private lemma exists_lt_pow_real {r : ℝ} (hr : 1 < r) (B : ℝ) : ∃ m : ℕ, B < r ^ m := by
  have hd : 0 < r - 1 := sub_pos.mpr hr
  obtain ⟨m, hm⟩ := exists_nat_gt (B / (r - 1))
  have h1 : B < (m : ℝ) * (r - 1) := (div_lt_iff₀ hd).mp hm
  have h2 : 1 + (m : ℝ) * (r - 1) ≤ r ^ m := by
    simpa [add_sub_cancel] using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ r - 1) m
  exact ⟨m, by linarith⟩

/-- Any nontrivial linear combination of linearly independent functions whose `L`-shifts transform
by an upper-triangular matrix with off-unit-circle diagonal entries is unbounded on `ℝ`. -/
lemma not_isBoundedScalar_of_upperTriangular_shift {L : ℝ} {u₀ u₁ u₂ : ℝ → ℂ}
    {σ₀ σ₁ σ₂ a₁₀ a₂₀ a₂₁ : ℂ} {α : Fin 3 → ℂ}
    (hli : ∀ β : Fin 3 → ℂ, (∀ x : ℝ, β 0 * u₀ x + β 1 * u₁ x + β 2 * u₂ x = 0) → β = 0)
    (hsh0 : ∀ x : ℝ, u₀ (x + L) = σ₀ * u₀ x)
    (hsh1 : ∀ x : ℝ, u₁ (x + L) = a₁₀ * u₀ x + σ₁ * u₁ x)
    (hsh2 : ∀ x : ℝ, u₂ (x + L) = a₂₀ * u₀ x + a₂₁ * u₁ x + σ₂ * u₂ x)
    (hσ0 : σ₀ ≠ 0) (hσ1 : σ₁ ≠ 0) (hσ2 : σ₂ ≠ 0)
    (hn0 : ‖σ₀‖ ≠ 1) (hn1 : ‖σ₁‖ ≠ 1) (hn2 : ‖σ₂‖ ≠ 1) (hα : α ≠ 0) :
    ¬ IsBoundedScalar (fun x ↦ α 0 * u₀ x + α 1 * u₁ x + α 2 * u₂ x) := by
  intro hbdd
  rw [isBoundedScalar_iff] at hbdd; rcases hbdd with ⟨C, hC⟩
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  obtain ⟨xs, hEdet⟩ := exists_eval_matrix_det_ne_zero hli
  let E : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of (fun i j : Fin 3 ↦ ![u₀, u₁, u₂] j (xs i))
  let T : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![σ₀, a₁₀, a₂₀], ![0, σ₁, a₂₁], ![0, 0, σ₂]]
  have hTdet : T.det ≠ 0 := by
    rw [show T.det = σ₀ * σ₁ * σ₂ by rw [Matrix.det_fin_three]; simp [T]]
    exact mul_ne_zero (mul_ne_zero hσ0 hσ1) hσ2
  have hTunit : IsUnit T := (Matrix.isUnit_iff_isUnit_det T).mpr (isUnit_iff_ne_zero.mpr hTdet)
  let UT : (Matrix (Fin 3) (Fin 3) ℂ)ˣ := hTunit.unit
  have hUT_val : (UT : Matrix (Fin 3) (Fin 3) ℂ) = T := hTunit.unit_spec
  let comb : (Fin 3 → ℂ) → ℝ → ℂ := fun β x ↦ β 0 * u₀ x + β 1 * u₁ x + β 2 * u₂ x
  have hstep : ∀ (β : Fin 3 → ℂ) (x : ℝ), comb β (x + L) = comb (T *ᵥ β) x := fun β x ↦ by
    simp only [comb, hsh0 x, hsh1 x, hsh2 x, T, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have hstep_inv : ∀ (β : Fin 3 → ℂ) (x : ℝ),
      comb β (x - L) = comb (((UT⁻¹ : (Matrix (Fin 3) (Fin 3) ℂ)ˣ) : Matrix _ _ _) *ᵥ β) x := by
    intro β x
    have h1 := hstep (((UT⁻¹ : (Matrix (Fin 3) (Fin 3) ℂ)ˣ) : Matrix _ _ _) *ᵥ β) (x - L)
    rw [sub_add_cancel, Matrix.mulVec_mulVec, ← hUT_val, Units.mul_inv, Matrix.one_mulVec] at h1
    exact h1.symm
  let w : ℤ → Fin 3 → ℂ := fun n ↦ ((UT ^ n : (Matrix (Fin 3) (Fin 3) ℂ)ˣ) : Matrix _ _ _) *ᵥ α
  have hw0_eq : w 0 = α := by simp [w]
  have hw_comb : ∀ (n : ℤ) (x : ℝ), comb α (x + (n : ℝ) * L) = comb (w n) x := fun n ↦
    Int.induction_on n (fun x ↦ by simp [w])
      (fun k ih x ↦ by
        rw [show x + (((k : ℤ) + 1 : ℤ) : ℝ) * L = (x + L) + ((k : ℤ) : ℝ) * L by push_cast; ring,
          ih (x + L), hstep (w (k : ℤ)) x]
        congr 1; dsimp only [w]
        rw [Matrix.mulVec_mulVec, ← hUT_val, ← Units.val_mul, add_comm (k : ℤ) 1, _root_.zpow_add,
          zpow_one])
      (fun k ih x ↦ by
        rw [show x + ((-(k : ℤ) - 1 : ℤ) : ℝ) * L = (x - L) + ((-(k : ℤ) : ℤ) : ℝ) * L by
          push_cast; ring, ih (x - L), hstep_inv (w (-(k : ℤ))) x]
        congr 1; dsimp only [w]
        rw [Matrix.mulVec_mulVec, ← Units.val_mul, sub_eq_add_neg, add_comm (-(k : ℤ)) (-1),
          _root_.zpow_add, _root_.zpow_neg_one])
  have hw_bdd : ∃ B : ℝ, ∀ (n : ℤ) (k : Fin 3), ‖w n k‖ ≤ B := by
    refine ⟨(∑ i : Fin 3, ∑ j : Fin 3, ‖E⁻¹ i j‖) * C, fun n k ↦ ?_⟩
    have hEw : E *ᵥ w n = fun i : Fin 3 ↦ comb α (xs i + (n : ℝ) * L) := by
      ext i; rw [hw_comb n (xs i)]
      simp only [E, comb, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    have hw_eq : w n = E⁻¹ *ᵥ (fun i : Fin 3 ↦ comb α (xs i + (n : ℝ) * L)) := by
      rw [← hEw, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul E (isUnit_iff_ne_zero.mpr hEdet),
        Matrix.one_mulVec]
    have hwk : ‖w n k‖ ≤ (∑ j : Fin 3, ‖E⁻¹ k j‖) * C := by
      rw [hw_eq, Matrix.mulVec, dotProduct, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC (xs j + (n : ℝ) * L)) (norm_nonneg _)
    exact hwk.trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun i : Fin 3 ↦ ∑ j : Fin 3, ‖E⁻¹ i j‖)
        (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ norm_nonneg _) (Finset.mem_univ k)) hC0)
  have hw_succ : ∀ n : ℤ, w (n + 1) = T *ᵥ w n := fun n ↦ by
    dsimp only [w]
    rw [Matrix.mulVec_mulVec, ← hUT_val, ← Units.val_mul, add_comm n 1, _root_.zpow_add, zpow_one]
  have hgeom : ∀ (f : ℤ → ℂ) (σ : ℂ), σ ≠ 0 → (∀ n : ℤ, f (n + 1) = σ * f n) →
      ∀ n : ℤ, f n = σ ^ n * f 0 := fun f σ hσ hrec n ↦
    Int.induction_on n (by simp) (fun k ih ↦ by rw [hrec k, ih, zpow_add_one₀ hσ]; ring)
      (fun k ih ↦ by
        have h1 := hrec (-(k : ℤ) - 1); rw [sub_add_cancel] at h1
        rw [show f (-(k : ℤ) - 1) = σ⁻¹ * f (-(k : ℤ)) by rw [h1, inv_mul_cancel_left₀ hσ],
          ih, sub_eq_add_neg, zpow_add₀ hσ, _root_.zpow_neg_one]; ring)
  have hcontra_of : ∀ (k : Fin 3) (σ : ℂ), σ ≠ 0 → ‖σ‖ ≠ 1 → α k ≠ 0 →
      (∀ n : ℤ, w n k = σ ^ n * α k) → False := by
    intro k σ hσ hnorm hαk hwk
    rcases hw_bdd with ⟨B, hB⟩
    have hαpos : 0 < ‖α k‖ := norm_pos_iff.mpr hαk
    rcases lt_or_gt_of_ne hnorm with hlt | hgt
    · obtain ⟨m, hm⟩ := exists_lt_pow_real ((one_lt_inv₀ (norm_pos_iff.mpr hσ)).mpr hlt) (B / ‖α k‖)
      have h1 := hB (-(m : ℤ)) k
      rw [hwk (-(m : ℤ)), norm_mul, norm_zpow, _root_.zpow_neg, zpow_natCast, ← inv_pow] at h1
      linarith [(div_lt_iff₀ hαpos).mp hm]
    · obtain ⟨m, hm⟩ := exists_lt_pow_real hgt (B / ‖α k‖)
      have h1 := hB (m : ℤ) k
      rw [hwk (m : ℤ), norm_mul, norm_zpow, zpow_natCast] at h1
      linarith [(div_lt_iff₀ hαpos).mp hm]
  have hw2 : ∀ n : ℤ, w n 2 = σ₂ ^ n * α 2 := fun n ↦ by
    simpa [hw0_eq] using hgeom (fun m ↦ w m 2) σ₂ hσ2 (fun m ↦ by
      rw [hw_succ m]; simp [T, Matrix.mulVec, dotProduct, Fin.sum_univ_three]) n
  by_cases hα2 : α 2 ≠ 0
  · exact hcontra_of 2 σ₂ hσ2 hn2 hα2 hw2
  · push Not at hα2
    have hw2_zero : ∀ n : ℤ, w n 2 = 0 := fun n ↦ by rw [hw2 n, hα2, mul_zero]
    have hw1 : ∀ n : ℤ, w n 1 = σ₁ ^ n * α 1 := fun n ↦ by
      simpa [hw0_eq] using hgeom (fun m ↦ w m 1) σ₁ hσ1 (fun m ↦ by
        rw [hw_succ m]; simp [T, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hw2_zero m]) n
    by_cases hα1 : α 1 ≠ 0
    · exact hcontra_of 1 σ₁ hσ1 hn1 hα1 hw1
    · push Not at hα1
      have hw1_zero : ∀ n : ℤ, w n 1 = 0 := fun n ↦ by rw [hw1 n, hα1, mul_zero]
      have hw0 : ∀ n : ℤ, w n 0 = σ₀ ^ n * α 0 := fun n ↦ by
        simpa [hw0_eq] using hgeom (fun m ↦ w m 0) σ₀ hσ0 (fun m ↦ by
          rw [hw_succ m]
          simp [T, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hw1_zero m, hw2_zero m]) n
      exact hcontra_of 0 σ₀ hσ0 hn0
        (fun h0 ↦ hα (by ext i; fin_cases i <;> simp [h0, hα1, hα2])) hw0

/-! ### 3. Lax Hierarchy, Initial Vectors, and Wronskian Determinants -/

/-- For real `b` and `Ω` with nonzero real part, `b^2 + Ω^2 ≠ 0`. -/
lemma b_sq_add_omega_sq_ne_zero (b : ℝ) {Ω : ℂ} (hΩ : Ω.re ≠ 0) :
    (b : ℂ) ^ 2 + Ω ^ 2 ≠ 0 := by
  intro h
  have him : 2 * Ω.re * Ω.im = 0 := by
    have h0 := congr_arg Complex.im h
    simp only [Complex.add_im, sq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_mul, add_zero, zero_add, Complex.zero_im] at h0
    linarith
  have hΩim : Ω.im = 0 := by
    rcases mul_eq_zero.mp (show Ω.re * Ω.im = 0 by linarith) with hr | hi
    · exact (hΩ hr).elim
    · exact hi
  have hre : b ^ 2 + Ω.re ^ 2 = 0 := by
    have h0 := congr_arg Complex.re h
    simp only [Complex.add_re, sq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, hΩim, Complex.zero_re] at h0
    linarith
  nlinarith [sq_pos_of_ne_zero hΩ, sq_nonneg b]

/-- Vieta factorization of the cubic polynomial in `z = λ^2` associated with
`charPolyP c d b λ = Ω^2`. -/
lemma exists_cubic_roots_charPolyP (c d b Ω : ℂ) :
    ∃ z₁ z₂ z₃ : ℂ,
      16 * (z₁ + z₂ + z₃) = 8 * c ∧
      16 * (z₁ * z₂ + z₁ * z₃ + z₂ * z₃) = c ^ 2 + 4 * d ∧
      16 * (z₁ * z₂ * z₃) = b ^ 2 + Ω ^ 2 := by
  let f : Polynomial ℂ :=
    Polynomial.C 16 * Polynomial.X ^ 3 - Polynomial.C (8 * c) * Polynomial.X ^ 2 +
      Polynomial.C (c ^ 2 + 4 * d) * Polynomial.X - Polynomial.C (b ^ 2 + Ω ^ 2)
  have hf3 : f.coeff 3 = 16 := by
    simp only [f, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  have hdeg : 0 < f.degree :=
    lt_of_lt_of_le (by decide : (0 : WithBot ℕ) < (3 : ℕ))
      (Polynomial.le_degree_of_ne_zero (by rw [hf3]; norm_num))
  obtain ⟨z₁, hz₁⟩ := Complex.exists_root hdeg
  have hev : 16 * z₁ ^ 3 - 8 * c * z₁ ^ 2 + (c ^ 2 + 4 * d) * z₁ - (b ^ 2 + Ω ^ 2) = 0 := by
    simpa [f, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X] using hz₁
  let p : ℂ := 16 * z₁ - 8 * c
  let q : ℂ := 16 * z₁ ^ 2 - 8 * c * z₁ + (c ^ 2 + 4 * d)
  obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq (p ^ 2 - 64 * q) (by norm_num : 0 < 2)
  refine ⟨z₁, (-p + δ) / 32, (-p - δ) / 32, ?_, ?_, ?_⟩
  · dsimp only [p]; ring
  · dsimp only [p, q]; linear_combination -hδ / 64
  · dsimp only [p, q]; linear_combination -z₁ * hδ / 64 + hev

/-- Derivative of `laxL u λ` with respect to the spectral parameter `λ`. -/
def laxL1 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![0, -1]]

lemma laxL1_def : laxL1 = Matrix.of ![![1, 0], ![0, -1]] := by rfl

@[simp]
lemma laxL1_mulVec (p q : ℂ) : laxL1 *ᵥ ![p, q] = ![p, -q] := by
  ext i; fin_cases i <;> simp [laxL1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- First `λ`-derivative of the traveling-wave Lax matrix `travelingLaxA`. -/
def travelingLaxA1 (c U U' lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of
    ![![-12 * lam ^ 2 - 2 * U ^ 2 + c, -8 * lam * U - 2 * U'],
      ![8 * lam * U - 2 * U', 12 * lam ^ 2 + 2 * U ^ 2 - c]]

lemma travelingLaxA1_def (c U U' lam : ℂ) :
    travelingLaxA1 c U U' lam =
      Matrix.of
        ![![-12 * lam ^ 2 - 2 * U ^ 2 + c, -8 * lam * U - 2 * U'],
          ![8 * lam * U - 2 * U', 12 * lam ^ 2 + 2 * U ^ 2 - c]] := by rfl

@[simp] lemma travelingLaxA1_apply_zero_zero (c U U' lam : ℂ) :
    travelingLaxA1 c U U' lam 0 0 = -12 * lam ^ 2 - 2 * U ^ 2 + c := by rfl
@[simp] lemma travelingLaxA1_apply_zero_one (c U U' lam : ℂ) :
    travelingLaxA1 c U U' lam 0 1 = -8 * lam * U - 2 * U' := by rfl
@[simp] lemma travelingLaxA1_apply_one_zero (c U U' lam : ℂ) :
    travelingLaxA1 c U U' lam 1 0 = 8 * lam * U - 2 * U' := by rfl
@[simp] lemma travelingLaxA1_apply_one_one (c U U' lam : ℂ) :
    travelingLaxA1 c U U' lam 1 1 = 12 * lam ^ 2 + 2 * U ^ 2 - c := by rfl

/-- Second `λ`-derivative of the traveling-wave Lax matrix `travelingLaxA`. -/
def travelingLaxA2 (U lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![-24 * lam, -8 * U], ![8 * U, 24 * lam]]

lemma travelingLaxA2_def (U lam : ℂ) :
    travelingLaxA2 U lam = Matrix.of ![![-24 * lam, -8 * U], ![8 * U, 24 * lam]] := by rfl

@[simp] lemma travelingLaxA2_apply_zero_zero (U lam : ℂ) :
    travelingLaxA2 U lam 0 0 = -24 * lam := by rfl
@[simp] lemma travelingLaxA2_apply_zero_one (U lam : ℂ) :
    travelingLaxA2 U lam 0 1 = -8 * U := by rfl
@[simp] lemma travelingLaxA2_apply_one_zero (U lam : ℂ) :
    travelingLaxA2 U lam 1 0 = 8 * U := by rfl
@[simp] lemma travelingLaxA2_apply_one_one (U lam : ℂ) :
    travelingLaxA2 U lam 1 1 = 24 * lam := by rfl

/-- Continuity of the spatial AKNS Lax operator curve `x ↦ matCLM (laxL (U x) λ)`. -/
lemma continuous_laxCLM {U : ℝ → ℝ} (hU : ContDiff ℝ 2 U) (lam : ℂ) :
    Continuous (fun x : ℝ ↦ matCLM (laxL (U x : ℂ) lam)) := by
  have hUc : Continuous (fun x : ℝ ↦ (U x : ℂ)) := Complex.continuous_ofReal.comp hU.continuous
  refine continuous_matCLM fun i j ↦ ?_
  match i, j with
  | 0, 0 => simp only [laxL_apply_zero_zero]; exact continuous_const
  | 0, 1 => simp only [laxL_apply_zero_one]; exact hUc
  | 1, 0 => simp only [laxL_apply_one_zero]; exact hUc.neg
  | 1, 1 => simp only [laxL_apply_one_one]; exact continuous_const

/-- Spatial derivative identity for `travelingLaxA1` along a `C^2` profile `U`. -/
lemma hasDerivAt_travelingLaxA1_entry {c : ℝ} {U : ℝ → ℝ} (hU : ContDiff ℝ 2 U)
    (lam : ℂ) (x : ℝ) (i j : Fin 2) :
    HasDerivAt
      (fun y : ℝ ↦ travelingLaxA1 (c : ℂ) (U y : ℂ) ((deriv U y : ℝ) : ℂ) lam i j)
      ((laxL (U x : ℂ) lam * travelingLaxA1 (c : ℂ) (U x : ℂ) ((deriv U x : ℝ) : ℂ) lam -
        travelingLaxA1 (c : ℂ) (U x : ℂ) ((deriv U x : ℝ) : ℂ) lam * laxL (U x : ℂ) lam +
        (laxL1 * travelingLaxA (c : ℂ) (U x : ℂ) ((deriv U x : ℝ) : ℂ)
            ((iteratedDeriv 2 U x : ℝ) : ℂ) lam -
          travelingLaxA (c : ℂ) (U x : ℂ) ((deriv U x : ℝ) : ℂ)
            ((iteratedDeriv 2 U x : ℝ) : ℂ) lam * laxL1)) i j) x := by
  obtain ⟨hU1, hU2⟩ := rev_contDiff_two_hasDerivAt hU
  have hu : HasDerivAt (fun y : ℝ ↦ (U y : ℂ)) ((deriv U x : ℝ) : ℂ) x := (hU1 x).ofReal_comp
  have hu' : HasDerivAt (fun y : ℝ ↦ ((deriv U y : ℝ) : ℂ))
      ((iteratedDeriv 2 U x : ℝ) : ℂ) x := (hU2 x).ofReal_comp
  have hu2 : HasDerivAt (fun y : ℝ ↦ (U y : ℂ) ^ 2)
      (2 * (U x : ℂ) * ((deriv U x : ℝ) : ℂ)) x := by
    convert hu.pow 2 using 1; simp [mul_comm]
  match i, j with
  | 0, 0 =>
    simp only [travelingLaxA1_apply_zero_zero]
    convert ((hasDerivAt_const x (-12 * lam ^ 2)).fun_sub (hu2.const_mul 2)).fun_add
      (hasDerivAt_const x (c : ℂ)) using 1
    simp [laxL1, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]; ring
  | 0, 1 =>
    simp only [travelingLaxA1_apply_zero_one]
    convert (hu.const_mul (-8 * lam)).fun_sub (hu'.const_mul 2) using 1
    simp [laxL1, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]; ring
  | 1, 0 =>
    simp only [travelingLaxA1_apply_one_zero]
    convert (hu.const_mul (8 * lam)).fun_sub (hu'.const_mul 2) using 1
    simp [laxL1, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]; ring
  | 1, 1 =>
    simp only [travelingLaxA1_apply_one_one]
    convert ((hasDerivAt_const x (12 * lam ^ 2)).fun_add (hu2.const_mul 2)).fun_sub
      (hasDerivAt_const x (c : ℂ)) using 1
    simp [laxL1, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]; ring

/-- Spatial derivative identity for `travelingLaxA2` along a `C^2` profile `U`. -/
lemma hasDerivAt_travelingLaxA2_entry {c : ℝ} {U : ℝ → ℝ} (hU : ContDiff ℝ 2 U)
    (lam : ℂ) (x : ℝ) (i j : Fin 2) :
    HasDerivAt
      (fun y : ℝ ↦ travelingLaxA2 (U y : ℂ) lam i j)
      ((laxL (U x : ℂ) lam * travelingLaxA2 (U x : ℂ) lam -
        travelingLaxA2 (U x : ℂ) lam * laxL (U x : ℂ) lam +
        (2 : ℂ) • (laxL1 * travelingLaxA1 (c : ℂ) (U x : ℂ) ((deriv U x : ℝ) : ℂ) lam -
          travelingLaxA1 (c : ℂ) (U x : ℂ) ((deriv U x : ℝ) : ℂ) lam * laxL1)) i j) x := by
  obtain ⟨hU1, _⟩ := rev_contDiff_two_hasDerivAt hU
  have hu : HasDerivAt (fun y : ℝ ↦ (U y : ℂ)) ((deriv U x : ℝ) : ℂ) x := (hU1 x).ofReal_comp
  match i, j with
  | 0, 0 =>
    simp only [travelingLaxA2_apply_zero_zero]
    convert hasDerivAt_const x (-24 * lam) using 1
    simp [laxL1, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]; ring
  | 0, 1 =>
    simp only [travelingLaxA2_apply_zero_one]
    convert hu.const_mul (-8) using 1
    simp [laxL1, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]; ring
  | 1, 0 =>
    simp only [travelingLaxA2_apply_one_zero]
    convert hu.const_mul 8 using 1
    simp [laxL1, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]; ring
  | 1, 1 =>
    simp only [travelingLaxA2_apply_one_one]
    convert hasDerivAt_const x (24 * lam) using 1
    simp [laxL1, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]; ring

/-- Any two eigenvectors of a traceless `2 × 2` complex matrix for the same nonzero eigenvalue `Ω`
are scalar multiples of one another. -/
lemma exists_smul_of_traceless_eigenvector {A : Matrix (Fin 2) (Fin 2) ℂ} {Ω : ℂ}
    {v w : Fin 2 → ℂ} (hΩ : Ω ≠ 0) (htr : A.trace = 0) (hv : v ≠ 0)
    (hAv : A *ᵥ v = Ω • v) (hAw : A *ᵥ w = Ω • w) : ∃ ρ : ℂ, w = ρ • v := by
  have htr' : A 0 0 + A 1 1 = 0 := by rwa [Matrix.trace_fin_two] at htr
  have hv0 : (A 0 0 - Ω) * v 0 + A 0 1 * v 1 = 0 := by
    have h := congr_fun hAv 0; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h
    linear_combination h
  have hv1 : A 1 0 * v 0 + (A 1 1 - Ω) * v 1 = 0 := by
    have h := congr_fun hAv 1; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h
    linear_combination h
  have hw0 : (A 0 0 - Ω) * w 0 + A 0 1 * w 1 = 0 := by
    have h := congr_fun hAw 0; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h
    linear_combination h
  have hw1 : A 1 0 * w 0 + (A 1 1 - Ω) * w 1 = 0 := by
    have h := congr_fun hAw 1; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h
    linear_combination h
  have hdet0 : (A 0 0 - Ω) * (v 0 * w 1 - v 1 * w 0) = 0 := by
    by_cases h01 : A 0 1 = 0
    · rw [h01, zero_mul, add_zero] at hv0 hw0; linear_combination w 1 * hv0 - v 1 * hw0
    · rw [(mul_eq_zero.mp (show A 0 1 * (v 0 * w 1 - v 1 * w 0) = 0 by
        linear_combination v 0 * hw0 - w 0 * hv0)).resolve_left h01, mul_zero]
  have hdet1 : (A 1 1 - Ω) * (v 0 * w 1 - v 1 * w 0) = 0 := by
    by_cases h10 : A 1 0 = 0
    · rw [h10, zero_mul, zero_add] at hv1 hw1; linear_combination v 0 * hw1 - w 0 * hv1
    · rw [(mul_eq_zero.mp (show A 1 0 * (v 0 * w 1 - v 1 * w 0) = 0 by
        linear_combination w 1 * hv1 - v 1 * hw1)).resolve_left h10, mul_zero]
  have hcross : v 0 * w 1 - v 1 * w 0 = 0 :=
    (mul_eq_zero.mp (show ((A 0 0 - Ω) + (A 1 1 - Ω)) * (v 0 * w 1 - v 1 * w 0) = 0 by
      linear_combination hdet0 + hdet1)).resolve_left
      (by rw [show (A 0 0 - Ω) + (A 1 1 - Ω) = -2 * Ω by linear_combination htr']; exact
        mul_ne_zero (by norm_num) hΩ)
  by_cases hv0_ne : v 0 ≠ 0
  · refine ⟨w 0 / v 0, ?_⟩
    ext i; match i with
    | 0 => simp [div_mul_cancel₀ _ hv0_ne]
    | 1 =>
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, ← (show v 0 * w 1 = w 0 * v 1 by linear_combination hcross),
        mul_div_cancel_left₀ _ hv0_ne]
  · push Not at hv0_ne
    have hv1_ne : v 1 ≠ 0 := fun h1 ↦
      hv (by ext i; match i with | 0 => exact hv0_ne | 1 => exact h1)
    refine ⟨w 1 / v 1, ?_⟩
    ext i; match i with
    | 0 =>
      simp only [Pi.smul_apply, smul_eq_mul, hv0_ne, mul_zero]
      rw [hv0_ne, zero_mul, zero_sub, neg_eq_zero] at hcross
      exact (mul_eq_zero.mp hcross).resolve_left hv1_ne
    | 1 => simp [div_mul_cancel₀ _ hv1_ne]

/-- Uniqueness for the homogeneous spatial AKNS Lax ODE with zero initial condition at `x = 0`. -/
lemma eq_zero_of_laxODE_zero {U : ℝ → ℝ} (hU : ContDiff ℝ 2 U) {lam : ℂ}
    {w : ℝ → Fin 2 → ℂ} (hwd : ∀ x : ℝ, HasDerivAt w (laxL (U x : ℂ) lam *ᵥ w x) x)
    (hw0 : w 0 = 0) (x : ℝ) : w x = 0 := by
  have h := TauCeti.eq_dysonSeriesLeft_apply (continuous_laxCLM hU lam) hwd x
  rw [hw0, map_zero] at h; exact h

/-- `C^3` regularity of solutions to the inhomogeneous spatial AKNS Lax ODE with `C^2` forcing. -/
lemma contDiff_three_of_hasDerivAt_lax_inhom {U : ℝ → ℝ} (hU : ContDiff ℝ 2 U) {lam : ℂ}
    {p q f g : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hp : ∀ x : ℝ, HasDerivAt p (lam * p x + (U x : ℂ) * q x + f x) x)
    (hq : ∀ x : ℝ, HasDerivAt q (-(U x : ℂ) * p x - lam * q x + g x) x) :
    ContDiff ℝ 3 p ∧ ContDiff ℝ 3 q := by
  have hp_diff : Differentiable ℝ p := fun x ↦ (hp x).differentiableAt
  have hq_diff : Differentiable ℝ q := fun x ↦ (hq x).differentiableAt
  have hdp : deriv p = fun x ↦ lam * p x + (U x : ℂ) * q x + f x := funext fun x ↦ (hp x).deriv
  have hdq : deriv q = fun x ↦ -(U x : ℂ) * p x - lam * q x + g x := funext fun x ↦ (hq x).deriv
  have hUc : ContDiff ℝ 2 (fun x ↦ (U x : ℂ)) := Complex.ofRealCLM.contDiff.comp hU
  have step : ∀ {n : ℕ}, (n : ℕ∞) ≤ 2 → ContDiff ℝ n p → ContDiff ℝ n q →
      ContDiff ℝ (n + 1 : ℕ) p ∧ ContDiff ℝ (n + 1 : ℕ) q := fun {n} hn hp_n hq_n ↦
    ⟨(contDiff_succ_iff_deriv (n := n)).mpr ⟨hp_diff, by simp, by
        rw [hdp]
        exact ((contDiff_const.mul hp_n).add ((hUc.of_le (by exact_mod_cast hn)).mul hq_n)).add
          (hf.of_le (by exact_mod_cast hn))⟩,
     (contDiff_succ_iff_deriv (n := n)).mpr ⟨hq_diff, by simp, by
        rw [hdq]
        exact (((hUc.of_le (by exact_mod_cast hn)).neg.mul hp_n).sub
          (contDiff_const.mul hq_n)).add (hg.of_le (by exact_mod_cast hn))⟩⟩
  have h1 := step (n := 0) (by norm_num) (contDiff_zero.mpr hp_diff.continuous)
    (contDiff_zero.mpr hq_diff.continuous)
  have h2 := step (n := 1) (by norm_num) h1.1 h1.2
  exact step (n := 2) (by norm_num) h2.1 h2.2

/-- Leibniz formula for `iteratedDeriv 2 (f * g)` in terms of explicit derivative functions. -/
lemma iteratedDeriv_two_mul {f f1 f2 g g1 g2 : ℝ → ℂ}
    (hf1 : ∀ x : ℝ, HasDerivAt f (f1 x) x) (hf2 : ∀ x : ℝ, HasDerivAt f1 (f2 x) x)
    (hg1 : ∀ x : ℝ, HasDerivAt g (g1 x) x) (hg2 : ∀ x : ℝ, HasDerivAt g1 (g2 x) x) (x : ℝ) :
    iteratedDeriv 2 (fun y : ℝ ↦ f y * g y) x = f2 x * g x + 2 * f1 x * g1 x + f x * g2 x := by
  have hd1 : deriv (fun y : ℝ ↦ f y * g y) = fun y : ℝ ↦ f1 y * g y + f y * g1 y :=
    funext fun y ↦ ((hf1 y).mul (hg1 y)).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
  have hd2 : HasDerivAt (fun z ↦ f1 z * g z + f z * g1 z)
      (f2 x * g x + 2 * f1 x * g1 x + f x * g2 x) x := by
    convert ((hf2 x).mul (hg1 x)).fun_add ((hf1 x).mul (hg2 x)) using 1; ring
  exact hd2.deriv

/-- Leibniz formula for `iteratedDeriv 3 (f * g)` in terms of explicit derivative functions. -/
lemma iteratedDeriv_three_mul {f f1 f2 f3 g g1 g2 g3 : ℝ → ℂ}
    (hf1 : ∀ x : ℝ, HasDerivAt f (f1 x) x) (hf2 : ∀ x : ℝ, HasDerivAt f1 (f2 x) x)
    (hf3 : ∀ x : ℝ, HasDerivAt f2 (f3 x) x) (hg1 : ∀ x : ℝ, HasDerivAt g (g1 x) x)
    (hg2 : ∀ x : ℝ, HasDerivAt g1 (g2 x) x) (hg3 : ∀ x : ℝ, HasDerivAt g2 (g3 x) x) (x : ℝ) :
    iteratedDeriv 3 (fun y : ℝ ↦ f y * g y) x =
      f3 x * g x + 3 * f2 x * g1 x + 3 * f1 x * g2 x + f x * g3 x := by
  have hd2 : iteratedDeriv 2 (fun y : ℝ ↦ f y * g y) =
      fun y : ℝ ↦ f2 y * g y + 2 * f1 y * g1 y + f y * g2 y :=
    funext fun y ↦ iteratedDeriv_two_mul hf1 hf2 hg1 hg2 y
  rw [iteratedDeriv_succ, hd2]
  have hd3 : HasDerivAt (fun y ↦ f2 y * g y + 2 * f1 y * g1 y + f y * g2 y)
      (f3 x * g x + 3 * f2 x * g1 x + 3 * f1 x * g2 x + f x * g3 x) x := by
    convert (((hf3 x).mul (hg1 x)).fun_add (((hf2 x).const_mul 2).mul (hg2 x))).fun_add
      ((hf1 x).mul (hg3 x)) using 1
    ring
  exact hd3.deriv

/-- Explicit 3-jet derivative relations for solutions of the inhomogeneous spatial Lax ODE. -/
lemma hasDerivAt_lax_inhom_jet3 {U : ℝ → ℝ} (hU : ContDiff ℝ 2 U) {lam : ℂ}
    {p q f f1 f2 g g1 g2 : ℝ → ℂ}
    (hp : ∀ x : ℝ, HasDerivAt p (lam * p x + (U x : ℂ) * q x + f x) x)
    (hq : ∀ x : ℝ, HasDerivAt q (-(U x : ℂ) * p x - lam * q x + g x) x)
    (hf1 : ∀ x : ℝ, HasDerivAt f (f1 x) x) (hf2 : ∀ x : ℝ, HasDerivAt f1 (f2 x) x)
    (hg1 : ∀ x : ℝ, HasDerivAt g (g1 x) x) (hg2 : ∀ x : ℝ, HasDerivAt g1 (g2 x) x) :
    let p1 := fun x ↦ lam * p x + (U x : ℂ) * q x + f x
    let q1 := fun x ↦ -(U x : ℂ) * p x - lam * q x + g x
    let p2 := fun x ↦ lam * p1 x + ((deriv U x : ℝ) : ℂ) * q x + (U x : ℂ) * q1 x + f1 x
    let q2 := fun x ↦ -((deriv U x : ℝ) : ℂ) * p x - (U x : ℂ) * p1 x - lam * q1 x + g1 x
    let p3 := fun x ↦ lam * p2 x + ((iteratedDeriv 2 U x : ℝ) : ℂ) * q x +
      2 * ((deriv U x : ℝ) : ℂ) * q1 x + (U x : ℂ) * q2 x + f2 x
    let q3 := fun x ↦ -((iteratedDeriv 2 U x : ℝ) : ℂ) * p x -
      2 * ((deriv U x : ℝ) : ℂ) * p1 x - (U x : ℂ) * p2 x - lam * q2 x + g2 x
    (∀ x, HasDerivAt p1 (p2 x) x) ∧ (∀ x, HasDerivAt q1 (q2 x) x) ∧
      (∀ x, HasDerivAt p2 (p3 x) x) ∧ (∀ x, HasDerivAt q2 (q3 x) x) := by
  obtain ⟨hU1, hU2⟩ := rev_contDiff_two_hasDerivAt hU
  have h1 : ∀ x, HasDerivAt (fun y ↦ lam * p y + (U y : ℂ) * q y + f y)
      (lam * (lam * p x + (U x : ℂ) * q x + f x) + ((deriv U x : ℝ) : ℂ) * q x +
        (U x : ℂ) * (-(U x : ℂ) * p x - lam * q x + g x) + f1 x) x := fun x ↦ by
    convert (((hp x).const_mul lam).fun_add (((hU1 x).ofReal_comp).mul (hq x))).fun_add
      (hf1 x) using 1; ring
  have h2 : ∀ x, HasDerivAt (fun y ↦ -(U y : ℂ) * p y - lam * q y + g y)
      (-((deriv U x : ℝ) : ℂ) * p x - (U x : ℂ) * (lam * p x + (U x : ℂ) * q x + f x) -
        lam * (-(U x : ℂ) * p x - lam * q x + g x) + g1 x) x := fun x ↦ by
    convert (((((hU1 x).ofReal_comp).fun_neg).mul (hp x)).fun_sub ((hq x).const_mul lam)).fun_add
      (hg1 x) using 1; ring
  refine ⟨h1, h2, fun x ↦ ?_, fun x ↦ ?_⟩
  · convert ((((h1 x).const_mul lam).fun_add (((hU2 x).ofReal_comp).mul (hq x))).fun_add
      (((hU1 x).ofReal_comp).mul (h2 x))).fun_add (hf2 x) using 1; ring
  · convert ((((((hU2 x).ofReal_comp).fun_neg).mul (hp x)).fun_sub
      (((hU1 x).ofReal_comp).mul (h1 x))).fun_sub ((h2 x).const_mul lam)).fun_add (hg2 x) using 1
    ring

/-- Initial Lax eigenvector at `x = 0` selected via `useA : Bool`. -/
def initVec (useA : Bool) (c b u₀ Ω lam : ℂ) : Fin 2 → ℂ :=
  let α := 4 * lam ^ 3 + (2 * u₀ ^ 2 - c) * lam
  let β := 4 * lam ^ 2 * u₀ + b
  if useA then ![-β, α + Ω] else ![Ω - α, β]

lemma initVec_def (useA : Bool) (c b u₀ Ω lam : ℂ) :
    initVec useA c b u₀ Ω lam =
      let α := 4 * lam ^ 3 + (2 * u₀ ^ 2 - c) * lam
      let β := 4 * lam ^ 2 * u₀ + b
      if useA then ![-β, α + Ω] else ![Ω - α, β] := by rfl
@[simp] lemma initVec_true_zero (c b u₀ Ω lam : ℂ) :
    initVec true c b u₀ Ω lam 0 = -(4 * lam ^ 2 * u₀ + b) := by rfl
@[simp] lemma initVec_true_one (c b u₀ Ω lam : ℂ) :
    initVec true c b u₀ Ω lam 1 = 4 * lam ^ 3 + (2 * u₀ ^ 2 - c) * lam + Ω := by rfl
@[simp] lemma initVec_false_zero (c b u₀ Ω lam : ℂ) :
    initVec false c b u₀ Ω lam 0 = Ω - (4 * lam ^ 3 + (2 * u₀ ^ 2 - c) * lam) := by rfl
@[simp] lemma initVec_false_one (c b u₀ Ω lam : ℂ) :
    initVec false c b u₀ Ω lam 1 = 4 * lam ^ 2 * u₀ + b := by rfl

/-- First `λ`-derivative of `initVec` at `x = 0`. -/
def initVec1 (useA : Bool) (c u₀ lam : ℂ) : Fin 2 → ℂ :=
  let α₁ := 12 * lam ^ 2 + (2 * u₀ ^ 2 - c)
  let β₁ := 8 * lam * u₀
  if useA then ![-β₁, α₁] else ![-α₁, β₁]

lemma initVec1_def (useA : Bool) (c u₀ lam : ℂ) :
    initVec1 useA c u₀ lam =
      let α₁ := 12 * lam ^ 2 + (2 * u₀ ^ 2 - c)
      let β₁ := 8 * lam * u₀
      if useA then ![-β₁, α₁] else ![-α₁, β₁] := by rfl
@[simp] lemma initVec1_true_zero (c u₀ lam : ℂ) :
    initVec1 true c u₀ lam 0 = -(8 * lam * u₀) := by rfl
@[simp] lemma initVec1_true_one (c u₀ lam : ℂ) :
    initVec1 true c u₀ lam 1 = 12 * lam ^ 2 + (2 * u₀ ^ 2 - c) := by rfl
@[simp] lemma initVec1_false_zero (c u₀ lam : ℂ) :
    initVec1 false c u₀ lam 0 = -(12 * lam ^ 2 + (2 * u₀ ^ 2 - c)) := by rfl
@[simp] lemma initVec1_false_one (c u₀ lam : ℂ) :
    initVec1 false c u₀ lam 1 = 8 * lam * u₀ := by rfl

/-- Second `λ`-derivative of `initVec` at `x = 0`. -/
def initVec2 (useA : Bool) (u₀ lam : ℂ) : Fin 2 → ℂ :=
  let α₂ := 24 * lam
  let β₂ := 8 * u₀
  if useA then ![-β₂, α₂] else ![-α₂, β₂]

lemma initVec2_def (useA : Bool) (u₀ lam : ℂ) :
    initVec2 useA u₀ lam =
      let α₂ := 24 * lam
      let β₂ := 8 * u₀
      if useA then ![-β₂, α₂] else ![-α₂, β₂] := by rfl
@[simp] lemma initVec2_true_zero (u₀ lam : ℂ) : initVec2 true u₀ lam 0 = -(8 * u₀) := by rfl
@[simp] lemma initVec2_true_one (u₀ lam : ℂ) : initVec2 true u₀ lam 1 = 24 * lam := by rfl
@[simp] lemma initVec2_false_zero (u₀ lam : ℂ) : initVec2 false u₀ lam 0 = -(24 * lam) := by rfl
@[simp] lemma initVec2_false_one (u₀ lam : ℂ) : initVec2 false u₀ lam 1 = 8 * u₀ := by rfl

/-- Scaling factor `s₀` relating the squared-eigenfunction jet at `x = 0` to `basisV`. -/
def scaleS0 (useA : Bool) (c u₀ Ω lam : ℂ) : ℂ :=
  let α := 4 * lam ^ 3 + (2 * u₀ ^ 2 - c) * lam
  if useA then -2 * (α + Ω) else 2 * (Ω - α)

lemma scaleS0_def (useA : Bool) (c u₀ Ω lam : ℂ) :
    scaleS0 useA c u₀ Ω lam =
      let α := 4 * lam ^ 3 + (2 * u₀ ^ 2 - c) * lam
      if useA then -2 * (α + Ω) else 2 * (Ω - α) := by rfl
@[simp] lemma scaleS0_true (c u₀ Ω lam : ℂ) :
    scaleS0 true c u₀ Ω lam = -2 * (4 * lam ^ 3 + (2 * u₀ ^ 2 - c) * lam + Ω) := by rfl
@[simp] lemma scaleS0_false (c u₀ Ω lam : ℂ) :
    scaleS0 false c u₀ Ω lam = 2 * (Ω - (4 * lam ^ 3 + (2 * u₀ ^ 2 - c) * lam)) := by rfl

/-- Whenever `Ω ≠ 0`, at least one branch `useA : Bool` yields `scaleS0 useA c u₀ Ω lam ≠ 0`. -/
lemma exists_useA_scaleS0_ne_zero (c u₀ : ℂ) {Ω : ℂ} (hΩ : Ω ≠ 0) (lam : ℂ) :
    ∃ useA : Bool, scaleS0 useA c u₀ Ω lam ≠ 0 := by
  by_cases h : scaleS0 true c u₀ Ω lam ≠ 0
  · exact ⟨true, h⟩
  · push Not at h
    refine ⟨false, fun hf ↦ hΩ ?_⟩
    simp only [scaleS0_true, scaleS0_false] at h hf
    linear_combination (hf - h) / 4

/-- Leading jet vector `V(z)` at `x = 0` parameterized by `z = λ^2`. -/
def basisV (c b u₀ Ω z : ℂ) : Fin 3 → ℂ :=
  ![Ω, -8 * z ^ 2 + 2 * (c + 2 * u₀ ^ 2) * z + 2 * b * u₀, 4 * Ω * (z - u₀ ^ 2)]

lemma basisV_def (c b u₀ Ω z : ℂ) :
    basisV c b u₀ Ω z =
      ![Ω, -8 * z ^ 2 + 2 * (c + 2 * u₀ ^ 2) * z + 2 * b * u₀, 4 * Ω * (z - u₀ ^ 2)] := by rfl
@[simp] lemma basisV_zero (c b u₀ Ω z : ℂ) : basisV c b u₀ Ω z 0 = Ω := by rfl
@[simp] lemma basisV_one (c b u₀ Ω z : ℂ) :
    basisV c b u₀ Ω z 1 = -8 * z ^ 2 + 2 * (c + 2 * u₀ ^ 2) * z + 2 * b * u₀ := by rfl
@[simp] lemma basisV_two (c b u₀ Ω z : ℂ) :
    basisV c b u₀ Ω z 2 = 4 * Ω * (z - u₀ ^ 2) := by rfl

/-- First `z`-derivative `V'(z)` of the jet vector `basisV` at `x = 0`. -/
def basisV1 (c u₀ Ω z : ℂ) : Fin 3 → ℂ :=
  ![0, -16 * z + 2 * (c + 2 * u₀ ^ 2), 4 * Ω]

lemma basisV1_def (c u₀ Ω z : ℂ) :
    basisV1 c u₀ Ω z = ![0, -16 * z + 2 * (c + 2 * u₀ ^ 2), 4 * Ω] := by rfl
@[simp] lemma basisV1_zero (c u₀ Ω z : ℂ) : basisV1 c u₀ Ω z 0 = 0 := by rfl
@[simp] lemma basisV1_one (c u₀ Ω z : ℂ) :
    basisV1 c u₀ Ω z 1 = -16 * z + 2 * (c + 2 * u₀ ^ 2) := by rfl
@[simp] lemma basisV1_two (c u₀ Ω z : ℂ) : basisV1 c u₀ Ω z 2 = 4 * Ω := by rfl

/-- Constant second `z`-derivative `V''(z)` of the jet vector `basisV` at `x = 0`. -/
def basisV2 : Fin 3 → ℂ := ![0, -16, 0]

lemma basisV2_def : basisV2 = ![0, -16, 0] := by rfl
@[simp] lemma basisV2_zero : basisV2 0 = 0 := by rfl
@[simp] lemma basisV2_one : basisV2 1 = -16 := by rfl
@[simp] lemma basisV2_two : basisV2 2 = 0 := by rfl

/-- Wronskian determinant at `x = 0` for three distinct roots `z₁, z₂, z₃` of the cubic. -/
lemma det_basisV_distinct (c b u₀ Ω z₁ z₂ z₃ s₁ s₂ s₃ : ℂ) :
    (Matrix.of (fun i j : Fin 3 ↦
      ![s₁ • basisV c b u₀ Ω z₁, s₂ • basisV c b u₀ Ω z₂, s₃ • basisV c b u₀ Ω z₃] j i)).det =
      32 * s₁ * s₂ * s₃ * Ω ^ 2 * (z₂ - z₁) * (z₃ - z₁) * (z₃ - z₂) := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Pi.smul_apply, smul_eq_mul, basisV,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- Wronskian determinant at `x = 0` for a double root `z₁ = z₂ ≠ z₃`. -/
lemma det_basisV_double (c b u₀ Ω z₁ z₃ s₁ a e s₃ : ℂ) :
    (Matrix.of (fun i j : Fin 3 ↦
      ![s₁ • basisV c b u₀ Ω z₁, a • basisV c b u₀ Ω z₁ + e • basisV1 c u₀ Ω z₁,
        s₃ • basisV c b u₀ Ω z₃] j i)).det =
      32 * s₁ * e * s₃ * Ω ^ 2 * (z₃ - z₁) ^ 2 := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, basisV, basisV1,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- Wronskian determinant at `x = 0` for a triple root `z₁ = z₂ = z₃`. -/
lemma det_basisV_triple (c b u₀ Ω z₁ s₁ a e f g h : ℂ) :
    (Matrix.of (fun i j : Fin 3 ↦
      ![s₁ • basisV c b u₀ Ω z₁, a • basisV c b u₀ Ω z₁ + e • basisV1 c u₀ Ω z₁,
        f • basisV c b u₀ Ω z₁ + g • basisV1 c u₀ Ω z₁ + h • basisV2] j i)).det =
      64 * s₁ * e * h * Ω ^ 2 := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, basisV, basisV1, basisV2,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- An even function `U : ℝ → ℝ` has `deriv U 0 = 0`. -/
lemma deriv_even_zero {U : ℝ → ℝ} (heven : ∀ x : ℝ, U (-x) = U x) : deriv U 0 = 0 := by
  have hfun : (fun y : ℝ ↦ U (-y)) = U := funext heven
  have h := deriv_comp_neg (f := U) (x := 0); rw [hfun, neg_zero] at h; linarith

/-- Periodicity of `travelingLaxA` along an `L`-periodic second-order traveling-wave profile. -/
lemma periodic_travelingLaxA {c b L : ℝ} {U : ℝ → ℝ} (hper : Function.Periodic U L)
    (hprof : IsTravelingProfile2 c b U) (lam : ℂ) (x : ℝ) :
    travelingLaxA (c : ℂ) (U (x + L) : ℂ) ((deriv U (x + L) : ℝ) : ℂ)
        ((iteratedDeriv 2 U (x + L) : ℝ) : ℂ) lam =
      travelingLaxA (c : ℂ) (U x : ℂ) ((deriv U x : ℝ) : ℂ)
        ((iteratedDeriv 2 U x : ℝ) : ℂ) lam := by
  have hprof' := (isTravelingProfile2_iff c b U).mp hprof
  have hU'' : iteratedDeriv 2 U (x + L) = iteratedDeriv 2 U x := by
    have h1 := hprof'.2 (x + L); have h2 := hprof'.2 x; rw [hper x] at h1; linarith
  rw [hper x, rev_periodic_deriv_of_periodic hper x, hU'']

/-- Eigenvector relation `A(0, λ) v₀ = Ω v₀` at `x = 0` for `initVec`. -/
lemma initVec_eigenvector_at0 (useA : Bool) {c b d u₀ u₀'' Ω lam : ℂ}
    (h4 : u₀'' + 2 * u₀ ^ 3 - c * u₀ = b)
    (h5 : u₀ ^ 4 - c * u₀ ^ 2 - 2 * b * u₀ = d)
    (hP : charPolyP c d b lam = Ω ^ 2) :
    travelingLaxA c u₀ 0 u₀'' lam *ᵥ initVec useA c b u₀ Ω lam =
      Ω • initVec useA c b u₀ Ω lam := by
  rw [charPolyP_apply] at hP
  cases useA
  · ext i; match i with
    | 0 =>
      simp only [initVec_false_zero, initVec_false_one, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, travelingLaxA_apply_zero_zero, travelingLaxA_apply_zero_one,
        Pi.smul_apply, smul_eq_mul]
      linear_combination -(4 * lam ^ 2 * u₀ + b) * h4 + 4 * lam ^ 2 * h5 + hP
    | 1 =>
      simp only [initVec_false_zero, initVec_false_one, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, travelingLaxA_apply_one_zero, travelingLaxA_apply_one_one,
        Pi.smul_apply, smul_eq_mul]
      linear_combination (Ω - (4 * lam ^ 3 + (2 * u₀ ^ 2 - c) * lam)) * h4
  · ext i; match i with
    | 0 =>
      simp only [initVec_true_zero, initVec_true_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        travelingLaxA_apply_zero_zero, travelingLaxA_apply_zero_one, Pi.smul_apply, smul_eq_mul]
      linear_combination -(4 * lam ^ 3 + (2 * u₀ ^ 2 - c) * lam + Ω) * h4
    | 1 =>
      simp only [initVec_true_zero, initVec_true_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        travelingLaxA_apply_one_zero, travelingLaxA_apply_one_one, Pi.smul_apply, smul_eq_mul]
      linear_combination -(4 * lam ^ 2 * u₀ + b) * h4 + 4 * lam ^ 2 * h5 + hP

/-- First-order generalized eigenvector relation at `x = 0` for `(initVec, initVec1)`. -/
lemma initVec1_relation_at0 (useA : Bool) {c b d u₀ u₀'' Ω lam : ℂ}
    (h4 : u₀'' + 2 * u₀ ^ 3 - c * u₀ = b)
    (h5 : u₀ ^ 4 - c * u₀ ^ 2 - 2 * b * u₀ = d)
    (hQ1 : 48 * lam ^ 4 - 16 * c * lam ^ 2 + (c ^ 2 + 4 * d) = 0) :
    travelingLaxA c u₀ 0 u₀'' lam *ᵥ initVec1 useA c u₀ lam +
        travelingLaxA1 c u₀ 0 lam *ᵥ initVec useA c b u₀ Ω lam =
      Ω • initVec1 useA c u₀ lam := by
  cases useA
  · ext i; match i with
    | 0 =>
      simp only [initVec_false_zero, initVec_false_one, initVec1_false_zero, initVec1_false_one,
        travelingLaxA1_apply_zero_zero, travelingLaxA1_apply_zero_one, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, travelingLaxA_apply_zero_zero, travelingLaxA_apply_zero_one,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination -(8 * lam * u₀) * h4 + 8 * lam * h5 + 2 * lam * hQ1
    | 1 =>
      simp only [initVec_false_zero, initVec_false_one, initVec1_false_zero, initVec1_false_one,
        travelingLaxA1_apply_one_zero, travelingLaxA1_apply_one_one, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, travelingLaxA_apply_one_zero, travelingLaxA_apply_one_one,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination -(12 * lam ^ 2 + (2 * u₀ ^ 2 - c)) * h4
  · ext i; match i with
    | 0 =>
      simp only [initVec_true_zero, initVec_true_one, initVec1_true_zero, initVec1_true_one,
        travelingLaxA1_apply_zero_zero, travelingLaxA1_apply_zero_one, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, travelingLaxA_apply_zero_zero, travelingLaxA_apply_zero_one,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination -(12 * lam ^ 2 + (2 * u₀ ^ 2 - c)) * h4
    | 1 =>
      simp only [initVec_true_zero, initVec_true_one, initVec1_true_zero, initVec1_true_one,
        travelingLaxA1_apply_one_zero, travelingLaxA1_apply_one_one, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, travelingLaxA_apply_one_zero, travelingLaxA_apply_one_one,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination -(8 * lam * u₀) * h4 + 8 * lam * h5 + 2 * lam * hQ1

/-- Second-order generalized eigenvector relation at `x = 0` for `(initVec, initVec1, initVec2)`. -/
lemma initVec2_relation_at0 (useA : Bool) {c b d u₀ u₀'' Ω lam : ℂ}
    (h4 : u₀'' + 2 * u₀ ^ 3 - c * u₀ = b)
    (h5 : u₀ ^ 4 - c * u₀ ^ 2 - 2 * b * u₀ = d)
    (hQ1 : 48 * lam ^ 4 - 16 * c * lam ^ 2 + (c ^ 2 + 4 * d) = 0)
    (hQ2 : 96 * lam ^ 2 - 16 * c = 0) :
    travelingLaxA c u₀ 0 u₀'' lam *ᵥ initVec2 useA u₀ lam +
        (2 : ℂ) • (travelingLaxA1 c u₀ 0 lam *ᵥ initVec1 useA c u₀ lam) +
        travelingLaxA2 u₀ lam *ᵥ initVec useA c b u₀ Ω lam =
      Ω • initVec2 useA u₀ lam := by
  cases useA
  · ext i; match i with
    | 0 =>
      simp only [initVec_false_zero, initVec_false_one, initVec1_false_zero, initVec1_false_one,
        initVec2_false_zero, initVec2_false_one, travelingLaxA1_apply_zero_zero,
        travelingLaxA1_apply_zero_one, travelingLaxA2_apply_zero_zero,
        travelingLaxA2_apply_zero_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        travelingLaxA_apply_zero_zero, travelingLaxA_apply_zero_one, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      linear_combination -(8 * u₀) * h4 + 8 * h5 + 2 * hQ1 + 4 * lam ^ 2 * hQ2
    | 1 =>
      simp only [initVec_false_zero, initVec_false_one, initVec1_false_zero, initVec1_false_one,
        initVec2_false_zero, initVec2_false_one, travelingLaxA1_apply_one_zero,
        travelingLaxA1_apply_one_one, travelingLaxA2_apply_one_zero,
        travelingLaxA2_apply_one_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        travelingLaxA_apply_one_zero, travelingLaxA_apply_one_one, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      linear_combination -(24 * lam) * h4
  · ext i; match i with
    | 0 =>
      simp only [initVec_true_zero, initVec_true_one, initVec1_true_zero, initVec1_true_one,
        initVec2_true_zero, initVec2_true_one, travelingLaxA1_apply_zero_zero,
        travelingLaxA1_apply_zero_one, travelingLaxA2_apply_zero_zero,
        travelingLaxA2_apply_zero_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        travelingLaxA_apply_zero_zero, travelingLaxA_apply_zero_one, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      linear_combination -(24 * lam) * h4
    | 1 =>
      simp only [initVec_true_zero, initVec_true_one, initVec1_true_zero, initVec1_true_one,
        initVec2_true_zero, initVec2_true_one, travelingLaxA1_apply_one_zero,
        travelingLaxA1_apply_one_one, travelingLaxA2_apply_one_zero,
        travelingLaxA2_apply_one_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        travelingLaxA_apply_one_zero, travelingLaxA_apply_one_one, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      linear_combination -(8 * u₀) * h4 + 8 * h5 + 2 * hQ1 + 4 * lam ^ 2 * hQ2

end Papers.arxiv_2501_15621
