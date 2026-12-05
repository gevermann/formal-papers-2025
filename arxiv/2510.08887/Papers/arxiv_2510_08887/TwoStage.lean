/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijian Zhang, Mingyao Cui, "Observation
   Matrix Design for Densifying MIMO Channel Estimation via 2D Ice Filling", arXiv:2510.08887
   (v1), https://arxiv.org/abs/2510.08887v1, DOI: https://doi.org/10.1109/TSP.2026.3657342. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_08887/README.md.
-/


public import Papers.arxiv_2510_08887.Defs

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Two-Stage 2DIF Hybrid Transceiver Optimization

Formalization of Section IV (Algorithm 3 `alg:twostage` and Stage-2 alternating updates for digital
combiners, phase-only analog combiners, digital precoders, and Footnote 3 phase-only analog
precoders) of Zijian Zhang and Mingyao Cui, *Observation Matrix Design for Densifying MIMO Channel
Estimation via 2D Ice Filling* (`arXiv:2510.08887v1`, DOI `10.1109/TSP.2026.3657342`), stated on
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers inside
`namespace Papers.arxiv_2510_08887` under standard Lean axioms.

## Main declarations

- `tsFrobeniusObjective_eq_sum_slice` (`eq:P1.2`, `eq:P1.3`): block-slice Frobenius norm
  decomposition.
- `tsDigitalUpdate_eq_sum_normSq_inv`, `tsDigitalUpdate_eq_sum`,
  `tsFrobeniusObjective_eq_tsDigitalUpdate_add`, `tsFrobeniusObjective_tsDigitalUpdate_le`
  (`eq:Dopt`): exact quadratic expansion and global optimality of the digital combiner update.
- `tsFrobeniusObjective_le_surrogate_mul_norm_sq` (`eq:bound1`),
  `frobenius_norm_sq_of_mem_unitModulusAnalogSet`, `tsSurrogateObjective_eq_trace` (`eq:bound2`):
  Cauchy--Schwarz surrogate upper bound and trace expansion on `unitModulusAnalogSet`.
- `tsAnalogUpdate_mem_unitModulusAnalogSet`, `re_trace_conjTranspose_mul_le_tsAnalogUpdate`,
  `tsSurrogateObjective_tsAnalogUpdate_le` (`eq:P1.4`, `eq:Aopt`): feasibility and optimality of
  the phase-only analog combiner update.
- `tsFrobeniusObjective_eq_norm_sq_add_power_mul` (`eq:vq` repaired),
  `exists_counterexample_literal_eq_vq` (explicit `2 × 2` counterexample to the omitted power
  factor `P` in `eq:vq`), `re_dotProduct_le_tsPrecoderUpdate`,
  `tsFrobeniusObjective_tsPrecoderUpdate_le` (`eq:vopt`), `tsAnalogPrecoderUpdate` and
  `tsFrobeniusObjective_tsAnalogPrecoderUpdate_le` (Footnote 3), and `ts_alternating_descent_step`.

## Formalization Notes

In `eq:vq` (`GIF_CE.tex`, lines 1764--1766), the expanded precoder objective omits the transmit
power factor `P` multiplying `‖A_q D_q‖_F^2` when `‖v_q‖^2 = P`. This module proves the repaired
identity with `P * ‖A * D‖^2` (`tsFrobeniusObjective_eq_norm_sq_add_power_mul`) and exhibits an
explicit `2 × 2` counterexample satisfying all standing transceiver constraints
(`exists_counterexample_literal_eq_vq`).
-/

public section

open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace Kronecker Matrix
  MatrixOrder Matrix.Norms.Frobenius

namespace Papers.arxiv_2510_08887

section TwoStage

/-- Decompose the squared Frobenius norm of a block-stacked `(N_T * N_R) × N_RF` matrix into the
sum of squared Frobenius norms of its `N_T` block slices. -/
theorem frobenius_norm_sq_eq_sum_obsBlockSlice {N_T N_R N_RF : ℕ}
    (X : Matrix (Fin N_T × Fin N_R) (Fin N_RF) ℂ) :
    ‖X‖ ^ 2 = ∑ n : Fin N_T, ‖obsBlockSlice X n‖ ^ 2 := by
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
  simp

/-- Each block slice of `X_IF - obsMatrix v W` equals `obsBlockSlice X_IF n - star (v n) • W`. -/
theorem obsBlockSlice_sub_obsMatrix {N_T N_R N_RF : ℕ}
    (X_IF : Matrix (Fin N_T × Fin N_R) (Fin N_RF) ℂ)
    (v : Fin N_T → ℂ) (W : Matrix (Fin N_R) (Fin N_RF) ℂ) (n : Fin N_T) :
    obsBlockSlice (X_IF - obsMatrix v W) n = obsBlockSlice X_IF n - star (v n) • W := by
  ext r k
  simp

/-- Block-slice decomposition of the Stage-2 Frobenius objective `‖X_IF - v^* ⊗ (A D)‖_F^2`. -/
theorem tsFrobeniusObjective_eq_sum_slice {N_T N_R N_RF : ℕ}
    (X_IF : Matrix (Fin N_T × Fin N_R) (Fin N_RF) ℂ)
    (v : Fin N_T → ℂ) (A : Matrix (Fin N_R) (Fin N_RF) ℂ)
    (D : Matrix (Fin N_RF) (Fin N_RF) ℂ) :
    tsFrobeniusObjective X_IF v A D =
      ∑ n : Fin N_T, ‖obsBlockSlice X_IF n - star (v n) • (A * D)‖ ^ 2 := by
  rw [tsFrobeniusObjective_def, frobenius_norm_sq_eq_sum_obsBlockSlice]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [obsBlockSlice_sub_obsMatrix]

private lemma inv_smul_matrix_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {c : ℂ} (hc : c ≠ 0) {M : Matrix n n ℂ} (hM : IsUnit M) :
    (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det M).mp hM)]

/-- Equivalence between the two algebraic forms of the optimal digital combiner `tsDigitalUpdate`
under `∑ n, Complex.normSq (v n) = P` with `0 < P` and `(Aᴴ * A).PosDef`. -/
theorem tsDigitalUpdate_eq_sum_normSq_inv {N_T N_R N_RF : ℕ} {P : ℝ} (hP : 0 < P)
    (X_IF : Matrix (Fin N_T × Fin N_R) (Fin N_RF) ℂ) {v : Fin N_T → ℂ}
    (hv : ∑ n : Fin N_T, Complex.normSq (v n) = P)
    {A : Matrix (Fin N_R) (Fin N_RF) ℂ} (hA : (Aᴴ * A).PosDef) :
    tsDigitalUpdate P X_IF v A =
      ((∑ n : Fin N_T, (Complex.normSq (v n) : ℂ)) • (Aᴴ * A))⁻¹ *
        (∑ n : Fin N_T, v n • (Aᴴ * obsBlockSlice X_IF n)) := by
  have hvC : (∑ n : Fin N_T, (Complex.normSq (v n) : ℂ)) = (P : ℂ) := by exact_mod_cast hv
  have hPC : (P : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hP.ne'
  rw [tsDigitalUpdate_def, hvC, inv_smul_matrix_of_isUnit hPC hA.isUnit, Matrix.mul_sum,
    Matrix.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_comm (v n), Matrix.mul_assoc]

/-- Distributed-sum representation of `tsDigitalUpdate`. -/
theorem tsDigitalUpdate_eq_sum {N_T N_R N_RF : ℕ} (P : ℝ)
    (X_IF : Matrix (Fin N_T × Fin N_R) (Fin N_RF) ℂ)
    (v : Fin N_T → ℂ) (A : Matrix (Fin N_R) (Fin N_RF) ℂ) :
    tsDigitalUpdate P X_IF v A =
      ∑ n : Fin N_T, (v n / (P : ℂ)) • ((Aᴴ * A)⁻¹ * Aᴴ * obsBlockSlice X_IF n) := by
  rw [tsDigitalUpdate_def, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_eq_div]

/-- Exact quadratic expansion of `tsFrobeniusObjective` around `tsDigitalUpdate P X_IF v A`. -/
theorem tsFrobeniusObjective_eq_tsDigitalUpdate_add {N_T N_R N_RF : ℕ} {P : ℝ} (hP : 0 < P)
    (X_IF : Matrix (Fin N_T × Fin N_R) (Fin N_RF) ℂ) {v : Fin N_T → ℂ}
    (hv : ∑ n : Fin N_T, Complex.normSq (v n) = P)
    {A : Matrix (Fin N_R) (Fin N_RF) ℂ} (hA : (Aᴴ * A).PosDef)
    (D : Matrix (Fin N_RF) (Fin N_RF) ℂ) :
    tsFrobeniusObjective X_IF v A D =
      tsFrobeniusObjective X_IF v A (tsDigitalUpdate P X_IF v A) +
        P * ‖A * (D - tsDigitalUpdate P X_IF v A)‖ ^ 2 := by
  let D₀ := tsDigitalUpdate P X_IF v A
  let E := D - D₀
  have hPC : (P : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hP.ne'
  have hUnitDet : IsUnit (Aᴴ * A).det := (Matrix.isUnit_iff_isUnit_det (Aᴴ * A)).mp hA.isUnit
  have hNormal : (P : ℂ) • (Aᴴ * A * D₀) = Aᴴ * ∑ n : Fin N_T, v n • obsBlockSlice X_IF n := by
    have h1 : Aᴴ * A * D₀ = (P : ℂ)⁻¹ • (Aᴴ * ∑ n : Fin N_T, v n • obsBlockSlice X_IF n) := by
      dsimp only [D₀]
      rw [tsDigitalUpdate_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_nonsing_inv _ hUnitDet, Matrix.one_mul, Matrix.smul_mul]
    rw [h1, smul_smul, mul_inv_cancel₀ hPC, one_smul]
  have hCross :
      ∑ n : Fin N_T,
          (⟪obsBlockSlice X_IF n - star (v n) • (A * D₀), star (v n) • (A * E)⟫_ℂ).re = 0 := by
    have hsumC :
        ∑ n : Fin N_T,
            ⟪star (v n) • (A * E), obsBlockSlice X_IF n - star (v n) • (A * D₀)⟫_ℂ = 0 := by
      have hterm : ∀ n : Fin N_T,
          ⟪star (v n) • (A * E), obsBlockSlice X_IF n - star (v n) • (A * D₀)⟫_ℂ =
            (Eᴴ * (v n • (Aᴴ * obsBlockSlice X_IF n) -
              (Complex.normSq (v n) : ℂ) • (Aᴴ * A * D₀))).trace := fun n ↦ by
        rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_smul,
          star_star, Matrix.conjTranspose_mul, Matrix.smul_mul, Matrix.mul_sub,
          Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul,
          Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_sub,
          Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
          smul_eq_mul]
        simp only [Matrix.mul_assoc, Complex.normSq_eq_conj_mul_self, RCLike.star_def]
        ring
      have hvC : (∑ n : Fin N_T, (Complex.normSq (v n) : ℂ)) = (P : ℂ) := by exact_mod_cast hv
      have hs1 : (∑ n : Fin N_T, v n • (Aᴴ * obsBlockSlice X_IF n)) =
          Aᴴ * ∑ n : Fin N_T, v n • obsBlockSlice X_IF n := by
        simp_rw [← Matrix.mul_smul]; rw [← Matrix.mul_sum]
      have hs2 : (∑ n : Fin N_T, (Complex.normSq (v n) : ℂ) • (Aᴴ * A * D₀)) =
          (P : ℂ) • (Aᴴ * A * D₀) := by
        rw [← Finset.sum_smul, hvC]
      simp_rw [hterm]
      rw [← Matrix.trace_sum]
      simp_rw [Matrix.mul_sub]
      rw [Finset.sum_sub_distrib, ← Matrix.mul_sum, ← Matrix.mul_sum, hs1, hs2, hNormal, sub_self,
        Matrix.trace_zero]
    have hre :
        (∑ n : Fin N_T,
            ⟪star (v n) • (A * E), obsBlockSlice X_IF n - star (v n) • (A * D₀)⟫_ℂ).re = 0 := by
      rw [hsumC, Complex.zero_re]
    rw [Complex.re_sum] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← inner_conj_symm (star (v n) • (A * E)), Complex.conj_re]
  have hquad :
      tsFrobeniusObjective X_IF v A D =
        ∑ n : Fin N_T,
          (‖obsBlockSlice X_IF n - star (v n) • (A * D₀)‖ ^ 2 -
            2 * (⟪obsBlockSlice X_IF n - star (v n) • (A * D₀), star (v n) • (A * E)⟫_ℂ).re +
            ‖star (v n) • (A * E)‖ ^ 2) := by
    rw [tsFrobeniusObjective_eq_sum_slice]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hsub : obsBlockSlice X_IF n - star (v n) • (A * D) =
        (obsBlockSlice X_IF n - star (v n) • (A * D₀)) - star (v n) • (A * E) := by
      have hAD : A * D = A * D₀ + A * E := by simp [E, Matrix.mul_sub]
      rw [hAD, smul_add]
      abel
    rw [hsub]
    exact norm_sub_sq (𝕜 := ℂ) (obsBlockSlice X_IF n - star (v n) • (A * D₀))
      (star (v n) • (A * E))
  rw [hquad, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hCross, mul_zero,
    sub_zero, ← tsFrobeniusObjective_eq_sum_slice]
  congr 1
  calc ∑ n : Fin N_T, ‖star (v n) • (A * E)‖ ^ 2
      = ∑ n : Fin N_T, Complex.normSq (v n) * ‖A * E‖ ^ 2 := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [norm_smul, norm_star, mul_pow, Complex.normSq_eq_norm_sq]
    _ = (∑ n : Fin N_T, Complex.normSq (v n)) * ‖A * E‖ ^ 2 := by rw [← Finset.sum_mul]
    _ = P * ‖A * E‖ ^ 2 := by rw [hv]

/-- Global optimality of `tsDigitalUpdate P X_IF v A` for `tsFrobeniusObjective`. -/
theorem tsFrobeniusObjective_tsDigitalUpdate_le {N_T N_R N_RF : ℕ} {P : ℝ} (hP : 0 < P)
    (X_IF : Matrix (Fin N_T × Fin N_R) (Fin N_RF) ℂ) {v : Fin N_T → ℂ}
    (hv : ∑ n : Fin N_T, Complex.normSq (v n) = P)
    {A : Matrix (Fin N_R) (Fin N_RF) ℂ} (hA : (Aᴴ * A).PosDef)
    (D : Matrix (Fin N_RF) (Fin N_RF) ℂ) :
    tsFrobeniusObjective X_IF v A (tsDigitalUpdate P X_IF v A) ≤
      tsFrobeniusObjective X_IF v A D := by
  rw [tsFrobeniusObjective_eq_tsDigitalUpdate_add hP X_IF hv hA D]
  exact le_add_of_nonneg_right (mul_nonneg hP.le (sq_nonneg _))

/-- Frobenius submultiplicativity upper bound decoupling `A` from `D` when `IsUnit D`. -/
theorem tsFrobeniusObjective_le_surrogate_mul_norm_sq {N_T N_R N_RF : ℕ}
    (X_IF : Matrix (Fin N_T × Fin N_R) (Fin N_RF) ℂ) (v : Fin N_T → ℂ)
    (A : Matrix (Fin N_R) (Fin N_RF) ℂ) {D : Matrix (Fin N_RF) (Fin N_RF) ℂ} (hD : IsUnit D) :
    tsFrobeniusObjective X_IF v A D ≤
      (∑ n : Fin N_T, ‖obsBlockSlice X_IF n * D⁻¹ - star (v n) • A‖ ^ 2) * ‖D‖ ^ 2 := by
  rw [tsFrobeniusObjective_eq_sum_slice, Finset.sum_mul]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  have hfac : obsBlockSlice X_IF n - star (v n) • (A * D) =
      (obsBlockSlice X_IF n * D⁻¹ - star (v n) • A) * D := by
    rw [Matrix.sub_mul, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det D).mp hD), Matrix.mul_one,
      Matrix.smul_mul]
  rw [hfac, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (Matrix.frobenius_norm_mul _ D) 2

/-- Squared Frobenius norm of any matrix in `unitModulusAnalogSet N_R N_RF` with `0 < N_R`. -/
theorem frobenius_norm_sq_of_mem_unitModulusAnalogSet {N_R N_RF : ℕ} (hNR : 0 < N_R)
    {A : Matrix (Fin N_R) (Fin N_RF) ℂ} (hA : A ∈ unitModulusAnalogSet N_R N_RF) :
    ‖A‖ ^ 2 = (N_RF : ℝ) := by
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
  have hentry : ∀ r : Fin N_R, ∀ k : Fin N_RF, Complex.normSq (A r k) = (N_R : ℝ)⁻¹ := by
    intro r k
    rw [Complex.normSq_eq_norm_sq, (mem_unitModulusAnalogSet_iff A).mp hA r k, one_div, inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg N_R)]
  simp_rw [hentry, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hNR0 : (N_R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNR.ne'
  field_simp [hNR0]

/-- Trace expansion of the surrogate analog-combiner objective on `unitModulusAnalogSet N_R N_RF`
when `0 < N_R` and `∑ n, Complex.normSq (v n) = P`. -/
theorem tsSurrogateObjective_eq_trace {N_T N_R N_RF : ℕ} (hNR : 0 < N_R) {P : ℝ}
    (X_IF : Matrix (Fin N_T × Fin N_R) (Fin N_RF) ℂ) {v : Fin N_T → ℂ}
    (hv : ∑ n : Fin N_T, Complex.normSq (v n) = P)
    {A : Matrix (Fin N_R) (Fin N_RF) ℂ} (hA : A ∈ unitModulusAnalogSet N_R N_RF)
    (D : Matrix (Fin N_RF) (Fin N_RF) ℂ) :
    ∑ n : Fin N_T, ‖obsBlockSlice X_IF n * D⁻¹ - star (v n) • A‖ ^ 2 =
      (∑ n : Fin N_T, ‖obsBlockSlice X_IF n * D⁻¹‖ ^ 2) + (N_RF : ℝ) * P -
        2 * (((tsSurrogateMatrixJ X_IF v D)ᴴ * A).trace).re := by
  have hAnorm : ‖A‖ ^ 2 = (N_RF : ℝ) := frobenius_norm_sq_of_mem_unitModulusAnalogSet hNR hA
  have hexp :
      ∑ n : Fin N_T, ‖obsBlockSlice X_IF n * D⁻¹ - star (v n) • A‖ ^ 2 =
        ∑ n : Fin N_T,
          (‖obsBlockSlice X_IF n * D⁻¹‖ ^ 2 -
            2 * (⟪obsBlockSlice X_IF n * D⁻¹, star (v n) • A⟫_ℂ).re +
            ‖star (v n) • A‖ ^ 2) := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    exact norm_sub_sq (𝕜 := ℂ) (obsBlockSlice X_IF n * D⁻¹) (star (v n) • A)
  rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hPterm : ∑ n : Fin N_T, ‖star (v n) • A‖ ^ 2 = (N_RF : ℝ) * P := by
    calc ∑ n : Fin N_T, ‖star (v n) • A‖ ^ 2
        = ∑ n : Fin N_T, Complex.normSq (v n) * ‖A‖ ^ 2 := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [norm_smul, norm_star, mul_pow, Complex.normSq_eq_norm_sq]
      _ = (∑ n : Fin N_T, Complex.normSq (v n)) * ‖A‖ ^ 2 := by rw [← Finset.sum_mul]
      _ = P * (N_RF : ℝ) := by rw [hv, hAnorm]
      _ = (N_RF : ℝ) * P := mul_comm P _
  have hJ :
      ∑ n : Fin N_T, (⟪obsBlockSlice X_IF n * D⁻¹, star (v n) • A⟫_ℂ).re =
        (((tsSurrogateMatrixJ X_IF v D)ᴴ * A).trace).re := by
    rw [← Complex.re_sum]
    congr 1
    have hinner : ∀ n : Fin N_T,
        ⟪obsBlockSlice X_IF n * D⁻¹, star (v n) • A⟫_ℂ =
          ((v n • obsBlockSlice X_IF n * D⁻¹)ᴴ * A).trace := fun n ↦ by
      rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.mul_smul, Matrix.trace_smul,
        smul_eq_mul, Matrix.smul_mul, Matrix.conjTranspose_smul, Matrix.smul_mul,
        Matrix.trace_smul, smul_eq_mul]
    simp_rw [hinner]
    rw [← Matrix.trace_sum, ← Matrix.sum_mul, ← Matrix.conjTranspose_sum,
      tsSurrogateMatrixJ_def, Matrix.sum_mul]
  rw [hPterm, hJ]
  ring

/-- The phase-only analog update `tsAnalogUpdate J` lies in `unitModulusAnalogSet N_R N_RF`. -/
theorem tsAnalogUpdate_mem_unitModulusAnalogSet {N_R N_RF : ℕ}
    (J : Matrix (Fin N_R) (Fin N_RF) ℂ) :
    tsAnalogUpdate J ∈ unitModulusAnalogSet N_R N_RF := by
  rw [mem_unitModulusAnalogSet_iff]
  intro r k
  rw [tsAnalogUpdate_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  split_ifs with h
  · simp
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr h), mul_one]

/-- Entrywise Cauchy--Schwarz maximization of `Re Tr(Jᴴ A)` over `unitModulusAnalogSet N_R N_RF`. -/
theorem re_trace_conjTranspose_mul_le_tsAnalogUpdate {N_R N_RF : ℕ}
    (J : Matrix (Fin N_R) (Fin N_RF) ℂ) {A : Matrix (Fin N_R) (Fin N_RF) ℂ}
    (hA : A ∈ unitModulusAnalogSet N_R N_RF) :
    (Jᴴ * A).trace.re ≤ (Jᴴ * tsAnalogUpdate J).trace.re := by
  have htr : ∀ B : Matrix (Fin N_R) (Fin N_RF) ℂ,
      (Jᴴ * B).trace.re = ∑ r : Fin N_R, ∑ k : Fin N_RF, (star (J r k) * B r k).re := by
    intro B
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    exact Finset.sum_comm
  rw [htr A, htr (tsAnalogUpdate J)]
  refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
  have hbound : (star (J r k) * A r k).re ≤ ‖J r k‖ * (1 / Real.sqrt N_R) := by
    calc (star (J r k) * A r k).re
        ≤ ‖star (J r k) * A r k‖ := Complex.re_le_norm _
      _ = ‖J r k‖ * ‖A r k‖ := by rw [norm_mul, norm_star]
      _ = ‖J r k‖ * (1 / Real.sqrt N_R) := by rw [(mem_unitModulusAnalogSet_iff A).mp hA r k]
  refine hbound.trans_eq ?_
  rw [tsAnalogUpdate_apply]
  split_ifs with hJ
  · simp [hJ]
  · have hnorm_ne : ‖J r k‖ ≠ 0 := norm_ne_zero_iff.mpr hJ
    have hsq : star (J r k) * J r k = ((‖J r k‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
    have hmul : star (J r k) * (((1 / Real.sqrt N_R : ℝ) : ℂ) * (J r k / (‖J r k‖ : ℂ))) =
        ((‖J r k‖ * (1 / Real.sqrt N_R) : ℝ) : ℂ) := by
      calc star (J r k) * (((1 / Real.sqrt N_R : ℝ) : ℂ) * (J r k / (‖J r k‖ : ℂ)))
          = ((1 / Real.sqrt N_R : ℝ) : ℂ) * ((star (J r k) * J r k) / (‖J r k‖ : ℂ)) := by ring
        _ = ((1 / Real.sqrt N_R : ℝ) : ℂ) * ((‖J r k‖ ^ 2 : ℝ) : ℂ) / (‖J r k‖ : ℂ) := by
            rw [hsq]; ring
        _ = ((‖J r k‖ * (1 / Real.sqrt N_R) : ℝ) : ℂ) := by
            rw [← Complex.ofReal_mul, ← Complex.ofReal_div]
            congr 1
            field_simp [hnorm_ne]
    rw [hmul, Complex.ofReal_re]

/-- `tsAnalogUpdate (tsSurrogateMatrixJ X_IF v D)` minimizes the surrogate objective over
`unitModulusAnalogSet N_R N_RF`. -/
theorem tsSurrogateObjective_tsAnalogUpdate_le {N_T N_R N_RF : ℕ} (hNR : 0 < N_R) {P : ℝ}
    (X_IF : Matrix (Fin N_T × Fin N_R) (Fin N_RF) ℂ) {v : Fin N_T → ℂ}
    (hv : ∑ n : Fin N_T, Complex.normSq (v n) = P)
    (D : Matrix (Fin N_RF) (Fin N_RF) ℂ) {A : Matrix (Fin N_R) (Fin N_RF) ℂ}
    (hA : A ∈ unitModulusAnalogSet N_R N_RF) :
    ∑ n : Fin N_T,
        ‖obsBlockSlice X_IF n * D⁻¹ -
          star (v n) • tsAnalogUpdate (tsSurrogateMatrixJ X_IF v D)‖ ^ 2 ≤
      ∑ n : Fin N_T, ‖obsBlockSlice X_IF n * D⁻¹ - star (v n) • A‖ ^ 2 := by
  rw [tsSurrogateObjective_eq_trace hNR X_IF hv
      (tsAnalogUpdate_mem_unitModulusAnalogSet _) D,
    tsSurrogateObjective_eq_trace hNR X_IF hv hA D]
  linarith [re_trace_conjTranspose_mul_le_tsAnalogUpdate (tsSurrogateMatrixJ X_IF v D) hA]

/-- Exact repaired precoder-subproblem identity: when `∑ n, Complex.normSq (v n) = P`, the
quadratic term carries the power factor `P` multiplying `‖A * D‖ ^ 2`. -/
theorem tsFrobeniusObjective_eq_norm_sq_add_power_mul {N_T N_R N_RF : ℕ} {P : ℝ}
    (X_IF : Matrix (Fin N_T × Fin N_R) (Fin N_RF) ℂ) {v : Fin N_T → ℂ}
    (hv : ∑ n : Fin N_T, Complex.normSq (v n) = P)
    (A : Matrix (Fin N_R) (Fin N_RF) ℂ) (D : Matrix (Fin N_RF) (Fin N_RF) ℂ) :
    tsFrobeniusObjective X_IF v A D =
      ‖X_IF‖ ^ 2 + P * ‖A * D‖ ^ 2 - 2 * (star (tsPrecoderTargetVec X_IF A D) ⬝ᵥ v).re := by
  have hexp :
      tsFrobeniusObjective X_IF v A D =
        ∑ n : Fin N_T,
          (‖obsBlockSlice X_IF n‖ ^ 2 -
            2 * (⟪obsBlockSlice X_IF n, star (v n) • (A * D)⟫_ℂ).re +
            ‖star (v n) • (A * D)‖ ^ 2) := by
    rw [tsFrobeniusObjective_eq_sum_slice]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    exact norm_sub_sq (𝕜 := ℂ) (obsBlockSlice X_IF n) (star (v n) • (A * D))
  rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← frobenius_norm_sq_eq_sum_obsBlockSlice]
  have hPterm : ∑ n : Fin N_T, ‖star (v n) • (A * D)‖ ^ 2 = P * ‖A * D‖ ^ 2 := by
    calc ∑ n : Fin N_T, ‖star (v n) • (A * D)‖ ^ 2
        = ∑ n : Fin N_T, Complex.normSq (v n) * ‖A * D‖ ^ 2 := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [norm_smul, norm_star, mul_pow, Complex.normSq_eq_norm_sq]
      _ = (∑ n : Fin N_T, Complex.normSq (v n)) * ‖A * D‖ ^ 2 := by rw [← Finset.sum_mul]
      _ = P * ‖A * D‖ ^ 2 := by rw [hv]
  have hCterm :
      ∑ n : Fin N_T, (⟪obsBlockSlice X_IF n, star (v n) • (A * D)⟫_ℂ).re =
        (star (tsPrecoderTargetVec X_IF A D) ⬝ᵥ v).re := by
    rw [dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.mul_smul, Matrix.trace_smul,
      smul_eq_mul, Pi.star_apply, tsPrecoderTargetVec_apply, ← Complex.conj_re, RCLike.star_def,
      map_mul, starRingEnd_self_apply, mul_comm]
  rw [hPterm, hCterm]
  ring

/-- Explicit `2 × 2` counterexample satisfying all standing hybrid-combiner and power constraints
(unitary `A ∈ unitModulusAnalogSet 2 2`, `(Aᴴ * A).PosDef`, `IsUnit D`, `X_IF ≠ 0`, and `P = 2`)
refuting the literal identity missing the factor `P` multiplying `‖A * D‖^2`. -/
theorem exists_counterexample_literal_eq_vq :
    ∃ (X_IF : Matrix (Fin 2 × Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ)
      (A : Matrix (Fin 2) (Fin 2) ℂ) (D : Matrix (Fin 2) (Fin 2) ℂ),
      A ∈ unitModulusAnalogSet 2 2 ∧ (Aᴴ * A).PosDef ∧ IsUnit D ∧
        (∑ n : Fin 2, Complex.normSq (v n) = (2 : ℝ)) ∧
        tsFrobeniusObjective X_IF v A D ≠
          ‖X_IF‖ ^ 2 + ‖A * D‖ ^ 2 -
            2 * (star (tsPrecoderTargetVec X_IF A D) ⬝ᵥ v).re := by
  let s : ℝ := 1 / Real.sqrt 2
  let A : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun r k : Fin 2 ↦ (s : ℂ) * if r = 1 ∧ k = 1 then -1 else 1
  let v : Fin 2 → ℂ := fun _ ↦ 1
  let D : Matrix (Fin 2) (Fin 2) ℂ := 1
  let X_IF : Matrix (Fin 2 × Fin 2) (Fin 2) ℂ := obsMatrix v A
  have hs0 : 0 ≤ s := by positivity
  have hs_sq : s * s = (2 : ℝ)⁻¹ := by
    rw [← sq]
    simp only [s, one_div, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hAmem : A ∈ unitModulusAnalogSet 2 2 := by
    rw [mem_unitModulusAnalogSet_iff]
    intro r k
    simp only [A, Matrix.of_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0]
    split_ifs <;> simp [s]
  have hAHA : Aᴴ * A = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_apply, ← Complex.ofReal_mul, hs_sq]
    norm_num
  have hApsd : (Aᴴ * A).PosDef := by
    rw [hAHA]
    exact Matrix.PosDef.one
  have hvP : ∑ n : Fin 2, Complex.normSq (v n) = (2 : ℝ) := by norm_num [v]
  have hObj : tsFrobeniusObjective X_IF v A D = 0 := by
    rw [tsFrobeniusObjective_def, show A * D = A from Matrix.mul_one A, sub_self, norm_zero,
      sq, mul_zero]
  have hAnorm : ‖A * D‖ ^ 2 = 2 := by
    rw [Matrix.mul_one]
    exact frobenius_norm_sq_of_mem_unitModulusAnalogSet (by norm_num) hAmem
  have hslice : ∀ n : Fin 2, obsBlockSlice X_IF n = A := fun n ↦ by
    ext r k
    dsimp only [X_IF, v]
    rw [obsBlockSlice_apply, obsMatrix_apply, star_one, one_mul]
  have hXnorm : ‖X_IF‖ ^ 2 = 4 := by
    rw [frobenius_norm_sq_eq_sum_obsBlockSlice, Fin.sum_univ_two, hslice 0, hslice 1,
      ← Matrix.mul_one A, hAnorm]
    norm_num
  have hc : (star (tsPrecoderTargetVec X_IF A D) ⬝ᵥ v).re = 4 := by
    have htarget : ∀ n : Fin 2, tsPrecoderTargetVec X_IF A D n = 2 := fun n ↦ by
      rw [tsPrecoderTargetVec_apply, hslice n, Matrix.mul_one, hAHA]
      norm_num [Matrix.trace]
    rw [dotProduct, Fin.sum_univ_two]
    simp only [Pi.star_apply, htarget 0, htarget 1, v]
    norm_num
  refine ⟨X_IF, v, A, D, hAmem, hApsd, isUnit_one, hvP, ?_⟩
  rw [hObj, hXnorm, hAnorm, hc]
  norm_num

/-- `tsPrecoderUpdate P c` satisfies the exact power constraint `∑ n, Complex.normSq (v n) = P`
when `0 ≤ P` and `c ≠ 0`. -/
theorem sum_normSq_tsPrecoderUpdate {N_T : ℕ} {P : ℝ} (hP : 0 ≤ P) {c : Fin N_T → ℂ}
    (hc : c ≠ 0) :
    ∑ n : Fin N_T, Complex.normSq (tsPrecoderUpdate P c n) = P := by
  have hcnorm : 0 < ‖WithLp.toLp 2 c‖ := by
    rw [norm_pos_iff]
    intro h0
    exact hc (congrArg WithLp.ofLp h0)
  have hsq : ‖WithLp.toLp 2 c‖ ^ 2 = ∑ n : Fin N_T, Complex.normSq (c n) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Complex.normSq_eq_norm_sq]
  simp only [tsPrecoderUpdate_apply, map_mul, Complex.normSq_ofReal]
  rw [← Finset.mul_sum, ← hsq, ← sq, div_pow, Real.sq_sqrt hP]
  field_simp [hcnorm.ne']

/-- The canonical Euclidean norm `‖WithLp.toLp 2 (tsPrecoderUpdate P c)‖` equals `√P` when `0 ≤ P`
and `c ≠ 0`. -/
theorem norm_toLp_tsPrecoderUpdate {N_T : ℕ} {P : ℝ} (hP : 0 ≤ P) {c : Fin N_T → ℂ}
    (hc : c ≠ 0) :
    ‖WithLp.toLp 2 (tsPrecoderUpdate P c)‖ = Real.sqrt P := by
  have hsq : ‖WithLp.toLp 2 (tsPrecoderUpdate P c)‖ ^ 2 = P := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa [Complex.normSq_eq_norm_sq] using sum_normSq_tsPrecoderUpdate hP hc
  calc ‖WithLp.toLp 2 (tsPrecoderUpdate P c)‖
      = Real.sqrt (‖WithLp.toLp 2 (tsPrecoderUpdate P c)‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ = Real.sqrt P := by rw [hsq]

/-- Cauchy--Schwarz optimality: `tsPrecoderUpdate P c` maximizes `Re(cᴴ v)` over all `v` with
`∑ n, Complex.normSq (v n) = P`. -/
theorem re_dotProduct_le_tsPrecoderUpdate {N_T : ℕ} {P : ℝ} {c : Fin N_T → ℂ}
    (hc : c ≠ 0) {v : Fin N_T → ℂ} (hv : ∑ n : Fin N_T, Complex.normSq (v n) = P) :
    (star c ⬝ᵥ v).re ≤ (star c ⬝ᵥ tsPrecoderUpdate P c).re := by
  have hcnorm : 0 < ‖WithLp.toLp 2 c‖ := by
    rw [norm_pos_iff]
    intro h0
    exact hc (congrArg WithLp.ofLp h0)
  have hcsq : ∑ n : Fin N_T, ‖c n‖ ^ 2 = ‖WithLp.toLp 2 c‖ ^ 2 :=
    (EuclideanSpace.norm_sq_eq (WithLp.toLp 2 c)).symm
  have hvsq : ∑ n : Fin N_T, ‖v n‖ ^ 2 = P := by
    simp_rw [← Complex.normSq_eq_norm_sq]
    exact hv
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun n ↦ ‖c n‖) (fun n ↦ ‖v n‖)
  rw [hcsq, hvsq] at hcs
  have hle_prod : ∑ n : Fin N_T, ‖c n‖ * ‖v n‖ ≤ ‖WithLp.toLp 2 c‖ * Real.sqrt P := by
    have hsqrt := Real.le_sqrt_of_sq_le hcs
    rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hcnorm.le] at hsqrt
  have hre_le : (star c ⬝ᵥ v).re ≤ ‖WithLp.toLp 2 c‖ * Real.sqrt P := by
    rw [dotProduct, Complex.re_sum]
    calc ∑ n : Fin N_T, (star (c n) * v n).re
        ≤ ∑ n : Fin N_T, ‖star (c n) * v n‖ := Finset.sum_le_sum fun n _ ↦ Complex.re_le_norm _
      _ = ∑ n : Fin N_T, ‖c n‖ * ‖v n‖ := by simp
      _ ≤ ‖WithLp.toLp 2 c‖ * Real.sqrt P := hle_prod
  have hopt_val : (star c ⬝ᵥ tsPrecoderUpdate P c).re = ‖WithLp.toLp 2 c‖ * Real.sqrt P := by
    rw [dotProduct, Complex.re_sum]
    have hterm : ∀ n : Fin N_T,
        (star (c n) * tsPrecoderUpdate P c n).re =
          (Real.sqrt P / ‖WithLp.toLp 2 c‖) * ‖c n‖ ^ 2 := fun n ↦ by
      rw [tsPrecoderUpdate_apply]
      have hcc : star (c n) * c n = ((‖c n‖ ^ 2 : ℝ) : ℂ) := by
        rw [RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
      have hz : star (c n) * (((Real.sqrt P / ‖WithLp.toLp 2 c‖ : ℝ) : ℂ) * c n) =
          (((Real.sqrt P / ‖WithLp.toLp 2 c‖) * ‖c n‖ ^ 2 : ℝ) : ℂ) := by
        calc star (c n) * (((Real.sqrt P / ‖WithLp.toLp 2 c‖ : ℝ) : ℂ) * c n)
            = ((Real.sqrt P / ‖WithLp.toLp 2 c‖ : ℝ) : ℂ) * (star (c n) * c n) := by ring
          _ = (((Real.sqrt P / ‖WithLp.toLp 2 c‖) * ‖c n‖ ^ 2 : ℝ) : ℂ) := by
            rw [hcc, Complex.ofReal_mul]
      rw [hz, Complex.ofReal_re]
    simp only [Pi.star_apply]
    rw [Finset.sum_congr rfl fun n _ ↦ hterm n, ← Finset.mul_sum, hcsq]
    field_simp [hcnorm.ne']
  exact hre_le.trans_eq hopt_val.symm

/-- Global optimality of `tsPrecoderUpdate P (tsPrecoderTargetVec X_IF A D)` for fixed `(A, D)`. -/
theorem tsFrobeniusObjective_tsPrecoderUpdate_le {N_T N_R N_RF : ℕ} {P : ℝ} (hP : 0 ≤ P)
    (X_IF : Matrix (Fin N_T × Fin N_R) (Fin N_RF) ℂ) (A : Matrix (Fin N_R) (Fin N_RF) ℂ)
    (D : Matrix (Fin N_RF) (Fin N_RF) ℂ) (hc : tsPrecoderTargetVec X_IF A D ≠ 0)
    {v : Fin N_T → ℂ} (hv : ∑ n : Fin N_T, Complex.normSq (v n) = P) :
    tsFrobeniusObjective X_IF (tsPrecoderUpdate P (tsPrecoderTargetVec X_IF A D)) A D ≤
      tsFrobeniusObjective X_IF v A D := by
  rw [tsFrobeniusObjective_eq_norm_sq_add_power_mul X_IF
      (sum_normSq_tsPrecoderUpdate hP hc) A D,
    tsFrobeniusObjective_eq_norm_sq_add_power_mul X_IF hv A D]
  linarith [re_dotProduct_le_tsPrecoderUpdate hc hv]

/-- Alternating descent monotonicity: combining exact updates `tsDigitalUpdate` and
`tsPrecoderUpdate` never increases `tsFrobeniusObjective` and preserves the power constraint. -/
theorem ts_alternating_descent_step {N_T N_R N_RF : ℕ} {P : ℝ} (hP : 0 < P)
    (X_IF : Matrix (Fin N_T × Fin N_R) (Fin N_RF) ℂ) {v : Fin N_T → ℂ}
    (hv : ∑ n : Fin N_T, Complex.normSq (v n) = P)
    {A : Matrix (Fin N_R) (Fin N_RF) ℂ} (hA : (Aᴴ * A).PosDef)
    (D : Matrix (Fin N_RF) (Fin N_RF) ℂ)
    (hc : tsPrecoderTargetVec X_IF A (tsDigitalUpdate P X_IF v A) ≠ 0) :
    let D_next := tsDigitalUpdate P X_IF v A
    let v_next := tsPrecoderUpdate P (tsPrecoderTargetVec X_IF A D_next)
    tsFrobeniusObjective X_IF v_next A D_next ≤ tsFrobeniusObjective X_IF v A D ∧
      ∑ n : Fin N_T, Complex.normSq (v_next n) = P := by
  intro D_next v_next
  refine ⟨?_, sum_normSq_tsPrecoderUpdate hP.le hc⟩
  exact (tsFrobeniusObjective_tsPrecoderUpdate_le hP.le X_IF A D_next hc hv).trans
    (tsFrobeniusObjective_tsDigitalUpdate_le hP X_IF hv hA D)

/-- Phase-only constant-modulus analog precoder update `√(P / N_T) exp(i ∠ c(n))` with zero-entry
fallback `1`. -/
noncomputable def tsAnalogPrecoderUpdate {N_T : ℕ} (P : ℝ) (c : Fin N_T → ℂ) : Fin N_T → ℂ :=
  fun n ↦ (Real.sqrt (P / (N_T : ℝ)) : ℂ) * if c n = 0 then 1 else c n / (‖c n‖ : ℂ)

lemma tsAnalogPrecoderUpdate_def {N_T : ℕ} (P : ℝ) (c : Fin N_T → ℂ) :
    tsAnalogPrecoderUpdate P c =
      fun n ↦ (Real.sqrt (P / (N_T : ℝ)) : ℂ) * if c n = 0 then 1 else c n / (‖c n‖ : ℂ) := by
  rfl

@[simp, grind =]
theorem tsAnalogPrecoderUpdate_apply {N_T : ℕ} (P : ℝ) (c : Fin N_T → ℂ) (n : Fin N_T) :
    tsAnalogPrecoderUpdate P c n =
      (Real.sqrt (P / (N_T : ℝ)) : ℂ) * if c n = 0 then 1 else c n / (‖c n‖ : ℂ) := by
  rfl

/-- Constant-modulus property `‖tsAnalogPrecoderUpdate P c n‖ = √(P / N_T)`. -/
theorem norm_tsAnalogPrecoderUpdate {N_T : ℕ} (P : ℝ) (c : Fin N_T → ℂ) (n : Fin N_T) :
    ‖tsAnalogPrecoderUpdate P c n‖ = Real.sqrt (P / (N_T : ℝ)) := by
  rw [tsAnalogPrecoderUpdate_apply, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  split_ifs with h
  · simp
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr h), mul_one]

/-- Total transmit power `∑ n, Complex.normSq (tsAnalogPrecoderUpdate P c n) = P` when `0 < N_T`
and `0 ≤ P`. -/
theorem sum_normSq_tsAnalogPrecoderUpdate {N_T : ℕ} (hNT : 0 < N_T) {P : ℝ} (hP : 0 ≤ P)
    (c : Fin N_T → ℂ) :
    ∑ n : Fin N_T, Complex.normSq (tsAnalogPrecoderUpdate P c n) = P := by
  have hentry : ∀ n : Fin N_T,
      Complex.normSq (tsAnalogPrecoderUpdate P c n) = P / (N_T : ℝ) := fun n ↦ by
    rw [Complex.normSq_eq_norm_sq, norm_tsAnalogPrecoderUpdate,
      Real.sq_sqrt (div_nonneg hP (Nat.cast_nonneg N_T))]
  simp_rw [hentry, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hNT0 : (N_T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNT.ne'
  field_simp [hNT0]

/-- Entrywise phase alignment maximizes `Re(cᴴ v)` over constant-modulus precoders
`‖v n‖ = √(P / N_T)`. -/
theorem re_dotProduct_le_tsAnalogPrecoderUpdate {N_T : ℕ} (P : ℝ) (c : Fin N_T → ℂ)
    {v : Fin N_T → ℂ} (hv : ∀ n : Fin N_T, ‖v n‖ = Real.sqrt (P / (N_T : ℝ))) :
    (star c ⬝ᵥ v).re ≤ (star c ⬝ᵥ tsAnalogPrecoderUpdate P c).re := by
  rw [dotProduct, dotProduct, Complex.re_sum, Complex.re_sum]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  simp only [Pi.star_apply]
  have hbound : (star (c n) * v n).re ≤ ‖c n‖ * Real.sqrt (P / (N_T : ℝ)) := by
    calc (star (c n) * v n).re
        ≤ ‖star (c n) * v n‖ := Complex.re_le_norm _
      _ = ‖c n‖ * ‖v n‖ := by rw [norm_mul, norm_star]
      _ = ‖c n‖ * Real.sqrt (P / (N_T : ℝ)) := by rw [hv n]
  refine hbound.trans_eq ?_
  rw [tsAnalogPrecoderUpdate_apply]
  split_ifs with hc
  · simp [hc]
  · have hnorm_ne : ‖c n‖ ≠ 0 := norm_ne_zero_iff.mpr hc
    have hsq : star (c n) * c n = ((‖c n‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
    have hmul : star (c n) * ((Real.sqrt (P / (N_T : ℝ)) : ℂ) * (c n / (‖c n‖ : ℂ))) =
        ((‖c n‖ * Real.sqrt (P / (N_T : ℝ)) : ℝ) : ℂ) := by
      calc star (c n) * ((Real.sqrt (P / (N_T : ℝ)) : ℂ) * (c n / (‖c n‖ : ℂ)))
          = (Real.sqrt (P / (N_T : ℝ)) : ℂ) * ((star (c n) * c n) / (‖c n‖ : ℂ)) := by ring
        _ = (Real.sqrt (P / (N_T : ℝ)) : ℂ) * ((‖c n‖ ^ 2 : ℝ) : ℂ) / (‖c n‖ : ℂ) := by
            rw [hsq]; ring
        _ = ((‖c n‖ * Real.sqrt (P / (N_T : ℝ)) : ℝ) : ℂ) := by
            rw [← Complex.ofReal_mul, ← Complex.ofReal_div]
            congr 1
            field_simp [hnorm_ne]
    rw [hmul, Complex.ofReal_re]

/-- Global optimality of `tsAnalogPrecoderUpdate` for `tsFrobeniusObjective` over constant-modulus
analog precoders `‖v n‖ = √(P / N_T)` when `0 < N_T` and `0 ≤ P`. -/
theorem tsFrobeniusObjective_tsAnalogPrecoderUpdate_le {N_T N_R N_RF : ℕ} (hNT : 0 < N_T)
    {P : ℝ} (hP : 0 ≤ P) (X_IF : Matrix (Fin N_T × Fin N_R) (Fin N_RF) ℂ)
    (A : Matrix (Fin N_R) (Fin N_RF) ℂ) (D : Matrix (Fin N_RF) (Fin N_RF) ℂ)
    {v : Fin N_T → ℂ} (hv : ∀ n : Fin N_T, ‖v n‖ = Real.sqrt (P / (N_T : ℝ))) :
    tsFrobeniusObjective X_IF (tsAnalogPrecoderUpdate P (tsPrecoderTargetVec X_IF A D)) A D ≤
      tsFrobeniusObjective X_IF v A D := by
  have hv_pow : ∑ n : Fin N_T, Complex.normSq (v n) = P := by
    have hentry : ∀ n : Fin N_T, Complex.normSq (v n) = P / (N_T : ℝ) := fun n ↦ by
      rw [Complex.normSq_eq_norm_sq, hv n, Real.sq_sqrt (div_nonneg hP (Nat.cast_nonneg N_T))]
    simp_rw [hentry, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hNT0 : (N_T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNT.ne'
    field_simp [hNT0]
  rw [tsFrobeniusObjective_eq_norm_sq_add_power_mul X_IF
      (sum_normSq_tsAnalogPrecoderUpdate hNT hP (tsPrecoderTargetVec X_IF A D)) A D,
    tsFrobeniusObjective_eq_norm_sq_add_power_mul X_IF hv_pow A D]
  linarith [re_dotProduct_le_tsAnalogPrecoderUpdate P (tsPrecoderTargetVec X_IF A D) hv]

end TwoStage

end Papers.arxiv_2510_08887
