

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fasma Diele, Andrew L. Krause, Deborah
   Lacitignola, Carmela Marangi, Angela Monti, Edgardo Villar-Sepúlveda, "Transient Instability
   and Patterns of Reactivity in Diffusive-Chemotaxis Soil Carbon Dynamics", arXiv:2501.08757,
   https://arxiv.org/abs/2501.08757, DOI: https://doi.org/10.1007/s11538-025-01543-w. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.TransientGrowth.Basic
public import Papers.arxiv_2501_08757.LinearStability

import TauCeti.Analysis.Matrix.Normal

/-!
# Spectral Decomposition and Non-Normality Measure of Mode Jacobians

This module formalizes Subsection 3.1 (`\label{Sec_characterizing}`) of Diele et al. for the
linearized mode Jacobian `ChemotaxisPDE.modeJacobian` of a two-species reaction–diffusion–chemotaxis
system:

- Explicit discriminant `modeDiscriminant`, complex square-root branch `modeEigSqrt`, and
  eigenvalues `eigenvaluePlus` / `eigenvalueMinus`, identifying the complex spectrum and spectral
  abscissa `α(J_k) = Re(λ₊(k²))`.
- Unnormalized and unit complex eigenvectors `rawEigvecPlus` / `rawEigvecMinus` and
  `unitEigvecPlus` / `unitEigvecMinus`, satisfying `J_k v_± = λ_± v_±`.
- Eigenvector orthogonality measure `eigvecOrthogonality` (`δ(k²) = |⟨v₊⊥, v₋⟩|`), exact
  agreement with `\label{eq:non_normality}` (`nonNormalityFormula`) on real eigenvalues
  (`0 ≤ Δ_k`, `g_u ≠ 0`), exact complex-eigenvalue formula when `Δ_k < 0`, characterization of
  vanishing (`Δ_k = 0`) and unit value (`δ(k²) = 1 ↔ IsStarNormal J_k`), and strict monotonicity /
  high-wavenumber decay under equal diffusion.

## Main declarations

- `Papers.arxiv_2501_08757.vecPerpFinTwo`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.modeDiscriminant`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.modeEigSqrt`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.eigenvaluePlus`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.eigenvalueMinus`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.mem_spectrum_modeJacobian_iff`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.spectralAbscissa_modeJacobian_eq`.
- `Papers.arxiv_2501_08757.ChemotaxisPDE.rawEigvecPlus`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.rawEigvecMinus`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.unitEigvecPlus`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.unitEigvecMinus`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.modeJacobian_toEuclideanLin_rawEigvecPlus`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.modeJacobian_toEuclideanLin_rawEigvecMinus`.
- `Papers.arxiv_2501_08757.ChemotaxisPDE.eigvecOrthogonality`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.nonNormalityFormula`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.norm_rawEigvecPlus_mul_norm_rawEigvecMinus_of_nonneg`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.eigvecOrthogonality_eq_nonNormalityFormula_of_disc_nonneg`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.eigvecOrthogonality_complex_eq`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.isStarNormal_modeJacobian_iff`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.eigvecOrthogonality_eq_zero_iff`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.eigvecOrthogonality_eq_one_iff_isStarNormal`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.nonNormalityFormula_eq_one_iff_symmetric`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.eigvecOrthogonality_strictAntiOn_of_du_eq_dv`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.tendsto_nonNormalityFormula_atTop_of_du_eq_dv`.

## Source correspondence

- `main_arxiv.tex`, Section `\label{Sec_characterizing}`,
  Subsection 3.1 (`\label{eq:non_normality}`):
  - Eigenvalues and eigenvectors: `modeDiscriminant`, `eigenvaluePlus`, `eigenvalueMinus`,
    `rawEigvecPlus`, `rawEigvecMinus`, `unitEigvecPlus`, `unitEigvecMinus`.
  - Non-normality measure `\label{eq:non_normality}` and normality extremes: `eigvecOrthogonality`,
    `nonNormalityFormula`, `eigvecOrthogonality_eq_nonNormalityFormula_of_disc_nonneg`,
    `eigvecOrthogonality_complex_eq`, `isStarNormal_modeJacobian_iff`,
    `eigvecOrthogonality_eq_zero_iff`, `eigvecOrthogonality_eq_one_iff_isStarNormal`,
    `nonNormalityFormula_eq_one_iff_symmetric`.
-/

@[expose] public section

noncomputable section

open Matrix Polynomial Filter Set Complex
open scoped InnerProductSpace Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2501_08757

/-! ### 1. Planar Orthogonal Complement and Mode Eigenvalues -/

section Eigenvalues

/-- Planar orthogonal complement vector `(-star u₁, star u₀)` in `ℂ²`. -/
def vecPerpFinTwo (u : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  !₂[-star (u.ofLp 1), star (u.ofLp 0)]

theorem vecPerpFinTwo_def (u : EuclideanSpace ℂ (Fin 2)) :
    vecPerpFinTwo u = !₂[-star (u.ofLp 1), star (u.ofLp 0)] := by rfl

@[simp, grind =]
theorem vecPerpFinTwo_zero (u : EuclideanSpace ℂ (Fin 2)) :
    (vecPerpFinTwo u).ofLp 0 = -star (u.ofLp 1) := by rfl

@[simp, grind =]
theorem vecPerpFinTwo_one (u : EuclideanSpace ℂ (Fin 2)) :
    (vecPerpFinTwo u).ofLp 1 = star (u.ofLp 0) := by rfl

@[simp]
theorem inner_vecPerpFinTwo_self (u : EuclideanSpace ℂ (Fin 2)) :
    ⟪vecPerpFinTwo u, u⟫_ℂ = 0 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, starRingEnd_apply,
    vecPerpFinTwo_zero, vecPerpFinTwo_one, star_neg, star_star]
  ring

@[simp]
theorem norm_vecPerpFinTwo (u : EuclideanSpace ℂ (Fin 2)) :
    ‖vecPerpFinTwo u‖ = ‖u‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [vecPerpFinTwo_zero, vecPerpFinTwo_one, norm_neg, norm_star]
  ring

theorem norm_inner_vecPerpFinTwo_eq (u v : EuclideanSpace ℂ (Fin 2)) :
    ‖⟪vecPerpFinTwo u, v⟫_ℂ‖ = ‖-(u.ofLp 1 * v.ofLp 0) + u.ofLp 0 * v.ofLp 1‖ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, starRingEnd_apply, vecPerpFinTwo_zero, vecPerpFinTwo_one,
    star_neg, star_star]
  ring_nf

theorem norm_inner_vecPerpFinTwo_le_mul (u v : EuclideanSpace ℂ (Fin 2)) :
    ‖⟪vecPerpFinTwo u, v⟫_ℂ‖ ≤ ‖u‖ * ‖v‖ := by
  calc ‖⟪vecPerpFinTwo u, v⟫_ℂ‖
    _ ≤ ‖vecPerpFinTwo u‖ * ‖v‖ := norm_inner_le_norm _ _
    _ = ‖u‖ * ‖v‖ := by rw [norm_vecPerpFinTwo]

namespace ChemotaxisPDE

/-- Discriminant `Δ_k = tr(J_k)² - 4 det(J_k) = (a - d)² + 4 b c` of `J_k`. -/
def modeDiscriminant (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) : ℝ :=
  (P.modeJacobian u₀ v₀ k2).trace ^ 2 - 4 * P.dispersionPoly u₀ v₀ k2

theorem modeDiscriminant_def (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) :
    P.modeDiscriminant u₀ v₀ k2 =
      (P.modeJacobian u₀ v₀ k2).trace ^ 2 - 4 * P.dispersionPoly u₀ v₀ k2 := by rfl

theorem modeDiscriminant_eq (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) :
    P.modeDiscriminant u₀ v₀ k2 =
      (P.reactJacobian u₀ v₀ 0 0 - P.reactJacobian u₀ v₀ 1 1 + k2 * (P.Dv - P.Du)) ^ 2 +
        4 * P.reactJacobian u₀ v₀ 1 0 *
          (P.reactJacobian u₀ v₀ 0 1 + k2 * (P.beta * P.ell u₀)) := by
  rw [modeDiscriminant_def, modeJacobian_trace, dispersionPoly_def, dispersionA_def,
    Matrix.det_fin_two]
  ring

/-- Complex square root branch matching real `√Δ_k ≥ 0` when `Δ_k ≥ 0` and purely imaginary
`i √(-Δ_k)` when `Δ_k < 0`. -/
def modeEigSqrt (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) : ℂ :=
  if 0 ≤ P.modeDiscriminant u₀ v₀ k2 then (Real.sqrt (P.modeDiscriminant u₀ v₀ k2) : ℂ)
  else (Real.sqrt (-P.modeDiscriminant u₀ v₀ k2) : ℂ) * Complex.I

theorem modeEigSqrt_def (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) :
    P.modeEigSqrt u₀ v₀ k2 =
      if 0 ≤ P.modeDiscriminant u₀ v₀ k2 then (Real.sqrt (P.modeDiscriminant u₀ v₀ k2) : ℂ)
      else (Real.sqrt (-P.modeDiscriminant u₀ v₀ k2) : ℂ) * Complex.I := by rfl

theorem modeEigSqrt_of_nonneg {P : ChemotaxisPDE} {u₀ v₀ k2 : ℝ}
    (h : 0 ≤ P.modeDiscriminant u₀ v₀ k2) :
    P.modeEigSqrt u₀ v₀ k2 = (Real.sqrt (P.modeDiscriminant u₀ v₀ k2) : ℂ) := by
  rw [modeEigSqrt_def]
  split_ifs
  rfl

theorem modeEigSqrt_of_neg {P : ChemotaxisPDE} {u₀ v₀ k2 : ℝ}
    (h : P.modeDiscriminant u₀ v₀ k2 < 0) :
    P.modeEigSqrt u₀ v₀ k2 = (Real.sqrt (-P.modeDiscriminant u₀ v₀ k2) : ℂ) * Complex.I := by
  rw [modeEigSqrt_def]
  split_ifs with hc
  · exact absurd hc h.not_ge
  · rfl

@[simp]
theorem modeEigSqrt_sq (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) :
    P.modeEigSqrt u₀ v₀ k2 ^ 2 = (P.modeDiscriminant u₀ v₀ k2 : ℂ) := by
  by_cases h : 0 ≤ P.modeDiscriminant u₀ v₀ k2
  · rw [modeEigSqrt_of_nonneg h, ← Complex.ofReal_pow, Real.sq_sqrt h]
  · have hneg : P.modeDiscriminant u₀ v₀ k2 < 0 := lt_of_not_ge h
    rw [modeEigSqrt_of_neg hneg, mul_pow, Complex.I_sq, ← Complex.ofReal_pow,
      Real.sq_sqrt (by linarith)]
    push_cast
    ring

theorem modeEigSqrt_eq_zero_iff (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) :
    P.modeEigSqrt u₀ v₀ k2 = 0 ↔ P.modeDiscriminant u₀ v₀ k2 = 0 := by
  constructor
  · intro h
    have hsq : P.modeEigSqrt u₀ v₀ k2 ^ 2 = 0 := by rw [h]; simp
    rw [modeEigSqrt_sq] at hsq
    exact Complex.ofReal_eq_zero.mp hsq
  · intro h
    rw [modeEigSqrt_of_nonneg h.ge, h, Real.sqrt_zero, Complex.ofReal_zero]

/-- Principal eigenvalue `λ₊(k²)` of `J_k`. -/
def eigenvaluePlus (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) : ℂ :=
  ((P.modeJacobian u₀ v₀ k2).trace + P.modeEigSqrt u₀ v₀ k2) / 2

theorem eigenvaluePlus_def (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) :
    P.eigenvaluePlus u₀ v₀ k2 =
      ((P.modeJacobian u₀ v₀ k2).trace + P.modeEigSqrt u₀ v₀ k2) / 2 := by rfl

/-- Secondary eigenvalue `λ₋(k²)` of `J_k`. -/
def eigenvalueMinus (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) : ℂ :=
  ((P.modeJacobian u₀ v₀ k2).trace - P.modeEigSqrt u₀ v₀ k2) / 2

theorem eigenvalueMinus_def (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) :
    P.eigenvalueMinus u₀ v₀ k2 =
      ((P.modeJacobian u₀ v₀ k2).trace - P.modeEigSqrt u₀ v₀ k2) / 2 := by rfl

theorem eigenvaluePlus_add_eigenvalueMinus (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) :
    P.eigenvaluePlus u₀ v₀ k2 + P.eigenvalueMinus u₀ v₀ k2 =
      ((P.modeJacobian u₀ v₀ k2).trace : ℂ) := by
  rw [eigenvaluePlus_def, eigenvalueMinus_def]
  ring

theorem eigenvaluePlus_mul_eigenvalueMinus (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) :
    P.eigenvaluePlus u₀ v₀ k2 * P.eigenvalueMinus u₀ v₀ k2 =
      (P.dispersionPoly u₀ v₀ k2 : ℂ) := by
  rw [eigenvaluePlus_def, eigenvalueMinus_def]
  have hsq : P.modeEigSqrt u₀ v₀ k2 ^ 2 = (P.modeDiscriminant u₀ v₀ k2 : ℂ) :=
    P.modeEigSqrt_sq u₀ v₀ k2
  rw [modeDiscriminant_def] at hsq
  push_cast at hsq
  linear_combination -(1 / 4 : ℂ) * hsq

theorem eigenvaluePlus_sub_eigenvalueMinus (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) :
    P.eigenvaluePlus u₀ v₀ k2 - P.eigenvalueMinus u₀ v₀ k2 = P.modeEigSqrt u₀ v₀ k2 := by
  rw [eigenvaluePlus_def, eigenvalueMinus_def]
  ring

theorem eigenvaluePlus_re_of_disc_nonneg {P : ChemotaxisPDE} {u₀ v₀ k2 : ℝ}
    (h : 0 ≤ P.modeDiscriminant u₀ v₀ k2) :
    (P.eigenvaluePlus u₀ v₀ k2).re =
      ((P.modeJacobian u₀ v₀ k2).trace + Real.sqrt (P.modeDiscriminant u₀ v₀ k2)) / 2 := by
  rw [eigenvaluePlus_def, modeEigSqrt_of_nonneg h]
  simp

theorem eigenvalueMinus_re_of_disc_nonneg {P : ChemotaxisPDE} {u₀ v₀ k2 : ℝ}
    (h : 0 ≤ P.modeDiscriminant u₀ v₀ k2) :
    (P.eigenvalueMinus u₀ v₀ k2).re =
      ((P.modeJacobian u₀ v₀ k2).trace - Real.sqrt (P.modeDiscriminant u₀ v₀ k2)) / 2 := by
  rw [eigenvalueMinus_def, modeEigSqrt_of_nonneg h]
  simp

theorem eigenvaluePlus_im_of_disc_nonneg {P : ChemotaxisPDE} {u₀ v₀ k2 : ℝ}
    (h : 0 ≤ P.modeDiscriminant u₀ v₀ k2) :
    (P.eigenvaluePlus u₀ v₀ k2).im = 0 := by
  rw [eigenvaluePlus_def, modeEigSqrt_of_nonneg h]
  simp

theorem eigenvalueMinus_im_of_disc_nonneg {P : ChemotaxisPDE} {u₀ v₀ k2 : ℝ}
    (h : 0 ≤ P.modeDiscriminant u₀ v₀ k2) :
    (P.eigenvalueMinus u₀ v₀ k2).im = 0 := by
  rw [eigenvalueMinus_def, modeEigSqrt_of_nonneg h]
  simp

theorem eigenvalueMinus_re_lt_eigenvaluePlus_re_of_disc_pos {P : ChemotaxisPDE} {u₀ v₀ k2 : ℝ}
    (h : 0 < P.modeDiscriminant u₀ v₀ k2) :
    (P.eigenvalueMinus u₀ v₀ k2).re < (P.eigenvaluePlus u₀ v₀ k2).re := by
  rw [eigenvalueMinus_re_of_disc_nonneg h.le, eigenvaluePlus_re_of_disc_nonneg h.le]
  have hs : 0 < Real.sqrt (P.modeDiscriminant u₀ v₀ k2) := Real.sqrt_pos.mpr h
  linarith

theorem eigenvaluePlus_re_lt_zero_of_hurwitz {P : ChemotaxisPDE} {u₀ v₀ k2 : ℝ}
    (htr : (P.modeJacobian u₀ v₀ k2).trace < 0)
    (hdet : 0 < P.dispersionPoly u₀ v₀ k2) :
    (P.eigenvaluePlus u₀ v₀ k2).re < 0 := by
  by_cases hdisc : 0 ≤ P.modeDiscriminant u₀ v₀ k2
  · rw [eigenvaluePlus_re_of_disc_nonneg hdisc]
    have hs_sq : Real.sqrt (P.modeDiscriminant u₀ v₀ k2) ^ 2 =
        (P.modeJacobian u₀ v₀ k2).trace ^ 2 - 4 * P.dispersionPoly u₀ v₀ k2 := by
      rw [Real.sq_sqrt hdisc, modeDiscriminant_def]
    have hlt_sq : Real.sqrt (P.modeDiscriminant u₀ v₀ k2) ^ 2 <
        (-(P.modeJacobian u₀ v₀ k2).trace) ^ 2 := by
      rw [hs_sq]
      linarith
    have hlt : Real.sqrt (P.modeDiscriminant u₀ v₀ k2) < -(P.modeJacobian u₀ v₀ k2).trace :=
      lt_of_pow_lt_pow_left₀ 2 (by linarith) hlt_sq
    linarith
  · rw [eigenvaluePlus_def, modeEigSqrt_of_neg (lt_of_not_ge hdisc)]
    simp only [Complex.div_ofNat_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im]
    linarith

theorem aeval_charpoly_modeJacobian_eq (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) (z : ℂ) :
    Polynomial.aeval z (P.modeJacobian u₀ v₀ k2).charpoly =
      (z - P.eigenvaluePlus u₀ v₀ k2) * (z - P.eigenvalueMinus u₀ v₀ k2) := by
  rw [Matrix.charpoly_fin_two, modeJacobian_det_eq_dispersionPoly]
  simp only [map_add, map_sub, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
    Polynomial.aeval_X_pow]
  have hsum := P.eigenvaluePlus_add_eigenvalueMinus u₀ v₀ k2
  have hprod := P.eigenvaluePlus_mul_eigenvalueMinus u₀ v₀ k2
  linear_combination z * hsum - hprod

/-- Spectrum of `(P.modeJacobian u₀ v₀ k2).toComplex` equals `{λ₊(k²), λ₋(k²)}`. -/
theorem mem_spectrum_modeJacobian_iff (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) (z : ℂ) :
    z ∈ spectrum ℂ (P.modeJacobian u₀ v₀ k2).toComplex ↔
      z = P.eigenvaluePlus u₀ v₀ k2 ∨ z = P.eigenvalueMinus u₀ v₀ k2 := by
  rw [Matrix.mem_spectrum_toComplex_iff_aeval_eq_zero, aeval_charpoly_modeJacobian_eq, mul_eq_zero,
    sub_eq_zero, sub_eq_zero]

/-- Spectral abscissa `α(J_k)` equals `Re(λ₊(k²))`. -/
theorem spectralAbscissa_modeJacobian_eq (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) :
    (P.modeJacobian u₀ v₀ k2).spectralAbscissa = (P.eigenvaluePlus u₀ v₀ k2).re := by
  have hsre : 0 ≤ (P.modeEigSqrt u₀ v₀ k2).re := by
    by_cases h : 0 ≤ P.modeDiscriminant u₀ v₀ k2
    · rw [modeEigSqrt_of_nonneg h, Complex.ofReal_re]
      exact Real.sqrt_nonneg _
    · rw [modeEigSqrt_of_neg (lt_of_not_ge h)]
      simp
  have hle : (P.eigenvalueMinus u₀ v₀ k2).re ≤ (P.eigenvaluePlus u₀ v₀ k2).re := by
    rw [eigenvaluePlus_def, eigenvalueMinus_def]
    simp only [Complex.div_ofNat_re, Complex.add_re, Complex.sub_re, Complex.ofReal_re]
    linarith
  refine le_antisymm ?_ ?_
  · rw [Matrix.spectralAbscissa_le_iff_forall_re_le]
    intro z hz
    rcases (P.mem_spectrum_modeJacobian_iff u₀ v₀ k2 z).mp hz with rfl | rfl
    · exact le_rfl
    · exact hle
  · exact Matrix.re_le_spectralAbscissa
      ((P.mem_spectrum_modeJacobian_iff u₀ v₀ k2 _).mpr (Or.inl rfl))

theorem eigenvaluePlus_re_of_disc_nonpos {P : ChemotaxisPDE} {u₀ v₀ k2 : ℝ}
    (h : P.modeDiscriminant u₀ v₀ k2 ≤ 0) :
    (P.eigenvaluePlus u₀ v₀ k2).re = (P.modeJacobian u₀ v₀ k2).trace / 2 := by
  rcases eq_or_lt_of_le h with h0 | hlt
  · rw [eigenvaluePlus_def, modeEigSqrt_of_nonneg h0.symm.le, h0, Real.sqrt_zero,
      Complex.ofReal_zero, add_zero]
    simp
  · rw [eigenvaluePlus_def, modeEigSqrt_of_neg hlt]
    simp

theorem eigenvaluePlus_im_of_disc_neg {P : ChemotaxisPDE} {u₀ v₀ k2 : ℝ}
    (h : P.modeDiscriminant u₀ v₀ k2 < 0) :
    (P.eigenvaluePlus u₀ v₀ k2).im = Real.sqrt (-P.modeDiscriminant u₀ v₀ k2) / 2 := by
  rw [eigenvaluePlus_def, modeEigSqrt_of_neg h]
  simp

theorem eigenvalueMinus_eq_star_of_disc_nonpos {P : ChemotaxisPDE} {u₀ v₀ k2 : ℝ}
    (h : P.modeDiscriminant u₀ v₀ k2 ≤ 0) :
    P.eigenvalueMinus u₀ v₀ k2 = starRingEnd ℂ (P.eigenvaluePlus u₀ v₀ k2) := by
  rw [eigenvaluePlus_def, eigenvalueMinus_def]
  rcases eq_or_lt_of_le h with h0 | hlt
  · rw [modeEigSqrt_of_nonneg h0.symm.le, h0, Real.sqrt_zero, Complex.ofReal_zero]
    simp [map_ofNat]
  · rw [modeEigSqrt_of_neg hlt]
    apply Complex.ext <;> simp [map_ofNat]

end ChemotaxisPDE

end Eigenvalues

/-! ### 2. Eigenvectors and Non-Normality Measure `\label{eq:non_normality}` -/

section NonNormalityMeasure

namespace ChemotaxisPDE

/-- Unnormalized eigenvector `\tilde{v}_+(k²)` corresponding to `λ₊(k²)`. -/
def rawEigvecPlus (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  !₂[((P.modeJacobian u₀ v₀ k2 0 0 - P.modeJacobian u₀ v₀ k2 1 1 : ℝ) : ℂ) +
      P.modeEigSqrt u₀ v₀ k2,
    ((2 * P.modeJacobian u₀ v₀ k2 1 0 : ℝ) : ℂ)]

theorem rawEigvecPlus_def (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) :
    P.rawEigvecPlus u₀ v₀ k2 =
      !₂[((P.modeJacobian u₀ v₀ k2 0 0 - P.modeJacobian u₀ v₀ k2 1 1 : ℝ) : ℂ) +
          P.modeEigSqrt u₀ v₀ k2,
        ((2 * P.modeJacobian u₀ v₀ k2 1 0 : ℝ) : ℂ)] := by rfl

/-- Unnormalized eigenvector `\tilde{v}_-(k²)` corresponding to `λ₋(k²)`. -/
def rawEigvecMinus (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  !₂[((P.modeJacobian u₀ v₀ k2 0 0 - P.modeJacobian u₀ v₀ k2 1 1 : ℝ) : ℂ) -
      P.modeEigSqrt u₀ v₀ k2,
    ((2 * P.modeJacobian u₀ v₀ k2 1 0 : ℝ) : ℂ)]

theorem rawEigvecMinus_def (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) :
    P.rawEigvecMinus u₀ v₀ k2 =
      !₂[((P.modeJacobian u₀ v₀ k2 0 0 - P.modeJacobian u₀ v₀ k2 1 1 : ℝ) : ℂ) -
          P.modeEigSqrt u₀ v₀ k2,
        ((2 * P.modeJacobian u₀ v₀ k2 1 0 : ℝ) : ℂ)] := by rfl

@[simp]
theorem rawEigvecPlus_ofLp_zero (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) :
    (P.rawEigvecPlus u₀ v₀ k2).ofLp 0 =
      ((P.modeJacobian u₀ v₀ k2 0 0 - P.modeJacobian u₀ v₀ k2 1 1 : ℝ) : ℂ) +
        P.modeEigSqrt u₀ v₀ k2 := by rfl

@[simp]
theorem rawEigvecPlus_ofLp_one (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) :
    (P.rawEigvecPlus u₀ v₀ k2).ofLp 1 = ((2 * P.modeJacobian u₀ v₀ k2 1 0 : ℝ) : ℂ) := by rfl

@[simp]
theorem rawEigvecMinus_ofLp_zero (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) :
    (P.rawEigvecMinus u₀ v₀ k2).ofLp 0 =
      ((P.modeJacobian u₀ v₀ k2 0 0 - P.modeJacobian u₀ v₀ k2 1 1 : ℝ) : ℂ) -
        P.modeEigSqrt u₀ v₀ k2 := by rfl

@[simp]
theorem rawEigvecMinus_ofLp_one (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) :
    (P.rawEigvecMinus u₀ v₀ k2).ofLp 1 = ((2 * P.modeJacobian u₀ v₀ k2 1 0 : ℝ) : ℂ) := by rfl

private lemma toComplex_modeJacobian_mulVec_eigenvec (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ)
    (sgn : ℂ) (hsgn : sgn ^ 2 = (P.modeDiscriminant u₀ v₀ k2 : ℂ)) :
    let J := P.modeJacobian u₀ v₀ k2
    let v : EuclideanSpace ℂ (Fin 2) := !₂[((J 0 0 - J 1 1 : ℝ) : ℂ) + sgn, ((2 * J 1 0 : ℝ) : ℂ)]
    let lam : ℂ := ((J.trace : ℂ) + sgn) / 2
    J.toComplex.toEuclideanLin v = lam • v := by
  intro J v lam
  have hdisc : (P.modeDiscriminant u₀ v₀ k2 : ℂ) =
      ((J 0 0 - J 1 1 : ℝ) : ℂ) ^ 2 + 4 * (J 1 0 : ℂ) * (J 0 1 : ℂ) := by
    have hr : P.modeDiscriminant u₀ v₀ k2 = (J 0 0 - J 1 1) ^ 2 + 4 * J 1 0 * J 0 1 := by
      dsimp only [J]
      rw [P.modeDiscriminant_eq u₀ v₀ k2, modeJacobian_zero_zero, modeJacobian_one_one,
        modeJacobian_zero_one, modeJacobian_one_zero]
      ring
    exact_mod_cast hr
  have hsgn' : sgn ^ 2 = ((J 0 0 : ℂ) - (J 1 1 : ℂ)) ^ 2 + 4 * (J 1 0 : ℂ) * (J 0 1 : ℂ) := by
    simpa only [Complex.ofReal_sub] using hsgn.trans hdisc
  have htr : (J.trace : ℂ) = (J 0 0 : ℂ) + (J 1 1 : ℂ) := by
    rw [Matrix.trace_fin_two]; push_cast; rfl
  apply WithLp.ofLp_injective 2
  refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · simp only [toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two, Matrix.toComplex_real,
      Matrix.map_apply, PiLp.smul_apply, smul_eq_mul, v, lam, Matrix.cons_val_zero,
      Matrix.cons_val_one, htr, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]
    linear_combination -(1 / 2 : ℂ) * hsgn'
  · simp only [toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two, Matrix.toComplex_real,
      Matrix.map_apply, PiLp.smul_apply, smul_eq_mul, v, lam, Matrix.cons_val_zero,
      Matrix.cons_val_one, htr, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring

/-- `\tilde{v}_+(k²)` satisfies `J_k \tilde{v}_+ = λ_+ \tilde{v}_+`. -/
theorem modeJacobian_toEuclideanLin_rawEigvecPlus (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) :
    (P.modeJacobian u₀ v₀ k2).toComplex.toEuclideanLin (P.rawEigvecPlus u₀ v₀ k2) =
      P.eigenvaluePlus u₀ v₀ k2 • P.rawEigvecPlus u₀ v₀ k2 :=
  toComplex_modeJacobian_mulVec_eigenvec P u₀ v₀ k2 (P.modeEigSqrt u₀ v₀ k2)
    (P.modeEigSqrt_sq u₀ v₀ k2)

/-- `\tilde{v}_-(k²)` satisfies `J_k \tilde{v}_- = λ_- \tilde{v}_-`. -/
theorem modeJacobian_toEuclideanLin_rawEigvecMinus (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) :
    (P.modeJacobian u₀ v₀ k2).toComplex.toEuclideanLin (P.rawEigvecMinus u₀ v₀ k2) =
      P.eigenvalueMinus u₀ v₀ k2 • P.rawEigvecMinus u₀ v₀ k2 := by
  have hsgn : (-P.modeEigSqrt u₀ v₀ k2) ^ 2 = (P.modeDiscriminant u₀ v₀ k2 : ℂ) := by
    rw [neg_sq]; exact P.modeEigSqrt_sq u₀ v₀ k2
  simpa only [rawEigvecMinus_def, eigenvalueMinus_def, ← sub_eq_add_neg] using
    toComplex_modeJacobian_mulVec_eigenvec P u₀ v₀ k2 (-P.modeEigSqrt u₀ v₀ k2) hsgn

theorem rawEigvecPlus_ne_zero {P : ChemotaxisPDE} {u₀ v₀ k2 : ℝ}
    (hgu : P.reactJacobian u₀ v₀ 1 0 ≠ 0) : P.rawEigvecPlus u₀ v₀ k2 ≠ 0 := by
  intro h
  have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v.ofLp 1) h
  simp only [rawEigvecPlus_ofLp_one, modeJacobian_one_zero, PiLp.zero_apply,
    Complex.ofReal_eq_zero, mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at h1
  exact hgu h1

theorem rawEigvecMinus_ne_zero {P : ChemotaxisPDE} {u₀ v₀ k2 : ℝ}
    (hgu : P.reactJacobian u₀ v₀ 1 0 ≠ 0) : P.rawEigvecMinus u₀ v₀ k2 ≠ 0 := by
  intro h
  have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v.ofLp 1) h
  simp only [rawEigvecMinus_ofLp_one, modeJacobian_one_zero, PiLp.zero_apply,
    Complex.ofReal_eq_zero, mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at h1
  exact hgu h1

/-- Normalized eigenvector `v₊(k²) = \tilde{v}_+ / ‖\tilde{v}_+‖`. -/
def unitEigvecPlus (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  ((‖P.rawEigvecPlus u₀ v₀ k2‖ : ℝ) : ℂ)⁻¹ • P.rawEigvecPlus u₀ v₀ k2

theorem unitEigvecPlus_def (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) :
    P.unitEigvecPlus u₀ v₀ k2 =
      ((‖P.rawEigvecPlus u₀ v₀ k2‖ : ℝ) : ℂ)⁻¹ • P.rawEigvecPlus u₀ v₀ k2 := by rfl

/-- Normalized eigenvector `v₋(k²) = \tilde{v}_- / ‖\tilde{v}_-‖`. -/
def unitEigvecMinus (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  ((‖P.rawEigvecMinus u₀ v₀ k2‖ : ℝ) : ℂ)⁻¹ • P.rawEigvecMinus u₀ v₀ k2

theorem unitEigvecMinus_def (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) :
    P.unitEigvecMinus u₀ v₀ k2 =
      ((‖P.rawEigvecMinus u₀ v₀ k2‖ : ℝ) : ℂ)⁻¹ • P.rawEigvecMinus u₀ v₀ k2 := by rfl

theorem norm_unitEigvecPlus {P : ChemotaxisPDE} {u₀ v₀ k2 : ℝ}
    (hgu : P.reactJacobian u₀ v₀ 1 0 ≠ 0) : ‖P.unitEigvecPlus u₀ v₀ k2‖ = 1 := by
  have hpos : 0 < ‖P.rawEigvecPlus u₀ v₀ k2‖ := norm_pos_iff.mpr (P.rawEigvecPlus_ne_zero hgu)
  rw [unitEigvecPlus_def, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le,
    inv_mul_cancel₀ hpos.ne']

theorem norm_unitEigvecMinus {P : ChemotaxisPDE} {u₀ v₀ k2 : ℝ}
    (hgu : P.reactJacobian u₀ v₀ 1 0 ≠ 0) : ‖P.unitEigvecMinus u₀ v₀ k2‖ = 1 := by
  have hpos : 0 < ‖P.rawEigvecMinus u₀ v₀ k2‖ := norm_pos_iff.mpr (P.rawEigvecMinus_ne_zero hgu)
  rw [unitEigvecMinus_def, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le,
    inv_mul_cancel₀ hpos.ne']

theorem modeJacobian_toEuclideanLin_unitEigvecPlus (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) :
    (P.modeJacobian u₀ v₀ k2).toComplex.toEuclideanLin (P.unitEigvecPlus u₀ v₀ k2) =
      P.eigenvaluePlus u₀ v₀ k2 • P.unitEigvecPlus u₀ v₀ k2 := by
  rw [unitEigvecPlus_def, map_smul, modeJacobian_toEuclideanLin_rawEigvecPlus, smul_comm]

theorem modeJacobian_toEuclideanLin_unitEigvecMinus (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) :
    (P.modeJacobian u₀ v₀ k2).toComplex.toEuclideanLin (P.unitEigvecMinus u₀ v₀ k2) =
      P.eigenvalueMinus u₀ v₀ k2 • P.unitEigvecMinus u₀ v₀ k2 := by
  rw [unitEigvecMinus_def, map_smul, modeJacobian_toEuclideanLin_rawEigvecMinus, smul_comm]

/-- Eigenvector orthogonality measure `δ(k²) = |⟨v₊⊥, v₋⟩|`. -/
def eigvecOrthogonality (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) : ℝ :=
  ‖⟪vecPerpFinTwo (P.unitEigvecPlus u₀ v₀ k2), P.unitEigvecMinus u₀ v₀ k2⟫_ℂ‖

theorem eigvecOrthogonality_def (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) :
    P.eigvecOrthogonality u₀ v₀ k2 =
      ‖⟪vecPerpFinTwo (P.unitEigvecPlus u₀ v₀ k2), P.unitEigvecMinus u₀ v₀ k2⟫_ℂ‖ := by rfl

theorem eigvecOrthogonality_nonneg (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) :
    0 ≤ P.eigvecOrthogonality u₀ v₀ k2 := norm_nonneg _

theorem eigvecOrthogonality_le_one {P : ChemotaxisPDE} {u₀ v₀ k2 : ℝ}
    (hgu : P.reactJacobian u₀ v₀ 1 0 ≠ 0) : P.eigvecOrthogonality u₀ v₀ k2 ≤ 1 := by
  rw [eigvecOrthogonality_def]
  calc ‖⟪vecPerpFinTwo (P.unitEigvecPlus u₀ v₀ k2), P.unitEigvecMinus u₀ v₀ k2⟫_ℂ‖
    _ ≤ ‖P.unitEigvecPlus u₀ v₀ k2‖ * ‖P.unitEigvecMinus u₀ v₀ k2‖ :=
        norm_inner_vecPerpFinTwo_le_mul _ _
    _ = 1 := by rw [P.norm_unitEigvecPlus hgu, P.norm_unitEigvecMinus hgu, mul_one]

/-- Closed-form non-normality formula for the mode Jacobian `J_k`. -/
def nonNormalityFormula (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) : ℝ :=
  Real.sqrt
    (|P.modeDiscriminant u₀ v₀ k2| /
      ((P.reactJacobian u₀ v₀ 0 0 - P.reactJacobian u₀ v₀ 1 1 + k2 * (P.Dv - P.Du)) ^ 2 +
        (P.reactJacobian u₀ v₀ 1 0 + P.reactJacobian u₀ v₀ 0 1 +
          k2 * (P.beta * P.ell u₀)) ^ 2))

theorem nonNormalityFormula_def (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) :
    P.nonNormalityFormula u₀ v₀ k2 =
      Real.sqrt
        (|P.modeDiscriminant u₀ v₀ k2| /
          ((P.reactJacobian u₀ v₀ 0 0 - P.reactJacobian u₀ v₀ 1 1 + k2 * (P.Dv - P.Du)) ^ 2 +
            (P.reactJacobian u₀ v₀ 1 0 + P.reactJacobian u₀ v₀ 0 1 +
              k2 * (P.beta * P.ell u₀)) ^ 2)) := by rfl

theorem nonNormalityFormula_nonneg (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) :
    0 ≤ P.nonNormalityFormula u₀ v₀ k2 := Real.sqrt_nonneg _

private lemma eigvecOrthogonality_raw_ratio (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) :
    P.eigvecOrthogonality u₀ v₀ k2 =
      (4 * |P.reactJacobian u₀ v₀ 1 0| * Real.sqrt |P.modeDiscriminant u₀ v₀ k2|) /
        (‖P.rawEigvecPlus u₀ v₀ k2‖ * ‖P.rawEigvecMinus u₀ v₀ k2‖) := by
  rw [eigvecOrthogonality_def, unitEigvecPlus_def, unitEigvecMinus_def,
    norm_inner_vecPerpFinTwo_eq]
  set np := ‖P.rawEigvecPlus u₀ v₀ k2‖
  set nm := ‖P.rawEigvecMinus u₀ v₀ k2‖
  set vp := P.rawEigvecPlus u₀ v₀ k2
  set vm := P.rawEigvecMinus u₀ v₀ k2
  have hrew : -(((np : ℂ)⁻¹ • vp).ofLp 1 * ((nm : ℂ)⁻¹ • vm).ofLp 0) +
      ((np : ℂ)⁻¹ • vp).ofLp 0 * ((nm : ℂ)⁻¹ • vm).ofLp 1 =
      ((np : ℂ)⁻¹ * (nm : ℂ)⁻¹) * (-(vp.ofLp 1 * vm.ofLp 0) + vp.ofLp 0 * vm.ofLp 1) := by
    simp only [PiLp.smul_apply, smul_eq_mul]
    ring
  have hdet : -(vp.ofLp 1 * vm.ofLp 0) + vp.ofLp 0 * vm.ofLp 1 =
      ((4 * P.reactJacobian u₀ v₀ 1 0 : ℝ) : ℂ) * P.modeEigSqrt u₀ v₀ k2 := by
    dsimp only [vp, vm]
    simp only [rawEigvecPlus_ofLp_zero, rawEigvecPlus_ofLp_one, rawEigvecMinus_ofLp_zero,
      rawEigvecMinus_ofLp_one, modeJacobian_one_zero]
    push_cast
    ring
  rw [hrew, hdet, norm_mul, norm_mul, norm_mul, norm_inv, norm_inv, Complex.norm_real,
    Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
    Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs, abs_mul,
    show |(4 : ℝ)| = 4 by norm_num]
  have hns : ‖P.modeEigSqrt u₀ v₀ k2‖ = Real.sqrt |P.modeDiscriminant u₀ v₀ k2| := by
    by_cases h : 0 ≤ P.modeDiscriminant u₀ v₀ k2
    · rw [modeEigSqrt_of_nonneg h, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        abs_of_nonneg h]
    · have hlt : P.modeDiscriminant u₀ v₀ k2 < 0 := lt_of_not_ge h
      rw [modeEigSqrt_of_neg hlt, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), abs_of_neg hlt]
  rw [hns]
  ring

/-- Denominator product identity in the real-eigenvalue regime `0 ≤ modeDiscriminant`:
`‖\tilde{v}_+‖ ‖\tilde{v}_-‖ = 4 |g_u| √((a - d)² + (g_u + b)²)`. -/
theorem norm_rawEigvecPlus_mul_norm_rawEigvecMinus_of_nonneg {P : ChemotaxisPDE}
    {u₀ v₀ k2 : ℝ} (hdisc : 0 ≤ P.modeDiscriminant u₀ v₀ k2) :
    ‖P.rawEigvecPlus u₀ v₀ k2‖ * ‖P.rawEigvecMinus u₀ v₀ k2‖ =
      4 * |P.reactJacobian u₀ v₀ 1 0| *
        Real.sqrt
          ((P.reactJacobian u₀ v₀ 0 0 - P.reactJacobian u₀ v₀ 1 1 + k2 * (P.Dv - P.Du)) ^ 2 +
            (P.reactJacobian u₀ v₀ 1 0 + P.reactJacobian u₀ v₀ 0 1 +
              k2 * (P.beta * P.ell u₀)) ^ 2) := by
  set a := P.modeJacobian u₀ v₀ k2 0 0
  set d := P.modeJacobian u₀ v₀ k2 1 1
  set b := P.modeJacobian u₀ v₀ k2 0 1
  set c := P.modeJacobian u₀ v₀ k2 1 0
  set s := Real.sqrt (P.modeDiscriminant u₀ v₀ k2)
  have had_eq : a - d =
      P.reactJacobian u₀ v₀ 0 0 - P.reactJacobian u₀ v₀ 1 1 + k2 * (P.Dv - P.Du) := by
    simp only [a, d, modeJacobian_zero_zero, modeJacobian_one_one]; ring
  have hbc_eq : c + b =
      P.reactJacobian u₀ v₀ 1 0 + P.reactJacobian u₀ v₀ 0 1 + k2 * (P.beta * P.ell u₀) := by
    simp only [b, c, modeJacobian_zero_one, modeJacobian_one_zero]; ring
  have hc_eq : c = P.reactJacobian u₀ v₀ 1 0 := P.modeJacobian_one_zero u₀ v₀ k2
  have hs_sq : s ^ 2 = (a - d) ^ 2 + 4 * c * b := by
    have h2 : s ^ 2 = P.modeDiscriminant u₀ v₀ k2 := Real.sq_sqrt hdisc
    rw [h2, P.modeDiscriminant_eq u₀ v₀ k2]
    dsimp only [a, d, b, c]
    rw [modeJacobian_zero_zero, modeJacobian_one_one, modeJacobian_zero_one, modeJacobian_one_zero]
    ring
  have hp_sq : ‖P.rawEigvecPlus u₀ v₀ k2‖ ^ 2 = ((a - d) + s) ^ 2 + (2 * c) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, rawEigvecPlus_ofLp_zero,
      rawEigvecPlus_ofLp_one, modeEigSqrt_of_nonneg hdisc, ← Complex.ofReal_add,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  have hm_sq : ‖P.rawEigvecMinus u₀ v₀ k2‖ ^ 2 = ((a - d) - s) ^ 2 + (2 * c) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, rawEigvecMinus_ofLp_zero,
      rawEigvecMinus_ofLp_one, modeEigSqrt_of_nonneg hdisc, ← Complex.ofReal_sub,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  set Q := (a - d) ^ 2 + (c + b) ^ 2
  have hQ_nn : 0 ≤ Q := by dsimp only [Q]; positivity
  have hprod_sq : (‖P.rawEigvecPlus u₀ v₀ k2‖ * ‖P.rawEigvecMinus u₀ v₀ k2‖) ^ 2 =
      (4 * |c| * Real.sqrt Q) ^ 2 := by
    have hrhs : (4 * |c| * Real.sqrt Q) ^ 2 = 16 * c ^ 2 * Q := by
      rw [mul_pow, mul_pow, sq_abs, Real.sq_sqrt hQ_nn]; ring
    rw [mul_pow, hp_sq, hm_sq, hrhs]
    set u := a - d
    have h1 : (u + s) ^ 2 + (2 * c) ^ 2 = (u ^ 2 + s ^ 2 + 4 * c ^ 2) + 2 * u * s := by ring
    have h2 : (u - s) ^ 2 + (2 * c) ^ 2 = (u ^ 2 + s ^ 2 + 4 * c ^ 2) - 2 * u * s := by ring
    rw [h1, h2]
    have hdiff : (u ^ 2 + s ^ 2 + 4 * c ^ 2 + 2 * u * s) *
        (u ^ 2 + s ^ 2 + 4 * c ^ 2 - 2 * u * s) =
        (u ^ 2 + s ^ 2 + 4 * c ^ 2) ^ 2 - 4 * u ^ 2 * s ^ 2 := by ring
    rw [hdiff, hs_sq]
    dsimp only [Q, u]
    ring
  have heq := (sq_eq_sq₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)).mp hprod_sq
  have hQ_eq : Q =
      (P.reactJacobian u₀ v₀ 0 0 - P.reactJacobian u₀ v₀ 1 1 + k2 * (P.Dv - P.Du)) ^ 2 +
        (P.reactJacobian u₀ v₀ 1 0 + P.reactJacobian u₀ v₀ 0 1 +
          k2 * (P.beta * P.ell u₀)) ^ 2 := by
    dsimp only [Q]
    rw [had_eq, hbc_eq]
  rwa [hQ_eq, hc_eq] at heq

/-- Exact agreement of `eigvecOrthogonality` with `nonNormalityFormula`
when `J_k` has real eigenvalues (`0 ≤ modeDiscriminant`) and `g_u ≠ 0`. -/
theorem eigvecOrthogonality_eq_nonNormalityFormula_of_disc_nonneg {P : ChemotaxisPDE}
    {u₀ v₀ k2 : ℝ} (hdisc : 0 ≤ P.modeDiscriminant u₀ v₀ k2)
    (hgu : P.reactJacobian u₀ v₀ 1 0 ≠ 0) :
    P.eigvecOrthogonality u₀ v₀ k2 = P.nonNormalityFormula u₀ v₀ k2 := by
  rw [eigvecOrthogonality_raw_ratio, norm_rawEigvecPlus_mul_norm_rawEigvecMinus_of_nonneg hdisc,
    nonNormalityFormula_def, Real.sqrt_div (abs_nonneg _)]
  have hgu_abs : |P.reactJacobian u₀ v₀ 1 0| ≠ 0 := abs_ne_zero.mpr hgu
  field_simp [hgu_abs]

/-- Exact complex-eigenvalue formula for `eigvecOrthogonality` when `modeDiscriminant < 0`:
`δ(k²) = √(-Δ_k) / |g_u - (f_v + k² β ℓ(u₀))|`. -/
theorem eigvecOrthogonality_complex_eq {P : ChemotaxisPDE} {u₀ v₀ k2 : ℝ}
    (hdisc : P.modeDiscriminant u₀ v₀ k2 < 0) :
    P.eigvecOrthogonality u₀ v₀ k2 =
      Real.sqrt (-P.modeDiscriminant u₀ v₀ k2) /
        |P.reactJacobian u₀ v₀ 1 0 -
          (P.reactJacobian u₀ v₀ 0 1 + k2 * (P.beta * P.ell u₀))| := by
  set a := P.modeJacobian u₀ v₀ k2 0 0
  set d := P.modeJacobian u₀ v₀ k2 1 1
  set b := P.modeJacobian u₀ v₀ k2 0 1
  set c := P.modeJacobian u₀ v₀ k2 1 0
  have hdisc_eq : P.modeDiscriminant u₀ v₀ k2 = (a - d) ^ 2 + 4 * c * b := by
    dsimp only [a, d, b, c]
    rw [P.modeDiscriminant_eq u₀ v₀ k2, modeJacobian_zero_zero, modeJacobian_one_one,
      modeJacobian_zero_one, modeJacobian_one_zero]
    ring
  have hcb_neg : c * b < 0 := by linarith [sq_nonneg (a - d)]
  have hc_ne : c ≠ 0 := fun hc ↦ by simp [hc] at hcb_neg
  have hsq : Real.sqrt (-P.modeDiscriminant u₀ v₀ k2) ^ 2 = -P.modeDiscriminant u₀ v₀ k2 :=
    Real.sq_sqrt (by linarith)
  have hnorm_sq_p : ‖P.rawEigvecPlus u₀ v₀ k2‖ ^ 2 = 4 * c * (c - b) := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, rawEigvecPlus_ofLp_zero,
      rawEigvecPlus_ofLp_one, modeEigSqrt_of_neg hdisc, Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, zero_add,
      Complex.add_im, Complex.mul_im, mul_one]
    dsimp only [a, d, c] at hdisc_eq ⊢
    linear_combination hsq - hdisc_eq
  have hnorm_sq_m : ‖P.rawEigvecMinus u₀ v₀ k2‖ ^ 2 = 4 * c * (c - b) := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, rawEigvecMinus_ofLp_zero,
      rawEigvecMinus_ofLp_one, modeEigSqrt_of_neg hdisc, Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero,
      Complex.sub_im, Complex.mul_im, mul_one, zero_sub]
    dsimp only [a, d, c] at hdisc_eq ⊢
    linear_combination hsq - hdisc_eq
  have hprod : ‖P.rawEigvecPlus u₀ v₀ k2‖ * ‖P.rawEigvecMinus u₀ v₀ k2‖ = 4 * |c| * |c - b| := by
    have hrhs : (4 * |c| * |c - b|) ^ 2 = 16 * c ^ 2 * (c - b) ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs, sq_abs]; ring
    have hp2 : (‖P.rawEigvecPlus u₀ v₀ k2‖ * ‖P.rawEigvecMinus u₀ v₀ k2‖) ^ 2 =
        (4 * |c| * |c - b|) ^ 2 := by
      rw [mul_pow, hnorm_sq_p, hnorm_sq_m, hrhs]
      ring
    exact (sq_eq_sq₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)).mp hp2
  rw [eigvecOrthogonality_raw_ratio, hprod, abs_of_neg hdisc]
  have hc_abs : |P.reactJacobian u₀ v₀ 1 0| ≠ 0 := by
    rw [← P.modeJacobian_one_zero u₀ v₀ k2]
    exact abs_ne_zero.mpr hc_ne
  have hce : c = P.reactJacobian u₀ v₀ 1 0 := P.modeJacobian_one_zero u₀ v₀ k2
  have hbe : b = P.reactJacobian u₀ v₀ 0 1 + k2 * (P.beta * P.ell u₀) :=
    P.modeJacobian_zero_one u₀ v₀ k2
  rw [hce, hbe]
  field_simp [hc_abs]

/-- A real `2 × 2` mode Jacobian `J_k` is normal (`IsStarNormal`) iff it is symmetric
(`J_k 0 1 = J_k 1 0`) or a shifted skew-symmetric rotation
(`J_k 0 0 = J_k 1 1 ∧ J_k 0 1 = -J_k 1 0`). -/
theorem isStarNormal_modeJacobian_iff (P : ChemotaxisPDE) (u₀ v₀ k2 : ℝ) :
    IsStarNormal (P.modeJacobian u₀ v₀ k2) ↔
      P.modeJacobian u₀ v₀ k2 0 1 = P.modeJacobian u₀ v₀ k2 1 0 ∨
        (P.modeJacobian u₀ v₀ k2 0 0 = P.modeJacobian u₀ v₀ k2 1 1 ∧
          P.modeJacobian u₀ v₀ k2 0 1 = -P.modeJacobian u₀ v₀ k2 1 0) := by
  set M := P.modeJacobian u₀ v₀ k2
  rw [isStarNormal_iff, Commute, SemiconjBy, Matrix.star_eq_conjTranspose]
  constructor
  · intro h
    have h00 : (Mᴴ * M) 0 0 = (M * Mᴴ) 0 0 := congr_fun (congr_fun h 0) 0
    have h01 : (Mᴴ * M) 0 1 = (M * Mᴴ) 0 1 := congr_fun (congr_fun h 0) 1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, Fin.sum_univ_two]
      at h00 h01
    by_cases hbc : M 0 1 = M 1 0
    · exact Or.inl hbc
    · right
      have hfac : (M 0 1 - M 1 0) * (M 0 1 + M 1 0) = 0 := by linear_combination -h00
      have hadd : M 0 1 + M 1 0 = 0 := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hbc)
      have hneg : M 0 1 = -M 1 0 := eq_neg_of_add_eq_zero_left hadd
      have hdiag_fac : (M 0 0 - M 1 1) * (M 1 0 - M 0 1) = 0 := by linear_combination -h01
      have hdiag : M 0 0 = M 1 1 :=
        sub_eq_zero.mp ((mul_eq_zero.mp hdiag_fac).resolve_right (sub_ne_zero.mpr (Ne.symm hbc)))
      exact ⟨hdiag, hneg⟩
  · intro h
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, Fin.sum_univ_two]
    rcases h with hbc | ⟨h1, h2⟩
    · fin_cases i <;> fin_cases j <;> simp [hbc, mul_comm]
    · fin_cases i <;> fin_cases j <;> simp [h1, h2] <;> ring

/-- Parallel eigenvectors / coalescent spectrum characterization:
for `g_u ≠ 0`, `δ(k²) = 0 ↔ modeDiscriminant = 0`. -/
theorem eigvecOrthogonality_eq_zero_iff {P : ChemotaxisPDE} {u₀ v₀ k2 : ℝ}
    (hgu : P.reactJacobian u₀ v₀ 1 0 ≠ 0) :
    P.eigvecOrthogonality u₀ v₀ k2 = 0 ↔ P.modeDiscriminant u₀ v₀ k2 = 0 := by
  rw [eigvecOrthogonality_raw_ratio]
  have hp : ‖P.rawEigvecPlus u₀ v₀ k2‖ ≠ 0 := norm_ne_zero_iff.mpr (P.rawEigvecPlus_ne_zero hgu)
  have hm : ‖P.rawEigvecMinus u₀ v₀ k2‖ ≠ 0 := norm_ne_zero_iff.mpr (P.rawEigvecMinus_ne_zero hgu)
  have hden : ‖P.rawEigvecPlus u₀ v₀ k2‖ * ‖P.rawEigvecMinus u₀ v₀ k2‖ ≠ 0 := mul_ne_zero hp hm
  rw [div_eq_zero_iff, or_iff_left hden]
  simp only [mul_eq_zero, OfNat.ofNat_ne_zero, false_or, abs_eq_zero, hgu,
    Real.sqrt_eq_zero (abs_nonneg _)]

/-- For real eigenvalues with positive denominator `(a - d)² + (b + c)² > 0`,
`nonNormalityFormula = 1` iff `J_k` is symmetric (`J_k 0 1 = J_k 1 0`). -/
theorem nonNormalityFormula_eq_one_iff_symmetric {P : ChemotaxisPDE} {u₀ v₀ k2 : ℝ}
    (hdisc : 0 ≤ P.modeDiscriminant u₀ v₀ k2)
    (hden : 0 < (P.reactJacobian u₀ v₀ 0 0 - P.reactJacobian u₀ v₀ 1 1 +
        k2 * (P.Dv - P.Du)) ^ 2 +
      (P.reactJacobian u₀ v₀ 1 0 + P.reactJacobian u₀ v₀ 0 1 + k2 * (P.beta * P.ell u₀)) ^ 2) :
    P.nonNormalityFormula u₀ v₀ k2 = 1 ↔
      P.modeJacobian u₀ v₀ k2 0 1 = P.modeJacobian u₀ v₀ k2 1 0 := by
  set a := P.modeJacobian u₀ v₀ k2 0 0
  set d := P.modeJacobian u₀ v₀ k2 1 1
  set b := P.modeJacobian u₀ v₀ k2 0 1
  set c := P.modeJacobian u₀ v₀ k2 1 0
  have hdisc_eq : P.modeDiscriminant u₀ v₀ k2 = (a - d) ^ 2 + 4 * c * b := by
    dsimp only [a, d, b, c]
    rw [P.modeDiscriminant_eq u₀ v₀ k2, modeJacobian_zero_zero, modeJacobian_one_one,
      modeJacobian_zero_one, modeJacobian_one_zero]
    ring
  have hden_eq :
      (P.reactJacobian u₀ v₀ 0 0 - P.reactJacobian u₀ v₀ 1 1 + k2 * (P.Dv - P.Du)) ^ 2 +
        (P.reactJacobian u₀ v₀ 1 0 + P.reactJacobian u₀ v₀ 0 1 +
          k2 * (P.beta * P.ell u₀)) ^ 2 = (a - d) ^ 2 + (c + b) ^ 2 := by
    dsimp only [a, d, b, c]
    rw [modeJacobian_zero_zero, modeJacobian_one_one, modeJacobian_zero_one, modeJacobian_one_zero]
    ring
  rw [nonNormalityFormula_def, abs_of_nonneg hdisc, hden_eq]
  rw [hden_eq] at hden
  rw [Real.sqrt_eq_one, div_eq_one_iff_eq hden.ne', hdisc_eq]
  constructor
  · intro h
    have hsq : (b - c) ^ 2 = 0 := by linear_combination -h
    linarith [sq_eq_zero_iff.mp hsq]
  · intro h
    rw [h]
    ring

/-- Unit eigenvector orthogonality characterizes normality:
whenever `g_u ≠ 0`, `δ(k²) = 1 ↔ IsStarNormal (J_k)`. -/
theorem eigvecOrthogonality_eq_one_iff_isStarNormal {P : ChemotaxisPDE} {u₀ v₀ k2 : ℝ}
    (hgu : P.reactJacobian u₀ v₀ 1 0 ≠ 0) :
    P.eigvecOrthogonality u₀ v₀ k2 = 1 ↔ IsStarNormal (P.modeJacobian u₀ v₀ k2) := by
  rw [isStarNormal_modeJacobian_iff]
  set a := P.modeJacobian u₀ v₀ k2 0 0
  set d := P.modeJacobian u₀ v₀ k2 1 1
  set b := P.modeJacobian u₀ v₀ k2 0 1
  set c := P.modeJacobian u₀ v₀ k2 1 0
  have hc_eq : c = P.reactJacobian u₀ v₀ 1 0 := P.modeJacobian_one_zero u₀ v₀ k2
  have hc_ne : c ≠ 0 := by rwa [hc_eq]
  have hdisc_eq : P.modeDiscriminant u₀ v₀ k2 = (a - d) ^ 2 + 4 * c * b := by
    dsimp only [a, d, b, c]
    rw [P.modeDiscriminant_eq u₀ v₀ k2, modeJacobian_zero_zero, modeJacobian_one_one,
      modeJacobian_zero_one, modeJacobian_one_zero]
    ring
  by_cases hdisc : 0 ≤ P.modeDiscriminant u₀ v₀ k2
  · have hnot_rot : ¬ (a = d ∧ b = -c) := by
      rintro ⟨h1, h2⟩
      rw [h1, h2] at hdisc_eq
      have : P.modeDiscriminant u₀ v₀ k2 = -4 * c ^ 2 := by linear_combination hdisc_eq
      nlinarith [sq_pos_of_ne_zero hc_ne]
    have hden_pos : 0 < (a - d) ^ 2 + (c + b) ^ 2 := by
      refine lt_of_le_of_ne (by positivity) ?_
      intro heq
      have h1 : (a - d) ^ 2 = 0 := by nlinarith [sq_nonneg (c + b)]
      have h2 : (c + b) ^ 2 = 0 := by nlinarith [sq_nonneg (a - d)]
      exact hnot_rot ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp h1), by
        linarith [sq_eq_zero_iff.mp h2]⟩
    have hden_eq : (P.reactJacobian u₀ v₀ 0 0 - P.reactJacobian u₀ v₀ 1 1 +
        k2 * (P.Dv - P.Du)) ^ 2 +
        (P.reactJacobian u₀ v₀ 1 0 + P.reactJacobian u₀ v₀ 0 1 +
          k2 * (P.beta * P.ell u₀)) ^ 2 = (a - d) ^ 2 + (c + b) ^ 2 := by
      dsimp only [a, d, b, c]
      rw [modeJacobian_zero_zero, modeJacobian_one_one, modeJacobian_zero_one,
        modeJacobian_one_zero]
      ring
    have hden_pos' : 0 < (P.reactJacobian u₀ v₀ 0 0 - P.reactJacobian u₀ v₀ 1 1 +
        k2 * (P.Dv - P.Du)) ^ 2 +
        (P.reactJacobian u₀ v₀ 1 0 + P.reactJacobian u₀ v₀ 0 1 +
          k2 * (P.beta * P.ell u₀)) ^ 2 := by
      rw [hden_eq]; exact hden_pos
    rw [eigvecOrthogonality_eq_nonNormalityFormula_of_disc_nonneg hdisc hgu,
      nonNormalityFormula_eq_one_iff_symmetric hdisc hden_pos']
    exact ⟨Or.inl, fun h ↦ h.resolve_right hnot_rot⟩
  · have hlt : P.modeDiscriminant u₀ v₀ k2 < 0 := lt_of_not_ge hdisc
    have hnot_symm : b ≠ c := by
      intro hbc
      rw [hbc] at hdisc_eq
      linarith [sq_nonneg (a - d), sq_nonneg c]
    have hcb_neg : c * b < 0 := by linarith [sq_nonneg (a - d)]
    have hcb_ne : |c - b| ≠ 0 := by
      intro h0
      have hbc : b = c := by linarith [abs_eq_zero.mp h0]
      exact hnot_symm hbc
    have hbe : b = P.reactJacobian u₀ v₀ 0 1 + k2 * (P.beta * P.ell u₀) :=
      P.modeJacobian_zero_one u₀ v₀ k2
    rw [eigvecOrthogonality_complex_eq hlt, ← hc_eq, ← hbe, div_eq_one_iff_eq hcb_ne]
    constructor
    · intro h
      have hsq : Real.sqrt (-P.modeDiscriminant u₀ v₀ k2) ^ 2 = |c - b| ^ 2 := by rw [h]
      rw [Real.sq_sqrt (by linarith), sq_abs, hdisc_eq] at hsq
      have hsum : (a - d) ^ 2 + (c + b) ^ 2 = 0 := by linear_combination -hsq
      have h1 : (a - d) ^ 2 = 0 := by nlinarith [sq_nonneg (c + b)]
      have h2 : (c + b) ^ 2 = 0 := by nlinarith [sq_nonneg (a - d)]
      exact Or.inr ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp h1), by linarith [sq_eq_zero_iff.mp h2]⟩
    · intro h
      rcases h with hbc | ⟨h1, h2⟩
      · exact absurd hbc hnot_symm
      · rw [h1, h2] at hdisc_eq
        have hval : -P.modeDiscriminant u₀ v₀ k2 = (c - b) ^ 2 := by
          rw [hdisc_eq, h2]; ring
        rw [hval, Real.sqrt_sq_eq_abs]

/-! ### 3. Monotonicity and High-Wavenumber Decay under Equal Diffusion -/

/-- Under equal diffusion (`D_u = D_v`) with `g_u > 0` and positive chemotactic drift
`0 < β ℓ(u₀)`, `eigvecOrthogonality` (`δ(k²)`) is strictly decreasing on the half-line
`{k² | g_u ≤ f_v + k² β ℓ(u₀)}`. -/
theorem eigvecOrthogonality_strictAntiOn_of_du_eq_dv {P : ChemotaxisPDE} {u₀ v₀ : ℝ}
    (hdiff_eq : P.Du = P.Dv) (hgu : 0 < P.reactJacobian u₀ v₀ 1 0)
    (hchemo : 0 < P.beta * P.ell u₀) :
    StrictAntiOn (fun k2 ↦ P.eigvecOrthogonality u₀ v₀ k2)
      {k2 : ℝ | P.reactJacobian u₀ v₀ 1 0 ≤
        P.reactJacobian u₀ v₀ 0 1 + k2 * (P.beta * P.ell u₀)} := by
  intro k1 hk1 k2 hk2 hlt
  dsimp only
  set c := P.reactJacobian u₀ v₀ 1 0
  set u := P.reactJacobian u₀ v₀ 0 0 - P.reactJacobian u₀ v₀ 1 1
  set x1 := P.reactJacobian u₀ v₀ 0 1 + k1 * (P.beta * P.ell u₀)
  set x2 := P.reactJacobian u₀ v₀ 0 1 + k2 * (P.beta * P.ell u₀)
  have hx1 : c ≤ x1 := hk1
  have hx12 : x1 < x2 := by dsimp only [x1, x2]; linarith [mul_lt_mul_of_pos_right hlt hchemo]
  have hx2 : c ≤ x2 := hx1.trans hx12.le
  have hdisc1 : 0 ≤ P.modeDiscriminant u₀ v₀ k1 := by
    rw [modeDiscriminant_eq, hdiff_eq, sub_self, mul_zero, add_zero]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (hgu.le.trans hx1))
  have hdisc2 : 0 ≤ P.modeDiscriminant u₀ v₀ k2 := by
    rw [modeDiscriminant_eq, hdiff_eq, sub_self, mul_zero, add_zero]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (hgu.le.trans hx2))
  rw [eigvecOrthogonality_eq_nonNormalityFormula_of_disc_nonneg hdisc1 hgu.ne',
    eigvecOrthogonality_eq_nonNormalityFormula_of_disc_nonneg hdisc2 hgu.ne',
    nonNormalityFormula_def, nonNormalityFormula_def, abs_of_nonneg hdisc1, abs_of_nonneg hdisc2]
  have hm1 : P.modeDiscriminant u₀ v₀ k1 = u ^ 2 + 4 * c * x1 := by
    rw [modeDiscriminant_eq, hdiff_eq, sub_self, mul_zero, add_zero]
  have hm2 : P.modeDiscriminant u₀ v₀ k2 = u ^ 2 + 4 * c * x2 := by
    rw [modeDiscriminant_eq, hdiff_eq, sub_self, mul_zero, add_zero]
  have hden1_eq : (P.reactJacobian u₀ v₀ 0 0 - P.reactJacobian u₀ v₀ 1 1 +
      k1 * (P.Dv - P.Du)) ^ 2 +
      (P.reactJacobian u₀ v₀ 1 0 + P.reactJacobian u₀ v₀ 0 1 +
        k1 * (P.beta * P.ell u₀)) ^ 2 = u ^ 2 + (c + x1) ^ 2 := by
    rw [hdiff_eq]; simp only [u, c, x1]; ring
  have hden2_eq : (P.reactJacobian u₀ v₀ 0 0 - P.reactJacobian u₀ v₀ 1 1 +
      k2 * (P.Dv - P.Du)) ^ 2 +
      (P.reactJacobian u₀ v₀ 1 0 + P.reactJacobian u₀ v₀ 0 1 +
        k2 * (P.beta * P.ell u₀)) ^ 2 = u ^ 2 + (c + x2) ^ 2 := by
    rw [hdiff_eq]; simp only [u, c, x2]; ring
  rw [hm1, hm2, hden1_eq, hden2_eq]
  refine Real.sqrt_lt_sqrt (div_nonneg (by nlinarith [hgu, hx2]) (by positivity)) ?_
  have hd1 : 0 < u ^ 2 + (c + x1) ^ 2 := by
    nlinarith [hgu, hx1, sq_pos_of_pos (by linarith : 0 < c + x1)]
  have hd2 : 0 < u ^ 2 + (c + x2) ^ 2 := by
    nlinarith [hgu, hx2, sq_pos_of_pos (by linarith : 0 < c + x2)]
  rw [div_lt_div_iff₀ hd2 hd1]
  have hdiff_id : (u ^ 2 + 4 * c * x1) * (u ^ 2 + (c + x2) ^ 2) -
      (u ^ 2 + 4 * c * x2) * (u ^ 2 + (c + x1) ^ 2) =
      (x2 - x1) * (u ^ 2 * (x1 + x2 - 2 * c) + 4 * c * (x1 * x2 - c ^ 2)) := by ring
  have hx1x2 : 0 < x1 * x2 - c ^ 2 := by nlinarith [hgu, hx1, hx12]
  have hlin : 0 ≤ u ^ 2 * (x1 + x2 - 2 * c) := mul_nonneg (sq_nonneg _) (by linarith)
  have hprod : 0 < (x2 - x1) * (u ^ 2 * (x1 + x2 - 2 * c) + 4 * c * (x1 * x2 - c ^ 2)) :=
    mul_pos (sub_pos.mpr hx12) (by nlinarith)
  linarith

/-- Under equal diffusion (`D_u = D_v`) and nonzero chemotaxis (`β ℓ(u₀) ≠ 0`),
`nonNormalityFormula k² → 0` as `k² → ∞` (`δ(k²) → 0`). -/
theorem tendsto_nonNormalityFormula_atTop_of_du_eq_dv {P : ChemotaxisPDE} {u₀ v₀ : ℝ}
    (hdiff_eq : P.Du = P.Dv) (hchemo : P.beta * P.ell u₀ ≠ 0) :
    Tendsto (fun k2 : ℝ ↦ P.nonNormalityFormula u₀ v₀ k2) atTop (𝓝 0) := by
  set u := P.reactJacobian u₀ v₀ 0 0 - P.reactJacobian u₀ v₀ 1 1
  set c := P.reactJacobian u₀ v₀ 1 0
  set fv := P.reactJacobian u₀ v₀ 0 1
  set βl := P.beta * P.ell u₀
  have hnum_lim : Tendsto (fun k2 : ℝ ↦ |u ^ 2 + 4 * c * fv + 4 * c * βl * k2| / k2 ^ 2)
      atTop (𝓝 0) := by
    have hsplit : (fun k2 : ℝ ↦ |u ^ 2 + 4 * c * fv + 4 * c * βl * k2| / k2 ^ 2) =ᶠ[atTop]
        fun k2 : ℝ ↦ |(u ^ 2 + 4 * c * fv) / k2 ^ 2 + 4 * c * βl / k2| := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with k2 hk2
      rw [show |u ^ 2 + 4 * c * fv + 4 * c * βl * k2| / k2 ^ 2 =
        |u ^ 2 + 4 * c * fv + 4 * c * βl * k2| / |k2 ^ 2| by
          rw [abs_of_pos (sq_pos_of_pos hk2)], ← abs_div]
      congr 1
      field_simp [hk2.ne']
    refine Tendsto.congr' hsplit.symm ?_
    have h1 : Tendsto (fun k2 : ℝ ↦ (u ^ 2 + 4 * c * fv) / k2 ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
    have h2 : Tendsto (fun k2 : ℝ ↦ 4 * c * βl / k2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using (h1.add h2).abs
  have hden_lim : Tendsto (fun k2 : ℝ ↦
      (u ^ 2 + (c + fv) ^ 2) / k2 ^ 2 + 2 * (c + fv) * βl / k2 + βl ^ 2)
      atTop (𝓝 (βl ^ 2)) := by
    have h1 : Tendsto (fun k2 : ℝ ↦ (u ^ 2 + (c + fv) ^ 2) / k2 ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
    have h2 : Tendsto (fun k2 : ℝ ↦ 2 * (c + fv) * βl / k2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using ((h1.add h2).add tendsto_const_nhds)
  have hratio := hnum_lim.div hden_lim (pow_ne_zero 2 hchemo)
  rw [zero_div] at hratio
  have hsqrt : Tendsto (fun k2 : ℝ ↦ Real.sqrt
      ((|u ^ 2 + 4 * c * fv + 4 * c * βl * k2| / k2 ^ 2) /
        ((u ^ 2 + (c + fv) ^ 2) / k2 ^ 2 + 2 * (c + fv) * βl / k2 + βl ^ 2)))
      atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hratio
  refine hsqrt.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with k2 hk2
  rw [nonNormalityFormula_def, modeDiscriminant_eq, hdiff_eq, sub_self, mul_zero, add_zero]
  congr 1
  have hnum : |u ^ 2 + 4 * c * (fv + k2 * βl)| = |u ^ 2 + 4 * c * fv + 4 * c * βl * k2| := by
    congr 1; ring
  have hden : u ^ 2 + (c + fv + k2 * βl) ^ 2 =
      ((u ^ 2 + (c + fv) ^ 2) / k2 ^ 2 + 2 * (c + fv) * βl / k2 + βl ^ 2) * k2 ^ 2 := by
    field_simp [hk2.ne']; ring
  change |u ^ 2 + 4 * c * fv + 4 * c * βl * k2| / k2 ^ 2 / _ = _
  rw [hnum]
  change _ = |u ^ 2 + 4 * c * fv + 4 * c * βl * k2| / (u ^ 2 + (c + fv + k2 * βl) ^ 2)
  rw [hden]
  field_simp [hk2.ne']

end ChemotaxisPDE

end NonNormalityMeasure

end Papers.arxiv_2501_08757

end
