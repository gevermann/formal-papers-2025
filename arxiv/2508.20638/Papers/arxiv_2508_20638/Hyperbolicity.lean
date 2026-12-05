module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ernesto Pimentel-García, Lucas O. Müller, Carlos Parés, "High-order fully well-balanced numerical
methods for one-dimensional blood flow with discontinuous properties, friction and gravity",
arXiv:2508.20638 (v1), https://arxiv.org/abs/2508.20638. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2508_20638.Model
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Eigenstructure, Genuine Nonlinearity, and Flow Regimes for 1D Blood Flow

Formalization of the characteristic wave speed, eigenvalues, characteristic polynomial, right
eigenvectors, linear independence of the contact-discontinuity eigenspace, genuine nonlinearity of
the genuinely nonlinear characteristic fields, and subcritical/supercritical/critical flow regimes
from Section 2 (`\label{section--2}`, `\label{eq:eigenvalues}`) of Ernesto Pimentel-García,
Lucas O. Müller, and Carlos Parés, *High-order fully well-balanced numerical methods for
one-dimensional blood flow with discontinuous properties, friction and gravity*
(`arXiv:2508.20638v1`), in Lean with standard axioms.

## Main declarations

- **Wave speed & eigenvalues**: `waveSpeed`, `waveSpeed_def`, `waveSpeed_pos`, `waveSpeed_sq`,
  `eigLambda1`, `eigLambda1_def`, `eigLambda5`, `eigLambda5_def`, `det_fluxJacobianU`,
  `quasilinearMatrix_charpoly`.
- **Right eigenvectors**: `eigVec1`, `eigVec1_def`, `eigVec5`, `eigVec5_def`, `eigVecZero`,
  `eigVecZero_def`, `eigVec1_ne_zero`, `eigVec5_ne_zero`, `eigVecZero_ne_zero`,
  `quasilinearMatrix_mulVec_eigVec1`, `quasilinearMatrix_mulVec_eigVec5`,
  `quasilinearMatrix_mulVec_eigVecZero`, `linearIndependent_eigVecZero`.
- **Genuine nonlinearity**: `genuineNonlinearity_eigLambda1`, `genuineNonlinearity_eigLambda5`.
- **Flow regimes**: `IsSubcritical`, `isSubcritical_iff`, `IsSupercritical`,
  `isSupercritical_iff`, `IsCritical`, `isCritical_iff`, `IsSameRegime`, `isSameRegime_iff`,
  `flowRegime_trichotomy`, `IsSubcritical.not_isSupercritical`,
  `IsSubcritical.not_isCritical`, `IsSupercritical.not_isCritical`,
  `det_fluxJacobianU_ne_zero_iff_not_isCritical`.

## Source correspondence

- `arXiv:2508.20638v1`, Section 2 (`\label{section--2}`): `\label{eq:eigenvalues}` and
  subsequent eigenstructure and flow-regime analysis.
-/

public section

namespace Papers.arxiv_2508_20638

open Real Polynomial Matrix

/-! ### Eigenvalues, Eigenvectors, and Flow Regimes -/

/-- Characteristic wave celerity `c = sqrt((K / ρ) * (A / A₀) * φ'(A / A₀))`. -/
noncomputable def waveSpeed (m n ρ : ℝ) (W : Fin 5 → ℝ) : ℝ :=
  Real.sqrt (W 2 / ρ * (W 0 / W 3) * tubeLawDeriv m n (W 0 / W 3))
theorem waveSpeed_def (m n ρ : ℝ) (W : Fin 5 → ℝ) :
    waveSpeed m n ρ W = Real.sqrt (W 2 / ρ * (W 0 / W 3) * tubeLawDeriv m n (W 0 / W 3)) := by
  unfold waveSpeed; rfl

private lemma waveSpeed_radicand_pos {m n ρ : ℝ} {W : Fin 5 → ℝ}
    (hm : 0 < m) (hn : n ≤ 0) (hρ : 0 < ρ) (hphys : IsPhysicalState W) :
    0 < W 2 / ρ * (W 0 / W 3) * tubeLawDeriv m n (W 0 / W 3) :=
  mul_pos (mul_pos (div_pos hphys.2.1 hρ) (div_pos hphys.1 hphys.2.2))
    (tubeLawDeriv_pos hm hn (div_pos hphys.1 hphys.2.2))

/-- Positivity of the characteristic wave celerity `c > 0`. -/
theorem waveSpeed_pos {m n ρ : ℝ} {W : Fin 5 → ℝ}
    (hm : 0 < m) (hn : n ≤ 0) (hρ : 0 < ρ) (hphys : IsPhysicalState W) :
    0 < waveSpeed m n ρ W := Real.sqrt_pos.mpr (waveSpeed_radicand_pos hm hn hρ hphys)

/-- Square of the characteristic wave celerity: `c ^ 2 = (K / ρ) * (A / A₀) * φ'(A / A₀)`. -/
theorem waveSpeed_sq {m n ρ : ℝ} {W : Fin 5 → ℝ}
    (hm : 0 < m) (hn : n ≤ 0) (hρ : 0 < ρ) (hphys : IsPhysicalState W) :
    waveSpeed m n ρ W ^ 2 = W 2 / ρ * (W 0 / W 3) * tubeLawDeriv m n (W 0 / W 3) :=
  Real.sq_sqrt (waveSpeed_radicand_pos hm hn hρ hphys).le

/-- First eigenvalue `λ₁ = u - c` of `quasilinearMatrix`. -/
noncomputable def eigLambda1 (m n ρ : ℝ) (W : Fin 5 → ℝ) : ℝ := W 1 / W 0 - waveSpeed m n ρ W
theorem eigLambda1_def (m n ρ : ℝ) (W : Fin 5 → ℝ) :
    eigLambda1 m n ρ W = W 1 / W 0 - waveSpeed m n ρ W := by rw [eigLambda1]

/-- Fifth eigenvalue `λ₅ = u + c` of `quasilinearMatrix`. -/
noncomputable def eigLambda5 (m n ρ : ℝ) (W : Fin 5 → ℝ) : ℝ := W 1 / W 0 + waveSpeed m n ρ W
theorem eigLambda5_def (m n ρ : ℝ) (W : Fin 5 → ℝ) :
    eigLambda5 m n ρ W = W 1 / W 0 + waveSpeed m n ρ W := by rw [eigLambda5]

/-- Determinant of `fluxJacobianU`: `det(JF_U(W)) = u ^ 2 - c ^ 2`. -/
theorem det_fluxJacobianU {m n ρ : ℝ} {W : Fin 5 → ℝ}
    (hm : 0 < m) (hn : n ≤ 0) (hρ : 0 < ρ) (hphys : IsPhysicalState W) :
    (fluxJacobianU m n ρ W).det = (W 1 / W 0) ^ 2 - waveSpeed m n ρ W ^ 2 := by
  rw [Matrix.det_fin_two, fluxJacobianU_zero_zero, fluxJacobianU_one_one,
    fluxJacobianU_zero_one, fluxJacobianU_one_zero, waveSpeed_sq hm hn hρ hphys]
  ring

/-- Characteristic polynomial of `A(W)`: `χ_A(X) = X ^ 3 * (X - λ₁) * (X - λ₅)`. -/
theorem quasilinearMatrix_charpoly {m n ρ : ℝ} {W : Fin 5 → ℝ}
    (hm : 0 < m) (hn : n ≤ 0) (hρ : 0 < ρ) (hphys : IsPhysicalState W) :
    (quasilinearMatrix m n ρ W).charpoly =
      Polynomial.X ^ 3 * (Polynomial.X - Polynomial.C (eigLambda1 m n ρ W)) *
        (Polynomial.X - Polynomial.C (eigLambda5 m n ρ W)) := by
  let B : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of fun i j ↦ match i.1, j.1 with
    | 1, 0 => W 0 / ρ * tubeLaw m n (W 0 / W 3)
    | 1, 1 => -(W 0 / W 3) ^ 2 * (W 2 / ρ) * tubeLawDeriv m n (W 0 / W 3)
    | 1, 2 => W 0 / ρ
    | _, _ => 0
  let e : Fin 2 ⊕ Fin 3 ≃ Fin 5 := finSumFinEquiv (m := 2) (n := 3)
  have hre : Matrix.reindex e.symm e.symm (quasilinearMatrix m n ρ W) =
      Matrix.fromBlocks (fluxJacobianU m n ρ W) B 0 0 := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [B, e, finSumFinEquiv]
  have hchar : (quasilinearMatrix m n ρ W).charpoly =
      (fluxJacobianU m n ρ W).charpoly * Polynomial.X ^ 3 := by
    rw [← Matrix.charpoly_reindex e.symm (quasilinearMatrix m n ρ W), hre,
      Matrix.charpoly_fromBlocks_zero₂₁, Matrix.charpoly_zero, Fintype.card_fin]
  have htr : (fluxJacobianU m n ρ W).trace = 2 * (W 1 / W 0) := by simp [Matrix.trace_fin_two]
  rw [hchar, Matrix.charpoly_fin_two, htr, det_fluxJacobianU hm hn hρ hphys, eigLambda1, eigLambda5]
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat]; ring

/-- Right eigenvector `r₁ = ![1, λ₁, 0, 0, 0]` associated with `λ₁ = u - c`. -/
noncomputable def eigVec1 (m n ρ : ℝ) (W : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![1, eigLambda1 m n ρ W, 0, 0, 0]

theorem eigVec1_def (m n ρ : ℝ) (W : Fin 5 → ℝ) :
    eigVec1 m n ρ W = ![1, eigLambda1 m n ρ W, 0, 0, 0] := by rw [eigVec1]

/-- Right eigenvector `r₅ = ![1, λ₅, 0, 0, 0]` associated with `λ₅ = u + c`. -/
noncomputable def eigVec5 (m n ρ : ℝ) (W : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![1, eigLambda5 m n ρ W, 0, 0, 0]

theorem eigVec5_def (m n ρ : ℝ) (W : Fin 5 → ℝ) :
    eigVec5 m n ρ W = ![1, eigLambda5 m n ρ W, 0, 0, 0] := by rw [eigVec5]

/-- Three right eigenvectors for the triple eigenvalue `0` of `quasilinearMatrix`. -/
noncomputable def eigVecZero (m n ρ : ℝ) (W : Fin 5 → ℝ) (k : Fin 3) : Fin 5 → ℝ :=
  match k with
  | 0 => ![W 0 / ρ, 0, 0, 0, -(quasilinearMatrix m n ρ W 1 0)]
  | 1 => ![0, 0, W 0 / ρ, 0, -(quasilinearMatrix m n ρ W 1 2)]
  | 2 => ![0, 0, 0, W 0 / ρ, -(quasilinearMatrix m n ρ W 1 3)]

theorem eigVecZero_def (m n ρ : ℝ) (W : Fin 5 → ℝ) (k : Fin 3) :
    eigVecZero m n ρ W k = match k with
      | 0 => ![W 0 / ρ, 0, 0, 0, -(quasilinearMatrix m n ρ W 1 0)]
      | 1 => ![0, 0, W 0 / ρ, 0, -(quasilinearMatrix m n ρ W 1 2)]
      | 2 => ![0, 0, 0, W 0 / ρ, -(quasilinearMatrix m n ρ W 1 3)] := by
  unfold eigVecZero; rfl

/-- `eigVec1` is nonzero. -/
theorem eigVec1_ne_zero (m n ρ : ℝ) (W : Fin 5 → ℝ) : eigVec1 m n ρ W ≠ 0 := by
  intro h; have h0 := congrFun h 0; norm_num [eigVec1] at h0

/-- `eigVec5` is nonzero. -/
theorem eigVec5_ne_zero (m n ρ : ℝ) (W : Fin 5 → ℝ) : eigVec5 m n ρ W ≠ 0 := by
  intro h; have h0 := congrFun h 0; norm_num [eigVec5] at h0

/-- Each `eigVecZero m n ρ W k` is nonzero when `ρ > 0` and `W` is physical. -/
theorem eigVecZero_ne_zero {m n ρ : ℝ} {W : Fin 5 → ℝ}
    (hρ : 0 < ρ) (hphys : IsPhysicalState W) (k : Fin 3) : eigVecZero m n ρ W k ≠ 0 := by
  have hpos : 0 < W 0 / ρ := div_pos hphys.1 hρ
  fin_cases k
  · intro h; exact hpos.ne' (congrFun h 0)
  · intro h; exact hpos.ne' (congrFun h 2)
  · intro h; exact hpos.ne' (congrFun h 3)

private lemma forall_fin_five {P : Fin 5 → Prop} :
    (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3, h 4⟩, fun ⟨h0, h1, h2, h3, h4⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma quasilinearMatrix_mulVec_two (m n ρ : ℝ) (W : Fin 5 → ℝ) (v₀ v₁ : ℝ) :
    quasilinearMatrix m n ρ W *ᵥ ![v₀, v₁, 0, 0, 0] =
      ![v₁, (-(W 1 / W 0) ^ 2 + W 2 / ρ * (W 0 / W 3) * tubeLawDeriv m n (W 0 / W 3)) * v₀ +
        2 * (W 1 / W 0) * v₁, 0, 0, 0] := by
  rw [funext_iff, forall_fin_five]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five]

/-- `eigVec1` is a right eigenvector of `quasilinearMatrix` with eigenvalue `eigLambda1`. -/
theorem quasilinearMatrix_mulVec_eigVec1 {m n ρ : ℝ} {W : Fin 5 → ℝ}
    (hm : 0 < m) (hn : n ≤ 0) (hρ : 0 < ρ) (hphys : IsPhysicalState W) :
    quasilinearMatrix m n ρ W *ᵥ eigVec1 m n ρ W = eigLambda1 m n ρ W • eigVec1 m n ρ W := by
  have hsq := waveSpeed_sq hm hn hρ hphys
  rw [eigVec1, quasilinearMatrix_mulVec_two, funext_iff, forall_fin_five]
  refine ⟨by simp, ?_, by simp, by simp, by simp⟩
  simp only [Pi.smul_apply, smul_eq_mul, eigLambda1, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← hsq]; ring

/-- `eigVec5` is a right eigenvector of `quasilinearMatrix` with eigenvalue `eigLambda5`. -/
theorem quasilinearMatrix_mulVec_eigVec5 {m n ρ : ℝ} {W : Fin 5 → ℝ}
    (hm : 0 < m) (hn : n ≤ 0) (hρ : 0 < ρ) (hphys : IsPhysicalState W) :
    quasilinearMatrix m n ρ W *ᵥ eigVec5 m n ρ W = eigLambda5 m n ρ W • eigVec5 m n ρ W := by
  have hsq := waveSpeed_sq hm hn hρ hphys
  rw [eigVec5, quasilinearMatrix_mulVec_two, funext_iff, forall_fin_five]
  refine ⟨by simp, ?_, by simp, by simp, by simp⟩
  simp only [Pi.smul_apply, smul_eq_mul, eigLambda5, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← hsq]; ring

/-- Each `eigVecZero m n ρ W k` belongs to the kernel of `quasilinearMatrix m n ρ W`. -/
theorem quasilinearMatrix_mulVec_eigVecZero (m n ρ : ℝ) (W : Fin 5 → ℝ) (k : Fin 3) :
    quasilinearMatrix m n ρ W *ᵥ eigVecZero m n ρ W k = 0 := by
  ext i; fin_cases k <;> fin_cases i <;>
    simp [eigVecZero, Matrix.mulVec, dotProduct, Fin.sum_univ_five] <;> ring

/-- The three kernel eigenvectors `eigVecZero` are linearly independent for `ρ > 0` and physical
`W`. -/
theorem linearIndependent_eigVecZero {m n ρ : ℝ} {W : Fin 5 → ℝ}
    (hρ : 0 < ρ) (hphys : IsPhysicalState W) : LinearIndependent ℝ (eigVecZero m n ρ W) := by
  have hne : W 0 / ρ ≠ 0 := (div_pos hphys.1 hρ).ne'
  rw [Fintype.linearIndependent_iff]; intro g hg k
  have hk := fun j : Fin 5 ↦ congrFun hg j
  fin_cases k
  · simpa [eigVecZero, Fin.sum_univ_three, hne] using hk 0
  · simpa [eigVecZero, Fin.sum_univ_three, hne] using hk 2
  · simpa [eigVecZero, Fin.sum_univ_three, hne] using hk 3

private def dirVec (v₁ : ℝ) : Fin 5 → ℝ := ![1, v₁, 0, 0, 0]

private lemma hasDerivAt_velocity_dir (W : Fin 5 → ℝ) (v₁ : ℝ) (hA : W 0 ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ (W + s • dirVec v₁) 1 / (W + s • dirVec v₁) 0)
      ((v₁ * W 0 - W 1) / W 0 ^ 2) 0 := by
  have h0 : HasDerivAt (fun s : ℝ ↦ (W + s • dirVec v₁) 0) 1 0 := by
    simpa [dirVec] using (hasDerivAt_id (0 : ℝ)).const_add (W 0)
  have h1 : HasDerivAt (fun s : ℝ ↦ (W + s • dirVec v₁) 1) v₁ 0 := by
    simpa [dirVec] using ((hasDerivAt_id (0 : ℝ)).mul_const v₁).const_add (W 1)
  convert h1.fun_div h0 (by simpa [dirVec] using hA) using 1
  simp [dirVec]

private lemma hasDerivAt_waveSpeed_dir {m n ρ : ℝ} {W : Fin 5 → ℝ}
    (hm : 0 < m) (hn : n ≤ 0) (hρ : 0 < ρ) (hphys : IsPhysicalState W) (v₁ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ waveSpeed m n ρ (W + s • dirVec v₁))
      ((waveSpeed m n ρ W / (2 * W 0)) *
        ((tubeLawDeriv m n (W 0 / W 3) +
            (W 0 / W 3) * tubeLawSecondDeriv m n (W 0 / W 3)) /
          tubeLawDeriv m n (W 0 / W 3))) 0 := by
  have ha_pos : 0 < W 0 / W 3 := div_pos hphys.1 hphys.2.2
  have ha_pos0 : 0 < (W 0 + 0) / W 3 := by simpa using ha_pos
  have hφ'_ne : tubeLawDeriv m n (W 0 / W 3) ≠ 0 := (tubeLawDeriv_pos hm hn ha_pos).ne'
  have hc_pos : 0 < waveSpeed m n ρ W := waveSpeed_pos hm hn hρ hphys
  have hrad_pos := waveSpeed_radicand_pos hm hn hρ hphys
  have ha : HasDerivAt (fun s : ℝ ↦ (W 0 + s) / W 3) (1 / W 3) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add (W 0)).div_const (W 3)
  have hφ' : HasDerivAt (fun s : ℝ ↦ tubeLawDeriv m n ((W 0 + s) / W 3))
      (tubeLawSecondDeriv m n (W 0 / W 3) * (1 / W 3)) 0 := by
    simpa [Function.comp_def] using (hasDerivAt_tubeLawDeriv ha_pos0).comp 0 ha
  have hrad : HasDerivAt
      (fun s : ℝ ↦ W 2 / ρ * ((W 0 + s) / W 3) * tubeLawDeriv m n ((W 0 + s) / W 3))
      ((W 2 / ρ * (1 / W 3)) * tubeLawDeriv m n (W 0 / W 3) +
        W 2 / ρ * (W 0 / W 3) * (tubeLawSecondDeriv m n (W 0 / W 3) * (1 / W 3))) 0 := by
    simpa using (ha.const_mul (W 2 / ρ)).fun_mul hφ'
  have hsqrt : HasDerivAt
      (fun s : ℝ ↦ waveSpeed m n ρ (W + s • dirVec v₁))
      (((W 2 / ρ * (1 / W 3)) * tubeLawDeriv m n (W 0 / W 3) +
          W 2 / ρ * (W 0 / W 3) * (tubeLawSecondDeriv m n (W 0 / W 3) * (1 / W 3))) /
        (2 * Real.sqrt (W 2 / ρ * ((W 0 + 0) / W 3) * tubeLawDeriv m n ((W 0 + 0) / W 3)))) 0 := by
    simpa [waveSpeed, dirVec] using hrad.sqrt (by simpa using hrad_pos.ne')
  convert hsqrt using 1
  have hrad_eq : Real.sqrt (W 2 / ρ * ((W 0 + 0) / W 3) * tubeLawDeriv m n ((W 0 + 0) / W 3)) =
      waveSpeed m n ρ W := by simp [waveSpeed]
  have hsq := waveSpeed_sq hm hn hρ hphys
  rw [hrad_eq]
  have hW2 : W 2 = waveSpeed m n ρ W ^ 2 * ρ * W 3 / (W 0 * tubeLawDeriv m n (W 0 / W 3)) := by
    rw [hsq]; field_simp [hρ.ne', hphys.1.ne', hphys.2.2.ne', hφ'_ne]
  rw [hW2]; field_simp [hρ.ne', hphys.1.ne', hphys.2.2.ne', hφ'_ne, hc_pos.ne']

/-- Genuine nonlinearity `∇λ₁(W) · r₁(W) < 0` of the 1-characteristic field for `m > 0`,
`-2 < n ≤ 0`, `ρ > 0`, and physical states `W`. -/
theorem genuineNonlinearity_eigLambda1 {m n ρ : ℝ} {W : Fin 5 → ℝ}
    (hm : 0 < m) (hn_lo : -2 < n) (hn_hi : n ≤ 0) (hρ : 0 < ρ) (hphys : IsPhysicalState W) :
    HasDerivAt (fun s : ℝ ↦ eigLambda1 m n ρ (W + s • eigVec1 m n ρ W))
        (-(waveSpeed m n ρ W / (2 * W 0)) *
          ((3 * tubeLawDeriv m n (W 0 / W 3) +
              (W 0 / W 3) * tubeLawSecondDeriv m n (W 0 / W 3)) /
            tubeLawDeriv m n (W 0 / W 3))) 0 ∧
      -(waveSpeed m n ρ W / (2 * W 0)) *
        ((3 * tubeLawDeriv m n (W 0 / W 3) +
            (W 0 / W 3) * tubeLawSecondDeriv m n (W 0 / W 3)) /
          tubeLawDeriv m n (W 0 / W 3)) < 0 := by
  have ha_pos : 0 < W 0 / W 3 := div_pos hphys.1 hphys.2.2
  have hφ'_pos : 0 < tubeLawDeriv m n (W 0 / W 3) := tubeLawDeriv_pos hm hn_hi ha_pos
  have hnonlin_pos : 0 < 3 * tubeLawDeriv m n (W 0 / W 3) +
      (W 0 / W 3) * tubeLawSecondDeriv m n (W 0 / W 3) :=
    tubeLawNonlinearity_pos hm hn_lo hn_hi ha_pos
  have hc_pos : 0 < waveSpeed m n ρ W := waveSpeed_pos hm hn_hi hρ hphys
  have h2A : 0 < 2 * W 0 := by linarith [hphys.1]
  have hpos : 0 < (waveSpeed m n ρ W / (2 * W 0)) *
      ((3 * tubeLawDeriv m n (W 0 / W 3) +
          (W 0 / W 3) * tubeLawSecondDeriv m n (W 0 / W 3)) /
        tubeLawDeriv m n (W 0 / W 3)) :=
    mul_pos (div_pos hc_pos h2A) (div_pos hnonlin_pos hφ'_pos)
  refine ⟨?_, by linarith⟩
  have hu := hasDerivAt_velocity_dir W (eigLambda1 m n ρ W) hphys.1.ne'
  have hc := hasDerivAt_waveSpeed_dir hm hn_hi hρ hphys (eigLambda1 m n ρ W)
  have hd : (eigLambda1 m n ρ W * W 0 - W 1) / W 0 ^ 2 -
      (waveSpeed m n ρ W / (2 * W 0)) *
        ((tubeLawDeriv m n (W 0 / W 3) +
            (W 0 / W 3) * tubeLawSecondDeriv m n (W 0 / W 3)) /
          tubeLawDeriv m n (W 0 / W 3)) =
      -(waveSpeed m n ρ W / (2 * W 0)) *
        ((3 * tubeLawDeriv m n (W 0 / W 3) +
            (W 0 / W 3) * tubeLawSecondDeriv m n (W 0 / W 3)) /
          tubeLawDeriv m n (W 0 / W 3)) := by
    rw [eigLambda1]; field_simp [hphys.1.ne', hφ'_pos.ne']; ring
  exact hd ▸ hu.fun_sub hc

/-- Genuine nonlinearity `∇λ₅(W) · r₅(W) > 0` of the 5-characteristic field for `m > 0`,
`-2 < n ≤ 0`, `ρ > 0`, and physical states `W`. -/
theorem genuineNonlinearity_eigLambda5 {m n ρ : ℝ} {W : Fin 5 → ℝ}
    (hm : 0 < m) (hn_lo : -2 < n) (hn_hi : n ≤ 0) (hρ : 0 < ρ) (hphys : IsPhysicalState W) :
    HasDerivAt (fun s : ℝ ↦ eigLambda5 m n ρ (W + s • eigVec5 m n ρ W))
        ((waveSpeed m n ρ W / (2 * W 0)) *
          ((3 * tubeLawDeriv m n (W 0 / W 3) +
              (W 0 / W 3) * tubeLawSecondDeriv m n (W 0 / W 3)) /
            tubeLawDeriv m n (W 0 / W 3))) 0 ∧
      0 < (waveSpeed m n ρ W / (2 * W 0)) *
        ((3 * tubeLawDeriv m n (W 0 / W 3) +
            (W 0 / W 3) * tubeLawSecondDeriv m n (W 0 / W 3)) /
          tubeLawDeriv m n (W 0 / W 3)) := by
  have ha_pos : 0 < W 0 / W 3 := div_pos hphys.1 hphys.2.2
  have hφ'_pos : 0 < tubeLawDeriv m n (W 0 / W 3) := tubeLawDeriv_pos hm hn_hi ha_pos
  have hnonlin_pos : 0 < 3 * tubeLawDeriv m n (W 0 / W 3) +
      (W 0 / W 3) * tubeLawSecondDeriv m n (W 0 / W 3) :=
    tubeLawNonlinearity_pos hm hn_lo hn_hi ha_pos
  have hc_pos : 0 < waveSpeed m n ρ W := waveSpeed_pos hm hn_hi hρ hphys
  have h2A : 0 < 2 * W 0 := by linarith [hphys.1]
  refine ⟨?_, mul_pos (div_pos hc_pos h2A) (div_pos hnonlin_pos hφ'_pos)⟩
  have hu := hasDerivAt_velocity_dir W (eigLambda5 m n ρ W) hphys.1.ne'
  have hc := hasDerivAt_waveSpeed_dir hm hn_hi hρ hphys (eigLambda5 m n ρ W)
  have hd : (eigLambda5 m n ρ W * W 0 - W 1) / W 0 ^ 2 +
      (waveSpeed m n ρ W / (2 * W 0)) *
        ((tubeLawDeriv m n (W 0 / W 3) +
            (W 0 / W 3) * tubeLawSecondDeriv m n (W 0 / W 3)) /
          tubeLawDeriv m n (W 0 / W 3)) =
      (waveSpeed m n ρ W / (2 * W 0)) *
        ((3 * tubeLawDeriv m n (W 0 / W 3) +
            (W 0 / W 3) * tubeLawSecondDeriv m n (W 0 / W 3)) /
          tubeLawDeriv m n (W 0 / W 3)) := by
    rw [eigLambda5]; field_simp [hphys.1.ne', hφ'_pos.ne']; ring
  exact hd ▸ hu.fun_add hc

/-- Subcritical (subsonic) flow regime `|u| < c`. -/
noncomputable def IsSubcritical (m n ρ : ℝ) (W : Fin 5 → ℝ) : Prop :=
  |W 1 / W 0| < waveSpeed m n ρ W
@[simp, grind =] theorem isSubcritical_iff (m n ρ : ℝ) (W : Fin 5 → ℝ) :
    IsSubcritical m n ρ W ↔ |W 1 / W 0| < waveSpeed m n ρ W := Iff.rfl

/-- Supercritical (supersonic) flow regime `|u| > c`. -/
noncomputable def IsSupercritical (m n ρ : ℝ) (W : Fin 5 → ℝ) : Prop :=
  waveSpeed m n ρ W < |W 1 / W 0|
@[simp, grind =] theorem isSupercritical_iff (m n ρ : ℝ) (W : Fin 5 → ℝ) :
    IsSupercritical m n ρ W ↔ waveSpeed m n ρ W < |W 1 / W 0| := Iff.rfl

/-- Critical (sonic) flow regime `|u| = c`. -/
noncomputable def IsCritical (m n ρ : ℝ) (W : Fin 5 → ℝ) : Prop :=
  |W 1 / W 0| = waveSpeed m n ρ W
@[simp, grind =] theorem isCritical_iff (m n ρ : ℝ) (W : Fin 5 → ℝ) :
    IsCritical m n ρ W ↔ |W 1 / W 0| = waveSpeed m n ρ W := Iff.rfl

/-- Same-regime predicate across a discontinuity: both states subcritical, supercritical, or
critical. -/
noncomputable def IsSameRegime (m n ρ : ℝ) (Wl Wr : Fin 5 → ℝ) : Prop :=
  (IsSubcritical m n ρ Wl ∧ IsSubcritical m n ρ Wr) ∨
    (IsSupercritical m n ρ Wl ∧ IsSupercritical m n ρ Wr) ∨
    (IsCritical m n ρ Wl ∧ IsCritical m n ρ Wr)
@[simp, grind =] theorem isSameRegime_iff (m n ρ : ℝ) (Wl Wr : Fin 5 → ℝ) :
    IsSameRegime m n ρ Wl Wr ↔
      (IsSubcritical m n ρ Wl ∧ IsSubcritical m n ρ Wr) ∨
        (IsSupercritical m n ρ Wl ∧ IsSupercritical m n ρ Wr) ∨
        (IsCritical m n ρ Wl ∧ IsCritical m n ρ Wr) := Iff.rfl

/-- Flow-regime trichotomy: every state is subcritical, supercritical, or critical. -/
theorem flowRegime_trichotomy (m n ρ : ℝ) (W : Fin 5 → ℝ) :
    IsSubcritical m n ρ W ∨ IsSupercritical m n ρ W ∨ IsCritical m n ρ W := by
  rcases lt_trichotomy |W 1 / W 0| (waveSpeed m n ρ W) with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

/-- A subcritical state is not supercritical. -/
theorem IsSubcritical.not_isSupercritical {m n ρ : ℝ} {W : Fin 5 → ℝ}
    (h : IsSubcritical m n ρ W) : ¬ IsSupercritical m n ρ W := by
  rw [isSubcritical_iff] at h; rw [isSupercritical_iff]; linarith

/-- A subcritical state is not critical. -/
theorem IsSubcritical.not_isCritical {m n ρ : ℝ} {W : Fin 5 → ℝ}
    (h : IsSubcritical m n ρ W) : ¬ IsCritical m n ρ W := by
  rw [isSubcritical_iff] at h; rw [isCritical_iff]; linarith

/-- A supercritical state is not critical. -/
theorem IsSupercritical.not_isCritical {m n ρ : ℝ} {W : Fin 5 → ℝ}
    (h : IsSupercritical m n ρ W) : ¬ IsCritical m n ρ W := by
  rw [isSupercritical_iff] at h; rw [isCritical_iff]; linarith

/-- `det(JF_U(W)) ≠ 0` if and only if the state is not critical (`|u| ≠ c`). -/
theorem det_fluxJacobianU_ne_zero_iff_not_isCritical {m n ρ : ℝ} {W : Fin 5 → ℝ}
    (hm : 0 < m) (hn : n ≤ 0) (hρ : 0 < ρ) (hphys : IsPhysicalState W) :
    (fluxJacobianU m n ρ W).det ≠ 0 ↔ ¬ IsCritical m n ρ W := by
  have hc := waveSpeed_pos hm hn hρ hphys
  rw [det_fluxJacobianU hm hn hρ hphys, isCritical_iff]
  exact not_congr <| by rw [sub_eq_zero, sq_eq_sq_iff_abs_eq_abs, abs_of_pos hc]

end Papers.arxiv_2508_20638
