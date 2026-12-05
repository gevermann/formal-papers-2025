module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi C. Huang, Iskander A. Taimanov, "The
   Ozawa solution to the Davey--Stewartson II equations and surface theory", arXiv:2505.12841
   (v1), https://arxiv.org/abs/2505.12841v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2505_12841.DiracWeierstrass
import all Papers.arxiv_2505_12841.DiracWeierstrass
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Stationary Spinors, Ozawa Matrix Spinors, and Weierstrass Sphere Immersion

This module formalizes the stationary Dirac spinor solution, its pseudo-conformal matrix spinor
family, the explicit Weierstrass surface potential, and the sphere-shrinking geometry of Theorem
`\ref{theo}` in Section 2 of Huang and Taimanov (`arXiv:2505.12841v1`):

* The smooth stationary Dirac and dual Dirac spinor
  `(\psi_1, \psi_2) = (\bar{z}/(1+|z|^2), 1/(1+|z|^2))` for the radial potential
  `U(z) = 1/(1+|z|^2)`.
* The `2 × 2` pseudo-conformally transformed matrix spinors `\widetilde{\Psi}(t, z)` and
  `\widetilde{\Phi}(t, z)` solving the Dirac and dual Dirac equations with the Ozawa potential
  `\widetilde{U}(t, z)` for every `t \neq 0`.
* The explicit Weierstrass surface potential matrices `S_0(z)` and `S(t, z) = t \cdot S_0(z / t)`
  satisfying `\partial S = A(\widetilde{\Phi}, \widetilde{\Psi})` and
  `\bar{\partial} S = B(\widetilde{\Phi}, \widetilde{\Psi})`.
* The induced surface immersion `ozawaSurface t z : EuclideanSpace ℝ (Fin 4)` lying in the
  hyperplane `x^4 = 0` on the sphere `(x^1)^2 + (x^2)^2 + (x^3 + t/2)^2 = (t/2)^2` and shrinking
  to the origin as `t → 0`.

## Main declarations

* `Papers.arxiv_2505_12841.stationaryPsi₁`, `Papers.arxiv_2505_12841.stationaryPsi₂`,
  `Papers.arxiv_2505_12841.stationarySpinor_contDiff`,
  `Papers.arxiv_2505_12841.stationarySpinor_isDiracSol`,
  `Papers.arxiv_2505_12841.stationarySpinor_isDualDiracSol`: smooth stationary Dirac and dual
  Dirac spinor for `U(z) = 1/(1+|z|^2)`.
* `Papers.arxiv_2505_12841.ozawaPsiMat`, `Papers.arxiv_2505_12841.ozawaPhiMat`,
  `Papers.arxiv_2505_12841.ozawaPsiMat_isDiracSol`,
  `Papers.arxiv_2505_12841.ozawaPhiMat_isDualDiracSol`: pseudo-conformal `2 × 2` matrix spinors.
* `Papers.arxiv_2505_12841.stationarySurfaceMat`, `Papers.arxiv_2505_12841.ozawaSurfaceMat`,
  `Papers.arxiv_2505_12841.stationarySurfaceMat_isWeierstrassSurface`,
  `Papers.arxiv_2505_12841.ozawaSurfaceMat_isWeierstrassSurface`: explicit Weierstrass surface
  potentials.
* `Papers.arxiv_2505_12841.ozawaSurface`, `Papers.arxiv_2505_12841.quatMat_ozawaSurface`,
  `Papers.arxiv_2505_12841.ozawa_surface_theorem`: Weierstrass surface immersion in `ℝ³ ⊂ ℝ⁴`,
  sphere geometry, and shrinking singularity at `t = 0`.

## Source correspondence

* Section 2, second observation (`main.tex:446-447`): `stationaryPsi₁`, `stationaryPsi₂`,
  `stationarySpinor_contDiff`, `stationarySpinor_isDiracSol`, `stationarySpinor_isDualDiracSol`.
* Section 2, matrix spinors `\widetilde{\Psi}` and `\widetilde{\Phi}` (`main.tex:451-464`):
  `ozawaPsiMat`, `ozawaPhiMat`, `ozawaPsiMat_eq_pseudoConformal`,
  `ozawaPhiMat_eq_pseudoConformal`, `ozawaPsiMat_isDiracSol`, `ozawaPhiMat_isDualDiracSol`.
* Section 2, Weierstrass integral (`main.tex:479-482`): `stationarySurfaceMat`,
  `ozawaSurfaceMat`, `stationarySurfaceMat_isWeierstrassSurface`,
  `ozawaSurfaceMat_eq_smul_stationary`, `ozawaSurfaceMat_isWeierstrassSurface`.
* Theorem `\ref{theo}` (`main.tex:486-501`): `ozawaSurface`, `quatMat_ozawaSurface`,
  `ozawa_surface_theorem`.

## Formalization Notes

* None in Theorem `\ref{theo}` or the Section 2 stationary/Ozawa spinor and surface formulas.
-/

@[expose] public section

open Complex ComplexConjugate Matrix TauCeti
open scoped ContDiff

namespace Papers.arxiv_2505_12841

/-! ### Stationary Dirac spinor for `U(z) = 1 / (1 + |z|^2)` -/

private lemma one_add_norm_sq_pos (z : ℂ) : 0 < 1 + ‖z‖ ^ 2 := by
  have h : 0 ≤ ‖z‖ ^ 2 := sq_nonneg ‖z‖
  linarith

private lemma one_add_norm_sq_ofReal_ne_zero (z : ℂ) : ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (one_add_norm_sq_pos z).ne'

private lemma one_add_norm_sq_ofReal_eq (z : ℂ) :
    ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) = 1 + z * conj z := by
  have h : ((‖z‖ : ℂ)) ^ 2 = z * conj z := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
  push_cast
  rw [h]

private lemma t_sq_add_norm_sq_pos {t : ℝ} (ht : t ≠ 0) (z : ℂ) : 0 < t ^ 2 + ‖z‖ ^ 2 := by
  have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht
  have hz2 : 0 ≤ ‖z‖ ^ 2 := sq_nonneg ‖z‖
  linarith

private lemma t_sq_add_norm_sq_ofReal_ne_zero {t : ℝ} (ht : t ≠ 0) (z : ℂ) :
    ((t ^ 2 + ‖z‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (t_sq_add_norm_sq_pos ht z).ne'

private lemma one_add_norm_div_sq_ofReal {t : ℝ} (ht : t ≠ 0) (z : ℂ) :
    ((1 + ‖z / (t : ℂ)‖ ^ 2 : ℝ) : ℂ) = ((t ^ 2 + ‖z‖ ^ 2 : ℝ) : ℂ) / (t : ℂ) ^ 2 := by
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have hnorm : ‖z / (t : ℂ)‖ ^ 2 = ‖z‖ ^ 2 / t ^ 2 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs]
  rw [hnorm]
  push_cast
  field_simp [htC]

private lemma differentiable_one_add_norm_sq_ofReal :
    Differentiable ℝ (fun w : ℂ ↦ ((1 + ‖w‖ ^ 2 : ℝ) : ℂ)) := by
  have h : (fun w : ℂ ↦ ((1 + ‖w‖ ^ 2 : ℝ) : ℂ)) = fun w ↦ 1 + w * conj w :=
    funext one_add_norm_sq_ofReal_eq
  rw [h]
  have hc : Differentiable ℝ (fun w : ℂ ↦ conj w) := conjCLE.differentiable
  fun_prop

private lemma planarWirtingerDeriv_inv_one_add_norm_sq (z : ℂ) :
    planarWirtingerDeriv (fun w : ℂ ↦ (((1 + ‖w‖ ^ 2 : ℝ) : ℂ))⁻¹) z =
      -conj z / ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ^ 2 := by
  let D : ℂ → ℂ := fun w ↦ ((1 + ‖w‖ ^ 2 : ℝ) : ℂ)
  have hDne : D z ≠ 0 := one_add_norm_sq_ofReal_ne_zero z
  have hD : DifferentiableAt ℝ D z := differentiable_one_add_norm_sq_ofReal z
  have hDinv : DifferentiableAt ℝ (fun w : ℂ ↦ (D w)⁻¹) z := hD.inv hDne
  have hDeq : D = fun w : ℂ ↦ 1 + w * conj w := funext one_add_norm_sq_ofReal_eq
  have hm : DifferentiableAt ℝ (fun w : ℂ ↦ w * conj w) z :=
    (differentiableAt_id (𝕜 := ℝ)).mul conjCLE.differentiableAt
  have hdD : planarWirtingerDeriv D z = conj z := by
    rw [hDeq, planarWirtingerDeriv_add (differentiableAt_const 1) hm,
      planarWirtingerDeriv_const, zero_add,
      planarWirtingerDeriv_mul (f := fun w : ℂ ↦ w) (g := fun w : ℂ ↦ conj w)
        (differentiableAt_id (𝕜 := ℝ)) conjCLE.differentiableAt,
      planarWirtingerDeriv_conj, planarWirtingerDeriv_id]
    ring
  have hprod : planarWirtingerDeriv (fun w : ℂ ↦ (D w)⁻¹ * D w) z = 0 := by
    have hev : (fun w : ℂ ↦ (D w)⁻¹ * D w) =ᶠ[nhds z] fun _ : ℂ ↦ (1 : ℂ) := by
      filter_upwards [hD.continuousAt.eventually_ne hDne] with w hw
      exact inv_mul_cancel₀ hw
    rw [hev.planarWirtingerDeriv, planarWirtingerDeriv_const]
  rw [planarWirtingerDeriv_mul hDinv hD, hdD] at hprod
  have h1 : planarWirtingerDeriv (fun w : ℂ ↦ (D w)⁻¹) z =
      (planarWirtingerDeriv (fun w : ℂ ↦ (D w)⁻¹) z * D z) / D z := by
    field_simp [hDne]
  rw [h1, eq_neg_of_add_eq_zero_right hprod]
  dsimp only [D]
  field_simp [hDne]

private lemma planarWirtingerDerivBar_inv_one_add_norm_sq (z : ℂ) :
    planarWirtingerDerivBar (fun w : ℂ ↦ (((1 + ‖w‖ ^ 2 : ℝ) : ℂ))⁻¹) z =
      -z / ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ^ 2 := by
  let D : ℂ → ℂ := fun w ↦ ((1 + ‖w‖ ^ 2 : ℝ) : ℂ)
  have hDne : D z ≠ 0 := one_add_norm_sq_ofReal_ne_zero z
  have hD : DifferentiableAt ℝ D z := differentiable_one_add_norm_sq_ofReal z
  have hDinv : DifferentiableAt ℝ (fun w : ℂ ↦ (D w)⁻¹) z := hD.inv hDne
  have hDeq : D = fun w : ℂ ↦ 1 + w * conj w := funext one_add_norm_sq_ofReal_eq
  have hm : DifferentiableAt ℝ (fun w : ℂ ↦ w * conj w) z :=
    (differentiableAt_id (𝕜 := ℝ)).mul conjCLE.differentiableAt
  have hbD : planarWirtingerDerivBar D z = z := by
    rw [hDeq, planarWirtingerDerivBar_add (differentiableAt_const 1) hm,
      planarWirtingerDerivBar_const, zero_add,
      planarWirtingerDerivBar_mul (f := fun w : ℂ ↦ w) (g := fun w : ℂ ↦ conj w)
        (differentiableAt_id (𝕜 := ℝ)) conjCLE.differentiableAt,
      planarWirtingerDerivBar_conj, planarWirtingerDerivBar_id]
    ring
  have hprod : planarWirtingerDerivBar (fun w : ℂ ↦ (D w)⁻¹ * D w) z = 0 := by
    have hev : (fun w : ℂ ↦ (D w)⁻¹ * D w) =ᶠ[nhds z] fun _ : ℂ ↦ (1 : ℂ) := by
      filter_upwards [hD.continuousAt.eventually_ne hDne] with w hw
      exact inv_mul_cancel₀ hw
    rw [hev.planarWirtingerDerivBar, planarWirtingerDerivBar_const]
  rw [planarWirtingerDerivBar_mul hDinv hD, hbD] at hprod
  have h1 : planarWirtingerDerivBar (fun w : ℂ ↦ (D w)⁻¹) z =
      (planarWirtingerDerivBar (fun w : ℂ ↦ (D w)⁻¹) z * D z) / D z := by
    field_simp [hDne]
  rw [h1, eq_neg_of_add_eq_zero_right hprod]
  dsimp only [D]
  field_simp [hDne]

/-- First component `\psi_1(z) = \bar{z} / (1 + |z|^2)` of the stationary Dirac spinor for the
radial potential `U(z) = 1 / (1 + |z|^2)`. -/
noncomputable def stationaryPsi₁ (z : ℂ) : ℂ :=
  conj z / ((1 + ‖z‖ ^ 2 : ℝ) : ℂ)

/-- Second component `\psi_2(z) = 1 / (1 + |z|^2)` of the stationary Dirac spinor for the
radial potential `U(z) = 1 / (1 + |z|^2)`. -/
noncomputable def stationaryPsi₂ (z : ℂ) : ℂ :=
  1 / ((1 + ‖z‖ ^ 2 : ℝ) : ℂ)

/-- Both components of the stationary Dirac spinor are `C^∞` smooth on `ℂ`. -/
theorem stationarySpinor_contDiff :
    ContDiff ℝ ∞ stationaryPsi₁ ∧ ContDiff ℝ ∞ stationaryPsi₂ := by
  have hden : ContDiff ℝ ∞ (fun z : ℂ ↦ ((1 + ‖z‖ ^ 2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.add (contDiff_norm_sq ℝ))
  have hψ₂ : ContDiff ℝ ∞ stationaryPsi₂ := by
    have heq : stationaryPsi₂ = fun z : ℂ ↦ (((1 + ‖z‖ ^ 2 : ℝ) : ℂ))⁻¹ := by
      ext z
      simp [stationaryPsi₂]
    rw [heq]
    exact hden.inv one_add_norm_sq_ofReal_ne_zero
  have hψ₁ : ContDiff ℝ ∞ stationaryPsi₁ := by
    have heq : stationaryPsi₁ = fun z : ℂ ↦ conj z * stationaryPsi₂ z := by
      ext z
      simp [stationaryPsi₁, stationaryPsi₂, div_eq_mul_inv]
    rw [heq]
    exact conjCLE.contDiff.mul hψ₂
  exact ⟨hψ₁, hψ₂⟩

/-- **Section 2, Second Observation (Dirac equation)**: `(\psi_1, \psi_2)` solves
`\mathcal{D}_U \Psi = 0` for the stationary radial potential `U(z) = 1 / (1 + |z|^2)`. -/
theorem stationarySpinor_isDiracSol :
    IsDiracSol (fun z ↦ 1 / ((1 + ‖z‖ ^ 2 : ℝ) : ℂ)) stationaryPsi₁ stationaryPsi₂ := by
  intro z
  have hDne : ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := one_add_norm_sq_ofReal_ne_zero z
  have hDeq : ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) = 1 + z * conj z := one_add_norm_sq_ofReal_eq z
  have hψ₂_eq : stationaryPsi₂ = fun w : ℂ ↦ (((1 + ‖w‖ ^ 2 : ℝ) : ℂ))⁻¹ := by
    ext w
    simp [stationaryPsi₂]
  have hψ₁_eq : stationaryPsi₁ = fun w : ℂ ↦ conj w * (((1 + ‖w‖ ^ 2 : ℝ) : ℂ))⁻¹ := by
    ext w
    simp [stationaryPsi₁, div_eq_mul_inv]
  have hconj : DifferentiableAt ℝ (fun w : ℂ ↦ conj w) z := conjCLE.differentiableAt
  have hinv_diff : Differentiable ℝ (fun w : ℂ ↦ (((1 + ‖w‖ ^ 2 : ℝ) : ℂ))⁻¹) :=
    differentiable_one_add_norm_sq_ofReal.inv one_add_norm_sq_ofReal_ne_zero
  constructor
  · rw [hψ₂_eq, planarWirtingerDeriv_inv_one_add_norm_sq]
    simp only [stationaryPsi₁]
    field_simp [hDne]
    ring
  · rw [hψ₁_eq, planarWirtingerDerivBar_mul hconj (hinv_diff z),
      planarWirtingerDerivBar_inv_one_add_norm_sq, planarWirtingerDerivBar_conj]
    simp only [stationaryPsi₂, map_div₀, map_one, Complex.conj_ofReal]
    field_simp [hDne]
    rw [hDeq]
    ring

/-- **Section 2, Second Observation (Dual Dirac equation)**: since `U(z) = 1 / (1 + |z|^2)` is
real-valued, `(\psi_1, \psi_2)` also solves the dual Dirac equation
`\mathcal{D}_U^\vee \Phi = 0`. -/
theorem stationarySpinor_isDualDiracSol :
    IsDualDiracSol (fun z ↦ 1 / ((1 + ‖z‖ ^ 2 : ℝ) : ℂ)) stationaryPsi₁ stationaryPsi₂ := by
  rw [isDualDiracSol_iff_isDiracSol_conj]
  have hU : (fun z : ℂ ↦ conj (1 / ((1 + ‖z‖ ^ 2 : ℝ) : ℂ))) =
      fun z : ℂ ↦ 1 / ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) := by
    ext z
    simp [Complex.conj_ofReal]
  rw [hU]
  exact stationarySpinor_isDiracSol

/-! ### Pseudo-conformal matrix spinors `\widetilde{\Psi}` and `\widetilde{\Phi}` -/

/-- Pseudo-conformally transformed `2 × 2` matrix Dirac spinor `\widetilde{\Psi}(t, z)` for the
Ozawa potential (`main.tex:451-457`). -/
noncomputable def ozawaPsiMat (t : ℝ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun j k ↦
    match j, k with
    | 0, 0 => (t : ℂ) * conj z / ((t ^ 2 + ‖z‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (I * z ^ 2 / (8 * (t : ℂ)))
    | 0, 1 => -(t : ℂ) ^ 2 / ((t ^ 2 + ‖z‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (I * z ^ 2 / (8 * (t : ℂ)))
    | 1, 0 => (t : ℂ) ^ 2 / ((t ^ 2 + ‖z‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (-I * conj z ^ 2 / (8 * (t : ℂ)))
    | 1, 1 => (t : ℂ) * z / ((t ^ 2 + ‖z‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (-I * conj z ^ 2 / (8 * (t : ℂ)))

/-- Pseudo-conformally transformed `2 × 2` matrix dual Dirac spinor `\widetilde{\Phi}(t, z)` for
the Ozawa potential (`main.tex:459-464`). -/
noncomputable def ozawaPhiMat (t : ℝ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun j k ↦
    match j, k with
    | 0, 0 => (t : ℂ) * conj z / ((t ^ 2 + ‖z‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (-I * z ^ 2 / (8 * (t : ℂ)))
    | 0, 1 => -(t : ℂ) ^ 2 / ((t ^ 2 + ‖z‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (-I * z ^ 2 / (8 * (t : ℂ)))
    | 1, 0 => (t : ℂ) ^ 2 / ((t ^ 2 + ‖z‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (I * conj z ^ 2 / (8 * (t : ℂ)))
    | 1, 1 => (t : ℂ) * z / ((t ^ 2 + ‖z‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (I * conj z ^ 2 / (8 * (t : ℂ)))

@[simp]
theorem ozawaPsiMat_zero_zero (t : ℝ) (z : ℂ) :
    ozawaPsiMat t z 0 0 = (t : ℂ) * conj z / ((t ^ 2 + ‖z‖ ^ 2 : ℝ) : ℂ) *
      Complex.exp (I * z ^ 2 / (8 * (t : ℂ))) := by
  simp [ozawaPsiMat]

@[simp]
theorem ozawaPsiMat_zero_one (t : ℝ) (z : ℂ) :
    ozawaPsiMat t z 0 1 = -(t : ℂ) ^ 2 / ((t ^ 2 + ‖z‖ ^ 2 : ℝ) : ℂ) *
      Complex.exp (I * z ^ 2 / (8 * (t : ℂ))) := by
  simp [ozawaPsiMat]

@[simp]
theorem ozawaPsiMat_one_zero (t : ℝ) (z : ℂ) :
    ozawaPsiMat t z 1 0 = (t : ℂ) ^ 2 / ((t ^ 2 + ‖z‖ ^ 2 : ℝ) : ℂ) *
      Complex.exp (-I * conj z ^ 2 / (8 * (t : ℂ))) := by
  simp [ozawaPsiMat]

@[simp]
theorem ozawaPsiMat_one_one (t : ℝ) (z : ℂ) :
    ozawaPsiMat t z 1 1 = (t : ℂ) * z / ((t ^ 2 + ‖z‖ ^ 2 : ℝ) : ℂ) *
      Complex.exp (-I * conj z ^ 2 / (8 * (t : ℂ))) := by
  simp [ozawaPsiMat]

@[simp]
theorem ozawaPhiMat_zero_zero (t : ℝ) (z : ℂ) :
    ozawaPhiMat t z 0 0 = (t : ℂ) * conj z / ((t ^ 2 + ‖z‖ ^ 2 : ℝ) : ℂ) *
      Complex.exp (-I * z ^ 2 / (8 * (t : ℂ))) := by
  simp [ozawaPhiMat]

@[simp]
theorem ozawaPhiMat_zero_one (t : ℝ) (z : ℂ) :
    ozawaPhiMat t z 0 1 = -(t : ℂ) ^ 2 / ((t ^ 2 + ‖z‖ ^ 2 : ℝ) : ℂ) *
      Complex.exp (-I * z ^ 2 / (8 * (t : ℂ))) := by
  simp [ozawaPhiMat]

@[simp]
theorem ozawaPhiMat_one_zero (t : ℝ) (z : ℂ) :
    ozawaPhiMat t z 1 0 = (t : ℂ) ^ 2 / ((t ^ 2 + ‖z‖ ^ 2 : ℝ) : ℂ) *
      Complex.exp (I * conj z ^ 2 / (8 * (t : ℂ))) := by
  simp [ozawaPhiMat]

@[simp]
theorem ozawaPhiMat_one_one (t : ℝ) (z : ℂ) :
    ozawaPhiMat t z 1 1 = (t : ℂ) * z / ((t ^ 2 + ‖z‖ ^ 2 : ℝ) : ℂ) *
      Complex.exp (I * conj z ^ 2 / (8 * (t : ℂ))) := by
  simp [ozawaPhiMat]

/-- The second column of `ozawaPsiMat t z` is the quaternionic partner `(-\bar{\psi}_2,
\bar{\psi}_1)` of its first column. -/
theorem ozawaPsiMat_col1_quaternionicPartner (t : ℝ) (z : ℂ) :
    ozawaPsiMat t z 0 1 = -conj (ozawaPsiMat t z 1 0) ∧
      ozawaPsiMat t z 1 1 = conj (ozawaPsiMat t z 0 0) := by
  constructor
  · simp only [ozawaPsiMat_zero_one, ozawaPsiMat_one_zero, map_mul, map_div₀, map_pow,
      map_ofNat, Complex.conj_ofReal, ← Complex.exp_conj, map_neg, neg_neg, conj_I,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring
  · simp only [ozawaPsiMat_one_one, ozawaPsiMat_zero_zero, map_mul, map_div₀, map_ofNat,
      Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply, ← Complex.exp_conj,
      conj_I, map_pow]

/-- The second column of `ozawaPhiMat t z` is the quaternionic partner `(-\bar{\varphi}_2,
\bar{\varphi}_1)` of its first column. -/
theorem ozawaPhiMat_col1_quaternionicPartner (t : ℝ) (z : ℂ) :
    ozawaPhiMat t z 0 1 = -conj (ozawaPhiMat t z 1 0) ∧
      ozawaPhiMat t z 1 1 = conj (ozawaPhiMat t z 0 0) := by
  constructor
  · simp only [ozawaPhiMat_zero_one, ozawaPhiMat_one_zero, map_mul, map_div₀, map_pow,
      map_ofNat, Complex.conj_ofReal, ← Complex.exp_conj, conj_I,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring
  · simp only [ozawaPhiMat_one_one, ozawaPhiMat_zero_zero, map_mul, map_div₀, map_ofNat,
      Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply, ← Complex.exp_conj,
      map_neg, conj_I, map_pow]
    congr 2
    ring

private lemma pseudoConformalPsi₁_apply (ψ₁ : ℂ → ℂ) (t : ℝ) (z : ℂ) :
    pseudoConformalPsi₁ ψ₁ t z = Complex.exp (I * z ^ 2 / (8 * (t : ℂ))) * ψ₁ (z / (t : ℂ)) :=
  rfl

private lemma pseudoConformalPsi₂_apply (ψ₂ : ℂ → ℂ) (t : ℝ) (z : ℂ) :
    pseudoConformalPsi₂ ψ₂ t z =
      Complex.exp (-I * conj z ^ 2 / (8 * (t : ℂ))) * ψ₂ (z / (t : ℂ)) :=
  rfl

private lemma pseudoConformalPhi₁_apply (φ₁ : ℂ → ℂ) (t : ℝ) (z : ℂ) :
    pseudoConformalPhi₁ φ₁ t z = Complex.exp (-I * z ^ 2 / (8 * (t : ℂ))) * φ₁ (z / (t : ℂ)) :=
  rfl

private lemma pseudoConformalPhi₂_apply (φ₂ : ℂ → ℂ) (t : ℝ) (z : ℂ) :
    pseudoConformalPhi₂ φ₂ t z =
      Complex.exp (I * conj z ^ 2 / (8 * (t : ℂ))) * φ₂ (z / (t : ℂ)) :=
  rfl

/-- For `t \neq 0`, the two columns of `ozawaPsiMat t` coincide with the pseudo-conformal
transforms of `(stationaryPsi₁, stationaryPsi₂)` and its quaternionic partner. -/
theorem ozawaPsiMat_eq_pseudoConformal {t : ℝ} (ht : t ≠ 0) (z : ℂ) :
    ozawaPsiMat t z 0 0 = pseudoConformalPsi₁ stationaryPsi₁ t z ∧
      ozawaPsiMat t z 1 0 = pseudoConformalPsi₂ stationaryPsi₂ t z ∧
      ozawaPsiMat t z 0 1 = pseudoConformalPsi₁ (fun w ↦ -conj (stationaryPsi₂ w)) t z ∧
      ozawaPsiMat t z 1 1 = pseudoConformalPsi₂ (fun w ↦ conj (stationaryPsi₁ w)) t z := by
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have hden : ((t ^ 2 + ‖z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := t_sq_add_norm_sq_ofReal_ne_zero ht z
  have h1d := one_add_norm_div_sq_ofReal ht z
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [ozawaPsiMat_zero_zero, pseudoConformalPsi₁_apply, stationaryPsi₁, map_div₀,
      Complex.conj_ofReal, h1d]
    field_simp [htC, hden]
  · simp only [ozawaPsiMat_one_zero, pseudoConformalPsi₂_apply, stationaryPsi₂, h1d]
    field_simp [htC, hden]
  · simp only [ozawaPsiMat_zero_one, pseudoConformalPsi₁_apply, stationaryPsi₂, map_div₀, map_one,
      Complex.conj_ofReal, h1d]
    field_simp [htC, hden]
  · simp only [ozawaPsiMat_one_one, pseudoConformalPsi₂_apply, stationaryPsi₁, map_div₀,
      Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply, h1d]
    field_simp [htC, hden]

/-- For `t \neq 0`, the two columns of `ozawaPhiMat t` coincide with the pseudo-conformal dual
transforms of `(stationaryPsi₁, stationaryPsi₂)` and its quaternionic partner. -/
theorem ozawaPhiMat_eq_pseudoConformal {t : ℝ} (ht : t ≠ 0) (z : ℂ) :
    ozawaPhiMat t z 0 0 = pseudoConformalPhi₁ stationaryPsi₁ t z ∧
      ozawaPhiMat t z 1 0 = pseudoConformalPhi₂ stationaryPsi₂ t z ∧
      ozawaPhiMat t z 0 1 = pseudoConformalPhi₁ (fun w ↦ -conj (stationaryPsi₂ w)) t z ∧
      ozawaPhiMat t z 1 1 = pseudoConformalPhi₂ (fun w ↦ conj (stationaryPsi₁ w)) t z := by
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have hden : ((t ^ 2 + ‖z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := t_sq_add_norm_sq_ofReal_ne_zero ht z
  have h1d := one_add_norm_div_sq_ofReal ht z
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [ozawaPhiMat_zero_zero, pseudoConformalPhi₁_apply, stationaryPsi₁, map_div₀,
      Complex.conj_ofReal, h1d]
    field_simp [htC, hden]
  · simp only [ozawaPhiMat_one_zero, pseudoConformalPhi₂_apply, stationaryPsi₂, h1d]
    field_simp [htC, hden]
  · simp only [ozawaPhiMat_zero_one, pseudoConformalPhi₁_apply, stationaryPsi₂, map_div₀, map_one,
      Complex.conj_ofReal, h1d]
    field_simp [htC, hden]
  · simp only [ozawaPhiMat_one_one, pseudoConformalPhi₂_apply, stationaryPsi₁, map_div₀,
      Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply, h1d]
    field_simp [htC, hden]

/-- For every `t \neq 0`, both columns of `ozawaPsiMat t` solve the Dirac equation with the Ozawa
potential `pseudoConformalPotential (fun z ↦ 1 / (1 + |z|^2)) t`. -/
theorem ozawaPsiMat_isDiracSol {t : ℝ} (ht : t ≠ 0) :
    IsDiracSol (pseudoConformalPotential (fun z ↦ 1 / ((1 + ‖z‖ ^ 2 : ℝ) : ℂ)) t)
      (fun z ↦ ozawaPsiMat t z 0 0) (fun z ↦ ozawaPsiMat t z 1 0) ∧
    IsDiracSol (pseudoConformalPotential (fun z ↦ 1 / ((1 + ‖z‖ ^ 2 : ℝ) : ℂ)) t)
      (fun z ↦ ozawaPsiMat t z 0 1) (fun z ↦ ozawaPsiMat t z 1 1) := by
  obtain ⟨hψ₁_cd, hψ₂_cd⟩ := stationarySpinor_contDiff
  have hψ₁ : Differentiable ℝ stationaryPsi₁ := hψ₁_cd.differentiable (by simp)
  have hψ₂ : Differentiable ℝ stationaryPsi₂ := hψ₂_cd.differentiable (by simp)
  have hU : ∀ z : ℂ, conj (1 / ((1 + ‖z‖ ^ 2 : ℝ) : ℂ)) = 1 / ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) := by
    intro z
    simp [Complex.conj_ofReal]
  have hcol0 := pseudoConformal_isDiracSol hψ₁ hψ₂ stationarySpinor_isDiracSol ht
  have hcol1 := pseudoConformal_isDiracSol ((conjCLE.differentiable.comp hψ₂).neg)
    (conjCLE.differentiable.comp hψ₁)
    (stationarySpinor_isDiracSol.quaternionicPartner hU) ht
  have heq00 : (fun z ↦ ozawaPsiMat t z 0 0) = pseudoConformalPsi₁ stationaryPsi₁ t :=
    funext fun z ↦ (ozawaPsiMat_eq_pseudoConformal ht z).1
  have heq10 : (fun z ↦ ozawaPsiMat t z 1 0) = pseudoConformalPsi₂ stationaryPsi₂ t :=
    funext fun z ↦ (ozawaPsiMat_eq_pseudoConformal ht z).2.1
  have heq01 : (fun z ↦ ozawaPsiMat t z 0 1) =
      pseudoConformalPsi₁ (fun w ↦ -conj (stationaryPsi₂ w)) t :=
    funext fun z ↦ (ozawaPsiMat_eq_pseudoConformal ht z).2.2.1
  have heq11 : (fun z ↦ ozawaPsiMat t z 1 1) =
      pseudoConformalPsi₂ (fun w ↦ conj (stationaryPsi₁ w)) t :=
    funext fun z ↦ (ozawaPsiMat_eq_pseudoConformal ht z).2.2.2
  rw [heq00, heq10, heq01, heq11]
  exact ⟨hcol0, hcol1⟩

/-- For every `t \neq 0`, both columns of `ozawaPhiMat t` solve the dual Dirac equation with the
Ozawa potential `pseudoConformalPotential (fun z ↦ 1 / (1 + |z|^2)) t`. -/
theorem ozawaPhiMat_isDualDiracSol {t : ℝ} (ht : t ≠ 0) :
    IsDualDiracSol (pseudoConformalPotential (fun z ↦ 1 / ((1 + ‖z‖ ^ 2 : ℝ) : ℂ)) t)
      (fun z ↦ ozawaPhiMat t z 0 0) (fun z ↦ ozawaPhiMat t z 1 0) ∧
    IsDualDiracSol (pseudoConformalPotential (fun z ↦ 1 / ((1 + ‖z‖ ^ 2 : ℝ) : ℂ)) t)
      (fun z ↦ ozawaPhiMat t z 0 1) (fun z ↦ ozawaPhiMat t z 1 1) := by
  obtain ⟨hψ₁_cd, hψ₂_cd⟩ := stationarySpinor_contDiff
  have hψ₁ : Differentiable ℝ stationaryPsi₁ := hψ₁_cd.differentiable (by simp)
  have hψ₂ : Differentiable ℝ stationaryPsi₂ := hψ₂_cd.differentiable (by simp)
  have hU : ∀ z : ℂ, conj (1 / ((1 + ‖z‖ ^ 2 : ℝ) : ℂ)) = 1 / ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) := by
    intro z
    simp [Complex.conj_ofReal]
  have hq_dual : IsDualDiracSol (fun z ↦ 1 / ((1 + ‖z‖ ^ 2 : ℝ) : ℂ))
      (fun w ↦ -conj (stationaryPsi₂ w)) (fun w ↦ conj (stationaryPsi₁ w)) := by
    rw [isDualDiracSol_iff_isDiracSol_conj]
    have hUfun : (fun z ↦ conj (1 / ((1 + ‖z‖ ^ 2 : ℝ) : ℂ))) =
        fun z ↦ 1 / ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) := funext hU
    rw [hUfun]
    exact stationarySpinor_isDiracSol.quaternionicPartner hU
  have hcol0 := pseudoConformal_isDualDiracSol hψ₁ hψ₂ stationarySpinor_isDualDiracSol ht
  have hcol1 := pseudoConformal_isDualDiracSol ((conjCLE.differentiable.comp hψ₂).neg)
    (conjCLE.differentiable.comp hψ₁) hq_dual ht
  have heq00 : (fun z ↦ ozawaPhiMat t z 0 0) = pseudoConformalPhi₁ stationaryPsi₁ t :=
    funext fun z ↦ (ozawaPhiMat_eq_pseudoConformal ht z).1
  have heq10 : (fun z ↦ ozawaPhiMat t z 1 0) = pseudoConformalPhi₂ stationaryPsi₂ t :=
    funext fun z ↦ (ozawaPhiMat_eq_pseudoConformal ht z).2.1
  have heq01 : (fun z ↦ ozawaPhiMat t z 0 1) =
      pseudoConformalPhi₁ (fun w ↦ -conj (stationaryPsi₂ w)) t :=
    funext fun z ↦ (ozawaPhiMat_eq_pseudoConformal ht z).2.2.1
  have heq11 : (fun z ↦ ozawaPhiMat t z 1 1) =
      pseudoConformalPhi₂ (fun w ↦ conj (stationaryPsi₁ w)) t :=
    funext fun z ↦ (ozawaPhiMat_eq_pseudoConformal ht z).2.2.2
  rw [heq00, heq10, heq01, heq11]
  exact ⟨hcol0, hcol1⟩

/-! ### Weierstrass surface matrices `S_0(z)` and `S(t, z)` -/

/-- Stationary Weierstrass surface potential matrix `S_0(z)` (`t = 1` specialization of
`main.tex:479-482`). -/
noncomputable def stationarySurfaceMat (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun j k ↦
    match j, k with
    | 0, 0 => -I / ((1 + ‖z‖ ^ 2 : ℝ) : ℂ)
    | 0, 1 => -I * z / ((1 + ‖z‖ ^ 2 : ℝ) : ℂ)
    | 1, 0 => -I * conj z / ((1 + ‖z‖ ^ 2 : ℝ) : ℂ)
    | 1, 1 => I / ((1 + ‖z‖ ^ 2 : ℝ) : ℂ)

/-- Time-dependent Weierstrass surface potential matrix `S(t, z)` for the Ozawa solution
(`main.tex:479-482`). -/
noncomputable def ozawaSurfaceMat (t : ℝ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun j k ↦
    match j, k with
    | 0, 0 => -I * (t : ℂ) ^ 3 / ((t ^ 2 + ‖z‖ ^ 2 : ℝ) : ℂ)
    | 0, 1 => -I * (t : ℂ) ^ 2 * z / ((t ^ 2 + ‖z‖ ^ 2 : ℝ) : ℂ)
    | 1, 0 => -I * (t : ℂ) ^ 2 * conj z / ((t ^ 2 + ‖z‖ ^ 2 : ℝ) : ℂ)
    | 1, 1 => I * (t : ℂ) ^ 3 / ((t ^ 2 + ‖z‖ ^ 2 : ℝ) : ℂ)

@[simp]
theorem stationarySurfaceMat_zero_zero (z : ℂ) :
    stationarySurfaceMat z 0 0 = -I / ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) := by
  simp [stationarySurfaceMat]

@[simp]
theorem stationarySurfaceMat_zero_one (z : ℂ) :
    stationarySurfaceMat z 0 1 = -I * z / ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) := by
  simp [stationarySurfaceMat]

@[simp]
theorem stationarySurfaceMat_one_zero (z : ℂ) :
    stationarySurfaceMat z 1 0 = -I * conj z / ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) := by
  simp [stationarySurfaceMat]

@[simp]
theorem stationarySurfaceMat_one_one (z : ℂ) :
    stationarySurfaceMat z 1 1 = I / ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) := by
  simp [stationarySurfaceMat]

@[simp]
theorem ozawaSurfaceMat_zero_zero (t : ℝ) (z : ℂ) :
    ozawaSurfaceMat t z 0 0 = -I * (t : ℂ) ^ 3 / ((t ^ 2 + ‖z‖ ^ 2 : ℝ) : ℂ) := by
  simp [ozawaSurfaceMat]

@[simp]
theorem ozawaSurfaceMat_zero_one (t : ℝ) (z : ℂ) :
    ozawaSurfaceMat t z 0 1 = -I * (t : ℂ) ^ 2 * z / ((t ^ 2 + ‖z‖ ^ 2 : ℝ) : ℂ) := by
  simp [ozawaSurfaceMat]

@[simp]
theorem ozawaSurfaceMat_one_zero (t : ℝ) (z : ℂ) :
    ozawaSurfaceMat t z 1 0 = -I * (t : ℂ) ^ 2 * conj z / ((t ^ 2 + ‖z‖ ^ 2 : ℝ) : ℂ) := by
  simp [ozawaSurfaceMat]

@[simp]
theorem ozawaSurfaceMat_one_one (t : ℝ) (z : ℂ) :
    ozawaSurfaceMat t z 1 1 = I * (t : ℂ) ^ 3 / ((t ^ 2 + ‖z‖ ^ 2 : ℝ) : ℂ) := by
  simp [ozawaSurfaceMat]

private lemma differentiable_stationarySurfaceMat (j k : Fin 2) :
    Differentiable ℝ (fun w : ℂ ↦ stationarySurfaceMat w j k) := by
  have hinv : Differentiable ℝ (fun w : ℂ ↦ (((1 + ‖w‖ ^ 2 : ℝ) : ℂ))⁻¹) :=
    differentiable_one_add_norm_sq_ofReal.inv one_add_norm_sq_ofReal_ne_zero
  have hid : Differentiable ℝ (fun w : ℂ ↦ w) := differentiable_id (𝕜 := ℝ)
  have hconj : Differentiable ℝ (fun w : ℂ ↦ conj w) := conjCLE.differentiable
  fin_cases j <;> fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one]
  · have h : (fun w : ℂ ↦ stationarySurfaceMat w 0 0) =
        fun w ↦ (-I) * (((1 + ‖w‖ ^ 2 : ℝ) : ℂ))⁻¹ := by
      ext w; simp [div_eq_mul_inv]
    rw [h]; fun_prop
  · have h : (fun w : ℂ ↦ stationarySurfaceMat w 0 1) =
        fun w ↦ (-I) * (w * (((1 + ‖w‖ ^ 2 : ℝ) : ℂ))⁻¹) := by
      ext w; simp [div_eq_mul_inv]; ring
    rw [h]; fun_prop
  · have h : (fun w : ℂ ↦ stationarySurfaceMat w 1 0) =
        fun w ↦ (-I) * (conj w * (((1 + ‖w‖ ^ 2 : ℝ) : ℂ))⁻¹) := by
      ext w; simp [div_eq_mul_inv]; ring
    rw [h]; fun_prop
  · have h : (fun w : ℂ ↦ stationarySurfaceMat w 1 1) =
        fun w ↦ I * (((1 + ‖w‖ ^ 2 : ℝ) : ℂ))⁻¹ := by
      ext w; simp [div_eq_mul_inv]
    rw [h]; fun_prop

private lemma weierstrassDz_zero_zero (φ₁ φ₂ ψ₁ ψ₂ : ℂ → ℂ) (z : ℂ) :
    weierstrassDz φ₁ φ₂ ψ₁ ψ₂ z 0 0 = I * (ψ₁ z * conj (φ₂ z)) :=
  rfl

private lemma weierstrassDz_zero_one (φ₁ φ₂ ψ₁ ψ₂ : ℂ → ℂ) (z : ℂ) :
    weierstrassDz φ₁ φ₂ ψ₁ ψ₂ z 0 1 = I * (-conj (ψ₂ z) * conj (φ₂ z)) :=
  rfl

private lemma weierstrassDz_one_zero (φ₁ φ₂ ψ₁ ψ₂ : ℂ → ℂ) (z : ℂ) :
    weierstrassDz φ₁ φ₂ ψ₁ ψ₂ z 1 0 = I * (ψ₁ z * φ₁ z) :=
  rfl

private lemma weierstrassDz_one_one (φ₁ φ₂ ψ₁ ψ₂ : ℂ → ℂ) (z : ℂ) :
    weierstrassDz φ₁ φ₂ ψ₁ ψ₂ z 1 1 = I * (-conj (ψ₂ z) * φ₁ z) :=
  rfl

private lemma weierstrassDbar_zero_zero (φ₁ φ₂ ψ₁ ψ₂ : ℂ → ℂ) (z : ℂ) :
    weierstrassDbar φ₁ φ₂ ψ₁ ψ₂ z 0 0 = I * (ψ₂ z * conj (φ₁ z)) :=
  rfl

private lemma weierstrassDbar_zero_one (φ₁ φ₂ ψ₁ ψ₂ : ℂ → ℂ) (z : ℂ) :
    weierstrassDbar φ₁ φ₂ ψ₁ ψ₂ z 0 1 = I * (conj (ψ₁ z) * conj (φ₁ z)) :=
  rfl

private lemma weierstrassDbar_one_zero (φ₁ φ₂ ψ₁ ψ₂ : ℂ → ℂ) (z : ℂ) :
    weierstrassDbar φ₁ φ₂ ψ₁ ψ₂ z 1 0 = I * (-ψ₂ z * φ₂ z) :=
  rfl

private lemma weierstrassDbar_one_one (φ₁ φ₂ ψ₁ ψ₂ : ℂ → ℂ) (z : ℂ) :
    weierstrassDbar φ₁ φ₂ ψ₁ ψ₂ z 1 1 = I * (-conj (ψ₁ z) * φ₂ z) :=
  rfl

/-- `stationarySurfaceMat` is a Weierstrass surface potential for the stationary spinor pair
`((stationaryPsi₁, stationaryPsi₂), (stationaryPsi₁, stationaryPsi₂))`. -/
theorem stationarySurfaceMat_isWeierstrassSurface :
    IsWeierstrassSurface stationaryPsi₁ stationaryPsi₂ stationaryPsi₁ stationaryPsi₂
      stationarySurfaceMat := by
  intro z j k
  have hDne : ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := one_add_norm_sq_ofReal_ne_zero z
  have hDeq : ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) = 1 + z * conj z := one_add_norm_sq_ofReal_eq z
  have hinv : Differentiable ℝ (fun w : ℂ ↦ (((1 + ‖w‖ ^ 2 : ℝ) : ℂ))⁻¹) :=
    differentiable_one_add_norm_sq_ofReal.inv one_add_norm_sq_ofReal_ne_zero
  have hid : DifferentiableAt ℝ (fun w : ℂ ↦ w) z := differentiableAt_id (𝕜 := ℝ)
  have hconj : DifferentiableAt ℝ (fun w : ℂ ↦ conj w) z := conjCLE.differentiableAt
  fin_cases j <;> fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one]
  · have h00 : (fun w ↦ stationarySurfaceMat w 0 0) =
        fun w ↦ (-I) * (((1 + ‖w‖ ^ 2 : ℝ) : ℂ))⁻¹ := by
      ext w; simp [div_eq_mul_inv]
    constructor
    · rw [h00, planarWirtingerDeriv_const_mul, planarWirtingerDeriv_inv_one_add_norm_sq]
      simp only [weierstrassDz_zero_zero, stationaryPsi₁, stationaryPsi₂, map_div₀,
        map_one, Complex.conj_ofReal]
      field_simp [hDne]
    · rw [h00, planarWirtingerDerivBar_const_mul, planarWirtingerDerivBar_inv_one_add_norm_sq]
      simp only [weierstrassDbar_zero_zero, stationaryPsi₁, stationaryPsi₂, map_div₀,
        Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply]
      field_simp [hDne]
  · have h01 : (fun w ↦ stationarySurfaceMat w 0 1) =
        fun w ↦ (-I) * (w * (((1 + ‖w‖ ^ 2 : ℝ) : ℂ))⁻¹) := by
      ext w; simp [div_eq_mul_inv]; ring
    constructor
    · rw [h01, planarWirtingerDeriv_const_mul, planarWirtingerDeriv_mul hid (hinv z),
        planarWirtingerDeriv_inv_one_add_norm_sq, planarWirtingerDeriv_id]
      simp only [weierstrassDz_zero_one, stationaryPsi₂, map_div₀, map_one,
        Complex.conj_ofReal]
      field_simp [hDne]
      rw [hDeq]
      ring
    · rw [h01, planarWirtingerDerivBar_const_mul, planarWirtingerDerivBar_mul hid (hinv z),
        planarWirtingerDerivBar_inv_one_add_norm_sq, planarWirtingerDerivBar_id]
      simp only [weierstrassDbar_zero_one, stationaryPsi₁, map_div₀,
        Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply]
      field_simp [hDne]
      ring
  · have h10 : (fun w ↦ stationarySurfaceMat w 1 0) =
        fun w ↦ (-I) * (conj w * (((1 + ‖w‖ ^ 2 : ℝ) : ℂ))⁻¹) := by
      ext w; simp [div_eq_mul_inv]; ring
    constructor
    · rw [h10, planarWirtingerDeriv_const_mul, planarWirtingerDeriv_mul hconj (hinv z),
        planarWirtingerDeriv_inv_one_add_norm_sq, planarWirtingerDeriv_conj]
      simp only [weierstrassDz_one_zero, stationaryPsi₁]
      field_simp [hDne]
      ring
    · rw [h10, planarWirtingerDerivBar_const_mul, planarWirtingerDerivBar_mul hconj (hinv z),
        planarWirtingerDerivBar_inv_one_add_norm_sq, planarWirtingerDerivBar_conj]
      simp only [weierstrassDbar_one_zero, stationaryPsi₂]
      field_simp [hDne]
      rw [hDeq]
      ring
  · have h11 : (fun w ↦ stationarySurfaceMat w 1 1) =
        fun w ↦ I * (((1 + ‖w‖ ^ 2 : ℝ) : ℂ))⁻¹ := by
      ext w; simp [div_eq_mul_inv]
    constructor
    · rw [h11, planarWirtingerDeriv_const_mul, planarWirtingerDeriv_inv_one_add_norm_sq]
      simp only [weierstrassDz_one_one, stationaryPsi₁, stationaryPsi₂, map_div₀,
        map_one, Complex.conj_ofReal]
      field_simp [hDne]
    · rw [h11, planarWirtingerDerivBar_const_mul, planarWirtingerDerivBar_inv_one_add_norm_sq]
      simp only [weierstrassDbar_one_one, stationaryPsi₁, stationaryPsi₂, map_div₀,
        Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply]
      field_simp [hDne]

/-- Pseudo-conformal rescaling identity `S(t, z) = t \cdot S_0(z / t)` for `t \neq 0`. -/
theorem ozawaSurfaceMat_eq_smul_stationary {t : ℝ} (ht : t ≠ 0) (z : ℂ) :
    ozawaSurfaceMat t z = (t : ℂ) • stationarySurfaceMat (z / (t : ℂ)) := by
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have hden : ((t ^ 2 + ‖z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := t_sq_add_norm_sq_ofReal_ne_zero ht z
  have h1d := one_add_norm_div_sq_ofReal ht z
  ext j k
  fin_cases j <;> fin_cases k
  · simp only [ozawaSurfaceMat, stationarySurfaceMat, Matrix.of_apply, Matrix.smul_apply,
      smul_eq_mul]
    rw [h1d]
    field_simp [htC, hden]
  · simp only [ozawaSurfaceMat, stationarySurfaceMat, Matrix.of_apply, Matrix.smul_apply,
      smul_eq_mul]
    rw [h1d]
    field_simp [htC, hden]
  · simp only [ozawaSurfaceMat, stationarySurfaceMat, Matrix.of_apply, Matrix.smul_apply,
      smul_eq_mul, map_div₀, Complex.conj_ofReal]
    rw [h1d]
    field_simp [htC, hden]
  · simp only [ozawaSurfaceMat, stationarySurfaceMat, Matrix.of_apply, Matrix.smul_apply,
      smul_eq_mul]
    rw [h1d]
    field_simp [htC, hden]

/-- For every `t \neq 0`, `ozawaSurfaceMat t` is a Weierstrass surface potential for the first
columns of `\widetilde{\Phi}` and `\widetilde{\Psi}` (`main.tex:469-482`). -/
theorem ozawaSurfaceMat_isWeierstrassSurface {t : ℝ} (ht : t ≠ 0) :
    IsWeierstrassSurface
      (fun z ↦ ozawaPhiMat t z 0 0) (fun z ↦ ozawaPhiMat t z 1 0)
      (fun z ↦ ozawaPsiMat t z 0 0) (fun z ↦ ozawaPsiMat t z 1 0)
      (ozawaSurfaceMat t) := by
  have hbase := isWeierstrassSurface_pseudoConformalPhase (-1 / 8)
    differentiable_stationarySurfaceMat stationarySurfaceMat_isWeierstrassSurface ht
  have hφ₁ : (fun z ↦ ozawaPhiMat t z 0 0) =
      pseudoConformalPhi₁Phase (-1 / 8) stationaryPsi₁ t := by
    ext z
    rw [(ozawaPhiMat_eq_pseudoConformal ht z).1, pseudoConformalPhi₁_eq_phase]
  have hφ₂ : (fun z ↦ ozawaPhiMat t z 1 0) =
      pseudoConformalPhi₂Phase (-1 / 8) stationaryPsi₂ t := by
    ext z
    rw [(ozawaPhiMat_eq_pseudoConformal ht z).2.1, pseudoConformalPhi₂_eq_phase]
  have hψ₁ : (fun z ↦ ozawaPsiMat t z 0 0) =
      pseudoConformalPsi₁Phase (-1 / 8) stationaryPsi₁ t := by
    ext z
    rw [(ozawaPsiMat_eq_pseudoConformal ht z).1, pseudoConformalPsi₁_eq_phase]
  have hψ₂ : (fun z ↦ ozawaPsiMat t z 1 0) =
      pseudoConformalPsi₂Phase (-1 / 8) stationaryPsi₂ t := by
    ext z
    rw [(ozawaPsiMat_eq_pseudoConformal ht z).2.1, pseudoConformalPsi₂_eq_phase]
  have hS : ozawaSurfaceMat t = fun z ↦ (t : ℂ) • stationarySurfaceMat (z / (t : ℂ)) :=
    funext (ozawaSurfaceMat_eq_smul_stationary ht)
  rwa [hφ₁, hφ₂, hψ₁, hψ₂, hS]

/-! ### Weierstrass surface immersion `ozawaSurface` and Theorem `\ref{theo}` -/

/-- The `t`-parameter family of surfaces in `ℝ³ ⊂ ℝ⁴` (`EuclideanSpace ℝ (Fin 4)`) induced by the
Ozawa solution (`main.tex:486-501`). -/
noncomputable def ozawaSurface (t : ℝ) (z : ℂ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 fun j : Fin 4 ↦
    match j with
    | 0 => (I * (t : ℂ) ^ 2 * z / ((t ^ 2 + ‖z‖ ^ 2 : ℝ) : ℂ)).re
    | 1 => (I * (t : ℂ) ^ 2 * z / ((t ^ 2 + ‖z‖ ^ 2 : ℝ) : ℂ)).im
    | 2 => -t ^ 3 / (t ^ 2 + ‖z‖ ^ 2)
    | 3 => 0

@[simp]
theorem ozawaSurface_zero (t : ℝ) (z : ℂ) :
    ozawaSurface t z 0 = (I * (t : ℂ) ^ 2 * z / ((t ^ 2 + ‖z‖ ^ 2 : ℝ) : ℂ)).re :=
  rfl

@[simp]
theorem ozawaSurface_one (t : ℝ) (z : ℂ) :
    ozawaSurface t z 1 = (I * (t : ℂ) ^ 2 * z / ((t ^ 2 + ‖z‖ ^ 2 : ℝ) : ℂ)).im :=
  rfl

@[simp]
theorem ozawaSurface_two (t : ℝ) (z : ℂ) :
    ozawaSurface t z 2 = -t ^ 3 / (t ^ 2 + ‖z‖ ^ 2) :=
  rfl

@[simp]
theorem ozawaSurface_three (t : ℝ) (z : ℂ) :
    ozawaSurface t z 3 = 0 :=
  rfl

/-- Complex coordinate `w_1 = x^1 + i x^2` of `ozawaSurface t z`. -/
theorem ozawaSurface_w₁ (t : ℝ) (z : ℂ) :
    (ozawaSurface t z 0 : ℂ) + I * (ozawaSurface t z 1 : ℂ) =
      I * (t : ℂ) ^ 2 * z / ((t ^ 2 + ‖z‖ ^ 2 : ℝ) : ℂ) := by
  simp only [ozawaSurface_zero, ozawaSurface_one]
  calc (((I * (t : ℂ) ^ 2 * z / ((t ^ 2 + ‖z‖ ^ 2 : ℝ) : ℂ)).re : ℝ) : ℂ) +
        I * (((I * (t : ℂ) ^ 2 * z / ((t ^ 2 + ‖z‖ ^ 2 : ℝ) : ℂ)).im : ℝ) : ℂ)
      = ((I * (t : ℂ) ^ 2 * z / ((t ^ 2 + ‖z‖ ^ 2 : ℝ) : ℂ)).re : ℂ) +
        ((I * (t : ℂ) ^ 2 * z / ((t ^ 2 + ‖z‖ ^ 2 : ℝ) : ℂ)).im : ℂ) * I := by ring
    _ = I * (t : ℂ) ^ 2 * z / ((t ^ 2 + ‖z‖ ^ 2 : ℝ) : ℂ) := Complex.re_add_im _

/-- Rescaled form `w_1 = i t (z / t) / (1 + |z / t|^2)` for `t \neq 0`. -/
theorem ozawaSurface_w₁_rescaled {t : ℝ} (ht : t ≠ 0) (z : ℂ) :
    (ozawaSurface t z 0 : ℂ) + I * (ozawaSurface t z 1 : ℂ) =
      I * (t : ℂ) * ((z / (t : ℂ)) / ((1 + ‖z / (t : ℂ)‖ ^ 2 : ℝ) : ℂ)) := by
  rw [ozawaSurface_w₁, one_add_norm_div_sq_ofReal ht z]
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have hden : ((t ^ 2 + ‖z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := t_sq_add_norm_sq_ofReal_ne_zero ht z
  field_simp [htC, hden]

/-- Complex coordinate `w_2 = x^3 + i x^4` of `ozawaSurface t z`. -/
theorem ozawaSurface_w₂ (t : ℝ) (z : ℂ) :
    (ozawaSurface t z 2 : ℂ) + I * (ozawaSurface t z 3 : ℂ) =
      ((-t ^ 3 / (t ^ 2 + ‖z‖ ^ 2) : ℝ) : ℂ) := by
  simp

/-- Ratio relation `w_2 = (i t / z) w_1` for `z \neq 0`. -/
theorem ozawaSurface_w₂_eq_mul_w₁ (t : ℝ) {z : ℂ} (hz : z ≠ 0) :
    (ozawaSurface t z 2 : ℂ) + I * (ozawaSurface t z 3 : ℂ) =
      (I * (t : ℂ) / z) * ((ozawaSurface t z 0 : ℂ) + I * (ozawaSurface t z 1 : ℂ)) := by
  rw [ozawaSurface_w₁, ozawaSurface_w₂]
  push_cast
  have hden : ((t : ℂ) ^ 2 + ((‖z‖ : ℂ)) ^ 2) ≠ 0 := by
    have hpos : 0 < t ^ 2 + ‖z‖ ^ 2 := by
      have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
      have hz2 : 0 < ‖z‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hz)
      linarith
    have hne : ((t ^ 2 + ‖z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    simpa using hne
  field_simp [hz, hden]
  linear_combination -(t : ℂ) ^ 3 * I_sq

/-- The quaternionic matrix `quatMat (ozawaSurface t z)` equals `ozawaSurfaceMat t z`. -/
theorem quatMat_ozawaSurface (t : ℝ) (z : ℂ) :
    quatMat (ozawaSurface t z) = ozawaSurfaceMat t z := by
  have hw₁ := ozawaSurface_w₁ t z
  have hconj : (ozawaSurface t z 0 : ℂ) - I * (ozawaSurface t z 1 : ℂ) =
      -I * (t : ℂ) ^ 2 * conj z / ((t ^ 2 + ‖z‖ ^ 2 : ℝ) : ℂ) := by
    have hc := congrArg conj hw₁
    simp only [map_add, map_mul, map_div₀, map_pow, conj_I, Complex.conj_ofReal] at hc
    linear_combination hc
  ext j k
  fin_cases j <;> fin_cases k
  · simp only [Fin.zero_eta, quatMat_zero_zero, ozawaSurface_two, ozawaSurface_three,
      ozawaSurfaceMat_zero_zero]
    push_cast
    ring
  · simp only [Fin.zero_eta, Fin.mk_one, quatMat_zero_one, ozawaSurfaceMat_zero_one]
    linear_combination -hw₁
  · simp only [Fin.mk_one, Fin.zero_eta, quatMat_one_zero, ozawaSurfaceMat_one_zero]
    exact hconj
  · simp only [Fin.mk_one, quatMat_one_one, ozawaSurface_two, ozawaSurface_three,
      ozawaSurfaceMat_one_one]
    push_cast
    ring

/-- **Sphere equation**: for every `t : ℝ` and `z : ℂ`, `ozawaSurface t z` lies on the `2`-sphere
`(x^1)^2 + (x^2)^2 + (x^3 + t/2)^2 = (t/2)^2` in `ℝ³ × {0} ⊂ ℝ⁴`. -/
theorem ozawaSurface_sphere (t : ℝ) (z : ℂ) :
    (ozawaSurface t z 0) ^ 2 + (ozawaSurface t z 1) ^ 2 + (ozawaSurface t z 2 + t / 2) ^ 2 =
      (t / 2) ^ 2 := by
  by_cases ht : t = 0
  · subst ht
    simp
  · let w₁ : ℂ := I * (t : ℂ) ^ 2 * z / ((t ^ 2 + ‖z‖ ^ 2 : ℝ) : ℂ)
    have hden_pos : 0 < t ^ 2 + ‖z‖ ^ 2 := t_sq_add_norm_sq_pos ht z
    have hden_ne : t ^ 2 + ‖z‖ ^ 2 ≠ 0 := hden_pos.ne'
    have hw₁_sq : (ozawaSurface t z 0) ^ 2 + (ozawaSurface t z 1) ^ 2 =
        t ^ 4 * ‖z‖ ^ 2 / (t ^ 2 + ‖z‖ ^ 2) ^ 2 := by
      have hreim : (ozawaSurface t z 0) ^ 2 + (ozawaSurface t z 1) ^ 2 = ‖w₁‖ ^ 2 := by
        change w₁.re ^ 2 + w₁.im ^ 2 = ‖w₁‖ ^ 2
        rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
      rw [hreim]
      have hnorm : ‖w₁‖ = t ^ 2 * ‖z‖ / (t ^ 2 + ‖z‖ ^ 2) := by
        simp only [w₁, norm_div, norm_mul, norm_I, one_mul, norm_pow, Complex.norm_real,
          Real.norm_eq_abs, sq_abs, abs_of_pos hden_pos]
      rw [hnorm, div_pow]
      ring
    rw [hw₁_sq, ozawaSurface_two]
    field_simp [hden_ne]
    ring

/-- **Euclidean norm bound**: `‖ozawaSurface t z‖ ≤ |t|` uniformly for all `z : ℂ`. -/
theorem ozawaSurface_norm_le (t : ℝ) (z : ℂ) :
    ‖ozawaSurface t z‖ ≤ |t| := by
  have hnorm_sq : ‖ozawaSurface t z‖ ^ 2 =
      (ozawaSurface t z 0) ^ 2 + (ozawaSurface t z 1) ^ 2 +
        (ozawaSurface t z 2) ^ 2 + (ozawaSurface t z 3) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [Real.norm_eq_abs, sq_abs]
  have hsph := ozawaSurface_sphere t z
  have hsq : ‖ozawaSurface t z‖ ^ 2 ≤ |t| ^ 2 := by
    rw [hnorm_sq, ozawaSurface_three]
    have h1 : (ozawaSurface t z 0) ^ 2 + (ozawaSurface t z 1) ^ 2 +
        (ozawaSurface t z 2) ^ 2 = -t * ozawaSurface t z 2 := by
      linarith [show (ozawaSurface t z 2 + t / 2) ^ 2 =
        (ozawaSurface t z 2) ^ 2 + t * ozawaSurface t z 2 + (t / 2) ^ 2 by ring]
    have hrel : (ozawaSurface t z 0) ^ 2 + (ozawaSurface t z 1) ^ 2 +
        (ozawaSurface t z 2) ^ 2 + 0 ^ 2 = t ^ 4 / (t ^ 2 + ‖z‖ ^ 2) := by
      rw [h1, ozawaSurface_two]
      ring
    rw [hrel, sq_abs]
    by_cases ht : t = 0
    · subst ht
      simp
    · have hden_pos : 0 < t ^ 2 + ‖z‖ ^ 2 := t_sq_add_norm_sq_pos ht z
      rw [div_le_iff₀ hden_pos]
      have hz2 : 0 ≤ ‖z‖ ^ 2 := sq_nonneg ‖z‖
      nlinarith [sq_nonneg t]
  nlinarith [norm_nonneg (ozawaSurface t z), abs_nonneg t]

/-- **Theorem `\ref{theo}` (`main.tex:486-501`)**: the Ozawa solution determines a `t`-parameter
family of surfaces in `ℝ³ ⊂ ℝ⁴` given explicitly by
`w_1 = x^1 + i x^2 = i t^2 z / (t^2 + |z|^2) = i t (z / t) / (1 + |z / t|^2)` and
`w_2 = x^3 + i x^4 = -t^3 / (t^2 + |z|^2) = (i t / z) w_1` in the hyperplane `x^4 = 0`, forming
spheres `(x^1)^2 + (x^2)^2 + (x^3 + t/2)^2 = (t/2)^2` that shrink to the origin as `t → 0` both
coordinatewise and uniformly in `z`. -/
theorem ozawa_surface_theorem (t : ℝ) (z : ℂ) :
    ((ozawaSurface t z 0 : ℂ) + I * (ozawaSurface t z 1 : ℂ) =
      I * (t : ℂ) ^ 2 * z / ((t ^ 2 + ‖z‖ ^ 2 : ℝ) : ℂ) ∧
    (t ≠ 0 → (ozawaSurface t z 0 : ℂ) + I * (ozawaSurface t z 1 : ℂ) =
      I * (t : ℂ) * ((z / (t : ℂ)) / ((1 + ‖z / (t : ℂ)‖ ^ 2 : ℝ) : ℂ)))) ∧
    ((ozawaSurface t z 2 : ℂ) + I * (ozawaSurface t z 3 : ℂ) =
      ((-t ^ 3 / (t ^ 2 + ‖z‖ ^ 2) : ℝ) : ℂ) ∧
    (z ≠ 0 → (ozawaSurface t z 2 : ℂ) + I * (ozawaSurface t z 3 : ℂ) =
      (I * (t : ℂ) / z) * ((ozawaSurface t z 0 : ℂ) + I * (ozawaSurface t z 1 : ℂ)))) ∧
    ozawaSurface t z 3 = 0 ∧
    (ozawaSurface t z 0) ^ 2 + (ozawaSurface t z 1) ^ 2 + (ozawaSurface t z 2 + t / 2) ^ 2 =
      (t / 2) ^ 2 ∧
    (z ≠ 0 →
      Filter.Tendsto (fun s ↦ ozawaSurface s z 0) (nhds 0) (nhds 0) ∧
      Filter.Tendsto (fun s ↦ ozawaSurface s z 1) (nhds 0) (nhds 0) ∧
      Filter.Tendsto (fun s ↦ ozawaSurface s z 2) (nhds 0) (nhds 0)) ∧
    (z = 0 →
      ozawaSurface t 0 0 = 0 ∧ ozawaSurface t 0 1 = 0 ∧ ozawaSurface t 0 2 = -t ∧
      Filter.Tendsto (fun s ↦ ozawaSurface s 0 2) (nhds 0) (nhds 0)) ∧
    (‖ozawaSurface t z‖ ≤ |t| ∧
      Filter.Tendsto (fun s ↦ ozawaSurface s z) (nhds 0) (nhds 0)) := by
  refine ⟨⟨ozawaSurface_w₁ t z, fun ht ↦ ozawaSurface_w₁_rescaled ht z⟩,
    ⟨ozawaSurface_w₂ t z, fun hz ↦ ozawaSurface_w₂_eq_mul_w₁ t hz⟩,
    ozawaSurface_three t z, ozawaSurface_sphere t z, ?_, ?_, ?_⟩
  · intro hz
    have hden0 : 0 ^ 2 + ‖z‖ ^ 2 ≠ 0 := by
      have hz2 : 0 < ‖z‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hz)
      linarith
    have hden0C : ((0 ^ 2 + ‖z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden0
    have hw₁_cont : ContinuousAt
        (fun s : ℝ ↦ I * (s : ℂ) ^ 2 * z / ((s ^ 2 + ‖z‖ ^ 2 : ℝ) : ℂ)) 0 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) hden0C
    have hx₀ : Filter.Tendsto (fun s ↦ ozawaSurface s z 0) (nhds 0) (nhds 0) := by
      simpa [ozawaSurface_zero, Function.comp_def] using
        (Complex.continuous_re.continuousAt.comp hw₁_cont).tendsto
    have hx₁ : Filter.Tendsto (fun s ↦ ozawaSurface s z 1) (nhds 0) (nhds 0) := by
      simpa [ozawaSurface_one, Function.comp_def] using
        (Complex.continuous_im.continuousAt.comp hw₁_cont).tendsto
    have hx₂_cont : ContinuousAt (fun s : ℝ ↦ -s ^ 3 / (s ^ 2 + ‖z‖ ^ 2)) 0 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) hden0
    have hx₂ : Filter.Tendsto (fun s ↦ ozawaSurface s z 2) (nhds 0) (nhds 0) := by
      simpa [ozawaSurface_two] using hx₂_cont.tendsto
    exact ⟨hx₀, hx₁, hx₂⟩
  · intro hz
    subst hz
    refine ⟨by simp, by simp, ?_, ?_⟩
    · simp only [ozawaSurface_two, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, add_zero]
      by_cases ht : t = 0
      · subst ht
        simp
      · field_simp [ht]
    · have heq : (fun s : ℝ ↦ ozawaSurface s 0 2) = fun s : ℝ ↦ -s := by
        ext s
        simp only [ozawaSurface_two, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, add_zero]
        by_cases hs : s = 0
        · subst hs
          simp
        · field_simp [hs]
      rw [heq]
      simpa using (continuous_neg.tendsto (0 : ℝ))
  · refine ⟨ozawaSurface_norm_le t z, ?_⟩
    exact squeeze_zero_norm (fun s ↦ ozawaSurface_norm_le s z)
      (continuous_abs.tendsto' 0 0 abs_zero)

end Papers.arxiv_2505_12841
