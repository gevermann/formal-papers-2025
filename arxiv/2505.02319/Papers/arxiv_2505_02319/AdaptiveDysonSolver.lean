module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael F. Herbst, Bonan Sun, "Efficient
   Krylov Methods for Linear Response in Plane-Wave Electronic Structure Calculations",
   arXiv:2505.02319, https://arxiv.org/abs/2505.02319, DOI: https://doi.org/10.1137/25m1759033.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.InexactGMRES
public import Papers.arxiv_2505_02319.SternheimerError

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Adaptive Inexact GMRES Solver and Safeguards for the Discretized Dyson Equation

Formalizes the adaptive Sternheimer conjugate-gradient tolerance prefactors, inexact Arnoldi
perturbation bridges, Dyson true-residual perturbation bounds, adaptive inexact GMRES convergence
guarantees under general and equal `(1/3, 1/(3m), 1/3)` error budgets, and on-the-fly
singular-value safeguards and overestimate restarts for Michael F. Herbst and Bonan Sun,
*Efficient Krylov methods for linear response in plane-wave electronic structure calculations*
(`arXiv:2505.02319`, DOI: `10.1137/25m1759033`), under standard Lean axioms.

## Main declarations

- **Dyson bound prefactor & matvec budget**: `dysonBoundPrefactor`, `dysonBoundPrefactor_def`,
  `dysonBoundPrefactor_zero_vol`, `dysonBoundPrefactor_zero_occ`,
  `dysonBoundPrefactor_zero_kernel`, `dysonBoundPrefactor_zero_vec`,
  `dysonBoundPrefactor_nonneg`, `dysonBoundPrefactor_pos`,
  `dielectricAdjoint_and_inexact_eq_of_ker`,
  `norm_dielectricAdjoint_sub_inexact_le_of_dysonBoundPrefactor`.
- **Inexact Arnoldi bridge & adaptive Dyson accuracy**: `dyson_initial_residual_sub_eq`,
  `isInexactArnoldi_dielectricAdjointMatrix`, `norm_dyson_residual_le_of_inexactArnoldi`,
  `norm_dyson_residual_le_of_general_split`, `norm_dyson_residual_le_of_inexact_gmres`,
  `norm_dyson_residual_le_of_inexact_gmres_bound`.
- **Singular-value safeguard & overestimate restart**: `norm_dyson_residual_le_of_safeguard`,
  `dyson_overestimate_restart_safeguard`.

## Source correspondence

- `maintext_arxiv.tex` (`arXiv:2505.02319`):
  - Section 3.2, lines 914–1028: Dyson true-residual perturbation bound,
    adaptive inexact GMRES(`m`) with running singular-value lower-bound estimate `s`, termination
    safeguard `s ≤ σ_i(H_i)`, overestimate restart `(x_0, s) ↦ (x_i, σ_i(H_i))`, and general vs.
    equal `(1/3, 1/(3m), 1/3)` error-budget distributions.
  - Section 3.2, lines
    1120–1142: orbital-wise Sternheimer conjugate-gradient tolerance prefactor `C_{i,n}` and main
    convergence guarantee `‖r_m‖ ≤ τ` for the discretized Dyson equation `E δρ = δρ_0`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_02319

open scoped Matrix InnerProductSpace Matrix.Norms.L2Operator ComplexOrder

/-! ### 1. Dyson Bound Prefactor and Single-Step Inexact Matvec Budget -/

section DysonPrefactor
variable {Ng Nb Nocc Nunocc : ℕ}

/-- Orbital-wise Sternheimer conjugate-gradient tolerance prefactor
`√Ωvol * (ε_next - ε_occ n) / (2 * f n * ‖K v‖ * ‖F⁻¹ Φ‖_{2,∞} * √(Ng * Nocc))` scaling a target
inexact dielectric adjoint matvec accuracy at vector `v` into per-band inner tolerances. -/
noncomputable def dysonBoundPrefactor (Ωvol : ℝ) (W : Matrix (Fin Ng) (Fin Ng) ℂ)
    (Z : Matrix (Fin Ng) (Fin Nb) ℂ) (Φ : Matrix (Fin Nb) (Fin Nocc) ℂ)
    (f ε_occ : Fin Nocc → ℝ) (ε_next : ℝ) (K : Matrix (Fin Ng) (Fin Ng) ℝ)
    (v : EuclideanSpace ℝ (Fin Ng)) (n : Fin Nocc) : ℝ :=
  Real.sqrt Ωvol * (ε_next - ε_occ n) /
    (2 * f n * ‖K.toEuclideanLin v‖ *
      (planeWaveInverse Ωvol W Z * Φ).maxRowEuclideanNorm *
      Real.sqrt ((Ng : ℝ) * (Nocc : ℝ)))

/-- Definitional expansion of `dysonBoundPrefactor`. -/
theorem dysonBoundPrefactor_def (Ωvol : ℝ) (W : Matrix (Fin Ng) (Fin Ng) ℂ)
    (Z : Matrix (Fin Ng) (Fin Nb) ℂ) (Φ : Matrix (Fin Nb) (Fin Nocc) ℂ)
    (f ε_occ : Fin Nocc → ℝ) (ε_next : ℝ) (K : Matrix (Fin Ng) (Fin Ng) ℝ)
    (v : EuclideanSpace ℝ (Fin Ng)) (n : Fin Nocc) :
    dysonBoundPrefactor Ωvol W Z Φ f ε_occ ε_next K v n =
      Real.sqrt Ωvol * (ε_next - ε_occ n) /
        (2 * f n * ‖K.toEuclideanLin v‖ *
          (planeWaveInverse Ωvol W Z * Φ).maxRowEuclideanNorm *
          Real.sqrt ((Ng : ℝ) * (Nocc : ℝ))) := by rfl

/-- At zero cell volume `Ωvol = 0`, `dysonBoundPrefactor` vanishes. -/
@[simp, grind =] theorem dysonBoundPrefactor_zero_vol (W : Matrix (Fin Ng) (Fin Ng) ℂ)
    (Z : Matrix (Fin Ng) (Fin Nb) ℂ) (Φ : Matrix (Fin Nb) (Fin Nocc) ℂ)
    (f ε_occ : Fin Nocc → ℝ) (ε_next : ℝ) (K : Matrix (Fin Ng) (Fin Ng) ℝ)
    (v : EuclideanSpace ℝ (Fin Ng)) (n : Fin Nocc) :
    dysonBoundPrefactor 0 W Z Φ f ε_occ ε_next K v n = 0 := by
  simp [dysonBoundPrefactor_def]

/-- At zero occupation profile `f = 0`, `dysonBoundPrefactor` vanishes. -/
@[simp, grind =] theorem dysonBoundPrefactor_zero_occ (Ωvol : ℝ)
    (W : Matrix (Fin Ng) (Fin Ng) ℂ) (Z : Matrix (Fin Ng) (Fin Nb) ℂ)
    (Φ : Matrix (Fin Nb) (Fin Nocc) ℂ) (ε_occ : Fin Nocc → ℝ) (ε_next : ℝ)
    (K : Matrix (Fin Ng) (Fin Ng) ℝ) (v : EuclideanSpace ℝ (Fin Ng)) (n : Fin Nocc) :
    dysonBoundPrefactor Ωvol W Z Φ 0 ε_occ ε_next K v n = 0 := by
  simp [dysonBoundPrefactor_def]

/-- For the zero interaction kernel `K = 0`, `dysonBoundPrefactor` vanishes. -/
@[simp, grind =] theorem dysonBoundPrefactor_zero_kernel (Ωvol : ℝ)
    (W : Matrix (Fin Ng) (Fin Ng) ℂ) (Z : Matrix (Fin Ng) (Fin Nb) ℂ)
    (Φ : Matrix (Fin Nb) (Fin Nocc) ℂ) (f ε_occ : Fin Nocc → ℝ) (ε_next : ℝ)
    (v : EuclideanSpace ℝ (Fin Ng)) (n : Fin Nocc) :
    dysonBoundPrefactor Ωvol W Z Φ f ε_occ ε_next 0 v n = 0 := by
  simp [dysonBoundPrefactor_def]

/-- At the zero input vector `v = 0`, `dysonBoundPrefactor` vanishes. -/
@[simp, grind =] theorem dysonBoundPrefactor_zero_vec (Ωvol : ℝ)
    (W : Matrix (Fin Ng) (Fin Ng) ℂ) (Z : Matrix (Fin Ng) (Fin Nb) ℂ)
    (Φ : Matrix (Fin Nb) (Fin Nocc) ℂ) (f ε_occ : Fin Nocc → ℝ) (ε_next : ℝ)
    (K : Matrix (Fin Ng) (Fin Ng) ℝ) (n : Fin Nocc) :
    dysonBoundPrefactor Ωvol W Z Φ f ε_occ ε_next K 0 n = 0 := by
  simp [dysonBoundPrefactor_def]

/-- Nonnegativity of `dysonBoundPrefactor` whenever `0 ≤ f n` and `ε_occ n ≤ ε_next`. -/
theorem dysonBoundPrefactor_nonneg (Ωvol : ℝ) (W : Matrix (Fin Ng) (Fin Ng) ℂ)
    (Z : Matrix (Fin Ng) (Fin Nb) ℂ) (Φ : Matrix (Fin Nb) (Fin Nocc) ℂ)
    {f ε_occ : Fin Nocc → ℝ} {ε_next : ℝ} (K : Matrix (Fin Ng) (Fin Ng) ℝ)
    (v : EuclideanSpace ℝ (Fin Ng)) {n : Fin Nocc} (hf : 0 ≤ f n) (hle : ε_occ n ≤ ε_next) :
    0 ≤ dysonBoundPrefactor Ωvol W Z Φ f ε_occ ε_next K v n := by
  rw [dysonBoundPrefactor_def]
  exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr hle))
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hf) (norm_nonneg _))
      (planeWaveInverse Ωvol W Z * Φ).maxRowEuclideanNorm_nonneg) (Real.sqrt_nonneg _))

/-- Strict positivity of `dysonBoundPrefactor` under positive cell volume `0 < Ωvol`, unitary `W`,
orthonormal-column `Z` and `Φ`, positive occupation `0 < f n`, spectral gap `ε_occ n < ε_next`,
and active kernel perturbation `K.toEuclideanLin v ≠ 0`. -/
theorem dysonBoundPrefactor_pos [NeZero Ng] [NeZero Nocc] {Ωvol : ℝ} (hΩ : 0 < Ωvol)
    {W : Matrix (Fin Ng) (Fin Ng) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin Ng) ℂ)
    {Z : Matrix (Fin Ng) (Fin Nb) ℂ} (hZ : Z.IsUnitaryCols)
    {Φ : Matrix (Fin Nb) (Fin Nocc) ℂ} (hΦ : Φ.IsUnitaryCols)
    {f ε_occ : Fin Nocc → ℝ} {ε_next : ℝ} {K : Matrix (Fin Ng) (Fin Ng) ℝ}
    {v : EuclideanSpace ℝ (Fin Ng)} {n : Fin Nocc} (hf : 0 < f n) (hlt : ε_occ n < ε_next)
    (hKv : K.toEuclideanLin v ≠ 0) :
    0 < dysonBoundPrefactor Ωvol W Z Φ f ε_occ ε_next K v n := by
  have hM : 0 < (planeWaveInverse Ωvol W Z * Φ).maxRowEuclideanNorm :=
    maxRowEuclideanNorm_planeWaveInverse_mul_pos hΩ (NeZero.pos Nocc) hW hZ hΦ
  have hN : 0 < Real.sqrt ((Ng : ℝ) * (Nocc : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (NeZero.pos Ng))
      (Nat.cast_pos.mpr (NeZero.pos Nocc)))
  have hkv : 0 < ‖K.toEuclideanLin v‖ := norm_pos_iff.mpr hKv
  have hgap : 0 < ε_next - ε_occ n := sub_pos.mpr hlt
  have hS : 0 < Real.sqrt Ωvol := Real.sqrt_pos.mpr hΩ
  rw [dysonBoundPrefactor_def]
  positivity

/-- When `K.toEuclideanLin v = 0`, both the exact discretized dielectric adjoint and its inexact
matrix-free counterpart evaluate identically to `v` regardless of `δφQ_approx`. -/
theorem dielectricAdjoint_and_inexact_eq_of_ker (Ωvol : ℝ) (W : Matrix (Fin Ng) (Fin Ng) ℂ)
    (Z : Matrix (Fin Ng) (Fin Nb) ℂ) (Φ : Matrix (Fin Nb) (Fin Nocc) ℂ)
    (Hρ : Matrix (Fin Nb) (Fin Nb) ℂ) (f fDeriv ε_occ : Fin Nocc → ℝ)
    {K : Matrix (Fin Ng) (Fin Ng) ℝ} {v : EuclideanSpace ℝ (Fin Ng)}
    (hKv : K.toEuclideanLin v = 0) (δφQ_approx : Fin Nocc → EuclideanSpace ℂ (Fin Nb)) :
    (dielectricAdjointMatrix Ωvol W Z Φ Hρ f fDeriv ε_occ K).toEuclideanLin v = v ∧
      inexactDielectricAdjointApply Ωvol W Z Φ f fDeriv ε_occ K δφQ_approx v = v := by
  refine ⟨?_, ?_⟩
  · rw [toEuclideanLin_dielectricAdjointMatrix_eq_rescaled, dielectricAdjointRescaled_def, hKv,
      norm_zero, zero_smul, sub_zero]
  · rw [inexactDielectricAdjointApply_def]
    dsimp only
    rw [hKv, norm_zero, zero_smul, sub_zero]

/-- Single-matvec error budget guarantee: if each occupied-band Sternheimer residual satisfies
`‖b_n - A_n δφQ_approx_n‖ ≤ τcg n` and `τcg n ≤ dysonBoundPrefactor ... n * δ` whenever
`K.toEuclideanLin v ≠ 0`, then the inexact dielectric adjoint evaluation error is bounded by `δ`. -/
theorem norm_dielectricAdjoint_sub_inexact_le_of_dysonBoundPrefactor [NeZero Ng] [NeZero Nocc]
    {Ωvol : ℝ} (hΩ : 0 < Ωvol) {W : Matrix (Fin Ng) (Fin Ng) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin Ng) ℂ) {Z : Matrix (Fin Ng) (Fin Nb) ℂ}
    (hZ : Z.IsUnitaryCols) {Φ : Matrix (Fin Nb) (Fin Nocc) ℂ} (hΦ : Φ.IsUnitaryCols)
    {Φ_perp : Matrix (Fin Nb) (Fin Nunocc) ℂ} (hΦ_perp : Φ_perp.IsUnitaryCols)
    (hpart : occupiedProj Φ + occupiedProj Φ_perp = 1) {Hρ : Matrix (Fin Nb) (Fin Nb) ℂ}
    {ε_unocc : Fin Nunocc → ℝ}
    (hH_perp : Hρ * Φ_perp = Φ_perp * Matrix.diagonal (fun j ↦ (ε_unocc j : ℂ)))
    {f fDeriv ε_occ τcg : Fin Nocc → ℝ} (hf : ∀ n : Fin Nocc, 0 < f n)
    {ε_next : ℝ} (hlt : ∀ n : Fin Nocc, ε_occ n < ε_next)
    (hle : ∀ j : Fin Nunocc, ε_next ≤ ε_unocc j) {δ : ℝ} (hδ : 0 ≤ δ)
    (K : Matrix (Fin Ng) (Fin Ng) ℝ) (v : EuclideanSpace ℝ (Fin Ng))
    {δφQ_approx : Fin Nocc → EuclideanSpace ℂ (Fin Nb)}
    (hQ_approx : ∀ n : Fin Nocc, (unoccupiedProj Φ).toEuclideanLin (δφQ_approx n) = δφQ_approx n)
    (hres : ∀ n : Fin Nocc, K.toEuclideanLin v ≠ 0 →
      ‖rescaledSternheimerRHS Ωvol W Z Φ K v n -
        (sternheimerMatrix Φ Hρ (ε_occ n)).toEuclideanLin (δφQ_approx n)‖ ≤ τcg n)
    (hτcg : ∀ n : Fin Nocc, K.toEuclideanLin v ≠ 0 →
      τcg n ≤ dysonBoundPrefactor Ωvol W Z Φ f ε_occ ε_next K v n * δ) :
    ‖(dielectricAdjointMatrix Ωvol W Z Φ Hρ f fDeriv ε_occ K).toEuclideanLin v -
        inexactDielectricAdjointApply Ωvol W Z Φ f fDeriv ε_occ K δφQ_approx v‖ ≤ δ := by
  by_cases hKv : K.toEuclideanLin v = 0
  · obtain ⟨hE, hInex⟩ := dielectricAdjoint_and_inexact_eq_of_ker Ωvol W Z Φ Hρ f fDeriv ε_occ
      hKv δφQ_approx
    rw [hE, hInex, sub_self, norm_zero]
    exact hδ
  · let M := (planeWaveInverse Ωvol W Z * Φ).maxRowEuclideanNorm
    let R := Real.sqrt ((Ng : ℝ) * (Nocc : ℝ))
    let S := Real.sqrt Ωvol
    let kv := ‖K.toEuclideanLin v‖
    have hM_pos : 0 < M :=
      maxRowEuclideanNorm_planeWaveInverse_mul_pos hΩ (NeZero.pos Nocc) hW hZ hΦ
    have hR_pos : 0 < R := Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (NeZero.pos Ng))
      (Nat.cast_pos.mpr (NeZero.pos Nocc)))
    have hS_pos : 0 < S := Real.sqrt_pos.mpr hΩ
    have hkv_pos : 0 < kv := norm_pos_iff.mpr hKv
    have hsup : Finset.univ.sup' Finset.univ_nonempty
        (fun n ↦ (f n / (ε_next - ε_occ n)) * τcg n) ≤ (S / (2 * kv * M * R)) * δ := by
      refine Finset.sup'_le _ _ fun n _ ↦ ?_
      have hgap : 0 < ε_next - ε_occ n := sub_pos.mpr (hlt n)
      have hfn : 0 < f n := hf n
      calc (f n / (ε_next - ε_occ n)) * τcg n
          ≤ (f n / (ε_next - ε_occ n)) *
              (dysonBoundPrefactor Ωvol W Z Φ f ε_occ ε_next K v n * δ) :=
            mul_le_mul_of_nonneg_left (hτcg n hKv) (div_nonneg hfn.le hgap.le)
        _ = (S / (2 * kv * M * R)) * δ := by
            rw [dysonBoundPrefactor_def]
            change (f n / (ε_next - ε_occ n)) * ((S * (ε_next - ε_occ n) /
              (2 * f n * kv * M * R)) * δ) = (S / (2 * kv * M * R)) * δ
            have hfn_ne : f n ≠ 0 := hfn.ne'
            have hgap_ne : ε_next - ε_occ n ≠ 0 := hgap.ne'
            have hkv_ne : kv ≠ 0 := hkv_pos.ne'
            have hM_ne : M ≠ 0 := hM_pos.ne'
            have hR_ne : R ≠ 0 := hR_pos.ne'
            field_simp
    calc ‖(dielectricAdjointMatrix Ωvol W Z Φ Hρ f fDeriv ε_occ K).toEuclideanLin v -
            inexactDielectricAdjointApply Ωvol W Z Φ f fDeriv ε_occ K δφQ_approx v‖
        ≤ 2 * kv * M * (R / S) * Finset.univ.sup' Finset.univ_nonempty
            (fun n ↦ (f n / (ε_next - ε_occ n)) * τcg n) :=
          norm_dielectricAdjoint_sub_inexact_le hΩ hW hZ hΦ_perp hpart hH_perp
            (fun n ↦ (hf n).le) hlt hle K v hQ_approx hres
      _ ≤ 2 * kv * M * (R / S) * ((S / (2 * kv * M * R)) * δ) :=
          mul_le_mul_of_nonneg_left hsup (by positivity)
      _ = δ := by
          have hkv_ne : kv ≠ 0 := hkv_pos.ne'
          have hM_ne : M ≠ 0 := hM_pos.ne'
          have hR_ne : R ≠ 0 := hR_pos.ne'
          have hS_ne : S ≠ 0 := hS_pos.ne'
          field_simp

end DysonPrefactor

/-! ### 2. Inexact Arnoldi Bridge and Adaptive GMRES Convergence for the Dyson Equation -/

section InexactDysonGMRES
variable {Ng Nb Nocc Nunocc m : ℕ}

/-- Initial-residual perturbation decomposition for the discretized Dyson equation: defining
`e₀ = inexactDielectricAdjointApply ... δφQ₀ x₀ - E_mat.toEuclideanLin x₀`, the perturbed initial
residual `(δρ₀ - E_mat x₀) - e₀` equals `δρ₀ - inexactDielectricAdjointApply ... δφQ₀ x₀`. -/
theorem dyson_initial_residual_sub_eq (Ωvol : ℝ) (W : Matrix (Fin Ng) (Fin Ng) ℂ)
    (Z : Matrix (Fin Ng) (Fin Nb) ℂ) (Φ : Matrix (Fin Nb) (Fin Nocc) ℂ)
    (Hρ : Matrix (Fin Nb) (Fin Nb) ℂ) (f fDeriv ε_occ : Fin Nocc → ℝ)
    (K : Matrix (Fin Ng) (Fin Ng) ℝ) (δρ₀ x₀ : EuclideanSpace ℝ (Fin Ng))
    (δφQ₀ : Fin Nocc → EuclideanSpace ℂ (Fin Nb)) :
    let E_mat := dielectricAdjointMatrix Ωvol W Z Φ Hρ f fDeriv ε_occ K
    let e₀ := inexactDielectricAdjointApply Ωvol W Z Φ f fDeriv ε_occ K δφQ₀ x₀ -
      E_mat.toEuclideanLin x₀
    (δρ₀ - E_mat.toEuclideanLin x₀) - e₀ =
      δρ₀ - inexactDielectricAdjointApply Ωvol W Z Φ f fDeriv ε_occ K δφQ₀ x₀ := by
  intro E_mat e₀
  dsimp only [e₀]
  abel

/-- Inexact Arnoldi decomposition induced by `m` steps of the matrix-free inexact dielectric
adjoint operator on an orthonormal basis `V` with upper-Hessenberg coefficients `H`. -/
theorem isInexactArnoldi_dielectricAdjointMatrix (Ωvol : ℝ) (W : Matrix (Fin Ng) (Fin Ng) ℂ)
    (Z : Matrix (Fin Ng) (Fin Nb) ℂ) (Φ : Matrix (Fin Nb) (Fin Nocc) ℂ)
    (Hρ : Matrix (Fin Nb) (Fin Nb) ℂ) (f fDeriv ε_occ : Fin Nocc → ℝ)
    (K : Matrix (Fin Ng) (Fin Ng) ℝ) {V : Matrix (Fin Ng) (Fin (m + 1)) ℝ}
    {H : Matrix (Fin (m + 1)) (Fin m) ℝ} (hV : V.IsUnitaryCols) (hH : H.IsRectUpperHessenberg)
    {δφQ : Fin m → Fin Nocc → EuclideanSpace ℂ (Fin Nb)}
    (harnoldi : ∀ j : Fin m,
      inexactDielectricAdjointApply Ωvol W Z Φ f fDeriv ε_occ K (δφQ j)
        (WithLp.toLp 2 fun r ↦ V r j.castSucc) =
      V.toEuclideanLin (WithLp.toLp 2 fun r ↦ H r j)) :
    let E_mat := dielectricAdjointMatrix Ωvol W Z Φ Hρ f fDeriv ε_occ K
    let F : Matrix (Fin Ng) (Fin m) ℝ := Matrix.of fun r j ↦
      (inexactDielectricAdjointApply Ωvol W Z Φ f fDeriv ε_occ K (δφQ j)
        (WithLp.toLp 2 fun s ↦ V s j.castSucc)).ofLp r -
      (E_mat *ᵥ fun s ↦ V s j.castSucc) r
    E_mat.IsInexactSquareArnoldi F V H := by
  intro E_mat F
  exact Matrix.IsInexactSquareArnoldi.of_inexactMatvec hV hH fun j ↦
    congr_arg (WithLp.ofLp (p := 2)) (harnoldi j)

/-- Dyson-equation true-residual perturbation bound:
`‖δρ₀ - E x_m‖ ≤ ‖(E_tilde^(0) - E) x₀‖ + ‖gmresEstResidual H β‖ +
∑ j, ‖(E_tilde^(j) - E) v_j‖ * ‖fgmresCoeff H β j‖`. -/
theorem norm_dyson_residual_le_of_inexactArnoldi (Ωvol : ℝ) (W : Matrix (Fin Ng) (Fin Ng) ℂ)
    (Z : Matrix (Fin Ng) (Fin Nb) ℂ) (Φ : Matrix (Fin Nb) (Fin Nocc) ℂ)
    (Hρ : Matrix (Fin Nb) (Fin Nb) ℂ) (f fDeriv ε_occ : Fin Nocc → ℝ)
    (K : Matrix (Fin Ng) (Fin Ng) ℝ) {δρ₀ x₀ : EuclideanSpace ℝ (Fin Ng)} {β : ℝ}
    {V : Matrix (Fin Ng) (Fin (m + 1)) ℝ} {H : Matrix (Fin (m + 1)) (Fin m) ℝ}
    (hV : V.IsUnitaryCols) (hH : H.IsRectUpperHessenberg)
    {δφQ₀ : Fin Nocc → EuclideanSpace ℂ (Fin Nb)}
    {δφQ : Fin m → Fin Nocc → EuclideanSpace ℂ (Fin Nb)}
    (hres₀ : δρ₀ - inexactDielectricAdjointApply Ωvol W Z Φ f fDeriv ε_occ K δφQ₀ x₀ =
      β • V.toEuclideanLin (EuclideanSpace.single 0 1))
    (harnoldi : ∀ j : Fin m,
      inexactDielectricAdjointApply Ωvol W Z Φ f fDeriv ε_occ K (δφQ j)
        (WithLp.toLp 2 fun r ↦ V r j.castSucc) =
      V.toEuclideanLin (WithLp.toLp 2 fun r ↦ H r j)) :
    let E_mat := dielectricAdjointMatrix Ωvol W Z Φ Hρ f fDeriv ε_occ K
    ‖E_mat.linearResidual δρ₀ (Matrix.fgmresUpdate x₀ V.firstCols H β)‖ ≤
      ‖inexactDielectricAdjointApply Ωvol W Z Φ f fDeriv ε_occ K δφQ₀ x₀ -
          E_mat.toEuclideanLin x₀‖ +
        ‖Matrix.gmresEstResidual H β‖ +
        ∑ j : Fin m,
          ‖inexactDielectricAdjointApply Ωvol W Z Φ f fDeriv ε_occ K (δφQ j)
              (WithLp.toLp 2 fun r ↦ V r j.castSucc) -
            E_mat.toEuclideanLin (WithLp.toLp 2 fun r ↦ V r j.castSucc)‖ *
          ‖Matrix.fgmresCoeff H β j‖ := by
  intro E_mat
  have hinex := isInexactArnoldi_dielectricAdjointMatrix Ωvol W Z Φ Hρ f fDeriv ε_occ K hV hH
    harnoldi
  have hres₀' : (δρ₀ - E_mat.toEuclideanLin x₀) -
      (inexactDielectricAdjointApply Ωvol W Z Φ f fDeriv ε_occ K δφQ₀ x₀ -
        E_mat.toEuclideanLin x₀) =
      β • V.toEuclideanLin (EuclideanSpace.single 0 1) := by
    rw [dyson_initial_residual_sub_eq, hres₀]
  exact hinex.norm_linearResidual_fgmresUpdate_le hres₀'

/-- General adaptive error-split convergence guarantee for inexact GMRES applied to the discretized
Dyson equation `E δρ = δρ₀`: for nonnegative budget weights satisfying `c₀ + ∑ j, c j + c_end ≤ 1`
and `0 < H.minSingularValue`, bounding the initial, step-`j`, and final estimated residuals via
`dysonBoundPrefactor` guarantees `‖δρ₀ - E x_m‖ ≤ τ`. -/
theorem norm_dyson_residual_le_of_general_split [NeZero Ng] [NeZero Nocc]
    {Ωvol : ℝ} (hΩ : 0 < Ωvol) {W : Matrix (Fin Ng) (Fin Ng) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin Ng) ℂ) {Z : Matrix (Fin Ng) (Fin Nb) ℂ}
    (hZ : Z.IsUnitaryCols) {Φ : Matrix (Fin Nb) (Fin Nocc) ℂ} (hΦ : Φ.IsUnitaryCols)
    {Φ_perp : Matrix (Fin Nb) (Fin Nunocc) ℂ} (hΦ_perp : Φ_perp.IsUnitaryCols)
    (hpart : occupiedProj Φ + occupiedProj Φ_perp = 1) {Hρ : Matrix (Fin Nb) (Fin Nb) ℂ}
    {ε_unocc : Fin Nunocc → ℝ}
    (hH_perp : Hρ * Φ_perp = Φ_perp * Matrix.diagonal (fun j ↦ (ε_unocc j : ℂ)))
    {f fDeriv ε_occ : Fin Nocc → ℝ} (hf : ∀ n : Fin Nocc, 0 < f n)
    {ε_next : ℝ} (hlt : ∀ n : Fin Nocc, ε_occ n < ε_next)
    (hle : ∀ j : Fin Nunocc, ε_next ≤ ε_unocc j)
    {K : Matrix (Fin Ng) (Fin Ng) ℝ} {δρ₀ x₀ : EuclideanSpace ℝ (Fin Ng)} {β : ℝ}
    {V : Matrix (Fin Ng) (Fin (m + 1)) ℝ} {H : Matrix (Fin (m + 1)) (Fin m) ℝ}
    (hV : V.IsUnitaryCols) (hH : H.IsRectUpperHessenberg) (hσ : 0 < H.minSingularValue)
    {δφQ₀ : Fin Nocc → EuclideanSpace ℂ (Fin Nb)}
    {δφQ : Fin m → Fin Nocc → EuclideanSpace ℂ (Fin Nb)}
    (hres₀ : δρ₀ - inexactDielectricAdjointApply Ωvol W Z Φ f fDeriv ε_occ K δφQ₀ x₀ =
      β • V.toEuclideanLin (EuclideanSpace.single 0 1))
    (harnoldi : ∀ j : Fin m,
      inexactDielectricAdjointApply Ωvol W Z Φ f fDeriv ε_occ K (δφQ j)
        (WithLp.toLp 2 fun r ↦ V r j.castSucc) =
      V.toEuclideanLin (WithLp.toLp 2 fun r ↦ H r j))
    {τ c₀ c_end : ℝ} {c : Fin m → ℝ} (hτ : 0 ≤ τ) (hc₀ : 0 ≤ c₀) (hc : ∀ j : Fin m, 0 ≤ c j)
    (hsum : c₀ + (∑ j : Fin m, c j) + c_end ≤ 1)
    {τcg₀ : Fin Nocc → ℝ} {τcg : Fin m → Fin Nocc → ℝ}
    (hQ₀ : ∀ n : Fin Nocc, (unoccupiedProj Φ).toEuclideanLin (δφQ₀ n) = δφQ₀ n)
    (hcg₀ : ∀ n : Fin Nocc, K.toEuclideanLin x₀ ≠ 0 →
      ‖rescaledSternheimerRHS Ωvol W Z Φ K x₀ n -
        (sternheimerMatrix Φ Hρ (ε_occ n)).toEuclideanLin (δφQ₀ n)‖ ≤ τcg₀ n)
    (hτ₀ : ∀ n : Fin Nocc, K.toEuclideanLin x₀ ≠ 0 →
      τcg₀ n ≤ dysonBoundPrefactor Ωvol W Z Φ f ε_occ ε_next K x₀ n * (c₀ * τ))
    (hQ : ∀ (j : Fin m) (n : Fin Nocc), (unoccupiedProj Φ).toEuclideanLin (δφQ j n) = δφQ j n)
    (hcg : ∀ (j : Fin m) (n : Fin Nocc),
      K.toEuclideanLin (WithLp.toLp 2 fun r ↦ V r j.castSucc) ≠ 0 →
      ‖rescaledSternheimerRHS Ωvol W Z Φ K (WithLp.toLp 2 fun r ↦ V r j.castSucc) n -
        (sternheimerMatrix Φ Hρ (ε_occ n)).toEuclideanLin (δφQ j n)‖ ≤ τcg j n)
    (hτcg : ∀ (j : Fin m) (n : Fin Nocc),
      K.toEuclideanLin (WithLp.toLp 2 fun r ↦ V r j.castSucc) ≠ 0 →
      Matrix.gmresEstResidual
        (H.submatrix (Fin.castLE (Nat.succ_le_succ j.isLt.le)) (Fin.castLE j.isLt.le)) β ≠ 0 →
      τcg j n ≤ dysonBoundPrefactor Ωvol W Z Φ f ε_occ ε_next K
          (WithLp.toLp 2 fun r ↦ V r j.castSucc) n *
        (c j * (H.minSingularValue / ‖Matrix.gmresEstResidual
          (H.submatrix (Fin.castLE (Nat.succ_le_succ j.isLt.le)) (Fin.castLE j.isLt.le)) β‖) * τ))
    (hend : ‖Matrix.gmresEstResidual H β‖ ≤ c_end * τ) :
    ‖(dielectricAdjointMatrix Ωvol W Z Φ Hρ f fDeriv ε_occ K).linearResidual δρ₀
        (Matrix.fgmresUpdate x₀ V.firstCols H β)‖ ≤ τ := by
  let E_mat := dielectricAdjointMatrix Ωvol W Z Φ Hρ f fDeriv ε_occ K
  let e₀ := inexactDielectricAdjointApply Ωvol W Z Φ f fDeriv ε_occ K δφQ₀ x₀ -
    E_mat.toEuclideanLin x₀
  have hinex := isInexactArnoldi_dielectricAdjointMatrix Ωvol W Z Φ Hρ f fDeriv ε_occ K hV hH
    harnoldi
  have hres₀' : (δρ₀ - E_mat.toEuclideanLin x₀) - e₀ =
      β • V.toEuclideanLin (EuclideanSpace.single 0 1) := by
    rw [dyson_initial_residual_sub_eq, hres₀]
  have he₀ : ‖e₀‖ ≤ c₀ * τ := by
    dsimp only [e₀, E_mat]
    rw [norm_sub_rev]
    exact norm_dielectricAdjoint_sub_inexact_le_of_dysonBoundPrefactor hΩ hW hZ hΦ hΦ_perp hpart
      hH_perp hf hlt hle (mul_nonneg hc₀ hτ) K x₀ hQ₀ hcg₀ hτ₀
  refine hinex.norm_linearResidual_le_of_adaptive hσ hres₀' hτ hc hsum he₀ (fun j hj ↦ ?_) hend
  let v_j : EuclideanSpace ℝ (Fin Ng) := WithLp.toLp 2 fun r ↦ V r j.castSucc
  have hcol : (WithLp.toLp 2 fun r ↦
      (inexactDielectricAdjointApply Ωvol W Z Φ f fDeriv ε_occ K (δφQ j) v_j).ofLp r -
        (E_mat *ᵥ fun s ↦ V s j.castSucc) r) =
      inexactDielectricAdjointApply Ωvol W Z Φ f fDeriv ε_occ K (δφQ j) v_j -
        E_mat.toEuclideanLin v_j := rfl
  change ‖WithLp.toLp 2 fun r ↦
      (inexactDielectricAdjointApply Ωvol W Z Φ f fDeriv ε_occ K (δφQ j) v_j).ofLp r -
        (E_mat *ᵥ fun s ↦ V s j.castSucc) r‖ ≤ _
  rw [hcol, norm_sub_rev]
  have hδj : 0 ≤ c j * (H.minSingularValue / ‖Matrix.gmresEstResidual
      (H.submatrix (Fin.castLE (Nat.succ_le_succ j.isLt.le)) (Fin.castLE j.isLt.le)) β‖) * τ :=
    mul_nonneg (mul_nonneg (hc j) (div_nonneg hσ.le (norm_nonneg _))) hτ
  exact norm_dielectricAdjoint_sub_inexact_le_of_dysonBoundPrefactor hΩ hW hZ hΦ hΦ_perp hpart
    hH_perp hf hlt hle hδj K v_j (hQ j) (hcg j) (fun n hKv ↦ hτcg j n hKv hj)

/-- Adaptive inexact GMRES convergence guarantee for the discretized Dyson equation under the equal
three-way error distribution `(1 / 3, 1 / (3 * m), 1 / 3)` (guarded at `K v ≠ 0` and nonzero
estimated GMRES residuals so `x₀ = 0` requires no degenerate zero tolerances). -/
theorem norm_dyson_residual_le_of_inexact_gmres [NeZero Ng] [NeZero Nocc]
    {Ωvol : ℝ} (hΩ : 0 < Ωvol) {W : Matrix (Fin Ng) (Fin Ng) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin Ng) ℂ) {Z : Matrix (Fin Ng) (Fin Nb) ℂ}
    (hZ : Z.IsUnitaryCols) {Φ : Matrix (Fin Nb) (Fin Nocc) ℂ} (hΦ : Φ.IsUnitaryCols)
    {Φ_perp : Matrix (Fin Nb) (Fin Nunocc) ℂ} (hΦ_perp : Φ_perp.IsUnitaryCols)
    (hpart : occupiedProj Φ + occupiedProj Φ_perp = 1) {Hρ : Matrix (Fin Nb) (Fin Nb) ℂ}
    {ε_unocc : Fin Nunocc → ℝ}
    (hH_perp : Hρ * Φ_perp = Φ_perp * Matrix.diagonal (fun j ↦ (ε_unocc j : ℂ)))
    {f fDeriv ε_occ : Fin Nocc → ℝ} (hf : ∀ n : Fin Nocc, 0 < f n)
    {ε_next : ℝ} (hlt : ∀ n : Fin Nocc, ε_occ n < ε_next)
    (hle : ∀ j : Fin Nunocc, ε_next ≤ ε_unocc j)
    {K : Matrix (Fin Ng) (Fin Ng) ℝ} {δρ₀ x₀ : EuclideanSpace ℝ (Fin Ng)} {β : ℝ}
    {V : Matrix (Fin Ng) (Fin (m + 1)) ℝ} {H : Matrix (Fin (m + 1)) (Fin m) ℝ}
    (hV : V.IsUnitaryCols) (hH : H.IsRectUpperHessenberg) (hσ : 0 < H.minSingularValue)
    {δφQ₀ : Fin Nocc → EuclideanSpace ℂ (Fin Nb)}
    {δφQ : Fin m → Fin Nocc → EuclideanSpace ℂ (Fin Nb)}
    (hres₀ : δρ₀ - inexactDielectricAdjointApply Ωvol W Z Φ f fDeriv ε_occ K δφQ₀ x₀ =
      β • V.toEuclideanLin (EuclideanSpace.single 0 1))
    (harnoldi : ∀ j : Fin m,
      inexactDielectricAdjointApply Ωvol W Z Φ f fDeriv ε_occ K (δφQ j)
        (WithLp.toLp 2 fun r ↦ V r j.castSucc) =
      V.toEuclideanLin (WithLp.toLp 2 fun r ↦ H r j))
    {τ : ℝ} {τcg₀ : Fin Nocc → ℝ} {τcg : Fin m → Fin Nocc → ℝ}
    (hQ₀ : ∀ n : Fin Nocc, (unoccupiedProj Φ).toEuclideanLin (δφQ₀ n) = δφQ₀ n)
    (hcg₀ : ∀ n : Fin Nocc, K.toEuclideanLin x₀ ≠ 0 →
      ‖rescaledSternheimerRHS Ωvol W Z Φ K x₀ n -
        (sternheimerMatrix Φ Hρ (ε_occ n)).toEuclideanLin (δφQ₀ n)‖ ≤ τcg₀ n)
    (hτ₀ : ∀ n : Fin Nocc, K.toEuclideanLin x₀ ≠ 0 →
      τcg₀ n ≤ dysonBoundPrefactor Ωvol W Z Φ f ε_occ ε_next K x₀ n * (τ / 3))
    (hQ : ∀ (j : Fin m) (n : Fin Nocc), (unoccupiedProj Φ).toEuclideanLin (δφQ j n) = δφQ j n)
    (hcg : ∀ (j : Fin m) (n : Fin Nocc),
      K.toEuclideanLin (WithLp.toLp 2 fun r ↦ V r j.castSucc) ≠ 0 →
      ‖rescaledSternheimerRHS Ωvol W Z Φ K (WithLp.toLp 2 fun r ↦ V r j.castSucc) n -
        (sternheimerMatrix Φ Hρ (ε_occ n)).toEuclideanLin (δφQ j n)‖ ≤ τcg j n)
    (hτcg : ∀ (j : Fin m) (n : Fin Nocc),
      K.toEuclideanLin (WithLp.toLp 2 fun r ↦ V r j.castSucc) ≠ 0 →
      Matrix.gmresEstResidual
        (H.submatrix (Fin.castLE (Nat.succ_le_succ j.isLt.le)) (Fin.castLE j.isLt.le)) β ≠ 0 →
      τcg j n ≤ dysonBoundPrefactor Ωvol W Z Φ f ε_occ ε_next K
          (WithLp.toLp 2 fun r ↦ V r j.castSucc) n *
        ((H.minSingularValue / (3 * (m : ℝ))) * (τ / ‖Matrix.gmresEstResidual
          (H.submatrix (Fin.castLE (Nat.succ_le_succ j.isLt.le)) (Fin.castLE j.isLt.le)) β‖)))
    (hend : ‖Matrix.gmresEstResidual H β‖ ≤ τ / 3) :
    ‖(dielectricAdjointMatrix Ωvol W Z Φ Hρ f fDeriv ε_occ K).linearResidual δρ₀
        (Matrix.fgmresUpdate x₀ V.firstCols H β)‖ ≤ τ := by
  have hτ : 0 ≤ τ := by linarith [norm_nonneg (Matrix.gmresEstResidual H β)]
  have hm : 1 ≤ m := Fin.pos (H.minSingularValue_pos_iff.mp hσ).1.some
  have hsum : (1 / 3 : ℝ) + (∑ _ : Fin m, 1 / (3 * (m : ℝ))) + 1 / 3 ≤ 1 := by
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact le_of_eq (by field_simp [hm_ne]; ring)
  exact norm_dyson_residual_le_of_general_split hΩ hW hZ hΦ hΦ_perp hpart hH_perp hf hlt hle
    hV hH hσ hres₀ harnoldi hτ (by norm_num) (fun _ ↦ by positivity) hsum hQ₀ hcg₀
    (fun n hKx ↦ (hτ₀ n hKx).trans_eq (by ring)) hQ hcg
    (fun j n hKv hj ↦ (hτcg j n hKv hj).trans_eq (by ring)) (by linarith)

/-- Direct unguarded tolerance-inequality specialization of
`norm_dyson_residual_le_of_inexact_gmres`. -/
theorem norm_dyson_residual_le_of_inexact_gmres_bound [NeZero Ng] [NeZero Nocc]
    {Ωvol : ℝ} (hΩ : 0 < Ωvol) {W : Matrix (Fin Ng) (Fin Ng) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin Ng) ℂ) {Z : Matrix (Fin Ng) (Fin Nb) ℂ}
    (hZ : Z.IsUnitaryCols) {Φ : Matrix (Fin Nb) (Fin Nocc) ℂ} (hΦ : Φ.IsUnitaryCols)
    {Φ_perp : Matrix (Fin Nb) (Fin Nunocc) ℂ} (hΦ_perp : Φ_perp.IsUnitaryCols)
    (hpart : occupiedProj Φ + occupiedProj Φ_perp = 1) {Hρ : Matrix (Fin Nb) (Fin Nb) ℂ}
    {ε_unocc : Fin Nunocc → ℝ}
    (hH_perp : Hρ * Φ_perp = Φ_perp * Matrix.diagonal (fun j ↦ (ε_unocc j : ℂ)))
    {f fDeriv ε_occ : Fin Nocc → ℝ} (hf : ∀ n : Fin Nocc, 0 < f n)
    {ε_next : ℝ} (hlt : ∀ n : Fin Nocc, ε_occ n < ε_next)
    (hle : ∀ j : Fin Nunocc, ε_next ≤ ε_unocc j)
    {K : Matrix (Fin Ng) (Fin Ng) ℝ} {δρ₀ x₀ : EuclideanSpace ℝ (Fin Ng)} {β : ℝ}
    {V : Matrix (Fin Ng) (Fin (m + 1)) ℝ} {H : Matrix (Fin (m + 1)) (Fin m) ℝ}
    (hV : V.IsUnitaryCols) (hH : H.IsRectUpperHessenberg) (hσ : 0 < H.minSingularValue)
    {δφQ₀ : Fin Nocc → EuclideanSpace ℂ (Fin Nb)}
    {δφQ : Fin m → Fin Nocc → EuclideanSpace ℂ (Fin Nb)}
    (hres₀ : δρ₀ - inexactDielectricAdjointApply Ωvol W Z Φ f fDeriv ε_occ K δφQ₀ x₀ =
      β • V.toEuclideanLin (EuclideanSpace.single 0 1))
    (harnoldi : ∀ j : Fin m,
      inexactDielectricAdjointApply Ωvol W Z Φ f fDeriv ε_occ K (δφQ j)
        (WithLp.toLp 2 fun r ↦ V r j.castSucc) =
      V.toEuclideanLin (WithLp.toLp 2 fun r ↦ H r j))
    {τ : ℝ} {τcg₀ : Fin Nocc → ℝ} {τcg : Fin m → Fin Nocc → ℝ}
    (hQ₀ : ∀ n : Fin Nocc, (unoccupiedProj Φ).toEuclideanLin (δφQ₀ n) = δφQ₀ n)
    (hcg₀ : ∀ n : Fin Nocc,
      ‖rescaledSternheimerRHS Ωvol W Z Φ K x₀ n -
        (sternheimerMatrix Φ Hρ (ε_occ n)).toEuclideanLin (δφQ₀ n)‖ ≤ τcg₀ n)
    (hτ₀ : ∀ n : Fin Nocc,
      τcg₀ n ≤ dysonBoundPrefactor Ωvol W Z Φ f ε_occ ε_next K x₀ n * (τ / 3))
    (hQ : ∀ (j : Fin m) (n : Fin Nocc), (unoccupiedProj Φ).toEuclideanLin (δφQ j n) = δφQ j n)
    (hcg : ∀ (j : Fin m) (n : Fin Nocc),
      ‖rescaledSternheimerRHS Ωvol W Z Φ K (WithLp.toLp 2 fun r ↦ V r j.castSucc) n -
        (sternheimerMatrix Φ Hρ (ε_occ n)).toEuclideanLin (δφQ j n)‖ ≤ τcg j n)
    (hτcg : ∀ (j : Fin m) (n : Fin Nocc),
      τcg j n ≤ dysonBoundPrefactor Ωvol W Z Φ f ε_occ ε_next K
          (WithLp.toLp 2 fun r ↦ V r j.castSucc) n *
        ((H.minSingularValue / (3 * (m : ℝ))) * (τ / ‖Matrix.gmresEstResidual
          (H.submatrix (Fin.castLE (Nat.succ_le_succ j.isLt.le)) (Fin.castLE j.isLt.le)) β‖)))
    (hend : ‖Matrix.gmresEstResidual H β‖ ≤ τ / 3) :
    ‖(dielectricAdjointMatrix Ωvol W Z Φ Hρ f fDeriv ε_occ K).linearResidual δρ₀
        (Matrix.fgmresUpdate x₀ V.firstCols H β)‖ ≤ τ :=
  norm_dyson_residual_le_of_inexact_gmres hΩ hW hZ hΦ hΦ_perp hpart hH_perp hf hlt hle hV hH hσ
    hres₀ harnoldi hQ₀ (fun n _ ↦ hcg₀ n) (fun n _ ↦ hτ₀ n) hQ (fun j n _ ↦ hcg j n)
    (fun j n _ _ ↦ hτcg j n) hend

end InexactDysonGMRES

/-! ### 3. On-the-Fly Singular-Value Safeguard and Overestimate Restart -/

section DysonSafeguard
variable {Ng Nb Nocc Nunocc : ℕ}

/-- On-the-fly singular-value safeguard for the discretized Dyson equation: at any Arnoldi step
`i ≤ m` with running lower-bound estimate `0 < s ≤ H_i.minSingularValue`, Sternheimer tolerances
scaled by `(s / (3 * m)) * (τ / ‖gmresEstResidual H_j β‖)` and `‖gmresEstResidual H_i β‖ ≤ τ / 3`
guarantee that `fgmresUpdate x₀ V_i.firstCols H_i β` has true Dyson residual at most `τ`. -/
theorem norm_dyson_residual_le_of_safeguard [NeZero Ng] [NeZero Nocc] {i m : ℕ} (him : i ≤ m)
    {Ωvol : ℝ} (hΩ : 0 < Ωvol) {W : Matrix (Fin Ng) (Fin Ng) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin Ng) ℂ) {Z : Matrix (Fin Ng) (Fin Nb) ℂ}
    (hZ : Z.IsUnitaryCols) {Φ : Matrix (Fin Nb) (Fin Nocc) ℂ} (hΦ : Φ.IsUnitaryCols)
    {Φ_perp : Matrix (Fin Nb) (Fin Nunocc) ℂ} (hΦ_perp : Φ_perp.IsUnitaryCols)
    (hpart : occupiedProj Φ + occupiedProj Φ_perp = 1) {Hρ : Matrix (Fin Nb) (Fin Nb) ℂ}
    {ε_unocc : Fin Nunocc → ℝ}
    (hH_perp : Hρ * Φ_perp = Φ_perp * Matrix.diagonal (fun j ↦ (ε_unocc j : ℂ)))
    {f fDeriv ε_occ : Fin Nocc → ℝ} (hf : ∀ n : Fin Nocc, 0 < f n)
    {ε_next : ℝ} (hlt : ∀ n : Fin Nocc, ε_occ n < ε_next)
    (hle : ∀ j : Fin Nunocc, ε_next ≤ ε_unocc j)
    {K : Matrix (Fin Ng) (Fin Ng) ℝ} {δρ₀ x₀ : EuclideanSpace ℝ (Fin Ng)} {β : ℝ}
    {V_i : Matrix (Fin Ng) (Fin (i + 1)) ℝ} {H_i : Matrix (Fin (i + 1)) (Fin i) ℝ}
    (hV : V_i.IsUnitaryCols) (hH : H_i.IsRectUpperHessenberg)
    {s τ : ℝ} (hs : 0 < s) (hsH : s ≤ H_i.minSingularValue)
    {δφQ₀ : Fin Nocc → EuclideanSpace ℂ (Fin Nb)}
    {δφQ : Fin i → Fin Nocc → EuclideanSpace ℂ (Fin Nb)}
    (hres₀ : δρ₀ - inexactDielectricAdjointApply Ωvol W Z Φ f fDeriv ε_occ K δφQ₀ x₀ =
      β • V_i.toEuclideanLin (EuclideanSpace.single 0 1))
    (harnoldi : ∀ j : Fin i,
      inexactDielectricAdjointApply Ωvol W Z Φ f fDeriv ε_occ K (δφQ j)
        (WithLp.toLp 2 fun r ↦ V_i r j.castSucc) =
      V_i.toEuclideanLin (WithLp.toLp 2 fun r ↦ H_i r j))
    {τcg₀ : Fin Nocc → ℝ} {τcg : Fin i → Fin Nocc → ℝ}
    (hQ₀ : ∀ n : Fin Nocc, (unoccupiedProj Φ).toEuclideanLin (δφQ₀ n) = δφQ₀ n)
    (hcg₀ : ∀ n : Fin Nocc, K.toEuclideanLin x₀ ≠ 0 →
      ‖rescaledSternheimerRHS Ωvol W Z Φ K x₀ n -
        (sternheimerMatrix Φ Hρ (ε_occ n)).toEuclideanLin (δφQ₀ n)‖ ≤ τcg₀ n)
    (hτ₀ : ∀ n : Fin Nocc, K.toEuclideanLin x₀ ≠ 0 →
      τcg₀ n ≤ dysonBoundPrefactor Ωvol W Z Φ f ε_occ ε_next K x₀ n * (τ / 3))
    (hQ : ∀ (j : Fin i) (n : Fin Nocc), (unoccupiedProj Φ).toEuclideanLin (δφQ j n) = δφQ j n)
    (hcg : ∀ (j : Fin i) (n : Fin Nocc),
      K.toEuclideanLin (WithLp.toLp 2 fun r ↦ V_i r j.castSucc) ≠ 0 →
      ‖rescaledSternheimerRHS Ωvol W Z Φ K (WithLp.toLp 2 fun r ↦ V_i r j.castSucc) n -
        (sternheimerMatrix Φ Hρ (ε_occ n)).toEuclideanLin (δφQ j n)‖ ≤ τcg j n)
    (hτcg : ∀ (j : Fin i) (n : Fin Nocc),
      K.toEuclideanLin (WithLp.toLp 2 fun r ↦ V_i r j.castSucc) ≠ 0 →
      Matrix.gmresEstResidual
        (H_i.submatrix (Fin.castLE (Nat.succ_le_succ j.isLt.le)) (Fin.castLE j.isLt.le)) β ≠ 0 →
      τcg j n ≤ dysonBoundPrefactor Ωvol W Z Φ f ε_occ ε_next K
          (WithLp.toLp 2 fun r ↦ V_i r j.castSucc) n *
        ((s / (3 * (m : ℝ))) * (τ / ‖Matrix.gmresEstResidual
          (H_i.submatrix (Fin.castLE (Nat.succ_le_succ j.isLt.le)) (Fin.castLE j.isLt.le)) β‖)))
    (hend : ‖Matrix.gmresEstResidual H_i β‖ ≤ τ / 3) :
    ‖(dielectricAdjointMatrix Ωvol W Z Φ Hρ f fDeriv ε_occ K).linearResidual δρ₀
        (Matrix.fgmresUpdate x₀ V_i.firstCols H_i β)‖ ≤ τ := by
  have hτ : 0 ≤ τ := by linarith [norm_nonneg (Matrix.gmresEstResidual H_i β)]
  have hσ : 0 < H_i.minSingularValue := hs.trans_le hsH
  have hm_pos : 0 < (m : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (Fin.pos (H_i.minSingularValue_pos_iff.mp hσ).1.some) him)
  let E_mat := dielectricAdjointMatrix Ωvol W Z Φ Hρ f fDeriv ε_occ K
  let e₀ := inexactDielectricAdjointApply Ωvol W Z Φ f fDeriv ε_occ K δφQ₀ x₀ -
    E_mat.toEuclideanLin x₀
  have hinex := isInexactArnoldi_dielectricAdjointMatrix Ωvol W Z Φ Hρ f fDeriv ε_occ K hV hH
    harnoldi
  have hres₀' : (δρ₀ - E_mat.toEuclideanLin x₀) - e₀ =
      β • V_i.toEuclideanLin (EuclideanSpace.single 0 1) := by
    rw [dyson_initial_residual_sub_eq, hres₀]
  have he₀ : ‖e₀‖ ≤ τ / 3 := by
    dsimp only [e₀, E_mat]
    rw [norm_sub_rev]
    exact norm_dielectricAdjoint_sub_inexact_le_of_dysonBoundPrefactor hΩ hW hZ hΦ hΦ_perp hpart
      hH_perp hf hlt hle (by positivity) K x₀ hQ₀ hcg₀ hτ₀
  refine hinex.norm_linearResidual_le_of_safeguard him hres₀' hs hsH he₀ (fun j hj ↦ ?_) hend
  let v_j : EuclideanSpace ℝ (Fin Ng) := WithLp.toLp 2 fun r ↦ V_i r j.castSucc
  have hcol : (WithLp.toLp 2 fun r ↦
      (inexactDielectricAdjointApply Ωvol W Z Φ f fDeriv ε_occ K (δφQ j) v_j).ofLp r -
        (E_mat *ᵥ fun s ↦ V_i s j.castSucc) r) =
      inexactDielectricAdjointApply Ωvol W Z Φ f fDeriv ε_occ K (δφQ j) v_j -
        E_mat.toEuclideanLin v_j := rfl
  change ‖WithLp.toLp 2 fun r ↦
      (inexactDielectricAdjointApply Ωvol W Z Φ f fDeriv ε_occ K (δφQ j) v_j).ofLp r -
        (E_mat *ᵥ fun s ↦ V_i s j.castSucc) r‖ ≤ _
  rw [hcol, norm_sub_rev]
  have hδj : 0 ≤ (s / (3 * (m : ℝ))) * (τ / ‖Matrix.gmresEstResidual
      (H_i.submatrix (Fin.castLE (Nat.succ_le_succ j.isLt.le)) (Fin.castLE j.isLt.le)) β‖) :=
    mul_nonneg (div_nonneg hs.le (by positivity)) (div_nonneg hτ (norm_nonneg _))
  exact norm_dielectricAdjoint_sub_inexact_le_of_dysonBoundPrefactor hΩ hW hZ hΦ hΦ_perp hpart
    hH_perp hf hlt hle hδj K v_j (hQ j) (hcg j) (fun n hKv ↦ hτcg j n hKv hj)

/-- Overestimate restart guarantee for the discretized Dyson equation: when the running estimate
`s` exceeds `H_i.minSingularValue > 0` at a flagged convergence step, restarting with
`(x₁, s') = (fgmresUpdate x₀ V_i.firstCols H_i β, H_i.minSingularValue)` strictly reduces `s`
(`0 < s' < s`) and guarantees Dyson residual `≤ τ` once
`H_i.minSingularValue ≤ H'.minSingularValue`. -/
theorem dyson_overestimate_restart_safeguard [NeZero Ng] [NeZero Nocc] {i i' m' : ℕ}
    (hi'm' : i' ≤ m') {Ωvol : ℝ} (hΩ : 0 < Ωvol) {W : Matrix (Fin Ng) (Fin Ng) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin Ng) ℂ) {Z : Matrix (Fin Ng) (Fin Nb) ℂ}
    (hZ : Z.IsUnitaryCols) {Φ : Matrix (Fin Nb) (Fin Nocc) ℂ} (hΦ : Φ.IsUnitaryCols)
    {Φ_perp : Matrix (Fin Nb) (Fin Nunocc) ℂ} (hΦ_perp : Φ_perp.IsUnitaryCols)
    (hpart : occupiedProj Φ + occupiedProj Φ_perp = 1) {Hρ : Matrix (Fin Nb) (Fin Nb) ℂ}
    {ε_unocc : Fin Nunocc → ℝ}
    (hH_perp : Hρ * Φ_perp = Φ_perp * Matrix.diagonal (fun j ↦ (ε_unocc j : ℂ)))
    {f fDeriv ε_occ : Fin Nocc → ℝ} (hf : ∀ n : Fin Nocc, 0 < f n)
    {ε_next : ℝ} (hlt : ∀ n : Fin Nocc, ε_occ n < ε_next)
    (hle : ∀ j : Fin Nunocc, ε_next ≤ ε_unocc j)
    {K : Matrix (Fin Ng) (Fin Ng) ℝ} (δρ₀ x₀ : EuclideanSpace ℝ (Fin Ng))
    (V_i : Matrix (Fin Ng) (Fin (i + 1)) ℝ) (H_i : Matrix (Fin (i + 1)) (Fin i) ℝ) (β : ℝ)
    {s : ℝ} (hσ₁ : 0 < H_i.minSingularValue) (hover : H_i.minSingularValue < s)
    {V' : Matrix (Fin Ng) (Fin (i' + 1)) ℝ} {H' : Matrix (Fin (i' + 1)) (Fin i') ℝ} {β' : ℝ}
    (hV' : V'.IsUnitaryCols) (hH' : H'.IsRectUpperHessenberg)
    {δφQ₀' : Fin Nocc → EuclideanSpace ℂ (Fin Nb)}
    {δφQ' : Fin i' → Fin Nocc → EuclideanSpace ℂ (Fin Nb)}
    (hres₀' : δρ₀ - inexactDielectricAdjointApply Ωvol W Z Φ f fDeriv ε_occ K δφQ₀'
        (Matrix.fgmresUpdate x₀ V_i.firstCols H_i β) =
      β' • V'.toEuclideanLin (EuclideanSpace.single 0 1))
    (harnoldi' : ∀ j : Fin i',
      inexactDielectricAdjointApply Ωvol W Z Φ f fDeriv ε_occ K (δφQ' j)
        (WithLp.toLp 2 fun r ↦ V' r j.castSucc) =
      V'.toEuclideanLin (WithLp.toLp 2 fun r ↦ H' r j))
    {τ : ℝ} {τcg₀' : Fin Nocc → ℝ} {τcg' : Fin i' → Fin Nocc → ℝ}
    (hQ₀' : ∀ n : Fin Nocc, (unoccupiedProj Φ).toEuclideanLin (δφQ₀' n) = δφQ₀' n)
    (hcg₀' : ∀ n : Fin Nocc,
      K.toEuclideanLin (Matrix.fgmresUpdate x₀ V_i.firstCols H_i β) ≠ 0 →
      ‖rescaledSternheimerRHS Ωvol W Z Φ K (Matrix.fgmresUpdate x₀ V_i.firstCols H_i β) n -
        (sternheimerMatrix Φ Hρ (ε_occ n)).toEuclideanLin (δφQ₀' n)‖ ≤ τcg₀' n)
    (hτ₀' : ∀ n : Fin Nocc,
      K.toEuclideanLin (Matrix.fgmresUpdate x₀ V_i.firstCols H_i β) ≠ 0 →
      τcg₀' n ≤ dysonBoundPrefactor Ωvol W Z Φ f ε_occ ε_next K
        (Matrix.fgmresUpdate x₀ V_i.firstCols H_i β) n * (τ / 3))
    (hQ' : ∀ (j : Fin i') (n : Fin Nocc), (unoccupiedProj Φ).toEuclideanLin (δφQ' j n) = δφQ' j n)
    (hcg' : ∀ (j : Fin i') (n : Fin Nocc),
      K.toEuclideanLin (WithLp.toLp 2 fun r ↦ V' r j.castSucc) ≠ 0 →
      ‖rescaledSternheimerRHS Ωvol W Z Φ K (WithLp.toLp 2 fun r ↦ V' r j.castSucc) n -
        (sternheimerMatrix Φ Hρ (ε_occ n)).toEuclideanLin (δφQ' j n)‖ ≤ τcg' j n)
    (hτcg' : ∀ (j : Fin i') (n : Fin Nocc),
      K.toEuclideanLin (WithLp.toLp 2 fun r ↦ V' r j.castSucc) ≠ 0 →
      Matrix.gmresEstResidual
        (H'.submatrix (Fin.castLE (Nat.succ_le_succ j.isLt.le)) (Fin.castLE j.isLt.le)) β' ≠ 0 →
      τcg' j n ≤ dysonBoundPrefactor Ωvol W Z Φ f ε_occ ε_next K
          (WithLp.toLp 2 fun r ↦ V' r j.castSucc) n *
        ((H_i.minSingularValue / (3 * (m' : ℝ))) * (τ / ‖Matrix.gmresEstResidual
          (H'.submatrix (Fin.castLE (Nat.succ_le_succ j.isLt.le)) (Fin.castLE j.isLt.le)) β'‖)))
    (hend' : ‖Matrix.gmresEstResidual H' β'‖ ≤ τ / 3)
    (hstab : H_i.minSingularValue ≤ H'.minSingularValue) :
    let x₁ := Matrix.fgmresUpdate x₀ V_i.firstCols H_i β
    let s' := H_i.minSingularValue
    0 < s' ∧ s' < s ∧
      ‖(dielectricAdjointMatrix Ωvol W Z Φ Hρ f fDeriv ε_occ K).linearResidual δρ₀
          (Matrix.fgmresUpdate x₁ V'.firstCols H' β')‖ ≤ τ :=
  ⟨hσ₁, hover, norm_dyson_residual_le_of_safeguard hi'm' hΩ hW hZ hΦ hΦ_perp hpart hH_perp hf
    hlt hle hV' hH' hσ₁ hstab hres₀' harnoldi' hQ₀' hcg₀' hτ₀' hQ' hcg' hτcg' hend'⟩

end DysonSafeguard

end Papers.arxiv_2505_02319
