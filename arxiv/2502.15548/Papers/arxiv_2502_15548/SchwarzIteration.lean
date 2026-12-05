module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victorita Dolean, Antoine Tonnoir,
   Pierre-Henri Tournier, "Modal analysis of a domain decomposition method for Maxwell's
   equations in a waveguide", arXiv:2502.15548 (v3), https://arxiv.org/abs/2502.15548v3. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2502_15548.ModalEvolution
public import Papers.arxiv_2502_15548.LimitingSpectrum
public import Papers.arxiv_2502_15548.WaveguideWitness

import TauCeti.LinearAlgebra.Eigenspace.Matrix
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Block Toeplitz Schwarz Iteration, Maxwell–Helmholtz Dictionary, and Infinite-PML Nilpotency

Compact block-tridiagonal Toeplitz reformulation of the per-mode Schwarz algorithm
(`\ref{prop:R-ite}`), Maxwell–Helmholtz TE/TM/TEM dictionary (`\ref{cor:MH-dictionary}`) with
finite-$N$ spectrum equality, wiring to the limiting spectrum theorem (`\ref{thm:spectre-limit}`),
infinite-PML nilpotency (`\ref{prop:nilpotent}`) with Note 2 repair, and end-to-end waveguide
domain-decomposition non-vacuity witnesses (`arXiv:2502.15548v3`, Section 3.2).

## Main declarations

- **Block Toeplitz reformulation (`\ref{prop:R-ite}`)**: `schwarzInterfaceVec`,
  `schwarzLeftMat_mul_inv`, `schwarzRightMat_mul_inv`, `prop_R_ite`,
  `isBlockToeplitz_schwarzIterMatrix`, `isSchwarzIterate_te_of_iterMatrix`,
  `isSchwarzIterate_tem_of_iterMatrix`, `isSchwarzIterate_tm_of_iterMatrix`.
- **Maxwell–Helmholtz dictionary (`\ref{cor:MH-dictionary}`)**:
  `spectrum_schwarzIterMatrix_neg_fst`, `spectralRadius_schwarzIterMatrix_neg_fst`,
  `cor_MH_dictionary_impedance`, `cor_MH_dictionary_pml`, `cor_MH_dictionary_pml_symbols`,
  `cor_MH_dictionary_tem`.
- **Limiting spectrum & infinite-PML nilpotency (`\ref{thm:spectre-limit}`,
  `\ref{prop:nilpotent}`)**: `thm_spectre_limit_modal`, `schwarzIterMatrix_zero_mulVec_eq`,
  `prop_nilpotent_infinite_pml`, `erratum_nilpotent_limit_disproof`.
- **Joint non-vacuity witnesses**: `waveguide_dd_joint_witness`, `tem_annulus_witness`.

## Source correspondence

Corresponds to `paper_SciComp.tex` (`arXiv:2502.15548v3`),
Section 3.2.2 (`\ref{prop:R-ite}`, `\ref{cor:MH-dictionary}`, and block Toeplitz remark) and
Sections 3.2.3–3.2.4 (`\ref{thm:spectre-limit}`, `\ref{prop:nilpotent}`).

## Statement notes

See `Papers/arxiv_2502_15548/README.md` (`## Formalization Notes`):
- Corollary `\ref{cor:MH-dictionary}` was corrected in `arXiv:2502.15548v3`
  (`paper_SciComp.tex:1011-1044`) to use $\eta_i^{\rm TE} \leftrightarrow \eta_i^{\rm TM} =
  i k^2 / \beta_i^{\rm TM}$ directly.
- Proposition `\ref{prop:nilpotent}` (`paper_SciComp.tex:1104-1131`) states $\lambda_i^{\rm T} =
  -\eta_i^{\rm T}$ directly in `v3`, while retaining Note 2 on $b^{\rm T} = e^{i\beta(L+\delta)}$
  vs. $e^{-i\beta(L+\delta)}$, verified in `erratum_nilpotent_limit_disproof`.
-/

public section

namespace Papers.arxiv_2502_15548

open Electromagnetism
open scoped Matrix

/-! ### 1. Compact Writing and Block Toeplitz Iteration (`prop:R-ite`) -/

section BlockToeplitzIteration

/-- Stacked subdomain interface vector $\mathbf{R}^n = (M^{l,l} \mathbf{A}^{n,l})_{l=0}^{N-1}$
over `Fin D.N × Fin 2` from Proposition `\ref{prop:R-ite}`. -/
noncomputable def schwarzInterfaceVec (D : SubdomainDecomp) (κ lam β : ℂ)
    (A : Fin D.N → Fin 2 → ℂ) (p : Fin D.N × Fin 2) : ℂ :=
  (schwarzLocalMat κ lam β (D.leftEnd p.1) (D.rightEnd p.1) *ᵥ A p.1) p.2

/-- Definitional unfolding of `schwarzInterfaceVec`. -/
theorem schwarzInterfaceVec_def (D : SubdomainDecomp) (κ lam β : ℂ)
    (A : Fin D.N → Fin 2 → ℂ) (p : Fin D.N × Fin 2) :
    schwarzInterfaceVec D κ lam β A p =
      (schwarzLocalMat κ lam β (D.leftEnd p.1) (D.rightEnd p.1) *ᵥ A p.1) p.2 := by rfl

/-- Component evaluation of `schwarzInterfaceVec`. -/
@[simp, grind =]
theorem schwarzInterfaceVec_apply (D : SubdomainDecomp) (κ lam β : ℂ)
    (A : Fin D.N → Fin 2 → ℂ) (l : Fin D.N) (c : Fin 2) :
    schwarzInterfaceVec D κ lam β A (l, c) =
      (schwarzLocalMat κ lam β (D.leftEnd l) (D.rightEnd l) *ᵥ A l) c := by rfl

private lemma schwarzLeftMat_eq_blockKMinus_mul (D : SubdomainDecomp) {l : ℕ} (hl : 0 < l)
    {κ lam β : ℂ} (hdet : schwarzDet κ lam β D.L D.δ ≠ 0) :
    schwarzLeftMat κ lam β (D.leftEnd l) =
      blockKMinus (schwarzCoeffA κ lam β D.L D.δ) (schwarzCoeffB κ lam β D.L D.δ) *
        schwarzLocalMat κ lam β (D.leftEnd (l - 1)) (D.rightEnd (l - 1)) := by
  have hl1 : (l - 1) + 1 = l := Nat.sub_add_cancel hl
  have hleft : D.leftEnd l = D.leftEnd (l - 1) + (D.L + D.δ) := by
    have h := D.leftEnd_succ_sub_leftEnd (l - 1)
    rw [hl1] at h; linarith
  have hright : D.rightEnd (l - 1) = D.leftEnd (l - 1) + (D.L + 2 * D.δ) := by
    have h := D.rightEnd_sub_leftEnd (l - 1); linarith
  let a' : ℂ := (D.leftEnd (l - 1) : ℂ)
  let Lc : ℂ := (D.L : ℂ)
  let δc : ℂ := (D.δ : ℂ)
  let EA : ℂ := Complex.exp (Complex.I * β * a')
  let EL : ℂ := Complex.exp (Complex.I * β * Lc)
  let ED : ℂ := Complex.exp (Complex.I * β * δc)
  have hEA : EA ≠ 0 := Complex.exp_ne_zero _
  have hEL : EL ≠ 0 := Complex.exp_ne_zero _
  have hED : ED ≠ 0 := Complex.exp_ne_zero _
  have h_neg_exp : ∀ z : ℂ, Complex.exp (-Complex.I * β * z) =
      (Complex.exp (Complex.I * β * z))⁻¹ := fun z ↦ by
    rw [show -Complex.I * β * z = -(Complex.I * β * z) by ring, Complex.exp_neg]
  have h_eA_pos : Complex.exp (Complex.I * β * a') = EA := rfl
  have h_d_pos : Complex.exp (Complex.I * β * δc) = ED := rfl
  have h_eA_neg : Complex.exp (-Complex.I * β * a') = EA⁻¹ := by
    rw [h_neg_exp, h_eA_pos]
  have h_al_pos : Complex.exp (Complex.I * β * (D.leftEnd l : ℂ)) = EA * EL * ED := by
    rw [hleft]; push_cast
    rw [show Complex.I * β * (a' + (Lc + δc)) =
      Complex.I * β * a' + (Complex.I * β * Lc + Complex.I * β * δc) by ring,
      Complex.exp_add, Complex.exp_add]; ring
  have h_al_neg : Complex.exp (-Complex.I * β * (D.leftEnd l : ℂ)) = EA⁻¹ * EL⁻¹ * ED⁻¹ := by
    rw [h_neg_exp, h_al_pos]; field_simp
  have h_br_pos : Complex.exp (Complex.I * β * (D.rightEnd (l - 1) : ℂ)) = EA * EL * ED ^ 2 := by
    rw [hright]; push_cast
    rw [show Complex.I * β * (a' + (Lc + 2 * δc)) =
      Complex.I * β * a' + (Complex.I * β * Lc + (Complex.I * β * δc + Complex.I * β * δc))
      by ring, Complex.exp_add, Complex.exp_add, Complex.exp_add]; ring
  have h_br_neg :
      Complex.exp (-Complex.I * β * (D.rightEnd (l - 1) : ℂ)) = EA⁻¹ * EL⁻¹ * (ED ^ 2)⁻¹ := by
    rw [h_neg_exp, h_br_pos]; field_simp
  have h_Ld_pos : Complex.exp (Complex.I * β * (Lc + δc)) = EL * ED := by
    rw [mul_add, Complex.exp_add]
  have h_Ld_neg : Complex.exp (-Complex.I * β * (Lc + δc)) = EL⁻¹ * ED⁻¹ := by
    rw [h_neg_exp, h_Ld_pos, mul_inv]
  have h_L2d_pos : Complex.exp (Complex.I * β * (Lc + 2 * δc)) = EL * ED ^ 2 := by
    rw [show Complex.I * β * (Lc + 2 * δc) =
      Complex.I * β * Lc + (Complex.I * β * δc + Complex.I * β * δc) by ring,
      Complex.exp_add, Complex.exp_add]; ring
  have h_L2d_neg : Complex.exp (-Complex.I * β * (Lc + 2 * δc)) = EL⁻¹ * (ED ^ 2)⁻¹ := by
    rw [h_neg_exp, h_L2d_pos]; field_simp
  have h_d_neg : Complex.exp (-Complex.I * β * δc) = ED⁻¹ := by
    rw [h_neg_exp, h_d_pos]
  have hdet_eq : schwarzDet κ lam β D.L D.δ =
      (κ + lam) ^ 2 * (EL * ED ^ 2) - (-κ + lam) ^ 2 * (EL⁻¹ * (ED ^ 2)⁻¹) := by
    rw [schwarzDet_def]
    exact congr_arg₂ (· - ·) (congr_arg ((κ + lam) ^ 2 * ·) h_L2d_pos)
      (congr_arg ((-κ + lam) ^ 2 * ·) h_L2d_neg)
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two, schwarzLeftMat_apply, blockKMinus_apply,
    blockKMinus_apply, schwarzLocalMat_apply, schwarzLocalMat_apply,
    schwarzCoeffA_def, schwarzCoeffB_def]
  rw [show (-Complex.I * β * (D.leftEnd (l - 1) : ℂ)) = -Complex.I * β * a' from rfl,
    show (Complex.I * β * (D.leftEnd (l - 1) : ℂ)) = Complex.I * β * a' from rfl,
    show (Complex.I * β * ((D.L : ℂ) + (D.δ : ℂ))) = Complex.I * β * (Lc + δc) from rfl,
    show (-Complex.I * β * ((D.L : ℂ) + (D.δ : ℂ))) = -Complex.I * β * (Lc + δc) from rfl,
    show (Complex.I * β * (D.δ : ℂ)) = Complex.I * β * δc from rfl,
    show (-Complex.I * β * (D.δ : ℂ)) = -Complex.I * β * δc from rfl]
  rw [h_al_pos, h_al_neg, h_eA_pos, h_eA_neg, h_br_pos, h_br_neg, h_Ld_pos, h_Ld_neg,
    h_d_pos, h_d_neg]
  fin_cases i <;> fin_cases j <;> simp
  all_goals
    field_simp [hdet, hEA, hEL, hED]
    rw [hdet_eq]
    field_simp [hEL, hED]
    ring

private lemma schwarzRightMat_eq_blockKPlus_mul (D : SubdomainDecomp) (l : ℕ)
    {κ lam β : ℂ} (hdet : schwarzDet κ lam β D.L D.δ ≠ 0) :
    schwarzRightMat κ lam β (D.rightEnd l) =
      blockKPlus (schwarzCoeffA κ lam β D.L D.δ) (schwarzCoeffB κ lam β D.L D.δ) *
        schwarzLocalMat κ lam β (D.leftEnd (l + 1)) (D.rightEnd (l + 1)) := by
  have hleft : D.rightEnd l = D.leftEnd (l + 1) + D.δ := by
    have h := D.prev_rightEnd_sub_leftEnd l; linarith
  have hright : D.rightEnd (l + 1) = D.leftEnd (l + 1) + (D.L + 2 * D.δ) := by
    have h := D.rightEnd_sub_leftEnd (l + 1); linarith
  let a' : ℂ := (D.leftEnd (l + 1) : ℂ)
  let Lc : ℂ := (D.L : ℂ)
  let δc : ℂ := (D.δ : ℂ)
  let EA : ℂ := Complex.exp (Complex.I * β * a')
  let EL : ℂ := Complex.exp (Complex.I * β * Lc)
  let ED : ℂ := Complex.exp (Complex.I * β * δc)
  have hEA : EA ≠ 0 := Complex.exp_ne_zero _
  have hEL : EL ≠ 0 := Complex.exp_ne_zero _
  have hED : ED ≠ 0 := Complex.exp_ne_zero _
  have h_neg_exp : ∀ z : ℂ, Complex.exp (-Complex.I * β * z) =
      (Complex.exp (Complex.I * β * z))⁻¹ := fun z ↦ by
    rw [show -Complex.I * β * z = -(Complex.I * β * z) by ring, Complex.exp_neg]
  have h_eA_pos : Complex.exp (Complex.I * β * a') = EA := rfl
  have h_d_pos : Complex.exp (Complex.I * β * δc) = ED := rfl
  have h_eA_neg : Complex.exp (-Complex.I * β * a') = EA⁻¹ := by
    rw [h_neg_exp, h_eA_pos]
  have h_bl_pos : Complex.exp (Complex.I * β * (D.rightEnd l : ℂ)) = EA * ED := by
    rw [hleft]; push_cast; rw [mul_add, Complex.exp_add]
  have h_bl_neg : Complex.exp (-Complex.I * β * (D.rightEnd l : ℂ)) = EA⁻¹ * ED⁻¹ := by
    rw [h_neg_exp, h_bl_pos, mul_inv]
  have h_br_pos : Complex.exp (Complex.I * β * (D.rightEnd (l + 1) : ℂ)) = EA * EL * ED ^ 2 := by
    rw [hright]; push_cast
    rw [show Complex.I * β * (a' + (Lc + 2 * δc)) =
      Complex.I * β * a' + (Complex.I * β * Lc + (Complex.I * β * δc + Complex.I * β * δc))
      by ring, Complex.exp_add, Complex.exp_add, Complex.exp_add]; ring
  have h_br_neg :
      Complex.exp (-Complex.I * β * (D.rightEnd (l + 1) : ℂ)) = EA⁻¹ * EL⁻¹ * (ED ^ 2)⁻¹ := by
    rw [h_neg_exp, h_br_pos]; field_simp
  have h_Ld_pos : Complex.exp (Complex.I * β * (Lc + δc)) = EL * ED := by
    rw [mul_add, Complex.exp_add]
  have h_Ld_neg : Complex.exp (-Complex.I * β * (Lc + δc)) = EL⁻¹ * ED⁻¹ := by
    rw [h_neg_exp, h_Ld_pos, mul_inv]
  have h_L2d_pos : Complex.exp (Complex.I * β * (Lc + 2 * δc)) = EL * ED ^ 2 := by
    rw [show Complex.I * β * (Lc + 2 * δc) =
      Complex.I * β * Lc + (Complex.I * β * δc + Complex.I * β * δc) by ring,
      Complex.exp_add, Complex.exp_add]; ring
  have h_L2d_neg : Complex.exp (-Complex.I * β * (Lc + 2 * δc)) = EL⁻¹ * (ED ^ 2)⁻¹ := by
    rw [h_neg_exp, h_L2d_pos]; field_simp
  have h_d_neg : Complex.exp (-Complex.I * β * δc) = ED⁻¹ := by
    rw [h_neg_exp, h_d_pos]
  have hdet_eq : schwarzDet κ lam β D.L D.δ =
      (κ + lam) ^ 2 * (EL * ED ^ 2) - (-κ + lam) ^ 2 * (EL⁻¹ * (ED ^ 2)⁻¹) := by
    rw [schwarzDet_def]
    exact congr_arg₂ (· - ·) (congr_arg ((κ + lam) ^ 2 * ·) h_L2d_pos)
      (congr_arg ((-κ + lam) ^ 2 * ·) h_L2d_neg)
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two, schwarzRightMat_apply, blockKPlus_apply,
    blockKPlus_apply, schwarzLocalMat_apply, schwarzLocalMat_apply,
    schwarzCoeffA_def, schwarzCoeffB_def]
  rw [show (-Complex.I * β * (D.leftEnd (l + 1) : ℂ)) = -Complex.I * β * a' from rfl,
    show (Complex.I * β * (D.leftEnd (l + 1) : ℂ)) = Complex.I * β * a' from rfl,
    show (Complex.I * β * ((D.L : ℂ) + (D.δ : ℂ))) = Complex.I * β * (Lc + δc) from rfl,
    show (-Complex.I * β * ((D.L : ℂ) + (D.δ : ℂ))) = -Complex.I * β * (Lc + δc) from rfl,
    show (Complex.I * β * (D.δ : ℂ)) = Complex.I * β * δc from rfl,
    show (-Complex.I * β * (D.δ : ℂ)) = -Complex.I * β * δc from rfl]
  rw [h_bl_pos, h_bl_neg, h_eA_pos, h_eA_neg, h_br_pos, h_br_neg, h_Ld_pos, h_Ld_neg,
    h_d_pos, h_d_neg]
  fin_cases i <;> fin_cases j <;> simp
  all_goals
    field_simp [hdet, hEA, hEL, hED]
    rw [hdet_eq]
    field_simp [hEL, hED]
    ring

/-- Exact left transfer matrix formula (`\ref{prop:R-ite}`):
$M^{l,l-1} (M^{l-1,l-1})^{-1} = K^-(a, b)$, independent of the subdomain index `l`. -/
theorem schwarzLeftMat_mul_inv (D : SubdomainDecomp) {l : ℕ} (hl : 0 < l) {κ lam β : ℂ}
    (hdet : schwarzDet κ lam β D.L D.δ ≠ 0) :
    schwarzLeftMat κ lam β (D.leftEnd l) *
        (schwarzLocalMat κ lam β (D.leftEnd (l - 1)) (D.rightEnd (l - 1)))⁻¹ =
      blockKMinus (schwarzCoeffA κ lam β D.L D.δ) (schwarzCoeffB κ lam β D.L D.δ) := by
  have hunit : IsUnit (schwarzLocalMat κ lam β (D.leftEnd (l - 1)) (D.rightEnd (l - 1))).det :=
    isUnit_iff_ne_zero.mpr (by rw [det_schwarzLocalMat]; exact hdet)
  rw [schwarzLeftMat_eq_blockKMinus_mul D hl hdet, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hunit, Matrix.mul_one]

/-- Exact right transfer matrix formula (`\ref{prop:R-ite}`):
$M^{l,l+1} (M^{l+1,l+1})^{-1} = K^+(a, b)$, independent of the subdomain index `l`. -/
theorem schwarzRightMat_mul_inv (D : SubdomainDecomp) (l : ℕ) {κ lam β : ℂ}
    (hdet : schwarzDet κ lam β D.L D.δ ≠ 0) :
    schwarzRightMat κ lam β (D.rightEnd l) *
        (schwarzLocalMat κ lam β (D.leftEnd (l + 1)) (D.rightEnd (l + 1)))⁻¹ =
      blockKPlus (schwarzCoeffA κ lam β D.L D.δ) (schwarzCoeffB κ lam β D.L D.δ) := by
  have hunit : IsUnit (schwarzLocalMat κ lam β (D.leftEnd (l + 1)) (D.rightEnd (l + 1))).det :=
    isUnit_iff_ne_zero.mpr (by rw [det_schwarzLocalMat]; exact hdet)
  rw [schwarzRightMat_eq_blockKPlus_mul D l hdet, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hunit, Matrix.mul_one]

/-- Compact block Toeplitz formulation of the per-mode Schwarz iteration (`\ref{prop:R-ite}`):
the subdomain amplitude relation holds for all $l \in \{0, \dots, N-1\}$ if and only if the
stacked interface vector `schwarzInterfaceVec` evolves via `schwarzIterMatrix D.N a b`. -/
theorem prop_R_ite (D : SubdomainDecomp) {κ lam β : ℂ} (hdet : schwarzDet κ lam β D.L D.δ ≠ 0)
    (A_next A_curr : Fin D.N → Fin 2 → ℂ) :
    (∀ l : Fin D.N,
      schwarzLocalMat κ lam β (D.leftEnd l) (D.rightEnd l) *ᵥ A_next l =
        (if hl : 0 < (l : ℕ) then
          schwarzLeftMat κ lam β (D.leftEnd l) *ᵥ A_curr ⟨(l : ℕ) - 1, by omega⟩
        else 0) +
        (if hr : (l : ℕ) + 1 < D.N then
          schwarzRightMat κ lam β (D.rightEnd l) *ᵥ A_curr ⟨(l : ℕ) + 1, hr⟩
        else 0)) ↔
      schwarzInterfaceVec D κ lam β A_next =
        schwarzIterMatrix D.N (schwarzCoeffA κ lam β D.L D.δ)
          (schwarzCoeffB κ lam β D.L D.δ) *ᵥ schwarzInterfaceVec D κ lam β A_curr := by
  let a := schwarzCoeffA κ lam β D.L D.δ
  let b := schwarzCoeffB κ lam β D.L D.δ
  have hL : ∀ (l : Fin D.N) (hl : 0 < (l : ℕ)),
      schwarzLeftMat κ lam β (D.leftEnd l) *ᵥ A_curr ⟨(l : ℕ) - 1, by omega⟩ =
        blockKMinus a b *ᵥ fun c ↦ schwarzInterfaceVec D κ lam β A_curr
          (⟨(l : ℕ) - 1, by omega⟩, c) := fun l hl ↦ by
    rw [schwarzLeftMat_eq_blockKMinus_mul D hl hdet, ← Matrix.mulVec_mulVec]
    rfl
  have hR : ∀ (l : Fin D.N) (hr : (l : ℕ) + 1 < D.N),
      schwarzRightMat κ lam β (D.rightEnd l) *ᵥ A_curr ⟨(l : ℕ) + 1, hr⟩ =
        blockKPlus a b *ᵥ fun c ↦ schwarzInterfaceVec D κ lam β A_curr (⟨(l : ℕ) + 1, hr⟩, c) :=
    fun l hr ↦ by
    rw [schwarzRightMat_eq_blockKPlus_mul D l hdet, ← Matrix.mulVec_mulVec]
    rfl
  have hRHS : ∀ (l : Fin D.N) (c : Fin 2),
      ((if hl : 0 < (l : ℕ) then
          schwarzLeftMat κ lam β (D.leftEnd l) *ᵥ A_curr ⟨(l : ℕ) - 1, by omega⟩ else 0) +
        (if hr : (l : ℕ) + 1 < D.N then
          schwarzRightMat κ lam β (D.rightEnd l) *ᵥ A_curr ⟨(l : ℕ) + 1, hr⟩ else 0)) c =
        (schwarzIterMatrix D.N a b *ᵥ schwarzInterfaceVec D κ lam β A_curr) (l, c) := by
    intro l c
    rw [Pi.add_apply, schwarzIterMatrix_mulVec_apply]
    fin_cases c
    · simp only [Fin.zero_eta, Fin.isValue]
      have hzR : (if hr : (l : ℕ) + 1 < D.N then
          schwarzRightMat κ lam β (D.rightEnd l) *ᵥ A_curr ⟨(l : ℕ) + 1, hr⟩ else 0) 0 = 0 := by
        split_ifs with hr
        · rw [hR l hr, Matrix.mulVec, dotProduct, Fin.sum_univ_two, blockKPlus_apply,
            blockKPlus_apply]; simp
        · rfl
      rw [hzR, add_zero]
      split_ifs with hl
      · rw [hL l hl, Matrix.mulVec, dotProduct, Fin.sum_univ_two, blockKMinus_apply,
          blockKMinus_apply]
      · rfl
    · simp only [Fin.mk_one, Fin.isValue]
      have hzL : (if hl : 0 < (l : ℕ) then
          schwarzLeftMat κ lam β (D.leftEnd l) *ᵥ A_curr ⟨(l : ℕ) - 1, by omega⟩ else 0) 1 = 0 := by
        split_ifs with hl
        · rw [hL l hl, Matrix.mulVec, dotProduct, Fin.sum_univ_two, blockKMinus_apply,
            blockKMinus_apply]; simp
        · rfl
      rw [hzL, zero_add]
      split_ifs with hr
      · rw [hR l hr, Matrix.mulVec, dotProduct, Fin.sum_univ_two, blockKPlus_apply,
          blockKPlus_apply]
      · rfl
  constructor
  · intro h
    ext ⟨l, c⟩
    rw [schwarzInterfaceVec_apply, h l, hRHS l c]
  · intro h l
    ext c
    have hc := congr_fun h (l, c)
    rw [schwarzInterfaceVec_apply] at hc
    rw [hc, ← hRHS l c]

/-- The global $2N \times 2N$ iteration matrix `schwarzIterMatrix N a b` is block Toeplitz
(`Matrix.IsBlockToeplitz`). -/
theorem isBlockToeplitz_schwarzIterMatrix (N : ℕ) (a b : ℂ) :
    Matrix.IsBlockToeplitz (schwarzIterMatrix N a b) := by
  rw [Matrix.isBlockToeplitz_iff]
  intro i₁ j₁ i₂ j₂ c d heq
  simp only [schwarzIterMatrix_apply]
  split_ifs <;> first | rfl | omega

/-- Construction of a TE Schwarz iterate sequence directly from powers of `schwarzIterMatrix`. -/
theorem isSchwarzIterate_te_of_iterMatrix (D : SubdomainDecomp) {S : Set (ℝ × ℝ)}
    {ν : (ℝ × ℝ) → ℝ × ℝ} {φ : (ℝ × ℝ) → ℂ} {lam β k ε₀ μ₀ lamT : ℂ} {ω : ℝ}
    (hφ : IsNeumannEigenpair S ν φ lam) (hlam : lam ≠ 0) (hβ : β ^ 2 = k ^ 2 - lam)
    (hk : k ^ 2 = ε₀ * μ₀ * (ω : ℂ) ^ 2) (hωμ : (ω : ℂ) * μ₀ ≠ 0)
    (hdet : schwarzDet (Complex.I * β) lamT β D.L D.δ ≠ 0)
    {T : (Vec3R → Vec3C) → (Vec3R → Vec3C)}
    (hT_add : ∀ u v y, T (fun z ↦ u z + v z) y = T u y + T v y)
    (hT_smul : ∀ (c : ℂ) u y, T (fun z ↦ c • u z) y = c • T u y)
    (hTP : ∀ x ∈ waveguideDomain S,
      T (fun y ↦ waveguideModeField β (teModeProfileE (ω : ℂ) μ₀ lam φ) y ⨯₃
        realToComplexVec eXNormal) x =
        lamT • (waveguideModeField β (teModeProfileE (ω : ℂ) μ₀ lam φ) x ⨯₃
          realToComplexVec eXNormal))
    (hTM : ∀ x ∈ waveguideDomain S,
      T (fun y ↦ waveguideModeField (-β) (teModeProfileE (ω : ℂ) μ₀ lam φ) y ⨯₃
        realToComplexVec eXNormal) x =
        lamT • (waveguideModeField (-β) (teModeProfileE (ω : ℂ) μ₀ lam φ) x ⨯₃
          realToComplexVec eXNormal))
    (A₀ : Fin D.N → Fin 2 → ℂ) :
    let a := schwarzCoeffA (Complex.I * β) lamT β D.L D.δ
    let b := schwarzCoeffB (Complex.I * β) lamT β D.L D.δ
    let R := fun n : ℕ ↦ ((schwarzIterMatrix D.N a b) ^ n) *ᵥ
      schwarzInterfaceVec D (Complex.I * β) lamT β A₀
    let A := fun n (l : Fin D.N) ↦
      (schwarzLocalMat (Complex.I * β) lamT β (D.leftEnd l) (D.rightEnd l))⁻¹ *ᵥ
        fun c ↦ R n (l, c)
    IsSchwarzIterate D S ν k T 0 0 0
      (fun n l ↦ modalPairField β (teModeProfileE (ω : ℂ) μ₀ lam φ)
        (teModeProfileE (ω : ℂ) μ₀ lam φ) (A n l)) := by
  intro a b R A
  refine isSchwarzIterate_te_of_recursion D hφ hlam hβ hk hωμ hT_add hT_smul hTP hTM A fun n ↦ ?_
  rw [prop_R_ite D hdet]
  ext ⟨l, c⟩
  have hmul : ∀ m : ℕ, schwarzInterfaceVec D (Complex.I * β) lamT β (A m) (l, c) = R m (l, c) := by
    intro m
    have hunit : IsUnit
        (schwarzLocalMat (Complex.I * β) lamT β (D.leftEnd l) (D.rightEnd l)).det :=
      isUnit_iff_ne_zero.mpr (by rw [det_schwarzLocalMat]; exact hdet)
    dsimp [A]
    rw [schwarzInterfaceVec_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit,
      Matrix.one_mulVec]
  rw [hmul (n + 1)]
  have hvec : schwarzInterfaceVec D (Complex.I * β) lamT β (A n) = R n :=
    funext fun ⟨l', c'⟩ ↦ by
      have hunit : IsUnit
          (schwarzLocalMat (Complex.I * β) lamT β (D.leftEnd l') (D.rightEnd l')).det :=
        isUnit_iff_ne_zero.mpr (by rw [det_schwarzLocalMat]; exact hdet)
      dsimp [A]
      rw [schwarzInterfaceVec_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit,
        Matrix.one_mulVec]
  rw [hvec]
  dsimp [R]
  rw [pow_succ', ← Matrix.mulVec_mulVec]

/-- Construction of a TM Schwarz iterate sequence directly from powers of `schwarzIterMatrix`. -/
theorem isSchwarzIterate_tm_of_iterMatrix (D : SubdomainDecomp) {S : Set (ℝ × ℝ)}
    {ν : (ℝ × ℝ) → ℝ × ℝ} {φ : (ℝ × ℝ) → ℂ} {lam β k ε₀ μ₀ lamT : ℂ} {ω : ℝ}
    (hφ : IsDirichletEigenpair S φ lam) (hlam : lam ≠ 0) (hβ_nz : β ≠ 0)
    (hβ : β ^ 2 = k ^ 2 - lam) (hk : k ^ 2 = ε₀ * μ₀ * (ω : ℂ) ^ 2)
    (htan : ∀ p ∈ frontier S, (ν p).2 • partialY φ p - (ν p).1 • partialZ φ p = 0)
    (hdet : schwarzDet (Complex.I * (k ^ 2 / β)) lamT β D.L D.δ ≠ 0)
    {T : (Vec3R → Vec3C) → (Vec3R → Vec3C)}
    (hT_add : ∀ u v y, T (fun z ↦ u z + v z) y = T u y + T v y)
    (hT_smul : ∀ (c : ℂ) u y, T (fun z ↦ c • u z) y = c • T u y)
    (hTP : ∀ x ∈ waveguideDomain S,
      T (fun y ↦ waveguideModeField β (tmModeProfileE 1 β lam φ) y ⨯₃
        realToComplexVec eXNormal) x =
        lamT • (waveguideModeField β (tmModeProfileE 1 β lam φ) x ⨯₃
          realToComplexVec eXNormal))
    (hTM : ∀ x ∈ waveguideDomain S,
      T (fun y ↦ waveguideModeField (-β) (tmModeProfileE (-1) β lam φ) y ⨯₃
        realToComplexVec eXNormal) x =
        lamT • (waveguideModeField (-β) (tmModeProfileE (-1) β lam φ) x ⨯₃
          realToComplexVec eXNormal))
    (A₀ : Fin D.N → Fin 2 → ℂ) :
    let a := schwarzCoeffA (Complex.I * (k ^ 2 / β)) lamT β D.L D.δ
    let b := schwarzCoeffB (Complex.I * (k ^ 2 / β)) lamT β D.L D.δ
    let R := fun n : ℕ ↦ ((schwarzIterMatrix D.N a b) ^ n) *ᵥ
      schwarzInterfaceVec D (Complex.I * (k ^ 2 / β)) lamT β A₀
    let A := fun n (l : Fin D.N) ↦
      (schwarzLocalMat (Complex.I * (k ^ 2 / β)) lamT β (D.leftEnd l) (D.rightEnd l))⁻¹ *ᵥ
        fun c ↦ R n (l, c)
    IsSchwarzIterate D S ν k T 0 0 0
      (fun n l ↦ modalPairField β (tmModeProfileE 1 β lam φ)
        (tmModeProfileE (-1) β lam φ) (A n l)) := by
  intro a b R A
  refine isSchwarzIterate_tm_of_recursion D hφ hlam hβ_nz hβ hk htan hT_add hT_smul hTP hTM A
    fun n ↦ ?_
  rw [prop_R_ite D hdet]
  ext ⟨l, c⟩
  have hvec : ∀ m : ℕ, schwarzInterfaceVec D (Complex.I * (k ^ 2 / β)) lamT β (A m) = R m := by
    intro m; ext ⟨l', c'⟩
    have hunit : IsUnit (schwarzLocalMat (Complex.I * (k ^ 2 / β)) lamT β
        (D.leftEnd l') (D.rightEnd l')).det :=
      isUnit_iff_ne_zero.mpr (by rw [det_schwarzLocalMat]; exact hdet)
    dsimp [A]
    rw [schwarzInterfaceVec_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit,
      Matrix.one_mulVec]
  rw [hvec (n + 1), hvec n]
  dsimp [R]
  rw [pow_succ', ← Matrix.mulVec_mulVec]

/-- Construction of a TEM Schwarz iterate sequence directly from powers of `schwarzIterMatrix`. -/
theorem isSchwarzIterate_tem_of_iterMatrix (D : SubdomainDecomp) {S : Set (ℝ × ℝ)} (hS : IsOpen S)
    {ν : (ℝ × ℝ) → ℝ × ℝ} {ψ : (ℝ × ℝ) → ℂ} (hψ : ContDiffOn ℝ 2 ψ S)
    (hlap : ∀ p ∈ S, laplacian2D ψ p = 0)
    (hpec_tem : ∀ x : Vec3R, (x 1, x 2) ∈ frontier S →
      temModeProfileE ψ (x 1, x 2) ⨯₃
        realToComplexVec (mkVec3R 0 (ν (x 1, x 2)).1 (ν (x 1, x 2)).2) = 0)
    (hnz : ∃ p ∈ S, temModeProfileE ψ p ⨯₃ realToComplexVec eXNormal ≠ 0)
    {k ε₀ μ₀ lamT : ℂ} {ω : ℝ} (hk : k ^ 2 = ε₀ * μ₀ * (ω : ℂ) ^ 2)
    (hωμ : (ω : ℂ) * μ₀ ≠ 0) (hdet : schwarzDet (Complex.I * k) lamT k D.L D.δ ≠ 0)
    {T : (Vec3R → Vec3C) → (Vec3R → Vec3C)}
    (hT_add : ∀ u v y, T (fun z ↦ u z + v z) y = T u y + T v y)
    (hT_smul : ∀ (c : ℂ) u y, T (fun z ↦ c • u z) y = c • T u y)
    (hTP : ∀ x ∈ waveguideDomain S,
      T (fun y ↦ waveguideModeField k (temModeProfileE ψ) y ⨯₃ realToComplexVec eXNormal) x =
        lamT • (waveguideModeField k (temModeProfileE ψ) x ⨯₃ realToComplexVec eXNormal))
    (hTM : ∀ x ∈ waveguideDomain S,
      T (fun y ↦ waveguideModeField (-k) (temModeProfileE ψ) y ⨯₃ realToComplexVec eXNormal) x =
        lamT • (waveguideModeField (-k) (temModeProfileE ψ) x ⨯₃ realToComplexVec eXNormal))
    (A₀ : Fin D.N → Fin 2 → ℂ) :
    let a := schwarzCoeffA (Complex.I * k) lamT k D.L D.δ
    let b := schwarzCoeffB (Complex.I * k) lamT k D.L D.δ
    let R := fun n : ℕ ↦ ((schwarzIterMatrix D.N a b) ^ n) *ᵥ
      schwarzInterfaceVec D (Complex.I * k) lamT k A₀
    let A := fun n (l : Fin D.N) ↦
      (schwarzLocalMat (Complex.I * k) lamT k (D.leftEnd l) (D.rightEnd l))⁻¹ *ᵥ
        fun c ↦ R n (l, c)
    IsSchwarzIterate D S ν k T 0 0 0
      (fun n l ↦ modalPairField k (temModeProfileE ψ) (temModeProfileE ψ) (A n l)) := by
  intro a b R A
  refine isSchwarzIterate_tem_of_recursion D hS hψ hlap hpec_tem hnz hk hωμ
    hT_add hT_smul hTP hTM A fun n ↦ ?_
  rw [prop_R_ite D hdet]
  ext ⟨l, c⟩
  have hvec : ∀ m : ℕ, schwarzInterfaceVec D (Complex.I * k) lamT k (A m) = R m := by
    intro m; ext ⟨l', c'⟩
    have hunit : IsUnit (schwarzLocalMat (Complex.I * k) lamT k
        (D.leftEnd l') (D.rightEnd l')).det :=
      isUnit_iff_ne_zero.mpr (by rw [det_schwarzLocalMat]; exact hdet)
    dsimp [A]
    rw [schwarzInterfaceVec_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit,
      Matrix.one_mulVec]
  rw [hvec (n + 1), hvec n]
  dsimp [R]
  rw [pow_succ', ← Matrix.mulVec_mulVec]

end BlockToeplitzIteration

/-! ### 2. Maxwell–Helmholtz Dictionary (`cor:MH-dictionary`) -/

section MaxwellHelmholtzDictionary

private def altSignDiag (N : ℕ) : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℂ :=
  Matrix.diagonal fun p ↦ if p.2 = 0 then 1 else -1

private lemma altSignDiag_mul_self (N : ℕ) : altSignDiag N * altSignDiag N = 1 := by
  rw [altSignDiag, Matrix.diagonal_mul_diagonal]
  ext ⟨i, c⟩ ⟨j, d⟩
  simp only [Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with h1
  · simp
  · simp
  · simp

private lemma altSignDiag_conj_schwarzIterMatrix (N : ℕ) (a b : ℂ) :
    altSignDiag N * schwarzIterMatrix N a b * altSignDiag N = schwarzIterMatrix N (-a) b := by
  ext ⟨i, c⟩ ⟨j, d⟩
  rw [altSignDiag, Matrix.mul_diagonal, Matrix.diagonal_mul]
  fin_cases c <;> fin_cases d <;>
    simp [schwarzIterMatrix_apply, blockKPlus_apply, blockKMinus_apply] <;>
    split_ifs <;> simp

/-- Diagonal similarity (`J = diag(1, -1)`): flipping `a ↦ -a` preserves the exact complex
spectrum of `schwarzIterMatrix N a b` for every finite `N`. -/
theorem spectrum_schwarzIterMatrix_neg_fst (N : ℕ) (a b : ℂ) :
    spectrum ℂ (schwarzIterMatrix N (-a) b) = spectrum ℂ (schwarzIterMatrix N a b) := by
  have hsub : ∀ x y : ℂ,
      altSignDiag N * schwarzIterMatrix N x y * altSignDiag N = schwarzIterMatrix N (-x) y →
      spectrum ℂ (schwarzIterMatrix N (-x) y) ⊆ spectrum ℂ (schwarzIterMatrix N x y) := by
    intro x y hconj μ hμ
    rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hμ ⊢
    obtain ⟨v, hv_ne, hv_eq⟩ := hμ
    refine ⟨altSignDiag N *ᵥ v, fun hv0 ↦ hv_ne ?_, ?_⟩
    · calc
        v = (altSignDiag N * altSignDiag N) *ᵥ v := by
          rw [altSignDiag_mul_self, Matrix.one_mulVec]
        _ = altSignDiag N *ᵥ (altSignDiag N *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hv0, Matrix.mulVec_zero]
    · calc
        schwarzIterMatrix N x y *ᵥ (altSignDiag N *ᵥ v)
            = (schwarzIterMatrix N x y * altSignDiag N) *ᵥ v := Matrix.mulVec_mulVec _ _ _
        _ = (altSignDiag N * altSignDiag N * schwarzIterMatrix N x y * altSignDiag N) *ᵥ v := by
          rw [altSignDiag_mul_self, Matrix.one_mul]
        _ = (altSignDiag N * (altSignDiag N * schwarzIterMatrix N x y * altSignDiag N)) *ᵥ v := by
          simp only [Matrix.mul_assoc]
        _ = altSignDiag N *ᵥ ((altSignDiag N * schwarzIterMatrix N x y * altSignDiag N) *ᵥ v) :=
          (Matrix.mulVec_mulVec _ _ _).symm
        _ = altSignDiag N *ᵥ (schwarzIterMatrix N (-x) y *ᵥ v) := by rw [hconj]
        _ = altSignDiag N *ᵥ (μ • v) := by rw [hv_eq]
        _ = μ • (altSignDiag N *ᵥ v) := Matrix.mulVec_smul _ _ _
  refine Set.Subset.antisymm (hsub a b (altSignDiag_conj_schwarzIterMatrix N a b)) ?_
  have h := hsub (-a) b (by simpa using altSignDiag_conj_schwarzIterMatrix N (-a) b)
  simpa using h

/-- Equality of finite-$N$ spectral radii under `a ↦ -a`. -/
theorem spectralRadius_schwarzIterMatrix_neg_fst (N : ℕ) (a b : ℂ) :
    spectralRadius ℂ (schwarzIterMatrix N (-a) b) = spectralRadius ℂ (schwarzIterMatrix N a b) := by
  rw [spectralRadius_eq_of_unital, spectralRadius_eq_of_unital,
    spectrum_schwarzIterMatrix_neg_fst]

private lemma div_I_eq (z : ℂ) : z / Complex.I = -Complex.I * z := by
  rw [div_eq_mul_inv, Complex.inv_I]; ring

/-- Maxwell–Helmholtz dictionary for impedance transmission (`paper_SciComp.tex:1011-1044`,
`\ref{cor:MH-dictionary}`(a)): with the `v3` correspondence
$\eta_i^{\rm TE} \leftrightarrow \eta_i^{\rm TM} = i k^2 / \beta_i^{\rm TM} =
-k^2 / \eta_i^{\rm TE}$, when $\beta \ne 0$ and $k \ne 0$,
$a^{\rm TE}(\eta_{\rm TE}) = -a^{\rm TM}(\eta_{\rm TM})$,
$b^{\rm TE}(\eta_{\rm TE}) = b^{\rm TM}(\eta_{\rm TM})$, the limiting convergence factor
$\max(\|a \pm b\|)$ coincides, and the finite-$N$ spectrum and spectral radius of
`schwarzIterMatrix` coincide for TE and TM. -/
theorem cor_MH_dictionary_impedance {k β : ℂ} (hk : k ≠ 0) (hβ : β ≠ 0) (L δ : ℂ)
    (hdet : schwarzDet (Complex.I * β) (-Complex.I * k) β L δ ≠ 0) (N : ℕ) :
    let κTE := Complex.I * β
    let κTM := -(k ^ 2 / κTE)
    let lam := -Complex.I * k
    let aTE := schwarzCoeffA κTE lam β L δ
    let bTE := schwarzCoeffB κTE lam β L δ
    let aTM := schwarzCoeffA κTM lam β L δ
    let bTM := schwarzCoeffB κTM lam β L δ
    κTM = Complex.I * (k ^ 2 / β) ∧
      aTE = -aTM ∧ bTE = bTM ∧
      max ‖aTE + bTE‖ ‖aTE - bTE‖ = max ‖aTM + bTM‖ ‖aTM - bTM‖ ∧
      spectrum ℂ (schwarzIterMatrix N aTM bTM) = spectrum ℂ (schwarzIterMatrix N aTE bTE) ∧
      spectralRadius ℂ (schwarzIterMatrix N aTM bTM) =
        spectralRadius ℂ (schwarzIterMatrix N aTE bTE) := by
  intro κTE κTM lam aTE bTE aTM bTM
  have hκTM : κTM = Complex.I * (k ^ 2 / β) := by
    dsimp [κTM, κTE]
    rw [div_mul_eq_div_div, div_I_eq, neg_mul, neg_div, neg_neg]
    ring
  have hsc : k ^ 2 / β ^ 2 ≠ 0 := div_ne_zero (pow_ne_zero 2 hk) (pow_ne_zero 2 hβ)
  have hD : schwarzDet κTM lam β L δ = (k ^ 2 / β ^ 2) * schwarzDet κTE lam β L δ := by
    rw [schwarzDet_def, schwarzDet_def, hκTM]
    have h1 : (Complex.I * (k ^ 2 / β) + lam) ^ 2 =
        (k ^ 2 / β ^ 2) * (κTE + lam) ^ 2 := by
      dsimp [κTE, lam]; field_simp; ring
    have h2 : (-(Complex.I * (k ^ 2 / β)) + lam) ^ 2 =
        (k ^ 2 / β ^ 2) * (-κTE + lam) ^ 2 := by
      dsimp [κTE, lam]; field_simp; ring
    rw [h1, h2]; ring
  have hD_TM : schwarzDet κTM lam β L δ ≠ 0 := by
    rw [hD]; exact mul_ne_zero hsc hdet
  have ha : aTE = -aTM := by
    dsimp [aTE, aTM]
    rw [schwarzCoeffA_def, schwarzCoeffA_def, ← neg_div, div_eq_div_iff hdet hD_TM, hD, hκTM]
    dsimp [κTE, lam]; field_simp; ring
  have hb : bTE = bTM := by
    dsimp [bTE, bTM]
    rw [schwarzCoeffB_def, schwarzCoeffB_def, div_eq_div_iff hdet hD_TM, hD, hκTM]
    dsimp [κTE, lam]; field_simp; ring
  have hmax : max ‖aTE + bTE‖ ‖aTE - bTE‖ = max ‖aTM + bTM‖ ‖aTM - bTM‖ := by
    rw [ha, hb, show -aTM + bTM = -(aTM - bTM) by ring, show -aTM - bTM = -(aTM + bTM) by ring,
      norm_neg, norm_neg, max_comm]
  have hspec : spectrum ℂ (schwarzIterMatrix N aTM bTM) =
      spectrum ℂ (schwarzIterMatrix N aTE bTE) := by
    rw [ha, hb]; exact (spectrum_schwarzIterMatrix_neg_fst N aTM bTM).symm
  have hrad : spectralRadius ℂ (schwarzIterMatrix N aTM bTM) =
      spectralRadius ℂ (schwarzIterMatrix N aTE bTE) := by
    rw [ha, hb]; exact (spectralRadius_schwarzIterMatrix_neg_fst N aTM bTM).symm
  exact ⟨hκTM, ha, hb, hmax, hspec, hrad⟩

/-- Maxwell–Helmholtz dictionary for PML transmission (`paper_SciComp.tex:1011-1044`,
`\ref{cor:MH-dictionary}`(b)): with the `v3` correspondence
$\eta_i^{\rm TE} \leftrightarrow \eta_i^{\rm TM} = i k^2 / \beta_i^{\rm TM} =
-k^2 / \eta_i^{\rm TE}$, under PML $\lambda^{\rm TE} = -i\beta c$ and
$\lambda^{\rm TM} = -i(k^2/\beta)c$, one has $a^{\rm TE} = a^{\rm TM}$, $b^{\rm TE} = b^{\rm TM}$,
identical iteration matrix $I^{\rm TE} = I^{\rm TM}$, the same limiting convergence factor, and
identical finite-$N$ spectrum/spectral radius. -/
theorem cor_MH_dictionary_pml {k β : ℂ} (hk : k ≠ 0) (hβ : β ≠ 0) (c L δ : ℂ)
    (hdet : schwarzDet (Complex.I * β) (-Complex.I * β * c) β L δ ≠ 0) (N : ℕ) :
    let κTE := Complex.I * β
    let κTM := -(k ^ 2 / κTE)
    let lamTE := -Complex.I * β * c
    let lamTM := -Complex.I * (k ^ 2 / β) * c
    let aTE := schwarzCoeffA κTE lamTE β L δ
    let bTE := schwarzCoeffB κTE lamTE β L δ
    let aTM := schwarzCoeffA κTM lamTM β L δ
    let bTM := schwarzCoeffB κTM lamTM β L δ
    κTM = Complex.I * (k ^ 2 / β) ∧
      aTE = aTM ∧ bTE = bTM ∧
      max ‖aTE + bTE‖ ‖aTE - bTE‖ = max ‖aTM + bTM‖ ‖aTM - bTM‖ ∧
      spectrum ℂ (schwarzIterMatrix N aTM bTM) = spectrum ℂ (schwarzIterMatrix N aTE bTE) ∧
      spectralRadius ℂ (schwarzIterMatrix N aTM bTM) =
        spectralRadius ℂ (schwarzIterMatrix N aTE bTE) := by
  intro κTE κTM lamTE lamTM aTE bTE aTM bTM
  have hκTM : κTM = Complex.I * (k ^ 2 / β) := by
    dsimp [κTM, κTE]; rw [div_mul_eq_div_div, div_I_eq, neg_mul, neg_div, neg_neg]; ring
  have hsc : k ^ 4 / β ^ 4 ≠ 0 := div_ne_zero (pow_ne_zero 4 hk) (pow_ne_zero 4 hβ)
  have hD : schwarzDet κTM lamTM β L δ = (k ^ 4 / β ^ 4) * schwarzDet κTE lamTE β L δ := by
    rw [schwarzDet_def, schwarzDet_def, hκTM]
    have h1 : (Complex.I * (k ^ 2 / β) + lamTM) ^ 2 =
        (k ^ 4 / β ^ 4) * (κTE + lamTE) ^ 2 := by
      dsimp [κTE, lamTE, lamTM]; field_simp
    have h2 : (-(Complex.I * (k ^ 2 / β)) + lamTM) ^ 2 =
        (k ^ 4 / β ^ 4) * (-κTE + lamTE) ^ 2 := by
      dsimp [κTE, lamTE, lamTM]; field_simp
    rw [h1, h2]; ring
  have hD_TM : schwarzDet κTM lamTM β L δ ≠ 0 := by
    rw [hD]; exact mul_ne_zero hsc hdet
  have ha : aTE = aTM := by
    dsimp [aTE, aTM]
    rw [schwarzCoeffA_def, schwarzCoeffA_def, div_eq_div_iff hdet hD_TM, hD, hκTM]
    dsimp [κTE, lamTE, lamTM]; field_simp
  have hb : bTE = bTM := by
    dsimp [bTE, bTM]
    rw [schwarzCoeffB_def, schwarzCoeffB_def, div_eq_div_iff hdet hD_TM, hD, hκTM]
    dsimp [κTE, lamTE, lamTM]; field_simp
  exact ⟨hκTM, ha, hb, by rw [ha, hb], by rw [ha, hb], by rw [ha, hb]⟩

private lemma exp_neg_log_two_C : Complex.exp (-(Real.log 2 : ℂ)) = (1 / 2 : ℂ) := by
  rw [show -(Real.log 2 : ℂ) = ((-Real.log 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp,
    Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

private lemma exp_log_two_C : Complex.exp ((Real.log 2 : ℂ)) = (2 : ℂ) := by
  rw [← Complex.ofReal_exp, Real.exp_log (by norm_num)]
  norm_num

/-- Maxwell–Helmholtz dictionary for concrete PML modal symbols (`paper_SciComp.tex:1041`,
`\ref{cor:MH-dictionary}`(b)): instantiating `cor_MH_dictionary_pml` with `ModalFamily.eta`
and `pmlModalSymbolTE` / `pmlModalSymbolTM` gives $a^{\rm TE} = a^{\rm TM}$,
$b^{\rm TE} = b^{\rm TM}$, $I^{\rm TE} = I^{\rm TM}$, and equal limiting convergence factor,
finite-$N$ spectrum, and spectral radius. -/
theorem cor_MH_dictionary_pml_symbols {k β : ℂ} (hk : k ≠ 0) (hβ : β ≠ 0) (σ ℓ L δ : ℂ)
    (hdet : schwarzDet (ModalFamily.TE.eta k β) (pmlModalSymbolTE β σ ℓ) β L δ ≠ 0) (N : ℕ) :
    let aTE := schwarzCoeffA (ModalFamily.TE.eta k β) (pmlModalSymbolTE β σ ℓ) β L δ
    let bTE := schwarzCoeffB (ModalFamily.TE.eta k β) (pmlModalSymbolTE β σ ℓ) β L δ
    let aTM := schwarzCoeffA (ModalFamily.TM.eta k β) (pmlModalSymbolTM k β σ ℓ) β L δ
    let bTM := schwarzCoeffB (ModalFamily.TM.eta k β) (pmlModalSymbolTM k β σ ℓ) β L δ
    aTE = aTM ∧ bTE = bTM ∧
      max ‖aTE + bTE‖ ‖aTE - bTE‖ = max ‖aTM + bTM‖ ‖aTM - bTM‖ ∧
      schwarzIterMatrix N aTM bTM = schwarzIterMatrix N aTE bTE ∧
      spectrum ℂ (schwarzIterMatrix N aTM bTM) = spectrum ℂ (schwarzIterMatrix N aTE bTE) ∧
      spectralRadius ℂ (schwarzIterMatrix N aTM bTM) =
        spectralRadius ℂ (schwarzIterMatrix N aTE bTE) := by
  intro aTE bTE aTM bTM
  have hdet' : schwarzDet (Complex.I * β) (-Complex.I * β * pmlModalFactor β σ ℓ) β L δ ≠ 0 := by
    simpa [ModalFamily.eta_te, pmlModalSymbolTE_def] using hdet
  have hd := cor_MH_dictionary_pml hk hβ (pmlModalFactor β σ ℓ) L δ hdet' N
  have haTE_eq : aTE =
      schwarzCoeffA (Complex.I * β) (-Complex.I * β * pmlModalFactor β σ ℓ) β L δ := by
    simp [aTE, ModalFamily.eta_te, pmlModalSymbolTE_def]
  have hbTE_eq : bTE =
      schwarzCoeffB (Complex.I * β) (-Complex.I * β * pmlModalFactor β σ ℓ) β L δ := by
    simp [bTE, ModalFamily.eta_te, pmlModalSymbolTE_def]
  have haTM_eq : aTM = schwarzCoeffA (-(k ^ 2 / (Complex.I * β)))
      (-Complex.I * (k ^ 2 / β) * pmlModalFactor β σ ℓ) β L δ := by
    simp [aTM, ModalFamily.eta_tm, pmlModalSymbolTM_def, hd.1]
  have hbTM_eq : bTM = schwarzCoeffB (-(k ^ 2 / (Complex.I * β)))
      (-Complex.I * (k ^ 2 / β) * pmlModalFactor β σ ℓ) β L δ := by
    simp [bTM, ModalFamily.eta_tm, pmlModalSymbolTM_def, hd.1]
  rw [haTE_eq, hbTE_eq, haTM_eq, hbTM_eq]
  refine ⟨hd.2.1, hd.2.2.1, hd.2.2.2.1, ?_, hd.2.2.2.2.1, hd.2.2.2.2.2⟩
  rw [hd.2.1, hd.2.2.1]

/-- TEM-to-TE correspondence (`paper_SciComp.tex:1043`, `\ref{cor:MH-dictionary}`): TEM modes
share the curl-diagonalization symbol $\eta_i^{\rm TEM} = i k$ and axial wavenumber
$\beta_i^{\rm TEM} = k$ of a TE mode evaluated at $\beta = k$. -/
theorem cor_MH_dictionary_tem (k β : ℂ) :
    ModalFamily.TEM.eta k β = ModalFamily.TE.eta k k ∧
      ModalFamily.TEM.axialWavenumber k β = ModalFamily.TE.axialWavenumber k k := by
  simp

end MaxwellHelmholtzDictionary

/-! ### 3. Limiting Spectrum and Infinite-PML Nilpotency (`thm:spectre-limit`, `prop:nilpotent`) -/

section LimitingSpectrumAndNilpotency

/-- Modal limiting spectrum theorem (`\ref{thm:spectre-limit}`): for any subdomain geometry `D`
and modal parameters `(κ, lam, β)` with `a := schwarzCoeffA κ lam β D.L D.δ ≠ 0` and
`b := schwarzCoeffB κ lam β D.L D.δ ≠ 0`, the spectral radius of `schwarzIterMatrix N a b`
converges as $N \to \infty$ to $\max(\|a + b\|, \|a - b\|)$, and is uniformly `< 1` whenever
$\max(\|a + b\|, \|a - b\|) < 1$ (weak scalability). -/
theorem thm_spectre_limit_modal (D : SubdomainDecomp) {κ lam β : ℂ}
    (ha : schwarzCoeffA κ lam β D.L D.δ ≠ 0) (hb : schwarzCoeffB κ lam β D.L D.δ ≠ 0) :
    let a := schwarzCoeffA κ lam β D.L D.δ
    let b := schwarzCoeffB κ lam β D.L D.δ
    Filter.Tendsto (fun N : ℕ ↦ (spectralRadius ℂ (schwarzIterMatrix N a b)).toReal)
      Filter.atTop (nhds (max ‖a + b‖ ‖a - b‖)) ∧
      (max ‖a + b‖ ‖a - b‖ < 1 → ∀ N : ℕ, spectralRadius ℂ (schwarzIterMatrix N a b) < 1) :=
  ⟨tendsto_spectralRadius_schwarzIterMatrix_toReal ha hb,
    fun h N ↦ spectralRadius_schwarzIterMatrix_lt_one_of_max_lt_one N h⟩

/-- Explicit one-sided shift equations for `schwarzIterMatrix N 0 b`
(`paper_SciComp.tex:1149-1159` in the proof of `\ref{prop:nilpotent}`): when $a = 0$, the two
extreme components `(0, 0)` and `(N - 1, 1)` vanish, left-going components shift to `(l + 1, 0)`
scaled by `b`, and right-going components shift to `(l, 1)` scaled by `b`. -/
theorem schwarzIterMatrix_zero_mulVec_eq {N : ℕ} (hN : 1 ≤ N) (b : ℂ)
    (R : Fin N × Fin 2 → ℂ) :
    let I := schwarzIterMatrix N 0 b
    (I *ᵥ R) (⟨0, hN⟩, 0) = 0 ∧
      (I *ᵥ R) (⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩, 1) = 0 ∧
      (∀ (l : ℕ) (hl : l + 1 < N),
        (I *ᵥ R) (⟨l + 1, hl⟩, 0) = b * R (⟨l, Nat.lt_of_succ_lt hl⟩, 0)) ∧
      (∀ (l : ℕ) (hl : l + 1 < N),
        (I *ᵥ R) (⟨l, Nat.lt_of_succ_lt hl⟩, 1) = b * R (⟨l + 1, hl⟩, 1)) := by
  intro I
  refine ⟨schwarzIterMatrix_mulVec_zero_fst hN 0 b R,
    schwarzIterMatrix_mulVec_last_snd hN 0 b R, fun l hl ↦ ?_, fun l hl ↦ ?_⟩
  · simp [I, schwarzIterMatrix_mulVec_succ_fst 0 b R hl]
  · simp [I, schwarzIterMatrix_mulVec_lt_snd 0 b R hl]

/-- Infinite-PML nilpotency proposition (`paper_SciComp.tex:1104-1118`, `\ref{prop:nilpotent}`):
in `v3`, $\lambda_i^{\rm T} = -\eta_i^{\rm T}$ is stated directly, and for any
`D : SubdomainDecomp` and $\kappa \ne 0$, at $\lambda = -\kappa$ one has `schwarzDet ≠ 0`,
$a = 0$, $b = e^{i\beta(L+\delta)}$ (Note 2 vs. literal $e^{-i\beta(L+\delta)}$ in
`paper_SciComp.tex:1111`), `[schwarzIterMatrix D.N 0 b]^D.N = 0`, `spectralRadius = 0`, and
every Schwarz iterate reaches `0` in at most `D.N` steps. -/
theorem prop_nilpotent_infinite_pml (D : SubdomainDecomp) {κ β : ℂ} (hκ : κ ≠ 0) :
    let a := schwarzCoeffA κ (-κ) β D.L D.δ
    let b := schwarzCoeffB κ (-κ) β D.L D.δ
    schwarzDet κ (-κ) β D.L D.δ ≠ 0 ∧
      a = 0 ∧
      b = Complex.exp (Complex.I * β * ((D.L + D.δ : ℝ) : ℂ)) ∧
      (schwarzIterMatrix D.N a b) ^ D.N = 0 ∧
      spectralRadius ℂ (schwarzIterMatrix D.N a b) = 0 ∧
      ∀ A : ℕ → Fin D.N → Fin 2 → ℂ,
        (∀ n (l : Fin D.N),
          schwarzLocalMat κ (-κ) β (D.leftEnd l) (D.rightEnd l) *ᵥ A (n + 1) l =
            (if hl : 0 < (l : ℕ) then
              schwarzLeftMat κ (-κ) β (D.leftEnd l) *ᵥ A n ⟨(l : ℕ) - 1, by omega⟩
            else 0) +
            (if hr : (l : ℕ) + 1 < D.N then
              schwarzRightMat κ (-κ) β (D.rightEnd l) *ᵥ A n ⟨(l : ℕ) + 1, hr⟩
            else 0)) →
        schwarzInterfaceVec D κ (-κ) β (A D.N) = 0 ∧ ∀ l : Fin D.N, A D.N l = 0 := by
  intro a b
  have h2κ : (-κ + (-κ)) ^ 2 ≠ 0 := by
    rw [show -κ + -κ = -(2 * κ) by ring, neg_sq, mul_pow, ne_eq, mul_eq_zero]
    exact not_or.mpr ⟨by norm_num, pow_ne_zero 2 hκ⟩
  have hdet : schwarzDet κ (-κ) β D.L D.δ ≠ 0 := by
    rw [schwarzDet_def, add_neg_cancel, zero_pow two_ne_zero, zero_mul, zero_sub, neg_ne_zero]
    exact mul_ne_zero h2κ (Complex.exp_ne_zero _)
  have ha : a = 0 := by
    dsimp [a]; rw [schwarzCoeffA_def, neg_sq, sub_self, zero_mul, zero_div]
  have hb : b = Complex.exp (Complex.I * β * ((D.L + D.δ : ℝ) : ℂ)) := by
    dsimp [b]
    rw [schwarzCoeffB_def, schwarzDet_def, add_neg_cancel, zero_pow two_ne_zero, zero_mul,
      zero_mul, zero_sub, zero_sub, neg_div_neg_eq, show -κ - κ = -(2 * κ) by ring,
      show -κ + -κ = -(2 * κ) by ring, neg_sq,
      mul_div_mul_left _ _ (show (2 * κ) ^ 2 ≠ 0 by
        rw [mul_pow]; exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hκ)),
      div_eq_mul_inv, ← Complex.exp_neg]
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hpow : (schwarzIterMatrix D.N a b) ^ D.N = 0 := by
    rw [ha]; exact schwarzIterMatrix_zero_pow D.N b
  have hrad : spectralRadius ℂ (schwarzIterMatrix D.N a b) = 0 := by
    rw [ha]; exact spectralRadius_schwarzIterMatrix_zero D.N b
  refine ⟨hdet, ha, hb, hpow, hrad, fun A hrec ↦ ?_⟩
  have hR : ∀ n : ℕ, schwarzInterfaceVec D κ (-κ) β (A n) =
      ((schwarzIterMatrix D.N a b) ^ n) *ᵥ schwarzInterfaceVec D κ (-κ) β (A 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep := (prop_R_ite D hdet (A (n + 1)) (A n)).mp (hrec n)
      rw [hstep, ih, Matrix.mulVec_mulVec, ← pow_succ']
  have hRN : schwarzInterfaceVec D κ (-κ) β (A D.N) = 0 := by
    rw [hR D.N, hpow, Matrix.zero_mulVec]
  refine ⟨hRN, fun l ↦ ?_⟩
  have hunit : IsUnit (schwarzLocalMat κ (-κ) β (D.leftEnd l) (D.rightEnd l)).det :=
    isUnit_iff_ne_zero.mpr (by rw [det_schwarzLocalMat]; exact hdet)
  have hMl : schwarzLocalMat κ (-κ) β (D.leftEnd l) (D.rightEnd l) *ᵥ A D.N l = 0 := by
    ext c; exact congr_fun hRN (l, c)
  calc
    A D.N l = ((schwarzLocalMat κ (-κ) β (D.leftEnd l) (D.rightEnd l))⁻¹ *
        schwarzLocalMat κ (-κ) β (D.leftEnd l) (D.rightEnd l)) *ᵥ A D.N l := by
      rw [Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
    _ = _ := by rw [← Matrix.mulVec_mulVec, hMl, Matrix.mulVec_zero]

/-- **Note 2 disproof** (`paper_SciComp.tex:1104-1131`, `arXiv:2502.15548v3`,
`\ref{prop:nilpotent}`): at $\beta = 1 + i, \sigma = 1, L = 1, \delta = 1$ with $\eta = i\beta$,
the PML damping condition $\mathrm{Re}(i\beta(1 + i\sigma)) < 0$ holds and the infinite-PML
limit of `pmlModalSymbolTE β σ ℓ` is $-\eta$, giving $a = 0$ and
$b = e^{i\beta(L+\delta)} \ne e^{-i\beta(L+\delta)}$ (refuting the sign in the displayed
formula $b^{\rm T} = e^{-i\beta(L+\delta)}$). -/
theorem erratum_nilpotent_limit_disproof :
    let β : ℂ := 1 + Complex.I
    let σ : ℂ := 1
    let L : ℝ := 1
    let δ : ℝ := 1
    let η : ℂ := Complex.I * β
    (Complex.I * β * (1 + Complex.I * σ)).re < 0 ∧
      Filter.Tendsto (fun ℓ : ℝ ↦ pmlModalSymbolTE β σ (ℓ : ℂ)) Filter.atTop (nhds (-η)) ∧
      schwarzCoeffA η (-η) β L δ = 0 ∧
      schwarzCoeffB η (-η) β L δ = Complex.exp (Complex.I * β * ((L + δ : ℝ) : ℂ)) ∧
      schwarzCoeffB η (-η) β L δ ≠ Complex.exp (-Complex.I * β * ((L + δ : ℝ) : ℂ)) := by
  intro β σ L δ η
  have hre : (Complex.I * β * (1 + Complex.I * σ)).re < 0 := by
    have h : Complex.I * β * (1 + Complex.I * σ) = -2 := by
      dsimp [β, σ]; rw [Complex.ext_iff]; simp; norm_num
    rw [h]; norm_num
  have hη : η ≠ 0 := by
    dsimp [η, β]; intro h0; have him := congr_arg Complex.im h0; simp at him
  let D : SubdomainDecomp := ⟨1, le_rfl, 0, L, by norm_num, δ, by norm_num⟩
  have hnil := prop_nilpotent_infinite_pml D hη (β := β)
  have hb_ne : Complex.exp (Complex.I * β * ((L + δ : ℝ) : ℂ)) ≠
      Complex.exp (-Complex.I * β * ((L + δ : ℝ) : ℂ)) := by
    intro heq
    have hnorm := congr_arg (fun z : ℂ ↦ ‖z‖) heq
    rw [Complex.norm_exp, Complex.norm_exp] at hnorm
    have hre1 : (Complex.I * β * ((L + δ : ℝ) : ℂ)).re = -2 := by
      dsimp [β, L, δ]; norm_num
    have hre2 : (-Complex.I * β * ((L + δ : ℝ) : ℂ)).re = 2 := by
      dsimp [β, L, δ]; norm_num
    rw [hre1, hre2, Real.exp_injective.eq_iff] at hnorm
    norm_num at hnorm
  refine ⟨hre, ?_, hnil.2.1, hnil.2.2.1, ?_⟩
  · simpa [η] using tendsto_pmlModalSymbolTE_atTop hre
  · rw [hnil.2.2.1]; exact hb_ne

end LimitingSpectrumAndNilpotency

/-! ### 4. End-to-End Joint Non-Vacuity Witnesses (TE, TM, and Coaxial TEM) -/

section EndToEndWitnesses

private lemma rectCrossSection_dirichlet_tangential_zero :
    ∀ p ∈ frontier rectCrossSection,
      (rectNormal p).2 • partialY rectDirichletFn p -
        (rectNormal p).1 • partialZ rectDirichletFn p = 0 := by
  intro p hp
  have h1 : ∀ f g : ℝ → ℝ, ∀ f' g' : ℝ,
      HasDerivAt f f' p.1 → HasDerivAt g g' p.2 →
      HasFDerivAt (fun q : ℝ × ℝ ↦ ((f q.1 * g q.2 : ℝ) : ℂ))
        (((f' * g p.2 : ℝ) : ℂ) • (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) +
          ((f p.1 * g' : ℝ) : ℂ) • (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))) p :=
    fun f g f' g' hf hg ↦ (Complex.ofRealCLM.hasFDerivAt.comp p
      ((hf.comp_hasFDerivAt p (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).mul
        (hg.comp_hasFDerivAt p (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt))).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [Complex.ofReal_mul]; ring)
  have hfd := h1 Real.sin Real.sin (Real.cos p.1) (Real.cos p.2)
    (Real.hasDerivAt_sin p.1) (Real.hasDerivAt_sin p.2)
  have hY : partialY rectDirichletFn p = ((Real.cos p.1 * Real.sin p.2 : ℝ) : ℂ) := by
    rw [partialY_def, show rectDirichletFn = fun q ↦ ((Real.sin q.1 * Real.sin q.2 : ℝ) : ℂ)
      from funext rectDirichletFn_def, hfd.fderiv]; simp
  have hZ : partialZ rectDirichletFn p = ((Real.sin p.1 * Real.cos p.2 : ℝ) : ℂ) := by
    rw [partialZ_def, show rectDirichletFn = fun q ↦ ((Real.sin q.1 * Real.sin q.2 : ℝ) : ℂ)
      from funext rectDirichletFn_def, hfd.fderiv]; simp
  have hfr : p.1 = 0 ∨ p.1 = Real.pi ∨ p.2 = 0 ∨ p.2 = Real.pi := by
    rw [frontier, rectCrossSection_def, (isOpen_Ioo.prod isOpen_Ioo).interior_eq,
      closure_prod_eq, closure_Ioo Real.pi_pos.ne] at hp
    rcases hp with ⟨⟨⟨h0, hπ⟩, ⟨h20, h2π⟩⟩, hnot⟩
    by_contra hn; push Not at hn
    exact hnot ⟨⟨lt_of_le_of_ne h0 (Ne.symm hn.1), lt_of_le_of_ne hπ hn.2.1⟩,
      ⟨lt_of_le_of_ne h20 (Ne.symm hn.2.2.1), lt_of_le_of_ne h2π hn.2.2.2⟩⟩
  rw [hY, hZ, rectNormal_def]
  split_ifs with h0 hπ h20
  · simp [h0]
  · simp [hπ]
  · simp [h20]
  · have h2π : p.2 = Real.pi := by
      rcases hfr with h | h | h | h
      · exact absurd h h0
      · exact absurd h hπ
      · exact absurd h h20
      · exact h
    simp [h2π]

/-- End-to-end joint non-vacuity witness connecting Maxwell's equations, subdomain decomposition
(`N = 2`), `IsSchwarzIterate` evolution from `schwarzIterMatrix`, `IsBlockToeplitz`, impedance
weak scalability ($\max\|a \pm b\| = \sqrt{4/13} < 1$), and Maxwell–Helmholtz dictionary equality on
$S = (0, \pi) \times (0, \pi)$ with $\omega = k = 1, \lambda = 2, \beta = i, L = \delta = \ln 2$. -/
theorem waveguide_dd_joint_witness (A₀ : Fin 2 → Fin 2 → ℂ) :
    let S := rectCrossSection
    let ν := rectNormal
    let D : SubdomainDecomp := ⟨2, by omega, 0, Real.log 2, Real.log_pos (by norm_num),
      Real.log 2, Real.log_pos (by norm_num)⟩
    let k : ℂ := 1
    let β : ℂ := Complex.I
    let lamT : ℂ := -Complex.I * k
    let aTE := schwarzCoeffA (Complex.I * β) lamT β D.L D.δ
    let bTE := schwarzCoeffB (Complex.I * β) lamT β D.L D.δ
    let aTM := schwarzCoeffA (Complex.I * (k ^ 2 / β)) lamT β D.L D.δ
    let bTM := schwarzCoeffB (Complex.I * (k ^ 2 / β)) lamT β D.L D.δ
    let R := fun n : ℕ ↦ ((schwarzIterMatrix 2 aTE bTE) ^ n) *ᵥ
      schwarzInterfaceVec D (Complex.I * β) lamT β A₀
    let A := fun n (l : Fin 2) ↦
      (schwarzLocalMat (Complex.I * β) lamT β (D.leftEnd l) (D.rightEnd l))⁻¹ *ᵥ
        fun c ↦ R n (l, c)
    let U_te := teModeProfileE 1 1 2 rectNeumannFn
    (D.subdomain S 0 ∩ D.subdomain S 1).Nonempty ∧
      (∀ x : Vec3R, x ∈ D.globalDomain S ↔ ∃ l : Fin 2, x ∈ D.subdomain S l) ∧
      Matrix.IsBlockToeplitz (schwarzIterMatrix 2 aTE bTE) ∧
      IsSchwarzIterate D S ν k (impedanceTransOp k) 0 0 0
        (fun n l ↦ modalPairField β U_te U_te (A n l)) ∧
      aTE = -(6 / 13 : ℂ) * Complex.I ∧
      bTE = (4 / 13 : ℂ) ∧
      max ‖aTE + bTE‖ ‖aTE - bTE‖ = Real.sqrt (4 / 13) ∧
      max ‖aTE + bTE‖ ‖aTE - bTE‖ < 1 ∧
      (∀ N : ℕ, spectralRadius ℂ (schwarzIterMatrix N aTE bTE) < 1) ∧
      Filter.Tendsto (fun N : ℕ ↦ (spectralRadius ℂ (schwarzIterMatrix N aTE bTE)).toReal)
        Filter.atTop (nhds (Real.sqrt (4 / 13))) ∧
      aTM = -aTE ∧ bTM = bTE ∧
      (∀ N : ℕ, spectrum ℂ (schwarzIterMatrix N aTM bTM) =
        spectrum ℂ (schwarzIterMatrix N aTE bTE)) ∧
      (∃ A_tm : ℕ → Fin 2 → Fin 2 → ℂ,
        IsSchwarzIterate D S ν k (impedanceTransOp k) 0 0 0
          (fun n l ↦ modalPairField β (tmModeProfileE 1 β 2 rectDirichletFn)
            (tmModeProfileE (-1) β 2 rectDirichletFn) (A_tm n l))) := by
  intro S ν D k β lamT aTE bTE aTM bTM R A U_te
  have h1 : Complex.exp (Complex.I * β * (D.δ : ℂ)) = (1 / 2 : ℂ) := by
    simpa [D, β, Complex.I_mul_I] using exp_neg_log_two_C
  have h1n : Complex.exp (-Complex.I * β * (D.δ : ℂ)) = (2 : ℂ) := by
    simpa [D, β, Complex.I_mul_I] using exp_log_two_C
  have h2 : Complex.exp (Complex.I * β * ((D.L : ℂ) + (D.δ : ℂ))) = (1 / 4 : ℂ) := by
    rw [show Complex.I * β * ((D.L : ℂ) + (D.δ : ℂ)) =
      Complex.I * β * (D.δ : ℂ) + Complex.I * β * (D.δ : ℂ) by dsimp [D]; ring,
      Complex.exp_add, h1]; norm_num
  have h2n : Complex.exp (-Complex.I * β * ((D.L : ℂ) + (D.δ : ℂ))) = (4 : ℂ) := by
    rw [show -Complex.I * β * ((D.L : ℂ) + (D.δ : ℂ)) =
      -Complex.I * β * (D.δ : ℂ) + -Complex.I * β * (D.δ : ℂ) by dsimp [D]; ring,
      Complex.exp_add, h1n]; norm_num
  have h3 : Complex.exp (Complex.I * β * ((D.L : ℂ) + 2 * (D.δ : ℂ))) = (1 / 8 : ℂ) := by
    rw [show Complex.I * β * ((D.L : ℂ) + 2 * (D.δ : ℂ)) =
      Complex.I * β * ((D.L : ℂ) + (D.δ : ℂ)) + Complex.I * β * (D.δ : ℂ) by ring,
      Complex.exp_add, h2, h1]; norm_num
  have h3n : Complex.exp (-Complex.I * β * ((D.L : ℂ) + 2 * (D.δ : ℂ))) = (8 : ℂ) := by
    rw [show -Complex.I * β * ((D.L : ℂ) + 2 * (D.δ : ℂ)) =
      -Complex.I * β * ((D.L : ℂ) + (D.δ : ℂ)) + -Complex.I * β * (D.δ : ℂ) by ring,
      Complex.exp_add, h2n, h1n]; norm_num
  have hdet_val : schwarzDet (Complex.I * β) lamT β D.L D.δ = (65 / 4 : ℂ) * Complex.I := by
    rw [schwarzDet_def, h3, h3n]
    dsimp [β, lamT, k]
    rw [Complex.ext_iff]
    simp [pow_two]
    norm_num
  have h65_ne : (65 / 4 : ℂ) * Complex.I ≠ 0 := by
    intro h0; have him := congr_arg Complex.im h0; simp at him
  have hdetTE : schwarzDet (Complex.I * β) lamT β D.L D.δ ≠ 0 := by
    rw [hdet_val]; exact h65_ne
  have ha_eq : aTE = -(6 / 13 : ℂ) * Complex.I := by
    dsimp [aTE]
    rw [schwarzCoeffA_def, h2, h2n, hdet_val, div_eq_iff h65_ne]
    dsimp [β, lamT, k]
    rw [Complex.ext_iff]
    simp [pow_two]
    norm_num
  have hb_eq : bTE = (4 / 13 : ℂ) := by
    dsimp [bTE]
    rw [schwarzCoeffB_def, h1, h1n, hdet_val, div_eq_iff h65_ne]
    dsimp [β, lamT, k]
    rw [Complex.ext_iff]
    simp [pow_two]
    norm_num
  have hnorm_plus : ‖aTE + bTE‖ = Real.sqrt (4 / 13) := by
    rw [ha_eq, hb_eq, Complex.norm_def, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im]
    norm_num
  have hnorm_minus : ‖aTE - bTE‖ = Real.sqrt (4 / 13) := by
    rw [ha_eq, hb_eq, Complex.norm_def, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im]
    norm_num
  have hmax_eq : max ‖aTE + bTE‖ ‖aTE - bTE‖ = Real.sqrt (4 / 13) := by
    rw [hnorm_plus, hnorm_minus, max_self]
  have hmax_lt : max ‖aTE + bTE‖ ‖aTE - bTE‖ < 1 := by
    rw [hmax_eq, Real.sqrt_lt' (by norm_num)]
    norm_num
  have ha_nz : aTE ≠ 0 := by rw [ha_eq]; simp
  have hb_nz : bTE ≠ 0 := by rw [hb_eq]; norm_num
  have hdict : ∀ N : ℕ,
      aTE = -aTM ∧ bTE = bTM ∧
        spectrum ℂ (schwarzIterMatrix N aTM bTM) = spectrum ℂ (schwarzIterMatrix N aTE bTE) := by
    intro N
    have hd := cor_MH_dictionary_impedance (k := k) (β := β) (by norm_num) Complex.I_ne_zero
      D.L D.δ hdetTE N
    have hκ : -(k ^ 2 / (Complex.I * β)) = Complex.I * (k ^ 2 / β) := hd.1
    dsimp only [aTE, bTE, aTM, bTM] at hd ⊢
    rw [← hκ]
    exact ⟨hd.2.1, hd.2.2.1, hd.2.2.2.2.1⟩
  have hdetTM : schwarzDet (Complex.I * (k ^ 2 / β)) lamT β D.L D.δ ≠ 0 := by
    have hd := cor_MH_dictionary_impedance (k := k) (β := β) (by norm_num) Complex.I_ne_zero
      D.L D.δ hdetTE 2
    rw [← hd.1]
    intro h0
    have hTM := (hdict 2).1
    dsimp only [aTM] at hTM
    rw [← hd.1, schwarzCoeffA_def, h0, div_zero, neg_zero] at hTM
    exact ha_nz hTM
  have hx_ov : mkVec3R (D.leftEnd 1 + D.δ / 2) (Real.pi / 2) (Real.pi / 2) ∈
      D.subdomain S 0 ∩ D.subdomain S 1 := by
    rw [Set.mem_inter_iff, SubdomainDecomp.mem_subdomain_iff, SubdomainDecomp.mem_subdomain_iff]
    have hS_pt : (Real.pi / 2, Real.pi / 2) ∈ S := by
      rw [show S = rectCrossSection from rfl, rectCrossSection_def]
      exact ⟨⟨by positivity, by linarith [Real.pi_pos]⟩, ⟨by positivity, by linarith [Real.pi_pos]⟩⟩
    have hl0 : D.leftEnd 0 ≤ D.leftEnd 1 := by linarith [D.leftEnd_succ_sub_leftEnd 0, D.hL, D.hδ]
    have hr0 : D.leftEnd 1 + D.δ / 2 ≤ D.rightEnd 0 := by
      linarith [D.prev_rightEnd_sub_leftEnd 0, D.hδ]
    have hr1 : D.rightEnd 0 ≤ D.rightEnd 1 := by
      linarith [D.rightEnd_succ_sub_rightEnd 0, D.hL, D.hδ]
    have h0 : mkVec3R (D.leftEnd 1 + D.δ / 2) (Real.pi / 2) (Real.pi / 2) 0 =
        D.leftEnd 1 + D.δ / 2 := mkVec3R_zero _ _ _
    have h1x : mkVec3R (D.leftEnd 1 + D.δ / 2) (Real.pi / 2) (Real.pi / 2) 1 = Real.pi / 2 :=
      mkVec3R_one _ _ _
    have h2x : mkVec3R (D.leftEnd 1 + D.δ / 2) (Real.pi / 2) (Real.pi / 2) 2 = Real.pi / 2 :=
      mkVec3R_two _ _ _
    rw [h0, h1x, h2x]
    exact ⟨⟨by linarith [D.hδ], hr0, hS_pt⟩, ⟨by linarith [D.hδ], hr0.trans hr1, hS_pt⟩⟩
  refine ⟨⟨_, hx_ov⟩, fun x ↦ D.mem_globalDomain_iff_exists_subdomain S x,
    isBlockToeplitz_schwarzIterMatrix 2 aTE bTE, ?_, ha_eq, hb_eq, hmax_eq, hmax_lt,
    fun N ↦ spectralRadius_schwarzIterMatrix_lt_one_of_max_lt_one N hmax_lt, ?_,
    ?_, (hdict 2).2.1.symm, fun N ↦ (hdict N).2.2, ?_⟩
  · refine isSchwarzIterate_te_of_iterMatrix D isNeumannEigenpair_rect (ε₀ := (1 : ℂ))
      (μ₀ := (1 : ℂ)) (ω := (1 : ℝ)) (by norm_num)
      (by dsimp [β, k]; rw [Complex.I_sq]; norm_num) (by dsimp [k]; norm_num) (by norm_num)
      hdetTE (impedanceTransOp_add k) (impedanceTransOp_smul k)
      (fun x _ ↦ impedanceTransOp_diag k _ _ x) (fun x _ ↦ impedanceTransOp_diag k _ _ x) A₀
  · simpa [hmax_eq] using tendsto_spectralRadius_schwarzIterMatrix_toReal ha_nz hb_nz
  · rw [(hdict 2).1]; ring
  · refine ⟨_, isSchwarzIterate_tm_of_iterMatrix D isDirichletEigenpair_rect (ε₀ := (1 : ℂ))
      (μ₀ := (1 : ℂ)) (ω := (1 : ℝ)) (by norm_num) Complex.I_ne_zero
      (by dsimp [β, k]; rw [Complex.I_sq]; norm_num) (by dsimp [k]; norm_num)
      rectCrossSection_dirichlet_tangential_zero hdetTM
      (impedanceTransOp_add k) (impedanceTransOp_smul k)
      (fun x _ ↦ impedanceTransOp_diag k _ _ x) (fun x _ ↦ impedanceTransOp_diag k _ _ x) A₀⟩

/-- Coaxial annular waveguide non-vacuity witness for TEM modes (`prop_TEM_ite`,
`isSchwarzIterate_tem_of_iterMatrix`): for any `D : SubdomainDecomp`, nonzero wavenumber `k ≠ 0`,
and initial amplitudes `A₀`, on the annulus $S = \{(y,z) : 1 < y^2 + z^2 < 4\}$ with harmonic
logarithmic potential $\psi(y,z) = \ln(y^2 + z^2)$, the TEM profile satisfies $\Delta \psi = 0$,
lateral PEC on $\partial S$, non-vanishing tangential trace on $S$, `schwarzDet ≠ 0`, exact DtN
values $a = 0$ and $b = e^{ik(L+\delta)}$, nilpotency $(I_N)^N = 0$, global Schwarz evolution
`IsSchwarzIterate` constructed from `schwarzIterMatrix` powers, and convergence $A_N = 0$. -/
theorem tem_annulus_witness (D : SubdomainDecomp) {k : ℂ} (hk : k ≠ 0)
    (A₀ : Fin D.N → Fin 2 → ℂ) :
    let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | 1 < p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 < 4}
    let ν : (ℝ × ℝ) → ℝ × ℝ := fun p ↦ p
    let ψ : (ℝ × ℝ) → ℂ := fun p ↦ ((Real.log (p.1 ^ 2 + p.2 ^ 2) : ℝ) : ℂ)
    let a := schwarzCoeffA (Complex.I * k) (-Complex.I * k) k D.L D.δ
    let b := schwarzCoeffB (Complex.I * k) (-Complex.I * k) k D.L D.δ
    let R := fun n : ℕ ↦ ((schwarzIterMatrix D.N a b) ^ n) *ᵥ
      schwarzInterfaceVec D (Complex.I * k) (-Complex.I * k) k A₀
    let A := fun n (l : Fin D.N) ↦
      (schwarzLocalMat (Complex.I * k) (-Complex.I * k) k (D.leftEnd l) (D.rightEnd l))⁻¹ *ᵥ
        fun c ↦ R n (l, c)
    (∀ p ∈ S, laplacian2D ψ p = 0) ∧
      (∀ x : Vec3R, (x 1, x 2) ∈ frontier S →
        temModeProfileE ψ (x 1, x 2) ⨯₃
          realToComplexVec (mkVec3R 0 (ν (x 1, x 2)).1 (ν (x 1, x 2)).2) = 0) ∧
      (∃ p ∈ S, temModeProfileE ψ p ⨯₃ realToComplexVec eXNormal ≠ 0) ∧
      schwarzDet (Complex.I * k) (-Complex.I * k) k D.L D.δ ≠ 0 ∧
      a = 0 ∧
      b = Complex.exp (Complex.I * k * ((D.L + D.δ : ℝ) : ℂ)) ∧
      (schwarzIterMatrix D.N a b) ^ D.N = 0 ∧
      IsSchwarzIterate D S ν k (impedanceTransOp k) 0 0 0
        (fun n l ↦ modalPairField k (temModeProfileE ψ) (temModeProfileE ψ) (A n l)) ∧
      (∀ l : Fin D.N, A D.N l = 0) := by
  intro S ν ψ a b R A
  let r2 : (ℝ × ℝ) → ℝ := fun p ↦ p.1 ^ 2 + p.2 ^ 2
  have hr2C : ContDiff ℝ 2 r2 := (contDiff_fst.pow 2).add (contDiff_snd.pow 2)
  have hS_open : IsOpen S := (isOpen_Ioo.preimage hr2C.continuous)
  have hψ_C2 : ContDiffOn ℝ 2 ψ S := by
    refine Complex.ofRealCLM.contDiff.comp_contDiffOn
      (ContDiffOn.log (hr2C.contDiffOn) fun p hp ↦ by linarith [hp.1])
  have h_deriv : ∀ p : ℝ × ℝ, r2 p ≠ 0 →
      partialY ψ p = ((2 * p.1 / r2 p : ℝ) : ℂ) ∧
        partialZ ψ p = ((2 * p.2 / r2 p : ℝ) : ℂ) := by
    intro p hr2_ne
    have hfd_r2 : HasFDerivAt r2
        ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
      have h1 := ((hasDerivAt_pow 2 p.1).comp_hasFDerivAt p
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt)
      have h2 := ((hasDerivAt_pow 2 p.2).comp_hasFDerivAt p
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt)
      refine (h1.add h2).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp
    have hfd_log : HasFDerivAt (fun q ↦ Real.log (r2 q))
        (((r2 p)⁻¹) • ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
      (Real.hasDerivAt_log hr2_ne).comp_hasFDerivAt p hfd_r2
    have hfd_ψ : HasFDerivAt ψ
        (Complex.ofRealCLM.comp (((r2 p)⁻¹) • ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ))) p :=
      Complex.ofRealCLM.hasFDerivAt.comp p hfd_log
    rw [partialY_def, partialZ_def, hfd_ψ.fderiv]
    constructor <;> · simp [div_eq_mul_inv]; ring
  have hlap : ∀ p ∈ S, laplacian2D ψ p = 0 := by
    intro p hp
    have hr2_pos : 0 < r2 p := by linarith [hp.1]
    have h_ev : ∀ᶠ q in nhds p, r2 q ≠ 0 :=
      (hr2C.continuous.continuousAt.eventually_ne hr2_pos.ne')
    have hy_ev : partialY ψ =ᶠ[nhds p] fun q ↦ ((2 * q.1 / r2 q : ℝ) : ℂ) :=
      h_ev.mono fun q hq ↦ (h_deriv q hq).1
    have hz_ev : partialZ ψ =ᶠ[nhds p] fun q ↦ ((2 * q.2 / r2 q : ℝ) : ℂ) :=
      h_ev.mono fun q hq ↦ (h_deriv q hq).2
    have hd_y : HasDerivAt (fun y : ℝ ↦ ((2 * y / (y ^ 2 + p.2 ^ 2) : ℝ) : ℂ))
        ((((2 * (p.2 ^ 2 - p.1 ^ 2) / (r2 p) ^ 2 : ℝ) : ℂ))) p.1 := by
      have hdr : HasDerivAt (fun y : ℝ ↦ y ^ 2 + p.2 ^ 2) (2 * p.1) p.1 := by
        simpa using (hasDerivAt_pow 2 p.1).add_const (p.2 ^ 2)
      have hdq : HasDerivAt (fun y : ℝ ↦ 2 * y / (y ^ 2 + p.2 ^ 2))
          ((2 * 1 * (p.1 ^ 2 + p.2 ^ 2) - 2 * p.1 * (2 * p.1)) /
            (p.1 ^ 2 + p.2 ^ 2) ^ 2) p.1 :=
        ((hasDerivAt_id' p.1).const_mul 2).fun_div hdr hr2_pos.ne'
      have hdq' : HasDerivAt (fun y : ℝ ↦ 2 * y / (y ^ 2 + p.2 ^ 2))
          (2 * (p.2 ^ 2 - p.1 ^ 2) / (r2 p) ^ 2) p.1 :=
        hdq.congr_deriv (by dsimp [r2]; ring)
      exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt p.1 hdq').congr_deriv (by simp)
    have hd_z : HasDerivAt (fun z : ℝ ↦ ((2 * z / (p.1 ^ 2 + z ^ 2) : ℝ) : ℂ))
        ((((2 * (p.1 ^ 2 - p.2 ^ 2) / (r2 p) ^ 2 : ℝ) : ℂ))) p.2 := by
      have hdr : HasDerivAt (fun z : ℝ ↦ p.1 ^ 2 + z ^ 2) (2 * p.2) p.2 := by
        simpa using (hasDerivAt_pow 2 p.2).const_add (p.1 ^ 2)
      have hdq : HasDerivAt (fun z : ℝ ↦ 2 * z / (p.1 ^ 2 + z ^ 2))
          ((2 * 1 * (p.1 ^ 2 + p.2 ^ 2) - 2 * p.2 * (2 * p.2)) /
            (p.1 ^ 2 + p.2 ^ 2) ^ 2) p.2 :=
        ((hasDerivAt_id' p.2).const_mul 2).fun_div hdr hr2_pos.ne'
      have hdq' : HasDerivAt (fun z : ℝ ↦ 2 * z / (p.1 ^ 2 + z ^ 2))
          (2 * (p.1 ^ 2 - p.2 ^ 2) / (r2 p) ^ 2) p.2 :=
        hdq.congr_deriv (by dsimp [r2]; ring)
      exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt p.2 hdq').congr_deriv (by simp)
    have hyy_diff : DifferentiableAt ℝ (partialY ψ) p := differentiableAt_partialY
      (hψ_C2.contDiffAt (hS_open.mem_nhds hp))
    have hzz_diff : DifferentiableAt ℝ (partialZ ψ) p := differentiableAt_partialZ
      (hψ_C2.contDiffAt (hS_open.mem_nhds hp))
    have hyy : partialY (partialY ψ) p = ((2 * (p.2 ^ 2 - p.1 ^ 2) / (r2 p) ^ 2 : ℝ) : ℂ) := by
      have hc : (fun t : ℝ ↦ partialY ψ (t, p.2)) =ᶠ[nhds p.1]
          fun t : ℝ ↦ ((2 * t / (t ^ 2 + p.2 ^ 2) : ℝ) : ℂ) :=
        ((continuous_id.prodMk continuous_const).continuousAt.eventually hy_ev)
      have hd1 : HasDerivAt (fun t : ℝ ↦ partialY ψ (t, p.2))
          (partialY (partialY ψ) p) p.1 := by
        rw [partialY_def (partialY ψ) p]
        exact (hyy_diff.hasFDerivAt.comp p.1
          ((hasDerivAt_id' p.1).hasFDerivAt.prodMk
            (hasDerivAt_const p.1 p.2).hasFDerivAt)).hasDerivAt.congr_deriv (by simp)
      exact hd1.unique (hd_y.congr_of_eventuallyEq hc)
    have hzz : partialZ (partialZ ψ) p = ((2 * (p.1 ^ 2 - p.2 ^ 2) / (r2 p) ^ 2 : ℝ) : ℂ) := by
      have hc : (fun t : ℝ ↦ partialZ ψ (p.1, t)) =ᶠ[nhds p.2]
          fun t : ℝ ↦ ((2 * t / (p.1 ^ 2 + t ^ 2) : ℝ) : ℂ) :=
        ((continuous_const.prodMk continuous_id).continuousAt.eventually hz_ev)
      have hd1 : HasDerivAt (fun t : ℝ ↦ partialZ ψ (p.1, t))
          (partialZ (partialZ ψ) p) p.2 := by
        rw [partialZ_def (partialZ ψ) p]
        exact (hzz_diff.hasFDerivAt.comp p.2
          ((hasDerivAt_const p.2 p.1).hasFDerivAt.prodMk
            (hasDerivAt_id' p.2).hasFDerivAt)).hasDerivAt.congr_deriv (by simp)
      exact hd1.unique (hd_z.congr_of_eventuallyEq hc)
    rw [laplacian2D_apply, hyy, hzz, ← Complex.ofReal_add]
    simp; ring
  have hpec : ∀ x : Vec3R, (x 1, x 2) ∈ frontier S →
      temModeProfileE ψ (x 1, x 2) ⨯₃
        realToComplexVec (mkVec3R 0 (ν (x 1, x 2)).1 (ν (x 1, x 2)).2) = 0 := by
    intro x hx
    have hcl : (x 1, x 2) ∈ closure S := frontier_subset_closure hx
    have hge1 : 1 ≤ r2 (x 1, x 2) := by
      by_contra hlt
      push Not at hlt
      obtain ⟨q, hqU, hqS⟩ := mem_closure_iff.mp hcl {q : ℝ × ℝ | r2 q < 1}
        (isOpen_Iio.preimage hr2C.continuous) hlt
      exact absurd hqS.1 (not_lt.mpr hqU.le)
    have hr2_ne : r2 (x 1, x 2) ≠ 0 := by linarith
    obtain ⟨hY, hZ⟩ := h_deriv (x 1, x 2) hr2_ne
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, cross_apply, realToComplexVec_apply, mkVec3R_one,
        mkVec3R_two, temModeProfileE_one, temModeProfileE_two, hY, hZ, Matrix.cons_val_zero,
        Pi.zero_apply]
      dsimp [ν]; push_cast; ring
    · simp [cross_apply, temModeProfileE_zero]
    · simp [cross_apply, temModeProfileE_zero]
  have hnz : ∃ p ∈ S, temModeProfileE ψ p ⨯₃ realToComplexVec eXNormal ≠ 0 := by
    refine ⟨(3 / 2, 0), ⟨by norm_num, by norm_num⟩, fun h0 ↦ ?_⟩
    have h2 := congr_fun h0 2
    rw [crossProduct_eXNormal, temModeProfileE_one] at h2
    have hY := (h_deriv (3 / 2, 0) (by dsimp [r2]; norm_num)).1
    simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply,
      neg_eq_zero, hY] at h2
    dsimp [r2] at h2
    norm_num at h2
  have hκ : Complex.I * k ≠ 0 := mul_ne_zero Complex.I_ne_zero hk
  have hnil := prop_nilpotent_infinite_pml D (κ := Complex.I * k) (β := k) hκ
  rw [show -(Complex.I * k) = -Complex.I * k by ring] at hnil
  have hdet : schwarzDet (Complex.I * k) (-Complex.I * k) k D.L D.δ ≠ 0 := hnil.1
  have hA_zero : ∀ l : Fin D.N, A D.N l = 0 := fun l ↦ by
    dsimp [A, R]
    rw [hnil.2.2.2.1, Matrix.zero_mulVec]
    have hz : (fun c : Fin 2 ↦ (0 : Fin D.N × Fin 2 → ℂ) (l, c)) = 0 := rfl
    rw [hz, Matrix.mulVec_zero]
  refine ⟨hlap, hpec, hnz, hdet, hnil.2.1, hnil.2.2.1, hnil.2.2.2.1,
    isSchwarzIterate_tem_of_iterMatrix D hS_open hψ_C2 hlap hpec hnz
      (ε₀ := k ^ 2) (μ₀ := 1) (ω := 1) (by simp) (by simp) hdet
      (impedanceTransOp_add k) (impedanceTransOp_smul k)
      (fun x _ ↦ impedanceTransOp_diag k _ _ x) (fun x _ ↦ impedanceTransOp_diag k _ _ x) A₀,
    hA_zero⟩

end EndToEndWitnesses

end Papers.arxiv_2502_15548
