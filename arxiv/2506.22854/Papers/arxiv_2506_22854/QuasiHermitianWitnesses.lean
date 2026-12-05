module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miloslav Znojil, "Reconstruction of
   full-space quantum Hamiltonian from its effective, energy-dependent model-space projection",
   arXiv:2506.22854 (v1), https://arxiv.org/abs/2506.22854v1, DOI:
   https://doi.org/10.1016/j.physleta.2025.130816. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Diagonalizable.Basic
public import PaperLib.LinearAlgebra.Matrix.PseudoHermitian
public import Mathlib.Analysis.RCLike.Basic
public import Papers.arxiv_2506_22854.InverseReconstruction
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# Quasi-Hermiticity, Hermitization, Refactorization Obstructions, and Concrete Witnesses

This module completes the formalization of Sections 4.1–4.2, 5.1, 6.1–6.2, and 7 of Miloslav
Znojil, *Reconstruction of full-space quantum Hamiltonian from its effective, energy-dependent
model-space projection* (`arXiv:2506.22854v1`):

1. **Quasi-Hermiticity and Hermitizability (Sections 6.2 & 7)**: Over `[RCLike 𝕜]` (`ℝ` or `ℂ`),
   an `η`-quasi-Hermitian matrix `A` (`η.PosDef`, `Aᴴ * η = η * A`) is Hermitized by
   `S = CFC.sqrt η`: `S * A * S⁻¹` is Hermitian. Conversely, any matrix similar to a Hermitian
   matrix is quasi-Hermitian, and any diagonalizable matrix with real eigenvalues is
   quasi-Hermitian (`IsQuasiHermitian`) and Hermitizable.
2. **Refactorization gauge recovery & Hermitian obstruction (Sections 4.1, 4.2 & 7)**: Given any
   canonical parameters `(a, ρ)` and arbitrary nonzero scale parameters `c` (`c (k + 1) ≠ 0`),
   defining `b k = ρ k / c (k + 1)` recovers `doorwayTridiagHam` conjugate to `canonicalDoorwayHam`
   with identical `blockFeshbachEff`. Conversely, if any `extTridiag` or `doorwayTridiagHam`
   matrix is Hermitian over `ℝ` or `ℂ`, every off-diagonal product `b k * c (k + 1)` must be real
   and nonnegative (`0 ≤ ρ_k`). Consequently, when any `ρ_k < 0`, no factorization
   `ρ_k = b_k c_{k+1}` can produce a Hermitian Hamiltonian. We also identify `trailingDet a ρ K 0 E`
   and `trailingDet a ρ K 1 E` directly with `(canonSubmatrix a ρ K - E • 1).det` and
   `(outTridiag a ρ (fun _ ↦ 1) K - E • 1).det`.
3. **Explicit witnesses and boundary cases (Sections 5.1, 6.1, 6.2 & 7)**:
   - Znojil's negative-`ρ₀` example `x₁ = 0, x₂ = -3, y₁ = 2` giving `a₀ = -2, a₁ = 2, ρ₀ = -1`:
     realized from sample energies `E = ![-1, 0, 1]`, non-Hermitian under every factorization
     `b₀ c₁ = -1` (and in every `M_minus` extension), possessing real distinct eigenvalues `±√3`,
     diagonalizable, and explicitly quasi-Hermitian with positive-definite metric
     `znojilMetric = Matrix.of ![![2, 1], ![1, 2]]`.
   - The `N = 2, M = 1` negative-`ρ` regime (`a^2 > X^2`, `X ≠ 0`): non-Hermitian yet real
     diagonalizable and quasi-Hermitian.
   - An explicit `M = 2, K = 1` inverse-reconstruction witness (`A = 1, B = 2, C = 1`) realizing
     three sampled energies with two prescribed model-space levels `0, 2` and a third level `7`.
   - Boundary witnesses showing that both diagonalizability and real spectrum are essential in
     Section 7: an exceptional-point matrix (`a₀ = -1, a₁ = 1, ρ₀ = -1`, real repeated
     eigenvalue `0`) and a complex-spectrum matrix (`a₀ = 0, a₁ = 0, ρ₀ = -1`, eigenvalues `±i`)
     are neither quasi-Hermitian nor Hermitizable.

## Main declarations

* `isQuasiHermitianWith_cfcSqrt_isHermitian`,
  `isQuasiHermitian_iff_exists_isUnit_conj_isHermitian`,
  `isQuasiHermitian_of_isDiagonalizable_real`,
  `isQuasiHermitian_fin_two_of_pos_discriminant`
* `gaugeDiag_conj_factorization`, `trailingDet_zero_eq_det_canonSubmatrix_sub`,
  `trailingDet_one_eq_det_outTridiag_sub`,
  `not_isHermitian_extTridiag_of_neg_prod`, `not_isHermitian_doorwayTridiagHam_of_neg_prod`
* `znojilSampleE`, `znojilSampleG`, `znojilNegRhoMat`, `znojilMetric`,
  `znojilSample_reconstructs`, `znojilNegRhoMat_properties`, `znojilNegRhoMat_isDiagonalizable`,
  `ham2_neg_rho_isQuasiHermitian`, `m2k1Sample_reconstructs`,
  `not_isQuasiHermitian_znojilExceptionalMat`, `not_isQuasiHermitian_znojilComplexMat`

## Source correspondence

* `plafeshrev.tex` (`arXiv:2506.22854v1`):
  - Section 4.1: `gaugeDiag_conj_factorization`
  - Section 4.2: `trailingDet_zero_eq_det_canonSubmatrix_sub`,
    `trailingDet_one_eq_det_outTridiag_sub`
  - Section 5.1: `ham2_neg_rho_isQuasiHermitian`
  - Section 6.1: `m2k1Sample_reconstructs`
  - Section 6.2 & Section 7 (`\label{epi}`, `\cite{Geyer}`, `\cite{book}`):
    `isQuasiHermitianWith_cfcSqrt_isHermitian`,
    `isQuasiHermitian_iff_exists_isUnit_conj_isHermitian`,
    `isQuasiHermitian_of_isDiagonalizable_real`, `not_isHermitian_extTridiag_of_neg_prod`,
    `not_isHermitian_doorwayTridiagHam_of_neg_prod`, `znojilSample_reconstructs`,
    `znojilNegRhoMat_properties`, `znojilNegRhoMat_isDiagonalizable`,
    `not_isQuasiHermitian_znojilExceptionalMat`, `not_isQuasiHermitian_znojilComplexMat`

## Formalization Notes

None.
-/

public section

namespace Matrix
export PaperLib.Matrix (IsDiagonalizable IsQuasiHermitian IsQuasiHermitianWith
  IsExceptionalPoint2)
end Matrix

namespace Papers.arxiv_2506_22854

open Matrix PaperLib.Matrix Polynomial
open scoped ComplexOrder MatrixOrder

/-! ### 1. Quasi-Hermiticity, Hermitizability, and diagonalizability with real spectrum -/

section Hermitization

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- **Hermitization via positive-definite metric square root**:
if `A` is quasi-Hermitian with respect to `η` (`η.PosDef`, `Aᴴ * η = η * A`), then `S = CFC.sqrt η`
is positive definite, Hermitian, invertible, satisfies `S * S = η`, and `S * A * S⁻¹` is
Hermitian. -/
theorem isQuasiHermitianWith_cfcSqrt_isHermitian {A η : Matrix n n 𝕜}
    (hA : A.IsQuasiHermitianWith η) :
    let S : Matrix n n 𝕜 := CFC.sqrt η
    S.PosDef ∧ S.IsHermitian ∧ IsUnit S ∧ S * S = η ∧ (S * A * S⁻¹).IsHermitian := by
  intro S
  have hη_pos : η.PosDef := hA.posDef_metric
  have hsp : IsStrictlyPositive η := Matrix.isStrictlyPositive_iff_posDef.mpr hη_pos
  have hS_sp : IsStrictlyPositive S :=
    (CStarAlgebra.isStrictlyPositive_iff_isStrictlyPositive_sqrt_and_eq_sqrt_mul_sqrt.mp hsp).1
  have hS_pos : S.PosDef := Matrix.isStrictlyPositive_iff_posDef.mp hS_sp
  have hS_herm : S.IsHermitian := hS_pos.isHermitian
  have hS_unit : IsUnit S := hS_pos.isUnit
  have hη_nonneg : 0 ≤ η := hη_pos.posSemidef.nonneg
  have hS_sq : S * S = η := CFC.sqrt_mul_sqrt_self η hη_nonneg
  have hdS : IsUnit S.det := (isUnit_iff_isUnit_det S).mp hS_unit
  refine ⟨hS_pos, hS_herm, hS_unit, hS_sq, ?_⟩
  rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_nonsing_inv, hS_herm.eq,
    ← Matrix.mul_assoc S⁻¹ Aᴴ S]
  calc
    S⁻¹ * Aᴴ * S = S⁻¹ * Aᴴ * (S * S) * S⁻¹ := by
      simp only [Matrix.mul_assoc, mul_nonsing_inv S hdS, Matrix.mul_one]
    _ = S⁻¹ * (Aᴴ * η) * S⁻¹ := by
      simp only [hS_sq, Matrix.mul_assoc]
    _ = S⁻¹ * (η * A) * S⁻¹ := by rw [hA.conjTranspose_mul_eq]
    _ = (S⁻¹ * S) * S * A * S⁻¹ := by
      rw [← hS_sq]
      simp only [Matrix.mul_assoc]
    _ = S * A * S⁻¹ := by
      rw [nonsing_inv_mul S hdS, Matrix.one_mul]

/-- **Equivalence between quasi-Hermiticity and Hermitizability**:
a matrix `A : Matrix n n 𝕜` over `ℝ` or `ℂ` is quasi-Hermitian if and only if it is similar to a
Hermitian matrix (`∃ P, IsUnit P ∧ (P * A * P⁻¹).IsHermitian`). -/
theorem isQuasiHermitian_iff_exists_isUnit_conj_isHermitian (A : Matrix n n 𝕜) :
    A.IsQuasiHermitian ↔ ∃ P : Matrix n n 𝕜, IsUnit P ∧ (P * A * P⁻¹).IsHermitian := by
  constructor
  · rintro ⟨η, hη⟩
    have hc := isQuasiHermitianWith_cfcSqrt_isHermitian hη
    exact ⟨CFC.sqrt η, hc.2.2.1, hc.2.2.2.2⟩
  · rintro ⟨P, hP, hH⟩
    have hdP : IsUnit P.det := (isUnit_iff_isUnit_det P).mp hP
    have hPinv : IsUnit P⁻¹ := isUnit_nonsing_inv_iff.mpr hP
    have h1 : (P * A * P⁻¹).IsQuasiHermitianWith 1 :=
      PaperLib.Matrix.IsHermitian.isQuasiHermitianWith_one hH
    have hconj := h1.conj_mul_inv hPinv
    have hAeq : P⁻¹ * (P * A * P⁻¹) * (P⁻¹)⁻¹ = A := by
      rw [Matrix.nonsing_inv_nonsing_inv P hdP]
      calc
        P⁻¹ * (P * A * P⁻¹) * P = (P⁻¹ * P) * A * (P⁻¹ * P) := by simp only [Matrix.mul_assoc]
        _ = A := by rw [nonsing_inv_mul P hdP, Matrix.one_mul, Matrix.mul_one]
    rw [hAeq] at hconj
    exact hconj.isQuasiHermitian

/-- **Diagonalizable real-spectrum theorem**: if `A : Matrix n n 𝕜` is diagonalizable with real
eigenvalues (`P⁻¹ * A * P = diagonal d` and `∀ i, star (d i) = d i`), then `A` is quasi-Hermitian
with explicit positive-definite metric `(P⁻¹)ᴴ * P⁻¹`. -/
theorem isQuasiHermitian_of_diagonalizable_real {A : Matrix n n 𝕜}
    (P : (Matrix n n 𝕜)ˣ) {d : n → 𝕜} (hd : ∀ i, star (d i) = d i)
    (hdiag : (↑P⁻¹ : Matrix n n 𝕜) * A * (P : Matrix n n 𝕜) = Matrix.diagonal d) :
    A.IsQuasiHermitianWith ((↑P⁻¹ : Matrix n n 𝕜)ᴴ * (↑P⁻¹ : Matrix n n 𝕜)) ∧
      A.IsQuasiHermitian := by
  have hD_herm : (Matrix.diagonal d).IsHermitian := by
    rw [IsHermitian, diagonal_conjTranspose]
    congr 1; ext i; exact hd i
  have hD_qh : (Matrix.diagonal d).IsQuasiHermitianWith 1 :=
    PaperLib.Matrix.IsHermitian.isQuasiHermitianWith_one hD_herm
  have hP_unit : IsUnit (P : Matrix n n 𝕜) := P.isUnit
  have hPinv_eq : (P : Matrix n n 𝕜)⁻¹ = (↑P⁻¹ : Matrix n n 𝕜) := by
    refine Matrix.inv_eq_left_inv ?_
    exact P.inv_mul
  have hconj := hD_qh.conj_mul_inv hP_unit
  have hAeq : (P : Matrix n n 𝕜) * Matrix.diagonal d * (P : Matrix n n 𝕜)⁻¹ = A := by
    rw [← hdiag, hPinv_eq]
    calc
      (P : Matrix n n 𝕜) * ((↑P⁻¹ : Matrix n n 𝕜) * A * (P : Matrix n n 𝕜)) *
          (↑P⁻¹ : Matrix n n 𝕜)
        = ((P : Matrix n n 𝕜) * (↑P⁻¹ : Matrix n n 𝕜)) * A *
            ((P : Matrix n n 𝕜) * (↑P⁻¹ : Matrix n n 𝕜)) := by simp only [Matrix.mul_assoc]
      _ = A := by rw [P.mul_inv, Matrix.one_mul, Matrix.mul_one]
  have hηeq : ((P : Matrix n n 𝕜)⁻¹)ᴴ * 1 * (P : Matrix n n 𝕜)⁻¹ =
      (↑P⁻¹ : Matrix n n 𝕜)ᴴ * (↑P⁻¹ : Matrix n n 𝕜) := by
    rw [hPinv_eq, Matrix.mul_one]
  rw [hAeq, hηeq] at hconj
  exact ⟨hconj, hconj.isQuasiHermitian⟩

/-- Every real diagonalizable matrix is quasi-Hermitian (and hence Hermitizable). -/
theorem isQuasiHermitian_of_isDiagonalizable_real {A : Matrix n n ℝ}
    (hA : A.IsDiagonalizable) : A.IsQuasiHermitian := by
  obtain ⟨P, d, hdiag⟩ := (isDiagonalizable_iff A).mp hA
  exact (isQuasiHermitian_of_diagonalizable_real P (fun i ↦ star_trivial (d i)) hdiag).2

/-- Lifting quasi-Hermiticity from `ℝ` to `ℂ`: any real matrix `A : Matrix n n ℝ` that is
quasi-Hermitian over `ℝ` with metric `η` remains quasi-Hermitian over `ℂ` with metric
`η.map Complex.ofReal`. -/
theorem isQuasiHermitianWith_map_ofReal {A η : Matrix n n ℝ}
    (hA : A.IsQuasiHermitianWith η) :
    (A.map Complex.ofReal).IsQuasiHermitianWith (η.map Complex.ofReal) := by
  have hpos_c : (η.map Complex.ofReal).PosDef := by
    have hpos := hA.posDef_metric
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · ext i j
      simp only [conjTranspose_apply, map_apply, Complex.star_def, Complex.conj_ofReal]
      have hij : η j i = η i j := by simpa using congrFun (congrFun hpos.isHermitian.eq i) j
      exact congrArg Complex.ofReal hij
    · set xr : n → ℝ := fun i ↦ (x i).re
      set xi : n → ℝ := fun i ↦ (x i).im
      have hne : xr ≠ 0 ∨ xi ≠ 0 := by
        by_contra h
        push Not at h
        apply hx
        ext i
        apply Complex.ext
        · exact congrFun h.1 i
        · exact congrFun h.2 i
      have hsym : ∀ i j : n, η i j = η j i := fun i j ↦ by
        simpa using congrFun (congrFun hpos.isHermitian.eq j) i
      have hsum : star x ⬝ᵥ ((η.map Complex.ofReal) *ᵥ x) =
          Complex.ofReal (xr ⬝ᵥ (η *ᵥ xr) + xi ⬝ᵥ (η *ᵥ xi)) := by
        apply Complex.ext
        · simp only [dotProduct, Matrix.mulVec, map_apply, Pi.star_apply, Complex.star_def,
            Finset.mul_sum, Complex.re_sum, Complex.ofReal_re, Complex.mul_re, Complex.mul_im,
            Complex.conj_re, Complex.conj_im, Complex.ofReal_im, zero_mul, add_zero, sub_zero,
            neg_mul, sub_neg_eq_add]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_add_distrib]
        · simp only [dotProduct, Matrix.mulVec, map_apply, Pi.star_apply, Complex.star_def,
            Finset.mul_sum, Complex.im_sum, Complex.ofReal_im, Complex.mul_im, Complex.mul_re,
            Complex.conj_re, Complex.conj_im, Complex.ofReal_re, zero_mul, sub_zero, add_zero,
            neg_mul]
          have hcross : ∑ i : n, ∑ j : n,
              (xr i * (η i j * xi j) + -(xi i * (η i j * xr j))) = 0 := by
            simp only [← sub_eq_add_neg, Finset.sum_sub_distrib, sub_eq_zero]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hsym i j]
            ring
          simpa [xr, xi] using hcross
      rw [hsum, Complex.lt_def]
      simp only [Complex.zero_re, Complex.zero_im, Complex.ofReal_re, Complex.ofReal_im, and_true]
      have h1 : 0 ≤ xr ⬝ᵥ (η *ᵥ xr) := hpos.posSemidef.dotProduct_mulVec_nonneg xr
      have h2 : 0 ≤ xi ⬝ᵥ (η *ᵥ xi) := hpos.posSemidef.dotProduct_mulVec_nonneg xi
      rcases hne with hxr | hxi
      · have hpos1 : 0 < xr ⬝ᵥ (η *ᵥ xr) := by
          simpa using hpos.dotProduct_mulVec_pos hxr
        linarith
      · have hpos2 : 0 < xi ⬝ᵥ (η *ᵥ xi) := by
          simpa using hpos.dotProduct_mulVec_pos hxi
        linarith
  rw [isQuasiHermitianWith_iff_conjTranspose_mul_eq]
  refine ⟨hpos_c, hpos_c.isUnit, ?_⟩
  · have hmul := hA.conjTranspose_mul_eq
    have hmap1 : (A.map Complex.ofReal)ᴴ * η.map Complex.ofReal =
        (Aᴴ * η).map Complex.ofReal := by
      ext i j
      simp [Matrix.mul_apply, Complex.ofReal_sum]
    have hmap2 : (η * A).map Complex.ofReal = η.map Complex.ofReal * A.map Complex.ofReal := by
      ext i j
      simp [Matrix.mul_apply, Complex.ofReal_sum]
    rw [hmap1, hmul, hmap2]

/-- Lifting `IsQuasiHermitian` from `ℝ` to `ℂ`. -/
theorem isQuasiHermitian_map_ofReal {A : Matrix n n ℝ} (hA : A.IsQuasiHermitian) :
    (A.map Complex.ofReal).IsQuasiHermitian :=
  let ⟨η, hη⟩ := hA; ⟨η.map Complex.ofReal, isQuasiHermitianWith_map_ofReal hη⟩

private theorem isDiagonalizable_fin_two_real_of_pos_discriminant {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hdisc : (∃ c : ℝ, M = Matrix.scalar (Fin 2) c) ∨
      0 < (M 0 0 - M 1 1) ^ 2 + 4 * M 0 1 * M 1 0) :
    M.IsDiagonalizable := by
  rcases hdisc with ⟨c, rfl⟩ | hpos
  · exact isDiagonalizable_scalar c
  · set a : ℝ := M 0 0
    set b : ℝ := M 0 1
    set c : ℝ := M 1 0
    set d : ℝ := M 1 1
    set Δ : ℝ := (a - d) ^ 2 + 4 * b * c
    set s : ℝ := Real.sqrt Δ
    have hs : s ^ 2 = Δ := Real.sq_sqrt hpos.le
    have hs_ne : s ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
    by_cases hb : b ≠ 0
    · let μ₁ : ℝ := (a + d + s) / 2
      let μ₂ : ℝ := (a + d - s) / 2
      let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![b, b], ![μ₁ - a, μ₂ - a]]
      rw [isDiagonalizable_iff_exists_isUnit_det]
      refine ⟨P, ![μ₁, μ₂], IsUnit.mk0 P.det ?_, ?_⟩
      · rw [det_fin_two]
        have hdet : P 0 0 * P 1 1 - P 0 1 * P 1 0 = -b * s := by
          simp only [P, of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, μ₁, μ₂]
          ring
        rw [hdet]
        exact mul_ne_zero (neg_ne_zero.mpr hb) hs_ne
      · ext i j
        rw [Matrix.mul_apply, Fin.sum_univ_two, mul_diagonal]
        fin_cases i <;> fin_cases j <;>
          simp only [P, of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta,
            Fin.isValue, Fin.mk_one, a, b, d, μ₁, μ₂]
        · ring
        · ring
        · change c * b + d * ((a + d + s) / 2 - a) = ((a + d + s) / 2 - a) * ((a + d + s) / 2)
          have hs' : s ^ 2 = (a - d) ^ 2 + 4 * b * c := hs
          linear_combination -hs' / 4
        · change c * b + d * ((a + d - s) / 2 - a) = ((a + d - s) / 2 - a) * ((a + d - s) / 2)
          have hs' : s ^ 2 = (a - d) ^ 2 + 4 * b * c := hs
          linear_combination -hs' / 4
    · push Not at hb
      by_cases hc : c ≠ 0
      · have had : a - d ≠ 0 := by
          intro had0
          have : Δ = 0 := by simp [Δ, hb, had0]
          linarith
        let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![a - d, 0], ![c, 1]]
        rw [isDiagonalizable_iff_exists_isUnit_det]
        refine ⟨P, ![a, d], IsUnit.mk0 P.det ?_, ?_⟩
        · simpa [P, det_fin_two] using had
        · ext i j
          rw [Matrix.mul_apply, Fin.sum_univ_two, mul_diagonal]
          fin_cases i <;> fin_cases j <;>
            simp only [P, of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta,
              Fin.isValue, Fin.mk_one]
          · change a * (a - d) + b * c = (a - d) * a; rw [hb]; ring
          · change a * 0 + b * 1 = 0 * d; rw [hb]; ring
          · change c * (a - d) + d * c = c * a; ring
          · change c * 0 + d * 1 = 1 * d; ring
      · push Not at hc
        have hdiag : M.IsDiag := by
          intro i j hij
          fin_cases i <;> fin_cases j
          · exact absurd rfl hij
          · exact hb
          · exact hc
          · exact absurd rfl hij
        exact PaperLib.Matrix.IsDiag.isDiagonalizable hdiag

/-- Any `2 × 2` real matrix with positive discriminant
`(M 0 0 - M 1 1) ^ 2 + 4 * M 0 1 * M 1 0 > 0` (or scalar) is diagonalizable and
quasi-Hermitian over both `ℝ` and `ℂ`. -/
theorem isQuasiHermitian_fin_two_of_pos_discriminant {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hdisc : (∃ c : ℝ, M = Matrix.scalar (Fin 2) c) ∨
      0 < (M 0 0 - M 1 1) ^ 2 + 4 * M 0 1 * M 1 0) :
    M.IsDiagonalizable ∧ M.IsQuasiHermitian ∧ (M.map Complex.ofReal).IsQuasiHermitian := by
  have hdiag : M.IsDiagonalizable := isDiagonalizable_fin_two_real_of_pos_discriminant hdisc
  have hqh := isQuasiHermitian_of_isDiagonalizable_real hdiag
  exact ⟨hdiag, hqh, isQuasiHermitian_map_ofReal hqh⟩

end Hermitization

/-! ### 2. Refactorization recovery, trailing determinants, and non-Hermitian obstruction -/

section RefactorizationAndObstruction

private theorem cfResolvent_eq_of_prod_eq {F : Type*} [Field F]
    {a b c ρ : ℕ → F} {K : ℕ} (E : F)
    (hbc : ∀ k : Fin K, b k * c ((k : ℕ) + 1) = ρ k)
    (r : ℕ) (hr2 : r ≤ K + 1) :
    cfResolvent a (fun s ↦ b s * c (s + 1)) (fun _ ↦ 1) K E r =
      cfResolvent a ρ (fun _ ↦ 1) K E r := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hr2
  induction m generalizing r with
  | zero =>
    have heq : r = K + 1 := by omega
    subst heq
    rw [cfResolvent_of_le a _ _ K E le_rfl, cfResolvent_of_le a _ _ K E le_rfl]
  | succ m ih =>
    have hrK : r ≤ K := by omega
    rw [cfResolvent_eq a _ _ K E hrK, cfResolvent_eq a _ _ K E hrK,
      ih (r + 1) (by omega) (by omega)]
    by_cases hrlt : r < K
    · rw [hbc ⟨r, hrlt⟩]
    · have hreq : r = K := by omega
      rw [hreq, cfResolvent_of_le a ρ (fun _ ↦ 1) K E le_rfl]
      simp

private theorem star_mul_self_complex (z : ℂ) :
    (starRingEnd ℂ) z * z = Complex.ofReal (z.re ^ 2 + z.im ^ 2) := by
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re]
    ring
  · simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_im]
    ring

/-- **Refactorization gauge recovery**: given any canonical matrix parameters `(a, ρ)` and
arbitrary nonzero scales `c` (`∀ k : Fin K, c (k + 1) ≠ 0`), setting `b k := ρ k / c (k + 1)`
recovers `b k * c (k + 1) = ρ k`, conjugates `doorwayTridiagHam` into `canonicalDoorwayHam`, and
preserves `blockFeshbachEff` when the resolvent pivots are nonzero. -/
theorem gaugeDiag_conj_factorization {M_minus K : ℕ} {F : Type*} [Field F]
    (A_minus : Matrix (Fin M_minus) (Fin M_minus) F) (h_col h_row : Fin M_minus → F)
    (a ρ c : ℕ → F) (hc : ∀ k : Fin K, c ((k : ℕ) + 1) ≠ 0) :
    let b : ℕ → F := fun k ↦ ρ k / c (k + 1)
    let Λ := gaugeDiag c M_minus K
    (∀ k : Fin K, b k * c ((k : ℕ) + 1) = ρ k) ∧
      IsUnit Λ ∧
      Λ⁻¹ * doorwayTridiagHam A_minus h_col h_row a b c K * Λ =
        canonicalDoorwayHam A_minus h_col h_row a ρ K ∧
      (∀ E : F, (∀ k : Fin K, cfResolvent a ρ (fun _ ↦ 1) K E ((k : ℕ) + 1) ≠ 0) →
        blockFeshbachEff (doorwayModelBlock A_minus h_col h_row (a 0))
            (doorwayTridiagB b M_minus K) (doorwayTridiagC c M_minus K)
            (outTridiag a b c K) E =
          blockFeshbachEff (doorwayModelBlock A_minus h_col h_row (a 0))
            (doorwayTridiagB ρ M_minus K) (doorwayTridiagC (fun _ ↦ 1) M_minus K)
            (outTridiag a ρ (fun _ ↦ 1) K) E) := by
  intro b Λ
  have hprod : ∀ k : Fin K, b k * c ((k : ℕ) + 1) = ρ k := fun k ↦ div_mul_cancel₀ _ (hc k)
  have hB_eq : doorwayTridiagB (fun k ↦ b k * c (k + 1)) M_minus K =
      doorwayTridiagB ρ M_minus K := by
    ext i j
    rw [doorwayTridiagB_def, doorwayTridiagB_def, of_apply, of_apply]
    split_ifs with h
    · cases K with
      | zero => exact Fin.elim0 j
      | succ K' => exact hprod ⟨0, Nat.succ_pos K'⟩
    · rfl
  have hOut_eq : outTridiag a (fun k ↦ b k * c (k + 1)) (fun _ ↦ 1) K =
      outTridiag a ρ (fun _ ↦ 1) K := by
    ext i j
    rw [outTridiag_apply, outTridiag_apply]
    split_ifs with h1 h2 h3
    · rfl
    · have hilt : (i : ℕ) + 1 < K := by omega
      exact hprod ⟨(i : ℕ) + 1, hilt⟩
    · rfl
    · rfl
  have hgauge := gaugeDiag_conj_doorwayTridiagHam A_minus h_col h_row a b c hc
  have hcanon_ham : canonicalDoorwayHam A_minus h_col h_row a (fun k ↦ b k * c (k + 1)) K =
      canonicalDoorwayHam A_minus h_col h_row a ρ K := by
    rw [canonicalDoorwayHam_def, canonicalDoorwayHam_def, doorwayTridiagHam_def,
      doorwayTridiagHam_def, hB_eq, hOut_eq]
  refine ⟨hprod, hgauge.1, hgauge.2.trans hcanon_ham, fun E hg ↦ ?_⟩
  have hcf_b : ∀ k : Fin K, cfResolvent a b c K E ((k : ℕ) + 1) ≠ 0 := by
    intro k
    rw [cfResolvent_eq_canonical,
      cfResolvent_eq_of_prod_eq E hprod ((k : ℕ) + 1) (by omega)]
    exact hg k
  have heff := blockFeshbachEff_doorwayTridiagHam_eq_canonical A_minus h_col h_row a b c E hcf_b
  rwa [hB_eq, hOut_eq] at heff

/-- **Determinant identification for `D₀(E)`**:
`trailingDet a ρ K 0 E = (canonSubmatrix a ρ K - E • 1).det`. -/
theorem trailingDet_zero_eq_det_canonSubmatrix_sub {R : Type*} [CommRing R] (a ρ : ℕ → R)
    (K : ℕ) (E : R) :
    trailingDet a ρ K 0 E =
      (canonSubmatrix a ρ K - E • (1 : Matrix (Fin (K + 1)) (Fin (K + 1)) R)).det := by
  rw [trailingDet_def, ite_eq_left (Nat.zero_le (K + 1)), Nat.sub_zero]
  congr 1
  ext i j
  rw [canonSubmatrix_def, extTridiag_def, Matrix.sub_apply, Matrix.smul_apply,
    tridiagonalMatrix_apply, tridiagonalMatrix_apply]
  by_cases hij : (i : ℕ) = j
  · have heq : i = j := Fin.ext hij
    subst heq
    simp
  · have hne : i ≠ j := fun h ↦ hij (congrArg Fin.val h)
    simp [hij, Matrix.one_apply_ne hne]

/-- **Determinant identification for `D₁(E)`**:
`trailingDet a ρ K 1 E = (outTridiag a ρ (fun _ ↦ 1) K - E • 1).det`. -/
theorem trailingDet_one_eq_det_outTridiag_sub {R : Type*} [CommRing R] (a ρ : ℕ → R)
    (K : ℕ) (E : R) :
    trailingDet a ρ K 1 E =
      (outTridiag a ρ (fun _ ↦ 1) K - E • (1 : Matrix (Fin K) (Fin K) R)).det := by
  rw [trailingDet_def, ite_eq_left (by omega), Nat.add_sub_cancel, outTridiag_sub_smul,
    outTridiag_def]
  congr 1
  ext i j
  simp only [tridiagonalMatrix_apply, Nat.add_comm 1]

/-- If `extTridiag a b c K` is Hermitian over a `[CommRing R] [StarRing R]`, then
`b k = star (c (k + 1))` for all `k < K`. -/
theorem extTridiag_super_eq_star_sub_of_isHermitian {R : Type*} [CommRing R] [StarRing R]
    {a b c : ℕ → R} {K : ℕ} (hH : (extTridiag a b c K).IsHermitian) (k : Fin K) :
    b k = star (c ((k : ℕ) + 1)) := by
  let i : Fin (K + 1) := ⟨k, by omega⟩
  let j : Fin (K + 1) := ⟨(k : ℕ) + 1, by omega⟩
  have hji := congrFun (congrFun hH.eq j) i
  have h1 : (j : ℕ) ≠ i := by dsimp [i, j]; omega
  have h2 : (j : ℕ) + 1 ≠ i := by dsimp [i, j]; omega
  have h3 : (j : ℕ) = (i : ℕ) + 1 := rfl
  have h4 : (i : ℕ) ≠ j := by dsimp [i, j]; omega
  have h5 : (i : ℕ) + 1 = j := rfl
  have hLHS : (extTridiag a b c K)ᴴ j i = star (b k) := by
    rw [Matrix.conjTranspose_apply, extTridiag_def, tridiagonalMatrix_apply,
      ite_eq_right h4, ite_eq_left h5]
  have hRHS : extTridiag a b c K j i = c ((k : ℕ) + 1) := by
    rw [extTridiag_def, tridiagonalMatrix_apply, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
  rw [hLHS, hRHS] at hji
  simpa using congrArg star hji

/-- Over `ℝ`, Hermiticity of `extTridiag a b c K` forces `0 ≤ b k * c (k + 1)` for all `k < K`. -/
theorem nonneg_prod_of_isHermitian_extTridiag_real {a b c : ℕ → ℝ} {K : ℕ}
    (hH : (extTridiag a b c K).IsHermitian) (k : Fin K) :
    0 ≤ b k * c ((k : ℕ) + 1) := by
  have hbc := extTridiag_super_eq_star_sub_of_isHermitian hH k
  rw [hbc, star_trivial]
  exact mul_self_nonneg _

/-- Over `ℂ`, Hermiticity of `extTridiag a b c K` forces `b k * c (k + 1)` to be real and
nonnegative for every `k < K`. -/
theorem nonneg_re_prod_of_isHermitian_extTridiag_complex {a b c : ℕ → ℂ} {K : ℕ}
    (hH : (extTridiag a b c K).IsHermitian) (k : Fin K) :
    (b k * c ((k : ℕ) + 1)).im = 0 ∧ 0 ≤ (b k * c ((k : ℕ) + 1)).re := by
  have hbc := extTridiag_super_eq_star_sub_of_isHermitian hH k
  rw [hbc, Complex.star_def, star_mul_self_complex]
  exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; positivity⟩

/-- **Obstruction to Hermitian factorization in `extTridiag`**: if any off-diagonal product
`b k * c (k + 1)` has negative real part over `ℂ`, then `extTridiag a b c K` is non-Hermitian
under every factorization `b_k * c_{k+1} = ρ_k`. -/
theorem not_isHermitian_extTridiag_of_neg_prod {a b c : ℕ → ℂ} {K : ℕ}
    (hneg : ∃ k : Fin K, (b k * c ((k : ℕ) + 1)).re < 0) :
    ¬ (extTridiag a b c K).IsHermitian := by
  intro hH
  rcases hneg with ⟨k, hk⟩
  exact absurd hk (not_lt.mpr (nonneg_re_prod_of_isHermitian_extTridiag_complex hH k).2)

/-- **Obstruction to Hermitian factorization in `doorwayTridiagHam`**: if `b k * c (k + 1)` has
negative real part for some `k < K` (including `k = 0`), then the full
`(M_minus + 1 + K) × (M_minus + 1 + K)` Hamiltonian `doorwayTridiagHam` is non-Hermitian. -/
theorem not_isHermitian_doorwayTridiagHam_of_neg_prod {M_minus K : ℕ}
    (A_minus : Matrix (Fin M_minus) (Fin M_minus) ℂ) (h_col h_row : Fin M_minus → ℂ)
    {a b c : ℕ → ℂ} (hneg : ∃ k : Fin K, (b k * c ((k : ℕ) + 1)).re < 0) :
    ¬ (doorwayTridiagHam A_minus h_col h_row a b c K).IsHermitian := by
  intro hH
  rcases hneg with ⟨k, hk⟩
  cases hk_zero : (k : ℕ) with
  | zero =>
    have h0lt : 0 < K := hk_zero ▸ k.isLt
    have hentry := congrFun (congrFun hH.eq (Sum.inr ⟨0, h0lt⟩)) (Sum.inl (doorwayIdx M_minus))
    have hLHS : (doorwayTridiagHam A_minus h_col h_row a b c K)ᴴ
        (Sum.inr ⟨0, h0lt⟩) (Sum.inl (doorwayIdx M_minus)) = star (b 0) := by
      simp [doorwayTridiagHam_def, doorwayTridiagB_def]
    have hRHS : doorwayTridiagHam A_minus h_col h_row a b c K
        (Sum.inr ⟨0, h0lt⟩) (Sum.inl (doorwayIdx M_minus)) = c 1 := by
      simp [doorwayTridiagHam_def, doorwayTridiagC_def]
    rw [hLHS, hRHS] at hentry
    have hb0 : b 0 = star (c 1) := by simpa using congrArg star hentry
    have hk0 : k = ⟨0, h0lt⟩ := Fin.ext hk_zero
    rw [hk0] at hk
    change (b 0 * c 1).re < 0 at hk
    rw [hb0, Complex.star_def, star_mul_self_complex, Complex.ofReal_re] at hk
    linarith [sq_nonneg (c 1).re, sq_nonneg (c 1).im]
  | succ k' =>
    have hlt : k' + 1 < K := hk_zero ▸ k.isLt
    let i : Fin K := ⟨k', by omega⟩
    let j : Fin K := ⟨k' + 1, hlt⟩
    have hentry := congrFun (congrFun hH.eq (Sum.inr j)) (Sum.inr i)
    have hLHS : (doorwayTridiagHam A_minus h_col h_row a b c K)ᴴ
        (Sum.inr j) (Sum.inr i) = star (b (k' + 1)) := by
      rw [Matrix.conjTranspose_apply, doorwayTridiagHam_def, fromBlocks_apply₂₂, outTridiag_apply]
      have h1 : (i : ℕ) ≠ j := by dsimp [i, j]; omega
      have h2 : (i : ℕ) + 1 = j := rfl
      rw [ite_eq_right h1, ite_eq_left h2]
    have hRHS : doorwayTridiagHam A_minus h_col h_row a b c K
        (Sum.inr j) (Sum.inr i) = c (k' + 2) := by
      rw [doorwayTridiagHam_def, fromBlocks_apply₂₂, outTridiag_apply]
      have h1 : (j : ℕ) ≠ i := by dsimp [i, j]; omega
      have h2 : (j : ℕ) + 1 ≠ i := by dsimp [i, j]; omega
      have h3 : (j : ℕ) = (i : ℕ) + 1 := rfl
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
    rw [hLHS, hRHS] at hentry
    have hbk : b (k' + 1) = star (c (k' + 2)) := by simpa using congrArg star hentry
    have hkeq : (k : ℕ) = k' + 1 := hk_zero
    rw [hkeq] at hk
    rw [hbk, Complex.star_def, star_mul_self_complex, Complex.ofReal_re] at hk
    linarith [sq_nonneg (c (k' + 2)).re, sq_nonneg (c (k' + 2)).im]

end RefactorizationAndObstruction

/-! ### 3. Concrete Section 6.2 & 7 witnesses and sharpness boundaries -/

section ConcreteWitnesses

/-- Sample energies `E = ![-1, 0, 1]` realizing the `K = 1` negative-`ρ₀` parameters
`x₁ = 0`, `x₂ = -3`, `y₁ = 2`. -/
def znojilSampleE : Fin 3 → ℝ := ![-1, 0, 1]

/-- Definitional expansion of `znojilSampleE`. -/
theorem znojilSampleE_def : znojilSampleE = ![-1, 0, 1] := by rfl

/-- Sample corner values `G = ![-2 / 3, -3 / 2, -2]` at `znojilSampleE`. -/
noncomputable def znojilSampleG : Fin 3 → ℝ := ![-2 / 3, -3 / 2, -2]

/-- Definitional expansion of `znojilSampleG`. -/
theorem znojilSampleG_def : znojilSampleG = ![-2 / 3, -3 / 2, -2] := by rfl

/-- **Exact reconstruction of the `K = 1` negative-`ρ₀` sample**:
`x₁ = 0, x₂ = -3, y₁ = 2` yields `a₀ = -2, a₁ = 2, ρ₀ = -1` via `k1InverseMap`, and is uniquely
reconstructed and realized by `k1_reconstruct_unique` and `k1_reconstruct_realizes_cornerG` from
the non-collinear sample data `(znojilSampleE, znojilSampleG)`. -/
theorem znojilSample_reconstructs {M_minus : ℕ}
    (A_minus : Matrix (Fin M_minus) (Fin M_minus) ℝ) (h_col h_row : Fin M_minus → ℝ) :
    k1InverseMap (0, 2, (-3 : ℝ)) = (-2, 2, -1) ∧
      (k1LinearMatrix znojilSampleE znojilSampleG).det = -1 / 3 ∧
      (k1LinearMatrix znojilSampleE znojilSampleG).det ≠ 0 ∧
      (∀ α : Fin 3, k1PolyEq (-2) 2 (-1) (znojilSampleE α) (znojilSampleG α) = 0) ∧
      (∀ α : Fin 3,
        doorwayCornerG (doorwayModelBlock A_minus h_col h_row (-2))
            (doorwayTridiagB (fun _ ↦ (-1 : ℝ)) M_minus 1)
            (doorwayTridiagC (fun _ ↦ 1) M_minus 1)
            (outTridiag (fun k ↦ if k = 0 then (-2 : ℝ) else 2) (fun _ ↦ -1) (fun _ ↦ 1) 1)
            (znojilSampleE α) = znojilSampleG α) := by
  have hinv : k1InverseMap (0, 2, (-3 : ℝ)) = (-2, 2, -1) := by
    rw [k1InverseMap_def]; norm_num
  have hdet : (k1LinearMatrix znojilSampleE znojilSampleG).det = -1 / 3 := by
    rw [det_k1LinearMatrix]
    norm_num [znojilSampleE_def, znojilSampleG_def]
  have hdet_ne : (k1LinearMatrix znojilSampleE znojilSampleG).det ≠ 0 := by
    rw [hdet]; norm_num
  have hpoly : ∀ α : Fin 3, k1PolyEq (-2) 2 (-1) (znojilSampleE α) (znojilSampleG α) = 0 := by
    intro α
    rw [k1PolyEq_def]
    fin_cases α <;> norm_num [znojilSampleE_def, znojilSampleG_def]
  have huniq := (k1_reconstruct_unique znojilSampleE znojilSampleG hdet_ne).2 (-2) 2 (-1) hpoly
  have hne : let v := (k1LinearMatrix znojilSampleE znojilSampleG)⁻¹ *ᵥ
      k1LinearRhs znojilSampleE znojilSampleG
      (k1InverseMap (v 1, v 0, v 2)).2.2 ≠ 0 ∨
      ∀ α : Fin 3, (k1InverseMap (v 1, v 0, v 2)).2.1 ≠ znojilSampleE α := by
    left
    rw [← huniq]
    norm_num
  have hreal := k1_reconstruct_realizes_cornerG A_minus h_col h_row znojilSampleE znojilSampleG
    hdet_ne hne
  refine ⟨hinv, hdet, hdet_ne, hpoly, fun α ↦ ?_⟩
  have hrealα := (hreal α).1
  simpa [← huniq] using hrealα

/-- Canonical `2 × 2` complex matrix `\mathcal{S}^{(1)}` for the `a₀ = -2, a₁ = 2, ρ₀ = -1`
witness: `![![-2, -1], ![1, 2]]`. -/
def znojilNegRhoMat : Matrix (Fin 2) (Fin 2) ℂ :=
  canonSubmatrix (fun k ↦ if k = 0 then (-2 : ℂ) else 2) (fun _ ↦ -1) 1

/-- Definitional expansion of `znojilNegRhoMat`. -/
theorem znojilNegRhoMat_def :
    znojilNegRhoMat =
      canonSubmatrix (fun k ↦ if k = 0 then (-2 : ℂ) else 2) (fun _ ↦ -1) 1 := by rfl

/-- Explicit real positive-definite metric `Matrix.of ![![2, 1], ![1, 2]]` over `ℂ` proving
quasi-Hermiticity of `znojilNegRhoMat`. -/
def znojilMetric : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![2, 1], ![1, 2]]

/-- Definitional expansion of `znojilMetric`. -/
theorem znojilMetric_def : znojilMetric = Matrix.of ![![2, 1], ![1, 2]] := by rfl

private theorem znojilMetric_posDef : znojilMetric.PosDef := by
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ).PosDef := Matrix.PosDef.one
  let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 1], ![0, 0]]
  have hB : (Bᴴ * B).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self B
  have heq : znojilMetric = 1 + Bᴴ * B := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [znojilMetric_def, B, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  rw [heq]
  exact h1.add_posSemidef hB

/-- **Non-Hermiticity, real spectrum, and explicit Hermitizability of the `K = 1` negative-`ρ₀`
witness**:
1. No factorization `b₀ * c₁ = -1` makes `ham2 (-2) b₀ c₁ 2` Hermitian; in particular
   `¬ znojilNegRhoMat.IsHermitian`.
2. `znojilNegRhoMat.charpoly = X ^ 2 - 3`, giving real distinct eigenvalues `±√3`.
3. `znojilNegRhoMat.IsQuasiHermitianWith znojilMetric` holds with positive-definite metric
   `znojilMetric`, so `znojilNegRhoMat.IsQuasiHermitian` and `CFC.sqrt znojilMetric` Hermitizes
   `znojilNegRhoMat`. -/
theorem znojilNegRhoMat_properties :
    ¬ znojilNegRhoMat.IsHermitian ∧
      (∀ b c : ℂ, b * c = -1 → ¬ (ham2 (-2) b c 2).IsHermitian) ∧
      znojilNegRhoMat.charpoly = X ^ 2 - C 3 ∧
      znojilNegRhoMat.IsQuasiHermitianWith znojilMetric ∧
      znojilNegRhoMat.IsQuasiHermitian ∧
      (CFC.sqrt znojilMetric * znojilNegRhoMat * (CFC.sqrt znojilMetric)⁻¹).IsHermitian := by
  have hnotH_gen : ∀ b c : ℂ, b * c = -1 → ¬ (ham2 (-2) b c 2).IsHermitian := by
    intro b c hbc hH
    have h01 := congrFun (congrFun hH.eq 1) 0
    have hLHS : (ham2 (-2) b c 2)ᴴ 1 0 = star b := by simp
    have hRHS : ham2 (-2) b c 2 1 0 = c := by simp
    rw [hLHS, hRHS] at h01
    have hb : b = star c := by simpa using congrArg star h01
    rw [hb, Complex.star_def] at hbc
    have him := congrArg Complex.re hbc
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add,
      Complex.neg_re, Complex.one_re] at him
    linarith [sq_nonneg c.re, sq_nonneg c.im]
  have hnotH : ¬ znojilNegRhoMat.IsHermitian := by
    rw [znojilNegRhoMat_def, canonSubmatrix_one]
    exact hnotH_gen (-1) 1 (by norm_num)
  have hchar : znojilNegRhoMat.charpoly = X ^ 2 - C 3 := by
    rw [znojilNegRhoMat_def, canonSubmatrix_one, charpoly_ham2]
    norm_num [sub_eq_add_neg]
  have hqh_with : znojilNegRhoMat.IsQuasiHermitianWith znojilMetric := by
    rw [isQuasiHermitianWith_iff_conjTranspose_mul_eq]
    refine ⟨znojilMetric_posDef, znojilMetric_posDef.isUnit, ?_⟩
    rw [znojilNegRhoMat_def, canonSubmatrix_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, znojilMetric_def, map_ofNat]
  have hqh : znojilNegRhoMat.IsQuasiHermitian := hqh_with.isQuasiHermitian
  have hherm := (isQuasiHermitianWith_cfcSqrt_isHermitian hqh_with).2.2.2.2
  exact ⟨hnotH, hnotH_gen, hchar, hqh_with, hqh, hherm⟩

/-- `znojilNegRhoMat` has distinct eigenvalues and is diagonalizable over `ℂ`. -/
theorem znojilNegRhoMat_isDiagonalizable : znojilNegRhoMat.IsDiagonalizable := by
  rw [znojilNegRhoMat_def, canonSubmatrix_one,
    isDiagonalizable_fin_two_iff (K := ℂ) two_ne_zero]
  right
  norm_num

/-- **`N = 2, M = 1` negative-`ρ` regime**: for `X ≠ 0` and `a ^ 2 > X ^ 2`, the reconstructed
canonical Hamiltonian `ham2 a (X ^ 2 - a ^ 2) 1 (-a)` has negative off-diagonal product
`ρ = X ^ 2 - a ^ 2 < 0` (so no real-symmetric realization `b = c` exists), yet it has real
distinct eigenvalues `±X`, is diagonalizable over `ℝ`, and is quasi-Hermitian over both `ℝ` and `ℂ`.
-/
theorem ham2_neg_rho_isQuasiHermitian (a X : ℝ) (hX : X ≠ 0) (ha : X ^ 2 < a ^ 2) :
    ¬ (∃ b : ℝ, (ham2 a b b (-a)).IsSymm ∧
        (ham2 a b b (-a)).charpoly.eval X = 0 ∧
        (ham2 a b b (-a)).charpoly.eval (-X) = 0) ∧
      (ham2 a (X ^ 2 - a ^ 2) 1 (-a)).charpoly = (Polynomial.X : Polynomial ℝ) ^ 2 - C (X ^ 2) ∧
      (ham2 a (X ^ 2 - a ^ 2) 1 (-a)).IsDiagonalizable ∧
      (ham2 a (X ^ 2 - a ^ 2) 1 (-a)).IsQuasiHermitian ∧
      ((ham2 a (X ^ 2 - a ^ 2) 1 (-a)).map Complex.ofReal).IsQuasiHermitian := by
  have hnotSym : ¬ (∃ b : ℝ, (ham2 a b b (-a)).IsSymm ∧
      (ham2 a b b (-a)).charpoly.eval X = 0 ∧
      (ham2 a b b (-a)).charpoly.eval (-X) = 0) := by
    rw [ham2_symmetric_reconstruct_iff a X hX]
    exact not_le.mpr ha
  have hchar : (ham2 a (X ^ 2 - a ^ 2) 1 (-a)).charpoly =
      (Polynomial.X : Polynomial ℝ) ^ 2 - C (X ^ 2) := by
    rw [charpoly_ham2]
    ring_nf
    simp [sub_eq_add_neg]
  have hdisc : (∃ c : ℝ, ham2 a (X ^ 2 - a ^ 2) 1 (-a) = Matrix.scalar (Fin 2) c) ∨
      0 < (ham2 a (X ^ 2 - a ^ 2) 1 (-a) 0 0 - ham2 a (X ^ 2 - a ^ 2) 1 (-a) 1 1) ^ 2 +
        4 * ham2 a (X ^ 2 - a ^ 2) 1 (-a) 0 1 * ham2 a (X ^ 2 - a ^ 2) 1 (-a) 1 0 := by
    right
    simp only [ham2_zero_zero, ham2_one_one, ham2_zero_one, ham2_one_zero]
    have hcalc : (a - -a) ^ 2 + 4 * (X ^ 2 - a ^ 2) * 1 = 4 * X ^ 2 := by ring
    rw [hcalc]
    positivity
  have hqh := isQuasiHermitian_fin_two_of_pos_discriminant hdisc
  exact ⟨hnotSym, hchar, hqh.1, hqh.2.1, hqh.2.2⟩

/-- **Explicit `M = 2, K = 1` realization witness**: for `A = 1, B = 2, C = 1` and samples
`E = ![0, 2, 3]`, `G = ![2, -2, -7]`, `k1_reconstruct_realizes_cornerG` reconstructs
`a₀ = 4, a₁ = 4, ρ₀ = 8` (distinct from the optimal curve value `B * C / (A - 3) = -1` at
`E = 3`), whose `3 × 3` full Hamiltonian has eigenvalues `0, 2, 7` (preserving the two-level
spectrum `{0, 2}` of `H_{eff}^{(2)}` while adding the third level `7`). -/
theorem m2k1Sample_reconstructs :
    let E : Fin 3 → ℝ := ![0, 2, 3]
    let G : Fin 3 → ℝ := ![2, -2, -7]
    (k1LinearMatrix E G).det = 6 ∧
      (k1LinearMatrix E G).det ≠ 0 ∧
      (∀ α : Fin 3, k1PolyEq 4 4 8 (E α) (G α) = 0) ∧
      (∀ α : Fin 3,
        doorwayCornerG (doorwayModelBlock (Matrix.of ![![(1 : ℝ)]]) ![2] ![1] 4)
            (doorwayTridiagB (fun _ ↦ (8 : ℝ)) 1 1) (doorwayTridiagC (fun _ ↦ 1) 1 1)
            (outTridiag (fun k ↦ if k = 0 then (4 : ℝ) else 4) (fun _ ↦ 8) (fun _ ↦ 1) 1)
            (E α) = G α) ∧
      ((effHamM2 (1 : ℝ) 2 1 (G 0) (E 0) - E 0 • 1).det = 0 ∧
        (effHamM2 (1 : ℝ) 2 1 (G 1) (E 1) - E 1 • 1).det = 0 ∧
        (effHamM2 (1 : ℝ) 2 1 (G 2) (E 2) - E 2 • 1).det ≠ 0) ∧
      (∀ e ∈ ({0, 2, 7} : Set ℝ),
        (e • (1 : Matrix (Fin (1 + 1) ⊕ Fin 1) (Fin (1 + 1) ⊕ Fin 1) ℝ) -
          canonicalDoorwayHam (Matrix.of ![![(1 : ℝ)]]) ![2] ![1] (fun _ ↦ 4)
            (fun _ ↦ 8) 1).det = 0) := by
  intro E G
  have hdet : (k1LinearMatrix E G).det = 6 := by
    rw [det_k1LinearMatrix]; norm_num [E, G]
  have hdet_ne : (k1LinearMatrix E G).det ≠ 0 := by rw [hdet]; norm_num
  have hpoly : ∀ α : Fin 3, k1PolyEq 4 4 8 (E α) (G α) = 0 := by
    intro α; rw [k1PolyEq_def]; fin_cases α <;> norm_num [E, G]
  have huniq := (k1_reconstruct_unique E G hdet_ne).2 4 4 8 hpoly
  have hne : let v := (k1LinearMatrix E G)⁻¹ *ᵥ k1LinearRhs E G
      (k1InverseMap (v 1, v 0, v 2)).2.2 ≠ 0 ∨
      ∀ α : Fin 3, (k1InverseMap (v 1, v 0, v 2)).2.1 ≠ E α := by
    left; rw [← huniq]; norm_num
  have hreal := k1_reconstruct_realizes_cornerG (Matrix.of ![![(1 : ℝ)]]) ![2] ![1] E G hdet_ne hne
  have hseq : (fun k ↦ if k = 0 then (4 : ℝ) else 4) = (fun _ : ℕ ↦ (4 : ℝ)) := by
    ext k; split_ifs <;> rfl
  refine ⟨hdet, hdet_ne, hpoly, fun α ↦ ?_, ⟨?_, ?_, ?_⟩, fun e he ↦ ?_⟩
  · have hrealα := (hreal α).1
    simpa [← huniq] using hrealα
  · rw [det_effHamM2_sub_smul_eq_zero_iff 1 2 1 (G 0) (E 0) (by norm_num [E])]; norm_num [E, G]
  · rw [det_effHamM2_sub_smul_eq_zero_iff 1 2 1 (G 1) (E 1) (by norm_num [E])]; norm_num [E, G]
  · rw [ne_eq, det_effHamM2_sub_smul_eq_zero_iff 1 2 1 (G 2) (E 2) (by norm_num [E])]
    norm_num [E, G]
  · rcases he with rfl | rfl | rfl
    · have hfact := det_smul_one_sub_ham3_eq (1 : ℝ) 2 1 4 4 8 0 (by norm_num)
      rw [hseq] at hfact
      have hG0 : tridiagCornerG (fun _ : ℕ ↦ (4 : ℝ)) (fun _ ↦ 8) (fun _ ↦ 1) 1 0 = 2 := by
        rw [tridiagCornerG_k1_eq]; norm_num
      rw [hfact, hG0]
      norm_num
    · have hfact := det_smul_one_sub_ham3_eq (1 : ℝ) 2 1 4 4 8 2 (by norm_num)
      rw [hseq] at hfact
      have hG2 : tridiagCornerG (fun _ : ℕ ↦ (4 : ℝ)) (fun _ ↦ 8) (fun _ ↦ 1) 1 2 = -2 := by
        rw [tridiagCornerG_k1_eq]; norm_num
      rw [hfact, hG2]
      norm_num
    · have hfact := det_smul_one_sub_ham3_eq (1 : ℝ) 2 1 4 4 8 7 (by norm_num)
      rw [hseq] at hfact
      have hG7 : tridiagCornerG (fun _ : ℕ ↦ (4 : ℝ)) (fun _ ↦ 8) (fun _ ↦ 1) 1 7 = -1 / 3 := by
        rw [tridiagCornerG_k1_eq]; norm_num
      rw [hfact, hG7]
      norm_num

/-- **Sharpness boundary 1 (exceptional point)**: `a₀ = -1, a₁ = 1, ρ₀ = -1` has negative
`ρ₀ = -1` and purely real spectrum (`charpoly = X ^ 2`), yet it is a `2 × 2` exceptional point and
therefore NOT quasi-Hermitian (nor Hermitizable). -/
def znojilExceptionalMat : Matrix (Fin 2) (Fin 2) ℂ :=
  canonSubmatrix (fun k ↦ if k = 0 then (-1 : ℂ) else 1) (fun _ ↦ -1) 1

/-- Definitional expansion of `znojilExceptionalMat`. -/
theorem znojilExceptionalMat_def :
    znojilExceptionalMat =
      canonSubmatrix (fun k ↦ if k = 0 then (-1 : ℂ) else 1) (fun _ ↦ -1) 1 := by rfl

/-- `znojilExceptionalMat` has real repeated eigenvalue `0` yet is an exceptional point and hence
not quasi-Hermitian. -/
theorem not_isQuasiHermitian_znojilExceptionalMat :
    znojilExceptionalMat.charpoly = X ^ 2 ∧
      znojilExceptionalMat.IsExceptionalPoint2 ∧
      ¬ znojilExceptionalMat.IsQuasiHermitian := by
  have hchar : znojilExceptionalMat.charpoly = X ^ 2 := by
    rw [znojilExceptionalMat_def, canonSubmatrix_one, charpoly_ham2]
    norm_num
  have hEP : znojilExceptionalMat.IsExceptionalPoint2 := by
    have htr : znojilExceptionalMat.trace = 0 := by
      rw [znojilExceptionalMat_def, canonSubmatrix_one, trace_ham2]
      norm_num
    rw [isExceptionalPoint2_iff_det_eq_zero_of_trace_eq_zero two_ne_zero htr]
    refine ⟨?_, ?_⟩
    · rw [znojilExceptionalMat_def, canonSubmatrix_one, det_ham2]
      norm_num
    · intro h0
      have h00 := congrFun (congrFun h0 0) 0
      rw [znojilExceptionalMat_def, canonSubmatrix_one, ham2_zero_zero] at h00
      norm_num at h00
  exact ⟨hchar, hEP, fun hQ ↦ hQ.not_isExceptionalPoint2_complex hEP⟩

/-- **Sharpness boundary 2 (non-real spectrum)**: `a₀ = 0, a₁ = 0, ρ₀ = -1` has negative `ρ₀ = -1`
and eigenvalues `±i` (`charpoly = X ^ 2 + 1`), hence is NOT quasi-Hermitian (nor Hermitizable). -/
def znojilComplexMat : Matrix (Fin 2) (Fin 2) ℂ :=
  canonSubmatrix (fun _ ↦ (0 : ℂ)) (fun _ ↦ -1) 1

/-- Definitional expansion of `znojilComplexMat`. -/
theorem znojilComplexMat_def :
    znojilComplexMat = canonSubmatrix (fun _ ↦ (0 : ℂ)) (fun _ ↦ -1) 1 := by rfl

/-- `znojilComplexMat` has imaginary eigenvalue `I` and is therefore not quasi-Hermitian. -/
theorem not_isQuasiHermitian_znojilComplexMat :
    znojilComplexMat.charpoly = X ^ 2 + 1 ∧
      (znojilComplexMat *ᵥ ![1, -Complex.I] = Complex.I • ![1, -Complex.I]) ∧
      ¬ znojilComplexMat.IsQuasiHermitian := by
  have hchar : znojilComplexMat.charpoly = X ^ 2 + 1 := by
    rw [znojilComplexMat_def, canonSubmatrix_one, charpoly_ham2]
    norm_num
  have heig : znojilComplexMat *ᵥ ![1, -Complex.I] = Complex.I • ![1, -Complex.I] := by
    rw [znojilComplexMat_def, canonSubmatrix_one]
    ext i
    fin_cases i <;> simp [ham2_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hnotQ : ¬ znojilComplexMat.IsQuasiHermitian := by
    intro hQ
    have hv : (![1, -Complex.I] : Fin 2 → ℂ) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
    have him := hQ.im_eigenvalue_eq_zero_complex hv heig
    norm_num at him
  exact ⟨hchar, heig, hnotQ⟩

end ConcreteWitnesses

end Papers.arxiv_2506_22854
