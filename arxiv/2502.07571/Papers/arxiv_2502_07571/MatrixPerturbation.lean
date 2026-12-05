module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat A. Nghiem, Tzu-Chieh Wei, "Estimation
   of Nonlinear Physical Quantities By Measuring Ancillas", arXiv:2502.07571v1,
   https://arxiv.org/abs/2502.07571v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2502_07571.QSVT

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Papers.arxiv_2502_07571.PolyApprox
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Matrix Spectral Perturbation, QSVT Robustness, and Unitary Exponentials

This module establishes the unconditional operator-norm perturbation estimates and spectral
exponential identities needed for the QSVT and density-matrix-exponentiation transformations in
`Transformations.lean`:

1. Eigenbasis operator-norm bounds (`norm_le_of_eigenvectorBasis_smul`, `norm_cfc_le`,
   `norm_cfc_sub_cfc_le`) and Loewner-order eigenvalue characterizations
   (`loewner_Icc_iff_eigenvalues`, `eigenvalues_ge_of_norm_sub_le`).
2. Telescoping power perturbation (`norm_pow_sub_pow_le`) and operator continuity of the
   positive-semidefinite square root (`norm_sqrt_sub_sqrt_le`: `‖√X - √Y‖ ≤ √‖X - Y‖`).
3. Canonical Halmos dilation (`halmosDilation`) and GSLW Lemma 22 QSVT polynomial robustness
   (`norm_cfc_poly_sub_le`: `‖P(A) - P(B)‖ ≤ 4 d √Δ` for `‖A - B‖ ≤ Δ ≤ 1`).
4. Sharp linear-in-`‖A - B‖` perturbation bounds on `[β, 1]` for positive fractional powers
   (`norm_rpow_sub_rpow_le`), negative fractional powers (`norm_neg_rpow_sub_neg_rpow_le`), and
   `log(1 / x)` (`norm_cfc_log_inv_sub_le`).
5. Spectral diagonalization and unitarity of `exp((-I * t) • H)` for Hermitian `H`.

## Main definitions

- `Papers.«arxiv-2502.07571».halmosDilation`: canonical Hermitian-involution block encoding of a
  Hermitian contraction `X` via `[[X, √(1 - X²)], [√(1 - X²), -X]]`.

## Main results

- `Papers.«arxiv-2502.07571».norm_sqrt_sub_sqrt_le`
- `Papers.«arxiv-2502.07571».norm_cfc_poly_sub_le`
- `Papers.«arxiv-2502.07571».norm_rpow_sub_rpow_le`
- `Papers.«arxiv-2502.07571».norm_neg_rpow_sub_neg_rpow_le`
- `Papers.«arxiv-2502.07571».norm_cfc_log_inv_sub_le`
- `Papers.«arxiv-2502.07571».exp_neg_I_smul_mem_unitaryGroup`
- `Papers.«arxiv-2502.07571».exp_neg_I_smul_mulVec_eigenvector`
-/

public section

noncomputable section

namespace Papers.arxiv_2502_07571

open Matrix Polynomial Finset
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator InnerProductSpace

/-! ### Part 1: Eigenbasis Operator-Norm Bounds and Loewner Order -/

/-- If a matrix `T` is diagonal in the orthonormal eigenbasis of a Hermitian matrix `A` with
eigenvalues `w i` satisfying `‖w i‖ ≤ M`, then `‖T‖ ≤ M` in the `ℓ²` operator norm. -/
theorem norm_le_of_eigenvectorBasis_smul {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {T : Matrix n n ℂ} {w : n → ℂ}
    (hw : ∀ i : n, T *ᵥ (hA.eigenvectorBasis i).ofLp = w i • (hA.eigenvectorBasis i).ofLp)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ i : n, ‖w i‖ ≤ M) :
    ‖T‖ ≤ M := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun x ↦ ?_
  change ‖T.toEuclideanLin x‖ ≤ M * ‖x‖
  let b := hA.eigenvectorBasis
  have hx_exp : x = ∑ i : n, b.repr x i • b i := (b.sum_repr x).symm
  have hTx : T.toEuclideanLin x = ∑ i : n, (w i * b.repr x i) • b i := by
    conv_lhs => rw [hx_exp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul]
    have hbi : T.toEuclideanLin (b i) = w i • b i := by
      ext k
      exact congrFun (hw i) k
    rw [hbi, smul_smul, mul_comm]
  have hnorm_sq : ‖T.toEuclideanLin x‖ ^ 2 = ∑ i : n, ‖w i * b.repr x i‖ ^ 2 := by
    rw [hTx, ← b.repr.norm_map, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcoord : (b.repr (∑ j : n, (w j * b.repr x j) • b j)).ofLp i = w i * b.repr x i := by
      rw [OrthonormalBasis.repr_apply_apply, inner_sum]
      simp [inner_smul_right, orthonormal_iff_ite.mp b.orthonormal]
    rw [hcoord]
  have hx_sq : ‖x‖ ^ 2 = ∑ i : n, ‖b.repr x i‖ ^ 2 := by
    rw [← b.repr.norm_map, EuclideanSpace.norm_sq_eq]
  have hsq_le : ‖T.toEuclideanLin x‖ ^ 2 ≤ (M * ‖x‖) ^ 2 := by
    rw [hnorm_sq, mul_pow, hx_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hbound i) 2) (sq_nonneg _)
  nlinarith [norm_nonneg (T.toEuclideanLin x), mul_nonneg hM (norm_nonneg x)]

/-- Action of `cfc f A` on an eigenvector of a Hermitian matrix `A`. -/
theorem cfc_mulVec_eigenvector {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) (i : n) :
    cfc f A *ᵥ (hA.eigenvectorBasis i).ofLp =
      ((f (hA.eigenvalues i) : ℝ) : ℂ) • (hA.eigenvectorBasis i).ofLp := by
  have h1 := hA.toEuclideanLin_cfc_apply_of_apply_eq_smul f
    (μ := hA.eigenvalues i) (x := hA.eigenvectorBasis i) (by
      ext k
      simpa [Complex.real_smul] using congrFun (hA.mulVec_eigenvectorBasis i) k)
  exact congrArg WithLp.ofLp h1

/-- Operator-norm bound for `cfc f A` on a Hermitian matrix `A`. -/
theorem norm_cfc_le {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ i : n, |f (hA.eigenvalues i)| ≤ M) :
    ‖cfc f A‖ ≤ M :=
  norm_le_of_eigenvectorBasis_smul hA (w := fun i ↦ ((f (hA.eigenvalues i) : ℝ) : ℂ))
    (fun i ↦ cfc_mulVec_eigenvector hA f i) hM fun i ↦ by
      simpa [Complex.norm_real, Real.norm_eq_abs] using hf i

/-- Operator-norm bound for the difference `cfc f A - cfc g A` on a Hermitian matrix `A`. -/
theorem norm_cfc_sub_cfc_le {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (f g : ℝ → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hfg : ∀ i : n, |f (hA.eigenvalues i) - g (hA.eigenvalues i)| ≤ M) :
    ‖cfc f A - cfc g A‖ ≤ M :=
  norm_le_of_eigenvectorBasis_smul hA
    (w := fun i ↦ (((f (hA.eigenvalues i) - g (hA.eigenvalues i) : ℝ) : ℂ)))
    (fun i ↦ by
      rw [Matrix.sub_mulVec, cfc_mulVec_eigenvector, cfc_mulVec_eigenvector, ← sub_smul]
      push_cast; rfl)
    hM fun i ↦ by rw [Complex.norm_real, Real.norm_eq_abs]; exact hfg i

/-- Two matrices that agree on the orthonormal eigenbasis of a Hermitian matrix `A` are equal. -/
theorem eq_of_mulVec_eigenvectorBasis_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {S T : Matrix n n ℂ}
    (h : ∀ i : n, S *ᵥ (hA.eigenvectorBasis i).ofLp = T *ᵥ (hA.eigenvectorBasis i).ofLp) :
    S = T := by
  apply Matrix.toEuclideanLin.injective
  apply hA.eigenvectorBasis.toBasis.ext
  intro i
  ext k
  exact congrFun (h i) k

/-- Spectral characterization of the Loewner interval `a • 1 ≤ A ≤ b • 1` for Hermitian `A`. -/
theorem loewner_Icc_iff_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {a b : ℝ} :
    ((a : ℂ) • (1 : Matrix n n ℂ) ≤ A ∧ A ≤ (b : ℂ) • (1 : Matrix n n ℂ)) ↔
      ∀ i : n, a ≤ hA.eigenvalues i ∧ hA.eigenvalues i ≤ b := by
  have hlo : (a : ℂ) • (1 : Matrix n n ℂ) ≤ A ↔ ∀ i : n, a ≤ hA.eigenvalues i := by
    rw [Matrix.le_iff]
    have hdiff : A - (a : ℂ) • (1 : Matrix n n ℂ) = cfc (fun x : ℝ ↦ x - a) A := by
      refine eq_of_mulVec_eigenvectorBasis_eq hA fun i ↦ ?_
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, cfc_mulVec_eigenvector]
      have heig : A *ᵥ (hA.eigenvectorBasis i).ofLp =
          ((hA.eigenvalues i : ℝ) : ℂ) • (hA.eigenvectorBasis i).ofLp := by
        simpa [Complex.real_smul] using hA.mulVec_eigenvectorBasis i
      rw [heig, ← sub_smul]; push_cast; rfl
    rw [hdiff]
    constructor
    · intro hpsd i
      have hv := hpsd.dotProduct_mulVec_nonneg (hA.eigenvectorBasis i).ofLp
      rw [cfc_mulVec_eigenvector, dotProduct_smul, smul_eq_mul] at hv
      have hunit : star (hA.eigenvectorBasis i).ofLp ⬝ᵥ (hA.eigenvectorBasis i).ofLp = 1 := by
        have horth := orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal i i
        simp only [↓reduceIte, PiLp.inner_apply, RCLike.inner_apply] at horth
        simpa [dotProduct, mul_comm] using horth
      rw [hunit, mul_one] at hv
      have hre : 0 ≤ hA.eigenvalues i - a := by
        simpa [Complex.le_def] using hv
      linarith
    · intro hall
      have hnn : (0 : Matrix n n ℂ) ≤ cfc (fun x : ℝ ↦ x - a) A :=
        cfc_nonneg fun x hx ↦ by
          rw [hA.spectrum_real_eq_range_eigenvalues] at hx
          obtain ⟨i, rfl⟩ := hx
          linarith [hall i]
      exact Matrix.nonneg_iff_posSemidef.mp hnn
  have hhi : A ≤ (b : ℂ) • (1 : Matrix n n ℂ) ↔ ∀ i : n, hA.eigenvalues i ≤ b := by
    rw [Matrix.le_iff]
    have hdiff : (b : ℂ) • (1 : Matrix n n ℂ) - A = cfc (fun x : ℝ ↦ b - x) A := by
      refine eq_of_mulVec_eigenvectorBasis_eq hA fun i ↦ ?_
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, cfc_mulVec_eigenvector]
      have heig : A *ᵥ (hA.eigenvectorBasis i).ofLp =
          ((hA.eigenvalues i : ℝ) : ℂ) • (hA.eigenvectorBasis i).ofLp := by
        simpa [Complex.real_smul] using hA.mulVec_eigenvectorBasis i
      rw [heig, ← sub_smul]; push_cast; rfl
    rw [hdiff]
    constructor
    · intro hpsd i
      have hv := hpsd.dotProduct_mulVec_nonneg (hA.eigenvectorBasis i).ofLp
      rw [cfc_mulVec_eigenvector, dotProduct_smul, smul_eq_mul] at hv
      have hunit : star (hA.eigenvectorBasis i).ofLp ⬝ᵥ (hA.eigenvectorBasis i).ofLp = 1 := by
        have horth := orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal i i
        simp only [↓reduceIte, PiLp.inner_apply, RCLike.inner_apply] at horth
        simpa [dotProduct, mul_comm] using horth
      rw [hunit, mul_one] at hv
      have hre : 0 ≤ b - hA.eigenvalues i := by
        simpa [Complex.le_def] using hv
      linarith
    · intro hall
      have hnn : (0 : Matrix n n ℂ) ≤ cfc (fun x : ℝ ↦ b - x) A :=
        cfc_nonneg fun x hx ↦ by
          rw [hA.spectrum_real_eq_range_eigenvalues] at hx
          obtain ⟨i, rfl⟩ := hx
          linarith [hall i]
      exact Matrix.nonneg_iff_posSemidef.mp hnn
  rw [hlo, hhi, forall_and]

/-- Weyl eigenvalue lower bound under Hermitian perturbation: if every eigenvalue of `A` is at
least `β` and `‖B - A‖ ≤ Δ`, then every eigenvalue of `B` is at least `β - Δ`. -/
theorem eigenvalues_ge_of_norm_sub_le {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) {β Δ : ℝ}
    (hβ : ∀ i : n, β ≤ hA.eigenvalues i) (hΔ : ‖B - A‖ ≤ Δ) (i : n) :
    β - Δ ≤ hB.eigenvalues i := by
  let v : EuclideanSpace ℂ n := hB.eigenvectorBasis i
  have hv_norm : ‖v‖ = 1 := hB.eigenvectorBasis.orthonormal.1 i
  have hv_unit : star v.ofLp ⬝ᵥ v.ofLp = 1 := by
    have horth := (orthonormal_iff_ite.mp hB.eigenvectorBasis.orthonormal) i i
    simp only [↓reduceIte, PiLp.inner_apply, RCLike.inner_apply] at horth
    simpa [v, dotProduct, mul_comm] using horth
  have hBv : B *ᵥ v.ofLp = (hB.eigenvalues i : ℂ) • v.ofLp := by
    simpa [v, Complex.real_smul] using hB.mulVec_eigenvectorBasis i
  have hA_psd : (A - (β : ℂ) • (1 : Matrix n n ℂ)).PosSemidef := by
    have hcfc : A - (β : ℂ) • (1 : Matrix n n ℂ) = cfc (fun x : ℝ ↦ x - β) A := by
      refine eq_of_mulVec_eigenvectorBasis_eq hA fun j ↦ ?_
      have heig : A *ᵥ (hA.eigenvectorBasis j).ofLp =
          (hA.eigenvalues j : ℂ) • (hA.eigenvectorBasis j).ofLp := by
        simpa [Complex.real_smul] using hA.mulVec_eigenvectorBasis j
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, heig, cfc_mulVec_eigenvector]
      push_cast; rw [sub_smul]
    rw [hcfc]
    exact Matrix.nonneg_iff_posSemidef.mp (cfc_nonneg fun x hx ↦ by
      rw [hA.spectrum_real_eq_range_eigenvalues] at hx
      obtain ⟨j, rfl⟩ := hx; linarith [hβ j])
  have hAv_ge : β ≤ (star v.ofLp ⬝ᵥ A *ᵥ v.ofLp).re := by
    have hq : 0 ≤ star v.ofLp ⬝ᵥ (A - (β : ℂ) • (1 : Matrix n n ℂ)) *ᵥ v.ofLp :=
      hA_psd.dotProduct_mulVec_nonneg v.ofLp
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, hv_unit, smul_eq_mul, mul_one] at hq
    have hre : 0 ≤ (star v.ofLp ⬝ᵥ A *ᵥ v.ofLp - (β : ℂ)).re := (Complex.le_def.mp hq).1
    rw [Complex.sub_re, Complex.ofReal_re] at hre
    linarith
  have hdiff_le : |(star v.ofLp ⬝ᵥ (B - A) *ᵥ v.ofLp).re| ≤ Δ := by
    have hinner : ⟪v, Matrix.toEuclideanLin (B - A) v⟫_ℂ = star v.ofLp ⬝ᵥ (B - A) *ᵥ v.ofLp := by
      rw [PiLp.inner_apply]
      simp [dotProduct, RCLike.inner_apply, mul_comm, Matrix.sub_mulVec]
    have hop : ‖Matrix.toEuclideanLin (B - A) v‖ ≤ ‖B - A‖ * ‖v‖ := by
      rw [Matrix.l2_opNorm_def]
      exact ContinuousLinearMap.le_opNorm
        ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) (B - A)) v
    calc
      |(star v.ofLp ⬝ᵥ (B - A) *ᵥ v.ofLp).re|
          ≤ ‖star v.ofLp ⬝ᵥ (B - A) *ᵥ v.ofLp‖ := Complex.abs_re_le_norm _
      _ = ‖⟪v, Matrix.toEuclideanLin (B - A) v⟫_ℂ‖ := by rw [hinner]
      _ ≤ ‖v‖ * ‖Matrix.toEuclideanLin (B - A) v‖ := norm_inner_le_norm _ _
      _ = ‖Matrix.toEuclideanLin (B - A) v‖ := by rw [hv_norm, one_mul]
      _ ≤ ‖B - A‖ * ‖v‖ := hop
      _ ≤ Δ * 1 := by rw [hv_norm]; exact mul_le_mul_of_nonneg_right hΔ zero_le_one
      _ = Δ := mul_one Δ
  have hBval : (star v.ofLp ⬝ᵥ B *ᵥ v.ofLp).re = hB.eigenvalues i := by
    rw [hBv, dotProduct_smul, hv_unit, smul_eq_mul, mul_one, Complex.ofReal_re]
  have hsplit : (star v.ofLp ⬝ᵥ B *ᵥ v.ofLp).re =
      (star v.ofLp ⬝ᵥ A *ᵥ v.ofLp).re + (star v.ofLp ⬝ᵥ (B - A) *ᵥ v.ofLp).re := by
    have : B *ᵥ v.ofLp = A *ᵥ v.ofLp + (B - A) *ᵥ v.ofLp := by
      rw [Matrix.sub_mulVec]; abel
    rw [this, dotProduct_add, Complex.add_re]
  linarith [(abs_le.mp hdiff_le).1]

/-! ### Part 2: Telescoping Power Perturbation and Operator Square-Root Continuity -/

private theorem l2_opNorm_pow_le {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) : ∀ k : ℕ, ‖U ^ k‖ ≤ ‖U‖ ^ k
  | 0 => by
    simpa only [pow_zero] using norm_unitary_le_one (Submonoid.one_mem (Matrix.unitaryGroup n ℂ))
  | k + 1 => by
    rw [pow_succ', pow_succ']
    exact (Matrix.l2_opNorm_mul U (U ^ k)).trans
      (mul_le_mul_of_nonneg_left (l2_opNorm_pow_le U k) (norm_nonneg U))

/-- Telescoping operator-norm bound for matrix powers:
`‖U ^ k - V ^ k‖ ≤ k * r ^ (k - 1) * ‖U - V‖` whenever `‖U‖ ≤ r` and `‖V‖ ≤ r`. -/
theorem norm_pow_sub_pow_le {n : Type*} [Fintype n] [DecidableEq n]
    (U V : Matrix n n ℂ) {r : ℝ} (hU : ‖U‖ ≤ r) (hV : ‖V‖ ≤ r) (hr : 0 ≤ r) :
    ∀ k : ℕ, ‖U ^ k - V ^ k‖ ≤ (k : ℝ) * r ^ (k - 1) * ‖U - V‖
  | 0 => by simp
  | 1 => by simp
  | k + 2 => by
    have ih := norm_pow_sub_pow_le U V hU hV hr (k + 1)
    have hsplit : U ^ (k + 2) - V ^ (k + 2) =
        (U - V) * U ^ (k + 1) + V * (U ^ (k + 1) - V ^ (k + 1)) := by
      simp only [pow_succ', sub_mul, mul_sub]; abel
    have hUk : ‖U ^ (k + 1)‖ ≤ r ^ (k + 1) :=
      (l2_opNorm_pow_le U (k + 1)).trans (pow_le_pow_left₀ (norm_nonneg U) hU (k + 1))
    calc
      ‖U ^ (k + 2) - V ^ (k + 2)‖
          ≤ ‖(U - V) * U ^ (k + 1)‖ + ‖V * (U ^ (k + 1) - V ^ (k + 1))‖ := by
        rw [hsplit]; exact norm_add_le _ _
      _ ≤ ‖U - V‖ * ‖U ^ (k + 1)‖ + ‖V‖ * ‖U ^ (k + 1) - V ^ (k + 1)‖ :=
        add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
      _ ≤ ‖U - V‖ * r ^ (k + 1) + r * (((k + 1 : ℕ) : ℝ) * r ^ k * ‖U - V‖) := by
        refine add_le_add (mul_le_mul_of_nonneg_left hUk (norm_nonneg _)) ?_
        have h1 : ‖V‖ * ‖U ^ (k + 1) - V ^ (k + 1)‖ ≤ r * ‖U ^ (k + 1) - V ^ (k + 1)‖ :=
          mul_le_mul_of_nonneg_right hV (norm_nonneg _)
        refine h1.trans (mul_le_mul_of_nonneg_left ?_ hr)
        simpa only [Nat.add_sub_cancel] using ih
      _ = ((k + 2 : ℕ) : ℝ) * r ^ (k + 1) * ‖U - V‖ := by
        push_cast; rw [pow_succ']; ring

/-- Operator continuity of the positive-semidefinite square root (Bhatia, Theorem X.1.1):
`‖√X - √Y‖ ≤ √‖X - Y‖` in the `ℓ²` operator norm for all positive semidefinite `X, Y`. -/
theorem norm_sqrt_sub_sqrt_le {n : Type*} [Fintype n] [DecidableEq n]
    {X Y : Matrix n n ℂ} (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    ‖cfc Real.sqrt X - cfc Real.sqrt Y‖ ≤ Real.sqrt ‖X - Y‖ := by
  let SX : Matrix n n ℂ := cfc Real.sqrt X
  let SY : Matrix n n ℂ := cfc Real.sqrt Y
  let D : Matrix n n ℂ := SX - SY
  have hSX_psd : SX.PosSemidef := Matrix.nonneg_iff_posSemidef.mp
    (cfc_nonneg fun x _ ↦ Real.sqrt_nonneg x)
  have hSY_psd : SY.PosSemidef := Matrix.nonneg_iff_posSemidef.mp
    (cfc_nonneg fun x _ ↦ Real.sqrt_nonneg x)
  have hSX_sq : SX * SX = X := by
    refine eq_of_mulVec_eigenvectorBasis_eq hX.isHermitian fun i ↦ ?_
    rw [← Matrix.mulVec_mulVec, cfc_mulVec_eigenvector, Matrix.mulVec_smul,
      cfc_mulVec_eigenvector, smul_smul, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (hX.eigenvalues_nonneg i)]
    simpa [Complex.real_smul] using (hX.isHermitian.mulVec_eigenvectorBasis i).symm
  have hSY_sq : SY * SY = Y := by
    refine eq_of_mulVec_eigenvectorBasis_eq hY.isHermitian fun i ↦ ?_
    rw [← Matrix.mulVec_mulVec, cfc_mulVec_eigenvector, Matrix.mulVec_smul,
      cfc_mulVec_eigenvector, smul_smul, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (hY.eigenvalues_nonneg i)]
    simpa [Complex.real_smul] using (hY.isHermitian.mulVec_eigenvectorBasis i).symm
  have hD_herm : D.IsHermitian := hSX_psd.isHermitian.sub hSY_psd.isHermitian
  change ‖D‖ ≤ Real.sqrt ‖X - Y‖
  rw [Real.le_sqrt (norm_nonneg D) (norm_nonneg _)]
  by_cases hn : IsEmpty n
  · have hD0 : D = 0 := by ext i; exact isEmptyElim i
    simp [hD0]
  · have : Nonempty n := not_isEmpty_iff.mp hn
    have hnorm : ‖D‖ = ‖hD_herm.eigenvalues‖ := hD_herm.l2_opNorm_eq_norm_eigenvalues
    obtain ⟨j, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i : n ↦ ‖hD_herm.eigenvalues i‖)
    have hD_eq : ‖D‖ = |hD_herm.eigenvalues j| := by
      rw [hnorm, Pi.norm_def]
      have hsup : Finset.univ.sup (fun i : n ↦ ‖hD_herm.eigenvalues i‖₊) =
          ‖hD_herm.eigenvalues j‖₊ := by
        apply le_antisymm
        · refine Finset.sup_le fun i _ ↦ ?_
          have h1 : ‖hD_herm.eigenvalues i‖ ≤ ‖hD_herm.eigenvalues j‖ := by
            rw [← hj.2]
            exact Finset.le_sup' (fun k : n ↦ ‖hD_herm.eigenvalues k‖) (Finset.mem_univ i)
          exact_mod_cast h1
        · exact Finset.le_sup (f := fun i : n ↦ ‖hD_herm.eigenvalues i‖₊) (Finset.mem_univ j)
      rw [hsup]; exact Real.norm_eq_abs _
    let v : EuclideanSpace ℂ n := hD_herm.eigenvectorBasis j
    let μ : ℝ := hD_herm.eigenvalues j
    have hv_norm : ‖v‖ = 1 := hD_herm.eigenvectorBasis.orthonormal.1 j
    have hDv : D.toEuclideanLin v = (μ : ℂ) • v := by
      ext k; simpa [v, μ, Complex.real_smul] using congrFun (hD_herm.mulVec_eigenvectorBasis j) k
    have hXY : X - Y = D * SX + SY * D := by
      rw [← hSX_sq, ← hSY_sq]; dsimp only [D]; noncomm_ring
    have hinner : ⟪v, (X - Y).toEuclideanLin v⟫_ℂ =
        (μ : ℂ) * (⟪v, SX.toEuclideanLin v⟫_ℂ + ⟪v, SY.toEuclideanLin v⟫_ℂ) := by
      have hadj : ∀ (H : Matrix n n ℂ), H.IsHermitian → ∀ u w : EuclideanSpace ℂ n,
          ⟪u, H.toEuclideanLin w⟫_ℂ = ⟪H.toEuclideanLin u, w⟫_ℂ := by
        intro H hH u w
        rw [PiLp.inner_apply, PiLp.inner_apply]
        have hdot : ∀ a b : EuclideanSpace ℂ n,
            ∑ r : n, inner ℂ (a.ofLp r) (b.ofLp r) = star a.ofLp ⬝ᵥ b.ofLp := by
          intro a b; simp [dotProduct, mul_comm]
        rw [hdot, hdot]
        change star u.ofLp ⬝ᵥ (H *ᵥ w.ofLp) = star (H *ᵥ u.ofLp) ⬝ᵥ w.ofLp
        rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, hH.eq]
      have h1 : (X - Y).toEuclideanLin v =
          D.toEuclideanLin (SX.toEuclideanLin v) + SY.toEuclideanLin (D.toEuclideanLin v) := by
        rw [hXY]; ext k
        change ((D * SX + SY * D) *ᵥ v.ofLp) k =
          (D *ᵥ (SX *ᵥ v.ofLp)) k + (SY *ᵥ (D *ᵥ v.ofLp)) k
        simp [Matrix.add_mulVec, Matrix.mulVec_mulVec]
      rw [h1, inner_add_right, hadj D hD_herm v (SX.toEuclideanLin v), hDv,
        inner_smul_left, Complex.conj_ofReal, map_smul, inner_smul_right, mul_add]
    let a : ℝ := (⟪v, SX.toEuclideanLin v⟫_ℂ).re
    let b : ℝ := (⟪v, SY.toEuclideanLin v⟫_ℂ).re
    have ha_nn : 0 ≤ a := by
      have h := hSX_psd.dotProduct_mulVec_nonneg v.ofLp
      have heq : ⟪v, SX.toEuclideanLin v⟫_ℂ = star v.ofLp ⬝ᵥ (SX *ᵥ v.ofLp) := by
        rw [PiLp.inner_apply]; simp [dotProduct, mul_comm]
      rw [show a = (⟪v, SX.toEuclideanLin v⟫_ℂ).re from rfl, heq]
      exact (Complex.le_def.mp h).1
    have hb_nn : 0 ≤ b := by
      have h := hSY_psd.dotProduct_mulVec_nonneg v.ofLp
      have heq : ⟪v, SY.toEuclideanLin v⟫_ℂ = star v.ofLp ⬝ᵥ (SY *ᵥ v.ofLp) := by
        rw [PiLp.inner_apply]; simp [dotProduct, mul_comm]
      rw [show b = (⟪v, SY.toEuclideanLin v⟫_ℂ).re from rfl, heq]
      exact (Complex.le_def.mp h).1
    have hab : a - b = μ := by
      have hsub : ⟪v, D.toEuclideanLin v⟫_ℂ =
          ⟪v, SX.toEuclideanLin v⟫_ℂ - ⟪v, SY.toEuclideanLin v⟫_ℂ := by
        have hlin : D.toEuclideanLin v = SX.toEuclideanLin v - SY.toEuclideanLin v := by
          ext k; change ((SX - SY) *ᵥ v.ofLp) k = (SX *ᵥ v.ofLp) k - (SY *ᵥ v.ofLp) k
          simp [Matrix.sub_mulVec]
        rw [hlin, inner_sub_right]
      have hre := congrArg Complex.re hsub
      rw [hDv, inner_smul_right, inner_self_eq_norm_sq_to_K, hv_norm] at hre
      simpa [a, b] using hre.symm
    have hμ_le_ab : |μ| ≤ a + b := by
      rw [← hab, abs_le]; constructor <;> linarith
    have hre_inner : (⟪v, (X - Y).toEuclideanLin v⟫_ℂ).re = μ * (a + b) := by
      rw [hinner]; simp [a, b]
    have hre_le : |(⟪v, (X - Y).toEuclideanLin v⟫_ℂ).re| ≤ ‖X - Y‖ := by
      calc
        |(⟪v, (X - Y).toEuclideanLin v⟫_ℂ).re|
            ≤ ‖⟪v, (X - Y).toEuclideanLin v⟫_ℂ‖ := Complex.abs_re_le_norm _
        _ ≤ ‖v‖ * ‖(X - Y).toEuclideanLin v‖ := norm_inner_le_norm _ _
        _ = ‖(X - Y).toEuclideanLin v‖ := by rw [hv_norm, one_mul]
        _ ≤ ‖X - Y‖ * ‖v‖ := by
          rw [Matrix.l2_opNorm_def]
          exact ContinuousLinearMap.le_opNorm
            ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) (X - Y)) v
        _ = ‖X - Y‖ := by rw [hv_norm, mul_one]
    rw [hD_eq]
    calc
      |μ| ^ 2 = |μ| * |μ| := sq |μ|
      _ ≤ |μ| * (a + b) := mul_le_mul_of_nonneg_left hμ_le_ab (abs_nonneg μ)
      _ = |μ * (a + b)| := by rw [abs_mul, abs_of_nonneg (add_nonneg ha_nn hb_nn)]
      _ = |(⟪v, (X - Y).toEuclideanLin v⟫_ℂ).re| := by rw [hre_inner]
      _ ≤ ‖X - Y‖ := hre_le

/-! ### Part 3: Canonical Halmos Dilation and GSLW Lemma 22 QSVT Robustness -/

/-- Canonical Hermitian-involution block encoding (Halmos dilation) of a Hermitian contraction `X`:
`[[X, √(1 - X²)], [√(1 - X²), -X]]` on `Bool × n`. -/
def halmosDilation {n : Type*} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ) :
    Matrix (Bool × n) (Bool × n) ℂ :=
  let S := cfc Real.sqrt (1 - X * X)
  Matrix.of fun ⟨b₁, i⟩ ⟨b₂, j⟩ ↦
    match b₁, b₂ with
    | false, false => X i j
    | false, true => S i j
    | true, false => S i j
    | true, true => -(X i j)

private theorem halmosDilation_props {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℂ} (hX : X.IsHermitian) (hXn : ‖X‖ ≤ 1) :
    (halmosDilation X).IsHermitian ∧
      halmosDilation X * halmosDilation X = 1 ∧
      halmosDilation X ∈ Matrix.unitaryGroup (Bool × n) ℂ ∧
      blockExtract false (halmosDilation X) = X := by
  let S : Matrix n n ℂ := cfc Real.sqrt (1 - X * X)
  have h1X_psd : (1 - X * X).PosSemidef := by
    have hdiff : 1 - X * X = cfc (fun t : ℝ ↦ 1 - t ^ 2) X := by
      refine eq_of_mulVec_eigenvectorBasis_eq hX fun i ↦ ?_
      have heig : X *ᵥ (hX.eigenvectorBasis i).ofLp =
          ((hX.eigenvalues i : ℝ) : ℂ) • (hX.eigenvectorBasis i).ofLp := by
        simpa [Complex.real_smul] using hX.mulVec_eigenvectorBasis i
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul,
        heig, smul_smul, cfc_mulVec_eigenvector]
      push_cast; rw [sub_smul, one_smul, sq]
    rw [hdiff]
    refine Matrix.nonneg_iff_posSemidef.mp (cfc_nonneg fun t ht ↦ ?_)
    rw [hX.spectrum_real_eq_range_eigenvalues] at ht
    obtain ⟨i, rfl⟩ := ht
    have hle : |hX.eigenvalues i| ≤ 1 := by
      rw [hX.l2_opNorm_eq_norm_eigenvalues] at hXn
      simpa [Real.norm_eq_abs] using (pi_norm_le_iff_of_nonneg zero_le_one).mp hXn i
    have hsq : hX.eigenvalues i ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (hX.eigenvalues i)]
    linarith
  have hS_herm : S.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (cfc_nonneg fun t _ ↦ Real.sqrt_nonneg t)).isHermitian
  have hS_sq : S * S = 1 - X * X := by
    refine eq_of_mulVec_eigenvectorBasis_eq h1X_psd.isHermitian fun i ↦ ?_
    rw [← Matrix.mulVec_mulVec, cfc_mulVec_eigenvector, Matrix.mulVec_smul,
      cfc_mulVec_eigenvector, smul_smul, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (h1X_psd.eigenvalues_nonneg i)]
    simpa [Complex.real_smul] using (h1X_psd.isHermitian.mulVec_eigenvectorBasis i).symm
  have hcomm : X * S = S * X := by
    have hX1 : (1 - X * X) * X = X * (1 - X * X) := by noncomm_ring
    exact (h1X_psd.isHermitian.cfc_mul_eq_mul_cfc h1X_psd.isHermitian hX1 Real.sqrt).symm
  have hherm : (halmosDilation X).IsHermitian := by
    ext ⟨b₁, i⟩ ⟨b₂, j⟩
    cases b₁ <;> cases b₂ <;> simp only [halmosDilation, conjTranspose_apply, of_apply]
    · exact congrFun (congrFun hX.eq i) j
    · exact congrFun (congrFun hS_herm.eq i) j
    · exact congrFun (congrFun hS_herm.eq i) j
    · rw [star_neg]; exact congrArg Neg.neg (congrFun (congrFun hX.eq i) j)
  have hsq : halmosDilation X * halmosDilation X = 1 := by
    ext ⟨b₁, i⟩ ⟨b₂, j⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool, Matrix.one_apply,
      Prod.mk.injEq]
    cases b₁ <;> cases b₂
    · simp only [halmosDilation, of_apply, true_and]
      have h1 : (∑ x : n, X i x * X x j) + (∑ x : n, S i x * S x j) =
          (X * X + S * S) i j := by simp [Matrix.mul_apply]
      rw [add_comm, h1, hS_sq, add_sub_cancel, Matrix.one_apply]
    · simp only [halmosDilation, of_apply, Bool.false_eq_true, false_and, ↓reduceIte, mul_neg]
      have h1 : (∑ x : n, X i x * S x j) + (∑ x : n, -(S i x * X x j)) =
          (X * S - S * X) i j := by
        simp [Matrix.mul_apply, Finset.sum_neg_distrib, sub_eq_add_neg]
      rw [add_comm, h1, hcomm, sub_self, Matrix.zero_apply]
    · simp only [halmosDilation, of_apply, Bool.true_eq_false, false_and, ↓reduceIte, neg_mul]
      have h1 : (∑ x : n, S i x * X x j) + (∑ x : n, -(X i x * S x j)) =
          (S * X - X * S) i j := by
        simp [Matrix.mul_apply, Finset.sum_neg_distrib, sub_eq_add_neg]
      rw [add_comm, h1, hcomm, sub_self, Matrix.zero_apply]
    · simp only [halmosDilation, of_apply, true_and, neg_mul, mul_neg, neg_neg]
      have h1 : (∑ x : n, X i x * X x j) + (∑ x : n, S i x * S x j) =
          (X * X + S * S) i j := by simp [Matrix.mul_apply]
      rw [h1, hS_sq, add_sub_cancel, Matrix.one_apply]
  have hunit : halmosDilation X ∈ Matrix.unitaryGroup (Bool × n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    simpa only [star_eq_conjTranspose, hherm.eq] using hsq
  refine ⟨hherm, hsq, hunit, ?_⟩
  ext i j; simp [halmosDilation]

private theorem norm_halmosDilation_sub_le {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAn : ‖A‖ ≤ 1) (hBn : ‖B‖ ≤ 1) :
    ‖halmosDilation A - halmosDilation B‖ ≤
      ‖A - B‖ + Real.sqrt (2 * ‖A - B‖) := by
  let SA : Matrix n n ℂ := cfc Real.sqrt (1 - A * A)
  let SB : Matrix n n ℂ := cfc Real.sqrt (1 - B * B)
  have h1A_psd : (1 - A * A).PosSemidef := by
    have hdiff : 1 - A * A = cfc (fun t : ℝ ↦ 1 - t ^ 2) A := by
      refine eq_of_mulVec_eigenvectorBasis_eq hA fun i ↦ ?_
      have heig : A *ᵥ (hA.eigenvectorBasis i).ofLp =
          ((hA.eigenvalues i : ℝ) : ℂ) • (hA.eigenvectorBasis i).ofLp := by
        simpa [Complex.real_smul] using hA.mulVec_eigenvectorBasis i
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul,
        heig, smul_smul, cfc_mulVec_eigenvector]
      push_cast; rw [sub_smul, one_smul, sq]
    rw [hdiff]
    refine Matrix.nonneg_iff_posSemidef.mp (cfc_nonneg fun t ht ↦ ?_)
    rw [hA.spectrum_real_eq_range_eigenvalues] at ht
    obtain ⟨i, rfl⟩ := ht
    have hle : |hA.eigenvalues i| ≤ 1 := by
      rw [hA.l2_opNorm_eq_norm_eigenvalues] at hAn
      simpa [Real.norm_eq_abs] using (pi_norm_le_iff_of_nonneg zero_le_one).mp hAn i
    have hsq : hA.eigenvalues i ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (hA.eigenvalues i)]
    linarith
  have h1B_psd : (1 - B * B).PosSemidef := by
    have hdiff : 1 - B * B = cfc (fun t : ℝ ↦ 1 - t ^ 2) B := by
      refine eq_of_mulVec_eigenvectorBasis_eq hB fun i ↦ ?_
      have heig : B *ᵥ (hB.eigenvectorBasis i).ofLp =
          ((hB.eigenvalues i : ℝ) : ℂ) • (hB.eigenvectorBasis i).ofLp := by
        simpa [Complex.real_smul] using hB.mulVec_eigenvectorBasis i
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul,
        heig, smul_smul, cfc_mulVec_eigenvector]
      push_cast; rw [sub_smul, one_smul, sq]
    rw [hdiff]
    refine Matrix.nonneg_iff_posSemidef.mp (cfc_nonneg fun t ht ↦ ?_)
    rw [hB.spectrum_real_eq_range_eigenvalues] at ht
    obtain ⟨i, rfl⟩ := ht
    have hle : |hB.eigenvalues i| ≤ 1 := by
      rw [hB.l2_opNorm_eq_norm_eigenvalues] at hBn
      simpa [Real.norm_eq_abs] using (pi_norm_le_iff_of_nonneg zero_le_one).mp hBn i
    have hsq : hB.eigenvalues i ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (hB.eigenvalues i)]
    linarith
  -- Split `halmosDilation A - halmosDilation B = (Z ⊗ (A - B)) + (X ⊗ (SA - SB))`
  let Z : Matrix Bool Bool ℂ := Matrix.diagonal fun b ↦ if b then (-1 : ℂ) else 1
  let Xm : Matrix Bool Bool ℂ := Matrix.of fun b₁ b₂ ↦ if b₁ = b₂ then (0 : ℂ) else 1
  have hsplit : halmosDilation A - halmosDilation B =
      (Z ⊗ₖ (A - B)) + (Xm ⊗ₖ (SA - SB)) := by
    ext ⟨b₁, i⟩ ⟨b₂, j⟩
    cases b₁ <;> cases b₂ <;> simp [halmosDilation, Z, Xm, SA, SB]
    ring
  have hZ_unit : Z ∈ Matrix.unitaryGroup Bool ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext b₁ b₂; cases b₁ <;> cases b₂ <;> simp [Z, Matrix.mul_apply]
  have hX_unit : Xm ∈ Matrix.unitaryGroup Bool ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext b₁ b₂; cases b₁ <;> cases b₂ <;> simp [Xm, Matrix.mul_apply]
  have hkron_le : ∀ (U : Matrix Bool Bool ℂ) (M : Matrix n n ℂ),
      U ∈ Matrix.unitaryGroup Bool ℂ → ‖U ⊗ₖ M‖ ≤ ‖M‖ := by
    intro U M hU
    have hdecomp : U ⊗ₖ M = (U ⊗ₖ (1 : Matrix n n ℂ)) * ((1 : Matrix Bool Bool ℂ) ⊗ₖ M) := by
      rw [← Matrix.mul_kronecker_mul, mul_one, one_mul]
    rw [hdecomp]
    have hU1 : U ⊗ₖ (1 : Matrix n n ℂ) ∈ Matrix.unitaryGroup (Bool × n) ℂ :=
      kronecker_mem_unitaryGroup hU (Submonoid.one_mem _)
    have h1M : ‖(1 : Matrix Bool Bool ℂ) ⊗ₖ M‖ ≤ ‖M‖ := by
      rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun x ↦ ?_
      change ‖((1 : Matrix Bool Bool ℂ) ⊗ₖ M).toEuclideanLin x‖ ≤ ‖M‖ * ‖x‖
      have hsq : ‖((1 : Matrix Bool Bool ℂ) ⊗ₖ M).toEuclideanLin x‖ ^ 2 ≤ (‖M‖ * ‖x‖) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq,
          Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_le_sum fun b _ ↦ ?_
        let xb : EuclideanSpace ℂ n := (EuclideanSpace.equiv n ℂ).symm fun j ↦ x.ofLp (b, j)
        have hslice :
            ∑ j : n, ‖(((1 : Matrix Bool Bool ℂ) ⊗ₖ M).toEuclideanLin x).ofLp (b, j)‖ ^ 2 =
            ‖M.toEuclideanLin xb‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          congr 2
          change (((1 : Matrix Bool Bool ℂ) ⊗ₖ M) *ᵥ x.ofLp) (b, j) = (M *ᵥ xb.ofLp) j
          simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply,
            Matrix.one_apply]
          rw [Finset.sum_eq_single b]
          · refine Finset.sum_congr rfl fun k _ ↦ by simp [xb]
          · intro b' _ hb'; refine Finset.sum_eq_zero fun k _ ↦ by simp [Ne.symm hb']
          · simp
        have hxb_sq : ∑ j : n, ‖x.ofLp (b, j)‖ ^ 2 = ‖xb‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; rfl
        rw [hslice, hxb_sq, ← mul_pow]
        have hle : ‖M.toEuclideanLin xb‖ ≤ ‖M‖ * ‖xb‖ := by
          rw [Matrix.l2_opNorm_def]
          exact ContinuousLinearMap.le_opNorm
            ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) M) xb
        exact pow_le_pow_left₀ (norm_nonneg _) hle 2
      nlinarith [norm_nonneg (((1 : Matrix Bool Bool ℂ) ⊗ₖ M).toEuclideanLin x),
        mul_nonneg (norm_nonneg M) (norm_nonneg x)]
    calc
      ‖(U ⊗ₖ 1) * (1 ⊗ₖ M)‖ ≤ ‖U ⊗ₖ (1 : Matrix n n ℂ)‖ * ‖(1 : Matrix Bool Bool ℂ) ⊗ₖ M‖ :=
        Matrix.l2_opNorm_mul _ _
      _ ≤ 1 * ‖M‖ := mul_le_mul (norm_unitary_le_one hU1) h1M (norm_nonneg _) zero_le_one
      _ = ‖M‖ := one_mul _
  have hS_diff : ‖SA - SB‖ ≤ Real.sqrt (2 * ‖A - B‖) := by
    have h1 := norm_sqrt_sub_sqrt_le h1A_psd h1B_psd
    have hsq_diff : ‖(1 - A * A) - (1 - B * B)‖ ≤ 2 * ‖A - B‖ := by
      have heq : (1 - A * A) - (1 - B * B) = -(A ^ 2 - B ^ 2) := by
        simp only [sq]; abel
      rw [heq, norm_neg]
      have h2 := norm_pow_sub_pow_le A B hAn hBn zero_le_one 2
      simpa using h2
    exact h1.trans (Real.sqrt_le_sqrt hsq_diff)
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add (hkron_le Z _ hZ_unit)
    ((hkron_le Xm _ hX_unit).trans hS_diff))

/-- **Robustness of Hermitian QSVT (GSLW Lemma 22, `main.tex:517`)**: if `P ∈ ℝ[X]` has degree at
most `d`, definite parity `P(-X) = (-1)^d P`, and `|P(x)| ≤ 1` on `[-1, 1]`, then for any two
Hermitian contractions `A, B` with `‖A - B‖ ≤ Δ ≤ 1`,
`‖cfc (fun x ↦ P.eval x) A - cfc (fun x ↦ P.eval x) B‖ ≤ 4 * d * √Δ`. -/
theorem norm_cfc_poly_sub_le {n : Type*} [Fintype n] [DecidableEq n]
    {d : ℕ} (P : ℝ[X]) (hdeg : P.natDegree ≤ d)
    (hpar : P.comp (-X) = (-1 : ℝ[X]) ^ d * P)
    (hbdd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |P.eval x| ≤ 1)
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAn : ‖A‖ ≤ 1) (hBn : ‖B‖ ≤ 1) {Δ : ℝ} (hΔ : ‖A - B‖ ≤ Δ) (hΔ1 : Δ ≤ 1) :
    ‖cfc (fun x ↦ P.eval x) A - cfc (fun x ↦ P.eval x) B‖ ≤ 4 * (d : ℝ) * Real.sqrt Δ := by
  have hΔ0 : 0 ≤ Δ := (norm_nonneg _).trans hΔ
  obtain ⟨φ, hφ⟩ := qsp_real_part_exists P hdeg hpar hbdd
  obtain ⟨hWA_herm, hWA_sq, hWA_unit, hWA_blk⟩ := halmosDilation_props hA hAn
  obtain ⟨hWB_herm, hWB_sq, hWB_unit, hWB_blk⟩ := halmosDilation_props hB hBn
  -- Show `blockExtract false (qsvtUnitary false (halmosDilation X) φ)` has real part `cfc P X`
  have hreal_part : ∀ (X : Matrix n n ℂ) (hX : X.IsHermitian) (hXn : ‖X‖ ≤ 1),
      ((2 : ℂ)⁻¹) • (blockExtract false (qsvtUnitary false (halmosDilation X) φ) +
        (blockExtract false (qsvtUnitary false (halmosDilation X) φ))ᴴ) =
        cfc (fun x ↦ P.eval x) X := by
    intro X hX hXn
    obtain ⟨hW_herm, hW_sq, _, hW_blk⟩ := halmosDilation_props hX hXn
    let M := blockExtract false (qsvtUnitary false (halmosDilation X) φ)
    refine eq_of_mulVec_eigenvectorBasis_eq hX fun j ↦ ?_
    have hv1 := blockExtract_qsvtUnitary_mulVec_eigenvector false hW_herm hW_sq hW_blk hX φ j
    have hv2 : Mᴴ *ᵥ (hX.eigenvectorBasis j).ofLp =
        star (qspMatrix φ (hX.eigenvalues j) false false) • (hX.eigenvectorBasis j).ofLp := by
      have hinner_eq : ∀ k : n,
          ⟪hX.eigenvectorBasis k, Mᴴ.toEuclideanLin (hX.eigenvectorBasis j)⟫_ℂ =
          ⟪hX.eigenvectorBasis k,
            star (qspMatrix φ (hX.eigenvalues j) false false) • hX.eigenvectorBasis j⟫_ℂ := by
        intro k
        have hadj : ⟪hX.eigenvectorBasis k, Mᴴ.toEuclideanLin (hX.eigenvectorBasis j)⟫_ℂ =
            ⟪M.toEuclideanLin (hX.eigenvectorBasis k), hX.eigenvectorBasis j⟫_ℂ := by
          rw [PiLp.inner_apply, PiLp.inner_apply]
          have h1 : ∀ u w : EuclideanSpace ℂ n,
              ∑ r : n, inner ℂ (u.ofLp r) (w.ofLp r) = star u.ofLp ⬝ᵥ w.ofLp := by
            intro u w; simp [dotProduct, mul_comm]
          rw [h1, h1]
          change star (hX.eigenvectorBasis k).ofLp ⬝ᵥ (Mᴴ *ᵥ (hX.eigenvectorBasis j).ofLp) =
            star (M *ᵥ (hX.eigenvectorBasis k).ofLp) ⬝ᵥ (hX.eigenvectorBasis j).ofLp
          rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec]
        rw [hadj]
        have hMk : M.toEuclideanLin (hX.eigenvectorBasis k) =
            qspMatrix φ (hX.eigenvalues k) false false • hX.eigenvectorBasis k := by
          ext i
          exact congrFun (blockExtract_qsvtUnitary_mulVec_eigenvector false hW_herm hW_sq
            hW_blk hX φ k) i
        rw [hMk, inner_smul_left, inner_smul_right,
          orthonormal_iff_ite.mp hX.eigenvectorBasis.orthonormal k j]
        by_cases hkj : k = j <;> simp [hkj]
      have hvec : Mᴴ.toEuclideanLin (hX.eigenvectorBasis j) =
          star (qspMatrix φ (hX.eigenvalues j) false false) • hX.eigenvectorBasis j := by
        apply hX.eigenvectorBasis.repr.injective
        ext k; simp only [OrthonormalBasis.repr_apply_apply]; exact hinner_eq k
      exact congrArg WithLp.ofLp hvec
    have hev_mem : hX.eigenvalues j ∈ Set.Icc (-1 : ℝ) 1 := by
      rw [hX.l2_opNorm_eq_norm_eigenvalues] at hXn
      exact abs_le.mp (by
        simpa [Real.norm_eq_abs] using (pi_norm_le_iff_of_nonneg zero_le_one).mp hXn j)
    rw [Matrix.smul_mulVec, Matrix.add_mulVec, hv1, hv2, cfc_mulVec_eigenvector, ← add_smul,
      smul_smul]
    congr 1
    have hre := hφ (hX.eigenvalues j) hev_mem
    rwa [div_eq_inv_mul] at hre
  -- Telescope `qsvtUnitary` over the `d` applications of `halmosDilation`
  have htele : ∀ (m : ℕ) (ψ : Fin (m + 1) → ℝ),
      ‖qsvtUnitary false (halmosDilation A) ψ - qsvtUnitary false (halmosDilation B) ψ‖ ≤
        (m : ℝ) * ‖halmosDilation A - halmosDilation B‖ := by
    intro m
    induction m with
    | zero =>
      intro ψ
      rw [qsvtUnitary_zero, qsvtUnitary_zero, sub_self, norm_zero]
      simp
    | succ m ih =>
      intro ψ
      rw [qsvtUnitary_succ, qsvtUnitary_succ]
      let VA := qsvtUnitary false (halmosDilation A) (fun k ↦ ψ k.succ)
      let VB := qsvtUnitary false (halmosDilation B) (fun k ↦ ψ k.succ)
      let Ph := ancillaPhaseUnitary (n := n) false (ψ 0)
      let SA := qsvtSignalUnitary false (halmosDilation A)
      let SB := qsvtSignalUnitary false (halmosDilation B)
      have hPh_u : Ph ∈ Matrix.unitaryGroup (Bool × n) ℂ :=
        ancillaPhaseUnitary_mem_unitaryGroup false _
      have hSA_u : SA ∈ Matrix.unitaryGroup (Bool × n) ℂ :=
        qsvtSignalUnitary_mem_unitaryGroup false hWA_unit
      have hVB_u : VB ∈ Matrix.unitaryGroup (Bool × n) ℂ :=
        qsvtUnitary_mem_unitaryGroup false hWB_unit _
      have hS_diff : ‖SA - SB‖ ≤ ‖halmosDilation A - halmosDilation B‖ := by
        have hZ_u : ancillaPhaseUnitary (n := n) false (-Real.pi / 4) ∈
            Matrix.unitaryGroup (Bool × n) ℂ := ancillaPhaseUnitary_mem_unitaryGroup false _
        have hrew : SA - SB = Complex.I •
            (ancillaPhaseUnitary (n := n) false (-Real.pi / 4) *
              (halmosDilation A - halmosDilation B) *
              ancillaPhaseUnitary (n := n) false (-Real.pi / 4)) := by
          simp only [SA, SB, qsvtSignalUnitary_eq, ← smul_sub, mul_sub, sub_mul]
        rw [hrew, norm_smul, Complex.norm_I, one_mul]
        calc
          ‖ancillaPhaseUnitary (n := n) false (-Real.pi / 4) *
              (halmosDilation A - halmosDilation B) *
              ancillaPhaseUnitary (n := n) false (-Real.pi / 4)‖
              ≤ ‖ancillaPhaseUnitary (n := n) false (-Real.pi / 4) *
                  (halmosDilation A - halmosDilation B)‖ *
                ‖ancillaPhaseUnitary (n := n) false (-Real.pi / 4)‖ := Matrix.l2_opNorm_mul _ _
          _ ≤ (‖ancillaPhaseUnitary (n := n) false (-Real.pi / 4)‖ *
                ‖halmosDilation A - halmosDilation B‖) * 1 :=
            mul_le_mul (Matrix.l2_opNorm_mul _ _) (norm_unitary_le_one hZ_u)
              (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          _ ≤ (1 * ‖halmosDilation A - halmosDilation B‖) * 1 := by
            have := mul_le_mul_of_nonneg_right (norm_unitary_le_one hZ_u)
              (norm_nonneg (halmosDilation A - halmosDilation B))
            linarith
          _ = ‖halmosDilation A - halmosDilation B‖ := by ring
      have hdiff : Ph * SA * VA - Ph * SB * VB =
          Ph * (SA * (VA - VB) + (SA - SB) * VB) := by noncomm_ring
      calc
        ‖Ph * SA * VA - Ph * SB * VB‖
            = ‖Ph * (SA * (VA - VB) + (SA - SB) * VB)‖ := by rw [hdiff]
        _ ≤ ‖Ph‖ * ‖SA * (VA - VB) + (SA - SB) * VB‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ 1 * (‖SA * (VA - VB)‖ + ‖(SA - SB) * VB‖) :=
          mul_le_mul (norm_unitary_le_one hPh_u) (norm_add_le _ _) (norm_nonneg _) zero_le_one
        _ ≤ ‖SA‖ * ‖VA - VB‖ + ‖SA - SB‖ * ‖VB‖ := by
          rw [one_mul]; exact add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
        _ ≤ 1 * ((m : ℝ) * ‖halmosDilation A - halmosDilation B‖) +
            ‖halmosDilation A - halmosDilation B‖ * 1 :=
          add_le_add
            (mul_le_mul (norm_unitary_le_one hSA_u) (ih _) (norm_nonneg _) zero_le_one)
            (mul_le_mul hS_diff (norm_unitary_le_one hVB_u) (norm_nonneg _) (norm_nonneg _))
        _ = ((m + 1 : ℕ) : ℝ) * ‖halmosDilation A - halmosDilation B‖ := by push_cast; ring
  have hQ_dist : ‖blockExtract false (qsvtUnitary false (halmosDilation A) φ) -
      blockExtract false (qsvtUnitary false (halmosDilation B) φ)‖ ≤
      (d : ℝ) * ‖halmosDilation A - halmosDilation B‖ := by
    rw [← blockExtract_sub]
    exact (norm_blockExtract_le false _).trans (htele d φ)
  rw [← hreal_part A hA hAn, ← hreal_part B hB hBn]
  let MA := blockExtract false (qsvtUnitary false (halmosDilation A) φ)
  let MB := blockExtract false (qsvtUnitary false (halmosDilation B) φ)
  have hrew : ((2 : ℂ)⁻¹) • (MA + MAᴴ) - ((2 : ℂ)⁻¹) • (MB + MBᴴ) =
      ((2 : ℂ)⁻¹) • ((MA - MB) + (MA - MB)ᴴ) := by
    simp only [Matrix.conjTranspose_sub, smul_add, smul_sub]; abel
  rw [hrew, norm_smul, norm_inv]
  have h2n : ‖(2 : ℂ)‖⁻¹ = (2 : ℝ)⁻¹ := by norm_num
  rw [h2n]
  have hW_dist : ‖halmosDilation A - halmosDilation B‖ ≤ 4 * Real.sqrt Δ := by
    have h1 := norm_halmosDilation_sub_le hA hB hAn hBn
    have hΔ_sq : Δ ≤ Real.sqrt Δ := by
      have : Δ ^ 2 ≤ Δ := by nlinarith
      exact (Real.le_sqrt hΔ0 hΔ0).mpr this
    have hsqrt2 : Real.sqrt (2 * Δ) ≤ 2 * Real.sqrt Δ := by
      rw [Real.sqrt_mul zero_le_two]
      have h2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left zero_le_two]; norm_num
      exact mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg Δ)
    have h2 : Real.sqrt (2 * ‖A - B‖) ≤ Real.sqrt (2 * Δ) :=
      Real.sqrt_le_sqrt (by linarith)
    linarith
  calc
    (2 : ℝ)⁻¹ * ‖(MA - MB) + (MA - MB)ᴴ‖
        ≤ (2 : ℝ)⁻¹ * (‖MA - MB‖ + ‖(MA - MB)ᴴ‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    _ = ‖MA - MB‖ := by
      simp only [← star_eq_conjTranspose, norm_star]; ring
    _ ≤ (d : ℝ) * ‖halmosDilation A - halmosDilation B‖ := hQ_dist
    _ ≤ (d : ℝ) * (4 * Real.sqrt Δ) :=
      mul_le_mul_of_nonneg_left hW_dist (Nat.cast_nonneg d)
    _ = 4 * (d : ℝ) * Real.sqrt Δ := by ring

/-! ### Part 4: Sharp Matrix Power-Series Perturbation on `[β, 1]` -/

private theorem loewner_Icc_beta_one_data {n : Type*} [Fintype n] [DecidableEq n]
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (hA_spec : (β : ℂ) • (1 : Matrix n n ℂ) ≤ A ∧ A ≤ 1) :
    (∀ i, β ≤ hA.eigenvalues i ∧ hA.eigenvalues i ≤ 1) ∧
      A.PosSemidef ∧ ‖(1 : Matrix n n ℂ) - A‖ ≤ 1 - β := by
  have hAeig : ∀ i, β ≤ hA.eigenvalues i ∧ hA.eigenvalues i ≤ 1 :=
    (loewner_Icc_iff_eigenvalues hA (a := β) (b := 1)).mp
      ⟨hA_spec.1, by simpa only [Complex.ofReal_one, one_smul] using hA_spec.2⟩
  have hA_psd : A.PosSemidef := Matrix.nonneg_iff_posSemidef.mp
    (le_trans (Matrix.nonneg_iff_posSemidef.mpr (Matrix.PosSemidef.one.smul hβ0.le))
      (by simpa [Complex.real_smul] using hA_spec.1))
  have hU_norm : ‖(1 : Matrix n n ℂ) - A‖ ≤ 1 - β := by
    have hUeq : (1 : Matrix n n ℂ) - A = cfc (fun x : ℝ ↦ 1 - x) A := by
      refine eq_of_mulVec_eigenvectorBasis_eq hA fun i ↦ ?_
      have heig : A *ᵥ (hA.eigenvectorBasis i).ofLp =
          ((hA.eigenvalues i : ℝ) : ℂ) • (hA.eigenvectorBasis i).ofLp := by
        simpa [Complex.real_smul] using hA.mulVec_eigenvectorBasis i
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, heig, cfc_mulVec_eigenvector]
      push_cast; rw [sub_smul, one_smul]
    rw [hUeq]
    refine norm_cfc_le hA (fun x ↦ 1 - x) (by linarith) fun i ↦ ?_
    rw [abs_of_nonneg (by linarith [(hAeig i).2])]; linarith [(hAeig i).1]
  exact ⟨hAeig, hA_psd, hU_norm⟩

private theorem loewner_Icc_beta_one_pair {n : Type*} [Fintype n] [DecidableEq n]
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hA_spec : (β : ℂ) • (1 : Matrix n n ℂ) ≤ A ∧ A ≤ 1)
    (hB_spec : (β : ℂ) • (1 : Matrix n n ℂ) ≤ B ∧ B ≤ 1) :
    (∀ i, β ≤ hA.eigenvalues i ∧ hA.eigenvalues i ≤ 1) ∧
      (∀ i, β ≤ hB.eigenvalues i ∧ hB.eigenvalues i ≤ 1) ∧
      A.PosSemidef ∧ B.PosSemidef ∧
      ‖(1 : Matrix n n ℂ) - A‖ ≤ 1 - β ∧ ‖(1 : Matrix n n ℂ) - B‖ ≤ 1 - β ∧
      (0 ≤ 1 - β ∧ 1 - β < 1) ∧
      ‖((1 : Matrix n n ℂ) - A) - ((1 : Matrix n n ℂ) - B)‖ = ‖A - B‖ := by
  obtain ⟨hAeig, hA_psd, hU_norm⟩ := loewner_Icc_beta_one_data hβ0 hβ1 hA hA_spec
  obtain ⟨hBeig, hB_psd, hV_norm⟩ := loewner_Icc_beta_one_data hβ0 hβ1 hB hB_spec
  have hUV : ‖((1 : Matrix n n ℂ) - A) - ((1 : Matrix n n ℂ) - B)‖ = ‖A - B‖ := by
    rw [show ((1 : Matrix n n ℂ) - A) - ((1 : Matrix n n ℂ) - B) = -(A - B) by abel, norm_neg]
  exact ⟨hAeig, hBeig, hA_psd, hB_psd, hU_norm, hV_norm, ⟨by linarith, by linarith⟩, hUV⟩

private theorem sum_smul_one_sub_pow_eq_cfc {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (s : Finset ℕ) (w : ℕ → ℝ) :
    (∑ k ∈ s, ((w k : ℝ) : ℂ) • ((1 : Matrix n n ℂ) - A) ^ k) =
      cfc (fun x : ℝ ↦ ∑ k ∈ s, w k * (1 - x) ^ k) A := by
  refine eq_of_mulVec_eigenvectorBasis_eq hA fun i ↦ ?_
  have hUpow : ∀ k : ℕ, ((1 : Matrix n n ℂ) - A) ^ k *ᵥ (hA.eigenvectorBasis i).ofLp =
      (((1 - hA.eigenvalues i) ^ k : ℝ) : ℂ) • (hA.eigenvectorBasis i).ofLp := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul]
      have hU1 : ((1 : Matrix n n ℂ) - A) *ᵥ (hA.eigenvectorBasis i).ofLp =
          (((1 - hA.eigenvalues i : ℝ) : ℂ)) • (hA.eigenvectorBasis i).ofLp := by
        have heig : A *ᵥ (hA.eigenvectorBasis i).ofLp =
            ((hA.eigenvalues i : ℝ) : ℂ) • (hA.eigenvectorBasis i).ofLp := by
          simpa [Complex.real_smul] using hA.mulVec_eigenvectorBasis i
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, heig]
        push_cast; rw [sub_smul, one_smul]
      rw [hU1, smul_smul]; congr 1; push_cast; ring
  rw [Matrix.sum_mulVec, cfc_mulVec_eigenvector, Complex.ofReal_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.smul_mulVec, hUpow k, smul_smul, Complex.ofReal_mul]

private theorem one_sub_sum_smul_one_sub_pow_eq_cfc {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (s : Finset ℕ) (w : ℕ → ℝ) :
    (1 : Matrix n n ℂ) - (∑ k ∈ s, ((w k : ℝ) : ℂ) • ((1 : Matrix n n ℂ) - A) ^ k) =
      cfc (fun x : ℝ ↦ 1 - ∑ k ∈ s, w k * (1 - x) ^ k) A := by
  rw [sum_smul_one_sub_pow_eq_cfc hA s w]
  refine eq_of_mulVec_eigenvectorBasis_eq hA fun i ↦ ?_
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, cfc_mulVec_eigenvector, cfc_mulVec_eigenvector]
  push_cast; rw [sub_smul, one_smul]

/-- Positive fractional-power perturbation on `[β, 1]`: for `c ∈ (0, 1)`, `0 < β ≤ 1`, and
Hermitian `A, B` with `β • 1 ≤ A, B ≤ 1`, `‖A ^ c - B ^ c‖ ≤ (c / β) * ‖A - B‖`. -/
theorem norm_rpow_sub_rpow_le {n : Type*} [Fintype n] [DecidableEq n]
    {c β : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hA_spec : (β : ℂ) • (1 : Matrix n n ℂ) ≤ A ∧ A ≤ 1)
    (hB_spec : (β : ℂ) • (1 : Matrix n n ℂ) ≤ B ∧ B ≤ 1) :
    ‖A ^ c - B ^ c‖ ≤ (c / β) * ‖A - B‖ := by
  obtain ⟨hAeig, hBeig, hA_psd, hB_psd, hU_norm, hV_norm, ⟨hr0, hr1⟩, hUV⟩ :=
    loewner_Icc_beta_one_pair hβ0 hβ1 hA hB hA_spec hB_spec
  set r : ℝ := 1 - β
  set U : Matrix n n ℂ := 1 - A
  set V : Matrix n n ℂ := 1 - B
  -- For every `K ≥ 1`, `‖A^c - B^c‖ ≤ (c / β) ‖A - B‖ + 2 r^K`
  have hK_bound : ∀ K : ℕ, 1 ≤ K → ‖A ^ c - B ^ c‖ ≤ (c / β) * ‖A - B‖ + 2 * r ^ K := by
    intro K hK
    let SA : Matrix n n ℂ := 1 - ∑ k ∈ Finset.Icc 1 K, ((posBinomCoeff c k : ℝ) : ℂ) • U ^ k
    let SB : Matrix n n ℂ := 1 - ∑ k ∈ Finset.Icc 1 K, ((posBinomCoeff c k : ℝ) : ℂ) • V ^ k
    have hSA_eq : SA = cfc (fun x : ℝ ↦ 1 - ∑ k ∈ Finset.Icc 1 K,
        posBinomCoeff c k * (1 - x) ^ k) A :=
      one_sub_sum_smul_one_sub_pow_eq_cfc hA (Finset.Icc 1 K) (posBinomCoeff c)
    have hSB_eq : SB = cfc (fun x : ℝ ↦ 1 - ∑ k ∈ Finset.Icc 1 K,
        posBinomCoeff c k * (1 - x) ^ k) B :=
      one_sub_sum_smul_one_sub_pow_eq_cfc hB (Finset.Icc 1 K) (posBinomCoeff c)
    have hA_err : ‖A ^ c - SA‖ ≤ r ^ K := by
      rw [CFC.rpow_eq_cfc_real hA_psd.nonneg, hSA_eq]
      refine norm_cfc_sub_cfc_le hA _ _ (pow_nonneg hr0 K) fun i ↦ ?_
      have ht := posBinom_tail_bound hc0 hc1 hK (u := 1 - hA.eigenvalues i)
        (by linarith [(hAeig i).2]) (by linarith [(hAeig i).1])
      rw [sub_sub_cancel] at ht
      rw [abs_sub_comm, abs_of_nonneg ht.1]
      exact ht.2.trans (pow_le_pow_left₀ (by linarith [(hAeig i).2])
        (by dsimp only [r]; linarith [(hAeig i).1]) K)
    have hB_err : ‖SB - B ^ c‖ ≤ r ^ K := by
      rw [CFC.rpow_eq_cfc_real hB_psd.nonneg, hSB_eq]
      refine norm_cfc_sub_cfc_le hB _ _ (pow_nonneg hr0 K) fun i ↦ ?_
      have ht := posBinom_tail_bound hc0 hc1 hK (u := 1 - hB.eigenvalues i)
        (by linarith [(hBeig i).2]) (by linarith [(hBeig i).1])
      rw [sub_sub_cancel] at ht
      rw [abs_of_nonneg ht.1]
      exact ht.2.trans (pow_le_pow_left₀ (by linarith [(hBeig i).2])
        (by dsimp only [r]; linarith [(hBeig i).1]) K)
    have hS_diff : ‖SA - SB‖ ≤ (c / β) * ‖A - B‖ := by
      have hsub : SA - SB =
          -(∑ k ∈ Finset.Icc 1 K, ((posBinomCoeff c k : ℝ) : ℂ) • (U ^ k - V ^ k)) := by
        simp only [SA, SB, sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib,
          ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by
          simp [sub_eq_add_neg]
      rw [hsub, norm_neg]
      calc
        ‖∑ k ∈ Finset.Icc 1 K, ((posBinomCoeff c k : ℝ) : ℂ) • (U ^ k - V ^ k)‖
            ≤ ∑ k ∈ Finset.Icc 1 K, ‖((posBinomCoeff c k : ℝ) : ℂ) • (U ^ k - V ^ k)‖ :=
          norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.Icc 1 K, c * r ^ (k - 1) * ‖A - B‖ := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (posBinomCoeff_pos hc0 hc1 k).le]
          have h1 := norm_pow_sub_pow_le U V hU_norm hV_norm hr0 k
          rw [hUV] at h1
          have h2 : posBinomCoeff c k * (k : ℝ) ≤ c := by
            have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
            have hle := posBinomCoeff_le_div hc0 hc1 hk1
            calc
              posBinomCoeff c k * (k : ℝ) ≤ (c / (k : ℝ)) * (k : ℝ) :=
                mul_le_mul_of_nonneg_right hle hkpos.le
              _ = c := div_mul_cancel₀ c hkpos.ne'
          calc
            posBinomCoeff c k * ‖U ^ k - V ^ k‖
                ≤ posBinomCoeff c k * ((k : ℝ) * r ^ (k - 1) * ‖A - B‖) :=
              mul_le_mul_of_nonneg_left h1 (posBinomCoeff_pos hc0 hc1 k).le
            _ = (posBinomCoeff c k * (k : ℝ)) * (r ^ (k - 1) * ‖A - B‖) := by ring
            _ ≤ c * (r ^ (k - 1) * ‖A - B‖) :=
              mul_le_mul_of_nonneg_right h2 (mul_nonneg (pow_nonneg hr0 _) (norm_nonneg _))
            _ = c * r ^ (k - 1) * ‖A - B‖ := by ring
        _ = c * (∑ k ∈ Finset.range K, r ^ k) * ‖A - B‖ := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
          congr 2
          refine Finset.sum_nbij' (fun k ↦ k - 1) (fun k ↦ k + 1) ?_ ?_ ?_ ?_ ?_
          · intro k hk; have := Finset.mem_Icc.mp hk; exact Finset.mem_range.mpr (by omega)
          · intro k hk; exact Finset.mem_Icc.mpr ⟨Nat.succ_pos _, Finset.mem_range.mp hk⟩
          · intro k hk; have := Finset.mem_Icc.mp hk; omega
          · intro k _; omega
          · intro k _; rfl
        _ ≤ c * (1 / β) * ‖A - B‖ := by
          have hgeom : ∑ k ∈ Finset.range K, r ^ k ≤ 1 / β := by
            have h1 : (1 - r) * (∑ k ∈ Finset.range K, r ^ k) = 1 - r ^ K := by
              linarith [geom_sum_mul_neg r K]
            have h1r : 1 - r = β := by dsimp only [r]; ring
            rw [h1r] at h1
            rw [le_div_iff₀' hβ0]; linarith [pow_nonneg hr0 K]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgeom hc0.le) (norm_nonneg _)
        _ = (c / β) * ‖A - B‖ := by ring
    have htri : A ^ c - B ^ c = (A ^ c - SA) + (SA - SB) + (SB - B ^ c) := by abel
    rw [htri]
    calc
      ‖(A ^ c - SA) + (SA - SB) + (SB - B ^ c)‖
          ≤ ‖A ^ c - SA‖ + ‖SA - SB‖ + ‖SB - B ^ c‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ ≤ r ^ K + (c / β) * ‖A - B‖ + r ^ K :=
        add_le_add (add_le_add hA_err hS_diff) hB_err
      _ = (c / β) * ‖A - B‖ + 2 * r ^ K := by ring
  -- Pass to `K → ∞` (`r ^ K → 0`)
  have htend : Filter.Tendsto (fun K : ℕ ↦ (c / β) * ‖A - B‖ + 2 * r ^ K) Filter.atTop
      (nhds ((c / β) * ‖A - B‖ + 2 * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul 2 |>.const_add _
  rw [mul_zero, add_zero] at htend
  exact ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨1, fun K hK ↦ hK_bound K hK⟩)

/-- Negative fractional-power perturbation on `[β, 1]`: for `c ∈ (0, 1)`, `0 < β ≤ 1`, and
Hermitian `A, B` with `β • 1 ≤ A, B ≤ 1`,
`‖A ^ (-c) - B ^ (-c)‖ ≤ (c * β ^ (-c - 1)) * ‖A - B‖`. -/
theorem norm_neg_rpow_sub_neg_rpow_le {n : Type*} [Fintype n] [DecidableEq n]
    {c β : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hA_spec : (β : ℂ) • (1 : Matrix n n ℂ) ≤ A ∧ A ≤ 1)
    (hB_spec : (β : ℂ) • (1 : Matrix n n ℂ) ≤ B ∧ B ≤ 1) :
    ‖A ^ (-c) - B ^ (-c)‖ ≤ (c * β ^ (-c - 1)) * ‖A - B‖ := by
  obtain ⟨hAeig, hBeig, hA_psd, hB_psd, hU_norm, hV_norm, ⟨hr0, hr1⟩, hUV⟩ :=
    loewner_Icc_beta_one_pair hβ0 hβ1 hA hB hA_spec hB_spec
  set r : ℝ := 1 - β
  set U : Matrix n n ℂ := 1 - A
  set V : Matrix n n ℂ := 1 - B
  have hK_bound : ∀ K : ℕ,
      ‖A ^ (-c) - B ^ (-c)‖ ≤ (c * β ^ (-c - 1)) * ‖A - B‖ + 2 * (r ^ (K + 1) / β) := by
    intro K
    let TA : Matrix n n ℂ := ∑ k ∈ Finset.range (K + 1), ((negBinomCoeff c k : ℝ) : ℂ) • U ^ k
    let TB : Matrix n n ℂ := ∑ k ∈ Finset.range (K + 1), ((negBinomCoeff c k : ℝ) : ℂ) • V ^ k
    have hTA_eq : TA = cfc (fun x : ℝ ↦ ∑ k ∈ Finset.range (K + 1),
        negBinomCoeff c k * (1 - x) ^ k) A :=
      sum_smul_one_sub_pow_eq_cfc hA (Finset.range (K + 1)) (negBinomCoeff c)
    have hTB_eq : TB = cfc (fun x : ℝ ↦ ∑ k ∈ Finset.range (K + 1),
        negBinomCoeff c k * (1 - x) ^ k) B :=
      sum_smul_one_sub_pow_eq_cfc hB (Finset.range (K + 1)) (negBinomCoeff c)
    have hA_err : ‖A ^ (-c) - TA‖ ≤ r ^ (K + 1) / β := by
      rw [CFC.rpow_eq_cfc_real hA_psd.nonneg, hTA_eq]
      refine norm_cfc_sub_cfc_le hA _ _ (div_nonneg (pow_nonneg hr0 _) hβ0.le) fun i ↦ ?_
      have ht := negBinom_tail_bound hc0 hc1 K (u := 1 - hA.eigenvalues i)
        (by linarith [(hAeig i).2]) (by linarith [(hAeig i).1])
      rw [sub_sub_cancel] at ht
      rw [abs_of_nonneg ht.1]
      exact ht.2.trans (div_le_div₀ (pow_nonneg hr0 _)
        (pow_le_pow_left₀ (by linarith [(hAeig i).2]) (by dsimp only [r]; linarith [(hAeig i).1]) _)
        hβ0 (hAeig i).1)
    have hB_err : ‖TB - B ^ (-c)‖ ≤ r ^ (K + 1) / β := by
      rw [CFC.rpow_eq_cfc_real hB_psd.nonneg, hTB_eq]
      refine norm_cfc_sub_cfc_le hB _ _ (div_nonneg (pow_nonneg hr0 _) hβ0.le) fun i ↦ ?_
      have ht := negBinom_tail_bound hc0 hc1 K (u := 1 - hB.eigenvalues i)
        (by linarith [(hBeig i).2]) (by linarith [(hBeig i).1])
      rw [sub_sub_cancel] at ht
      rw [abs_sub_comm, abs_of_nonneg ht.1]
      exact ht.2.trans (div_le_div₀ (pow_nonneg hr0 _)
        (pow_le_pow_left₀ (by linarith [(hBeig i).2]) (by dsimp only [r]; linarith [(hBeig i).1]) _)
        hβ0 (hBeig i).1)
    have hT_diff : ‖TA - TB‖ ≤ (c * β ^ (-c - 1)) * ‖A - B‖ := by
      have hsub : TA - TB =
          ∑ k ∈ Finset.range (K + 1), ((negBinomCoeff c k : ℝ) : ℂ) • (U ^ k - V ^ k) := by
        simp only [TA, TB, ← Finset.sum_sub_distrib, smul_sub]
      rw [hsub]
      calc
        ‖∑ k ∈ Finset.range (K + 1), ((negBinomCoeff c k : ℝ) : ℂ) • (U ^ k - V ^ k)‖
            ≤ ∑ k ∈ Finset.range (K + 1), ‖((negBinomCoeff c k : ℝ) : ℂ) • (U ^ k - V ^ k)‖ :=
          norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range (K + 1),
              ((k : ℝ) * negBinomCoeff c k * r ^ (k - 1)) * ‖A - B‖ := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (negBinomCoeff_pos hc0 k).le]
          have h1 := norm_pow_sub_pow_le U V hU_norm hV_norm hr0 k
          rw [hUV] at h1
          exact (mul_le_mul_of_nonneg_left h1 (negBinomCoeff_pos hc0 k).le).trans_eq (by ring)
        _ = (∑ k ∈ Finset.range (K + 1), (k : ℝ) * negBinomCoeff c k * r ^ (k - 1)) * ‖A - B‖ := by
          rw [Finset.sum_mul]
        _ ≤ (c * β ^ (-c - 1)) * ‖A - B‖ := by
          have hd := negBinom_deriv_sum_le hc0 hc1 K hr0 hr1
          have h1r : 1 - r = β := by dsimp only [r]; ring
          rw [h1r] at hd
          exact mul_le_mul_of_nonneg_right hd (norm_nonneg _)
    have htri : A ^ (-c) - B ^ (-c) = (A ^ (-c) - TA) + (TA - TB) + (TB - B ^ (-c)) := by abel
    rw [htri]
    calc
      ‖(A ^ (-c) - TA) + (TA - TB) + (TB - B ^ (-c))‖
          ≤ ‖A ^ (-c) - TA‖ + ‖TA - TB‖ + ‖TB - B ^ (-c)‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ ≤ r ^ (K + 1) / β + (c * β ^ (-c - 1)) * ‖A - B‖ + r ^ (K + 1) / β :=
        add_le_add (add_le_add hA_err hT_diff) hB_err
      _ = (c * β ^ (-c - 1)) * ‖A - B‖ + 2 * (r ^ (K + 1) / β) := by ring
  have htend : Filter.Tendsto (fun K : ℕ ↦ (c * β ^ (-c - 1)) * ‖A - B‖ + 2 * (r ^ (K + 1) / β))
      Filter.atTop (nhds ((c * β ^ (-c - 1)) * ‖A - B‖ + 2 * (0 / β))) := by
    have hpow : Filter.Tendsto (fun K : ℕ ↦ r ^ (K + 1)) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp (Filter.tendsto_add_atTop_nat 1)
    exact ((hpow.div_const β).const_mul 2).const_add _
  simp only [zero_div, mul_zero, add_zero] at htend
  exact ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨0, fun K _ ↦ hK_bound K⟩)

/-- Inverse-logarithm perturbation on `[β, 1]`: for `0 < β ≤ 1` and Hermitian `A, B` with
`β • 1 ≤ A, B ≤ 1`,
`‖cfc (fun x ↦ Real.log (1 / x)) A - cfc (fun x ↦ Real.log (1 / x)) B‖ ≤ (1 / β) * ‖A - B‖`. -/
theorem norm_cfc_log_inv_sub_le {n : Type*} [Fintype n] [DecidableEq n]
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hA_spec : (β : ℂ) • (1 : Matrix n n ℂ) ≤ A ∧ A ≤ 1)
    (hB_spec : (β : ℂ) • (1 : Matrix n n ℂ) ≤ B ∧ B ≤ 1) :
    ‖cfc (fun x : ℝ ↦ Real.log (1 / x)) A - cfc (fun x : ℝ ↦ Real.log (1 / x)) B‖ ≤
      (1 / β) * ‖A - B‖ := by
  obtain ⟨hAeig, hBeig, _, _, hU_norm, hV_norm, ⟨hr0, hr1⟩, hUV⟩ :=
    loewner_Icc_beta_one_pair hβ0 hβ1 hA hB hA_spec hB_spec
  set r : ℝ := 1 - β
  set U : Matrix n n ℂ := 1 - A
  set V : Matrix n n ℂ := 1 - B
  have hlogβ_nn : 0 ≤ Real.log (1 / β) := Real.log_nonneg (by rw [one_le_div hβ0]; exact hβ1)
  have hK_bound : ∀ K : ℕ,
      ‖cfc (fun x : ℝ ↦ Real.log (1 / x)) A - cfc (fun x : ℝ ↦ Real.log (1 / x)) B‖ ≤
        (1 / β) * ‖A - B‖ + 2 * (r ^ K * Real.log (1 / β)) := by
    intro K
    let LA : Matrix n n ℂ := ∑ k ∈ Finset.Icc 1 K, (((k : ℝ)⁻¹ : ℝ) : ℂ) • U ^ k
    let LB : Matrix n n ℂ := ∑ k ∈ Finset.Icc 1 K, (((k : ℝ)⁻¹ : ℝ) : ℂ) • V ^ k
    have hLA_eq : LA = cfc (fun x : ℝ ↦ ∑ k ∈ Finset.Icc 1 K, (1 - x) ^ k / (k : ℝ)) A := by
      simpa only [div_eq_inv_mul] using
        sum_smul_one_sub_pow_eq_cfc hA (Finset.Icc 1 K) (fun k : ℕ ↦ (k : ℝ)⁻¹)
    have hLB_eq : LB = cfc (fun x : ℝ ↦ ∑ k ∈ Finset.Icc 1 K, (1 - x) ^ k / (k : ℝ)) B := by
      simpa only [div_eq_inv_mul] using
        sum_smul_one_sub_pow_eq_cfc hB (Finset.Icc 1 K) (fun k : ℕ ↦ (k : ℝ)⁻¹)
    have hA_err : ‖cfc (fun x : ℝ ↦ Real.log (1 / x)) A - LA‖ ≤ r ^ K * Real.log (1 / β) := by
      rw [hLA_eq]
      refine norm_cfc_sub_cfc_le hA _ _ (mul_nonneg (pow_nonneg hr0 K) hlogβ_nn) fun i ↦ ?_
      have hxi : 0 < hA.eigenvalues i := lt_of_lt_of_le hβ0 (hAeig i).1
      have ht := logTaylorRawPoly_tail (K := K) (u := 1 - hA.eigenvalues i)
        (by linarith [(hAeig i).2]) (by linarith [(hAeig i).1])
      have hlog_eq : -Real.log (1 - (1 - hA.eigenvalues i)) = Real.log (1 / hA.eigenvalues i) := by
        rw [sub_sub_cancel, one_div, Real.log_inv]
      rw [hlog_eq] at ht
      rw [abs_of_nonneg ht.1]
      exact ht.2.trans (mul_le_mul
        (pow_le_pow_left₀ (by linarith [(hAeig i).2]) (by dsimp only [r]; linarith [(hAeig i).1]) K)
        (Real.log_le_log (by positivity) (div_le_div_of_nonneg_left zero_le_one hβ0 (hAeig i).1))
        (Real.log_nonneg (by rw [one_le_div hxi]; exact (hAeig i).2)) (pow_nonneg hr0 K))
    have hB_err : ‖LB - cfc (fun x : ℝ ↦ Real.log (1 / x)) B‖ ≤ r ^ K * Real.log (1 / β) := by
      rw [hLB_eq]
      refine norm_cfc_sub_cfc_le hB _ _ (mul_nonneg (pow_nonneg hr0 K) hlogβ_nn) fun i ↦ ?_
      have hxi : 0 < hB.eigenvalues i := lt_of_lt_of_le hβ0 (hBeig i).1
      have ht := logTaylorRawPoly_tail (K := K) (u := 1 - hB.eigenvalues i)
        (by linarith [(hBeig i).2]) (by linarith [(hBeig i).1])
      have hlog_eq : -Real.log (1 - (1 - hB.eigenvalues i)) = Real.log (1 / hB.eigenvalues i) := by
        rw [sub_sub_cancel, one_div, Real.log_inv]
      rw [hlog_eq] at ht
      rw [abs_sub_comm, abs_of_nonneg ht.1]
      exact ht.2.trans (mul_le_mul
        (pow_le_pow_left₀ (by linarith [(hBeig i).2]) (by dsimp only [r]; linarith [(hBeig i).1]) K)
        (Real.log_le_log (by positivity) (div_le_div_of_nonneg_left zero_le_one hβ0 (hBeig i).1))
        (Real.log_nonneg (by rw [one_le_div hxi]; exact (hBeig i).2)) (pow_nonneg hr0 K))
    have hL_diff : ‖LA - LB‖ ≤ (1 / β) * ‖A - B‖ := by
      have hsub : LA - LB =
          ∑ k ∈ Finset.Icc 1 K, (((k : ℝ)⁻¹ : ℝ) : ℂ) • (U ^ k - V ^ k) := by
        simp only [LA, LB, ← Finset.sum_sub_distrib, smul_sub]
      rw [hsub]
      calc
        ‖∑ k ∈ Finset.Icc 1 K, (((k : ℝ)⁻¹ : ℝ) : ℂ) • (U ^ k - V ^ k)‖
            ≤ ∑ k ∈ Finset.Icc 1 K, ‖(((k : ℝ)⁻¹ : ℝ) : ℂ) • (U ^ k - V ^ k)‖ :=
          norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.Icc 1 K, r ^ (k - 1) * ‖A - B‖ := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hkpos.le)]
          have h1 := norm_pow_sub_pow_le U V hU_norm hV_norm hr0 k
          rw [hUV] at h1
          calc
            (k : ℝ)⁻¹ * ‖U ^ k - V ^ k‖
                ≤ (k : ℝ)⁻¹ * ((k : ℝ) * r ^ (k - 1) * ‖A - B‖) :=
              mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hkpos.le)
            _ = ((k : ℝ)⁻¹ * (k : ℝ)) * (r ^ (k - 1) * ‖A - B‖) := by ring
            _ = r ^ (k - 1) * ‖A - B‖ := by rw [inv_mul_cancel₀ hkpos.ne', one_mul]
        _ = (∑ k ∈ Finset.range K, r ^ k) * ‖A - B‖ := by
          rw [← Finset.sum_mul]
          congr 1
          refine Finset.sum_nbij' (fun k ↦ k - 1) (fun k ↦ k + 1) ?_ ?_ ?_ ?_ ?_
          · intro k hk; have := Finset.mem_Icc.mp hk; exact Finset.mem_range.mpr (by omega)
          · intro k hk; exact Finset.mem_Icc.mpr ⟨Nat.succ_pos _, Finset.mem_range.mp hk⟩
          · intro k hk; have := Finset.mem_Icc.mp hk; omega
          · intro k _; omega
          · intro k _; rfl
        _ ≤ (1 / β) * ‖A - B‖ := by
          have hgeom : ∑ k ∈ Finset.range K, r ^ k ≤ 1 / β := by
            have h1 : (1 - r) * (∑ k ∈ Finset.range K, r ^ k) = 1 - r ^ K := by
              linarith [geom_sum_mul_neg r K]
            have h1r : 1 - r = β := by dsimp only [r]; ring
            rw [h1r] at h1
            rw [le_div_iff₀' hβ0]; linarith [pow_nonneg hr0 K]
          exact mul_le_mul_of_nonneg_right hgeom (norm_nonneg _)
    have htri : cfc (fun x : ℝ ↦ Real.log (1 / x)) A - cfc (fun x : ℝ ↦ Real.log (1 / x)) B =
        (cfc (fun x : ℝ ↦ Real.log (1 / x)) A - LA) + (LA - LB) +
          (LB - cfc (fun x : ℝ ↦ Real.log (1 / x)) B) := by abel
    rw [htri]
    calc
      ‖(cfc (fun x : ℝ ↦ Real.log (1 / x)) A - LA) + (LA - LB) +
          (LB - cfc (fun x : ℝ ↦ Real.log (1 / x)) B)‖
          ≤ ‖cfc (fun x : ℝ ↦ Real.log (1 / x)) A - LA‖ + ‖LA - LB‖ +
              ‖LB - cfc (fun x : ℝ ↦ Real.log (1 / x)) B‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ ≤ r ^ K * Real.log (1 / β) + (1 / β) * ‖A - B‖ + r ^ K * Real.log (1 / β) :=
        add_le_add (add_le_add hA_err hL_diff) hB_err
      _ = (1 / β) * ‖A - B‖ + 2 * (r ^ K * Real.log (1 / β)) := by ring
  have htend : Filter.Tendsto (fun K : ℕ ↦ (1 / β) * ‖A - B‖ + 2 * (r ^ K * Real.log (1 / β)))
      Filter.atTop (nhds ((1 / β) * ‖A - B‖ + 2 * (0 * Real.log (1 / β)))) :=
    (((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const _).const_mul 2).const_add _
  simp only [zero_mul, mul_zero, add_zero] at htend
  exact ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨0, fun K _ ↦ hK_bound K⟩)

/-! ### Part 5: Spectral Action and Unitarity of `exp((-I * t) • H)` -/

/-- For a Hermitian matrix `H` and real time `t`, `exp((-I * t) • H)` is unitary. -/
theorem exp_neg_I_smul_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (t : ℝ) :
    NormedSpace.exp (((-Complex.I) * (t : ℂ)) • H) ∈ Matrix.unitaryGroup n ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  rw [star_eq_conjTranspose, ← Matrix.exp_conjTranspose]
  have hconj : (((-Complex.I) * (t : ℂ)) • H)ᴴ = (Complex.I * (t : ℂ)) • H := by
    rw [Matrix.conjTranspose_smul, hH.eq]
    simp
  rw [hconj]
  have hcomm : Commute ((Complex.I * (t : ℂ)) • H) (((-Complex.I) * (t : ℂ)) • H) := by
    rw [Commute, SemiconjBy]; simp [mul_comm]
  rw [← Matrix.exp_add_of_commute _ _ hcomm]
  have hzero : (Complex.I * (t : ℂ)) • H + ((-Complex.I) * (t : ℂ)) • H = 0 := by
    rw [← add_smul]; simp
  rw [hzero, NormedSpace.exp_zero]

/-- Spectral action of `exp((-I * t) • H)` on an eigenvector of a Hermitian matrix `H`. -/
theorem exp_neg_I_smul_mulVec_eigenvector {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (t : ℝ) (j : n) :
    NormedSpace.exp (((-Complex.I) * (t : ℂ)) • H) *ᵥ (hH.eigenvectorBasis j).ofLp =
      Complex.exp (-Complex.I * (t : ℂ) * (hH.eigenvalues j : ℂ)) •
        (hH.eigenvectorBasis j).ofLp := by
  let V : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ)
  have hV_mul : V * Vᴴ = 1 := by
    simpa only [V, star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
  have hV_mul' : Vᴴ * V = 1 := by
    simpa only [V, star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  let uV : (Matrix n n ℂ)ˣ := ⟨V, Vᴴ, hV_mul, hV_mul'⟩
  have hdiag : ((-Complex.I) * (t : ℂ)) • H =
      (uV : Matrix n n ℂ) *
        Matrix.diagonal (fun k : n ↦ (-Complex.I) * (t : ℂ) * (hH.eigenvalues k : ℂ)) *
        ((uV⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) := by
    have hspec := hH.spectral_theorem
    have huV : (uV : Matrix n n ℂ) = V := rfl
    have huVi : ((uV⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) = Vᴴ := rfl
    rw [huV, huVi]
    have hsmul_diag :
        Matrix.diagonal (fun k : n ↦ (-Complex.I) * (t : ℂ) * (hH.eigenvalues k : ℂ)) =
          ((-Complex.I) * (t : ℂ)) • Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
      ext a b; by_cases hab : a = b <;> simp [hab]
    rw [hsmul_diag, Matrix.mul_smul, Matrix.smul_mul]
    exact congrArg (((-Complex.I) * (t : ℂ)) • ·)
      (by simpa [V, star_eq_conjTranspose, Unitary.conjStarAlgAut_apply] using hspec)
  have hexp_eq : NormedSpace.exp (((-Complex.I) * (t : ℂ)) • H) =
      V * Matrix.diagonal
        (fun k : n ↦ Complex.exp (-Complex.I * (t : ℂ) * (hH.eigenvalues k : ℂ))) * Vᴴ := by
    rw [hdiag, Matrix.exp_units_conj, Matrix.exp_diagonal]
    have huV : (uV : Matrix n n ℂ) = V := rfl
    have huVi : ((uV⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) = Vᴴ := rfl
    rw [huV, huVi, Pi.exp_def]
    congr 2
    ext k
    rw [Complex.exp_eq_exp_ℂ]
  rw [hexp_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hVh_v : Vᴴ *ᵥ (hH.eigenvectorBasis j).ofLp = Pi.single j (1 : ℂ) := by
    ext k
    have hcol : ∀ r : n, V r k = (hH.eigenvectorBasis k).ofLp r := by
      intro r; simp [V, Matrix.IsHermitian.eigenvectorUnitary_apply]
    have hinner : (Vᴴ *ᵥ (hH.eigenvectorBasis j).ofLp) k =
        ⟪hH.eigenvectorBasis k, hH.eigenvectorBasis j⟫_ℂ := by
      simp only [Matrix.mulVec, dotProduct, conjTranspose_apply, hcol, PiLp.inner_apply,
        RCLike.inner_apply]
      refine Finset.sum_congr rfl fun r _ ↦ by simp [mul_comm]
    rw [hinner, orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal k j]
    by_cases hkj : k = j <;> simp [hkj]
  rw [hVh_v]
  have hdiag_v : Matrix.diagonal (fun k : n ↦
      Complex.exp (-Complex.I * (t : ℂ) * (hH.eigenvalues k : ℂ))) *ᵥ Pi.single j (1 : ℂ) =
      Complex.exp (-Complex.I * (t : ℂ) * (hH.eigenvalues j : ℂ)) • Pi.single j (1 : ℂ) := by
    ext k; by_cases hkj : k = j <;> simp [hkj, Matrix.mulVec_diagonal]
  rw [hdiag_v, Matrix.mulVec_smul]
  congr 1
  ext r
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp [V, Matrix.IsHermitian.eigenvectorUnitary_apply]

end Papers.arxiv_2502_07571
