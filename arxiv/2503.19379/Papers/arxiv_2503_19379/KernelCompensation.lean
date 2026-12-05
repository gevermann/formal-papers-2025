module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenhao Jin, Yinhua Xia, Yan Xu, "Kernel
   compensation method for Maxwell eigenproblem with mimetic finite difference discretization",
   arXiv:2503.19379, https://arxiv.org/abs/2503.19379v1, DOI: https://doi.org/10.1002/num.23171.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import PaperLib.Analysis.Matrix.Interlacing

import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Kernel Compensation Method: Operator Decomposition and Spectral Basis

This module formalizes the abstract linear-algebraic decomposition and spectral basis of the
kernel compensation method (Section 3.1 and algebraic spectral decomposition of Section 3.2 of
Jin–Xia–Xu, `arXiv:2503.19379v1`) over finite complex Euclidean spaces under standard Lean axioms.

## Main results

- **Section 3.1**: `kcmOperator`, `harmonicSubspace`, `ker_mul_posDef_conjTranspose`,
  `ker_conjTranspose_mul_self`, `range_mul_posDef_conjTranspose_eq_ker_orthogonal`,
  `range_conjTranspose_mul_self_eq_ker_orthogonal`, `isOrtho_range_A_range_B_conjTranspose`,
  `orthoDecomp_sup_eq_top`, and `ker_kcmOperator_eq_harmonic`.
- **Section 3.2 (algebraic)**: `posEigenvalue`, `posSemidef_spectral_block`,
  `kcm_sorted_eigenbasis`, `kcmOperator_eigenvalues_multiset`, and
  `kcmOperator_eigenvaluesInc_zero_segment`.
-/

public section

namespace Papers.arxiv_2503_19379

open scoped ComplexOrder InnerProductSpace Matrix

noncomputable section

section Section31

/-- The kernel compensation operator `A * M₀ * Aᴴ + γ • (Bᴴ * B)` over `ℂ`. -/
def kcmOperator {n p : Type*} [Fintype n] [Fintype p]
    (A : Matrix n n ℂ) (B : Matrix p n ℂ) (M₀ : Matrix n n ℂ) (γ : ℝ) : Matrix n n ℂ :=
  A * M₀ * Aᴴ + (γ : ℂ) • (Bᴴ * B)

theorem kcmOperator_def {n p : Type*} [Fintype n] [Fintype p]
    (A : Matrix n n ℂ) (B : Matrix p n ℂ) (M₀ : Matrix n n ℂ) (γ : ℝ) :
    kcmOperator A B M₀ γ = A * M₀ * Aᴴ + (γ : ℂ) • (Bᴴ * B) := by rfl

@[simp, grind =]
theorem kcmOperator_apply {n p : Type*} [Fintype n] [Fintype p]
    (A : Matrix n n ℂ) (B : Matrix p n ℂ) (M₀ : Matrix n n ℂ) (γ : ℝ) (i j : n) :
    kcmOperator A B M₀ γ i j = (A * M₀ * Aᴴ) i j + (γ : ℂ) * (Bᴴ * B) i j := by rfl

@[simp, grind =]
theorem kcmOperator_mulVec {n p : Type*} [Fintype n] [Fintype p]
    (A : Matrix n n ℂ) (B : Matrix p n ℂ) (M₀ : Matrix n n ℂ) (γ : ℝ) (x : n → ℂ) :
    (kcmOperator A B M₀ γ) *ᵥ x = (A * M₀ * Aᴴ) *ᵥ x + (γ : ℂ) • ((Bᴴ * B) *ᵥ x) := by
  simp only [kcmOperator_def, Matrix.add_mulVec, Matrix.smul_mulVec]

theorem kcmOperator_toEuclideanLin {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (A : Matrix n n ℂ) (B : Matrix p n ℂ) (M₀ : Matrix n n ℂ) (γ : ℝ) :
    (kcmOperator A B M₀ γ).toEuclideanLin =
      (A * M₀ * Aᴴ).toEuclideanLin + (γ : ℂ) • (Bᴴ * B).toEuclideanLin := by
  simp only [kcmOperator_def, map_add, map_smul]

/-- The discrete harmonic subspace `H = ker Aᴴ ∩ ker B`. -/
def harmonicSubspace {n p : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (B : Matrix p n ℂ) : Submodule ℂ (EuclideanSpace ℂ n) :=
  LinearMap.ker Aᴴ.toEuclideanLin ⊓ LinearMap.ker B.toEuclideanLin

theorem harmonicSubspace_def {n p : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (B : Matrix p n ℂ) :
    harmonicSubspace A B =
      LinearMap.ker Aᴴ.toEuclideanLin ⊓ LinearMap.ker B.toEuclideanLin := by rfl

@[simp, grind =]
theorem mem_harmonicSubspace_iff {n p : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (B : Matrix p n ℂ) (x : EuclideanSpace ℂ n) :
    x ∈ harmonicSubspace A B ↔ Aᴴ.toEuclideanLin x = 0 ∧ B.toEuclideanLin x = 0 := by
  simp only [harmonicSubspace_def, Submodule.mem_inf, LinearMap.mem_ker]

private lemma toEuclideanLin_mul_eq_comp {a b c : Type*}
    [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]
    (X : Matrix a b ℂ) (Y : Matrix b c ℂ) :
    (X * Y).toEuclideanLin = X.toEuclideanLin ∘ₗ Y.toEuclideanLin := by
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]

/-- For Hermitian `M₀`, the matrix `A * M₀ * Aᴴ` is Hermitian. -/
theorem isHermitian_mul_mul_conjTranspose {n : Type*} [Fintype n]
    (A : Matrix n n ℂ) {M₀ : Matrix n n ℂ} (hM₀ : M₀.IsHermitian) :
    (A * M₀ * Aᴴ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hM₀.eq, Matrix.mul_assoc]

/-- The matrix `kcmOperator A B M₀ γ` is Hermitian whenever `M₀` is Hermitian. -/
theorem isHermitian_kcmOperator {n p : Type*} [Fintype n] [Fintype p]
    (A : Matrix n n ℂ) (B : Matrix p n ℂ) {M₀ : Matrix n n ℂ} (hM₀ : M₀.IsHermitian)
    (γ : ℝ) : (kcmOperator A B M₀ γ).IsHermitian := by
  rw [kcmOperator_def]
  have hB : ((γ : ℂ) • (Bᴴ * B)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, (Matrix.isHermitian_conjTranspose_mul_self B).eq]
  exact (isHermitian_mul_mul_conjTranspose A hM₀).add hB

/-- The matrix `kcmOperator A B M₀ γ` is positive semidefinite for `M₀.PosDef` and `0 ≤ γ`. -/
theorem posSemidef_kcmOperator {n p : Type*} [Fintype n] [Fintype p]
    (A : Matrix n n ℂ) (B : Matrix p n ℂ) {M₀ : Matrix n n ℂ} (hM₀ : M₀.PosDef)
    {γ : ℝ} (hγ : 0 ≤ γ) : (kcmOperator A B M₀ γ).PosSemidef := by
  rw [kcmOperator_def]
  exact (hM₀.posSemidef.mul_mul_conjTranspose_same A).add
    ((Matrix.posSemidef_conjTranspose_mul_self B).smul (by simpa using hγ))

/-- Operator kernel identity: for positive definite `M₀`, `ker (A * M₀ * Aᴴ) = ker Aᴴ`. -/
theorem ker_mul_posDef_conjTranspose {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) {M₀ : Matrix n n ℂ} (hM₀ : M₀.PosDef) :
    LinearMap.ker (A * M₀ * Aᴴ).toEuclideanLin = LinearMap.ker Aᴴ.toEuclideanLin := by
  apply le_antisymm
  · intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    have hinner : ⟪x, (A * M₀ * Aᴴ).toEuclideanLin x⟫_ℂ = 0 := by rw [hx, inner_zero_right]
    have hrew : ⟪x, (A * M₀ * Aᴴ).toEuclideanLin x⟫_ℂ =
        ⟪Aᴴ.toEuclideanLin x, M₀.toEuclideanLin (Aᴴ.toEuclideanLin x)⟫_ℂ := by
      simpa only [Matrix.conjTranspose_conjTranspose] using
        (Matrix.inner_toEuclideanLin_toEuclideanLin Aᴴ M₀ x).symm
    rw [hrew, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hinner
    have hquad : star (Aᴴ *ᵥ x.ofLp) ⬝ᵥ (M₀ *ᵥ (Aᴴ *ᵥ x.ofLp)) = 0 := by
      simpa only [Matrix.toLpLin_apply, WithLp.ofLp_toLp] using hinner
    by_contra hne
    have hne' : Aᴴ *ᵥ x.ofLp ≠ 0 := fun h ↦ hne (WithLp.ofLp_injective 2 (by simpa using h))
    exact (hM₀.dotProduct_mulVec_pos hne').ne' hquad
  · intro x hx; rw [LinearMap.mem_ker] at hx ⊢
    rw [toEuclideanLin_mul_eq_comp, toEuclideanLin_mul_eq_comp, LinearMap.comp_apply,
      LinearMap.comp_apply, hx, map_zero, map_zero]

/-- Vector kernel equivalence: for positive definite `M₀`,
`(A * M₀ * Aᴴ) *ᵥ u = 0 ↔ Aᴴ *ᵥ u = 0`. -/
theorem mul_posDef_conjTranspose_mulVec_eq_zero_iff {n : Type*} [Fintype n]
    (A : Matrix n n ℂ) {M₀ : Matrix n n ℂ} (hM₀ : M₀.PosDef) (u : n → ℂ) :
    (A * M₀ * Aᴴ) *ᵥ u = 0 ↔ Aᴴ *ᵥ u = 0 := by
  classical
  have h := SetLike.ext_iff.mp (ker_mul_posDef_conjTranspose A hM₀) (WithLp.toLp 2 u)
  simp only [LinearMap.mem_ker, Matrix.toLpLin_apply] at h
  simpa only [WithLp.toLp_eq_zero] using h

/-- Operator kernel identity: `ker (Bᴴ * B) = ker B`. -/
theorem ker_conjTranspose_mul_self {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (B : Matrix p n ℂ) :
    LinearMap.ker (Bᴴ * B).toEuclideanLin = LinearMap.ker B.toEuclideanLin := by
  classical
  rw [toEuclideanLin_mul_eq_comp, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.ker_adjoint_comp_self]

/-- Vector kernel equivalence: `(Bᴴ * B) *ᵥ u = 0 ↔ B *ᵥ u = 0`. -/
theorem conjTranspose_mul_self_mulVec_eq_zero_iff {n p : Type*} [Fintype n] [Fintype p]
    (B : Matrix p n ℂ) (u : n → ℂ) :
    (Bᴴ * B) *ᵥ u = 0 ↔ B *ᵥ u = 0 := by
  classical
  have h := SetLike.ext_iff.mp (ker_conjTranspose_mul_self B) (WithLp.toLp 2 u)
  simp only [LinearMap.mem_ker, Matrix.toLpLin_apply] at h
  simpa only [WithLp.toLp_eq_zero] using h

/-- Image-kernel relation for `A * M₀ * Aᴴ`: `im (A * M₀ * Aᴴ) = im A = (ker Aᴴ)ᗮ`. -/
theorem range_mul_posDef_conjTranspose_eq_ker_orthogonal {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) {M₀ : Matrix n n ℂ} (hM₀ : M₀.PosDef) :
    LinearMap.range (A * M₀ * Aᴴ).toEuclideanLin = LinearMap.range A.toEuclideanLin ∧
      LinearMap.range A.toEuclideanLin = (LinearMap.ker Aᴴ.toEuclideanLin)ᗮ := by
  have hAadj : Aᴴ.toEuclideanLin.adjoint = A.toEuclideanLin := by
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_adjoint]
  have hker_orth : (LinearMap.ker Aᴴ.toEuclideanLin)ᗮ = LinearMap.range A.toEuclideanLin := by
    rw [LinearMap.orthogonal_ker, hAadj]
  have hTadj : (A * M₀ * Aᴴ).toEuclideanLin.adjoint = (A * M₀ * Aᴴ).toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      (isHermitian_mul_mul_conjTranspose A hM₀.isHermitian).eq]
  have hrange : LinearMap.range (A * M₀ * Aᴴ).toEuclideanLin =
      (LinearMap.ker (A * M₀ * Aᴴ).toEuclideanLin)ᗮ := by
    rw [LinearMap.orthogonal_ker, hTadj]
  rw [ker_mul_posDef_conjTranspose A hM₀, hker_orth] at hrange
  exact ⟨hrange, hker_orth.symm⟩

/-- Image-kernel relation for `Bᴴ * B`: `im (Bᴴ * B) = im Bᴴ = (ker B)ᗮ`. -/
theorem range_conjTranspose_mul_self_eq_ker_orthogonal {n p : Type*} [Fintype n]
    [DecidableEq n] [Fintype p] [DecidableEq p] (B : Matrix p n ℂ) :
    LinearMap.range (Bᴴ * B).toEuclideanLin = LinearMap.range Bᴴ.toEuclideanLin ∧
      LinearMap.range Bᴴ.toEuclideanLin = (LinearMap.ker B.toEuclideanLin)ᗮ :=
  ⟨by rw [toEuclideanLin_mul_eq_comp, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      LinearMap.range_adjoint_comp_self],
   by rw [LinearMap.orthogonal_ker, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]⟩

/-- Under `B * A = 0`, `im A` and `im Bᴴ` are mutually orthogonal. -/
theorem isOrtho_range_A_range_B_conjTranspose {n p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] {A : Matrix n n ℂ} {B : Matrix p n ℂ} (hBA : B * A = 0) :
    LinearMap.range A.toEuclideanLin ⟂ LinearMap.range Bᴴ.toEuclideanLin := by
  rw [Submodule.isOrtho_iff_inner_eq]; rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
    ← LinearMap.comp_apply, ← toEuclideanLin_mul_eq_comp, hBA, map_zero, LinearMap.zero_apply,
    inner_zero_left]

/-- `im A` is orthogonal to `harmonicSubspace A B`. -/
theorem isOrtho_range_A_harmonicSubspace {n p : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (B : Matrix p n ℂ) :
    LinearMap.range A.toEuclideanLin ⟂ harmonicSubspace A B := by
  rw [Submodule.isOrtho_iff_inner_eq]; rintro _ ⟨u, rfl⟩ h hh
  rw [mem_harmonicSubspace_iff] at hh
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    hh.1, inner_zero_right]

/-- `im Bᴴ` is orthogonal to `harmonicSubspace A B`. -/
theorem isOrtho_range_B_conjTranspose_harmonicSubspace {n p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] (A : Matrix n n ℂ) (B : Matrix p n ℂ) :
    LinearMap.range Bᴴ.toEuclideanLin ⟂ harmonicSubspace A B := by
  rw [Submodule.isOrtho_iff_inner_eq]; rintro _ ⟨v, rfl⟩ h hh
  rw [mem_harmonicSubspace_iff] at hh
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left, hh.2,
    inner_zero_right]

/-- The orthogonal complement of `im A ⊔ im Bᴴ` is `harmonicSubspace A B`. -/
theorem orthogonal_sup_range_eq_harmonicSubspace {n p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] (A : Matrix n n ℂ) (B : Matrix p n ℂ) :
    (LinearMap.range A.toEuclideanLin ⊔ LinearMap.range Bᴴ.toEuclideanLin)ᗮ =
      harmonicSubspace A B := by
  ext x; rw [Submodule.mem_orthogonal]; simp only [mem_harmonicSubspace_iff]
  constructor
  · intro hx; refine ⟨?_, ?_⟩
    · apply ext_inner_left ℂ; intro u
      rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
        inner_zero_right]
      exact hx _ (Submodule.mem_sup_left ⟨u, rfl⟩)
    · apply ext_inner_left ℂ; intro v
      rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        inner_zero_right]
      exact hx _ (Submodule.mem_sup_right ⟨v, rfl⟩)
  · rintro ⟨hAx, hBx⟩ z hz
    obtain ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hz
    rw [inner_add_left,
      show ⟪A.toEuclideanLin u, x⟫_ℂ = 0 by
        rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
          hAx, inner_zero_right],
      show ⟪Bᴴ.toEuclideanLin v, x⟫_ℂ = 0 by
        rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left,
          hBx, inner_zero_right], add_zero]

/-- Orthogonal decomposition: `(im A ⊔ im Bᴴ) ⊔ harmonicSubspace A B = ⊤`. -/
theorem orthoDecomp_sup_eq_top {n p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] (A : Matrix n n ℂ) (B : Matrix p n ℂ) :
    (LinearMap.range A.toEuclideanLin ⊔ LinearMap.range Bᴴ.toEuclideanLin) ⊔
      harmonicSubspace A B = ⊤ := by
  rw [← orthogonal_sup_range_eq_harmonicSubspace A B]
  exact Submodule.sup_orthogonal_of_hasOrthogonalProjection

/-- For `γ > 0` and `M₀.PosDef`, `ker (kcmOperator A B M₀ γ) = harmonicSubspace A B`. -/
theorem ker_kcmOperator_eq_harmonic {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (A : Matrix n n ℂ) (B : Matrix p n ℂ) {M₀ : Matrix n n ℂ} (hM₀ : M₀.PosDef)
    {γ : ℝ} (hγ : 0 < γ) :
    LinearMap.ker (kcmOperator A B M₀ γ).toEuclideanLin = harmonicSubspace A B := by
  classical
  ext x; rw [LinearMap.mem_ker, mem_harmonicSubspace_iff]
  constructor
  · intro hx
    have hinner : RCLike.re ⟪x, (kcmOperator A B M₀ γ).toEuclideanLin x⟫_ℂ = 0 := by
      rw [hx, inner_zero_right, map_zero]
    rw [kcmOperator_toEuclideanLin, LinearMap.add_apply, LinearMap.smul_apply,
      inner_add_right, inner_smul_right, map_add] at hinner
    have hBterm : RCLike.re ((γ : ℂ) * ⟪x, (Bᴴ * B).toEuclideanLin x⟫_ℂ) =
        γ * ‖B.toEuclideanLin x‖ ^ 2 := by
      rw [toEuclideanLin_mul_eq_comp, LinearMap.comp_apply,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
        inner_self_eq_norm_sq_to_K]
      simp only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]; norm_cast
    rw [hBterm] at hinner
    have hA_nonneg : 0 ≤ RCLike.re ⟪x, (A * M₀ * Aᴴ).toEuclideanLin x⟫_ℂ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      simpa only [Matrix.toLpLin_apply, WithLp.ofLp_toLp] using
        (hM₀.posSemidef.mul_mul_conjTranspose_same A).re_dotProduct_nonneg x.ofLp
    have hB_nonneg : 0 ≤ γ * ‖B.toEuclideanLin x‖ ^ 2 := by positivity
    have hA_zero : RCLike.re ⟪x, (A * M₀ * Aᴴ).toEuclideanLin x⟫_ℂ = 0 := by linarith
    have hB_zero : γ * ‖B.toEuclideanLin x‖ ^ 2 = 0 := by linarith
    refine ⟨?_, norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hB_zero).resolve_left hγ.ne'))⟩
    have hrew : ⟪x, (A * M₀ * Aᴴ).toEuclideanLin x⟫_ℂ =
        ⟪Aᴴ.toEuclideanLin x, M₀.toEuclideanLin (Aᴴ.toEuclideanLin x)⟫_ℂ := by
      simpa only [Matrix.conjTranspose_conjTranspose] using
        (Matrix.inner_toEuclideanLin_toEuclideanLin Aᴴ M₀ x).symm
    rw [hrew, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hA_zero
    by_contra hne
    have hne' : Aᴴ *ᵥ x.ofLp ≠ 0 := fun h ↦ hne (WithLp.ofLp_injective 2 (by simpa using h))
    have hre : RCLike.re (star (Aᴴ *ᵥ x.ofLp) ⬝ᵥ M₀ *ᵥ (Aᴴ *ᵥ x.ofLp)) = 0 := by
      simpa only [Matrix.toLpLin_apply, WithLp.ofLp_toLp] using hA_zero
    exact (hM₀.re_dotProduct_pos hne').ne' hre
  · rintro ⟨hAx, hBx⟩
    rw [kcmOperator_toEuclideanLin, LinearMap.add_apply, LinearMap.smul_apply,
      toEuclideanLin_mul_eq_comp, toEuclideanLin_mul_eq_comp, LinearMap.comp_apply,
      LinearMap.comp_apply, hAx, map_zero, map_zero, toEuclideanLin_mul_eq_comp,
      LinearMap.comp_apply, hBx, map_zero, smul_zero, add_zero]

end Section31

section Section32Algebraic

/-- 1-based positive ascending eigenvalues of a Hermitian matrix `P`:
returns `0` for `k = 0` or `k > P.rank`, and the `k`-th smallest positive eigenvalue
for `1 ≤ k ≤ P.rank`. -/
def posEigenvalue {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix n n ℂ) (hP : P.IsHermitian) (k : ℕ) : ℝ :=
  if hk : k = 0 then 0
  else if hkr : k ≤ P.rank then
    hP.eigenvaluesInc ⟨Fintype.card n - P.rank + (k - 1), by
      have := P.rank_le_card_width; omega⟩
  else 0

theorem posEigenvalue_def {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix n n ℂ) (hP : P.IsHermitian) (k : ℕ) :
    posEigenvalue P hP k =
      if hk : k = 0 then 0
      else if hkr : k ≤ P.rank then
        hP.eigenvaluesInc ⟨Fintype.card n - P.rank + (k - 1), by
          have := P.rank_le_card_width; omega⟩
      else 0 := by rfl

@[simp, grind =]
theorem posEigenvalue_zero {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix n n ℂ) (hP : P.IsHermitian) : posEigenvalue P hP 0 = 0 := by
  simp only [posEigenvalue_def, ↓reduceDIte]

theorem posEigenvalue_of_pos_le {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℂ} (hP : P.IsHermitian) {k : ℕ} (hk : 1 ≤ k) (hkr : k ≤ P.rank) :
    posEigenvalue P hP k =
      hP.eigenvaluesInc ⟨Fintype.card n - P.rank + (k - 1), by
        have := P.rank_le_card_width; omega⟩ := by
  have hk0 : k ≠ 0 := by omega
  simp only [posEigenvalue_def, hk0, hkr, ↓reduceDIte]

@[simp, grind =]
theorem posEigenvalue_of_rank_lt {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℂ} (hP : P.IsHermitian) {k : ℕ} (hk : P.rank < k) :
    posEigenvalue P hP k = 0 := by
  have hk0 : k ≠ 0 := by omega
  have hnot : ¬k ≤ P.rank := by omega
  simp only [posEigenvalue_def, hk0, hnot, ↓reduceDIte]

private lemma multiset_map_eigenvalues_eq_eigenvaluesInc {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℂ} (hP : P.IsHermitian) :
    Finset.univ.val.map hP.eigenvalues = Finset.univ.val.map hP.eigenvaluesInc := by
  let e := Fin.revPerm.trans (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)))
  have h1 := congrArg (fun s : Finset n ↦ s.val.map hP.eigenvalues) (Finset.map_univ_equiv e)
  rw [Finset.map_val, Multiset.map_map] at h1
  have hfn : hP.eigenvalues ∘ e = hP.eigenvaluesInc := funext fun i ↦ by
    simp only [Function.comp_apply, e, Equiv.trans_apply, Fin.revPerm_apply,
      hP.eigenvalues_apply_equivOfCardEq, hP.eigenvaluesInc_def]
  simpa only [Equiv.coe_toEmbedding, hfn] using h1.symm

private lemma matrix_eigenvaluesInc_eq_of_monotone_eigenbasis
    {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℂ} (hP : P.IsHermitian)
    (w : OrthonormalBasis (Fin (Fintype.card n)) ℂ (EuclideanSpace ℂ n))
    {μ : Fin (Fintype.card n) → ℝ} (hμ : Monotone μ)
    (hw : ∀ i, P.toEuclideanLin (w i) = (μ i : ℂ) • w i) :
    hP.eigenvaluesInc = μ := by
  have hS := Matrix.isSymmetric_toEuclideanLin_iff.mpr hP
  have heig : hP.eigenvalues₀ = fun i ↦ μ i.rev :=
    hS.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace
      (w.reindex Fin.revPerm) (fun _ _ h ↦ hμ (Fin.rev_le_rev.mpr h)) fun i ↦ by
        simp only [OrthonormalBasis.reindex_apply, Fin.revPerm_symm, Fin.revPerm_apply]
        exact hw i.rev
  ext i; rw [Matrix.IsHermitian.eigenvaluesInc_def, heig]; exact congrArg μ (Fin.rev_rev i)

/-- Orthonormal positive-eigenvalue eigenbasis block for a positive semidefinite matrix `P`,
spanning `im P` with eigenvalues `posEigenvalue P _ (i + 1)` matching the positive filter of
`eigenvalues`. -/
theorem posSemidef_spectral_block
    {n : Type*} [Fintype n] [DecidableEq n] {P : Matrix n n ℂ} (hP_psd : P.PosSemidef) :
    ∃ (b : Fin P.rank → EuclideanSpace ℂ n) (μ : Fin P.rank → ℝ),
      Orthonormal ℂ b ∧ (∀ i, b i ∈ LinearMap.range P.toEuclideanLin) ∧
      LinearMap.range P.toEuclideanLin ≤ Submodule.span ℂ (Set.range b) ∧
      Monotone μ ∧ (∀ i, 0 < μ i) ∧ (∀ i, P.toEuclideanLin (b i) = (μ i : ℂ) • b i) ∧
      (∀ i, μ i = posEigenvalue P hP_psd.isHermitian (i.1 + 1)) ∧
      ((Finset.univ.val.map hP_psd.isHermitian.eigenvalues).filter (0 < ·) =
        Finset.univ.val.map μ) := by
  classical
  have hP := hP_psd.isHermitian
  have hr_le : P.rank ≤ Fintype.card n := P.rank_le_card_width
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  let idx : Fin P.rank ↪ Fin (Fintype.card n) :=
    ⟨fun i ↦ ⟨Fintype.card n - P.rank + i.1, by have := i.2; omega⟩,
     fun i j h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  let b : Fin P.rank → EuclideanSpace ℂ n := fun i ↦ hP.eigenvectorBasis (e (idx i).rev)
  let μ : Fin P.rank → ℝ := fun i ↦ hP.eigenvaluesInc (idx i)
  have hb_on : Orthonormal ℂ b := by
    rw [orthonormal_iff_ite]; intro i j
    rw [hP.eigenvectorBasis.inner_eq_ite]
    simp only [Fin.rev_inj, EmbeddingLike.apply_eq_iff_eq]
  have hμ_mono : Monotone μ := fun i j hij ↦
    hP.eigenvaluesInc_mono (Fin.le_def.mpr (Nat.add_le_add_left hij _))
  have hb_eig : ∀ i, P.toEuclideanLin (b i) = (μ i : ℂ) • b i := fun i ↦ by
    dsimp only [b, μ]
    rw [hP.toEuclideanLin_eigenvectorBasis, hP.eigenvalues_apply_equivOfCardEq,
      ← hP.eigenvaluesInc_rev_eq_eigenvalues₀, Fin.rev_rev]; rfl
  have hμ_pos : ∀ i, 0 < μ i := fun i ↦ by
    refine lt_of_le_of_ne (hP_psd.eigenvaluesInc_nonneg (idx i)) fun h0 ↦ ?_
    have hrev0 : hP.eigenvalues₀ (idx i).rev = 0 := by
      rw [← hP.eigenvaluesInc_def]; exact h0.symm
    have hsub : (Finset.univ.filter (fun k : Fin (Fintype.card n) ↦ hP.eigenvalues₀ k ≠ 0)) ⊆
        Finset.Iio (idx i).rev := fun k hk ↦ by
      rw [Finset.mem_Iio]; by_contra hge; rw [not_lt] at hge
      have hle0 : hP.eigenvalues₀ k ≤ 0 := (hP.eigenvalues₀_antitone hge).trans hrev0.le
      exact (Finset.mem_filter.mp hk).2 (le_antisymm hle0 (hP_psd.eigenvalues₀_nonneg k))
    have hc := Finset.card_le_card hsub
    rw [Fin.card_Iio, ← Fintype.card_subtype, ← hP.rank_eq_card_non_zero_eigenvalues₀] at hc
    have hval : ((idx i).rev : ℕ) = Fintype.card n - ((idx i : ℕ) + 1) := Fin.val_rev _
    have hidx_val : (idx i : ℕ) = Fintype.card n - P.rank + i.1 := rfl
    have hi := i.2; omega
  have hb_mem : ∀ i, b i ∈ LinearMap.range P.toEuclideanLin := fun i ↦
    ⟨(μ i : ℂ)⁻¹ • b i, by
      rw [LinearMap.map_smul, hb_eig i, smul_smul,
        inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hμ_pos i).ne'), one_smul]⟩
  have hb_span : LinearMap.range P.toEuclideanLin ≤ Submodule.span ℂ (Set.range b) := by
    have hle : Submodule.span ℂ (Set.range b) ≤ LinearMap.range P.toEuclideanLin :=
      Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hb_mem i)
    have hfr : Module.finrank ℂ (Submodule.span ℂ (Set.range b)) =
        Module.finrank ℂ (LinearMap.range P.toEuclideanLin) := by
      rw [finrank_span_eq_card hb_on.linearIndependent, Fintype.card_fin,
        Matrix.rank_eq_finrank_range_toEuclideanLin]
    exact (Submodule.eq_of_le_of_finrank_eq hle hfr).symm.le
  have hmult : (Finset.univ.val.map hP.eigenvalues).filter (0 < ·) = Finset.univ.val.map μ := by
    rw [multiset_map_eigenvalues_eq_eigenvaluesInc hP, Multiset.filter_map]
    have hfilt : (Finset.univ.filter fun k : Fin (Fintype.card n) ↦ 0 < hP.eigenvaluesInc k) =
        Finset.univ.map idx := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      refine ⟨fun hk ↦ ?_, ?_⟩
      · have hge : Fintype.card n - P.rank ≤ k.1 := by
          by_contra hlt; rw [not_le] at hlt
          have hz := hP_psd.eigenvalues₀_eq_zero_of_rank_le le_rfl k.rev
            (by rw [Fin.val_rev]; omega)
          rw [← hP.eigenvaluesInc_def] at hz; linarith
        exact ⟨⟨k.1 - (Fintype.card n - P.rank), by have := k.2; omega⟩,
          Fin.ext (by
            change Fintype.card n - P.rank + (k.1 - (Fintype.card n - P.rank)) = k.1; omega)⟩
      · rintro ⟨i, rfl⟩; exact hμ_pos i
    change (Finset.univ.filter fun k ↦ 0 < hP.eigenvaluesInc k).val.map hP.eigenvaluesInc = _
    rw [hfilt, Finset.map_val, Multiset.map_map]; rfl
  exact ⟨b, μ, hb_on, hb_mem, hb_span, hμ_mono, hμ_pos, hb_eig,
    fun i ↦ by rw [posEigenvalue_of_pos_le hP (Nat.succ_pos i.1) i.2]; rfl, hmult⟩

/-- Joint sorted orthonormal eigenbasis of `kcmOperator A B M₀ γ` splitting into the harmonic
kernel `harmonicSubspace A B` and the sorted positive eigenspaces of `A * M₀ * Aᴴ` and
`γ • (Bᴴ * B)`. -/
theorem kcm_sorted_eigenbasis {n p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] {A : Matrix n n ℂ} {B : Matrix p n ℂ}
    {M₀ : Matrix n n ℂ} (hM₀ : M₀.PosDef) (hBA : B * A = 0) {γ : ℝ} (hγ : 0 < γ) :
    let rA := (A * M₀ * Aᴴ).rank
    let rB := (Bᴴ * B).rank
    let dimH := Module.finrank ℂ (harmonicSubspace A B)
    let hT := isHermitian_kcmOperator A B hM₀.isHermitian γ
    ∃ (w : OrthonormalBasis (Fin dimH ⊕ Fin (rA + rB)) ℂ (EuclideanSpace ℂ n))
      (μA : Fin rA → ℝ) (μB : Fin rB → ℝ) (σ : Equiv.Perm (Fin (rA + rB))),
      dimH + (rA + rB) = Fintype.card n ∧
      Monotone μA ∧ (∀ i, 0 < μA i) ∧
      (∀ i, μA i = posEigenvalue (A * M₀ * Aᴴ)
        (isHermitian_mul_mul_conjTranspose A hM₀.isHermitian) (i.1 + 1)) ∧
      ((Finset.univ.val.map
        (isHermitian_mul_mul_conjTranspose A hM₀.isHermitian).eigenvalues).filter (0 < ·) =
        Finset.univ.val.map μA) ∧
      Monotone μB ∧ (∀ j, 0 < μB j) ∧
      (∀ j, μB j = posEigenvalue (Bᴴ * B)
        (Matrix.isHermitian_conjTranspose_mul_self B) (j.1 + 1)) ∧
      ((Finset.univ.val.map
        (Matrix.isHermitian_conjTranspose_mul_self B).eigenvalues).filter (0 < ·) =
        Finset.univ.val.map μB) ∧
      Monotone (Sum.elim μA (fun j ↦ γ * μB j) ∘ finSumFinEquiv.symm ∘ σ) ∧
      (∀ r, match finSumFinEquiv.symm (σ r) with
        | Sum.inl _ => w (Sum.inr r) ∈ LinearMap.range A.toEuclideanLin
        | Sum.inr _ => w (Sum.inr r) ∈ LinearMap.range Bᴴ.toEuclideanLin) ∧
      (∀ k, (kcmOperator A B M₀ γ).toEuclideanLin (w (Sum.inl k)) =
        ((0 : ℝ) : ℂ) • w (Sum.inl k)) ∧
      (∀ r, (kcmOperator A B M₀ γ).toEuclideanLin (w (Sum.inr r)) =
        ((Sum.elim μA (fun j ↦ γ * μB j) (finSumFinEquiv.symm (σ r)) : ℝ) : ℂ) •
          w (Sum.inr r)) ∧
      (∀ idx : Fin (Fintype.card n), hT.eigenvaluesInc idx =
        if hlt : idx.1 < dimH then 0
        else (Sum.elim μA (fun j ↦ γ * μB j) ∘ finSumFinEquiv.symm ∘ σ)
          ⟨idx.1 - dimH, by
            have := Module.finrank_eq_card_basis w.toBasis
            simp only [finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin] at this
            have := idx.2; omega⟩) := by
  intro rA rB dimH hT
  obtain ⟨bA, μA, hbA_on, hbA_mem, hbA_span, hμA_mono, hμA_pos, hbA_eig, hμA_eq, hμA_filt⟩ :=
    posSemidef_spectral_block (hM₀.posSemidef.mul_mul_conjTranspose_same A)
  obtain ⟨bB, μB, hbB_on, hbB_mem, hbB_span, hμB_mono, hμB_pos, hbB_eig, hμB_eq, hμB_filt⟩ :=
    posSemidef_spectral_block (Matrix.posSemidef_conjTranspose_mul_self B)
  rw [(range_mul_posDef_conjTranspose_eq_ker_orthogonal A hM₀).1] at hbA_mem hbA_span
  rw [(range_conjTranspose_mul_self_eq_ker_orthogonal B).1] at hbB_mem hbB_span
  let bH := stdOrthonormalBasis ℂ ↥(harmonicSubspace A B)
  let eAB : Fin (rA + rB) ≃ Fin rA ⊕ Fin rB := finSumFinEquiv.symm
  let νAB : Fin (rA + rB) → ℝ := Sum.elim μA (fun j ↦ γ * μB j) ∘ eAB
  let σ : Equiv.Perm (Fin (rA + rB)) := Tuple.sort νAB
  let μpos : Fin (rA + rB) → ℝ := νAB ∘ σ
  have hμpos_mono : Monotone μpos := Tuple.monotone_sort νAB
  have hμpos_pos : ∀ r, 0 < μpos r := fun r ↦ by
    dsimp only [μpos, νAB, Function.comp_apply]
    rcases eAB (σ r) with i | j; exacts [hμA_pos i, mul_pos hγ (hμB_pos j)]
  let v : Fin dimH ⊕ Fin (rA + rB) → EuclideanSpace ℂ n :=
    Sum.elim (fun k ↦ (bH k : EuclideanSpace ℂ n)) (fun r ↦ Sum.elim bA bB (eAB (σ r)))
  have hAB := Submodule.isOrtho_iff_inner_eq.mp (isOrtho_range_A_range_B_conjTranspose hBA)
  have hAH := Submodule.isOrtho_iff_inner_eq.mp (isOrtho_range_A_harmonicSubspace A B)
  have hBH := Submodule.isOrtho_iff_inner_eq.mp (isOrtho_range_B_conjTranspose_harmonicSubspace A B)
  have hv_on : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]; rintro (k₁ | r₁) (k₂ | r₂)
    · simp only [v, Sum.elim_inl, Sum.inl.injEq, ← Submodule.coe_inner, bH.inner_eq_ite]
    · simp only [v, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte]
      cases h : eAB (σ r₂) with
      | inl i => exact inner_eq_zero_symm.mp (hAH _ (hbA_mem i) _ (bH k₁).2)
      | inr j => exact inner_eq_zero_symm.mp (hBH _ (hbB_mem j) _ (bH k₁).2)
    · simp only [v, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte]
      cases h : eAB (σ r₁) with
      | inl i => exact hAH _ (hbA_mem i) _ (bH k₂).2
      | inr j => exact hBH _ (hbB_mem j) _ (bH k₂).2
    · simp only [v, Sum.elim_inr, Sum.inr.injEq]
      cases h1 : eAB (σ r₁) with
      | inl i₁ =>
        cases h2 : eAB (σ r₂) with
        | inl i₂ =>
          have heq : (r₁ = r₂) ↔ (i₁ = i₂) := by
            rw [← (σ.trans eAB).apply_eq_iff_eq]; simp [h1, h2]
          simpa [heq] using orthonormal_iff_ite.mp hbA_on i₁ i₂
        | inr j₂ =>
          have hne : r₁ ≠ r₂ := fun h ↦ by subst h; simp [h1] at h2
          simpa [hne] using hAB _ (hbA_mem i₁) _ (hbB_mem j₂)
      | inr j₁ =>
        cases h2 : eAB (σ r₂) with
        | inl i₂ =>
          have hne : r₁ ≠ r₂ := fun h ↦ by subst h; simp [h1] at h2
          simpa [hne] using inner_eq_zero_symm.mp (hAB _ (hbA_mem i₂) _ (hbB_mem j₁))
        | inr j₂ =>
          have heq : (r₁ = r₂) ↔ (j₁ = j₂) := by
            rw [← (σ.trans eAB).apply_eq_iff_eq]; simp [h1, h2]
          simpa [heq] using orthonormal_iff_ite.mp hbB_on j₁ j₂
  have hv_span : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
    rw [← orthoDecomp_sup_eq_top A B]
    refine sup_le (sup_le (hbA_span.trans (Submodule.span_mono ?_))
        (hbB_span.trans (Submodule.span_mono ?_))) fun x hx ↦ ?_
    · rintro _ ⟨i, rfl⟩; exact ⟨Sum.inr ((σ.trans eAB).symm (Sum.inl i)), by simp [v]⟩
    · rintro _ ⟨j, rfl⟩; exact ⟨Sum.inr ((σ.trans eAB).symm (Sum.inr j)), by simp [v]⟩
    · have hsub := congrArg (harmonicSubspace A B).subtype (bH.sum_repr ⟨x, hx⟩)
      rw [map_sum] at hsub; simp only [Submodule.coe_subtype, LinearMap.map_smul] at hsub
      rw [← hsub]
      exact Submodule.sum_mem _ fun k _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl k, rfl⟩)
  let w := OrthonormalBasis.mk hv_on hv_span
  have hdim_sum : dimH + (rA + rB) = Fintype.card n := by
    have h := Module.finrank_eq_card_basis w.toBasis
    simp only [finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin] at h; omega
  have hkerB : LinearMap.range A.toEuclideanLin ≤ LinearMap.ker (Bᴴ * B).toEuclideanLin := by
    rintro _ ⟨u, rfl⟩
    rw [ker_conjTranspose_mul_self, LinearMap.mem_ker, ← LinearMap.comp_apply,
      ← toEuclideanLin_mul_eq_comp, hBA, map_zero, LinearMap.zero_apply]
  have hkerA :
      LinearMap.range Bᴴ.toEuclideanLin ≤ LinearMap.ker (A * M₀ * Aᴴ).toEuclideanLin := by
    rintro _ ⟨u, rfl⟩
    rw [ker_mul_posDef_conjTranspose A hM₀, LinearMap.mem_ker, ← LinearMap.comp_apply,
      ← toEuclideanLin_mul_eq_comp, ← Matrix.conjTranspose_mul, hBA, Matrix.conjTranspose_zero,
      map_zero, LinearMap.zero_apply]
  have hw_R_mem : ∀ r, match eAB (σ r) with
      | Sum.inl _ => w (Sum.inr r) ∈ LinearMap.range A.toEuclideanLin
      | Sum.inr _ => w (Sum.inr r) ∈ LinearMap.range Bᴴ.toEuclideanLin := fun r ↦ by
    simp only [w, OrthonormalBasis.coe_mk, v, Sum.elim_inr]
    cases h : eAB (σ r) with
    | inl i => simpa [h] using hbA_mem i
    | inr j => simpa [h] using hbB_mem j
  have heigH : ∀ k, (kcmOperator A B M₀ γ).toEuclideanLin (w (Sum.inl k)) =
      ((0 : ℝ) : ℂ) • w (Sum.inl k) := fun k ↦ by
    have hk : w (Sum.inl k) ∈ LinearMap.ker (kcmOperator A B M₀ γ).toEuclideanLin := by
      rw [ker_kcmOperator_eq_harmonic A B hM₀ hγ]
      simp only [w, OrthonormalBasis.coe_mk, v, Sum.elim_inl]; exact (bH k).2
    rw [LinearMap.mem_ker.mp hk, Complex.ofReal_zero, zero_smul]
  have heigR : ∀ r, (kcmOperator A B M₀ γ).toEuclideanLin (w (Sum.inr r)) =
      ((μpos r : ℝ) : ℂ) • w (Sum.inr r) := fun r ↦ by
    simp only [w, OrthonormalBasis.coe_mk, v, Sum.elim_inr, μpos, νAB, Function.comp_apply]
    cases h : eAB (σ r) with
    | inl i =>
      simp only [Sum.elim_inl]
      rw [kcmOperator_toEuclideanLin, LinearMap.add_apply, LinearMap.smul_apply,
        hbA_eig i, LinearMap.mem_ker.mp (hkerB (hbA_mem i)), smul_zero, add_zero]
    | inr j =>
      simp only [Sum.elim_inr]
      rw [kcmOperator_toEuclideanLin, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.mem_ker.mp (hkerA (hbB_mem j)), zero_add, hbB_eig j, smul_smul,
        Complex.ofReal_mul]
  let eFin : Fin (Fintype.card n) ≃ Fin dimH ⊕ Fin (rA + rB) :=
    (finCongr hdim_sum.symm).trans finSumFinEquiv.symm
  let μfull : Fin (Fintype.card n) → ℝ := fun idx ↦
    if hlt : idx.1 < dimH then 0 else μpos ⟨idx.1 - dimH, by have := idx.2; omega⟩
  have hμfull_mono : Monotone μfull := fun a b hab ↦ by
    dsimp only [μfull]; split_ifs with h1 h2 h2
    · exact le_rfl
    · exact (hμpos_pos _).le
    · omega
    · exact hμpos_mono (show a.1 - dimH ≤ b.1 - dimH by omega)
  have hw_eig : ∀ idx, (kcmOperator A B M₀ γ).toEuclideanLin (w.reindex eFin.symm idx) =
      (μfull idx : ℂ) • w.reindex eFin.symm idx := fun idx ↦ by
    simp only [OrthonormalBasis.reindex_apply, Equiv.symm_symm, eFin, Equiv.trans_apply,
      finCongr_apply]
    have hlt_sum : idx.1 < dimH + (rA + rB) := by have := idx.2; omega
    have hcast : Fin.cast hdim_sum.symm idx = ⟨idx.1, hlt_sum⟩ := rfl
    by_cases hlt : idx.1 < dimH
    · have hs : finSumFinEquiv.symm ⟨idx.1, hlt_sum⟩ = Sum.inl ⟨idx.1, hlt⟩ := by
        rw [Equiv.symm_apply_eq]; rfl
      rw [hcast, hs]; simpa [μfull, hlt] using heigH ⟨idx.1, hlt⟩
    · let r : Fin (rA + rB) := ⟨idx.1 - dimH, by have := idx.2; omega⟩
      have hs : finSumFinEquiv.symm ⟨idx.1, hlt_sum⟩ = Sum.inr r := by
        rw [Equiv.symm_apply_eq]; simp [finSumFinEquiv, r]; omega
      rw [hcast, hs]; simpa [μfull, hlt, r] using heigR r
  have hInc := matrix_eigenvaluesInc_eq_of_monotone_eigenbasis hT (w.reindex eFin.symm)
    hμfull_mono hw_eig
  exact ⟨w, μA, μB, σ, hdim_sum, hμA_mono, hμA_pos, hμA_eq, hμA_filt, hμB_mono, hμB_pos,
    hμB_eq, hμB_filt, hμpos_mono, hw_R_mem, heigH, heigR, fun idx ↦ congrFun hInc idx⟩

/-- Multiset eigenvalue decomposition of `kcmOperator A B M₀ γ`: for `γ > 0` and `B * A = 0`,
its eigenvalue multiset equals `dim H` zeros together with the positive eigenvalues of
`A * M₀ * Aᴴ` and `γ` times the positive eigenvalues of `Bᴴ * B`. -/
theorem kcmOperator_eigenvalues_multiset {n p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] {A : Matrix n n ℂ} {B : Matrix p n ℂ}
    {M₀ : Matrix n n ℂ} (hM₀ : M₀.PosDef) (hBA : B * A = 0) {γ : ℝ} (hγ : 0 < γ) :
    Finset.univ.val.map
        (isHermitian_kcmOperator A B hM₀.isHermitian γ).eigenvalues =
      Multiset.replicate (Module.finrank ℂ (harmonicSubspace A B)) 0 +
        (Finset.univ.val.map
          (isHermitian_mul_mul_conjTranspose A hM₀.isHermitian).eigenvalues).filter (0 < ·) +
        ((Finset.univ.val.map
          (Matrix.isHermitian_conjTranspose_mul_self B).eigenvalues).filter (0 < ·)).map
          (γ * ·) := by
  classical
  obtain ⟨_, μA, μB, σ, hdim_sum, _, _, _, hμA_filt, _, _, _, hμB_filt, _, _, _, _, hInc⟩ :=
    kcm_sorted_eigenbasis hM₀ hBA hγ
  let hT := isHermitian_kcmOperator A B hM₀.isHermitian γ
  let dimH := Module.finrank ℂ (harmonicSubspace A B)
  let rA := (A * M₀ * Aᴴ).rank
  let rB := (Bᴴ * B).rank
  rw [multiset_map_eigenvalues_eq_eigenvaluesInc hT, hμA_filt, hμB_filt]
  let e1 : Fin dimH ⊕ Fin (rA + rB) ≃ Fin (Fintype.card n) :=
    finSumFinEquiv.trans (finCongr hdim_sum)
  have h1 := congrArg (fun s : Finset (Fin (Fintype.card n)) ↦ s.val.map hT.eigenvaluesInc)
    (Finset.map_univ_equiv e1)
  rw [Finset.map_val, Multiset.map_map] at h1
  have hsum_split : ∀ {α β : Type} [Fintype α] [Fintype β] (f : α ⊕ β → ℝ),
      Finset.univ.val.map f = Finset.univ.val.map (f ∘ Sum.inl) +
        Finset.univ.val.map (f ∘ Sum.inr) := fun {α β} _ _ f ↦ by
    let eL : α ↪ α ⊕ β := ⟨Sum.inl, Sum.inl_injective⟩
    let eR : β ↪ α ⊕ β := ⟨Sum.inr, Sum.inr_injective⟩
    have hd : Disjoint (Finset.univ.map eL) (Finset.univ.map eR) := by
      simp [Finset.disjoint_left, eL, eR]
    have hu : (Finset.univ : Finset (α ⊕ β)).val =
        (Finset.univ.map eL).val + (Finset.univ.map eR).val := by
      rw [← Finset.disjUnion_val _ _ hd, Finset.disjUnion_eq_union]
      congr 1; ext (a | b) <;> simp [eL, eR]
    rw [hu, Multiset.map_add, Finset.map_val, Finset.map_val, Multiset.map_map, Multiset.map_map]
    rfl
  rw [← h1]
  have hspl := hsum_split (hT.eigenvaluesInc ∘ ⇑e1.toEmbedding)
  rw [hspl]
  have hL : (hT.eigenvaluesInc ∘ ⇑e1.toEmbedding) ∘ Sum.inl = fun _ : Fin dimH ↦ (0 : ℝ) :=
    funext fun k ↦ by
      simp only [Function.comp_apply, Equiv.coe_toEmbedding]
      have hk : (e1 (Sum.inl k)).1 < dimH := by simp [e1, finSumFinEquiv]
      rw [hInc (e1 (Sum.inl k)), dite_eq_left hk]
  have hR : (hT.eigenvaluesInc ∘ ⇑e1.toEmbedding) ∘ Sum.inr =
      Sum.elim μA (fun j ↦ γ * μB j) ∘ (σ.trans finSumFinEquiv.symm) := funext fun r ↦ by
    simp only [Function.comp_apply, Equiv.coe_toEmbedding]
    have hval : (e1 (Sum.inr r)).1 = dimH + r.1 := by simp [e1, finSumFinEquiv]
    rw [hInc (e1 (Sum.inr r)), dite_eq_right (by omega)]
    exact congrArg (Sum.elim μA (fun j ↦ γ * μB j) ∘ ⇑finSumFinEquiv.symm ∘ ⇑σ)
      (Fin.ext (by dsimp only; rw [hval]; omega))
  have hL' : Finset.univ.val.map ((hT.eigenvaluesInc ∘ ⇑e1.toEmbedding) ∘ Sum.inl) =
      Multiset.replicate dimH 0 := by
    rw [hL, Multiset.map_const', Finset.card_val, Finset.card_univ, Fintype.card_fin]
  have hR' : Finset.univ.val.map ((hT.eigenvaluesInc ∘ ⇑e1.toEmbedding) ∘ Sum.inr) =
      Finset.univ.val.map μA + (Finset.univ.val.map μB).map (γ * ·) := by
    rw [hR]
    have h2 := congrArg (fun s : Finset (Fin rA ⊕ Fin rB) ↦
        s.val.map (Sum.elim μA (fun j ↦ γ * μB j)))
      (Finset.map_univ_equiv (σ.trans finSumFinEquiv.symm))
    rw [Finset.map_val, Multiset.map_map] at h2
    rw [show Finset.univ.val.map (Sum.elim μA (fun j ↦ γ * μB j) ∘
        ⇑(σ.trans finSumFinEquiv.symm)) =
        Finset.univ.val.map (Sum.elim μA (fun j ↦ γ * μB j)) from h2,
      hsum_split, Multiset.map_map]
    rfl
  rw [hL', hR', add_assoc]

/-- Sorted zero-segment characterization: the first `dim H` ascending eigenvalues of
`kcmOperator A B M₀ γ` equal `0`, and all eigenvalues at indices `≥ dim H` are positive. -/
theorem kcmOperator_eigenvaluesInc_zero_segment {n p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] {A : Matrix n n ℂ} {B : Matrix p n ℂ}
    {M₀ : Matrix n n ℂ} (hM₀ : M₀.PosDef) (hBA : B * A = 0) {γ : ℝ} (hγ : 0 < γ) :
    let hT := isHermitian_kcmOperator A B hM₀.isHermitian γ
    let dimH := Module.finrank ℂ (harmonicSubspace A B)
    (∀ i : Fin (Fintype.card n), (i : ℕ) < dimH → hT.eigenvaluesInc i = 0) ∧
    (∀ i : Fin (Fintype.card n), dimH ≤ (i : ℕ) → 0 < hT.eigenvaluesInc i) := by
  classical
  intro hT dimH
  obtain ⟨_, μA, μB, σ, _, _, hμA_pos, _, _, _, hμB_pos, _, _, _, _, _, _, hInc⟩ :=
    kcm_sorted_eigenbasis hM₀ hBA hγ
  refine ⟨fun i hi ↦ by rw [hInc i]; exact dite_eq_left hi, fun i hi ↦ ?_⟩
  rw [hInc i, dite_eq_right (show ¬(i.1 < Module.finrank ℂ (harmonicSubspace A B)) by omega)]
  dsimp only [Function.comp_apply]
  rcases finSumFinEquiv.symm (σ _) with a | b
  exacts [hμA_pos a, mul_pos hγ (hμB_pos b)]

end Section32Algebraic

end

end Papers.arxiv_2503_19379

end
