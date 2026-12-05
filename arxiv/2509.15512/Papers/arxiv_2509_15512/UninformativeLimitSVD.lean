module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Calvetti, N. Hyvönen, V. Kolehmainen, E.
   Somersalo, "Spotlight Inversion by Orthogonal Projections", arXiv:2509.15512v2,
   https://arxiv.org/abs/2509.15512v2, DOI: https://doi.org/10.1137/25m1807150. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_15512.UninformativeLimit
public import TauCeti.Analysis.InnerProductSpace.SingularValues

import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Uninformative Prior Limit: Rank-Deficient SVD Analysis

Rank-deficient singular-value decomposition analysis for the nuisance precision matrix and the
uninformative prior limit of the nuisance marginalization integral from Section 3.2 of:

> D. Calvetti, N. Hyvönen, V. Kolehmainen, and E. Somersalo,
> *Spotlight inversion by orthogonal projections*,
> `arXiv:2509.15512` (`ProjectionPaperRevision.tex`,
> lines 498–511).

All results are proved under standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2509.15512»`.

- `toEuclideanLin_starProjection_range_transpose_eq`: right-singular row-space projection
  identity `A₂ ((range A₂ᵀ).starProjection x₂) = A₂ x₂`.
- `det_nuisancePrecision_eq_prod_singularValues`: SVD determinant factorization of
  `nuisancePrecision A₂ α` for arbitrary `A₂`.
- `sub_inner_mul_inv_nuisancePrecision_eq_sum_singularValues`: SVD expansion of the regularized
  quadratic residual for `y ∈ LinearMap.range A₂.toEuclideanLin` and `α ≠ 0`.
- `inv_pow_rank_mul_nuisanceMarginalIntegral_le`: uniform upper bound on
  `α⁻¹ ^ A₂.rank * nuisanceMarginalIntegral A₁ A₂ b x₁ α` for `0 < α`.
- `tendsto_nuisanceMarginalIntegral_rank`: rank-deficient scaling limit of
  `α⁻¹ ^ A₂.rank * nuisanceMarginalIntegral A₁ A₂ b x₁ α` as `α → 0⁺`.
-/

@[expose] public section

namespace Papers.arxiv_2509_15512

open MeasureTheory Real Filter Topology TauCeti.Probability
open scoped Matrix MatrixOrder RealInnerProductSpace ENNReal

section PrivateHelpers

private lemma clutterResidual_mem_range {m n₁ n₂ : Type*} [Fintype m] [DecidableEq m]
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (A₁ : Matrix m n₁ ℝ) (A₂ : Matrix m n₂ ℝ)
    (b : EuclideanSpace ℝ m) (x₁ : EuclideanSpace ℝ n₁) :
    (clutterProj A₂).toEuclideanLin b - (clutterProj A₂ * A₁).toEuclideanLin x₁ ∈
      LinearMap.range A₂.toEuclideanLin := by
  have hb : (clutterProj A₂).toEuclideanLin b ∈ LinearMap.range A₂.toEuclideanLin := by
    rw [toEuclideanLin_clutterProj]; exact Submodule.starProjection_apply_mem _ _
  have hx : (clutterProj A₂ * A₁).toEuclideanLin x₁ ∈ LinearMap.range A₂.toEuclideanLin := by
    rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply, toEuclideanLin_clutterProj]
    exact Submodule.starProjection_apply_mem _ _
  exact Submodule.sub_mem _ hb hx

end PrivateHelpers

section RankDeficientSVD

variable {m n₁ n₂ : Type*} [Fintype m] [Fintype n₂] [DecidableEq n₂]

/-- Right-singular row-space projection identity: orthogonally projecting `x₂` onto the row space
`LinearMap.range A₂ᵀ.toEuclideanLin` leaves `A₂.toEuclideanLin x₂` unchanged. -/
theorem toEuclideanLin_starProjection_range_transpose_eq [DecidableEq m]
    (A₂ : Matrix m n₂ ℝ) (x₂ : EuclideanSpace ℝ n₂) :
    A₂.toEuclideanLin ((LinearMap.range A₂ᵀ.toEuclideanLin).starProjection x₂) =
      A₂.toEuclideanLin x₂ := by
  have hmat : A₂ * clutterProj A₂ᵀ = A₂ := by
    have hT : (clutterProj A₂ᵀ * A₂ᵀ)ᵀ = A₂ᵀᵀ :=
      congrArg Matrix.transpose (clutterProj_mul A₂ᵀ)
    have hh : (clutterProj A₂ᵀ)ᵀ = clutterProj A₂ᵀ := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (isHermitian_clutterProj A₂ᵀ).eq
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, hh] using hT
  have hlin := LinearMap.congr_fun (congrArg Matrix.toEuclideanLin hmat) x₂
  simpa only [Matrix.toLpLin_mul_same, LinearMap.comp_apply, toEuclideanLin_clutterProj,
    ContinuousLinearMap.coe_coe] using hlin

private lemma nuisancePrecision_rightSingularBasis (A₂ : Matrix m n₂ ℝ) (α : ℝ)
    (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ n₂))) :
    (nuisancePrecision A₂ α).toEuclideanLin (A₂.toEuclideanLin.rightSingularBasis i) =
      (A₂.toEuclideanLin.singularValues i ^ 2 + α ^ 2) •
        A₂.toEuclideanLin.rightSingularBasis i := by
  classical
  have hadj : LinearMap.adjoint A₂.toEuclideanLin ∘ₗ A₂.toEuclideanLin =
      (A₂ᵀ * A₂).toEuclideanLin := by
    rw [Matrix.toLpLin_mul_same, ← Matrix.conjTranspose_eq_transpose_of_trivial A₂,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  have hgram : (A₂ᵀ * A₂).toEuclideanLin (A₂.toEuclideanLin.rightSingularBasis i) =
      (A₂.toEuclideanLin.singularValues i ^ 2) • A₂.toEuclideanLin.rightSingularBasis i := by
    rw [← hadj]; exact A₂.toEuclideanLin.adjoint_comp_self_rightSingularBasis i
  rw [nuisancePrecision_def, map_add, LinearMap.add_apply, hgram, map_smul,
    Matrix.toLpLin_one, LinearMap.smul_apply, LinearMap.id_apply, add_smul]

/-- Singular-value determinant factorization of the regularized nuisance precision matrix
`nuisancePrecision A₂ α` for an arbitrary matrix `A₂` and regularization parameter `α : ℝ`. -/
theorem det_nuisancePrecision_eq_prod_singularValues (A₂ : Matrix m n₂ ℝ) (α : ℝ) :
    (nuisancePrecision A₂ α).det =
      (∏ j : Fin A₂.rank, (A₂.toEuclideanLin.singularValues j.1 ^ 2 + α ^ 2)) *
        (α ^ 2) ^ (Fintype.card n₂ - A₂.rank) := by
  classical
  set A := A₂.toEuclideanLin
  set d := Module.finrank ℝ (EuclideanSpace ℝ n₂)
  set v := A.rightSingularBasis
  have hd : d = Fintype.card n₂ := finrank_euclideanSpace
  have hrank_eq : A₂.rank = Module.finrank ℝ (LinearMap.range A) :=
    Matrix.rank_eq_finrank_range_toEuclideanLin A₂
  have hle : A₂.rank ≤ d := by rw [hd]; exact A₂.rank_le_card_width
  have hmat : LinearMap.toMatrix v.toBasis v.toBasis (nuisancePrecision A₂ α).toEuclideanLin =
      Matrix.diagonal (fun i : Fin d ↦ A.singularValues i ^ 2 + α ^ 2) := by
    ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      nuisancePrecision_rightSingularBasis A₂ α j, map_smul, Finsupp.smul_apply, smul_eq_mul,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_self,
      PiLp.single_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp [A]
    · simp [hij]
  have hdet_all : (nuisancePrecision A₂ α).det =
      ∏ i : Fin d, (A.singularValues i ^ 2 + α ^ 2) := by
    rw [← LinearMap.det_toLpLin 2 (nuisancePrecision A₂ α),
      ← LinearMap.det_toMatrix v.toBasis (nuisancePrecision A₂ α).toEuclideanLin, hmat,
      Matrix.det_diagonal]
  rw [hdet_all, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
    (fun i : Fin d ↦ (i : ℕ) < A₂.rank)]
  congr 1
  · refine Finset.prod_bij (fun (i : Fin d) (hi : i ∈ Finset.filter _ Finset.univ) ↦
        (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin A₂.rank)) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_univ _
    · intro i₁ _ i₂ _ h; exact Fin.ext (Fin.mk.inj h)
    · intro j _
      exact ⟨Fin.castLE hle j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Fin.ext rfl⟩
    · intro i _; rfl
  · have htail : ∀ i ∈ Finset.filter (fun i : Fin d ↦ ¬ (i : ℕ) < A₂.rank) Finset.univ,
        A.singularValues i ^ 2 + α ^ 2 = α ^ 2 := by
      intro i hi
      have hge : Module.finrank ℝ (LinearMap.range A) ≤ (i : ℕ) := by
        rw [← hrank_eq]; exact not_lt.mp (Finset.mem_filter.mp hi).2
      rw [A.singularValues_eq_zero_iff_le_finrank_range.mpr hge, zero_pow two_ne_zero, zero_add]
    rw [Finset.prod_congr rfl htail, Finset.prod_const]
    congr 1
    have hcard_lt : (Finset.filter (fun i : Fin d ↦ (i : ℕ) < A₂.rank) Finset.univ).card =
        A₂.rank := by
      have hbij : (Finset.filter (fun i : Fin d ↦ (i : ℕ) < A₂.rank) Finset.univ).card =
          (Finset.univ : Finset (Fin A₂.rank)).card :=
        Finset.card_bij (fun (i : Fin d) (hi : i ∈ Finset.filter _ Finset.univ) ↦
            (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin A₂.rank))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
          (fun j _ ↦ ⟨Fin.castLE hle j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩,
            Fin.ext rfl⟩)
      simpa only [Finset.card_univ, Fintype.card_fin] using hbij
    have hsum : (Finset.filter (fun i : Fin d ↦ (i : ℕ) < A₂.rank) Finset.univ).card +
        (Finset.filter (fun i : Fin d ↦ ¬ (i : ℕ) < A₂.rank) Finset.univ).card =
        Fintype.card n₂ := by
      have h0 := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin d))) (p := fun i : Fin d ↦ (i : ℕ) < A₂.rank)
      simpa only [Finset.card_univ, Fintype.card_fin, hd] using h0
    have hsub := Nat.eq_sub_of_add_eq' hsum
    rwa [hcard_lt] at hsub

/-- Singular-value expansion of the regularized quadratic residual norm for
`y ∈ LinearMap.range A₂.toEuclideanLin` and `α ≠ 0`, expressed in terms of `leftSingularVector`
and `singularValues`. -/
theorem sub_inner_mul_inv_nuisancePrecision_eq_sum_singularValues [DecidableEq m]
    (A₂ : Matrix m n₂ ℝ) {α : ℝ} (hα : α ≠ 0)
    {y : EuclideanSpace ℝ m} (hy : y ∈ LinearMap.range A₂.toEuclideanLin) :
    ‖y‖ ^ 2 - ⟪y, (A₂ * (nuisancePrecision A₂ α)⁻¹ * A₂ᵀ).toEuclideanLin y⟫ =
      ∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ n₂)),
        ⟪A₂.toEuclideanLin.leftSingularVector i, y⟫ ^ 2 *
          (α ^ 2 / (A₂.toEuclideanLin.singularValues i ^ 2 + α ^ 2)) := by
  set A := A₂.toEuclideanLin
  set Hα := nuisancePrecision A₂ α
  have hHα : Hα.PosDef := posDef_nuisancePrecision A₂ hα
  have hHα_det : IsUnit Hα.det := (Matrix.isUnit_iff_isUnit_det Hα).mp hHα.isUnit
  have hinv_v : ∀ i, Hα⁻¹.toEuclideanLin (A.rightSingularBasis i) =
      (A.singularValues i ^ 2 + α ^ 2)⁻¹ • A.rightSingularBasis i := by
    intro i
    have hpos : A.singularValues i ^ 2 + α ^ 2 ≠ 0 :=
      (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hα)).ne'
    have happ := congrArg Hα⁻¹.toEuclideanLin (nuisancePrecision_rightSingularBasis A₂ α i)
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, Matrix.nonsing_inv_mul Hα hHα_det,
      Matrix.toLpLin_one, LinearMap.id_apply, map_smul] at happ
    have hsmul := congrArg ((A.singularValues i ^ 2 + α ^ 2)⁻¹ • ·) happ
    rw [smul_smul, inv_mul_cancel₀ hpos, one_smul] at hsmul
    exact hsmul.symm
  have haction_u : ∀ i, (A₂ * Hα⁻¹ * A₂ᵀ).toEuclideanLin (A.leftSingularVector i) =
      (A.singularValues i ^ 2 / (A.singularValues i ^ 2 + α ^ 2)) •
        A.leftSingularVector i := by
    intro i
    have hAadj : A₂ᵀ.toEuclideanLin (A.leftSingularVector i) =
        A.singularValues i • A.rightSingularBasis i := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial A₂,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
      simpa only [RCLike.ofReal_real_eq_id, id_eq] using A.adjoint_leftSingularVector i
    rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
      LinearMap.comp_apply, hAadj, map_smul, hinv_v i, smul_smul, map_smul]
    change (A.singularValues i * (A.singularValues i ^ 2 + α ^ 2)⁻¹) •
      A (A.rightSingularBasis i) = _
    rw [A.apply_rightSingularBasis i, smul_smul]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    congr 1; ring
  obtain ⟨w, rfl⟩ := hy
  have hy_exp : A w = ∑ i, ⟪A.leftSingularVector i, A w⟫ • A.leftSingularVector i := by
    have h1 := A.apply_eq_sum_singularValues_smul w
    have hcoeff : ∀ j, ⟪A.leftSingularVector j, A w⟫ =
        A.singularValues j * ⟪A.rightSingularBasis j, w⟫ := by
      intro j
      conv_lhs => rw [h1]
      rw [inner_sum, Finset.sum_eq_single j]
      · rw [inner_smul_right, inner_smul_right, A.inner_leftSingularVector j j]
        by_cases hσ : A.singularValues j = 0 <;> simp [hσ]
      · intro i _ hij
        rw [inner_smul_right, inner_smul_right, A.inner_leftSingularVector j i]
        simp [Ne.symm hij]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    conv_lhs => rw [h1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [RCLike.ofReal_real_eq_id, id_eq, hcoeff i, smul_smul]
  have hnorm_sq : ‖A w‖ ^ 2 = ∑ i, ⟪A.leftSingularVector i, A w⟫ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hy_exp, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hy_exp, real_inner_smul_left, ← sq]
  have hquad : ⟪A w, (A₂ * Hα⁻¹ * A₂ᵀ).toEuclideanLin (A w)⟫ =
      ∑ i, ⟪A.leftSingularVector i, A w⟫ ^ 2 *
        (A.singularValues i ^ 2 / (A.singularValues i ^ 2 + α ^ 2)) := by
    conv_lhs => rhs; rw [hy_exp]
    rw [map_sum, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, haction_u i, smul_smul, inner_smul_right, real_inner_comm]
    ring
  rw [hnorm_sq, hquad, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpos : A.singularValues i ^ 2 + α ^ 2 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hα)).ne'
  field_simp [hpos]; ring

private lemma inv_pow_rank_mul_det_rpow_eq_prod_singularValues
    (A₂ : Matrix m n₂ ℝ) {α : ℝ} (hα : 0 < α) :
    α⁻¹ ^ A₂.rank * (α ^ Fintype.card n₂ * (nuisancePrecision A₂ α).det ^ (-(1 : ℝ) / 2)) =
      ∏ j : Fin A₂.rank, (A₂.toEuclideanLin.singularValues j.1 ^ 2 + α ^ 2) ^ (-(1 : ℝ) / 2) := by
  have hle : A₂.rank ≤ Fintype.card n₂ := A₂.rank_le_card_width
  rw [det_nuisancePrecision_eq_prod_singularValues A₂ α,
    Real.mul_rpow (Finset.prod_nonneg fun j _ ↦ by positivity) (by positivity)]
  have hprod_rpow :
      (∏ j : Fin A₂.rank, (A₂.toEuclideanLin.singularValues j.1 ^ 2 + α ^ 2)) ^ (-(1 : ℝ) / 2) =
        ∏ j : Fin A₂.rank,
          (A₂.toEuclideanLin.singularValues j.1 ^ 2 + α ^ 2) ^ (-(1 : ℝ) / 2) :=
    (Real.finsetProd_rpow Finset.univ _ (fun j _ ↦ by positivity) _).symm
  have htail_rpow : ((α ^ 2) ^ (Fintype.card n₂ - A₂.rank)) ^ (-(1 : ℝ) / 2) =
      (α ^ (Fintype.card n₂ - A₂.rank))⁻¹ := by
    rw [← pow_mul, ← Real.rpow_natCast α (2 * (Fintype.card n₂ - A₂.rank)),
      ← Real.rpow_mul hα.le]
    have hexp : ((2 * (Fintype.card n₂ - A₂.rank) : ℕ) : ℝ) * (-(1 : ℝ) / 2) =
        -((Fintype.card n₂ - A₂.rank : ℕ) : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_neg hα.le, Real.rpow_natCast]
  rw [hprod_rpow, htail_rpow]
  have hcancel : α⁻¹ ^ A₂.rank * (α ^ Fintype.card n₂ * (α ^ (Fintype.card n₂ - A₂.rank))⁻¹) =
      1 := by
    have hsplit : α ^ Fintype.card n₂ = α ^ A₂.rank * α ^ (Fintype.card n₂ - A₂.rank) := by
      rw [← pow_add, Nat.add_sub_of_le hle]
    rw [hsplit, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hα.ne'), mul_one, ← mul_pow,
      inv_mul_cancel₀ hα.ne', one_pow]
  calc α⁻¹ ^ A₂.rank *
        (α ^ Fintype.card n₂ *
          ((∏ j : Fin A₂.rank,
              (A₂.toEuclideanLin.singularValues j.1 ^ 2 + α ^ 2) ^ (-(1 : ℝ) / 2)) *
            (α ^ (Fintype.card n₂ - A₂.rank))⁻¹))
      = (α⁻¹ ^ A₂.rank * (α ^ Fintype.card n₂ * (α ^ (Fintype.card n₂ - A₂.rank))⁻¹)) *
          ∏ j : Fin A₂.rank,
            (A₂.toEuclideanLin.singularValues j.1 ^ 2 + α ^ 2) ^ (-(1 : ℝ) / 2) := by ring
    _ = _ := by rw [hcancel, one_mul]

private lemma singularValues_pos_of_lt_rank (A₂ : Matrix m n₂ ℝ) (j : Fin A₂.rank) :
    0 < A₂.toEuclideanLin.singularValues j.1 := by
  classical
  have hne : A₂.toEuclideanLin.singularValues j.1 ≠ 0 := by
    rw [ne_eq, LinearMap.singularValues_eq_zero_iff_le_finrank_range,
      ← Matrix.rank_eq_finrank_range_toEuclideanLin]
    exact not_le.mpr j.2
  exact lt_of_le_of_ne (A₂.toEuclideanLin.singularValues_nonneg j.1) hne.symm

/-- Uniform upper bound on the rank-rescaled nuisance marginalization integral
`α⁻¹ ^ A₂.rank * nuisanceMarginalIntegral A₁ A₂ b x₁ α` for an arbitrary nuisance matrix `A₂`
and regularization parameter `0 < α`. -/
theorem inv_pow_rank_mul_nuisanceMarginalIntegral_le [DecidableEq m] [Fintype n₁] [DecidableEq n₁]
    (A₁ : Matrix m n₁ ℝ) (A₂ : Matrix m n₂ ℝ)
    (b : EuclideanSpace ℝ m) (x₁ : EuclideanSpace ℝ n₁) {α : ℝ} (hα : 0 < α) :
    α⁻¹ ^ A₂.rank * nuisanceMarginalIntegral A₁ A₂ b x₁ α ≤
      ∏ j : Fin A₂.rank, (A₂.toEuclideanLin.singularValues j.1)⁻¹ := by
  set y := (clutterProj A₂).toEuclideanLin b - (clutterProj A₂ * A₁).toEuclideanLin x₁
  rw [nuisanceMarginalIntegral_eq_general A₁ A₂ b x₁ hα, ← mul_assoc,
    inv_pow_rank_mul_det_rpow_eq_prod_singularValues A₂ hα]
  have hquad_nonneg :
      0 ≤ ‖y‖ ^ 2 - ⟪y, (A₂ * (nuisancePrecision A₂ α)⁻¹ * A₂ᵀ).toEuclideanLin y⟫ := by
    rw [sub_inner_mul_inv_nuisancePrecision_eq_sum_singularValues A₂ hα.ne'
      (clutterResidual_mem_range A₁ A₂ b x₁)]
    exact Finset.sum_nonneg fun i _ ↦ by positivity
  have hexp_le :
      exp (-(‖y‖ ^ 2 -
        ⟪y, (A₂ * (nuisancePrecision A₂ α)⁻¹ * A₂ᵀ).toEuclideanLin y⟫) / 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]; linarith
  have hprod_le :
      ∏ j : Fin A₂.rank, (A₂.toEuclideanLin.singularValues j.1 ^ 2 + α ^ 2) ^ (-(1 : ℝ) / 2) ≤
        ∏ j : Fin A₂.rank, (A₂.toEuclideanLin.singularValues j.1)⁻¹ := by
    refine Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j _ ↦ ?_
    have hσ := singularValues_pos_of_lt_rank A₂ j
    have hpow : (A₂.toEuclideanLin.singularValues j.1 ^ 2) ^ (-(1 : ℝ) / 2) =
        (A₂.toEuclideanLin.singularValues j.1)⁻¹ := by
      rw [← Real.rpow_natCast (A₂.toEuclideanLin.singularValues j.1) 2, ← Real.rpow_mul hσ.le]
      norm_num [Real.rpow_neg_one]
    rw [← hpow]
    exact Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hσ) (by linarith [sq_nonneg α])
      (by norm_num)
  calc (∏ j : Fin A₂.rank,
          (A₂.toEuclideanLin.singularValues j.1 ^ 2 + α ^ 2) ^ (-(1 : ℝ) / 2)) *
        exp (-(‖y‖ ^ 2 - ⟪y, (A₂ * (nuisancePrecision A₂ α)⁻¹ * A₂ᵀ).toEuclideanLin y⟫) / 2)
      ≤ (∏ j : Fin A₂.rank,
          (A₂.toEuclideanLin.singularValues j.1 ^ 2 + α ^ 2) ^ (-(1 : ℝ) / 2)) * 1 :=
        mul_le_mul_of_nonneg_left hexp_le (Finset.prod_nonneg fun j _ ↦ by positivity)
    _ ≤ ∏ j : Fin A₂.rank, (A₂.toEuclideanLin.singularValues j.1)⁻¹ := by
        simpa only [mul_one] using hprod_le

/-- Rank-deficient scaling limit of `nuisanceMarginalIntegral`: for an arbitrary nuisance matrix
`A₂` of rank `r = A₂.rank`, `α⁻¹ ^ A₂.rank * nuisanceMarginalIntegral A₁ A₂ b x₁ α` converges to
`∏ j : Fin A₂.rank, (A₂.toEuclideanLin.singularValues j.1)⁻¹` as `α → 0⁺`. -/
theorem tendsto_nuisanceMarginalIntegral_rank [DecidableEq m] [Fintype n₁] [DecidableEq n₁]
    (A₁ : Matrix m n₁ ℝ) (A₂ : Matrix m n₂ ℝ)
    (b : EuclideanSpace ℝ m) (x₁ : EuclideanSpace ℝ n₁) :
    Tendsto (fun α ↦ α⁻¹ ^ A₂.rank * nuisanceMarginalIntegral A₁ A₂ b x₁ α)
      (𝓝[>] 0) (𝓝 (∏ j : Fin A₂.rank, (A₂.toEuclideanLin.singularValues j.1)⁻¹)) := by
  set y := (clutterProj A₂).toEuclideanLin b - (clutterProj A₂ * A₁).toEuclideanLin x₁
  have hprod_val :
      (∏ j : Fin A₂.rank,
        (A₂.toEuclideanLin.singularValues j.1 ^ 2 + (0 : ℝ) ^ 2) ^ (-(1 : ℝ) / 2)) =
        ∏ j : Fin A₂.rank, (A₂.toEuclideanLin.singularValues j.1)⁻¹ := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hσ := singularValues_pos_of_lt_rank A₂ j
    rw [zero_pow two_ne_zero, add_zero,
      ← Real.rpow_natCast (A₂.toEuclideanLin.singularValues j.1) 2, ← Real.rpow_mul hσ.le]
    norm_num [Real.rpow_neg_one]
  have hprod_tend : Tendsto
      (fun α : ℝ ↦ ∏ j : Fin A₂.rank,
        (A₂.toEuclideanLin.singularValues j.1 ^ 2 + α ^ 2) ^ (-(1 : ℝ) / 2))
      (𝓝[>] 0) (𝓝 (∏ j : Fin A₂.rank, (A₂.toEuclideanLin.singularValues j.1)⁻¹)) := by
    rw [← hprod_val]
    refine tendsto_finsetProd _ fun j _ ↦ ?_
    have hσ := singularValues_pos_of_lt_rank A₂ j
    have hc : ContinuousAt
        (fun α : ℝ ↦ (A₂.toEuclideanLin.singularValues j.1 ^ 2 + α ^ 2) ^ (-(1 : ℝ) / 2)) 0 :=
      ContinuousAt.rpow_const
        (continuous_const.add (continuous_pow 2)).continuousAt (Or.inl (by simp [hσ.ne']))
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hsum_tend : Tendsto
      (fun α : ℝ ↦ ∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ n₂)),
        ⟪A₂.toEuclideanLin.leftSingularVector i, y⟫ ^ 2 *
          (α ^ 2 / (A₂.toEuclideanLin.singularValues i ^ 2 + α ^ 2)))
      (𝓝[>] 0) (𝓝 0) := by
    have hsum_val :
        (∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ n₂)),
          ⟪A₂.toEuclideanLin.leftSingularVector i, y⟫ ^ 2 *
            ((0 : ℝ) ^ 2 / (A₂.toEuclideanLin.singularValues i ^ 2 + (0 : ℝ) ^ 2))) = 0 := by
      simp
    have h0 : Tendsto
        (fun α : ℝ ↦ ∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ n₂)),
          ⟪A₂.toEuclideanLin.leftSingularVector i, y⟫ ^ 2 *
            (α ^ 2 / (A₂.toEuclideanLin.singularValues i ^ 2 + α ^ 2)))
        (𝓝[>] 0)
        (𝓝 (∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ n₂)),
          ⟪A₂.toEuclideanLin.leftSingularVector i, y⟫ ^ 2 *
            ((0 : ℝ) ^ 2 / (A₂.toEuclideanLin.singularValues i ^ 2 + (0 : ℝ) ^ 2)))) := by
      refine tendsto_finsetSum _ fun i _ ↦ ?_
      by_cases hσ : A₂.toEuclideanLin.singularValues i = 0
      · have hu0 : A₂.toEuclideanLin.leftSingularVector i = 0 :=
          A₂.toEuclideanLin.leftSingularVector_eq_zero_iff.mpr hσ
        simp only [hu0, inner_zero_left, zero_pow two_ne_zero, zero_mul]
        exact tendsto_const_nhds
      · have hcont : Continuous
            (fun α : ℝ ↦ ⟪A₂.toEuclideanLin.leftSingularVector i, y⟫ ^ 2 *
              (α ^ 2 / (A₂.toEuclideanLin.singularValues i ^ 2 + α ^ 2))) :=
          continuous_const.mul ((continuous_pow 2).div
            (continuous_const.add (continuous_pow 2)) fun α ↦ by
              positivity [sq_pos_of_ne_zero hσ])
        exact (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    rwa [hsum_val] at h0
  have hexp_tend : Tendsto
      (fun α : ℝ ↦ exp (-(∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ n₂)),
        ⟪A₂.toEuclideanLin.leftSingularVector i, y⟫ ^ 2 *
          (α ^ 2 / (A₂.toEuclideanLin.singularValues i ^ 2 + α ^ 2))) / 2))
      (𝓝[>] 0) (𝓝 1) := by
    have h0 : Tendsto (fun α : ℝ ↦ -(∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ n₂)),
        ⟪A₂.toEuclideanLin.leftSingularVector i, y⟫ ^ 2 *
          (α ^ 2 / (A₂.toEuclideanLin.singularValues i ^ 2 + α ^ 2))) / 2)
        (𝓝[>] 0) (𝓝 0) := by
      simpa only [neg_zero, zero_div] using (hsum_tend.neg).div_const 2
    exact (Real.continuous_exp.tendsto 0).comp h0 |>.trans (by rw [Real.exp_zero])
  have hmul_tend := hprod_tend.mul hexp_tend
  rw [mul_one] at hmul_tend
  refine hmul_tend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α hα
  rw [nuisanceMarginalIntegral_eq_general A₁ A₂ b x₁ hα, ← mul_assoc,
    inv_pow_rank_mul_det_rpow_eq_prod_singularValues A₂ hα,
    sub_inner_mul_inv_nuisancePrecision_eq_sum_singularValues A₂ hα.ne'
      (clutterResidual_mem_range A₁ A₂ b x₁)]

end RankDeficientSVD

end Papers.arxiv_2509_15512
