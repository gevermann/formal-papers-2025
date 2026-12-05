module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnab Bhattacharyya, Weiming Feng, Piyush
   Srivastava, "Approximating the Total Variation Distance between Gaussians", arXiv:2503.11099
   (v1), https://arxiv.org/abs/2503.11099v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Papers.arxiv_2503_11099.GaussianTVBounds
public import Papers.arxiv_2503_11099.Preliminaries

import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Gaussian PSD Support Reduction and Exact Reduction to Product Distributions

Positive-semidefinite rank and affine-support reduction via Gram–Schmidt orthogonalization and
exact symmetric-diagonalization reduction to diagonal product Gaussians from Section 4 of
`arXiv:2503.11099v1` (*Approximating the Total Variation Distance between Gaussians* by Arnab
Bhattacharyya, Weiming Feng, and Piyush Srivastava).

## Main declarations
* `probTVDist_multivariateGaussian_subspace_proj_eq`: TV invariance under orthonormal projection.
* `probTVDist_multivariateGaussian_eq_one_of_affineRange_ne`,
  `probTVDist_multivariateGaussian_eq_one_of_rank_ne`: exact `probTVDist = 1` dichotomy.
* `multivariateGaussian_eq_iff`: parameter identifiability of PSD multivariate Gaussians.
* `PSDReduceResult`, `psdSupportReduceProg`, `psdSupportReduceProg_spec`: deterministic `O(n^3)`
  `RealRAMProg` Gram–Schmidt reduction to `{0, 1}` or full-rank `PosDef` Gaussians.
* `symmetrizeMatrix`, `exactProductReduceProg`, `exactProductReduceProg_spec`: deterministic
  `O(n^3)` `RealRAMProg` reduction with 2 diagonalizations to `(N(μ, Σ), N(0, 1))`.

## Source correspondence
* `arXiv:2503.11099v1` (`ms.tex`), Section 4 (`sec:alg`, lines 758–823):
  * Opening PSD rank/affine reduction (lines 758–786):
    `probTVDist_multivariateGaussian_subspace_proj_eq`,
    `probTVDist_multivariateGaussian_eq_one_of_affineRange_ne`,
    `probTVDist_multivariateGaussian_eq_one_of_rank_ne`,
    `PSDReduceResult`, `psdSupportReduceProg`, `psdSupportReduceProg_spec`.
  * `\label{lem:product}` (lines 794–823): `exactProductReduceProg`, `exactProductReduceProg_spec`.

## Formalization Notes

None.
-/

public section
noncomputable section
open scoped ENNReal NNReal Real Matrix MatrixOrder RealInnerProductSpace
open MeasureTheory ProbabilityTheory Real Set
namespace Papers.arxiv_2503_11099

/-! ### 1. PSD Affine-Support Dichotomy and Orthonormal Subspace Projection -/
section PSDAffineSupport
private lemma toEuclideanLin_apply_eq {m n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    M.toEuclideanLin x = WithLp.toLp 2 (M *ᵥ x.ofLp) := Matrix.toLpLin_apply 2 2 M x
private lemma toEuclideanLin_mul_apply {l m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix l m ℝ) (B : Matrix m n ℝ)
    (x : EuclideanSpace ℝ n) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  simp only [toEuclideanLin_apply_eq, Matrix.mulVec_mulVec]
private lemma measurable_toEuclideanLin_add {r n : ℕ} (M : Matrix (Fin r) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin r)) :
    Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ M.toEuclideanLin x + b) :=
  (M.toEuclideanLin.continuous_of_finiteDimensional.add continuous_const).measurable
private lemma inner_toEuclideanLin_symm {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S.IsHermitian) (x y : EuclideanSpace ℝ n) :
    ⟪x, S.toEuclideanLin y⟫ = ⟪S.toEuclideanLin x, y⟫ := by
  have hST : Sᵀ = S := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hS
  have h := Matrix.toEuclideanLin_conjTranspose_eq_adjoint S
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, hST] at h
  rw [← LinearMap.adjoint_inner_right, ← h]
private lemma proj_id_on_range {r n : ℕ} {Proj : Matrix (Fin r) (Fin n) ℝ}
    (hProj : Proj * Projᵀ = 1) {w : EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ LinearMap.range (Projᵀ).toEuclideanLin) : (Projᵀ * Proj).toEuclideanLin w = w := by
  rcases hw with ⟨u, rfl⟩
  rw [toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply Proj Projᵀ u, hProj]; simp
private lemma proj_mul_psd_eq_self {r n : ℕ} {Proj : Matrix (Fin r) (Fin n) ℝ}
    (hProj : Proj * Projᵀ = 1) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    (hle : LinearMap.range S.toEuclideanLin ≤ LinearMap.range (Projᵀ).toEuclideanLin) :
    Projᵀ * (Proj * S * Projᵀ) * Proj = S := by
  have hPS : Projᵀ * Proj * S = S := Matrix.toEuclideanLin.injective <| LinearMap.ext fun x ↦ by
    have h1 := proj_id_on_range hProj (hle ⟨x, rfl⟩); rwa [← toEuclideanLin_mul_apply] at h1
  have hST : Sᵀ = S := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hS.isHermitian
  have hSP : S * (Projᵀ * Proj) = S := by
    simpa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, hST] using
      congrArg Matrix.transpose hPS
  rw [show Projᵀ * (Proj * S * Projᵀ) * Proj = (Projᵀ * Proj * S) * (Projᵀ * Proj) by
    simp only [Matrix.mul_assoc], hPS, hSP]
private lemma posDef_proj_psd {r n : ℕ} {Proj : Matrix (Fin r) (Fin n) ℝ}
    (hProj : Proj * Projᵀ = 1) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    (hle : LinearMap.range (Projᵀ).toEuclideanLin ≤ LinearMap.range S.toEuclideanLin) :
    (Proj * S * Projᵀ).PosDef := by
  have hpsd : (Proj * S * Projᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.mul_mul_conjTranspose_same Proj
  rw [hpsd.posDef_iff_mulVec_injective]; intro y₁ y₂ hy; set y : Fin r → ℝ := y₁ - y₂
  have hy0 : (Proj * S * Projᵀ) *ᵥ y = 0 := by simp only [y, Matrix.mulVec_sub, hy, sub_self]
  have hdot0 : star (Projᵀ *ᵥ y) ⬝ᵥ (S *ᵥ (Projᵀ *ᵥ y)) = 0 := by
    rw [star_trivial]; calc (Projᵀ *ᵥ y) ⬝ᵥ (S *ᵥ (Projᵀ *ᵥ y))
        = (y ᵥ* Proj) ⬝ᵥ (S *ᵥ (Projᵀ *ᵥ y)) := by rw [Matrix.mulVec_transpose]
      _ = y ⬝ᵥ (Proj *ᵥ (S *ᵥ (Projᵀ *ᵥ y))) := (Matrix.dotProduct_mulVec _ _ _).symm
      _ = 0 := by rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hy0, dotProduct_zero]
  have hSy0 : S *ᵥ (Projᵀ *ᵥ y) = 0 := hS.dotProduct_mulVec_zero_iff.mp hdot0
  set w : EuclideanSpace ℝ (Fin n) := (Projᵀ).toEuclideanLin (WithLp.toLp 2 y)
  rcases hle ⟨WithLp.toLp 2 y, rfl⟩ with ⟨z, hzw⟩
  have hnorm0 : ⟪w, w⟫ = 0 := by
    change ⟪w, (Projᵀ).toEuclideanLin (WithLp.toLp 2 y)⟫ = 0
    rw [← hzw, inner_toEuclideanLin_symm hS.isHermitian,
      show S.toEuclideanLin w = 0 by simp [w, hSy0], inner_zero_left]
  have hPy0 : Projᵀ *ᵥ y = 0 := by
    simpa [w] using congrArg WithLp.ofLp (inner_self_eq_zero.mp hnorm0)
  exact sub_eq_zero.mp <| show y = 0 from by
    rw [← Matrix.one_mulVec y, ← hProj, ← Matrix.mulVec_mulVec, hPy0, Matrix.mulVec_zero]
/-- Invariance of normalized total variation distance under projection onto a common
`r`-dimensional orthonormal basis `Proj` of `Range(S₁) = Range(S₂)` when `μ₂ - μ₁ ∈ Range(S₁)`,
together with positive definiteness of `Proj * S₁ * Projᵀ` and `Proj * S₂ * Projᵀ`. -/
theorem probTVDist_multivariateGaussian_subspace_proj_eq {r n : ℕ}
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin n)) {S₁ S₂ : Matrix (Fin n) (Fin n) ℝ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) {Proj : Matrix (Fin r) (Fin n) ℝ}
    (hProj : Proj * Projᵀ = 1)
    (hrange₁ : LinearMap.range (Projᵀ).toEuclideanLin = LinearMap.range S₁.toEuclideanLin)
    (hrange₂ : LinearMap.range S₁.toEuclideanLin = LinearMap.range S₂.toEuclideanLin)
    (hμ : μ₂ - μ₁ ∈ LinearMap.range S₁.toEuclideanLin) :
    (Proj * S₁ * Projᵀ).PosDef ∧ (Proj * S₂ * Projᵀ).PosDef ∧
      probTVDist (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂) =
        probTVDist (multivariateGaussian (Proj.toEuclideanLin μ₁) (Proj * S₁ * Projᵀ))
          (multivariateGaussian (Proj.toEuclideanLin μ₂) (Proj * S₂ * Projᵀ)) := by
  have hpd₁ := posDef_proj_psd hProj hS₁ hrange₁.le
  have hpd₂ := posDef_proj_psd hProj hS₂ (hrange₁.trans hrange₂).le
  refine ⟨hpd₁, hpd₂, le_antisymm ?_ ?_⟩
  · set b := μ₁ - (Projᵀ * Proj).toEuclideanLin μ₁
    let g := fun y : EuclideanSpace ℝ (Fin r) ↦ (Projᵀ).toEuclideanLin y + b
    have hmap₁ : (multivariateGaussian (Proj.toEuclideanLin μ₁) (Proj * S₁ * Projᵀ)).map g =
        multivariateGaussian μ₁ S₁ := by
      rw [multivariateGaussian_affine_map _ hpd₁.posSemidef Projᵀ b,
        ← toEuclideanLin_mul_apply Projᵀ Proj μ₁, Matrix.transpose_transpose,
        proj_mul_psd_eq_self hProj hS₁ hrange₁.ge]; simp [b]
    have hmap₂ : (multivariateGaussian (Proj.toEuclideanLin μ₂) (Proj * S₂ * Projᵀ)).map g =
        multivariateGaussian μ₂ S₂ := by
      rw [multivariateGaussian_affine_map _ hpd₂.posSemidef Projᵀ b, Matrix.transpose_transpose,
        proj_mul_psd_eq_self hProj hS₂ (hrange₁.trans hrange₂).ge]
      congr 1; have hdiff := proj_id_on_range hProj (hrange₁.symm ▸ hμ); rw [map_sub] at hdiff
      rw [← toEuclideanLin_mul_apply, sub_eq_iff_eq_add.mp hdiff]; dsimp [b]; abel
    rw [← hmap₁, ← hmap₂]; exact probTVDist_map_le _ _ (measurable_toEuclideanLin_add Projᵀ b)
  · rw [← add_zero (Proj.toEuclideanLin μ₁), ← add_zero (Proj.toEuclideanLin μ₂),
      ← multivariateGaussian_affine_map μ₁ hS₁ Proj 0,
      ← multivariateGaussian_affine_map μ₂ hS₂ Proj 0]
    exact probTVDist_map_le _ _ (measurable_toEuclideanLin_add Proj 0)
private lemma exists_orthonormal_proj_matrix {n : ℕ}
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    ∃ Proj : Matrix (Fin (Module.finrank ℝ V)) (Fin n) ℝ,
      Proj * Projᵀ = 1 ∧ LinearMap.range (Projᵀ).toEuclideanLin = V := by
  let r := Module.finrank ℝ V; let b := stdOrthonormalBasis ℝ V
  let Proj : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun i j ↦ (b i : EuclideanSpace ℝ (Fin n)) j
  refine ⟨Proj, ?_, le_antisymm ?_ ?_⟩
  · ext i k; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Proj]
    have horr : ⟪(b i : EuclideanSpace ℝ (Fin n)), (b k : EuclideanSpace ℝ (Fin n))⟫ =
        if i = k then 1 else 0 := by
      rw [← Submodule.coe_inner, orthonormal_iff_ite.mp b.orthonormal i k]
    rw [PiLp.inner_apply] at horr; simpa [sq, mul_comm, Matrix.of_apply] using horr
  · rintro x ⟨y, rfl⟩
    rw [show (Projᵀ).toEuclideanLin y = ∑ i : Fin r, y.ofLp i • (b i : EuclideanSpace ℝ (Fin n))
      by ext j; simp [Matrix.mulVec, dotProduct, Proj, mul_comm]]
    exact Submodule.sum_mem V fun i _ ↦ V.smul_mem (y.ofLp i) (b i).2
  · intro x hx; refine ⟨WithLp.toLp 2 fun i ↦ ⟪b i, (⟨x, hx⟩ : V)⟫, ?_⟩
    have hcoe := congrArg (Submodule.subtype V) (b.sum_repr ⟨x, hx⟩)
    simp only [map_sum, LinearMap.map_smul, Submodule.subtype_apply,
      OrthonormalBasis.repr_apply_apply] at hcoe
    ext j; rw [show ((Projᵀ).toEuclideanLin (WithLp.toLp 2 fun i ↦
        ⟪b i, (⟨x, hx⟩ : V)⟫)).ofLp j =
      (∑ i : Fin r, ⟪b i, (⟨x, hx⟩ : V)⟫ • (b i : EuclideanSpace ℝ (Fin n))).ofLp j by
      simp [Matrix.mulVec, dotProduct, Proj, mul_comm], hcoe]
private lemma probTVDist_eq_one_of_not_subset_affineRange {n : ℕ}
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin n)) {S₁ S₂ : Matrix (Fin n) (Fin n) ℝ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef)
    (hnot : ¬ ((AffineSubspace.mk' μ₁ (LinearMap.range S₁.toEuclideanLin) :
        Set (EuclideanSpace ℝ (Fin n))) ⊆
      (AffineSubspace.mk' μ₂ (LinearMap.range S₂.toEuclideanLin) :
        Set (EuclideanSpace ℝ (Fin n))))) :
    probTVDist (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂) = 1 := by
  let E := EuclideanSpace ℝ (Fin n); let V₁ := LinearMap.range S₁.toEuclideanLin
  let A₂ := AffineSubspace.mk' μ₂ (LinearMap.range S₂.toEuclideanLin)
  have hA₂_meas : MeasurableSet (A₂ : Set E) :=
    (AffineSubspace.isClosed_of_finiteDimensional A₂).measurableSet
  obtain ⟨Proj, hProj, hrange⟩ := exists_orthonormal_proj_matrix V₁
  have hS₁'_pd := posDef_proj_psd hProj hS₁ hrange.le
  let φ : EuclideanSpace ℝ (Fin (Module.finrank ℝ V₁)) →ᵃ[ℝ] E :=
    (Projᵀ).toEuclideanLin.toAffineMap + AffineMap.const ℝ _ μ₁
  have hφ_eq : (φ : _ → E) = fun y ↦ (Projᵀ).toEuclideanLin y + μ₁ := rfl
  have hmap : (multivariateGaussian 0 (Proj * S₁ * Projᵀ)).map φ = multivariateGaussian μ₁ S₁ := by
    rw [hφ_eq, multivariateGaussian_affine_map 0 hS₁'_pd.posSemidef Projᵀ μ₁, map_zero, zero_add,
      Matrix.transpose_transpose, proj_mul_psd_eq_self hProj hS₁ hrange.ge]
  have hcomap_ne_top : A₂.comap φ ≠ ⊤ := fun htop ↦ hnot fun x hx ↦ by
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub] at hx
    rcases (hrange ▸ show x - μ₁ ∈ V₁ from hx) with ⟨y, hy⟩
    have hm : y ∈ (A₂.comap φ : Set _) := by rw [htop]; trivial
    rw [AffineSubspace.coe_comap, Set.mem_preimage, hφ_eq] at hm
    dsimp at hm; rwa [hy, sub_add_cancel] at hm
  have hP₁_zero : (multivariateGaussian μ₁ S₁) (A₂ : Set E) = 0 := by
    rw [← hmap, Measure.map_apply (hφ_eq ▸ measurable_toEuclideanLin_add Projᵀ μ₁) hA₂_meas,
      TauCeti.Probability.multivariateGaussian_eq_withDensity hS₁'_pd 0]
    refine withDensity_absolutelyContinuous _ _ ?_; rw [← AffineSubspace.coe_comap]
    exact Measure.addHaar_affineSubspace volume (A₂.comap φ) hcomap_ne_top
  have hP₂_real : (multivariateGaussian μ₂ S₂).real (A₂ : Set E) = 1 := by
    have hc : (multivariateGaussian μ₂ S₂) (A₂ : Set E)ᶜ = 0 :=
      ae_iff.mp (multivariateGaussian_mem_affineRange_ae μ₂ hS₂)
    simpa [Measure.real, hc] using measureReal_add_measureReal_compl
      (μ := multivariateGaussian μ₂ S₂) hA₂_meas
  apply le_antisymm (probTVDist_le_one _ _); rw [probTVDist_eq_iSup_abs]
  have hbdd : BddAbove (Set.range fun B : {B : Set E // MeasurableSet B} ↦
      |(multivariateGaussian μ₁ S₁).real B.1 - (multivariateGaussian μ₂ S₂).real B.1|) :=
    ⟨2, fun _ ⟨B, hB⟩ ↦ hB ▸ by
      have h1 : ∀ (M : Measure E) [IsProbabilityMeasure M], 0 ≤ M.real B.1 ∧ M.real B.1 ≤ 1 :=
        fun M _ ↦ ⟨measureReal_nonneg,
          by simpa only [probReal_univ] using measureReal_mono (μ := M) (subset_univ _)⟩
      rw [abs_le]; constructor <;>
        linarith [h1 (multivariateGaussian μ₁ S₁), h1 (multivariateGaussian μ₂ S₂)]⟩
  simpa only [show (multivariateGaussian μ₁ S₁).real (A₂ : Set E) = 0 by
    simp [Measure.real, hP₁_zero], hP₂_real, zero_sub, abs_neg, abs_one] using
    le_ciSup hbdd ⟨A₂, hA₂_meas⟩
/-- If two positive-semidefinite multivariate Gaussians `N(μ₁, S₁)` and `N(μ₂, S₂)` have distinct
affine supports `μ₁ + Range(S₁) ≠ μ₂ + Range(S₂)`, their normalized total variation distance
equals `1`. -/
theorem probTVDist_multivariateGaussian_eq_one_of_affineRange_ne {n : ℕ}
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin n)) {S₁ S₂ : Matrix (Fin n) (Fin n) ℝ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef)
    (hne : (AffineSubspace.mk' μ₁ (LinearMap.range S₁.toEuclideanLin) :
        Set (EuclideanSpace ℝ (Fin n))) ≠
      (AffineSubspace.mk' μ₂ (LinearMap.range S₂.toEuclideanLin) :
        Set (EuclideanSpace ℝ (Fin n)))) :
    probTVDist (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂) = 1 := by
  by_cases hsub₁ : (AffineSubspace.mk' μ₁ (LinearMap.range S₁.toEuclideanLin) :
      Set (EuclideanSpace ℝ (Fin n))) ⊆
    (AffineSubspace.mk' μ₂ (LinearMap.range S₂.toEuclideanLin) : Set (EuclideanSpace ℝ (Fin n)))
  · rw [probTVDist_comm]; exact probTVDist_eq_one_of_not_subset_affineRange μ₂ μ₁ hS₂ hS₁
      fun hsub₂ ↦ hne (Set.Subset.antisymm hsub₁ hsub₂)
  · exact probTVDist_eq_one_of_not_subset_affineRange μ₁ μ₂ hS₁ hS₂ hsub₁
/-- If `S₁.rank ≠ S₂.rank` for positive-semidefinite `S₁, S₂`, then
`probTVDist (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂) = 1`. -/
theorem probTVDist_multivariateGaussian_eq_one_of_rank_ne {n : ℕ}
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin n)) {S₁ S₂ : Matrix (Fin n) (Fin n) ℝ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) (hrank : S₁.rank ≠ S₂.rank) :
    probTVDist (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂) = 1 := by
  refine probTVDist_multivariateGaussian_eq_one_of_affineRange_ne μ₁ μ₂ hS₁ hS₂ fun heq ↦ hrank ?_
  have hdir : LinearMap.range S₁.toEuclideanLin = LinearMap.range S₂.toEuclideanLin := by
    simpa [AffineSubspace.direction_mk'] using
      congrArg AffineSubspace.direction (SetLike.coe_injective heq)
  simp only [Matrix.rank_eq_finrank_range_toEuclideanLin]; rw [hdir]
/-- Parameter identifiability for positive-semidefinite multivariate Gaussians: equality of
measures holds if and only if both means and covariances coincide. -/
theorem multivariateGaussian_eq_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ₁ μ₂ : EuclideanSpace ℝ ι} {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) :
    multivariateGaussian μ₁ S₁ = multivariateGaussian μ₂ S₂ ↔ μ₁ = μ₂ ∧ S₁ = S₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hμ, hS⟩ ↦ by rw [hμ, hS]⟩
  refine ⟨by rw [← integral_id_multivariateGaussian (μ := μ₁) (S := S₁),
    ← integral_id_multivariateGaussian (μ := μ₂) (S := S₂), h], Matrix.ext fun i j ↦ ?_⟩
  rw [← covariance_eval_multivariateGaussian (μ := μ₁) hS₁ i j,
    ← covariance_eval_multivariateGaussian (μ := μ₂) hS₂ i j, h]
end PSDAffineSupport

/-! ### 2. Algorithmic Gram–Schmidt PSD Support Reduction in `RealRAMProg` -/
section GramSchmidtRealRAM
/-- Output of the `O(n^3)` Gram–Schmidt positive-semidefinite support reduction: either an exact
total variation distance `v ∈ {0, 1}` or reduced full-rank `PosDef` parameters in dimension
`1 ≤ r ≤ n` with strictly positive total variation distance. -/
inductive PSDReduceResult (n : ℕ) : Type
  | exactVal (v : ℝ) : PSDReduceResult n
  | reduced (r : ℕ) (μ₁' μ₂' : Fin r → ℝ) (S₁' S₂' : Matrix (Fin r) (Fin r) ℝ) : PSDReduceResult n
private lemma bind_op1 {α β : Type*} (o : UnaryOp) (x : ℝ) (k : ℝ → RealRAMProg α)
    (f : α → RealRAMProg β) : (RealRAMProg.op1 o x k).bind f = .op1 o x fun r ↦ (k r).bind f := rfl
private lemma bind_op2 {α β : Type*} (o : BinaryOp) (x y : ℝ) (k : ℝ → RealRAMProg α)
    (f : α → RealRAMProg β) :
    (RealRAMProg.op2 o x y k).bind f = .op2 o x y fun r ↦ (k r).bind f := rfl
private lemma bind_diag {α β : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (k : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ → RealRAMProg α) (f : α → RealRAMProg β) :
    (RealRAMProg.diag A hA k).bind f = .diag A hA fun r ↦ (k r).bind f := rfl
private lemma map_eq_bind {α β : Type*} (g : α → β) (p : RealRAMProg α) :
    p.map g = p.bind fun a ↦ .pure (g a) := rfl
private lemma ac_op1 {α : Type*} (o : UnaryOp) (x : ℝ) (k : ℝ → RealRAMProg α) :
    (RealRAMProg.op1 o x k).arithCost = 1 + (k (evalUnaryOp o x)).arithCost := rfl
private lemma ac_op2 {α : Type*} (o : BinaryOp) (x y : ℝ) (k : ℝ → RealRAMProg α) :
    (RealRAMProg.op2 o x y k).arithCost = 1 + (k (evalBinaryOp o x y)).arithCost := rfl
private lemma dg_diag {α : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (k : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ → RealRAMProg α) :
    (RealRAMProg.diag A hA k).diagSizes = n :: (k (exactEigenData A hA)).diagSizes := rfl
private lemma rd_op2 {α : Type*} (o : BinaryOp) (x y : ℝ) (k : ℝ → RealRAMProg α) :
    (RealRAMProg.op2 o x y k).runDet = (k (evalBinaryOp o x y)).runDet := rfl
private lemma rd_diag {α : Type*} (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (k : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ → RealRAMProg α) :
    (RealRAMProg.diag A hA k).runDet = (k (exactEigenData A hA)).runDet := rfl
private lemma evB_mul (x y : ℝ) : evalBinaryOp .mul x y = x * y := rfl
private lemma evB_div (x y : ℝ) : evalBinaryOp .div x y = x / y := rfl
private lemma evB_lt (x y : ℝ) : evalBinaryOp .lt x y = if x < y then 1 else 0 := rfl
private def IsDetCost {α : Type*} (D : List ℕ) (C : ℕ) (p : RealRAMProg α) : Prop :=
  p.IsDeterministic ∧ p.diagSizes = D ∧ p.arithCost ≤ C
private abbrev IsDetPureCost {α : Type*} (C : ℕ) (p : RealRAMProg α) : Prop := IsDetCost [] C p
private lemma isDetPure_pure {α : Type*} (a : α) :
    IsDetPureCost 0 (.pure a) := ⟨trivial, rfl, le_rfl⟩
private lemma IsDetCost.mono {α : Type*} {D : List ℕ} {C₁ C₂ : ℕ} {p : RealRAMProg α}
    (hp : IsDetCost D C₁ p) (h : C₁ ≤ C₂) : IsDetCost D C₂ p := ⟨hp.1, hp.2.1, hp.2.2.trans h⟩
private lemma IsDetCost.bind {α β : Type*} {D₁ D₂ : List ℕ} {C₁ C₂ : ℕ} {p : RealRAMProg α}
    {f : α → RealRAMProg β} (hp : IsDetCost D₁ C₁ p) (hf : IsDetCost D₂ C₂ (f p.runDet)) :
    IsDetCost (D₁ ++ D₂) (C₁ + C₂) (p.bind f) := by
  induction p generalizing D₁ C₁ with
  | pure _ =>
      obtain ⟨_, hsz, _⟩ := hp; subst hsz; exact ⟨hf.1, hf.2.1, Nat.le_add_left_of_le hf.2.2⟩
  | op1 o x k ih =>
      obtain ⟨h1, h2, h3⟩ := ih _ ⟨hp.1, hp.2.1, le_rfl⟩ hf; have hhp := hp.2.2; rw [ac_op1] at hhp
      rw [bind_op1]; exact ⟨h1, h2, by rw [ac_op1]; omega⟩
  | op2 o x y k ih =>
      obtain ⟨h1, h2, h3⟩ := ih _ ⟨hp.1, hp.2.1, le_rfl⟩ hf; have hhp := hp.2.2; rw [ac_op2] at hhp
      rw [bind_op2]; exact ⟨h1, h2, by rw [ac_op2]; omega⟩
  | diag _ _ _ ih =>
      rcases D₁ with _ | ⟨d, ds⟩
      · exact False.elim (List.cons_ne_nil _ _ hp.2.1)
      · obtain ⟨h1, h2, h3⟩ := ih _ ⟨hp.1, (List.cons.inj hp.2.1).2, hp.2.2⟩ hf; rw [bind_diag]
        have hdn : _ = d := (List.cons.inj hp.2.1).1
        refine ⟨h1, ?_, h3⟩; rw [dg_diag, h2, hdn]; rfl
  | bernoulli _ _ _ => exact False.elim hp.1
private lemma IsDetCost.map {α β : Type*} {D : List ℕ} {C : ℕ} {p : RealRAMProg α}
    (hp : IsDetCost D C p) (g : α → β) : IsDetCost D C (p.map g) := by
  rw [map_eq_bind]; simpa using hp.bind (f := fun a ↦ .pure (g a)) (isDetPure_pure (g p.runDet))
private lemma IsDetCost.diag {α : Type*} {n : ℕ} {D : List ℕ} {C : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {hA : A.IsHermitian}
    {k : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ → RealRAMProg α}
    (hk : IsDetCost D C (k (exactEigenData A hA))) : IsDetCost (n :: D) C (.diag A hA k) :=
  ⟨hk.1, congrArg (n :: ·) hk.2.1, hk.2.2⟩
private lemma IsDetCost.ite {α : Type*} {D : List ℕ} {C : ℕ} (c : Prop) [Decidable c]
    {t e : RealRAMProg α} (ht : c → IsDetCost D C t) (he : ¬ c → IsDetCost D C e) :
    IsDetCost D C (if c then t else e) := by by_cases h : c <;> simp [h, ht, he]
private lemma isDetPure_op2 {α : Type*} {C : ℕ} (op : BinaryOp) (x y : ℝ)
    {k : ℝ → RealRAMProg α} (hk : IsDetPureCost C (k (evalBinaryOp op x y))) :
    IsDetPureCost (C + 1) (.op2 op x y k) :=
  ⟨hk.1, hk.2.1, by change 1 + (k _).arithCost ≤ C + 1; have := hk.2.2; omega⟩
private lemma runDet_map {α β : Type*} {p : RealRAMProg α} (hp : p.IsDeterministic) (g : α → β) :
    (p.map g).runDet = g p.runDet := RealRAMProg.runDet_bind hp fun a ↦ .pure (g a)
private def finTabProg {α : Type*} : (m : ℕ) → (Fin m → RealRAMProg α) → RealRAMProg (Fin m → α)
  | 0, _ => .pure Fin.elim0
  | m + 1, f => (f 0).bind fun a₀ ↦ (finTabProg m (fun i ↦ f i.succ)).map (Fin.cons a₀)
private lemma finTabProg_spec {α : Type*} (m : ℕ) (f : Fin m → RealRAMProg α) (C : ℕ)
    (hf : ∀ i, IsDetPureCost C (f i)) :
    IsDetPureCost (m * C) (finTabProg m f) ∧ (finTabProg m f).runDet = fun i ↦ (f i).runDet := by
  induction m with
  | zero => exact ⟨(isDetPure_pure _).mono (by simp), funext fun i ↦ Fin.elim0 i⟩
  | succ m ih =>
      obtain ⟨hc, hr⟩ := ih _ fun i ↦ hf i.succ; have h0 := hf 0
      refine ⟨(h0.bind (hc.map _)).mono (by lia), ?_⟩; dsimp [finTabProg]
      rw [RealRAMProg.runDet_bind h0.1, runDet_map hc.1, hr]
      exact funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
private def finSumProg : (m : ℕ) → (Fin m → RealRAMProg ℝ) → RealRAMProg ℝ
  | 0, _ => .pure 0
  | m + 1, f =>
      (f 0).bind fun x₀ ↦ (finSumProg m (fun i ↦ f i.succ)).bind fun s ↦ .op2 .add x₀ s .pure
private lemma finSumProg_spec (m : ℕ) (f : Fin m → RealRAMProg ℝ) (C : ℕ)
    (hf : ∀ i, IsDetPureCost C (f i)) :
    IsDetPureCost (m * (C + 1)) (finSumProg m f) ∧
      (finSumProg m f).runDet = ∑ i : Fin m, (f i).runDet := by
  induction m with
  | zero => exact ⟨(isDetPure_pure (0 : ℝ)).mono (by simp), by simp [finSumProg]⟩
  | succ m ih =>
      obtain ⟨hc, hr⟩ := ih _ fun i ↦ hf i.succ; have h0 := hf 0
      refine ⟨(h0.bind (hc.bind (isDetPure_op2 .add _ _ (isDetPure_pure _)))).mono (by lia), ?_⟩
      dsimp [finSumProg]
      rw [RealRAMProg.runDet_bind h0.1, RealRAMProg.runDet_bind hc.1, hr, Fin.sum_univ_succ]; rfl
private def finAllProg : (m : ℕ) → (Fin m → RealRAMProg Bool) → RealRAMProg Bool
  | 0, _ => .pure true
  | m + 1, f => (f 0).bind fun b₀ ↦ if b₀ then finAllProg m (fun i ↦ f i.succ) else .pure false
private lemma finAllProg_spec (m : ℕ) (f : Fin m → RealRAMProg Bool) (C : ℕ)
    (hf : ∀ i, IsDetPureCost C (f i)) :
    IsDetPureCost (m * C) (finAllProg m f) ∧
      ((finAllProg m f).runDet = true ↔ ∀ i : Fin m, (f i).runDet = true) := by
  induction m with
  | zero => exact ⟨(isDetPure_pure true).mono (by simp), ⟨fun _ i ↦ Fin.elim0 i, fun _ ↦ rfl⟩⟩
  | succ m ih =>
      obtain ⟨hc, hr⟩ := ih _ fun i ↦ hf i.succ; have h0 := hf 0
      refine ⟨(h0.bind (IsDetCost.ite _ (fun _ ↦ hc) fun _ ↦ (isDetPure_pure _).mono
        (Nat.zero_le _))).mono (by lia), ?_⟩
      dsimp [finAllProg]; rw [RealRAMProg.runDet_bind h0.1, Fin.forall_fin_succ]
      cases (f 0).runDet <;> simp [hr]
private def vecSubProg (n : ℕ) (u v : Fin n → ℝ) : RealRAMProg (Fin n → ℝ) :=
  finTabProg n fun i ↦ .op2 .sub (u i) (v i) .pure
private lemma vecSubProg_spec (n : ℕ) (u v : Fin n → ℝ) :
    IsDetPureCost n (vecSubProg n u v) ∧ (vecSubProg n u v).runDet = u - v :=
  let h := finTabProg_spec n (fun i ↦ .op2 .sub (u i) (v i) .pure) 1 fun _ ↦ ⟨trivial, rfl, le_rfl⟩
  ⟨h.1.mono (by omega), h.2⟩
private def vecScaleProg (n : ℕ) (c : ℝ) (u : Fin n → ℝ) : RealRAMProg (Fin n → ℝ) :=
  finTabProg n fun i ↦ .op2 .mul c (u i) .pure
private lemma vecScaleProg_spec (n : ℕ) (c : ℝ) (u : Fin n → ℝ) :
    IsDetPureCost n (vecScaleProg n c u) ∧ (vecScaleProg n c u).runDet = c • u :=
  let h := finTabProg_spec n (fun i ↦ .op2 .mul c (u i) .pure) 1 fun _ ↦ ⟨trivial, rfl, le_rfl⟩
  ⟨h.1.mono (by omega), h.2⟩
private def dotProdProg (n : ℕ) (u v : Fin n → ℝ) : RealRAMProg ℝ :=
  finSumProg n fun i ↦ .op2 .mul (u i) (v i) .pure
private lemma dotProdProg_spec (n : ℕ) (u v : Fin n → ℝ) :
    IsDetPureCost (2 * n) (dotProdProg n u v) ∧ (dotProdProg n u v).runDet = u ⬝ᵥ v :=
  let h := finSumProg_spec n (fun i ↦ .op2 .mul (u i) (v i) .pure) 1 fun _ ↦ ⟨trivial, rfl, le_rfl⟩
  ⟨h.1.mono (by omega), h.2⟩
private def vecNormProg (n : ℕ) (u : Fin n → ℝ) : RealRAMProg ℝ :=
  (dotProdProg n u u).bind fun s ↦ .op1 .sqrt s .pure
private lemma vecNormProg_spec (n : ℕ) (u : Fin n → ℝ) :
    IsDetPureCost (2 * n + 1) (vecNormProg n u) ∧ (vecNormProg n u).runDet = ‖WithLp.toLp 2 u‖ := by
  obtain ⟨hc, hr⟩ := dotProdProg_spec n u u; refine ⟨hc.bind ⟨trivial, rfl, le_rfl⟩, ?_⟩
  dsimp [vecNormProg]; rw [RealRAMProg.runDet_bind hc.1, hr]
  change √(u ⬝ᵥ u) = ‖WithLp.toLp 2 u‖; rw [EuclideanSpace.norm_eq]; congr 1; simp [dotProduct, sq]
private def realEqProg (x y : ℝ) : RealRAMProg Bool :=
  .op2 .lt x y fun c₁ ↦ .op2 .lt y x fun c₂ ↦ .pure (decide (c₁ = 0 ∧ c₂ = 0))
private lemma realEqProg_spec (x y : ℝ) :
    IsDetPureCost 2 (realEqProg x y) ∧ ((realEqProg x y).runDet = true ↔ x = y) := by
  refine ⟨⟨trivial, rfl, le_rfl⟩, ?_⟩
  change (RealRAMProg.op2 .lt x y fun c₁ ↦ .op2 .lt y x fun c₂ ↦
    .pure (decide (c₁ = 0 ∧ c₂ = 0))).runDet = true ↔ x = y
  rw [rd_op2, evB_lt]; by_cases h1 : x < y
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h), rd_op2, evB_lt, RealRAMProg.runDet_pure]
    split_ifs <;> simp [h1.ne]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), rd_op2, evB_lt, RealRAMProg.runDet_pure]
    by_cases h2 : y < x
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h2 h)]; simp [h2.ne']
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]; simp only [and_self, decide_true, true_iff]
      linarith
private def vecEqProg (r : ℕ) (u v : Fin r → ℝ) : RealRAMProg Bool :=
  finAllProg r fun i ↦ realEqProg (u i) (v i)
private lemma vecEqProg_spec (r : ℕ) (u v : Fin r → ℝ) :
    IsDetPureCost (2 * r) (vecEqProg r u v) ∧ ((vecEqProg r u v).runDet = true ↔ u = v) :=
  let ⟨hc, hr⟩ := finAllProg_spec r (fun i ↦ realEqProg (u i) (v i)) 2 fun _ ↦
    (realEqProg_spec _ _).1
  ⟨hc.mono (by omega),
    hr.trans ((forall_congr' fun _ ↦ (realEqProg_spec _ _).2).trans funext_iff.symm)⟩
private def matEqProg (r : ℕ) (A B : Matrix (Fin r) (Fin r) ℝ) : RealRAMProg Bool :=
  finAllProg r fun i ↦ vecEqProg r (A i) (B i)
private lemma matEqProg_spec (r : ℕ) (A B : Matrix (Fin r) (Fin r) ℝ) :
    IsDetPureCost (2 * r ^ 2) (matEqProg r A B) ∧ ((matEqProg r A B).runDet = true ↔ A = B) :=
  let ⟨hc, hr⟩ := finAllProg_spec r (fun i ↦ vecEqProg r (A i) (B i)) (2 * r) fun i ↦
    (vecEqProg_spec r (A i) (B i)).1
  ⟨hc.mono (by nlinarith), hr.trans ⟨fun h ↦ Matrix.ext fun i j ↦
    congrFun ((vecEqProg_spec r (A i) (B i)).2.mp (h i)) j,
    fun h i ↦ (vecEqProg_spec r (A i) (B i)).2.mpr (h ▸ rfl)⟩⟩
private def matVecProg (r n : ℕ) (M : Matrix (Fin r) (Fin n) ℝ) (v : Fin n → ℝ) :
    RealRAMProg (Fin r → ℝ) := finTabProg r fun i ↦ dotProdProg n (M i) v
private lemma matVecProg_spec (r n : ℕ) (M : Matrix (Fin r) (Fin n) ℝ) (v : Fin n → ℝ) :
    IsDetPureCost (2 * r * n) (matVecProg r n M v) ∧ (matVecProg r n M v).runDet = M *ᵥ v :=
  let ⟨hc, hr⟩ := finTabProg_spec r (fun i ↦ dotProdProg n (M i) v) (2 * n) fun i ↦
    (dotProdProg_spec n (M i) v).1
  ⟨hc.mono (by nlinarith), hr.trans (funext fun i ↦ (dotProdProg_spec n (M i) v).2)⟩
private def matMulProg (a b c : ℕ) (A : Matrix (Fin a) (Fin b) ℝ)
    (B : Matrix (Fin b) (Fin c) ℝ) : RealRAMProg (Matrix (Fin a) (Fin c) ℝ) :=
  (finTabProg a fun i ↦ finTabProg c fun j ↦ dotProdProg b (A i) (fun k ↦ B k j)).map Matrix.of
private lemma matMulProg_spec (a b c : ℕ) (A : Matrix (Fin a) (Fin b) ℝ)
    (B : Matrix (Fin b) (Fin c) ℝ) :
    IsDetPureCost (2 * a * b * c) (matMulProg a b c A B) ∧
      (matMulProg a b c A B).runDet = A * B := by
  have hrow := fun i : Fin a ↦ finTabProg_spec c (fun j ↦ dotProdProg b (A i) (fun k ↦ B k j))
    (2 * b) fun j ↦ (dotProdProg_spec b (A i) (fun k ↦ B k j)).1
  obtain ⟨hc, hr⟩ := finTabProg_spec a (fun i ↦ finTabProg c fun j ↦
    dotProdProg b (A i) (fun k ↦ B k j)) (c * (2 * b)) fun i ↦ (hrow i).1
  refine ⟨(hc.map _).mono (by lia), ?_⟩; dsimp [matMulProg]; rw [runDet_map hc.1, hr]
  ext i j; simp only [Matrix.of_apply, (hrow i).2, (dotProdProg_spec b (A i) (fun k ↦ B k j)).2,
    Matrix.mul_apply, dotProduct]
private def orthProjResProg (n : ℕ) : List (Fin n → ℝ) → (Fin n → ℝ) → RealRAMProg (Fin n → ℝ)
  | [], v => .pure v
  | q :: qs, v => (dotProdProg n q v).bind fun c ↦ (vecScaleProg n c q).bind fun cq ↦
      (vecSubProg n v cq).bind fun v' ↦ orthProjResProg n qs v'
private def IsOrthonormalVecList {n : ℕ} (B : List (Fin n → ℝ)) : Prop :=
  B.Pairwise (fun u w ↦ ⟪WithLp.toLp 2 u, WithLp.toLp 2 w⟫ = 0) ∧ ∀ u ∈ B, ‖WithLp.toLp 2 u‖ = 1
private def vecListSpan {n : ℕ} (B : List (Fin n → ℝ)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ (WithLp.toLp 2 '' {u | u ∈ B})
private lemma orthProjResProg_cost {n : ℕ} (B : List (Fin n → ℝ)) (v : Fin n → ℝ) :
    IsDetPureCost (4 * n * B.length) (orthProjResProg n B v) := by
  induction B generalizing v with
  | nil => exact (isDetPure_pure v).mono (by simp)
  | cons q qs ih =>
      exact ((dotProdProg_spec n q v).1.bind ((vecScaleProg_spec n _ q).1.bind
        ((vecSubProg_spec n v _).1.bind (ih _)))).mono (by simp; lia)
private lemma orthProjResProg_orth {n : ℕ} {B : List (Fin n → ℝ)}
    (hB : IsOrthonormalVecList B) (v : Fin n → ℝ) :
    let res := (orthProjResProg n B v).runDet
    WithLp.toLp 2 v - WithLp.toLp 2 res ∈ vecListSpan B ∧
      ∀ u ∈ B, ⟪WithLp.toLp 2 u, WithLp.toLp 2 res⟫ = 0 := by
  induction B generalizing v with
  | nil => simp [orthProjResProg, vecListSpan]
  | cons q qs ih =>
      obtain ⟨hpair, hnorm⟩ := hB; rw [List.pairwise_cons] at hpair
      have hqs : IsOrthonormalVecList qs := ⟨hpair.2, fun u hu ↦ hnorm u (by simp [hu])⟩
      obtain ⟨hc1, hr1⟩ := dotProdProg_spec n q v; set c := (dotProdProg n q v).runDet
      obtain ⟨hc2, hr2⟩ := vecScaleProg_spec n c q; set cq := (vecScaleProg n c q).runDet
      obtain ⟨hc3, hr3⟩ := vecSubProg_spec n v cq; set v' := (vecSubProg n v cq).runDet
      have hrun : (orthProjResProg n (q :: qs) v).runDet = (orthProjResProg n qs v').runDet := by
        dsimp [orthProjResProg]; rw [RealRAMProg.runDet_bind hc1.1]
        rw [RealRAMProg.runDet_bind hc2.1, RealRAMProg.runDet_bind hc3.1]
      have hv'_eq : WithLp.toLp 2 v' = WithLp.toLp 2 v - (q ⬝ᵥ v) • WithLp.toLp 2 q := by
        ext i; simp [v', cq, c, hr3, hr2, hr1]
      obtain ⟨hspan_qs, horth_qs⟩ := ih hqs v'; set res := (orthProjResProg n qs v').runDet
      refine ⟨?_, ?_⟩
      · rw [hrun, show WithLp.toLp 2 v - WithLp.toLp 2 res =
          (q ⬝ᵥ v) • WithLp.toLp 2 q + (WithLp.toLp 2 v' - WithLp.toLp 2 res) by rw [hv'_eq]; abel]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _
          (Submodule.subset_span ⟨q, List.mem_cons_self, rfl⟩))
          (Submodule.span_mono (Set.image_mono fun _ hu ↦ List.mem_cons_of_mem q hu) hspan_qs)
      · rw [hrun]; intro u hu; rcases List.mem_cons.mp hu with rfl | hu_qs
        · have hq1 : ⟪WithLp.toLp 2 u, WithLp.toLp 2 u⟫ = 1 := by
            rw [real_inner_self_eq_norm_sq, hnorm u List.mem_cons_self, one_pow]
          have hqv' : ⟪WithLp.toLp 2 u, WithLp.toLp 2 v'⟫ = 0 := by
            rw [hv'_eq, inner_sub_right, inner_smul_right, show ⟪WithLp.toLp 2 u, WithLp.toLp 2 v⟫ =
              u ⬝ᵥ v by simp [PiLp.inner_apply, dotProduct, mul_comm], hq1, mul_one, sub_self]
          have hq_perp : ∀ w ∈ vecListSpan qs, ⟪WithLp.toLp 2 u, w⟫ = 0 := fun w hw ↦
            Submodule.span_induction (fun _ ⟨z, hz, hzx⟩ ↦ hzx ▸ hpair.1 z hz) (by simp)
              (fun _ _ _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
              (fun _ _ _ hx ↦ by rw [inner_smul_right, hx, mul_zero]) hw
          have hd0 := hq_perp _ hspan_qs; rwa [inner_sub_right, hqv', zero_sub, neg_eq_zero] at hd0
        · exact horth_qs u hu_qs
private lemma orthProjRes_eq_zero_iff_mem_span {n : ℕ} {B : List (Fin n → ℝ)}
    (hB : IsOrthonormalVecList B) (v : Fin n → ℝ) :
    (orthProjResProg n B v).runDet = 0 ↔ WithLp.toLp 2 v ∈ vecListSpan B := by
  obtain ⟨hdiff, horth⟩ := orthProjResProg_orth hB v; set res := (orthProjResProg n B v).runDet
  refine ⟨fun h0 ↦ by simpa [h0] using hdiff, fun hv_mem ↦ ?_⟩
  have hperp : ∀ w ∈ vecListSpan B, ⟪w, WithLp.toLp 2 res⟫ = 0 := fun w hw ↦
    Submodule.span_induction (fun _ ⟨u, hu, hux⟩ ↦ hux ▸ horth u hu) (by simp)
      (fun _ _ _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
      (fun _ _ _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hw
  simpa using congrArg WithLp.ofLp
    (inner_self_eq_zero.mp (hperp _ (by simpa using Submodule.sub_mem _ hv_mem hdiff)))
private def gsExtendStepProg (n : ℕ) (B : List (Fin n → ℝ)) (v : Fin n → ℝ) :
    RealRAMProg (List (Fin n → ℝ)) :=
  (orthProjResProg n B v).bind fun res ↦ (vecNormProg n res).bind fun nrm ↦
    .op2 .lt 0 nrm fun cmp ↦
      if cmp = 1 then .op2 .div 1 nrm fun invNrm ↦ (vecScaleProg n invNrm res).map (· :: B)
      else .pure B
private lemma gsExtendStepProg_spec {n : ℕ} {B : List (Fin n → ℝ)}
    (hB : IsOrthonormalVecList B) (v : Fin n → ℝ) :
    IsDetPureCost (4 * n * B.length + 3 * n + 3) (gsExtendStepProg n B v) ∧
      IsOrthonormalVecList (gsExtendStepProg n B v).runDet ∧
      vecListSpan (gsExtendStepProg n B v).runDet =
        Submodule.span ℝ (insert (WithLp.toLp 2 v) (WithLp.toLp 2 '' {u | u ∈ B})) := by
  have hc_res := orthProjResProg_cost B v; set res := (orthProjResProg n B v).runDet
  obtain ⟨hc_nrm, hr_nrm⟩ := vecNormProg_spec n res; set nrm := (vecNormProg n res).runDet
  have hc_tail : IsDetPureCost (n + 2) (.op2 .lt 0 nrm fun cmp ↦
      if cmp = 1 then .op2 .div 1 nrm fun invNrm ↦ (vecScaleProg n invNrm res).map (· :: B)
      else .pure B) :=
    isDetPure_op2 .lt 0 nrm (IsDetCost.ite _
      (fun _ ↦ isDetPure_op2 .div 1 nrm ((vecScaleProg_spec n _ res).1.map _))
      (fun _ ↦ (isDetPure_pure B).mono (Nat.zero_le _)))
  refine ⟨(hc_res.bind (hc_nrm.bind hc_tail)).mono (by omega), ?_⟩
  obtain ⟨hdiff, horth⟩ := orthProjResProg_orth hB v
  have hrun_base : (gsExtendStepProg n B v).runDet =
      if 0 < nrm then ((vecScaleProg n (1 / nrm) res).map (· :: B)).runDet else B := by
    dsimp [gsExtendStepProg]
    rw [RealRAMProg.runDet_bind hc_res.1, RealRAMProg.runDet_bind hc_nrm.1]
    change (RealRAMProg.op2 .lt 0 nrm fun cmp ↦
      if cmp = 1 then .op2 .div 1 nrm fun invNrm ↦ (vecScaleProg n invNrm res).map (· :: B)
      else .pure B).runDet = _
    by_cases hp : 0 < nrm <;>
      simp only [hp, rd_op2, evB_lt, ↓reduceIte, zero_ne_one, evB_div, RealRAMProg.runDet_pure]
  rw [hrun_base]; by_cases hpos : 0 < nrm
  · simp only [hpos, ↓reduceIte]; obtain ⟨hc_sc, hr_sc⟩ := vecScaleProg_spec n (1 / nrm) res
    rw [runDet_map hc_sc.1, hr_sc]; set u : Fin n → ℝ := (1 / nrm) • res
    have hu_lp : WithLp.toLp 2 u = (1 / nrm) • WithLp.toLp 2 res := by ext i; rfl
    have hu_norm : ‖WithLp.toLp 2 u‖ = 1 := by
      rw [hu_lp, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hpos), ← hr_nrm,
        one_div_mul_cancel hpos.ne']
    have hu_orth : ∀ w ∈ B, ⟪WithLp.toLp 2 u, WithLp.toLp 2 w⟫ = 0 := fun w hw ↦ by
      rw [hu_lp, inner_smul_left, real_inner_comm, horth w hw, starRingEnd_apply, star_trivial,
        mul_zero]
    refine ⟨⟨List.pairwise_cons.mpr ⟨hu_orth, hB.1⟩, fun w hw ↦ ?_⟩, ?_⟩
    · rcases List.mem_cons.mp hw with rfl | hwB <;> [exact hu_norm; exact hB.2 w hwB]
    · have hset : WithLp.toLp 2 '' {w | w ∈ u :: B} =
          insert (WithLp.toLp 2 u) (WithLp.toLp 2 '' {w | w ∈ B}) := by
        ext x; simp only [Set.mem_image, List.mem_cons, Set.mem_insert_iff]; aesop
      rw [vecListSpan, hset]; apply le_antisymm <;> rw [Submodule.span_le] <;> rintro x (rfl | hxB)
      · have hres_in := Submodule.sub_mem _
          (Submodule.subset_span (Set.mem_insert (WithLp.toLp 2 v) _))
          (Submodule.span_mono (Set.subset_insert (WithLp.toLp 2 v) _) hdiff)
        rw [sub_sub_cancel] at hres_in; rw [hu_lp]; exact Submodule.smul_mem _ _ hres_in
      · exact Submodule.subset_span (Set.mem_insert_of_mem _ hxB)
      · rw [show WithLp.toLp 2 v = (WithLp.toLp 2 v - WithLp.toLp 2 res) + nrm • WithLp.toLp 2 u
          by rw [hu_lp, smul_smul, mul_one_div_cancel hpos.ne', one_smul, sub_add_cancel]]
        exact Submodule.add_mem _ (Submodule.span_mono (Set.subset_insert _ _) hdiff)
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      · exact Submodule.subset_span (Set.mem_insert_of_mem _ hxB)
  · simp only [hpos, ↓reduceIte]
    have hres0 : res = 0 := by simpa using congrArg WithLp.ofLp (norm_eq_zero.mp
      (hr_nrm.symm.trans (le_antisymm (not_lt.mp hpos) (hr_nrm ▸ norm_nonneg _))))
    exact ⟨hB, by rw [vecListSpan, Submodule.span_insert_eq_span
      ((orthProjRes_eq_zero_iff_mem_span hB v).mp hres0)]⟩
private lemma orthonormalVecList_length_le {n : ℕ} {B : List (Fin n → ℝ)}
    (hB : IsOrthonormalVecList B) :
    B.length = Module.finrank ℝ (vecListSpan B) ∧ B.length ≤ n := by
  let f : Fin B.length → EuclideanSpace ℝ (Fin n) := fun i ↦ WithLp.toLp 2 (B.get i)
  have horth_f : Orthonormal ℝ f := by
    rw [orthonormal_iff_ite]; intro i j; by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, f, real_inner_self_eq_norm_sq, hB.2 _ (B.get_mem _),
        one_pow]
    · simp only [hij, ↓reduceIte, f]; rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · exact List.pairwise_iff_get.mp hB.1 i j hlt
      · rw [real_inner_comm]; exact List.pairwise_iff_get.mp hB.1 j i hgt
  have hrange_eq : Set.range f = WithLp.toLp 2 '' {u | u ∈ B} := by
    ext x; simp only [Set.mem_range, Set.mem_image, f]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨B.get i, B.get_mem i, hi⟩,
      fun ⟨u, hu, hux⟩ ↦ let ⟨i, hi⟩ := List.mem_iff_get.mp hu; ⟨i, hi ▸ hux⟩⟩
  have hfinrank : Module.finrank ℝ (vecListSpan B) = B.length := by
    rw [vecListSpan, ← hrange_eq, finrank_span_eq_card horth_f.linearIndependent, Fintype.card_fin]
  exact ⟨hfinrank.symm, hfinrank ▸ (by
    simpa [finrank_euclideanSpace, Fintype.card_fin] using Submodule.finrank_le (vecListSpan B))⟩
private def gramSchmidtListProg (n : ℕ) :
    List (Fin n → ℝ) → List (Fin n → ℝ) → RealRAMProg (List (Fin n → ℝ))
  | [], B => .pure B
  | v :: vs, B => (gsExtendStepProg n B v).bind fun B' ↦ gramSchmidtListProg n vs B'
private lemma gramSchmidtListProg_spec {n : ℕ} (vs B : List (Fin n → ℝ))
    (hB : IsOrthonormalVecList B) :
    IsDetPureCost (vs.length * (4 * n ^ 2 + 3 * n + 3)) (gramSchmidtListProg n vs B) ∧
      IsOrthonormalVecList (gramSchmidtListProg n vs B).runDet ∧
      vecListSpan (gramSchmidtListProg n vs B).runDet = vecListSpan B ⊔ vecListSpan vs := by
  induction vs generalizing B with
  | nil => exact ⟨(isDetPure_pure B).mono (by simp), hB, by simp [gramSchmidtListProg, vecListSpan]⟩
  | cons v vs ih =>
      obtain ⟨hc1, horth1, hspan1⟩ := gsExtendStepProg_spec hB v
      set B' := (gsExtendStepProg n B v).runDet; obtain ⟨hc2, horth2, hspan2⟩ := ih B' horth1
      have hB_len : B.length ≤ n := (orthonormalVecList_length_le hB).2
      have hstep : 4 * n * B.length + 3 * n + 3 ≤ 4 * n ^ 2 + 3 * n + 3 := by nlinarith
      have hrun : (gramSchmidtListProg n (v :: vs) B).runDet =
          (gramSchmidtListProg n vs B').runDet := RealRAMProg.runDet_bind hc1.1 _
      refine ⟨((hc1.mono hstep).bind hc2).mono (by simp; lia), hrun ▸ horth2, ?_⟩
      have hcons_set : WithLp.toLp 2 '' {u | u ∈ v :: vs} =
          insert (WithLp.toLp 2 v) (WithLp.toLp 2 '' {u | u ∈ vs}) := by
        ext x; simp only [Set.mem_image, List.mem_cons, Set.mem_insert_iff]; aesop
      rw [hrun, hspan2, hspan1]; dsimp [vecListSpan]
      rw [hcons_set, Submodule.span_insert, Submodule.span_insert, sup_assoc,
        sup_left_comm (Submodule.span ℝ {WithLp.toLp 2 v})]
private def gramSchmidtColsProg (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) :
    RealRAMProg (List (Fin n → ℝ)) :=
  gramSchmidtListProg n (List.ofFn fun j : Fin n ↦ fun i ↦ S i j) []
private lemma gramSchmidtColsProg_spec (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) :
    let p := gramSchmidtColsProg n S
    IsDetPureCost (n * (4 * n ^ 2 + 3 * n + 3)) p ∧ IsOrthonormalVecList p.runDet ∧
      vecListSpan p.runDet = LinearMap.range S.toEuclideanLin ∧
      p.runDet.length = S.rank ∧ p.runDet.length ≤ n := by
  let cols : List (Fin n → ℝ) := List.ofFn fun j : Fin n ↦ fun i ↦ S i j
  obtain ⟨hc, horth, hspan⟩ := gramSchmidtListProg_spec cols [] ⟨List.Pairwise.nil, by simp⟩
  have hcols_span : vecListSpan cols = LinearMap.range S.toEuclideanLin := by
    apply le_antisymm
    · rw [vecListSpan, Submodule.span_le]; rintro _ ⟨u, hu, rfl⟩
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hu; refine ⟨EuclideanSpace.single j 1, ?_⟩
      ext i; simp [toEuclideanLin_apply_eq]
    · rintro _ ⟨x, rfl⟩
      rw [show S.toEuclideanLin x = ∑ j : Fin n, x.ofLp j • WithLp.toLp 2 (fun i ↦ S i j) by
        ext i; simp [Matrix.mulVec, dotProduct, mul_comm]]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨fun i ↦ S i j, List.mem_ofFn.mpr ⟨j, rfl⟩, rfl⟩)
  have hspan_final : vecListSpan (gramSchmidtColsProg n S).runDet =
      LinearMap.range S.toEuclideanLin := by
    dsimp [gramSchmidtColsProg]; rw [hspan, show vecListSpan ([] : List (Fin n → ℝ)) = ⊥ by
      simp [vecListSpan], bot_sup_eq, hcols_span]
  obtain ⟨hlen_eq, hlen_le⟩ := orthonormalVecList_length_le horth
  exact ⟨hc.mono (by simp [cols]), horth, hspan_final,
    by dsimp [gramSchmidtColsProg] at hspan_final ⊢
       rw [hlen_eq, hspan_final, Matrix.rank_eq_finrank_range_toEuclideanLin], hlen_le⟩
private def listToProjMatrix {n : ℕ} (B : List (Fin n → ℝ)) : Matrix (Fin B.length) (Fin n) ℝ :=
  Matrix.of fun i j ↦ B.get i j
private lemma listToProjMatrix_spec {n : ℕ} {B : List (Fin n → ℝ)} (hB : IsOrthonormalVecList B) :
    (listToProjMatrix B) * (listToProjMatrix B)ᵀ = 1 ∧
      LinearMap.range (listToProjMatrix B)ᵀ.toEuclideanLin = vecListSpan B := by
  refine ⟨?_, le_antisymm ?_ ?_⟩
  · ext i k; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      listToProjMatrix, Matrix.of_apply]
    by_cases hik : i = k
    · subst hik; have hinner : ⟪WithLp.toLp 2 (B.get i), WithLp.toLp 2 (B.get i)⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, hB.2 (B.get i) (B.get_mem i), one_pow]
      rw [PiLp.inner_apply] at hinner; simpa [sq] using hinner
    · simp only [hik, ↓reduceIte]
      have horth_ik : ⟪WithLp.toLp 2 (B.get i), WithLp.toLp 2 (B.get k)⟫ = 0 := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hik) with hlt | hgt
        · exact List.pairwise_iff_get.mp hB.1 i k hlt
        · rw [real_inner_comm]; exact List.pairwise_iff_get.mp hB.1 k i hgt
      rw [PiLp.inner_apply] at horth_ik; simpa [mul_comm] using horth_ik
  · rintro _ ⟨y, rfl⟩
    rw [show (listToProjMatrix B)ᵀ.toEuclideanLin y =
      ∑ i : Fin B.length, y.ofLp i • WithLp.toLp 2 (B.get i) by
      ext j; simp [Matrix.mulVec, dotProduct, listToProjMatrix, mul_comm]]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨B.get i, B.get_mem i, rfl⟩)
  · rw [vecListSpan, Submodule.span_le]; rintro _ ⟨u, hu, rfl⟩
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hu; refine ⟨EuclideanSpace.single i 1, ?_⟩
    ext j; simp [toEuclideanLin_apply_eq, listToProjMatrix]
private def psdProjProg {n r : ℕ} (Proj : Matrix (Fin r) (Fin n) ℝ)
    (μ₁ μ₂ : Fin n → ℝ) (S₁ S₂ : Matrix (Fin n) (Fin n) ℝ) : RealRAMProg (PSDReduceResult n) :=
  (matVecProg r n Proj μ₁).bind fun μ₁' ↦ (matVecProg r n Proj μ₂).bind fun μ₂' ↦
    (matMulProg r n n Proj S₁).bind fun T₁ ↦ (matMulProg r n r T₁ Projᵀ).bind fun S₁' ↦
      (matMulProg r n n Proj S₂).bind fun T₂ ↦ (matMulProg r n r T₂ Projᵀ).bind fun S₂' ↦
        (vecEqProg r μ₁' μ₂').bind fun eqMu ↦ (matEqProg r S₁' S₂').bind fun eqS ↦
          if eqMu && eqS then .pure (.exactVal 0) else .pure (.reduced r μ₁' μ₂' S₁' S₂')
private def PSDOk {n : ℕ} (μ₁ μ₂ : Fin n → ℝ) (S₁ S₂ : Matrix (Fin n) (Fin n) ℝ) :
    PSDReduceResult n → Prop
  | .exactVal v => v = probTVDist (multivariateGaussian (WithLp.toLp 2 μ₁) S₁)
      (multivariateGaussian (WithLp.toLp 2 μ₂) S₂) ∧ (v = 0 ∨ v = 1)
  | .reduced r μ₁' μ₂' S₁' S₂' =>
      1 ≤ r ∧ r ≤ n ∧ S₁'.PosDef ∧ S₂'.PosDef ∧
        0 < probTVDist (multivariateGaussian (WithLp.toLp 2 μ₁') S₁')
          (multivariateGaussian (WithLp.toLp 2 μ₂') S₂') ∧
        probTVDist (multivariateGaussian (WithLp.toLp 2 μ₁') S₁')
            (multivariateGaussian (WithLp.toLp 2 μ₂') S₂') =
          probTVDist (multivariateGaussian (WithLp.toLp 2 μ₁) S₁)
            (multivariateGaussian (WithLp.toLp 2 μ₂) S₂)
private lemma psdProjProg_spec {n : ℕ} {B₁ : List (Fin n → ℝ)}
    (hB₁ : IsOrthonormalVecList B₁) (hr_pos : 1 ≤ B₁.length) (hr_le : B₁.length ≤ n)
    (μ₁ μ₂ : Fin n → ℝ) {S₁ S₂ : Matrix (Fin n) (Fin n) ℝ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef)
    (hspan1 : vecListSpan B₁ = LinearMap.range S₁.toEuclideanLin)
    (hrange_eq : LinearMap.range S₁.toEuclideanLin = LinearMap.range S₂.toEuclideanLin)
    (hmu_mem : WithLp.toLp 2 μ₂ - WithLp.toLp 2 μ₁ ∈ LinearMap.range S₁.toEuclideanLin) :
    let p := psdProjProg (listToProjMatrix B₁) μ₁ μ₂ S₁ S₂
    IsDetPureCost (8 * n ^ 3 + 6 * n ^ 2 + 2 * n) p ∧ PSDOk μ₁ μ₂ S₁ S₂ p.runDet := by
  let r := B₁.length; let Proj := listToProjMatrix B₁
  obtain ⟨hProj_orth, hProj_range⟩ := listToProjMatrix_spec hB₁
  obtain ⟨hc_mv1, hr_mv1⟩ := matVecProg_spec r n Proj μ₁; set μ₁' := (matVecProg r n Proj μ₁).runDet
  obtain ⟨hc_mv2, hr_mv2⟩ := matVecProg_spec r n Proj μ₂; set μ₂' := (matVecProg r n Proj μ₂).runDet
  obtain ⟨hc_mm1, hr_mm1⟩ := matMulProg_spec r n n Proj S₁
  set T₁ := (matMulProg r n n Proj S₁).runDet
  obtain ⟨hc_mm2, hr_mm2⟩ := matMulProg_spec r n r T₁ Projᵀ
  set S₁' := (matMulProg r n r T₁ Projᵀ).runDet
  obtain ⟨hc_mm3, hr_mm3⟩ := matMulProg_spec r n n Proj S₂
  set T₂ := (matMulProg r n n Proj S₂).runDet
  obtain ⟨hc_mm4, hr_mm4⟩ := matMulProg_spec r n r T₂ Projᵀ
  set S₂' := (matMulProg r n r T₂ Projᵀ).runDet
  obtain ⟨hc_eqm, hr_eqm⟩ := vecEqProg_spec r μ₁' μ₂'; set eqMu := (vecEqProg r μ₁' μ₂').runDet
  obtain ⟨hc_eqs, hr_eqs⟩ := matEqProg_spec r S₁' S₂'; set eqS := (matEqProg r S₁' S₂').runDet
  have hc_end := IsDetCost.ite ((eqMu && eqS) = true)
    (fun _ ↦ isDetPure_pure (PSDReduceResult.exactVal (n := n) 0))
    (fun _ ↦ isDetPure_pure (PSDReduceResult.reduced (n := n) r μ₁' μ₂' S₁' S₂'))
  have h1 : r * n ≤ n ^ 2 := by nlinarith
  have h2 : r * n * n ≤ n ^ 3 := by nlinarith [Nat.mul_le_mul_right n hr_le]
  have h3 : r * n * r ≤ n ^ 3 := by nlinarith [Nat.mul_le_mul (Nat.mul_le_mul_right n hr_le) hr_le]
  have h4 : r ^ 2 ≤ n ^ 2 := by nlinarith
  refine ⟨(hc_mv1.bind <| hc_mv2.bind <| hc_mm1.bind <| hc_mm2.bind <|
    hc_mm3.bind <| hc_mm4.bind <| hc_eqm.bind <| hc_eqs.bind hc_end).mono (by nlinarith), ?_⟩
  dsimp only [psdProjProg]; rw [RealRAMProg.runDet_bind hc_mv1.1, RealRAMProg.runDet_bind hc_mv2.1,
    RealRAMProg.runDet_bind hc_mm1.1, RealRAMProg.runDet_bind hc_mm2.1,
    RealRAMProg.runDet_bind hc_mm3.1, RealRAMProg.runDet_bind hc_mm4.1,
    RealRAMProg.runDet_bind hc_eqm.1, RealRAMProg.runDet_bind hc_eqs.1]
  obtain ⟨hpd₁, hpd₂, htv_proj⟩ :=
    probTVDist_multivariateGaussian_subspace_proj_eq (WithLp.toLp 2 μ₁) (WithLp.toLp 2 μ₂)
      hS₁ hS₂ hProj_orth (hProj_range.trans hspan1) hrange_eq hmu_mem
  have hm₁' : WithLp.toLp 2 μ₁' = Proj.toEuclideanLin (WithLp.toLp 2 μ₁) :=
    hr_mv1 ▸ (toEuclideanLin_apply_eq Proj _).symm
  have hm₂' : WithLp.toLp 2 μ₂' = Proj.toEuclideanLin (WithLp.toLp 2 μ₂) :=
    hr_mv2 ▸ (toEuclideanLin_apply_eq Proj _).symm
  have hS₁' : S₁' = Proj * S₁ * Projᵀ := hr_mm2.trans (congrArg (· * Projᵀ) hr_mm1)
  have hS₂' : S₂' = Proj * S₂ * Projᵀ := hr_mm4.trans (congrArg (· * Projᵀ) hr_mm3)
  by_cases heq_both : (eqMu && eqS) = true
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h heq_both)), RealRAMProg.runDet_pure]
    dsimp only [PSDOk]; rw [Bool.and_eq_true] at heq_both
    exact ⟨by rw [htv_proj, ← hm₁', ← hm₂', ← hS₁', ← hS₂', hr_eqm.mp heq_both.1,
      hr_eqs.mp heq_both.2, probTVDist_self], Or.inl rfl⟩
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (heq_both h)), RealRAMProg.runDet_pure]
    dsimp only [PSDOk]
    have hS₁'_pd : S₁'.PosDef := hS₁' ▸ hpd₁; have hS₂'_pd : S₂'.PosDef := hS₂' ▸ hpd₂
    refine ⟨hr_pos, hr_le, hS₁'_pd, hS₂'_pd, lt_of_le_of_ne' (probTVDist_nonneg _ _) fun h0 ↦ ?_,
      by rw [htv_proj, hm₁', hm₂', ← hS₁', ← hS₂']⟩
    rw [probTVDist_eq_zero_iff, multivariateGaussian_eq_iff hS₁'_pd.posSemidef hS₂'_pd.posSemidef]
      at h0; exact heq_both ((Bool.and_eq_true _ _).mpr
      ⟨hr_eqm.mpr (by simpa using congrArg WithLp.ofLp h0.1), hr_eqs.mpr h0.2⟩)
private def psdSupportBranch {n : ℕ} (μ₁ μ₂ : Fin n → ℝ) (S₁ S₂ : Matrix (Fin n) (Fin n) ℝ)
    (B₁ B₂ B_ext : List (Fin n → ℝ)) : RealRAMProg (PSDReduceResult n) :=
  if B₁.length ≠ B₂.length || B_ext.length ≠ B₁.length then .pure (.exactVal 1)
  else if B₁.length = 0 then .pure (.exactVal 0)
  else psdProjProg (listToProjMatrix B₁) μ₁ μ₂ S₁ S₂
/-- Deterministic `O(n^3)` Gram–Schmidt `RealRAMProg` reducing PSD Gaussians to `{0, 1}` or
full-rank `PosDef` Gaussians of dimension `1 ≤ r ≤ n`. -/
def psdSupportReduceProg {n : ℕ} (μ₁ μ₂ : Fin n → ℝ)
    (S₁ S₂ : Matrix (Fin n) (Fin n) ℝ) : RealRAMProg (PSDReduceResult n) :=
  (gramSchmidtColsProg n S₁).bind fun B₁ ↦ (gramSchmidtColsProg n S₂).bind fun B₂ ↦
    (vecSubProg n μ₂ μ₁).bind fun dμ ↦ (gramSchmidtListProg n (dμ :: B₂) B₁).bind fun B_ext ↦
      psdSupportBranch μ₁ μ₂ S₁ S₂ B₁ B₂ B_ext
/-- Real-RAM specification of `psdSupportReduceProg` (`O((n + 1)^3)` ops, `diagSizes = []`). -/
theorem psdSupportReduceProg_spec {n : ℕ} (μ₁ μ₂ : Fin n → ℝ)
    {S₁ S₂ : Matrix (Fin n) (Fin n) ℝ} (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) :
    let p := psdSupportReduceProg μ₁ μ₂ S₁ S₂
    p.IsDeterministic ∧ p.diagSizes = [] ∧ p.arithCost ≤ 55 * (n + 1) ^ 3 ∧
      match p.runDet with
      | .exactVal v =>
          v = probTVDist (multivariateGaussian (WithLp.toLp 2 μ₁) S₁)
                (multivariateGaussian (WithLp.toLp 2 μ₂) S₂) ∧ (v = 0 ∨ v = 1)
      | .reduced r μ₁' μ₂' S₁' S₂' =>
          1 ≤ r ∧ r ≤ n ∧ S₁'.PosDef ∧ S₂'.PosDef ∧
            0 < probTVDist (multivariateGaussian (WithLp.toLp 2 μ₁') S₁')
                  (multivariateGaussian (WithLp.toLp 2 μ₂') S₂') ∧
            probTVDist (multivariateGaussian (WithLp.toLp 2 μ₁') S₁')
                (multivariateGaussian (WithLp.toLp 2 μ₂') S₂') =
              probTVDist (multivariateGaussian (WithLp.toLp 2 μ₁) S₁)
                (multivariateGaussian (WithLp.toLp 2 μ₂) S₂) := by
  let m₁ := WithLp.toLp 2 μ₁; let m₂ := WithLp.toLp 2 μ₂
  obtain ⟨hc_gs1, horth1, hspan1, hrank1, hlen1⟩ := gramSchmidtColsProg_spec n S₁
  obtain ⟨hc_gs2, _, hspan2, hrank2, hlen2⟩ := gramSchmidtColsProg_spec n S₂
  obtain ⟨hc_dmu, hr_dmu⟩ := vecSubProg_spec n μ₂ μ₁
  set B₁ := (gramSchmidtColsProg n S₁).runDet; set B₂ := (gramSchmidtColsProg n S₂).runDet
  set dμ := (vecSubProg n μ₂ μ₁).runDet
  obtain ⟨hc_ext, horth_ext, hspan_ext⟩ := gramSchmidtListProg_spec (dμ :: B₂) B₁ horth1
  set B_ext := (gramSchmidtListProg n (dμ :: B₂) B₁).runDet
  have hc_ext_n : IsDetPureCost ((n + 1) * (4 * n ^ 2 + 3 * n + 3))
      (gramSchmidtListProg n (dμ :: B₂) B₁) :=
    hc_ext.mono (Nat.mul_le_mul_right _ (by simp [hlen2]))
  have hdmu_lp : WithLp.toLp 2 dμ = m₂ - m₁ := by ext i; simp [dμ, hr_dmu, m₁, m₂]
  have hdμ_span : vecListSpan (dμ :: B₂) =
      Submodule.span ℝ {m₂ - m₁} ⊔ LinearMap.range S₂.toEuclideanLin := by
    have hset : WithLp.toLp 2 '' {u | u ∈ dμ :: B₂} =
        insert (m₂ - m₁) (WithLp.toLp 2 '' {u | u ∈ B₂}) := by
      ext x; simp only [Set.mem_image, List.mem_cons, Set.mem_insert_iff]; aesop
    rw [vecListSpan, hset, Submodule.span_insert, ← vecListSpan, hspan2]
  have hbr : IsDetPureCost (8 * n ^ 3 + 6 * n ^ 2 + 2 * n)
      (psdSupportBranch μ₁ μ₂ S₁ S₂ B₁ B₂ B_ext) ∧
      PSDOk μ₁ μ₂ S₁ S₂ (psdSupportBranch μ₁ μ₂ S₁ S₂ B₁ B₂ B_ext).runDet := by
    dsimp [psdSupportBranch]
    by_cases hbad : (B₁.length ≠ B₂.length || B_ext.length ≠ B₁.length) = true
    · simp only [hbad, ↓reduceIte, RealRAMProg.runDet_pure, PSDOk]
      have haff_ne : (AffineSubspace.mk' m₁ (LinearMap.range S₁.toEuclideanLin) :
          Set (EuclideanSpace ℝ (Fin n))) ≠ (AffineSubspace.mk' m₂
            (LinearMap.range S₂.toEuclideanLin) : Set (EuclideanSpace ℝ (Fin n))) := fun heq ↦ by
        have hdir : LinearMap.range S₁.toEuclideanLin = LinearMap.range S₂.toEuclideanLin := by
          simpa [AffineSubspace.direction_mk'] using
            congrArg AffineSubspace.direction (SetLike.coe_injective heq)
        have hm₂_in : m₂ ∈ (AffineSubspace.mk' m₁ (LinearMap.range S₁.toEuclideanLin) :
            Set (EuclideanSpace ℝ (Fin n))) := heq ▸ AffineSubspace.self_mem_mk' m₂ _
        rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub] at hm₂_in
        have hlen_eq : B₁.length = B₂.length := by
          simp only [hrank1, hrank2, Matrix.rank_eq_finrank_range_toEuclideanLin]; rw [hdir]
        have hext_eq : B_ext.length = B₁.length := by
          rw [(orthonormalVecList_length_le horth_ext).1, (orthonormalVecList_length_le horth1).1,
            hspan_ext, hspan1, hdμ_span, ← hdir, sup_of_le_left
            (sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hm₂_in) le_rfl)]
        simp [hlen_eq, hext_eq] at hbad
      exact ⟨(isDetPure_pure _).mono (Nat.zero_le _),
        (probTVDist_multivariateGaussian_eq_one_of_affineRange_ne m₁ m₂ hS₁ hS₂ haff_ne).symm,
        by simp⟩
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
      have hgood : B₁.length = B₂.length ∧ B_ext.length = B₁.length := by
        simpa [Bool.or_eq_true, decide_eq_true_eq] using hbad
      have hspan_sub : vecListSpan (dμ :: B₂) ≤ vecListSpan B₁ :=
        le_sup_right.trans (Submodule.eq_of_le_of_finrank_eq le_sup_left (hspan_ext ▸ (by
          rw [← (orthonormalVecList_length_le horth1).1,
            ← (orthonormalVecList_length_le horth_ext).1, hgood.2]))).symm.le
      rw [hdμ_span, hspan1, sup_le_iff, Submodule.span_singleton_le_iff_mem] at hspan_sub
      obtain ⟨hmu_mem, hS₂_le⟩ := hspan_sub
      have hrange_eq : LinearMap.range S₁.toEuclideanLin = LinearMap.range S₂.toEuclideanLin :=
        (Submodule.eq_of_le_of_finrank_eq hS₂_le (by
          rw [← Matrix.rank_eq_finrank_range_toEuclideanLin,
            ← Matrix.rank_eq_finrank_range_toEuclideanLin, ← hrank1, ← hrank2, hgood.1])).symm
      by_cases hr0 : B₁.length = 0
      · simp only [hr0, ↓reduceIte, RealRAMProg.runDet_pure, PSDOk]
        have hbot : LinearMap.range S₁.toEuclideanLin = ⊥ := by
          rw [← hspan1, List.eq_nil_of_length_eq_zero hr0]; simp [vecListSpan]
        have hS1 : S₁ = 0 := Matrix.toEuclideanLin.injective <| LinearMap.ext fun x ↦ by
          simpa using LinearMap.congr_fun (LinearMap.range_eq_bot.mp hbot) x
        have hS2 : S₂ = 0 := Matrix.toEuclideanLin.injective <| LinearMap.ext fun x ↦ by
          simpa using LinearMap.congr_fun (LinearMap.range_eq_bot.mp (hrange_eq.symm.trans hbot)) x
        have hm_eq : m₁ = m₂ := (sub_eq_zero.mp ((Submodule.mem_bot ℝ).mp (hbot ▸ hmu_mem))).symm
        exact ⟨(isDetPure_pure _).mono (Nat.zero_le _), by
          change 0 = probTVDist (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂)
          rw [hS1, hS2, hm_eq, probTVDist_self], by simp⟩
      · simp only [hr0, ↓reduceIte]; exact psdProjProg_spec horth1 (Nat.one_le_iff_ne_zero.mpr hr0)
          hlen1 μ₁ μ₂ hS₁ hS₂ hspan1 hrange_eq hmu_mem
  have hcost : IsDetPureCost (55 * (n + 1) ^ 3) (psdSupportReduceProg μ₁ μ₂ S₁ S₂) :=
    (hc_gs1.bind <| hc_gs2.bind <| hc_dmu.bind <| hc_ext_n.bind hbr.1).mono (by nlinarith)
  have hok : PSDOk μ₁ μ₂ S₁ S₂ (psdSupportReduceProg μ₁ μ₂ S₁ S₂).runDet := by
    dsimp [psdSupportReduceProg]; rw [RealRAMProg.runDet_bind hc_gs1.1,
      RealRAMProg.runDet_bind hc_gs2.1, RealRAMProg.runDet_bind hc_dmu.1,
      RealRAMProg.runDet_bind hc_ext.1]; exact hbr.2
  refine ⟨hcost.1, hcost.2.1, hcost.2.2, ?_⟩
  cases hres : (psdSupportReduceProg μ₁ μ₂ S₁ S₂).runDet <;> rw [hres] at hok <;> exact hok
end GramSchmidtRealRAM

/-! ### 3. Exact Diagonalization Reduction to Product Gaussians -/
section ExactProductReduction
/-- Upper-triangular symmetrization of a real `n × n` matrix (Hermitian, `0` ops). -/
def symmetrizeMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i ≤ j then M i j else M j i
lemma symmetrizeMatrix_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    symmetrizeMatrix M = Matrix.of fun i j ↦ if i ≤ j then M i j else M j i := by rfl
/-- `symmetrizeMatrix M` is Hermitian for every `M : Matrix (Fin n) (Fin n) ℝ`. -/
theorem isHermitian_symmetrizeMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (symmetrizeMatrix M).IsHermitian := by
  rw [Matrix.IsHermitian]; ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, symmetrizeMatrix_def, Matrix.of_apply]
  rcases lt_trichotomy i j with hij | rfl | hji <;> simp [*, le_of_lt, not_le.mpr]
/-- `symmetrizeMatrix M = M` whenever `M` is Hermitian. -/
theorem symmetrizeMatrix_eq_self {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) :
    symmetrizeMatrix M = M := by
  ext i j; rw [symmetrizeMatrix_def, Matrix.of_apply]; split_ifs
  · rfl
  · simpa [Matrix.conjTranspose_apply, star_trivial] using congrFun (congrFun hM i) j
private def vecInvSqrtProg (n : ℕ) (d : Fin n → ℝ) : RealRAMProg (Fin n → ℝ) :=
  finTabProg n fun i ↦ .op1 .sqrt (d i) fun s ↦ .op2 .div 1 s .pure
private lemma vecInvSqrtProg_spec (n : ℕ) (d : Fin n → ℝ) :
    IsDetPureCost (2 * n) (vecInvSqrtProg n d) ∧ (vecInvSqrtProg n d).runDet = fun i ↦ 1 / √(d i) :=
  let ⟨hc, hr⟩ := finTabProg_spec n
    (fun i ↦ .op1 .sqrt (d i) fun s ↦ .op2 .div 1 s .pure) 2 fun _ ↦ ⟨trivial, rfl, le_rfl⟩
  ⟨hc.mono (by omega), hr⟩
private def scaleColsProg (n : ℕ) (Q : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) :
    RealRAMProg (Matrix (Fin n) (Fin n) ℝ) :=
  (finTabProg n fun i ↦ finTabProg n fun j ↦ .op2 .mul (Q i j) (w j) .pure).map Matrix.of
private lemma scaleColsProg_spec (n : ℕ) (Q : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) :
    IsDetPureCost (n ^ 2) (scaleColsProg n Q w) ∧
      (scaleColsProg n Q w).runDet = Q * Matrix.diagonal w := by
  have hrow := fun i : Fin n ↦
    finTabProg_spec n (fun j ↦ .op2 .mul (Q i j) (w j) .pure) 1 fun _ ↦ ⟨trivial, rfl, le_rfl⟩
  obtain ⟨hc, hr⟩ := finTabProg_spec n
    (fun i ↦ finTabProg n fun j ↦ .op2 .mul (Q i j) (w j) .pure) (n * 1) fun i ↦ (hrow i).1
  refine ⟨(hc.map _).mono (by nlinarith), ?_⟩; dsimp [scaleColsProg]
  rw [runDet_map hc.1, hr]; ext i j; rw [Matrix.of_apply, (hrow i).2, Matrix.mul_diagonal]
  simp only [rd_op2, evB_mul, RealRAMProg.runDet_pure]
private def exactProductTailProg {n : ℕ} (μ₁ μ₂ : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (d₁ : Fin n → ℝ) (Q₁ : Matrix (Fin n) (Fin n) ℝ) :
    RealRAMProg ((Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ) :=
  (vecSubProg n μ₁ μ₂).bind fun diff ↦ (matVecProg n n A diff).bind fun Adiff ↦
    (matVecProg n n Q₁ᵀ Adiff).map fun μ_out ↦ (μ_out, Matrix.diagonal d₁)
private lemma exactProductTailProg_spec {n : ℕ} (μ₁ μ₂ : Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (d₁ : Fin n → ℝ) (Q₁ : Matrix (Fin n) (Fin n) ℝ) :
    IsDetPureCost (4 * n ^ 2 + n) (exactProductTailProg μ₁ μ₂ A d₁ Q₁) ∧
      (exactProductTailProg μ₁ μ₂ A d₁ Q₁).runDet =
        ((Q₁ᵀ * A) *ᵥ (μ₁ - μ₂), Matrix.diagonal d₁) := by
  obtain ⟨hc1, hr1⟩ := vecSubProg_spec n μ₁ μ₂
  obtain ⟨hc2, hr2⟩ := matVecProg_spec n n A (vecSubProg n μ₁ μ₂).runDet
  obtain ⟨hc3, hr3⟩ := matVecProg_spec n n Q₁ᵀ (matVecProg n n A _).runDet
  refine ⟨(hc1.bind (hc2.bind (hc3.map _))).mono (by nlinarith), ?_⟩
  dsimp [exactProductTailProg]; rw [RealRAMProg.runDet_bind hc1.1, RealRAMProg.runDet_bind hc2.1,
    runDet_map hc3.1, hr3, hr2, hr1, Matrix.mulVec_mulVec]

/-- Deterministic `RealRAMProg` algorithm reducing positive-definite `n`-dimensional Gaussians
`(N(μ₁, S₁), N(μ₂, S₂))` to `(N(μ, Σ), N(0, 1))` with positive diagonal covariance `Σ`, using
`O(n^3)` arithmetic operations and two symmetric `n × n` matrix diagonalizations. -/
def exactProductReduceProg {n : ℕ} (μ₁ μ₂ : Fin n → ℝ)
    (S₁ : Matrix (Fin n) (Fin n) ℝ) (_hS₁ : S₁.IsHermitian)
    (S₂ : Matrix (Fin n) (Fin n) ℝ) (hS₂ : S₂.IsHermitian) :
    RealRAMProg ((Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ) :=
  .diag S₂ hS₂ fun ⟨d₂, Q₂⟩ ↦
    (vecInvSqrtProg n d₂).bind fun invSqrt ↦ (scaleColsProg n Q₂ invSqrt).bind fun Q₂D ↦
      (matMulProg n n n Q₂D Q₂ᵀ).bind fun A ↦ (matMulProg n n n A S₁).bind fun AS₁ ↦
        (matMulProg n n n AS₁ Aᵀ).bind fun B_raw ↦
          .diag (symmetrizeMatrix B_raw) (isHermitian_symmetrizeMatrix B_raw) fun ⟨d₁, Q₁⟩ ↦
            exactProductTailProg μ₁ μ₂ A d₁ Q₁
private lemma posDef_diagonal_of_orth_fact {n : ℕ} {M Q : Matrix (Fin n) (Fin n) ℝ}
    {d : Fin n → ℝ} (hM : M.PosDef) (hQT : Qᵀ * Q = 1) (hfact : M = Q * Matrix.diagonal d * Qᵀ) :
    (Matrix.diagonal d).PosDef := by
  have hdiag_eq : Matrix.diagonal d = Qᵀ * M * Q := by
    rw [hfact]; calc Matrix.diagonal d
        = (Qᵀ * Q) * Matrix.diagonal d * (Qᵀ * Q) := by rw [hQT, Matrix.one_mul, Matrix.mul_one]
      _ = Qᵀ * (Q * Matrix.diagonal d * Qᵀ) * Q := by simp only [Matrix.mul_assoc]
  rw [hdiag_eq]; simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hM.conjTranspose_mul_mul_same fun x y hxy ↦ by
      rw [← Matrix.one_mulVec x, ← hQT, ← Matrix.mulVec_mulVec, hxy, Matrix.mulVec_mulVec, hQT,
        Matrix.one_mulVec]

/-- Complete Real-RAM specification of `exactProductReduceProg`: uses `O((n + 1)^3)` arithmetic
operations and exact diagonalization list `[n, n]`, is deterministic, and outputs `(μ, Σ)` with
positive diagonal covariance `Σ` preserving `probTVDist`. -/
theorem exactProductReduceProg_spec {n : ℕ} (μ₁ μ₂ : Fin n → ℝ)
    {S₁ S₂ : Matrix (Fin n) (Fin n) ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    let p := exactProductReduceProg μ₁ μ₂ S₁ hS₁.isHermitian S₂ hS₂.isHermitian
    p.IsDeterministic ∧ p.diagSizes = [n, n] ∧ p.arithCost ≤ 14 * (n + 1) ^ 3 ∧
      Matrix.IsDiag p.runDet.2 ∧ p.runDet.2.PosDef ∧
      (∃ d : Fin n → ℝ, (∀ i, 0 < d i) ∧ p.runDet.2 = Matrix.diagonal d) ∧
      probTVDist (multivariateGaussian (WithLp.toLp 2 μ₁) S₁)
          (multivariateGaussian (WithLp.toLp 2 μ₂) S₂) =
        probTVDist (multivariateGaussian (WithLp.toLp 2 p.runDet.1) p.runDet.2)
          (multivariateGaussian 0 1) := by
  obtain ⟨hQ₂_mul, hQ₂T_mul, hS₂_fact⟩ := exactEigenData_spec S₂ hS₂.isHermitian
  let d₂ := (exactEigenData S₂ hS₂.isHermitian).1; let Q₂ := (exactEigenData S₂ hS₂.isHermitian).2
  change Q₂ * Q₂ᵀ = 1 at hQ₂_mul; change Q₂ᵀ * Q₂ = 1 at hQ₂T_mul
  change S₂ = Q₂ * Matrix.diagonal d₂ * Q₂ᵀ at hS₂_fact
  obtain ⟨hc_is, hr_is⟩ := vecInvSqrtProg_spec n d₂; let invSqrt := (vecInvSqrtProg n d₂).runDet
  obtain ⟨hc_sc, hr_sc⟩ := scaleColsProg_spec n Q₂ invSqrt
  let Q₂D := (scaleColsProg n Q₂ invSqrt).runDet
  obtain ⟨hc_A, hr_A⟩ := matMulProg_spec n n n Q₂D Q₂ᵀ; let A := (matMulProg n n n Q₂D Q₂ᵀ).runDet
  obtain ⟨hc_AS1, hr_AS1⟩ := matMulProg_spec n n n A S₁; let AS₁ := (matMulProg n n n A S₁).runDet
  obtain ⟨hc_Br, hr_Br⟩ := matMulProg_spec n n n AS₁ Aᵀ
  let B_raw := (matMulProg n n n AS₁ Aᵀ).runDet; let B := symmetrizeMatrix B_raw
  obtain ⟨hQ₁_mul, hQ₁T_mul, hB_fact⟩ := exactEigenData_spec B (isHermitian_symmetrizeMatrix B_raw)
  let d₁ := (exactEigenData B (isHermitian_symmetrizeMatrix B_raw)).1
  let Q₁ := (exactEigenData B (isHermitian_symmetrizeMatrix B_raw)).2
  change Q₁ * Q₁ᵀ = 1 at hQ₁_mul; change Q₁ᵀ * Q₁ = 1 at hQ₁T_mul
  change B = Q₁ * Matrix.diagonal d₁ * Q₁ᵀ at hB_fact
  obtain ⟨hc_tl, hr_tl⟩ := exactProductTailProg_spec μ₁ μ₂ A d₁ Q₁
  have hc_all : IsDetCost [n, n] (14 * (n + 1) ^ 3)
      (exactProductReduceProg μ₁ μ₂ S₁ hS₁.isHermitian S₂ hS₂.isHermitian) := by
    dsimp [exactProductReduceProg]
    exact ((hc_is.bind <| hc_sc.bind <| hc_A.bind <| hc_AS1.bind <| hc_Br.bind hc_tl.diag).diag
      ).mono (by have hc1 : 2 * n * n * n = 2 * n ^ 3 := (by ring); nlinarith)
  have hp_run : (exactProductReduceProg μ₁ μ₂ S₁ hS₁.isHermitian S₂ hS₂.isHermitian).runDet =
      ((Q₁ᵀ * A) *ᵥ (μ₁ - μ₂), Matrix.diagonal d₁) := by
    dsimp [exactProductReduceProg]; rw [rd_diag, RealRAMProg.runDet_bind hc_is.1,
      RealRAMProg.runDet_bind hc_sc.1, RealRAMProg.runDet_bind hc_A.1,
      RealRAMProg.runDet_bind hc_AS1.1, RealRAMProg.runDet_bind hc_Br.1, rd_diag]; exact hr_tl
  have hd₂_pos : ∀ i : Fin n, 0 < d₂ i :=
    Matrix.posDef_diagonal_iff.mp (posDef_diagonal_of_orth_fact hS₂ hQ₂T_mul hS₂_fact)
  have hA_eq : A = Q₂ * Matrix.diagonal (fun i ↦ 1 / √(d₂ i)) * Q₂ᵀ :=
    hr_A.trans (by dsimp [Q₂D]; rw [hr_sc]; dsimp [invSqrt]; rw [hr_is])
  have hAT_eq : Aᵀ = A := by rw [hA_eq]; simp [Matrix.transpose_mul, Matrix.mul_assoc]
  let A_inv : Matrix (Fin n) (Fin n) ℝ := Q₂ * Matrix.diagonal (fun i ↦ √(d₂ i)) * Q₂ᵀ
  have hinv_mul_A : A_inv * A = 1 := by
    have hdiag : Matrix.diagonal (fun i ↦ √(d₂ i)) * Matrix.diagonal (fun i ↦ 1 / √(d₂ i)) = 1 := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext i
      exact mul_one_div_cancel (Real.sqrt_pos.mpr (hd₂_pos i)).ne'
    calc A_inv * A = Q₂ * (Matrix.diagonal (fun i ↦ √(d₂ i)) * (Q₂ᵀ * Q₂) *
          Matrix.diagonal (fun i ↦ 1 / √(d₂ i))) * Q₂ᵀ := by
            simp only [A_inv, hA_eq, Matrix.mul_assoc]
      _ = 1 := by rw [hQ₂T_mul, Matrix.mul_one, hdiag, Matrix.mul_one, hQ₂_mul]
  have hAS₂AT : A * S₂ * Aᵀ = 1 := by
    have hdiag_sq : Matrix.diagonal (fun i ↦ 1 / √(d₂ i)) * Matrix.diagonal d₂ *
        Matrix.diagonal (fun i ↦ 1 / √(d₂ i)) = 1 := by
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; ext i; have hd_pos := hd₂_pos i
      rw [show 1 / √(d₂ i) * d₂ i * (1 / √(d₂ i)) = d₂ i / (√(d₂ i) * √(d₂ i)) by ring,
        Real.mul_self_sqrt hd_pos.le, div_self hd_pos.ne']
    calc A * S₂ * Aᵀ = Q₂ * (Matrix.diagonal (fun i ↦ 1 / √(d₂ i)) * (Q₂ᵀ * Q₂) *
          Matrix.diagonal d₂ * (Q₂ᵀ * Q₂) * Matrix.diagonal (fun i ↦ 1 / √(d₂ i))) * Q₂ᵀ := by
            rw [hAT_eq, hA_eq, hS₂_fact]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hQ₂T_mul, Matrix.mul_one, Matrix.mul_one, hdiag_sq, Matrix.mul_one, hQ₂_mul]
  have hB_eq : B = A * S₁ * Aᵀ := by
    have hB0 : B_raw = A * S₁ * Aᵀ := hr_Br.trans (by dsimp [AS₁]; rw [hr_AS1])
    exact (symmetrizeMatrix_eq_self (hB0 ▸ by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (hS₁.posSemidef.mul_mul_conjTranspose_same A).isHermitian)).trans hB0
  have hB_pd : B.PosDef := by
    have hAT_inj : Function.Injective Aᵀ.mulVec := fun x y hxy ↦ by
      rw [hAT_eq] at hxy; rw [← Matrix.one_mulVec x, ← hinv_mul_A, ← Matrix.mulVec_mulVec, hxy,
        Matrix.mulVec_mulVec, hinv_mul_A, Matrix.one_mulVec]
    rw [hB_eq, ← hAT_eq]; simpa [Matrix.conjTranspose_eq_transpose_of_trivial, hAT_eq] using
      hS₁.conjTranspose_mul_mul_same hAT_inj
  have hd₁_pd : (Matrix.diagonal d₁).PosDef := posDef_diagonal_of_orth_fact hB_pd hQ₁T_mul hB_fact
  refine ⟨hc_all.1, hc_all.2.1, hc_all.2.2, hp_run ▸ Matrix.isDiag_diagonal d₁, hp_run ▸ hd₁_pd,
    hp_run ▸ ⟨d₁, Matrix.posDef_diagonal_iff.mp hd₁_pd, rfl⟩, ?_⟩
  rw [hp_run]; dsimp; let M := Q₁ᵀ * A; let Minv := A_inv * Q₁
  have hMinv_M : Minv * M = 1 := by
    simp only [M, Minv, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q₁ Q₁ᵀ, hQ₁_mul, Matrix.one_mul, hinv_mul_A]
  let m₁ := WithLp.toLp 2 μ₁; let m₂ := WithLp.toLp 2 μ₂
  let φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ M.toEuclideanLin x + (-M.toEuclideanLin m₂)
  let ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦ Minv.toEuclideanLin y + m₂
  have hφ_meas := measurable_toEuclideanLin_add M (-M.toEuclideanLin m₂)
  have hψ_meas := measurable_toEuclideanLin_add Minv m₂
  have hψφ : ψ ∘ φ = id := funext fun x ↦ by
    change Minv.toEuclideanLin (M.toEuclideanLin x + (-M.toEuclideanLin m₂)) + m₂ = x
    rw [← map_neg, ← map_add, ← toEuclideanLin_mul_apply, hMinv_M]; simp
  have hMS₁MT : M * S₁ * Mᵀ = Matrix.diagonal d₁ := by
    calc M * S₁ * Mᵀ = Q₁ᵀ * (A * S₁ * Aᵀ) * Q₁ := by
          simp only [M, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = (Q₁ᵀ * Q₁) * Matrix.diagonal d₁ * (Q₁ᵀ * Q₁) := by
          rw [← hB_eq, hB_fact]; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal d₁ := by rw [hQ₁T_mul, Matrix.one_mul, Matrix.mul_one]
  have hMS₂MT : M * S₂ * Mᵀ = 1 := by
    calc M * S₂ * Mᵀ = Q₁ᵀ * (A * S₂ * Aᵀ) * Q₁ := by
          simp only [M, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = 1 := by rw [hAS₂AT, Matrix.mul_one, hQ₁T_mul]
  have hmean₁ : M.toEuclideanLin m₁ + (-M.toEuclideanLin m₂) = WithLp.toLp 2 (M *ᵥ (μ₁ - μ₂)) := by
    rw [← map_neg, ← map_add, toEuclideanLin_apply_eq]; congr 1
  have hmap₁ : (multivariateGaussian m₁ S₁).map φ =
      multivariateGaussian (WithLp.toLp 2 (M *ᵥ (μ₁ - μ₂))) (Matrix.diagonal d₁) := by
    rw [multivariateGaussian_affine_map m₁ hS₁.posSemidef M (-M.toEuclideanLin m₂), hmean₁, hMS₁MT]
  have hmap₂ : (multivariateGaussian m₂ S₂).map φ = multivariateGaussian 0 1 := by
    rw [multivariateGaussian_affine_map m₂ hS₂.posSemidef M (-M.toEuclideanLin m₂), add_neg_cancel,
      hMS₂MT]
  apply le_antisymm
  · have hback := probTVDist_map_le ((multivariateGaussian m₁ S₁).map φ)
      ((multivariateGaussian m₂ S₂).map φ) hψ_meas
    rw [Measure.map_map hψ_meas hφ_meas, Measure.map_map hψ_meas hφ_meas, hψφ, Measure.map_id,
      Measure.map_id] at hback; rwa [hmap₁, hmap₂] at hback
  · rw [← hmap₁, ← hmap₂]; exact probTVDist_map_le _ _ hφ_meas
end ExactProductReduction
end Papers.arxiv_2503_11099
