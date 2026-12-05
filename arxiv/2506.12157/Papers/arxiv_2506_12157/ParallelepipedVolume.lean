module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Troy Butler, John Jakeman, Michael Pilosov, Scott Walsh, and Timothy Wildey, "Optimal
Experimental Design Criteria for Data-Consistent Inversion", arXiv:2506.12157 (v1),
https://arxiv.org/abs/2506.12157v1. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import PaperLib.Analysis.Matrix.CompactSVD
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Parallelepiped Volumes, SVD Scaling, and Cross-Sections

This module formalizes the Euclidean parallelepiped volume theory of Butler, Jakeman, Pilosov,
Walsh, and Wildey (`arXiv:2506.12157v1`), covering:

* `rowVec`, `rowSpace`, `parallelepipedJ`, `unitCube`, `subspaceVol`, and `subspaceVolReal`:
  canonical intrinsic Lebesgue volume on finite-dimensional inner product subspaces `W` of
  `EuclideanSpace ℝ (Fin n)`.
* `eq_fundamental_inverse_scaling`: full-rank square inverse-image scaling of generalized
  rectangles (`eq:fudnamental_inverse_scaling`).
* `lem_prod_singvals`: `m`-dimensional volume of the row-parallelepiped of a full-row-rank
  `m × n` matrix equals the product of its `m` singular values (`lem:prod_singvals`).
* `cor_cross_section`: Moore–Penrose pseudoinverse formula `J† = Jᵀ(JJᵀ)⁻¹`, cross-section
  geometry `Pa((J†)ᵀ) = J⁻¹([0, 1]^m) ∩ (ker J)ᗮ`, singular values of `(J†)ᵀ`, and
  cross-section volume (`cor:cross_section`).

Orthogonal row decomposition and `thm_fundamental_decomp` live in `ParallelepipedDecomp`.
-/

public section

namespace Papers.arxiv_2506_12157

open MeasureTheory
open scoped Matrix RealInnerProductSpace ENNReal ComplexOrder

/-! ### 1. Row Vectors, Row Space, Parallelepipeds, Unit Cube, and Subspace Volume -/

section CoreDefs

/-- The `k`-th row of `J : Matrix (Fin m) (Fin n) ℝ` viewed in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def rowVec {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (k : Fin m) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (J k)

/-- Definitional expansion of `rowVec`. -/
theorem rowVec_def {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (k : Fin m) :
    rowVec J k = WithLp.toLp 2 (J k) := by rfl

/-- Coordinate evaluation of `rowVec`. -/
@[simp] theorem rowVec_apply {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (k : Fin m) (j : Fin n) :
    rowVec J k j = J k j := by rfl

/-- Underlying `Fin n → ℝ` function of `rowVec`. -/
@[simp] theorem rowVec_ofLp {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (k : Fin m) :
    (rowVec J k).ofLp = J k := by rfl

private lemma toEuclideanLin_transpose_single {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    (k : Fin m) :
    Jᵀ.toEuclideanLin (EuclideanSpace.single k 1) = rowVec J k := by
  ext j
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]

private lemma mul_toEuclideanLin {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i
  exact (congrFun (Matrix.mulVec_mulVec x.ofLp A B) i).symm

private lemma one_toEuclideanLin {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    (1 : Matrix (Fin m) (Fin m) ℝ).toEuclideanLin x = x := by
  ext i
  exact congrFun (Matrix.one_mulVec x.ofLp) i

private lemma inner_rowVec {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (k : Fin m)
    (x : EuclideanSpace ℝ (Fin n)) :
    ⟪rowVec J k, x⟫ = J.toEuclideanLin x k := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, rowVec_apply,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm (x j) (J k j)

private lemma gram_rowVec {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.gram ℝ (rowVec J) = J * Jᵀ := by
  ext i l
  simp only [Matrix.gram_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, rowVec_apply,
    Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm (J l j) (J i j)

/-- Row space of `J : Matrix (Fin m) (Fin n) ℝ` as a submodule of `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def rowSpace {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℝ (Set.range (rowVec J))

/-- Definitional expansion of `rowSpace`. -/
theorem rowSpace_def {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) :
    rowSpace J = Submodule.span ℝ (Set.range (rowVec J)) := by rfl

/-- The row space of `J` equals the range of `Jᵀ.toEuclideanLin`. -/
theorem rowSpace_eq_range_transpose {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) :
    rowSpace J = LinearMap.range Jᵀ.toEuclideanLin := by
  refine le_antisymm ?_ ?_
  · rw [rowSpace_def, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact ⟨EuclideanSpace.single k 1, toEuclideanLin_transpose_single J k⟩
  · rintro _ ⟨y, rfl⟩
    rw [show y = ∑ k : Fin m, y k • EuclideanSpace.single k (1 : ℝ) by
      ext k; simp [Finset.sum_apply, Pi.single_apply], map_sum]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    rw [map_smul, toEuclideanLin_transpose_single]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- The dimension of `rowSpace J` equals `J.rank`. -/
theorem finrank_rowSpace {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) :
    Module.finrank ℝ (rowSpace J) = J.rank := by
  rw [rowSpace_eq_range_transpose, ← Matrix.rank_eq_finrank_range_toEuclideanLin,
    Matrix.rank_transpose]

/-- The row space of `J` is the orthogonal complement of `LinearMap.ker J.toEuclideanLin`. -/
theorem rowSpace_eq_orthogonal_ker {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) :
    rowSpace J = (LinearMap.ker J.toEuclideanLin)ᗮ := by
  have hker : (rowSpace J)ᗮ = LinearMap.ker J.toEuclideanLin := by
    ext x
    rw [rowSpace_def, Submodule.mem_orthogonal, LinearMap.mem_ker]
    constructor
    · intro hx
      ext k
      simp only [PiLp.zero_apply]
      rw [← inner_rowVec J k x]
      exact hx (rowVec J k) (Submodule.subset_span ⟨k, rfl⟩)
    · intro hx u hu
      induction hu using Submodule.span_induction with
      | mem _ h =>
        rcases h with ⟨k, rfl⟩
        rw [inner_rowVec J k x, hx, PiLp.zero_apply]
      | zero => simp
      | add _ _ _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
      | smul a _ _ hu => rw [inner_smul_left, hu, mul_zero]
  rw [← hker, Submodule.orthogonal_orthogonal]

/-- The `m`-dimensional parallelepiped spanned by the rows of `J` in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def parallelepipedJ {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  parallelepiped (rowVec J)

/-- Definitional expansion of `parallelepipedJ`. -/
theorem parallelepipedJ_def {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) :
    parallelepipedJ J = parallelepiped (rowVec J) := by rfl

/-- Every point of `parallelepipedJ J` lies in `rowSpace J`. -/
theorem parallelepipedJ_subset_rowSpace {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) :
    parallelepipedJ J ⊆ (rowSpace J : Set (EuclideanSpace ℝ (Fin n))) := by
  rintro x hx
  rw [parallelepipedJ_def, mem_parallelepiped_iff] at hx
  rcases hx with ⟨t, _, rfl⟩
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- The unit `m`-cube `[0, 1]^m` in `EuclideanSpace ℝ (Fin m)`. -/
noncomputable def unitCube (m : ℕ) : Set (EuclideanSpace ℝ (Fin m)) :=
  parallelepiped (EuclideanSpace.basisFun (Fin m) ℝ)

/-- Definitional expansion of `unitCube`. -/
theorem unitCube_def (m : ℕ) :
    unitCube m = parallelepiped (EuclideanSpace.basisFun (Fin m) ℝ) := by rfl

/-- Membership characterization of `unitCube m`. -/
@[simp] theorem mem_unitCube_iff {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) :
    y ∈ unitCube m ↔ ∀ i, y i ∈ Set.Icc 0 1 := by
  rw [unitCube_def, ← OrthonormalBasis.coe_toBasis, parallelepiped_basis_eq]
  simp [EuclideanSpace.basisFun_repr]

/-- `unitCube m` has Euclidean volume `1`. -/
theorem volume_unitCube (m : ℕ) : volume (unitCube m) = 1 := by
  rw [unitCube_def]
  exact (EuclideanSpace.basisFun (Fin m) ℝ).volume_parallelepiped

/-- `parallelepipedJ J` is the image of `unitCube m` under `Jᵀ.toEuclideanLin`. -/
theorem parallelepipedJ_eq_image {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) :
    parallelepipedJ J = Jᵀ.toEuclideanLin '' unitCube m := by
  rw [parallelepipedJ_def, unitCube_def, image_parallelepiped]
  congr 1
  ext k j
  simp [toEuclideanLin_transpose_single]

/-- Permuting the rows of `J` leaves `parallelepipedJ J` invariant. -/
theorem parallelepipedJ_submatrix_equiv {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    (e : Equiv.Perm (Fin m)) :
    parallelepipedJ (J.submatrix e id) = parallelepipedJ J := by
  rw [parallelepipedJ_def, parallelepipedJ_def]
  have hcomp : rowVec (J.submatrix e id) = rowVec J ∘ e := by
    ext k j
    simp
  rw [hcomp]
  exact parallelepiped_comp_equiv (rowVec J) e

/-- Intrinsic Lebesgue volume on an inner product subspace `W` of `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def subspaceVol {n : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (S : Set (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  (volume : Measure W) (W.subtype ⁻¹' S)

/-- Real-valued intrinsic Lebesgue volume on `W`. -/
noncomputable def subspaceVolReal {n : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (S : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  (subspaceVol W S).toReal

/-- Definitional expansion of `subspaceVol`. -/
theorem subspaceVol_def {n : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (S : Set (EuclideanSpace ℝ (Fin n))) :
    subspaceVol W S = (volume : Measure W) (W.subtype ⁻¹' S) := by rfl

/-- Definitional expansion of `subspaceVolReal`. -/
theorem subspaceVolReal_def {n : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (S : Set (EuclideanSpace ℝ (Fin n))) :
    subspaceVolReal W S = (subspaceVol W S).toReal := by rfl

/-- A compact subset of `EuclideanSpace ℝ (Fin n)` has finite `subspaceVol` in any subspace `W`. -/
theorem subspaceVol_ne_top_of_isCompact {n : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsCompact S) :
    subspaceVol W S ≠ ⊤ := by
  rw [subspaceVol_def]
  have hcl : IsClosed (W : Set (EuclideanSpace ℝ (Fin n))) :=
    Submodule.isClosed_of_finiteDimensional W
  exact (hcl.isClosedEmbedding_subtypeVal.isCompact_preimage hS).measure_lt_top.ne

/-- On the full ambient space `⊤`, `subspaceVol` agrees with Euclidean `volume`. -/
theorem subspaceVol_top_eq_volume {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) :
    subspaceVol (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) S = volume S := by
  rw [subspaceVol_def]
  let e : (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { Submodule.topEquiv with norm_map' := fun _ ↦ rfl }
  have hpre : (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin n))).subtype ⁻¹' S =
      e.toMeasurableEquiv ⁻¹' S := rfl
  have hm : MeasurePreserving e.toMeasurableEquiv volume volume := e.measurePreserving
  rw [hpre, hm.measure_preimage_equiv]

/-- For full-row-rank `J : Matrix (Fin m) (Fin n) ℝ`, the intrinsic `m`-dimensional volume of
`parallelepipedJ J` in `rowSpace J` equals `√(J * Jᵀ).det`. -/
theorem subspaceVol_parallelepipedJ {m n : ℕ} {J : Matrix (Fin m) (Fin n) ℝ}
    (hrank : J.rank = m) :
    subspaceVol (rowSpace J) (parallelepipedJ J) = ENNReal.ofReal √(J * Jᵀ).det := by
  let v : Fin m → rowSpace J := fun k ↦ ⟨rowVec J k, Submodule.subset_span ⟨k, rfl⟩⟩
  have hpre : (rowSpace J).subtype ⁻¹' parallelepipedJ J = parallelepiped v := by
    have himg : parallelepipedJ J = (rowSpace J).subtype '' parallelepiped v := by
      rw [parallelepipedJ_def, image_parallelepiped]
      rfl
    rw [himg, Set.preimage_image_eq _ (rowSpace J).subtype_injective]
  have hdim : Fintype.card (Fin m) = Module.finrank ℝ (rowSpace J) := by
    rw [Fintype.card_fin, finrank_rowSpace, hrank]
  have hgram : Matrix.gram ℝ v = J * Jᵀ := by
    rw [← gram_rowVec J]
    ext i j
    simp only [Matrix.gram_apply, v, Submodule.coe_inner]
  rw [subspaceVol_def, hpre, TauCeti.volume_parallelepiped v hdim, hgram]

end CoreDefs

/-! ### 2. Fundamental Inverse Scaling for Square Invertible Matrices -/

section InverseScaling

private lemma abs_det_of_mem_orthogonalGroup {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) : |Q.det| = 1 := by
  have hmul : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQ
  have hdet : Q.det ^ 2 = 1 := by
    calc Q.det ^ 2 = Qᵀ.det * Q.det := by rw [Matrix.det_transpose, sq]
      _ = (Qᵀ * Q).det := (Matrix.det_mul Qᵀ Q).symm
      _ = (1 : Matrix (Fin n) (Fin n) ℝ).det := by rw [hmul]
      _ = 1 := Matrix.det_one
  exact (sq_eq_one_iff.mp hdet).elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h])

private lemma det_toEuclideanLin {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) :
    LinearMap.det J.toEuclideanLin = J.det := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin b J]

/-- For any square real matrix `J : Matrix (Fin n) (Fin n) ℝ`, `|J.det|` equals the product of
its `n` singular values. -/
theorem abs_det_eq_prod_singularValue {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) :
    |J.det| = ∏ k : Fin n, J.singularValue k := by
  let D := J.canonicalFullSVD
  have hD : D.IsFullSVD J := J.isFullSVD_canonicalFullSVD
  have hsig : D.sigmaMatrix =
      Matrix.diagonal (fun k : Fin n ↦ D.s (Fin.cast (min_self n).symm k)) := by
    ext i j
    simp only [Matrix.FullSVD.sigmaMatrix_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceDIte, ↓reduceIte]
      exact congrArg D.s (Fin.ext rfl)
    · have hne : (i : ℕ) ≠ j := fun h ↦ hij (Fin.ext h)
      simp [hij, hne]
  have hJ : J = D.U * D.sigmaMatrix * D.Vᵀ := by
    simpa only [Matrix.FullSVD.eval_def] using hD.2.2.2.2
  conv_lhs =>
    rw [hJ, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hsig, Matrix.det_diagonal,
      abs_mul, abs_mul, abs_det_of_mem_orthogonalGroup hD.1,
      abs_det_of_mem_orthogonalGroup hD.2.1, one_mul, mul_one, Finset.abs_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hsk : D.s (Fin.cast (min_self n).symm k) = J.singularValue k := by
    simp only [Matrix.singularValue_def]
    simpa only [Fin.val_cast] using hD.singularValues_eq (Fin.cast (min_self n).symm k)
  rw [hsk, abs_of_nonneg (Matrix.singularValue_nonneg J k)]

/-- For a square real matrix `J : Matrix (Fin n) (Fin n) ℝ`, `IsUnit J.det` is equivalent to full
rank `J.rank = n`. -/
theorem isUnit_det_iff_rank_eq {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) :
    IsUnit J.det ↔ J.rank = n := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit,
    ← Matrix.rank_eq_card_iff_mulVec_injective, Fintype.card_fin]

/-- General preimage scaling for an invertible square matrix `J : Matrix (Fin n) (Fin n) ℝ` on any
set `E : Set (EuclideanSpace ℝ (Fin n))`. -/
theorem volume_preimage_toEuclideanLin {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : IsUnit J.det) (E : Set (EuclideanSpace ℝ (Fin n))) :
    volume (J.toEuclideanLin ⁻¹' E) = volume E * ENNReal.ofReal |J⁻¹.det| ∧
      volume (J.toEuclideanLin ⁻¹' E) =
        volume E * (∏ k : Fin n, ENNReal.ofReal (J.singularValue k))⁻¹ := by
  have hdet0 : LinearMap.det J.toEuclideanLin ≠ 0 := by
    rw [det_toEuclideanLin]
    exact hJ.ne_zero
  have hpre : volume (J.toEuclideanLin ⁻¹' E) = volume E * ENNReal.ofReal |J⁻¹.det| := by
    rw [Measure.addHaar_preimage_linearMap (μ := volume) hdet0 E, mul_comm,
      det_toEuclideanLin, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  refine ⟨hpre, ?_⟩
  have hprod_pos : 0 < ∏ k : Fin n, J.singularValue k := by
    rw [← abs_det_eq_prod_singularValue]
    exact abs_pos.mpr hJ.ne_zero
  rw [hpre]
  congr 1
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv, abs_inv, abs_det_eq_prod_singularValue,
    ENNReal.ofReal_inv_of_pos hprod_pos]
  congr 1
  exact ENNReal.ofReal_prod_of_nonneg fun k _ ↦ Matrix.singularValue_nonneg J k

/-- **Fundamental inverse scaling** (`eq:fudnamental_inverse_scaling`, lines 610–612) in `ℝ≥0∞`:
for invertible `J : Matrix (Fin n) (Fin n) ℝ` and any generalized rectangle `E`, the measure of
`J⁻¹(E)` equals `volume E * |det(J⁻¹)|` and `volume E * (∏ k, σ_k(J))⁻¹`. -/
theorem eq_fundamental_inverse_scaling {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : IsUnit J.det) (a b : Fin n → ℝ) :
    let E : Set (EuclideanSpace ℝ (Fin n)) := {y | ∀ i, y i ∈ Set.Icc (a i) (b i)}
    volume (J.toEuclideanLin ⁻¹' E) = volume E * ENNReal.ofReal |J⁻¹.det| ∧
      volume (J.toEuclideanLin ⁻¹' E) =
        volume E * (∏ k : Fin n, ENNReal.ofReal (J.singularValue k))⁻¹ :=
  volume_preimage_toEuclideanLin hJ _

private lemma isCompact_box {n : ℕ} (a b : Fin n → ℝ) :
    IsCompact ({y : EuclideanSpace ℝ (Fin n) | ∀ i, y i ∈ Set.Icc (a i) (b i)}) := by
  let S : Set (Fin n → ℝ) := Set.pi Set.univ fun i ↦ Set.Icc (a i) (b i)
  have hS : IsCompact S := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have heq : {y : EuclideanSpace ℝ (Fin n) | ∀ i, y i ∈ Set.Icc (a i) (b i)} =
      WithLp.toLp 2 '' S := by
    ext y
    constructor
    · intro hy
      exact ⟨y.ofLp, fun i _ ↦ hy i, rfl⟩
    · rintro ⟨x, hx, rfl⟩ i
      exact hx i (Set.mem_univ i)
  rw [heq]
  exact hS.image (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ))

/-- Real-valued **fundamental inverse scaling** (`eq:fudnamental_inverse_scaling`, lines 610–612)
for generalized rectangles. -/
theorem eq_fundamental_inverse_scaling_real {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : IsUnit J.det) (a b : Fin n → ℝ) :
    let E : Set (EuclideanSpace ℝ (Fin n)) := {y | ∀ i, y i ∈ Set.Icc (a i) (b i)}
    volume.real (J.toEuclideanLin ⁻¹' E) = volume.real E * |J⁻¹.det| ∧
      volume.real (J.toEuclideanLin ⁻¹' E) =
        volume.real E * (∏ k : Fin n, J.singularValue k)⁻¹ := by
  intro E
  have hvol := eq_fundamental_inverse_scaling hJ a b
  have hE_ne_top : volume E ≠ ⊤ := (isCompact_box a b).measure_lt_top.ne
  have h1 : volume.real (J.toEuclideanLin ⁻¹' E) = volume.real E * |J⁻¹.det| := by
    rw [measureReal_def, hvol.1, ENNReal.toReal_mul, measureReal_def,
      ENNReal.toReal_ofReal (abs_nonneg _)]
  refine ⟨h1, ?_⟩
  rw [h1, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, abs_inv, abs_det_eq_prod_singularValue]

end InverseScaling

/-! ### 3. Volume of Embedded Row Parallelepipeds (`lem:prod_singvals`) -/

section ProdSingvals

private lemma fullRowRank_le_cols {m n : ℕ} {J : Matrix (Fin m) (Fin n) ℝ}
    (hrank : J.rank = m) : m ≤ n := by
  simpa only [hrank, Fintype.card_fin] using J.rank_le_card_width

private lemma thinSVD_of_le {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (hmn : m ≤ n) :
    ∃ (U : Matrix (Fin m) (Fin m) ℝ) (s : Fin m → ℝ) (V : Matrix (Fin n) (Fin m) ℝ),
      U ∈ Matrix.orthogonalGroup (Fin m) ℝ ∧ V.IsOrthonormalCols ∧ Antitone s ∧
      (∀ k : Fin m, s k = J.singularValue k) ∧ J = U * Matrix.diagonal s * Vᵀ := by
  let D := J.canonicalFullSVD
  have hD : D.IsFullSVD J := J.isFullSVD_canonicalFullSVD
  let incl : Fin m → Fin (min m n) := Fin.castLE (le_min le_rfl hmn)
  let s : Fin m → ℝ := fun i ↦ D.s (incl i)
  let V : Matrix (Fin n) (Fin m) ℝ := D.V.submatrix id (Fin.castLE hmn)
  refine ⟨D.U, s, V, hD.1, ?_, fun a b hab ↦ hD.2.2.2.1 hab, ?_, ?_⟩
  · rw [Matrix.isOrthonormalCols_iff]
    ext a b
    have hVgram : (D.Vᵀ * D.V) (Fin.castLE hmn a) (Fin.castLE hmn b) =
        (1 : Matrix (Fin n) (Fin n) ℝ) (Fin.castLE hmn a) (Fin.castLE hmn b) :=
      congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hD.2.1) _) _
    simp only [V, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply] at hVgram ⊢
    simpa only [(Fin.castLE_injective hmn).eq_iff] using hVgram
  · intro k
    simp only [Matrix.singularValue_def]
    have hk : (incl k : ℕ) = k := Fin.val_castLE _ k
    simpa only [hk] using hD.singularValues_eq (incl k)
  · have hJ : J = D.eval := hD.2.2.2.2
    rw [hJ, Matrix.FullSVD.eval_def]
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply,
      ← Finset.sum_subset (s₁ := Finset.univ.filter fun b : Fin n ↦ b.1 < m)
        (Finset.subset_univ _)]
    · refine Finset.sum_bij (fun b hb ↦ ⟨b.1, (Finset.mem_filter.mp hb).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
        (fun k _ ↦ ⟨Fin.castLE hmn k,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, Fin.ext rfl⟩)
        (fun b hb ↦ ?_)
      have hbm : b.1 < m := (Finset.mem_filter.mp hb).2
      have hsum_U : (D.U * D.sigmaMatrix) i b = D.U i ⟨b.1, hbm⟩ * s ⟨b.1, hbm⟩ := by
        rw [Matrix.mul_apply, Finset.sum_eq_single ⟨b.1, hbm⟩]
        · simp [Matrix.FullSVD.sigmaMatrix_apply, s, incl]
        · intro a _ ha
          have hne : a.1 ≠ b.1 := fun h ↦ ha (Fin.ext h)
          simp [Matrix.FullSVD.sigmaMatrix_apply, hne]
        · intro h
          exact absurd (Finset.mem_univ _) h
      rw [hsum_U, Matrix.transpose_apply]
      simp [V, Matrix.mul_diagonal]
    · intro b _ hb
      have hbm : ¬ b.1 < m := by simpa using hb
      have hzero : (D.U * D.sigmaMatrix) i b = 0 := by
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        have hne : a.1 ≠ b.1 := fun h ↦ hbm (h ▸ a.2)
        simp [Matrix.FullSVD.sigmaMatrix_apply, hne]
      simp [hzero]

/-- **Row-parallelepiped volume identity** (`lem:prod_singvals`, lines 707–713, `appendix:72-90`):
for a full-row-rank `m × n` matrix `J`, the intrinsic `m`-dimensional Lebesgue volume of the
parallelepiped spanned by its rows equals the product of its `m` singular values. -/
theorem lem_prod_singvals {m n : ℕ} {J : Matrix (Fin m) (Fin n) ℝ} (hrank : J.rank = m) :
    subspaceVol (rowSpace J) (parallelepipedJ J) =
      ENNReal.ofReal (∏ k : Fin m, J.singularValue k) := by
  have hmn : m ≤ n := fullRowRank_le_cols hrank
  obtain ⟨U, s, V, hU, hV, _, hs, hJ⟩ := thinSVD_of_le J hmn
  let R : Matrix (Fin m) (Fin m) ℝ := U * Matrix.diagonal s
  have hVgram : Vᵀ * V = 1 := Matrix.isOrthonormalCols_iff.mp hV
  have hJJT : J * Jᵀ = R * Rᵀ := by
    calc J * Jᵀ = (R * Vᵀ) * (R * Vᵀ)ᵀ := by rw [← hJ]
      _ = R * (Vᵀ * V) * Rᵀ := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = R * Rᵀ := by rw [hVgram, Matrix.mul_one]
  have hdet : (J * Jᵀ).det = R.det ^ 2 := by
    rw [hJJT, Matrix.det_mul, Matrix.det_transpose, sq]
  have hR_abs_det : |R.det| = ∏ k : Fin m, J.singularValue k := by
    rw [Matrix.det_mul, Matrix.det_diagonal, abs_mul, abs_det_of_mem_orthogonalGroup hU,
      one_mul, Finset.abs_prod]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [hs k, abs_of_nonneg (Matrix.singularValue_nonneg J k)]
  rw [subspaceVol_parallelepipedJ hrank, hdet, Real.sqrt_sq_eq_abs, hR_abs_det]

/-- Real-valued **row-parallelepiped volume identity** (`lem:prod_singvals`, lines 707–713):
for a full-row-rank `m × n` matrix `J`, `subspaceVolReal (rowSpace J) (parallelepipedJ J)` equals
`∏ k : Fin m, J.singularValue k`. -/
theorem lem_prod_singvals_real {m n : ℕ} {J : Matrix (Fin m) (Fin n) ℝ} (hrank : J.rank = m) :
    subspaceVolReal (rowSpace J) (parallelepipedJ J) = ∏ k : Fin m, J.singularValue k := by
  rw [subspaceVolReal_def, lem_prod_singvals hrank]
  exact ENNReal.toReal_ofReal (Finset.prod_nonneg fun k _ ↦ Matrix.singularValue_nonneg J k)

end ProdSingvals

/-! ### 4. Cross-Section of Pre-Image Cylinders (`cor:cross_section`) -/

section CrossSection

private lemma isUnit_mul_transpose_of_fullRowRank {m n : ℕ} {J : Matrix (Fin m) (Fin n) ℝ}
    (hrank : J.rank = m) : IsUnit (J * Jᵀ).det := by
  have h : IsUnit (J * Jᴴ) :=
    (Matrix.isUnit_self_mul_conjTranspose_iff_rank_eq_card J).mpr (by simpa using hrank)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  exact (Matrix.isUnit_iff_isUnit_det _).mp h

/-- For a full-row-rank matrix `J : Matrix (Fin m) (Fin n) ℝ`, the Moore–Penrose pseudoinverse
satisfies `J.pinv = Jᵀ * (J * Jᵀ)⁻¹`. -/
theorem pinv_eq_of_fullRowRank {m n : ℕ} {J : Matrix (Fin m) (Fin n) ℝ} (hrank : J.rank = m) :
    J.pinv = Jᵀ * (J * Jᵀ)⁻¹ := by
  have hinj : Function.Injective J.vecMul :=
    (Matrix.rank_eq_card_iff_vecMul_injective J).mp (by simpa using hrank)
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.pinv_eq_of_vecMul_injective hinj

private lemma mul_pinv_eq_one_of_fullRowRank {m n : ℕ} {J : Matrix (Fin m) (Fin n) ℝ}
    (hrank : J.rank = m) : J * J.pinv = 1 := by
  rw [pinv_eq_of_fullRowRank hrank, ← Matrix.mul_assoc]
  exact Matrix.mul_nonsing_inv _ (isUnit_mul_transpose_of_fullRowRank hrank)

/-- The row space of `J.pinvᵀ` equals the row space of `J` when `J.rank = m`. -/
theorem rowSpace_pinv_transpose {m n : ℕ} {J : Matrix (Fin m) (Fin n) ℝ} (hrank : J.rank = m) :
    rowSpace J.pinvᵀ = rowSpace J := by
  rw [rowSpace_eq_range_transpose, Matrix.transpose_transpose, rowSpace_eq_range_transpose,
    pinv_eq_of_fullRowRank hrank]
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨(J * Jᵀ)⁻¹.toEuclideanLin x, (mul_toEuclideanLin Jᵀ (J * Jᵀ)⁻¹ x).symm⟩
  · rintro ⟨z, rfl⟩
    refine ⟨(J * Jᵀ).toEuclideanLin z, ?_⟩
    rw [← mul_toEuclideanLin, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (isUnit_mul_transpose_of_fullRowRank hrank), Matrix.mul_one]

/-- The row space of `J.pinvᵀ` equals `(LinearMap.ker J.toEuclideanLin)ᗮ` when `J.rank = m`. -/
theorem rowSpace_pinv_transpose_eq_orthogonal_ker {m n : ℕ} {J : Matrix (Fin m) (Fin n) ℝ}
    (hrank : J.rank = m) :
    rowSpace J.pinvᵀ = (LinearMap.ker J.toEuclideanLin)ᗮ := by
  rw [rowSpace_pinv_transpose hrank, rowSpace_eq_orthogonal_ker]

/-- `J.pinvᵀ` has full row rank `m` whenever `J` has full row rank `m`. -/
theorem rank_pinv_transpose {m n : ℕ} {J : Matrix (Fin m) (Fin n) ℝ} (hrank : J.rank = m) :
    J.pinvᵀ.rank = m := by
  rw [Matrix.rank_transpose, Matrix.rank_pinv, hrank]

/-- **Cross-section geometry**: when `J.rank = m`, `parallelepipedJ J.pinvᵀ` is the exact
orthogonal cross-section `(J⁻¹(unitCube m)) ∩ (ker J)ᗮ`. -/
theorem parallelepipedJ_pinv_transpose_eq_crossSection {m n : ℕ} {J : Matrix (Fin m) (Fin n) ℝ}
    (hrank : J.rank = m) :
    parallelepipedJ J.pinvᵀ =
      (J.toEuclideanLin ⁻¹' unitCube m) ∩
        ((LinearMap.ker J.toEuclideanLin)ᗮ : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [parallelepipedJ_eq_image, Matrix.transpose_transpose]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨?_, ?_⟩
    · change J.toEuclideanLin (J.pinv.toEuclideanLin y) ∈ unitCube m
      rw [← mul_toEuclideanLin, mul_pinv_eq_one_of_fullRowRank hrank, one_toEuclideanLin]
      exact hy
    · rw [SetLike.mem_coe, ← rowSpace_pinv_transpose_eq_orthogonal_ker hrank,
        rowSpace_eq_range_transpose, Matrix.transpose_transpose]
      exact ⟨y, rfl⟩
  · rintro ⟨hx_cube, hx_orth⟩
    refine ⟨J.toEuclideanLin x, hx_cube, ?_⟩
    let z : EuclideanSpace ℝ (Fin n) := x - J.pinv.toEuclideanLin (J.toEuclideanLin x)
    have hz_ker : z ∈ LinearMap.ker J.toEuclideanLin := by
      rw [LinearMap.mem_ker, map_sub, ← mul_toEuclideanLin, mul_pinv_eq_one_of_fullRowRank hrank,
        one_toEuclideanLin, sub_self]
    have hz_orth : z ∈ (LinearMap.ker J.toEuclideanLin)ᗮ := by
      refine sub_mem hx_orth ?_
      rw [← rowSpace_pinv_transpose_eq_orthogonal_ker hrank, rowSpace_eq_range_transpose,
        Matrix.transpose_transpose]
      exact ⟨J.toEuclideanLin x, rfl⟩
    have hz0 : z = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℝ)]
      exact (Submodule.mem_orthogonal _ _).mp hz_orth z hz_ker
    exact (sub_eq_zero.mp hz0).symm

/-- For full-row-rank `J : Matrix (Fin m) (Fin n) ℝ`, the singular values of `J.pinvᵀ` are the
reciprocals of the singular values of `J` in reverse order:
`J.pinvᵀ.singularValue k = (J.singularValue (Fin.rev k))⁻¹`. -/
theorem singularValue_pinv_transpose {m n : ℕ} {J : Matrix (Fin m) (Fin n) ℝ}
    (hrank : J.rank = m) (k : Fin m) :
    J.pinvᵀ.singularValue k = (J.singularValue (Fin.rev k))⁻¹ := by
  have hmn : m ≤ n := fullRowRank_le_cols hrank
  obtain ⟨U, s, V, hU, hV, hanti, hs, hJ⟩ := thinSVD_of_le J hmn
  have hs_pos : ∀ i : Fin m, 0 < s i := fun i ↦ by
    rw [hs i]
    exact Matrix.singularValue_pos_of_lt_rank (by rw [hrank]; exact i.2)
  have hU_mul : U * Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp hU
  have hU_tmul : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hU
  have hV_tmul : Vᵀ * V = 1 := Matrix.isOrthonormalCols_iff.mp hV
  let sInv : Fin m → ℝ := fun i ↦ (s i)⁻¹
  have hD_inv : Matrix.diagonal s * Matrix.diagonal sInv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply, sInv]
    split_ifs with h
    · exact mul_inv_cancel₀ (hs_pos i).ne'
    · rfl
  have hD_inv' : Matrix.diagonal sInv * Matrix.diagonal s = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply, sInv]
    split_ifs with h
    · exact inv_mul_cancel₀ (hs_pos i).ne'
    · rfl
  let G : Matrix (Fin n) (Fin m) ℝ := V * Matrix.diagonal sInv * Uᵀ
  have hJG : J * G = 1 := by
    calc J * G = (U * Matrix.diagonal s * Vᵀ) * (V * Matrix.diagonal sInv * Uᵀ) := by
          rw [hJ]
      _ = U * (Matrix.diagonal s * ((Vᵀ * V) * Matrix.diagonal sInv)) * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal s * Matrix.diagonal sInv) * Uᵀ := by
          rw [hV_tmul, Matrix.one_mul]
      _ = U * Uᵀ := by rw [hD_inv, Matrix.mul_one]
      _ = 1 := hU_mul
  have hGJ : G * J = V * Vᵀ := by
    calc G * J = (V * Matrix.diagonal sInv * Uᵀ) * (U * Matrix.diagonal s * Vᵀ) := by
          rw [hJ]
      _ = V * (Matrix.diagonal sInv * ((Uᵀ * U) * Matrix.diagonal s)) * Vᵀ := by
          simp only [Matrix.mul_assoc]
      _ = V * (Matrix.diagonal sInv * Matrix.diagonal s) * Vᵀ := by
          rw [hU_tmul, Matrix.one_mul]
      _ = V * Vᵀ := by rw [hD_inv', Matrix.mul_one]
  have hMP : Matrix.IsMoorePenroseInverse J G := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hJG, Matrix.one_mul]
    · rw [Matrix.mul_assoc, hJG, Matrix.mul_one]
    · rw [hJG]; exact Matrix.isHermitian_one
    · rw [hGJ]
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.isHermitian_mul_conjTranspose_self V
  have hG_pinv : J.pinv = G := hMP.eq_pinv.symm
  let Urev : Matrix (Fin n) (Fin m) ℝ := V.submatrix id Fin.rev
  let Vrev : Matrix (Fin m) (Fin m) ℝ := U.submatrix id Fin.rev
  let srev : Fin m → ℝ := fun i ↦ sInv (Fin.rev i)
  let D₀ : Matrix.CompactSVD n m m := ⟨Urev, srev, Vrev⟩
  let Drev : Matrix.CompactSVD n m (min n m) := D₀.castRank (min_eq_right hmn).symm
  have hUrev : Urev.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext a b
    have h := congrFun (congrFun hV_tmul (Fin.rev a)) (Fin.rev b)
    simpa [Urev, Matrix.mul_apply, Matrix.one_apply, Fin.rev_inj] using h
  have hVrev : Vrev.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext a b
    have h := congrFun (congrFun hU_tmul (Fin.rev a)) (Fin.rev b)
    simpa [Vrev, Matrix.mul_apply, Matrix.one_apply, Fin.rev_inj] using h
  have hD₀_eval : D₀.eval = G := by
    rw [Matrix.CompactSVD.eval_def]
    ext i j
    rw [Matrix.mul_apply]
    dsimp only [G]
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
    refine Finset.sum_equiv Fin.revPerm (fun _ ↦ by simp) fun a _ ↦ ?_
    simp [D₀, Urev, Vrev, srev]
  have hD₀_compact : D₀.IsCompactSVD J.pinv :=
    ⟨hUrev, hVrev, fun i ↦ inv_nonneg.mpr (hs_pos _).le, by rw [hG_pinv, hD₀_eval]⟩
  have hanti_rev : Antitone srev := by
    intro a b hab
    exact inv_anti₀ (hs_pos (Fin.rev a)) (hanti (Fin.rev_le_rev.mpr hab))
  have hDrev_thin : Drev.IsOrderedThinSVD J.pinv := by
    refine ⟨hD₀_compact.castRank (min_eq_right hmn).symm, fun a b hab ↦ ?_⟩
    exact hanti_rev (show Fin.cast (min_eq_right hmn) a ≤ Fin.cast (min_eq_right hmn) b from hab)
  have hsing := hDrev_thin.singularValues_eq ⟨k.1, by rw [min_eq_right hmn]; exact k.2⟩
  rw [Matrix.singularValue_transpose]
  dsimp only [Drev, D₀, srev, sInv] at hsing
  have hcast :
      (Fin.cast (min_eq_right hmn) ⟨k.1, by rw [min_eq_right hmn]; exact k.2⟩ : Fin m) = k :=
    Fin.ext rfl
  simpa only [Matrix.singularValue_def, Matrix.CompactSVD.castRank_s, Function.comp_apply,
    hs, hcast] using hsing.symm

/-- **Cross-section volume identity** (`cor:cross_section`, lines 720–729, `appendix:93-108`) in
`ℝ≥0∞`: for full-row-rank `J : Matrix (Fin m) (Fin n) ℝ`, the intrinsic `m`-dimensional volume
of the cross-section `parallelepipedJ J.pinvᵀ` equals `(∏ k, J.singularValue k)⁻¹`. -/
theorem cor_cross_section {m n : ℕ} {J : Matrix (Fin m) (Fin n) ℝ} (hrank : J.rank = m) :
    subspaceVol (rowSpace J.pinvᵀ) (parallelepipedJ J.pinvᵀ) =
      ENNReal.ofReal (∏ k : Fin m, J.singularValue k)⁻¹ := by
  rw [lem_prod_singvals (rank_pinv_transpose hrank)]
  congr 1
  rw [← Finset.prod_inv_distrib]
  refine Finset.prod_equiv Fin.revPerm (fun _ ↦ by simp) fun k _ ↦ ?_
  exact singularValue_pinv_transpose hrank k

/-- Real-valued **cross-section volume identity** (`cor:cross_section`, lines 720–729). -/
theorem cor_cross_section_real {m n : ℕ} {J : Matrix (Fin m) (Fin n) ℝ} (hrank : J.rank = m) :
    subspaceVolReal (rowSpace J.pinvᵀ) (parallelepipedJ J.pinvᵀ) =
      (∏ k : Fin m, J.singularValue k)⁻¹ := by
  rw [subspaceVolReal_def, cor_cross_section hrank]
  exact ENNReal.toReal_ofReal
    (inv_nonneg.mpr (Finset.prod_nonneg fun k _ ↦ Matrix.singularValue_nonneg J k))

end CrossSection

end Papers.arxiv_2506_12157
