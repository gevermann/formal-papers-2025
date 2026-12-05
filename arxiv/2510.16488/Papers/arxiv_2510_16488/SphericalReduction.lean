module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kania, "Parallelepipeds of maximal
   facet area and total edge length in ellipsoids, through prescribed boundary points",
   arXiv:2510.16488 (v4), https://arxiv.org/abs/2510.16488v4. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Papers.arxiv_2510_16488.Parallelepiped

/-!
# Orthotopes, Spherical Reduction, and Metric Functionals

Centred orthotopes, Gram matrices, total $1$-dimensional edge length, total $(n - 1)$-dimensional
facet area, the spherical reduction and classification of parallelepipeds inscribed in
ellipsoids, and the signed column-flip characterization of vertex membership.

## Main declarations

* **Orthotopes, Gram matrix, and metric functionals**: `CentredParallelepiped.ofOrthotope`,
  `CentredParallelepiped.ofOrthotope_edgeVec`, `CentredParallelepiped.ofOrthotope_flipCols`,
  `CentredParallelepiped.ofOrthotope_isInscribed_sphere_iff`,
  `CentredParallelepiped.gramMatrix`, `CentredParallelepiped.gramMatrix_def`,
  `CentredParallelepiped.gramMatrix_apply`, `CentredParallelepiped.posDef_gramMatrix`,
  `CentredParallelepiped.totalEdgeLength`, `CentredParallelepiped.totalEdgeLength_def`,
  `CentredParallelepiped.totalEdgeLength_nonneg`,
  `CentredParallelepiped.totalEdgeLength_flipSigns`,
  `CentredParallelepiped.totalEdgeLength_reindex`,
  `CentredParallelepiped.totalEdgeLength_eq_of_toSet_eq`,
  `CentredParallelepiped.totalFacetArea`, `CentredParallelepiped.totalFacetArea_def`,
  `CentredParallelepiped.totalFacetArea_succ`, `CentredParallelepiped.totalFacetArea_nonneg`,
  `CentredParallelepiped.totalFacetArea_flipSigns`, `CentredParallelepiped.totalFacetArea_reindex`,
  `CentredParallelepiped.totalFacetArea_eq_of_toSet_eq`,
  `totalFacetArea_fin_two_eq_totalEdgeLength`.
* **Spherical reduction and classification**:
  `CentredParallelepiped.isInscribed_ellipsoid_iff_invSqrt_inscribed_sphere`,
  `CentredParallelepiped.isInscribed_map_cfcSqrt_ellipsoid_iff`,
  `CentredParallelepiped.isInscribed_sphere_iff_exists_ofOrthotope`,
  `CentredParallelepiped.isInscribed_ellipsoid_iff_exists_ofOrthotope`,
  `CentredParallelepiped.hasVertex_ofOrthotope_iff`.

## Source correspondence

* `main.tex` (`arXiv:2510.16488v4`):
  - Section 2 (`\label{lem:parametrisation}`, `lines 168–226`):
    `CentredParallelepiped.isInscribed_ellipsoid_iff_invSqrt_inscribed_sphere`,
    `CentredParallelepiped.isInscribed_map_cfcSqrt_ellipsoid_iff`,
    `CentredParallelepiped.isInscribed_sphere_iff_exists_ofOrthotope`,
    `CentredParallelepiped.isInscribed_ellipsoid_iff_exists_ofOrthotope`.
  - Section 3 (`\label{eq:L-formula}`,
    `lines 260–314`):
    `CentredParallelepiped.totalEdgeLength`, `CentredParallelepiped.hasVertex_ofOrthotope_iff`.
  - Section 4 (`\label{eq:S-gram}`, `lines 399–413`):
    `CentredParallelepiped.gramMatrix`, `CentredParallelepiped.totalFacetArea`.
-/

public section

open scoped InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2510_16488

namespace CentredParallelepiped

/-! ### Orthotopes, Gram Matrices, and Edge/Facet Functionals -/

/-- The centred orthotope whose edge vectors are `lam i • orthCol U i`, where `U ∈ O(n)` and
`0 < lam i`. -/
@[expose] def ofOrthotope {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) (lam : Fin n → ℝ) (hlam : ∀ i, 0 < lam i) :
    CentredParallelepiped n where
  edgeVec i := lam i • orthCol U i
  linearIndependent := by
    let u : Fin n → ℝˣ := fun i ↦ Units.mk0 (lam i) (hlam i).ne'
    have hu : (fun i ↦ lam i • orthCol U i) = fun i ↦ (u i : ℝ) • orthCol U i := rfl
    rw [hu]
    exact (orthCol_linearIndependent_of_mem_orthogonalGroup hU).units_smul u

@[simp]
theorem ofOrthotope_edgeVec {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) (lam : Fin n → ℝ) (hlam : ∀ i, 0 < lam i)
    (i : Fin n) :
    (ofOrthotope U hU lam hlam).edgeVec i = lam i • orthCol U i := rfl

/-- Flipping column signs of `U` in `ofOrthotope` corresponds to `flipSigns` on the centred
parallelepiped. -/
theorem ofOrthotope_flipCols {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) (lam : Fin n → ℝ) (hlam : ∀ i, 0 < lam i)
    (ε : Fin n → Bool) :
    ofOrthotope (flipCols U ε) (flipCols_mem_orthogonalGroup hU ε) lam hlam =
      (ofOrthotope U hU lam hlam).flipSigns ε := by
  ext i
  simp [smul_comm]

/-- An orthotope with edge lengths `lam i > 0` is inscribed in the unit sphere if and only if
$\sum_i \lambda_i^2 = 4$. -/
theorem ofOrthotope_isInscribed_sphere_iff {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) (lam : Fin n → ℝ) (hlam : ∀ i, 0 < lam i) :
    (ofOrthotope U hU lam hlam).IsInscribed (Metric.sphere 0 1) ↔ ∑ i, lam i ^ 2 = 4 := by
  have hnorm_vertex : ∀ ε : Fin n → Bool,
      ‖(ofOrthotope U hU lam hlam).vertex ε‖ ^ 2 = (1 / 4 : ℝ) * ∑ i, lam i ^ 2 := by
    intro ε
    rw [vertex_def, norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow,
      ← real_inner_self_eq_norm_sq, sum_inner]
    have horth := orthonormal_orthCol_of_mem_orthogonalGroup hU
    have hdiag : ∀ i,
        ⟪(if ε i then (1 : ℝ) else -1) • (ofOrthotope U hU lam hlam).edgeVec i,
          ∑ j, (if ε j then (1 : ℝ) else -1) • (ofOrthotope U hU lam hlam).edgeVec j⟫_ℝ =
          lam i ^ 2 := by
      intro i
      rw [inner_sum, Finset.sum_eq_single i]
      · simp only [ofOrthotope_edgeVec, real_inner_smul_left, real_inner_smul_right]
        have h1 : ⟪orthCol U i, orthCol U i⟫_ℝ = 1 := by
          rw [inner_orthCol_eq, (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hU,
            Matrix.one_apply_eq]
        rw [h1]
        split_ifs <;> ring
      · intro j _ hij
        simp only [ofOrthotope_edgeVec, real_inner_smul_left, real_inner_smul_right]
        have h0 : ⟪orthCol U i, orthCol U j⟫_ℝ = 0 := by
          simpa [hij.symm] using orthonormal_iff_ite.mp horth i j
        rw [h0]
        ring
      · simp
    simp_rw [hdiag]
    norm_num
  have hmem : ∀ ε : Fin n → Bool,
      (ofOrthotope U hU lam hlam).vertex ε ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↔
        ∑ i, lam i ^ 2 = 4 := by
    intro ε
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      one_pow, hnorm_vertex ε]
    constructor <;> intro h <;> linarith
  simp only [isInscribed_iff, hmem]
  exact ⟨fun h ↦ h (fun _ ↦ true), fun h _ ↦ h⟩

/-- The Gram matrix $G_{ij} = \langle v_i, v_j \rangle$ of the edge vectors of `P`. -/
@[expose] noncomputable def gramMatrix {n : ℕ} (P : CentredParallelepiped n) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.gram ℝ P.edgeVec

theorem gramMatrix_def {n : ℕ} (P : CentredParallelepiped n) :
    P.gramMatrix = Matrix.gram ℝ P.edgeVec := rfl

@[simp]
theorem gramMatrix_apply {n : ℕ} (P : CentredParallelepiped n) (i j : Fin n) :
    P.gramMatrix i j = ⟪P.edgeVec i, P.edgeVec j⟫_ℝ := rfl

/-- The Gram matrix of a centred parallelepiped is positive definite. -/
theorem posDef_gramMatrix {n : ℕ} (P : CentredParallelepiped n) : P.gramMatrix.PosDef :=
  Matrix.posDef_gram_of_linearIndependent P.linearIndependent

/-- Total $1$-dimensional edge length ($1$-skeleton circumference) of `P`:
$L(P) = 2^{n-1} \sum_{i=1}^n \|v_i\|$ for $n \ge 1$, and $0$ for $n = 0$. -/
@[expose] noncomputable def totalEdgeLength {n : ℕ} (P : CentredParallelepiped n) : ℝ :=
  if n = 0 then 0 else 2 ^ (n - 1) * ∑ i, ‖P.edgeVec i‖

theorem totalEdgeLength_def {n : ℕ} (P : CentredParallelepiped n) :
    P.totalEdgeLength = if n = 0 then 0 else 2 ^ (n - 1) * ∑ i, ‖P.edgeVec i‖ := rfl

/-- Total edge length is nonnegative. -/
theorem totalEdgeLength_nonneg {n : ℕ} (P : CentredParallelepiped n) :
    0 ≤ P.totalEdgeLength := by
  rw [totalEdgeLength_def]
  split_ifs
  · exact le_rfl
  · positivity

/-- Flipping edge signs preserves total edge length. -/
@[simp]
theorem totalEdgeLength_flipSigns {n : ℕ} (P : CentredParallelepiped n) (ε : Fin n → Bool) :
    (P.flipSigns ε).totalEdgeLength = P.totalEdgeLength := by
  simp only [totalEdgeLength_def, flipSigns_edgeVec]
  split_ifs
  · rfl
  · congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases ε i <;> simp

/-- Reindexing edges preserves total edge length. -/
@[simp]
theorem totalEdgeLength_reindex {n : ℕ} (P : CentredParallelepiped n) (σ : Equiv.Perm (Fin n)) :
    (P.reindex σ).totalEdgeLength = P.totalEdgeLength := by
  simp only [totalEdgeLength_def, reindex_edgeVec]
  split_ifs
  · rfl
  · congr 1
    exact Fintype.sum_equiv σ _ _ fun _ ↦ rfl

/-- Total edge length depends only on the underlying set `P.toSet`. -/
theorem totalEdgeLength_eq_of_toSet_eq {n : ℕ} {P₁ P₂ : CentredParallelepiped n}
    (h : P₁.toSet = P₂.toSet) : P₁.totalEdgeLength = P₂.totalEdgeLength := by
  obtain ⟨σ, ε, rfl⟩ := toSet_eq_iff.mp h
  rw [totalEdgeLength_flipSigns, totalEdgeLength_reindex]

/-- Total $(n - 1)$-dimensional facet area (hypersurface measure) of `P`:
$S(P) = 2 \sum_{i=1}^n \sqrt{\det G_{-i,-i}}$ for $n \ge 1$, and $0$ for $n = 0$. -/
@[expose] noncomputable def totalFacetArea {n : ℕ} (P : CentredParallelepiped n) : ℝ :=
  match n with
  | 0 => 0
  | k + 1 => 2 * ∑ i : Fin (k + 1), √((P.gramMatrix.submatrix i.succAbove i.succAbove).det)

theorem totalFacetArea_def {n : ℕ} (P : CentredParallelepiped n) :
    P.totalFacetArea =
      match n with
      | 0 => 0
      | k + 1 => 2 * ∑ i : Fin (k + 1),
          √((P.gramMatrix.submatrix i.succAbove i.succAbove).det) := rfl

theorem totalFacetArea_succ {k : ℕ} (P : CentredParallelepiped (k + 1)) :
    P.totalFacetArea =
      2 * ∑ i : Fin (k + 1), √((P.gramMatrix.submatrix i.succAbove i.succAbove).det) := rfl

/-- Total facet area is nonnegative. -/
theorem totalFacetArea_nonneg {n : ℕ} (P : CentredParallelepiped n) : 0 ≤ P.totalFacetArea := by
  cases n with
  | zero => exact le_rfl
  | succ k =>
    rw [totalFacetArea_succ]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)

/-- Flipping edge signs preserves total facet area. -/
@[simp]
theorem totalFacetArea_flipSigns {n : ℕ} (P : CentredParallelepiped n) (ε : Fin n → Bool) :
    (P.flipSigns ε).totalFacetArea = P.totalFacetArea := by
  cases n with
  | zero => rfl
  | succ k =>
    simp only [totalFacetArea_succ]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let s : Fin k → ℝ := fun a ↦ if ε (i.succAbove a) then 1 else -1
    have hsub :
        (P.flipSigns ε).gramMatrix.submatrix i.succAbove i.succAbove =
          Matrix.diagonal s * (P.gramMatrix.submatrix i.succAbove i.succAbove) *
            Matrix.diagonal s := by
      ext a b
      simp only [Matrix.submatrix_apply, gramMatrix_apply, flipSigns_edgeVec,
        real_inner_smul_left, real_inner_smul_right, Matrix.mul_apply, Matrix.diagonal_apply,
        ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_ite, mul_zero,
        Finset.sum_ite_eq, s]
      cases ε (i.succAbove a) <;> cases ε (i.succAbove b) <;> simp
    have hdetD : (Matrix.diagonal s).det ^ 2 = 1 := by
      rw [Matrix.det_diagonal, ← Finset.prod_pow]
      exact Finset.prod_eq_one fun a _ ↦ by cases ε (i.succAbove a) <;> norm_num [s]
    rw [hsub, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← sq, hdetD, one_mul]

/-- Reindexing edges preserves total facet area. -/
@[simp]
theorem totalFacetArea_reindex {n : ℕ} (P : CentredParallelepiped n) (σ : Equiv.Perm (Fin n)) :
    (P.reindex σ).totalFacetArea = P.totalFacetArea := by
  cases n with
  | zero => rfl
  | succ k =>
    simp only [totalFacetArea_succ]
    congr 1
    have hterm : ∀ i : Fin (k + 1),
        ((P.reindex σ).gramMatrix.submatrix i.succAbove i.succAbove).det =
          (P.gramMatrix.submatrix (σ i).succAbove (σ i).succAbove).det := by
      intro i
      have hex : ∀ a : Fin k, ∃ b : Fin k, (σ i).succAbove b = σ (i.succAbove a) :=
        fun a ↦ Fin.exists_succAbove_eq (σ.injective.ne (Fin.succAbove_ne i a))
      let f : Fin k → Fin k := fun a ↦ Classical.choose (hex a)
      have hf : ∀ a, (σ i).succAbove (f a) = σ (i.succAbove a) :=
        fun a ↦ Classical.choose_spec (hex a)
      have hf_inj : Function.Injective f := by
        intro a b hab
        exact Fin.succAbove_right_injective
          (σ.injective ((hf a).symm.trans (congrArg (σ i).succAbove hab |>.trans (hf b))))
      let τ : Equiv.Perm (Fin k) :=
        Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
      have hsub :
          (P.reindex σ).gramMatrix.submatrix i.succAbove i.succAbove =
            (P.gramMatrix.submatrix (σ i).succAbove (σ i).succAbove).submatrix τ τ := by
        ext a b
        have hτa : (σ i).succAbove (τ a) = σ (i.succAbove a) := hf a
        have hτb : (σ i).succAbove (τ b) = σ (i.succAbove b) := hf b
        simp [Matrix.submatrix_apply, gramMatrix_apply, reindex_edgeVec, hτa, hτb]
      rw [hsub, Matrix.det_submatrix_equiv_self]
    simp_rw [hterm]
    exact Fintype.sum_equiv σ _ _ fun _ ↦ rfl

/-- Total facet area depends only on the underlying set `P.toSet`. -/
theorem totalFacetArea_eq_of_toSet_eq {n : ℕ} {P₁ P₂ : CentredParallelepiped n}
    (h : P₁.toSet = P₂.toSet) : P₁.totalFacetArea = P₂.totalFacetArea := by
  obtain ⟨σ, ε, rfl⟩ := toSet_eq_iff.mp h
  rw [totalFacetArea_flipSigns, totalFacetArea_reindex]

/-! ### Spherical Reduction and Classification -/

private lemma cfcSqrt_inv_trans_cfcSqrt {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    let hB := posDef_cfcSqrt hA
    (((CFC.sqrt A)⁻¹.toEuclideanCLE hB.inv.det_pos.ne').toLinearEquiv).trans
        (((CFC.sqrt A).toEuclideanCLE hB.det_pos.ne').toLinearEquiv) =
      LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n)) := by
  intro hB
  ext1 x
  simp only [LinearEquiv.trans_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
    Matrix.toEuclideanCLE_apply, ← Matrix.toEuclideanCLM_apply, LinearEquiv.refl_apply]
  exact Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hB.det_pos.ne' x

private lemma cfcSqrt_trans_cfcSqrt_inv {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    let hB := posDef_cfcSqrt hA
    (((CFC.sqrt A).toEuclideanCLE hB.det_pos.ne').toLinearEquiv).trans
        (((CFC.sqrt A)⁻¹.toEuclideanCLE hB.inv.det_pos.ne').toLinearEquiv) =
      LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n)) := by
  intro hB
  ext1 x
  simp only [LinearEquiv.trans_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
    Matrix.toEuclideanCLE_apply, LinearEquiv.refl_apply]
  have hmul : (CFC.sqrt A)⁻¹ * CFC.sqrt A = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB.det_pos.ne')
  rw [show (CFC.sqrt A)⁻¹.toEuclideanLin ((CFC.sqrt A).toEuclideanLin x) =
      ((CFC.sqrt A)⁻¹ * CFC.sqrt A).toEuclideanLin x by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]]
  simp [hmul]

/-- A centred parallelepiped `P` is inscribed in `ellipsoid A` (`A.PosDef`) if and only if
`(CFC.sqrt A)⁻¹` maps `P` to a centred parallelepiped inscribed in the unit sphere. -/
theorem isInscribed_ellipsoid_iff_invSqrt_inscribed_sphere {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (P : CentredParallelepiped n) :
    P.IsInscribed (ellipsoid A) ↔
      (P.mapLinearEquiv
        ((CFC.sqrt A)⁻¹.toEuclideanCLE (posDef_cfcSqrt hA).inv.det_pos.ne').toLinearEquiv
        ).IsInscribed (Metric.sphere 0 1) := by
  simp only [isInscribed_iff, mapLinearEquiv_vertex, ContinuousLinearEquiv.coe_toLinearEquiv,
    Matrix.toEuclideanCLE_apply]
  refine forall_congr' fun ε ↦ ?_
  exact mem_ellipsoid_iff_inv_sqrt_mem_sphere hA (P.vertex ε)

/-- Conversely, `CFC.sqrt A` maps a centred parallelepiped `Q` to one inscribed in `ellipsoid A`
if and only if `Q` is inscribed in the unit sphere. -/
theorem isInscribed_map_cfcSqrt_ellipsoid_iff {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (Q : CentredParallelepiped n) :
    (Q.mapLinearEquiv
      ((CFC.sqrt A).toEuclideanCLE (posDef_cfcSqrt hA).det_pos.ne').toLinearEquiv
      ).IsInscribed (ellipsoid A) ↔ Q.IsInscribed (Metric.sphere 0 1) := by
  rw [isInscribed_ellipsoid_iff_invSqrt_inscribed_sphere hA, mapLinearEquiv_comp,
    cfcSqrt_trans_cfcSqrt_inv hA, mapLinearEquiv_refl]

/-- A centred parallelepiped `Q` is inscribed in the unit sphere if and only if it is an
orthotope `ofOrthotope U hU lam hlam` with $\sum_i \lambda_i^2 = 4$. -/
theorem isInscribed_sphere_iff_exists_ofOrthotope {n : ℕ} (Q : CentredParallelepiped n) :
    Q.IsInscribed (Metric.sphere 0 1) ↔
      ∃ (U : Matrix (Fin n) (Fin n) ℝ) (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ)
        (lam : Fin n → ℝ) (hlam : ∀ i, 0 < lam i),
        ∑ i, lam i ^ 2 = 4 ∧ Q = ofOrthotope U hU lam hlam := by
  constructor
  · intro hQ
    have hnorm : ∀ ε : Fin n → Bool, ‖Q.vertex ε‖ ^ 2 = 1 := by
      intro ε
      have hmem := mem_sphere_zero_iff_norm.mp (hQ ε)
      rw [hmem, one_pow]
    have horth_edges : ∀ i j : Fin n, i ≠ j → ⟪Q.edgeVec i, Q.edgeVec j⟫_ℝ = 0 := by
      intro i j hij
      let ε₁₁ : Fin n → Bool := fun _ ↦ true
      let ε₀₁ : Fin n → Bool := fun k ↦ if k = i then false else true
      let ε₁₀ : Fin n → Bool := fun k ↦ if k = j then false else true
      let ε₀₀ : Fin n → Bool := fun k ↦ if k = i ∨ k = j then false else true
      have hd1 : Q.vertex ε₁₁ - Q.vertex ε₀₁ = Q.edgeVec i := by
        simp only [vertex_def, ε₁₁, ε₀₁, ← smul_sub, ← Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte, one_smul, Bool.false_eq_true]; module
        · intro b _ hb
          simp [hb]
        · simp
      have hd2 : Q.vertex ε₁₀ - Q.vertex ε₀₀ = Q.edgeVec i := by
        simp only [vertex_def, ε₁₀, ε₀₀, ← smul_sub, ← Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single i]
        · simp only [hij, ↓reduceIte, one_smul, Bool.false_eq_true, true_or]; module
        · intro b _ hb
          by_cases hbj : b = j <;> simp [hb, hbj]
        · simp
      have hdsum : (Q.vertex ε₁₁ + Q.vertex ε₀₁) - (Q.vertex ε₁₀ + Q.vertex ε₀₀) =
          (2 : ℝ) • Q.edgeVec j := by
        simp only [vertex_def, ε₁₁, ε₀₁, ε₁₀, ε₀₀, ← smul_add, ← smul_sub,
          ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single j]
        · simp only [hij.symm, ↓reduceIte, one_smul, Bool.false_eq_true, or_true]; module
        · intro b _ hbj
          by_cases hbi : b = i <;> simp [hbi, hbj, hij]
        · simp
      have hsub_inner : ∀ x y : EuclideanSpace ℝ (Fin n),
          ⟪x + y, x - y⟫_ℝ = ‖x‖ ^ 2 - ‖y‖ ^ 2 := fun x y ↦ by
        rw [inner_add_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
          real_inner_self_eq_norm_sq, real_inner_comm y x]
        ring
      have hi1 : ⟪Q.vertex ε₁₁ + Q.vertex ε₀₁, Q.edgeVec i⟫_ℝ = 0 := by
        rw [← hd1, hsub_inner, hnorm ε₁₁, hnorm ε₀₁, sub_self]
      have hi2 : ⟪Q.vertex ε₁₀ + Q.vertex ε₀₀, Q.edgeVec i⟫_ℝ = 0 := by
        rw [← hd2, hsub_inner, hnorm ε₁₀, hnorm ε₀₀, sub_self]
      have h2inner : (2 : ℝ) * ⟪Q.edgeVec j, Q.edgeVec i⟫_ℝ = 0 := by
        rw [← real_inner_smul_left, ← hdsum, inner_sub_left, hi1, hi2, sub_self]
      rw [real_inner_comm]
      linarith
    let lam : Fin n → ℝ := fun i ↦ ‖Q.edgeVec i‖
    have hlam : ∀ i, 0 < lam i := fun i ↦ norm_pos_iff.mpr (Q.linearIndependent.ne_zero i)
    let U : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun row col ↦ (lam col)⁻¹ * Q.edgeVec col row
    have hUcol : ∀ col, orthCol U col = (lam col)⁻¹ • Q.edgeVec col := by
      intro col
      ext row
      simp [U]
    have hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff']
      ext i j
      rw [← inner_orthCol_eq, hUcol i, hUcol j, real_inner_smul_left, real_inner_smul_right]
      by_cases hij : i = j
      · subst hij
        rw [Matrix.one_apply_eq, real_inner_self_eq_norm_sq]
        have hpos : lam i ≠ 0 := (hlam i).ne'
        change (lam i)⁻¹ * ((lam i)⁻¹ * lam i ^ 2) = 1
        field_simp [hpos]
      · rw [Matrix.one_apply_ne hij, horth_edges i j hij]
        ring
    have hQeq : Q = ofOrthotope U hU lam hlam := by
      ext i
      rw [ofOrthotope_edgeVec, hUcol i, smul_smul, mul_inv_cancel₀ (hlam i).ne', one_smul]
    have hsum4 : ∑ i, lam i ^ 2 = 4 := by
      rw [← ofOrthotope_isInscribed_sphere_iff U hU lam hlam, ← hQeq]
      exact hQ
    exact ⟨U, hU, lam, hlam, hsum4, hQeq⟩
  · rintro ⟨U, hU, lam, hlam, hsum4, rfl⟩
    exact (ofOrthotope_isInscribed_sphere_iff U hU lam hlam).mpr hsum4

/-- A centred parallelepiped `P` is inscribed in `ellipsoid A` (`A.PosDef`) if and only if
`P` is the image under `CFC.sqrt A` of an orthotope `ofOrthotope U hU lam hlam` with
$\sum_i \lambda_i^2 = 4$. -/
theorem isInscribed_ellipsoid_iff_exists_ofOrthotope {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (P : CentredParallelepiped n) :
    P.IsInscribed (ellipsoid A) ↔
      ∃ (U : Matrix (Fin n) (Fin n) ℝ) (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ)
        (lam : Fin n → ℝ) (hlam : ∀ i, 0 < lam i),
        ∑ i, lam i ^ 2 = 4 ∧
          P = (ofOrthotope U hU lam hlam).mapLinearEquiv
            ((CFC.sqrt A).toEuclideanCLE (posDef_cfcSqrt hA).det_pos.ne').toLinearEquiv := by
  let hB := posDef_cfcSqrt hA
  let T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    ((CFC.sqrt A).toEuclideanCLE hB.det_pos.ne').toLinearEquiv
  rw [isInscribed_ellipsoid_iff_invSqrt_inscribed_sphere hA P,
    isInscribed_sphere_iff_exists_ofOrthotope]
  constructor
  · rintro ⟨U, hU, lam, hlam, hsum4, hQ⟩
    refine ⟨U, hU, lam, hlam, hsum4, ?_⟩
    have hmap := congrArg (mapLinearEquiv T) hQ
    rw [mapLinearEquiv_comp, cfcSqrt_inv_trans_cfcSqrt hA, mapLinearEquiv_refl] at hmap
    exact hmap
  · rintro ⟨U, hU, lam, hlam, hsum4, rfl⟩
    refine ⟨U, hU, lam, hlam, hsum4, ?_⟩
    rw [mapLinearEquiv_comp, cfcSqrt_trans_cfcSqrt_inv hA, mapLinearEquiv_refl]

/-- An orthotope `ofOrthotope U hU lam hlam` has `y₀` as a vertex if and only if, after flipping
some column signs of `U` by a sign vector `ε`, the edge lengths are given by
$\lambda_i = 2 \langle (\mathrm{flipCols}\, U\, \varepsilon)_i, y_0 \rangle$. -/
theorem hasVertex_ofOrthotope_iff {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) (lam : Fin n → ℝ) (hlam : ∀ i, 0 < lam i)
    (y₀ : EuclideanSpace ℝ (Fin n)) :
    (ofOrthotope U hU lam hlam).HasVertex y₀ ↔
      ∃ ε : Fin n → Bool, ∀ i, lam i = 2 * ⟪orthCol (flipCols U ε) i, y₀⟫_ℝ := by
  have hreconstruct : ∀ {V : Matrix (Fin n) (Fin n) ℝ},
      V ∈ Matrix.orthogonalGroup (Fin n) ℝ →
      ∑ i, ⟪orthCol V i, y₀⟫_ℝ • orthCol V i = y₀ := by
    intro V hV
    ext j
    have hmul : ∑ i, (Vᵀ *ᵥ y₀.ofLp) i * V j i = (V *ᵥ (Vᵀ *ᵥ y₀.ofLp)) j := by
      simp only [Matrix.mulVec, dotProduct, mul_comm]
    change (∑ i, ⟪orthCol V i, y₀⟫_ℝ • orthCol V i).ofLp j = y₀.ofLp j
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      inner_orthCol_eq_transpose_mulVec]
    change ∑ i, (Vᵀ *ᵥ y₀.ofLp) i * V j i = y₀.ofLp j
    rw [hmul, Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hV,
      Matrix.one_mulVec]
  constructor
  · rintro ⟨ε, hε⟩
    refine ⟨ε, fun i ↦ ?_⟩
    let U' := flipCols U ε
    have hU' : U' ∈ Matrix.orthogonalGroup (Fin n) ℝ := flipCols_mem_orthogonalGroup hU ε
    have hy₀ : (1 / 2 : ℝ) • ∑ j, lam j • orthCol U' j = y₀ := by
      have hflip := ofOrthotope_flipCols U hU lam hlam ε
      have hv : (ofOrthotope U' hU' lam hlam).vertex (fun _ ↦ true) = y₀ := by
        change (ofOrthotope (flipCols U ε) hU' lam hlam).vertex (fun _ ↦ true) = y₀
        rw [hflip, vertex_flipSigns_true, hε]
      simpa [vertex_def] using hv
    have horth := orthonormal_orthCol_of_mem_orthogonalGroup hU'
    have hinner : ⟪orthCol U' i, y₀⟫_ℝ = (1 / 2 : ℝ) * lam i := by
      rw [← hy₀, real_inner_smul_right, inner_sum, Finset.sum_eq_single i]
      · have h1 : ⟪orthCol U' i, orthCol U' i⟫_ℝ = 1 := by
          rw [inner_orthCol_eq, (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hU',
            Matrix.one_apply_eq]
        rw [real_inner_smul_right, h1, mul_one]
      · intro j _ hij
        have h0 : ⟪orthCol U' i, orthCol U' j⟫_ℝ = 0 := by
          simpa [hij.symm] using orthonormal_iff_ite.mp horth i j
        rw [real_inner_smul_right, h0, mul_zero]
      · simp
    linarith
  · rintro ⟨ε, hε⟩
    refine ⟨ε, ?_⟩
    let U' := flipCols U ε
    have hU' : U' ∈ Matrix.orthogonalGroup (Fin n) ℝ := flipCols_mem_orthogonalGroup hU ε
    have hv : (ofOrthotope U hU lam hlam).vertex ε =
        (ofOrthotope U' hU' lam hlam).vertex (fun _ ↦ true) := by
      rw [ofOrthotope_flipCols U hU lam hlam ε, vertex_flipSigns_true]
    rw [hv]
    simp only [vertex_def, ↓reduceIte, one_smul, ofOrthotope_edgeVec]
    have hsum : ∑ i, lam i • orthCol U' i = (2 : ℝ) • y₀ := by
      calc
        ∑ i, lam i • orthCol U' i = ∑ i, (2 * ⟪orthCol U' i, y₀⟫_ℝ) • orthCol U' i :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hε i]
        _ = (2 : ℝ) • ∑ i, ⟪orthCol U' i, y₀⟫_ℝ • orthCol U' i := by
          simp only [Finset.smul_sum, smul_smul]
        _ = (2 : ℝ) • y₀ := by rw [hreconstruct hU']
    rw [hsum, smul_smul]
    norm_num

end CentredParallelepiped

/-- In dimension `2`, total facet area equals total edge length (perimeter) for every centred
parallelogram `P : CentredParallelepiped 2`. -/
theorem totalFacetArea_fin_two_eq_totalEdgeLength (P : CentredParallelepiped 2) :
    P.totalFacetArea = P.totalEdgeLength := by
  rw [CentredParallelepiped.totalFacetArea_succ, CentredParallelepiped.totalEdgeLength_def,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Nat.add_one_sub_one, pow_one, Matrix.det_fin_one, Matrix.submatrix_apply,
    CentredParallelepiped.gramMatrix_apply, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]
  have h0 : (0 : Fin 2).succAbove 0 = 1 := rfl
  have h1 : (1 : Fin 2).succAbove 0 = 0 := rfl
  rw [h0, h1]
  ring

end Papers.arxiv_2510_16488
