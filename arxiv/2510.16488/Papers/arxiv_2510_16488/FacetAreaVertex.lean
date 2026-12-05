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

public import Papers.arxiv_2510_16488.FacetAreaGlobal
public import Papers.arxiv_2510_16488.TotalEdgeLength

/-!
# Vertex-Constrained Total Facet Area in Ellipsoids and Planar Connes–Zagier Recovery

Formalization of the vertex-constrained facet-area identities, bounds, equality
characterizations, planar $2$-dimensional attainment and tangent-hyperplane orthogonality,
barycentric orthonormal basis construction, and the scalar-matrix attainment theorem from
Sections 3–5 of `main.tex` (`arXiv:2510.16488v4`).

## Main declarations

* **Vertex-form facet-area formula**: `exists_flipCols_totalFacetArea_of_hasVertex`.
* **Vertex-constrained bound and equality characterizations**:
  `totalFacetArea_le_maxTotalFacetArea_of_hasVertex`,
  `totalFacetArea_eq_maxTotalFacetArea_of_hasVertex_iff`,
  `totalFacetArea_eq_maxTotalFacetArea_of_hasVertex_fin_two_iff`,
  `exists_inscribed_hasVertex_totalFacetArea_eq_iff`,
  `exists_inscribed_hasVertex_totalFacetArea_eq_iff_barycentric`.
* **Planar 2D attainment, Connes–Zagier ellipse, and orthoptic orthogonality**:
  `exists_inscribed_hasVertex_totalFacetArea_eq_fin_two`,
  `maxTotalFacetArea_fin_two_diagonal`,
  `exists_inscribed_hasVertex_totalFacetArea_eq_fin_two_diagonal`,
  `inner_inv_vertex_eq_zero_of_totalFacetArea_eq_max_fin_two`,
  `exists_fin_three_inscribed_totalFacetArea_eq_max_inner_inv_vertex_ne_zero`.
* **Barycentric orthonormal basis**:
  `exists_mem_orthogonalGroup_barycentric`,
  `inner_eq_inv_sqrt_of_barycentric`.
* **Scalar-matrix vertex-constrained attainment**:
  `exists_inscribed_hasVertex_totalFacetArea_eq_of_scalar`.

## Source correspondence

Read against Sections 3–5 of `main.tex` (`arXiv:2510.16488v4`):

* `\label{eq:vertex-condition}`, and `\label{eq:S-key}`
  (`lines 302–314`, `421–425`):
  `exists_flipCols_totalFacetArea_of_hasVertex`.
* `\label{prop:S-vertex-condition}` / `\label{eq:S-barycentric-condition}` (`lines 544–574`):
  `totalFacetArea_le_maxTotalFacetArea_of_hasVertex`,
  `totalFacetArea_eq_maxTotalFacetArea_of_hasVertex_iff`,
  `totalFacetArea_eq_maxTotalFacetArea_of_hasVertex_fin_two_iff`,
  `exists_inscribed_hasVertex_totalFacetArea_eq_iff`,
  `exists_inscribed_hasVertex_totalFacetArea_eq_iff_barycentric`.
* `\label{cor:S-n2}` (`lines 576–587`) and planar Connes–Zagier / orthoptic property:
  `exists_inscribed_hasVertex_totalFacetArea_eq_fin_two`,
  `maxTotalFacetArea_fin_two_diagonal`,
  `exists_inscribed_hasVertex_totalFacetArea_eq_fin_two_diagonal`,
  `inner_inv_vertex_eq_zero_of_totalFacetArea_eq_max_fin_two`,
  `exists_fin_three_inscribed_totalFacetArea_eq_max_inner_inv_vertex_ne_zero`.
* `\label{def:barycentric}` / `\label{eq:barycentric}` (`lines 529–542`):
  `exists_mem_orthogonalGroup_barycentric`,
  `inner_eq_inv_sqrt_of_barycentric`.
* `\label{prop:revolution}` scalar ball specialization (`lines 589–599`):
  `exists_inscribed_hasVertex_totalFacetArea_eq_of_scalar`.
-/

public section

open scoped InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2510_16488

/-! ### 1. Vertex-Form Facet Area Identity -/

section VertexForm

private lemma posDef_transpose_mul_mul_of_mem_orth {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    (Uᵀ * M * U).PosDef := by
  have hU_inj : Function.Injective U.mulVec := fun x y hxy ↦ by
    have h := congrArg Uᵀ.mulVec hxy
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hU,
      Matrix.one_mulVec, Matrix.one_mulVec] at h
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hM.conjTranspose_mul_mul_same hU_inj

private lemma trace_transpose_mul_mul_of_mem_orth {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ)
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    (Uᵀ * M * U).trace = M.trace := by
  rw [Matrix.trace_mul_comm (Uᵀ * M) U, ← Matrix.mul_assoc,
    (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hU, Matrix.one_mul]

private lemma sum_sq_transpose_mulVec_invSqrt_eq_one_vtx {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ ellipsoid A)
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    ∑ i, (Uᵀ *ᵥ ((CFC.sqrt A)⁻¹.toEuclideanLin x₀).ofLp) i ^ 2 = 1 := by
  let y₀ := (CFC.sqrt A)⁻¹.toEuclideanLin x₀
  have hy₀ : ‖y₀‖ = 1 :=
    mem_sphere_zero_iff_norm.mp ((mem_ellipsoid_iff_inv_sqrt_mem_sphere hA x₀).mp hx₀)
  calc
    ∑ i, (Uᵀ *ᵥ y₀.ofLp) i ^ 2 = ∑ i, ⟪orthCol U i, y₀⟫_ℝ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [inner_orthCol_eq_transpose_mulVec]
    _ = ‖y₀‖ ^ 2 := sum_sq_inner_orthCol_eq_norm_sq hU y₀
    _ = 1 := by rw [hy₀, one_pow]

/-- Expresses the total facet area of an inscribed centred parallelepiped `P` having `x₀` as a
vertex in terms of the positive spherical vertex coordinates `β i = (Uᵀ *ᵥ y₀.ofLp) i`, where
`y₀ = (CFC.sqrt A)⁻¹ x₀` and `U ∈ O(n)` is obtained by flipping column signs so `β i > 0`. -/
theorem exists_flipCols_totalFacetArea_of_hasVertex {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {x₀ : EuclideanSpace ℝ (Fin n)} {P : CentredParallelepiped n}
    (hP : P.IsInscribed (ellipsoid A)) (hvx : P.HasVertex x₀) :
    let y₀ := (CFC.sqrt A)⁻¹.toEuclideanLin x₀
    ∃ (U : Matrix (Fin n) (Fin n) ℝ) (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ)
      (hlam : ∀ i, 0 < 2 * (Uᵀ *ᵥ y₀.ofLp) i),
      (∀ i, 0 < (Uᵀ *ᵥ y₀.ofLp) i) ∧
        P.totalFacetArea =
          2 ^ n * √(A.det) * (∏ j, (Uᵀ *ᵥ y₀.ofLp) j) *
            ∑ i, √((Uᵀ * A⁻¹ * U) i i) / (Uᵀ *ᵥ y₀.ofLp) i ∧
        P.toSet =
          ((CentredParallelepiped.ofOrthotope U hU (fun i ↦ 2 * (Uᵀ *ᵥ y₀.ofLp) i) hlam
            ).mapLinearEquiv
            ((CFC.sqrt A).toEuclideanCLE (posDef_cfcSqrt hA).det_pos.ne').toLinearEquiv).toSet := by
  let y₀ := (CFC.sqrt A)⁻¹.toEuclideanLin x₀
  obtain ⟨U₀, hU₀, lam, hlam₀, _, hPeq⟩ :=
    (CentredParallelepiped.isInscribed_ellipsoid_iff_exists_ofOrthotope hA P).mp hP
  have hvx_y₀ : (CentredParallelepiped.ofOrthotope U₀ hU₀ lam hlam₀).HasVertex y₀ := by
    have hTsymm :
        ((CFC.sqrt A).toEuclideanCLE (posDef_cfcSqrt hA).det_pos.ne').toLinearEquiv.symm x₀ = y₀ :=
      Matrix.toEuclideanCLE_symm_apply (CFC.sqrt A) (posDef_cfcSqrt hA).det_pos.ne' x₀
    rw [hPeq, CentredParallelepiped.hasVertex_mapLinearEquiv_iff, hTsymm] at hvx
    exact hvx
  obtain ⟨ε, hε⟩ := (CentredParallelepiped.hasVertex_ofOrthotope_iff U₀ hU₀ lam hlam₀ y₀).mp hvx_y₀
  let U := flipCols U₀ ε
  have hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ := flipCols_mem_orthogonalGroup hU₀ ε
  have hlam_eq : ∀ i, lam i = 2 * (Uᵀ *ᵥ y₀.ofLp) i := fun i ↦ by
    rw [hε i, inner_orthCol_eq_transpose_mulVec]
  have hlam : ∀ i, 0 < 2 * (Uᵀ *ᵥ y₀.ofLp) i := fun i ↦ hlam_eq i ▸ hlam₀ i
  have hβ : ∀ i, 0 < (Uᵀ *ᵥ y₀.ofLp) i := fun i ↦ by linarith [hlam i]
  have hdiag_flip : ∀ i, (U₀ᵀ * A⁻¹ * U₀) i i = (Uᵀ * A⁻¹ * U) i i := fun i ↦
    (congrFun (flipCols_transpose_mul_diag U₀ A⁻¹ ε) i).symm
  have hS_eq : P.totalFacetArea =
      2 ^ n * √(A.det) * (∏ j, (Uᵀ *ᵥ y₀.ofLp) j) *
        ∑ i, √((Uᵀ * A⁻¹ * U) i i) / (Uᵀ *ᵥ y₀.ofLp) i := by
    rw [hPeq, totalFacetArea_map_ofOrthotope hn hA hU₀ hlam₀]
    have hprod_eq : ∏ j, lam j = 2 ^ n * ∏ j, (Uᵀ *ᵥ y₀.ofLp) j := by
      calc
        ∏ j, lam j = ∏ j, 2 * (Uᵀ *ᵥ y₀.ofLp) j := Finset.prod_congr rfl fun j _ ↦ hlam_eq j
        _ = 2 ^ n * ∏ j, (Uᵀ *ᵥ y₀.ofLp) j := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hsum_eq : ∑ i, √((U₀ᵀ * A⁻¹ * U₀) i i) / lam i =
        (2⁻¹ : ℝ) * ∑ i, √((Uᵀ * A⁻¹ * U) i i) / (Uᵀ *ᵥ y₀.ofLp) i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hlam_eq i, hdiag_flip i]
      ring
    rw [hprod_eq, hsum_eq]
    ring
  have horth_eq : CentredParallelepiped.ofOrthotope U hU (fun i ↦ 2 * (Uᵀ *ᵥ y₀.ofLp) i) hlam =
      (CentredParallelepiped.ofOrthotope U₀ hU₀ lam hlam₀).flipSigns ε := by
    rw [← CentredParallelepiped.ofOrthotope_flipCols U₀ hU₀ lam hlam₀ ε]
    ext i
    simp [U, hlam_eq i]
  refine ⟨U, hU, hlam, hβ, hS_eq, ?_⟩
  rw [hPeq, horth_eq, CentredParallelepiped.mapLinearEquiv_toSet,
    CentredParallelepiped.mapLinearEquiv_toSet, CentredParallelepiped.flipSigns_toSet]

end VertexForm

/-! ### 2. Vertex-Constrained Bound and Equality -/

section VertexBound

private lemma maxTotalFacetArea_eq_mul_rpow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    maxTotalFacetArea n A =
      2 ^ n * √(A.det) * √(A⁻¹.trace) * (n : ℝ) ^ ((2 - (n : ℝ)) / 2) := by
  rw [maxTotalFacetArea_def, show -(((n : ℝ) - 2) / 2) = (2 - (n : ℝ)) / 2 by ring]
  ring

private lemma vertex_sum_cs_le_and_eq_iff {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {β : Fin n → ℝ} (hβ : ∀ i, 0 < β i) :
    (∑ i, √((Uᵀ * A⁻¹ * U) i i) / β i ≤ √(A⁻¹.trace) * √(∑ i, (β i ^ 2)⁻¹)) ∧
    (∑ i, √((Uᵀ * A⁻¹ * U) i i) / β i = √(A⁻¹.trace) * √(∑ i, (β i ^ 2)⁻¹) ↔
      ∀ i j : Fin n, β i * √((Uᵀ * A⁻¹ * U) i i) = β j * √((Uᵀ * A⁻¹ * U) j j)) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hUA_pos : (Uᵀ * A⁻¹ * U).PosDef := posDef_transpose_mul_mul_of_mem_orth hA.inv hU
  let α : Fin n → ℝ := fun i ↦ √((Uᵀ * A⁻¹ * U) i i)
  have hα_pos : ∀ i, 0 < α i := fun i ↦ Real.sqrt_pos.mpr hUA_pos.diag_pos
  have hsum_α_sq : ∑ i, α i ^ 2 = A⁻¹.trace := by
    calc
      ∑ i, α i ^ 2 = ∑ i, (Uᵀ * A⁻¹ * U) i i :=
        Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt hUA_pos.diag_pos.le
      _ = (Uᵀ * A⁻¹ * U).trace := rfl
      _ = A⁻¹.trace := trace_transpose_mul_mul_of_mem_orth A⁻¹ hU
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 α
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ (β i)⁻¹
  have hinner : ⟪u, v⟫_ℝ = ∑ i, α i / β i := by
    simp only [u, v, EuclideanSpace.inner_toLp_toLp, dotProduct, star_trivial, div_eq_mul_inv,
      mul_comm]
  have hnorm_u : ‖u‖ = √(A⁻¹.trace) := by simp [u, EuclideanSpace.norm_eq, hsum_α_sq]
  have hnorm_v : ‖v‖ = √(∑ i, (β i ^ 2)⁻¹) := by simp [v, EuclideanSpace.norm_eq, inv_pow]
  have hcs : ∑ i, α i / β i ≤ √(A⁻¹.trace) * √(∑ i, (β i ^ 2)⁻¹) := by
    simpa [hinner, hnorm_u, hnorm_v] using real_inner_le_norm u v
  refine ⟨hcs, ?_⟩
  rw [← hinner, ← hnorm_u, ← hnorm_v, inner_eq_norm_mul_iff_real]
  constructor
  · intro hvec i j
    have hnorm_v_pos : 0 < ‖v‖ := by
      rw [norm_pos_iff]
      intro hv0
      have hi0 := congrArg (fun w : EuclideanSpace ℝ (Fin n) ↦ w ⟨0, by omega⟩) hv0
      exact (inv_pos.mpr (hβ ⟨0, by omega⟩)).ne' (by simpa [v] using hi0)
    have hcoord : ∀ k : Fin n, ‖v‖ * (β k * α k) = ‖u‖ := fun k ↦ by
      have hk : ‖v‖ * α k = ‖u‖ * (β k)⁻¹ := by
        simpa [u, v] using congrArg (fun w : EuclideanSpace ℝ (Fin n) ↦ w k) hvec
      calc
        ‖v‖ * (β k * α k) = β k * (‖v‖ * α k) := by ring
        _ = β k * (‖u‖ * (β k)⁻¹) := by rw [hk]
        _ = ‖u‖ * (β k * (β k)⁻¹) := by ring
        _ = ‖u‖ := by rw [mul_inv_cancel₀ (hβ k).ne', mul_one]
    exact mul_left_cancel₀ hnorm_v_pos.ne' ((hcoord i).trans (hcoord j).symm)
  · intro hconst
    let i₀ : Fin n := ⟨0, by omega⟩
    let c : ℝ := β i₀ * α i₀
    have hc_pos : 0 < c := mul_pos (hβ i₀) (hα_pos i₀)
    have hu_eq : u = c • v := by
      ext k
      change α k = c * (β k)⁻¹
      have hk : β k * α k = c := hconst k i₀
      calc
        α k = α k * (β k * (β k)⁻¹) := by rw [mul_inv_cancel₀ (hβ k).ne', mul_one]
        _ = (β k * α k) * (β k)⁻¹ := by ring
        _ = c * (β k)⁻¹ := by rw [hk]
    rw [hu_eq, norm_smul, Real.norm_of_nonneg hc_pos.le, smul_smul, mul_comm ‖v‖ c]

private lemma vertexForm_eq_maxTotalFacetArea_iff {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {β : Fin n → ℝ} (hβ : ∀ i, 0 < β i) (hsum1 : ∑ i, β i ^ 2 = 1) :
    2 ^ n * √(A.det) * (∏ j, β j) * ∑ i, √((Uᵀ * A⁻¹ * U) i i) / β i =
        maxTotalFacetArea n A ↔
      (∀ i j : Fin n, β i * √((Uᵀ * A⁻¹ * U) i i) = β j * √((Uᵀ * A⁻¹ * U) j j)) ∧
      (∏ j, β j) * √(∑ i, (β i ^ 2)⁻¹) = (n : ℝ) ^ ((2 - (n : ℝ)) / 2) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨hcs_le, hcs_iff⟩ := vertex_sum_cs_le_and_eq_iff hn hA hU hβ
  have hbeta_le := prod_mul_sqrt_sum_inv_sq_le hn hβ hsum1
  have hc_pos : 0 < (2 : ℝ) ^ n * √(A.det) := by positivity [Real.sqrt_pos.mpr hA.det_pos]
  have htr_pos : 0 < √(A⁻¹.trace) := Real.sqrt_pos.mpr hA.inv.trace_pos
  have hprod_pos : 0 < ∏ j, β j := Finset.prod_pos fun j _ ↦ hβ j
  rw [maxTotalFacetArea_eq_mul_rpow A]
  let S := ∑ i, √((Uᵀ * A⁻¹ * U) i i) / β i
  let R := √(∑ i, (β i ^ 2)⁻¹)
  let P_β := ∏ j, β j
  let B_n := (n : ℝ) ^ ((2 - (n : ℝ)) / 2)
  have hstep1 : 2 ^ n * √(A.det) * P_β * S ≤
      2 ^ n * √(A.det) * √(A⁻¹.trace) * (P_β * R) := by
    calc
      2 ^ n * √(A.det) * P_β * S ≤ 2 ^ n * √(A.det) * P_β * (√(A⁻¹.trace) * R) :=
        mul_le_mul_of_nonneg_left hcs_le (mul_pos hc_pos hprod_pos).le
      _ = 2 ^ n * √(A.det) * √(A⁻¹.trace) * (P_β * R) := by ring
  have hstep2 : 2 ^ n * √(A.det) * √(A⁻¹.trace) * (P_β * R) ≤
      2 ^ n * √(A.det) * √(A⁻¹.trace) * B_n :=
    mul_le_mul_of_nonneg_left hbeta_le (mul_pos hc_pos htr_pos).le
  rw [← hcs_iff]
  constructor
  · intro heq
    have hmid1 : 2 ^ n * √(A.det) * P_β * S =
        2 ^ n * √(A.det) * √(A⁻¹.trace) * (P_β * R) :=
      le_antisymm hstep1 (heq ▸ hstep2)
    have hmid2 : 2 ^ n * √(A.det) * √(A⁻¹.trace) * (P_β * R) =
        2 ^ n * √(A.det) * √(A⁻¹.trace) * B_n :=
      le_antisymm hstep2 (heq ▸ hstep1)
    have h1 : S = √(A⁻¹.trace) * R :=
      mul_left_cancel₀ (mul_pos hc_pos hprod_pos).ne' (by linarith)
    have h2 : P_β * R = B_n :=
      mul_left_cancel₀ (mul_pos hc_pos htr_pos).ne' hmid2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    change S = √(A⁻¹.trace) * R at h1
    change P_β * R = B_n at h2
    change 2 ^ n * √(A.det) * P_β * S = 2 ^ n * √(A.det) * √(A⁻¹.trace) * B_n
    calc
      2 ^ n * √(A.det) * P_β * S = 2 ^ n * √(A.det) * P_β * (√(A⁻¹.trace) * R) := by rw [h1]
      _ = 2 ^ n * √(A.det) * √(A⁻¹.trace) * (P_β * R) := by ring
      _ = 2 ^ n * √(A.det) * √(A⁻¹.trace) * B_n := by rw [h2]

/-- Every centred parallelepiped inscribed in `ellipsoid A` (`1 ≤ n`, `A.PosDef`) and having a
prescribed boundary point `x₀ ∈ ellipsoid A` as a vertex satisfies
`P.totalFacetArea ≤ maxTotalFacetArea n A`. -/
theorem totalFacetArea_le_maxTotalFacetArea_of_hasVertex {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ ellipsoid A)
    {P : CentredParallelepiped n} (hP : P.IsInscribed (ellipsoid A)) (hvx : P.HasVertex x₀) :
    P.totalFacetArea ≤ maxTotalFacetArea n A := by
  obtain ⟨U, hU, _, hβ, hS_eq, _⟩ := exists_flipCols_totalFacetArea_of_hasVertex hn hA hP hvx
  let β : Fin n → ℝ := fun i ↦ (Uᵀ *ᵥ ((CFC.sqrt A)⁻¹.toEuclideanLin x₀).ofLp) i
  have hsum1 : ∑ i, β i ^ 2 = 1 := sum_sq_transpose_mulVec_invSqrt_eq_one_vtx hA hx₀ hU
  obtain ⟨hcs_le, -⟩ := vertex_sum_cs_le_and_eq_iff hn hA hU hβ
  have hbeta_le := prod_mul_sqrt_sum_inv_sq_le hn hβ hsum1
  have hprod_pos : 0 < ∏ j, β j := Finset.prod_pos fun j _ ↦ hβ j
  rw [hS_eq, maxTotalFacetArea_eq_mul_rpow A]
  calc
    2 ^ n * √(A.det) * (∏ j, β j) * ∑ i, √((Uᵀ * A⁻¹ * U) i i) / β i ≤
        2 ^ n * √(A.det) * (∏ j, β j) * (√(A⁻¹.trace) * √(∑ i, (β i ^ 2)⁻¹)) :=
      mul_le_mul_of_nonneg_left hcs_le (by positivity)
    _ = 2 ^ n * √(A.det) * √(A⁻¹.trace) * ((∏ j, β j) * √(∑ i, (β i ^ 2)⁻¹)) := by ring
    _ ≤ 2 ^ n * √(A.det) * √(A⁻¹.trace) * (n : ℝ) ^ ((2 - (n : ℝ)) / 2) :=
      mul_le_mul_of_nonneg_left hbeta_le (by positivity)

/-- For `3 ≤ n`, positive-definite `A`, `x₀ ∈ ellipsoid A`, and an inscribed centred
parallelepiped `P` having `x₀` as a vertex, equality `P.totalFacetArea = maxTotalFacetArea n A`
holds if and only if there exists `U ∈ O(n)` with barycentric spherical coordinates
`(Uᵀ *ᵥ y₀.ofLp) i = 1 / √n`, equalized inverse-ellipsoid diagonal
`(Uᵀ * A⁻¹ * U) i i = A⁻¹.trace / n`, and `P.toSet` matching the `CFC.sqrt A`-image of
`ofOrthotope U hU (fun i ↦ 2 * (Uᵀ *ᵥ y₀.ofLp) i) hlam`. -/
theorem totalFacetArea_eq_maxTotalFacetArea_of_hasVertex_iff {n : ℕ} (hn : 3 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ ellipsoid A)
    {P : CentredParallelepiped n} (hP : P.IsInscribed (ellipsoid A)) (hvx : P.HasVertex x₀) :
    P.totalFacetArea = maxTotalFacetArea n A ↔
      let y₀ := (CFC.sqrt A)⁻¹.toEuclideanLin x₀
      ∃ (U : Matrix (Fin n) (Fin n) ℝ) (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ)
        (hlam : ∀ i, 0 < 2 * (Uᵀ *ᵥ y₀.ofLp) i),
        (∀ i, (Uᵀ *ᵥ y₀.ofLp) i = 1 / √(n : ℝ)) ∧
        (∀ i, (Uᵀ * A⁻¹ * U) i i = A⁻¹.trace / (n : ℝ)) ∧
        P.toSet =
          ((CentredParallelepiped.ofOrthotope U hU (fun i ↦ 2 * (Uᵀ *ᵥ y₀.ofLp) i) hlam
            ).mapLinearEquiv
            ((CFC.sqrt A).toEuclideanCLE (posDef_cfcSqrt hA).det_pos.ne').toLinearEquiv).toSet := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  let y₀ := (CFC.sqrt A)⁻¹.toEuclideanLin x₀
  constructor
  · intro heq
    obtain ⟨U, hU, hlam, hβ, hS_eq, hset⟩ :=
      exists_flipCols_totalFacetArea_of_hasVertex hn1 hA hP hvx
    let β : Fin n → ℝ := fun i ↦ (Uᵀ *ᵥ y₀.ofLp) i
    have hsum1 : ∑ i, β i ^ 2 = 1 := sum_sq_transpose_mulVec_invSqrt_eq_one_vtx hA hx₀ hU
    rw [hS_eq] at heq
    obtain ⟨hpair, hbeta⟩ := (vertexForm_eq_maxTotalFacetArea_iff hn1 hA hU hβ hsum1).mp heq
    have hβ_const : ∀ i, β i = 1 / √(n : ℝ) :=
      (prod_mul_sqrt_sum_inv_sq_eq_iff hn hβ hsum1).mp hbeta
    have hUA_pos : (Uᵀ * A⁻¹ * U).PosDef := posDef_transpose_mul_mul_of_mem_orth hA.inv hU
    have hsqrt_ne : (1 / √(n : ℝ)) ≠ 0 := (div_pos one_pos (Real.sqrt_pos.mpr hn_pos)).ne'
    have hdiag_const : ∀ i j : Fin n, (Uᵀ * A⁻¹ * U) i i = (Uᵀ * A⁻¹ * U) j j := by
      intro i j
      have hsqrt_eq : √((Uᵀ * A⁻¹ * U) i i) = √((Uᵀ * A⁻¹ * U) j j) := by
        have hij := hpair i j
        change β i * √((Uᵀ * A⁻¹ * U) i i) = β j * √((Uᵀ * A⁻¹ * U) j j) at hij
        rw [hβ_const i, hβ_const j] at hij
        exact mul_left_cancel₀ hsqrt_ne hij
      have hsq := congrArg (fun t ↦ t ^ 2) hsqrt_eq
      simpa only [Real.sq_sqrt hUA_pos.diag_pos.le] using hsq
    have hdiag_eq : ∀ i, (Uᵀ * A⁻¹ * U) i i = A⁻¹.trace / (n : ℝ) := by
      intro i
      have htr : A⁻¹.trace = (n : ℝ) * (Uᵀ * A⁻¹ * U) i i := by
        calc
          A⁻¹.trace = (Uᵀ * A⁻¹ * U).trace :=
            (trace_transpose_mul_mul_of_mem_orth A⁻¹ hU).symm
          _ = ∑ j, (Uᵀ * A⁻¹ * U) j j := rfl
          _ = ∑ _j : Fin n, (Uᵀ * A⁻¹ * U) i i :=
            Finset.sum_congr rfl fun j _ ↦ hdiag_const j i
          _ = (n : ℝ) * (Uᵀ * A⁻¹ * U) i i := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [htr, mul_div_cancel_left₀ _ hn_pos.ne']
    exact ⟨U, hU, hlam, hβ_const, hdiag_eq, hset⟩
  · rintro ⟨U, hU, hlam, hβ_const, hdiag_eq, hset⟩
    let β : Fin n → ℝ := fun i ↦ (Uᵀ *ᵥ y₀.ofLp) i
    have hβ : ∀ i, 0 < β i := fun i ↦ by
      change 0 < (Uᵀ *ᵥ y₀.ofLp) i
      rw [hβ_const i]
      exact div_pos one_pos (Real.sqrt_pos.mpr hn_pos)
    have hsum1 : ∑ i, β i ^ 2 = 1 := sum_sq_transpose_mulVec_invSqrt_eq_one_vtx hA hx₀ hU
    rw [CentredParallelepiped.totalFacetArea_eq_of_toSet_eq hset,
      totalFacetArea_map_ofOrthotope hn1 hA hU hlam]
    have hprod_eq : ∏ j, (2 * β j) = 2 ^ n * ∏ j, β j := by
      calc
        ∏ j, (2 * β j) = (∏ _j : Fin n, (2 : ℝ)) * ∏ j, β j := Finset.prod_mul_distrib
        _ = 2 ^ n * ∏ j, β j := by simp [Finset.prod_const]
    have hsum_eq : ∑ i, √((Uᵀ * A⁻¹ * U) i i) / (2 * β i) =
        (2⁻¹ : ℝ) * ∑ i, √((Uᵀ * A⁻¹ * U) i i) / β i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hrewrite :
        2 * √(A.det) * (∏ j, 2 * β j) * ∑ i, √((Uᵀ * A⁻¹ * U) i i) / (2 * β i) =
          2 ^ n * √(A.det) * (∏ j, β j) * ∑ i, √((Uᵀ * A⁻¹ * U) i i) / β i := by
      rw [hprod_eq, hsum_eq]
      ring
    rw [hrewrite, vertexForm_eq_maxTotalFacetArea_iff hn1 hA hU hβ hsum1]
    refine ⟨?_, ?_⟩
    · intro i j
      dsimp only [β]
      rw [hβ_const i, hβ_const j, hdiag_eq i, hdiag_eq j]
    · exact (prod_mul_sqrt_sum_inv_sq_eq_iff hn hβ hsum1).mpr hβ_const

/-- In dimension `2`, for positive-definite `A`, `x₀ ∈ ellipsoid A`, and an inscribed centred
parallelogram `P` having `x₀` as a vertex, equality `P.totalFacetArea = maxTotalFacetArea 2 A` holds
if and only if there exists `U ∈ O(2)` with positive spherical vertex coordinates
`β i = (Uᵀ *ᵥ y₀.ofLp) i > 0` satisfying `β 0 * √((Uᵀ * A⁻¹ * U) 0 0) = β 1 * √((Uᵀ * A⁻¹ * U) 1 1)`
and matching `P.toSet`. -/
theorem totalFacetArea_eq_maxTotalFacetArea_of_hasVertex_fin_two_iff
    {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.PosDef)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ ellipsoid A)
    {P : CentredParallelepiped 2} (hP : P.IsInscribed (ellipsoid A)) (hvx : P.HasVertex x₀) :
    P.totalFacetArea = maxTotalFacetArea 2 A ↔
      let y₀ := (CFC.sqrt A)⁻¹.toEuclideanLin x₀
      ∃ (U : Matrix (Fin 2) (Fin 2) ℝ) (hU : U ∈ Matrix.orthogonalGroup (Fin 2) ℝ)
        (hlam : ∀ i, 0 < 2 * (Uᵀ *ᵥ y₀.ofLp) i),
        (∀ i, 0 < (Uᵀ *ᵥ y₀.ofLp) i) ∧
        (Uᵀ *ᵥ y₀.ofLp) 0 * √((Uᵀ * A⁻¹ * U) 0 0) =
          (Uᵀ *ᵥ y₀.ofLp) 1 * √((Uᵀ * A⁻¹ * U) 1 1) ∧
        P.toSet =
          ((CentredParallelepiped.ofOrthotope U hU (fun i ↦ 2 * (Uᵀ *ᵥ y₀.ofLp) i) hlam
            ).mapLinearEquiv
            ((CFC.sqrt A).toEuclideanCLE (posDef_cfcSqrt hA).det_pos.ne').toLinearEquiv).toSet := by
  let y₀ := (CFC.sqrt A)⁻¹.toEuclideanLin x₀
  constructor
  · intro heq
    obtain ⟨U, hU, hlam, hβ, hS_eq, hset⟩ :=
      exists_flipCols_totalFacetArea_of_hasVertex (by omega) hA hP hvx
    let β : Fin 2 → ℝ := fun i ↦ (Uᵀ *ᵥ y₀.ofLp) i
    have hsum1 : ∑ i, β i ^ 2 = 1 := sum_sq_transpose_mulVec_invSqrt_eq_one_vtx hA hx₀ hU
    rw [hS_eq] at heq
    obtain ⟨hpair, -⟩ := (vertexForm_eq_maxTotalFacetArea_iff (by omega) hA hU hβ hsum1).mp heq
    exact ⟨U, hU, hlam, hβ, hpair 0 1, hset⟩
  · rintro ⟨U, hU, hlam, hβ, h01, hset⟩
    let β : Fin 2 → ℝ := fun i ↦ (Uᵀ *ᵥ y₀.ofLp) i
    have hsum1 : ∑ i, β i ^ 2 = 1 := sum_sq_transpose_mulVec_invSqrt_eq_one_vtx hA hx₀ hU
    rw [CentredParallelepiped.totalFacetArea_eq_of_toSet_eq hset,
      totalFacetArea_map_ofOrthotope (by omega) hA hU hlam]
    have hprod_eq : ∏ j, (2 * β j) = 2 ^ 2 * ∏ j, β j := by
      calc
        ∏ j, (2 * β j) = (∏ _j : Fin 2, (2 : ℝ)) * ∏ j, β j := Finset.prod_mul_distrib
        _ = 2 ^ 2 * ∏ j, β j := by simp [Finset.prod_const]
    have hsum_eq : ∑ i, √((Uᵀ * A⁻¹ * U) i i) / (2 * β i) =
        (2⁻¹ : ℝ) * ∑ i, √((Uᵀ * A⁻¹ * U) i i) / β i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hrewrite :
        2 * √(A.det) * (∏ j, 2 * β j) * ∑ i, √((Uᵀ * A⁻¹ * U) i i) / (2 * β i) =
          2 ^ 2 * √(A.det) * (∏ j, β j) * ∑ i, √((Uᵀ * A⁻¹ * U) i i) / β i := by
      rw [hprod_eq, hsum_eq]
      ring
    rw [hrewrite, vertexForm_eq_maxTotalFacetArea_iff (by omega) hA hU hβ hsum1]
    refine ⟨?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j
      · rfl
      · exact h01
      · exact h01.symm
      · rfl
    · rw [prod_mul_sqrt_sum_inv_sq_fin_two hβ hsum1]
      norm_num

/-- Proposition `prop:S-vertex-condition`: for `3 ≤ n`,
positive-definite `A`, and `x₀ ∈ ellipsoid A`, there exists an inscribed centred parallelepiped
having `x₀` as a vertex and attaining `maxTotalFacetArea n A` if and only if there exists
`U ∈ O(n)` satisfying `(Uᵀ *ᵥ y₀.ofLp) i = 1 / √n` and `(Uᵀ * A⁻¹ * U) i i = A⁻¹.trace / n`
for all `i`, where `y₀ = (CFC.sqrt A)⁻¹ x₀`. -/
theorem exists_inscribed_hasVertex_totalFacetArea_eq_iff {n : ℕ} (hn : 3 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ ellipsoid A) :
    (∃ P : CentredParallelepiped n,
      P.IsInscribed (ellipsoid A) ∧
      P.HasVertex x₀ ∧
      P.totalFacetArea = maxTotalFacetArea n A) ↔
      let y₀ := (CFC.sqrt A)⁻¹.toEuclideanLin x₀
      ∃ U ∈ Matrix.orthogonalGroup (Fin n) ℝ,
        (∀ i, (Uᵀ *ᵥ y₀.ofLp) i = 1 / √(n : ℝ)) ∧
        ∀ i, (Uᵀ * A⁻¹ * U) i i = A⁻¹.trace / (n : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  let y₀ := (CFC.sqrt A)⁻¹.toEuclideanLin x₀
  constructor
  · rintro ⟨P, hP, hvx, heq⟩
    obtain ⟨U, hU, _, hβ, hdiag, _⟩ :=
      (totalFacetArea_eq_maxTotalFacetArea_of_hasVertex_iff hn hA hx₀ hP hvx).mp heq
    exact ⟨U, hU, hβ, hdiag⟩
  · rintro ⟨U, hU, hβ, hdiag⟩
    let lam : Fin n → ℝ := fun i ↦ 2 * (Uᵀ *ᵥ y₀.ofLp) i
    have hlam : ∀ i, 0 < lam i := fun i ↦ by
      dsimp only [lam]
      rw [hβ i]
      exact mul_pos zero_lt_two (div_pos one_pos hsqrt_pos)
    have hsum4 : ∑ i, lam i ^ 2 = 4 := by
      have hsum1 : ∑ i, (Uᵀ *ᵥ y₀.ofLp) i ^ 2 = 1 :=
        sum_sq_transpose_mulVec_invSqrt_eq_one_vtx hA hx₀ hU
      calc
        ∑ i, lam i ^ 2 = 4 * ∑ i, (Uᵀ *ᵥ y₀.ofLp) i ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [lam]; ring
        _ = 4 := by rw [hsum1, mul_one]
    let T := ((CFC.sqrt A).toEuclideanCLE (posDef_cfcSqrt hA).det_pos.ne').toLinearEquiv
    let P := (CentredParallelepiped.ofOrthotope U hU lam hlam).mapLinearEquiv T
    have hP : P.IsInscribed (ellipsoid A) :=
      (CentredParallelepiped.isInscribed_ellipsoid_iff_exists_ofOrthotope hA P).mpr
        ⟨U, hU, lam, hlam, hsum4, rfl⟩
    have hvx : P.HasVertex x₀ := by
      have hTsymm : T.symm x₀ = y₀ :=
        Matrix.toEuclideanCLE_symm_apply (CFC.sqrt A) (posDef_cfcSqrt hA).det_pos.ne' x₀
      rw [CentredParallelepiped.hasVertex_mapLinearEquiv_iff, hTsymm,
        CentredParallelepiped.hasVertex_ofOrthotope_iff]
      refine ⟨fun _ ↦ true, fun i ↦ ?_⟩
      have hflip : flipCols U (fun _ ↦ true) = U := by
        ext r s
        simp
      rw [hflip, inner_orthCol_eq_transpose_mulVec]
    have hmax : P.totalFacetArea = maxTotalFacetArea n A :=
      (totalFacetArea_eq_maxTotalFacetArea_of_hasVertex_iff hn hA hx₀ hP hvx).mpr
        ⟨U, hU, hlam, hβ, hdiag, rfl⟩
    exact ⟨P, hP, hvx, hmax⟩

private lemma barycentric_iff_transpose_mulVec_eq_inv_sqrt {n : ℕ}
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (y₀ : EuclideanSpace ℝ (Fin n)) :
    (1 / √(n : ℝ)) • ∑ i, orthCol U i = y₀ ↔
      ∀ i, (Uᵀ *ᵥ y₀.ofLp) i = 1 / √(n : ℝ) := by
  constructor
  · intro hbary i
    rw [← inner_orthCol_eq_transpose_mulVec, real_inner_comm, ← hbary, real_inner_smul_left,
      sum_inner]
    have horth : ∀ j : Fin n, ⟪orthCol U j, orthCol U i⟫_ℝ = if j = i then 1 else 0 :=
      fun j ↦ orthonormal_iff_ite.mp (orthonormal_orthCol_of_mem_orthogonalGroup hU) j i
    simp [horth]
  · intro hcoord
    ext j
    have hmul : ∑ i, (Uᵀ *ᵥ y₀.ofLp) i * U j i = (U *ᵥ (Uᵀ *ᵥ y₀.ofLp)) j := by
      simp only [Matrix.mulVec, dotProduct, mul_comm]
    have hreconstruct :
        (∑ i, (Uᵀ *ᵥ y₀.ofLp) i • orthCol U i).ofLp j = y₀.ofLp j := by
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        orthCol_apply]
      rw [hmul, Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hU,
        Matrix.one_mulVec]
    have hcongr :
        ((1 / √(n : ℝ)) • ∑ i, orthCol U i).ofLp j =
          (∑ i, (Uᵀ *ᵥ y₀.ofLp) i • orthCol U i).ofLp j := by
      rw [Finset.smul_sum]
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hcoord i]
    exact hcongr.trans hreconstruct

/-- Proposition `prop:S-vertex-condition` (barycentric basis form): for `3 ≤ n`,
positive-definite `A`, and `x₀ ∈ ellipsoid A`,
there exists an inscribed centred parallelepiped having `x₀` as a vertex and attaining
`maxTotalFacetArea n A` if and only if there exists `U ∈ O(n)` barycentric with respect to
`y₀ = (CFC.sqrt A)⁻¹ x₀` satisfying `(Uᵀ * A⁻¹ * U) i i = A⁻¹.trace / n` for all `i`. -/
theorem exists_inscribed_hasVertex_totalFacetArea_eq_iff_barycentric {n : ℕ} (hn : 3 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ ellipsoid A) :
    (∃ P : CentredParallelepiped n,
      P.IsInscribed (ellipsoid A) ∧
      P.HasVertex x₀ ∧
      P.totalFacetArea = maxTotalFacetArea n A) ↔
      let y₀ := (CFC.sqrt A)⁻¹.toEuclideanLin x₀
      ∃ U ∈ Matrix.orthogonalGroup (Fin n) ℝ,
        (1 / √(n : ℝ)) • ∑ i, orthCol U i = y₀ ∧
        ∀ i, (Uᵀ * A⁻¹ * U) i i = A⁻¹.trace / (n : ℝ) := by
  rw [exists_inscribed_hasVertex_totalFacetArea_eq_iff hn hA hx₀]
  refine exists_congr fun U ↦ and_congr_right fun hU ↦ ?_
  exact and_congr_left fun _ ↦ (barycentric_iff_transpose_mulVec_eq_inv_sqrt hU _).symm

end VertexBound

/-! ### 3. Planar `cor:S-n2` and the Orthoptic Property -/

section PlanarCaseAndRemarks

/-- Corollary `cor:S-n2`: for `n = 2`, positive-definite `A`, and any `x₀ ∈ ellipsoid A`,
there exists an inscribed parallelogram `P` having `x₀` as a vertex that attains
`maxTotalFacetArea 2 A = 4 * √(A.det) * √(A⁻¹.trace) = 4 * √(A.trace)`. -/
theorem exists_inscribed_hasVertex_totalFacetArea_eq_fin_two
    {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.PosDef)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ ellipsoid A) :
    ∃ P : CentredParallelepiped 2,
      P.IsInscribed (ellipsoid A) ∧
      P.HasVertex x₀ ∧
      P.totalFacetArea = maxTotalFacetArea 2 A ∧
      P.totalFacetArea = 4 * √(A.det) * √(A⁻¹.trace) ∧
      P.totalFacetArea = 4 * √(A.trace) := by
  obtain ⟨P, hP, hvx, hL⟩ := exists_inscribed_hasVertex_totalEdgeLength_eq_fin_two hA hx₀
  have hS_tr : P.totalFacetArea = 4 * √(A.trace) := by
    rw [totalFacetArea_fin_two_eq_totalEdgeLength, hL, maxTotalEdgeLength_def]
    norm_num
  have hmax : maxTotalFacetArea 2 A = 4 * √(A.det) * √(A⁻¹.trace) := by
    rw [maxTotalFacetArea_def]
    norm_num
  have hS_det : P.totalFacetArea = 4 * √(A.det) * √(A⁻¹.trace) := by
    rw [hS_tr, ← sqrt_det_mul_sqrt_trace_inv_fin_two hA]
    ring
  exact ⟨P, hP, hvx, hS_det.trans hmax.symm, hS_det, hS_tr⟩

/-- For positive semiaxes `0 < a` and `0 < b`, `maxTotalFacetArea 2` on the diagonal ellipse
matrix `Matrix.diagonal ![a ^ 2, b ^ 2]` equals `4 * √(a ^ 2 + b ^ 2)`. -/
theorem maxTotalFacetArea_fin_two_diagonal {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    maxTotalFacetArea 2 (Matrix.diagonal ![a ^ 2, b ^ 2]) = 4 * √(a ^ 2 + b ^ 2) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![a ^ 2, b ^ 2]
  have hA : A.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by
    fin_cases i
    · exact sq_pos_of_pos ha
    · exact sq_pos_of_pos hb
  rw [maxTotalFacetArea_def]
  have hc : (2 : ℝ) ^ 2 * (2 : ℝ) ^ (-(((2 : ℝ) - 2) / 2)) = 4 := by norm_num
  calc
    2 ^ 2 * (2 : ℝ) ^ (-(((2 : ℝ) - 2) / 2)) * √(A.det) * √(A⁻¹.trace)
        = 4 * (√(A.det) * √(A⁻¹.trace)) := by rw [mul_assoc _ √(A.det), hc]
    _ = 4 * √(A.trace) := by rw [sqrt_det_mul_sqrt_trace_inv_fin_two hA]
    _ = 4 * √(a ^ 2 + b ^ 2) := by rw [Matrix.trace_fin_two]; simp [A]

/-- Planar Connes–Zagier ellipse specialization (`cor:S-n2`, `cor:CZ`): for an ellipse with
semiaxes `0 < a` and `0 < b` represented by `A = Matrix.diagonal ![a ^ 2, b ^ 2]` and any
boundary point `x₀`, there exists an inscribed parallelogram through `x₀` attaining the
maximal perimeter `4 * √(a ^ 2 + b ^ 2)`. -/
theorem exists_inscribed_hasVertex_totalFacetArea_eq_fin_two_diagonal {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : x₀ ∈ ellipsoid (Matrix.diagonal ![a ^ 2, b ^ 2])) :
    ∃ P : CentredParallelepiped 2,
      P.IsInscribed (ellipsoid (Matrix.diagonal ![a ^ 2, b ^ 2])) ∧
      P.HasVertex x₀ ∧
      P.totalFacetArea = maxTotalFacetArea 2 (Matrix.diagonal ![a ^ 2, b ^ 2]) ∧
      P.totalFacetArea = 4 * √(a ^ 2 + b ^ 2) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![a ^ 2, b ^ 2]
  have hA : A.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by
    fin_cases i
    · exact sq_pos_of_pos ha
    · exact sq_pos_of_pos hb
  obtain ⟨P, hP, hvx, hmax, _, htr⟩ :=
    exists_inscribed_hasVertex_totalFacetArea_eq_fin_two hA hx₀
  refine ⟨P, hP, hvx, hmax, ?_⟩
  rw [htr, Matrix.trace_fin_two]
  simp [A]

private lemma inner_orthCol_toEuclideanLin {n : ℕ} (U M : Matrix (Fin n) (Fin n) ℝ)
    (a b : Fin n) :
    ⟪orthCol U a, M.toEuclideanLin (orthCol U b)⟫_ℝ = (Uᵀ * M * U) a b := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, orthCol_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Finset.sum_mul]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun r _ ↦
    Finset.sum_congr rfl fun s _ ↦ by ring)

/-- Planar orthoptic property in dimension `2`: at any inscribed maximiser `P` of
`totalFacetArea` in `ellipsoid A`, the outward normals `A⁻¹.toEuclideanLin (P.vertex ε)` at
adjacent vertices are orthogonal. -/
theorem inner_inv_vertex_eq_zero_of_totalFacetArea_eq_max_fin_two
    {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.PosDef)
    {P : CentredParallelepiped 2} (hP : P.IsInscribed (ellipsoid A))
    (hmax : P.totalFacetArea = maxTotalFacetArea 2 A) (ε : Fin 2 → Bool) (i : Fin 2) :
    ⟪A⁻¹.toEuclideanLin (P.vertex ε),
      A⁻¹.toEuclideanLin (P.vertex (Function.update ε i (!(ε i))))⟫_ℝ = 0 := by
  obtain ⟨U, hU, lam, hlam, _, h01, rfl⟩ :=
    (totalFacetArea_eq_maxTotalFacetArea_iff_fin_two hA hP).mp hmax
  let T := ((CFC.sqrt A).toEuclideanCLE (posDef_cfcSqrt hA).det_pos.ne').toLinearEquiv
  let Q := CentredParallelepiped.ofOrthotope U hU lam hlam
  let ε' : Fin 2 → Bool := Function.update ε i (!(ε i))
  have hT_apply : ∀ w : EuclideanSpace ℝ (Fin 2), T w = (CFC.sqrt A).toEuclideanLin w :=
    fun w ↦ by
      rw [ContinuousLinearEquiv.coe_toLinearEquiv, Matrix.toEuclideanCLE_apply]
  have hAinv_sqrt : A⁻¹ * CFC.sqrt A = (CFC.sqrt A)⁻¹ := by
    have hmul : (CFC.sqrt A)⁻¹ * CFC.sqrt A = 1 :=
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (posDef_cfcSqrt hA).det_pos.ne')
    calc
      A⁻¹ * CFC.sqrt A = ((CFC.sqrt A)⁻¹ * (CFC.sqrt A)⁻¹) * CFC.sqrt A := by
        rw [inv_cfcSqrt_mul_self_inv hA]
      _ = (CFC.sqrt A)⁻¹ * ((CFC.sqrt A)⁻¹ * CFC.sqrt A) := Matrix.mul_assoc _ _ _
      _ = (CFC.sqrt A)⁻¹ := by rw [hmul, Matrix.mul_one]
  have hlin_T : ∀ w : EuclideanSpace ℝ (Fin 2),
      A⁻¹.toEuclideanLin (T w) = (CFC.sqrt A)⁻¹.toEuclideanLin w := fun w ↦ by
    rw [hT_apply w]
    have hcomp : A⁻¹.toEuclideanLin ((CFC.sqrt A).toEuclideanLin w) =
        (A⁻¹ * CFC.sqrt A).toEuclideanLin w := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    rw [hcomp, hAinv_sqrt]
  have hsymm_invSqrt : (CFC.sqrt A)⁻¹.toEuclideanLin.IsSymmetric := by
    refine Matrix.isSymmetric_toEuclideanLin_iff.mpr ?_
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_nonsing_inv, cfcSqrt_transpose]
  have hinner_T : ∀ u v : EuclideanSpace ℝ (Fin 2),
      ⟪A⁻¹.toEuclideanLin (T u), A⁻¹.toEuclideanLin (T v)⟫_ℝ = ⟪u, A⁻¹.toEuclideanLin v⟫_ℝ := by
    intro u v
    rw [hlin_T u, hlin_T v, hsymm_invSqrt u ((CFC.sqrt A)⁻¹.toEuclideanLin v)]
    have hcomp : (CFC.sqrt A)⁻¹.toEuclideanLin ((CFC.sqrt A)⁻¹.toEuclideanLin v) =
        ((CFC.sqrt A)⁻¹ * (CFC.sqrt A)⁻¹).toEuclideanLin v := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    rw [hcomp, inv_cfcSqrt_mul_self_inv hA]
  rw [CentredParallelepiped.mapLinearEquiv_vertex, CentredParallelepiped.mapLinearEquiv_vertex,
    hinner_T]
  let s : Fin 2 → ℝ := fun k ↦ if ε k then 1 else -1
  let s' : Fin 2 → ℝ := fun k ↦ if ε' k then 1 else -1
  have hv_u : Q.vertex ε =
      (1 / 2 : ℝ) • ((s 0 * lam 0) • orthCol U 0 + (s 1 * lam 1) • orthCol U 1) := by
    rw [CentredParallelepiped.vertex_def, Fin.sum_univ_two]
    simp only [Q, CentredParallelepiped.ofOrthotope_edgeVec, s, smul_smul]
  have hv_v : Q.vertex ε' =
      (1 / 2 : ℝ) • ((s' 0 * lam 0) • orthCol U 0 + (s' 1 * lam 1) • orthCol U 1) := by
    rw [CentredParallelepiped.vertex_def, Fin.sum_univ_two]
    simp only [Q, CentredParallelepiped.ofOrthotope_edgeVec, s', smul_smul]
  let M := Uᵀ * A⁻¹ * U
  have hM_symm : M 0 1 = M 1 0 := by
    dsimp only [M]
    rw [← inner_orthCol_toEuclideanLin, ← inner_orthCol_toEuclideanLin]
    exact ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hA.inv.isHermitian)
      (orthCol U 0) (orthCol U 1)).symm.trans (real_inner_comm _ _)
  have hUA_pos : M.PosDef := posDef_transpose_mul_mul_of_mem_orth hA.inv hU
  have hlam_sq : lam 0 ^ 2 * M 0 0 = lam 1 ^ 2 * M 1 1 := by
    have hsq := congrArg (fun t ↦ t ^ 2) h01
    dsimp only [M]
    rw [mul_pow, mul_pow, Real.sq_sqrt hUA_pos.diag_pos.le, Real.sq_sqrt hUA_pos.diag_pos.le]
      at hsq
    exact hsq
  have hs_sq : ∀ k, s k ^ 2 = 1 := fun k ↦ by cases ε k <;> norm_num [s]
  have hM_expand :
      ⟪Q.vertex ε, A⁻¹.toEuclideanLin (Q.vertex ε')⟫_ℝ =
        (1 / 4 : ℝ) *
          (s 0 * s' 0 * lam 0 ^ 2 * M 0 0 + s 0 * s' 1 * lam 0 * lam 1 * M 0 1 +
            s 1 * s' 0 * lam 1 * lam 0 * M 1 0 + s 1 * s' 1 * lam 1 ^ 2 * M 1 1) := by
    rw [hv_u, hv_v, map_smul, map_add, map_smul, map_smul, real_inner_smul_left,
      real_inner_smul_right, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      inner_orthCol_toEuclideanLin, inner_orthCol_toEuclideanLin, inner_orthCol_toEuclideanLin,
      inner_orthCol_toEuclideanLin]
    ring
  rw [hM_expand]
  fin_cases i
  · have hs0' : s' 0 = -s 0 := by cases hε0 : ε 0 <;> simp [s', s, ε', hε0]
    have hs1' : s' 1 = s 1 := by simp [s', s, ε']
    rw [hs0', hs1', hM_symm]
    linear_combination -(1 / 4 : ℝ) * lam 0 ^ 2 * M 0 0 * (hs_sq 0) +
      (1 / 4 : ℝ) * lam 1 ^ 2 * M 1 1 * (hs_sq 1) - (1 / 4 : ℝ) * hlam_sq
  · have hs0' : s' 0 = s 0 := by simp [s', s, ε']
    have hs1' : s' 1 = -s 1 := by cases hε1 : ε 1 <;> simp [s', s, ε', hε1]
    rw [hs0', hs1', hM_symm]
    linear_combination (1 / 4 : ℝ) * lam 0 ^ 2 * M 0 0 * (hs_sq 0) -
      (1 / 4 : ℝ) * lam 1 ^ 2 * M 1 1 * (hs_sq 1) + (1 / 4 : ℝ) * hlam_sq

/-- In dimension `3`, the inscribed cube `P` maximising `totalFacetArea` in `ellipsoid 1` has
`2 ^ 3 = 8` vertices and no pair of vertices has orthogonal outward tangent-hyperplane
normals, contrasting with the planar orthoptic property. -/
theorem exists_fin_three_inscribed_totalFacetArea_eq_max_inner_inv_vertex_ne_zero :
    ∃ P : CentredParallelepiped 3,
      P.IsInscribed (ellipsoid (1 : Matrix (Fin 3) (Fin 3) ℝ)) ∧
      P.totalFacetArea = maxTotalFacetArea 3 (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
      ∀ ε δ : Fin 3 → Bool,
        ⟪(1 : Matrix (Fin 3) (Fin 3) ℝ)⁻¹.toEuclideanLin (P.vertex ε),
          (1 : Matrix (Fin 3) (Fin 3) ℝ)⁻¹.toEuclideanLin (P.vertex δ)⟫_ℝ ≠ 0 := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := 1
  have hA : A.PosDef := by
    have hdiag1 : (Matrix.diagonal fun _ : Fin 3 ↦ (1 : ℝ)).PosDef :=
      Matrix.posDef_diagonal_iff.mpr fun _ ↦ zero_lt_one
    simpa [A, Matrix.diagonal_one] using hdiag1
  let U : Matrix (Fin 3) (Fin 3) ℝ := 1
  have hU : U ∈ Matrix.orthogonalGroup (Fin 3) ℝ := one_mem _
  have hsqrt_pos : 0 < √(3 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  let lam : Fin 3 → ℝ := fun _ ↦ 2 / √(3 : ℝ)
  have hlam : ∀ i, 0 < lam i := fun _ ↦ div_pos (by norm_num) hsqrt_pos
  have hsum4 : ∑ i : Fin 3, lam i ^ 2 = 4 := by
    simp only [lam, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  let T := ((CFC.sqrt A).toEuclideanCLE (posDef_cfcSqrt hA).det_pos.ne').toLinearEquiv
  let Q := CentredParallelepiped.ofOrthotope U hU lam hlam
  let P := Q.mapLinearEquiv T
  have hP : P.IsInscribed (ellipsoid A) :=
    (CentredParallelepiped.isInscribed_ellipsoid_iff_exists_ofOrthotope hA P).mpr
      ⟨U, hU, lam, hlam, hsum4, rfl⟩
  have hdiag : ∀ i : Fin 3, (Uᵀ * A⁻¹ * U) i i = A⁻¹.trace / (3 : ℝ) := fun i ↦ by
    simp [U, A, Matrix.trace_one]
  have hmax : P.totalFacetArea = maxTotalFacetArea 3 A :=
    (totalFacetArea_eq_maxTotalFacetArea_iff (Or.inr le_rfl) hA hP).mpr
      ⟨U, hU, lam, hlam, fun _ ↦ rfl, hdiag, rfl⟩
  have hT_apply : ∀ w : EuclideanSpace ℝ (Fin 3), T w = (CFC.sqrt A).toEuclideanLin w :=
    fun w ↦ by rw [ContinuousLinearEquiv.coe_toLinearEquiv, Matrix.toEuclideanCLE_apply]
  have hAinv_sqrt : A⁻¹ * CFC.sqrt A = (CFC.sqrt A)⁻¹ := by
    have hmul : (CFC.sqrt A)⁻¹ * CFC.sqrt A = 1 :=
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (posDef_cfcSqrt hA).det_pos.ne')
    calc
      A⁻¹ * CFC.sqrt A = ((CFC.sqrt A)⁻¹ * (CFC.sqrt A)⁻¹) * CFC.sqrt A := by
        rw [inv_cfcSqrt_mul_self_inv hA]
      _ = (CFC.sqrt A)⁻¹ * ((CFC.sqrt A)⁻¹ * CFC.sqrt A) := Matrix.mul_assoc _ _ _
      _ = (CFC.sqrt A)⁻¹ := by rw [hmul, Matrix.mul_one]
  have hlin_T : ∀ w : EuclideanSpace ℝ (Fin 3),
      A⁻¹.toEuclideanLin (T w) = (CFC.sqrt A)⁻¹.toEuclideanLin w := fun w ↦ by
    rw [hT_apply w]
    have hcomp : A⁻¹.toEuclideanLin ((CFC.sqrt A).toEuclideanLin w) =
        (A⁻¹ * CFC.sqrt A).toEuclideanLin w := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    rw [hcomp, hAinv_sqrt]
  have hsymm_invSqrt : (CFC.sqrt A)⁻¹.toEuclideanLin.IsSymmetric := by
    refine Matrix.isSymmetric_toEuclideanLin_iff.mpr ?_
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_nonsing_inv, cfcSqrt_transpose]
  have hinner_T : ∀ u v : EuclideanSpace ℝ (Fin 3),
      ⟪A⁻¹.toEuclideanLin (T u), A⁻¹.toEuclideanLin (T v)⟫_ℝ = ⟪u, A⁻¹.toEuclideanLin v⟫_ℝ := by
    intro u v
    rw [hlin_T u, hlin_T v, hsymm_invSqrt u ((CFC.sqrt A)⁻¹.toEuclideanLin v)]
    have hcomp : (CFC.sqrt A)⁻¹.toEuclideanLin ((CFC.sqrt A)⁻¹.toEuclideanLin v) =
        ((CFC.sqrt A)⁻¹ * (CFC.sqrt A)⁻¹).toEuclideanLin v := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    rw [hcomp, inv_cfcSqrt_mul_self_inv hA]
  refine ⟨P, hP, hmax, fun ε δ ↦ ?_⟩
  rw [CentredParallelepiped.mapLinearEquiv_vertex, CentredParallelepiped.mapLinearEquiv_vertex,
    hinner_T]
  have hA1 : A⁻¹.toEuclideanLin (Q.vertex δ) = Q.vertex δ := by
    simp [A, Matrix.toEuclideanLin]
  rw [hA1, PiLp.inner_apply, Fin.sum_univ_three]
  have hcoord : ∀ (η : Fin 3 → Bool) (i : Fin 3),
      (Q.vertex η).ofLp i = (if η i then (1 : ℝ) else -1) / √(3 : ℝ) := fun η i ↦ by
    rw [CentredParallelepiped.vertex_def, WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply,
      Finset.sum_apply, Finset.sum_eq_single i]
    · simp only [Q, CentredParallelepiped.ofOrthotope_edgeVec, WithLp.ofLp_smul, Pi.smul_apply,
        orthCol_apply, U, Matrix.one_apply_eq, smul_eq_mul, mul_one, lam]
      ring
    · intro j _ hji
      cases η j <;>
        simp [Q, CentredParallelepiped.ofOrthotope_edgeVec, orthCol_apply, U,
          Matrix.one_apply_ne hji.symm]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  simp only [RCLike.inner_apply, conj_trivial, hcoord]
  let t : Fin 3 → ℝ := fun i ↦ if ε i then 1 else -1
  let u : Fin 3 → ℝ := fun i ↦ if δ i then 1 else -1
  have htu : ∀ i : Fin 3, t i * u i = 1 ∨ t i * u i = -1 := fun i ↦ by
    cases hε : ε i <;> cases hδ : δ i <;> simp [t, u, hε, hδ]
  have hrew : u 0 / √(3 : ℝ) * (t 0 / √(3 : ℝ)) + u 1 / √(3 : ℝ) * (t 1 / √(3 : ℝ)) +
      u 2 / √(3 : ℝ) * (t 2 / √(3 : ℝ)) =
      (t 0 * u 0 + t 1 * u 1 + t 2 * u 2) / 3 := by
    have hsq3 : √(3 : ℝ) * √(3 : ℝ) = 3 := Real.mul_self_sqrt (by norm_num)
    calc
      u 0 / √(3 : ℝ) * (t 0 / √(3 : ℝ)) + u 1 / √(3 : ℝ) * (t 1 / √(3 : ℝ)) +
          u 2 / √(3 : ℝ) * (t 2 / √(3 : ℝ))
          = (t 0 * u 0 + t 1 * u 1 + t 2 * u 2) / (√(3 : ℝ) * √(3 : ℝ)) := by ring
      _ = (t 0 * u 0 + t 1 * u 1 + t 2 * u 2) / 3 := by rw [hsq3]
  change u 0 / √(3 : ℝ) * (t 0 / √(3 : ℝ)) + u 1 / √(3 : ℝ) * (t 1 / √(3 : ℝ)) +
    u 2 / √(3 : ℝ) * (t 2 / √(3 : ℝ)) ≠ 0
  rw [hrew]
  rcases htu 0 with h0 | h0 <;> rcases htu 1 with h1 | h1 <;> rcases htu 2 with h2 | h2 <;>
    rw [h0, h1, h2] <;> norm_num

end PlanarCaseAndRemarks

/-! ### 4. Barycentric Orthonormal Basis -/

section BarycentricBasis

/-- Definition `def:barycentric` (existence): for every `1 ≤ n` and unit vector `y₀`
(`‖y₀‖ = 1`), there exists an orthogonal matrix `U ∈ O(n)` whose column barycentre
`(1 / √n) • ∑ i, orthCol U i` equals `y₀`, constructed explicitly via a Householder reflection. -/
theorem exists_mem_orthogonalGroup_barycentric {n : ℕ} (hn : 1 ≤ n)
    {y₀ : EuclideanSpace ℝ (Fin n)} (hy₀ : ‖y₀‖ = 1) :
    ∃ U ∈ Matrix.orthogonalGroup (Fin n) ℝ, (1 / √(n : ℝ)) • ∑ i, orthCol U i = y₀ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  let e : EuclideanSpace ℝ (Fin n) := (1 / √(n : ℝ)) • WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))
  have h1_norm : ‖(WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ)) : EuclideanSpace ℝ (Fin n))‖ =
      √(n : ℝ) := by
    simp [EuclideanSpace.norm_eq]
  have he_norm : ‖e‖ = 1 := by
    dsimp only [e]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), h1_norm, one_div_mul_cancel hsqrt_pos.ne']
  have hsum_orthCol : ∀ W : Matrix (Fin n) (Fin n) ℝ,
      ((1 / √(n : ℝ)) • ∑ i, orthCol W i).ofLp = W *ᵥ e.ofLp := fun W ↦ by
    ext j
    simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, Finset.sum_apply, orthCol_apply,
      smul_eq_mul, Matrix.mulVec, dotProduct, e]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  by_cases he : e = y₀
  · refine ⟨1, one_mem _, ?_⟩
    ext j
    have h1 := congrFun (hsum_orthCol 1) j
    rw [Matrix.one_mulVec] at h1
    exact h1.trans (congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp j) he)
  · let v : EuclideanSpace ℝ (Fin n) := e - y₀
    have hv_ne : v ≠ 0 := sub_ne_zero.mpr he
    have hv_sq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv_ne)
    let c : ℝ := 2 / ‖v‖ ^ 2
    let δ : Fin n → Fin n → ℝ := fun a b ↦ if a = b then 1 else 0
    have hδ_symm : ∀ a b : Fin n, δ a b = δ b a := fun a b ↦ by simp [δ, eq_comm]
    have hδ_mul : ∀ a b : Fin n, ∑ k : Fin n, δ a k * δ k b = δ a b := fun a b ↦ by
      rw [Finset.sum_eq_single a]
      · simp [δ]
      · intro k _ hka
        simp [δ, hka.symm]
      · intro ha
        exact absurd (Finset.mem_univ a) ha
    have hδ_vec : ∀ (w : Fin n → ℝ) (a : Fin n), ∑ k : Fin n, δ a k * w k = w a := fun w a ↦ by
      rw [Finset.sum_eq_single a]
      · simp [δ]
      · intro k _ hka
        simp [δ, hka.symm]
      · intro ha
        exact absurd (Finset.mem_univ a) ha
    let U : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.of fun i j ↦ δ i j - c * v.ofLp i * v.ofLp j
    have hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff']
      ext i j
      rw [Matrix.mul_apply]
      have hterm : ∀ k : Fin n, Uᵀ i k * U k j =
          (δ i k * δ k j) - c * v.ofLp i * (δ j k * v.ofLp k) -
            c * v.ofLp j * (δ i k * v.ofLp k) +
            (c ^ 2 * v.ofLp i * v.ofLp j) * (v.ofLp k * v.ofLp k) := fun k ↦ by
        simp only [Matrix.transpose_apply, U, Matrix.of_apply]
        rw [hδ_symm k i, hδ_symm k j]
        ring
      have hvv : ∑ k : Fin n, v.ofLp k * v.ofLp k = ‖v‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq v]
        exact Finset.sum_congr rfl fun k _ ↦ (sq (v.ofLp k)).symm
      calc
        ∑ k : Fin n, Uᵀ i k * U k j
            = ∑ k : Fin n, ((δ i k * δ k j) - c * v.ofLp i * (δ j k * v.ofLp k) -
                c * v.ofLp j * (δ i k * v.ofLp k) +
                (c ^ 2 * v.ofLp i * v.ofLp j) * (v.ofLp k * v.ofLp k)) :=
              Finset.sum_congr rfl fun k _ ↦ hterm k
        _ = (∑ k : Fin n, δ i k * δ k j) -
              c * v.ofLp i * (∑ k : Fin n, δ j k * v.ofLp k) -
              c * v.ofLp j * (∑ k : Fin n, δ i k * v.ofLp k) +
              (c ^ 2 * v.ofLp i * v.ofLp j) * (∑ k : Fin n, v.ofLp k * v.ofLp k) := by
              simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        _ = δ i j - c * v.ofLp i * v.ofLp j - c * v.ofLp j * v.ofLp i +
              (c ^ 2 * v.ofLp i * v.ofLp j) * ‖v‖ ^ 2 := by
              rw [hδ_mul i j, hδ_vec v.ofLp j, hδ_vec v.ofLp i, hvv]
        _ = (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
              have h1ij : (1 : Matrix (Fin n) (Fin n) ℝ) i j = δ i j := rfl
              have hc : c * ‖v‖ ^ 2 = 2 := by dsimp only [c]; field_simp [hv_sq_pos.ne']
              rw [h1ij]
              linear_combination (c * v.ofLp i * v.ofLp j) * hc
    have hve : ∑ k : Fin n, v.ofLp k * e.ofLp k = (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
      have hinner_ve : ∑ k : Fin n, v.ofLp k * e.ofLp k = ⟪v, e⟫_ℝ := by
        simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
      have h1 : ⟪v, e⟫_ℝ = 1 - ⟪e, y₀⟫_ℝ := by
        dsimp only [v]
        rw [inner_sub_left, real_inner_self_eq_norm_sq, he_norm, one_pow, real_inner_comm]
      have h2 : ‖v‖ ^ 2 = 2 - 2 * ⟪e, y₀⟫_ℝ := by
        dsimp only [v]
        rw [norm_sub_sq_real, he_norm, hy₀]
        ring
      linarith
    refine ⟨U, hU, ?_⟩
    ext j
    rw [congrFun (hsum_orthCol U) j]
    have hmul : (U *ᵥ e.ofLp) j = e.ofLp j - c * v.ofLp j * ∑ k : Fin n, v.ofLp k * e.ofLp k := by
      simp only [Matrix.mulVec, dotProduct, U, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib]
      rw [hδ_vec e.ofLp j, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    have hc_half : c * ((1 / 2 : ℝ) * ‖v‖ ^ 2) = 1 := by
      dsimp only [c]
      field_simp [hv_sq_pos.ne']
    rw [hmul, hve]
    have hvj : v.ofLp j = e.ofLp j - y₀.ofLp j := rfl
    calc
      e.ofLp j - c * v.ofLp j * ((1 / 2 : ℝ) * ‖v‖ ^ 2)
          = e.ofLp j - (c * ((1 / 2 : ℝ) * ‖v‖ ^ 2)) * v.ofLp j := by ring
      _ = e.ofLp j - v.ofLp j := by rw [hc_half, one_mul]
      _ = y₀.ofLp j := by rw [hvj]; ring

/-- Definition `def:barycentric`: for any barycentric orthogonal
matrix `U ∈ O(n)` with `(1 / √n) • ∑ i, orthCol U i = y₀`, every column has inner product
`⟪y₀, orthCol U i⟫_ℝ = 1 / √n`. -/
theorem inner_eq_inv_sqrt_of_barycentric {n : ℕ}
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {y₀ : EuclideanSpace ℝ (Fin n)} (hbary : (1 / √(n : ℝ)) • ∑ i, orthCol U i = y₀) :
    ∀ i, ⟪y₀, orthCol U i⟫_ℝ = 1 / √(n : ℝ) := by
  intro i
  rw [← hbary, real_inner_smul_left, sum_inner]
  have horth : ∀ j : Fin n, ⟪orthCol U j, orthCol U i⟫_ℝ = if j = i then 1 else 0 :=
    fun j ↦ orthonormal_iff_ite.mp (orthonormal_orthCol_of_mem_orthogonalGroup hU) j i
  simp [horth]

end BarycentricBasis

/-! ### 5. Scalar-Matrix Case -/

section ScalarCase

/-- Scalar-ball specialization (cf. Proposition `prop:revolution`): for `1 ≤ n`, `0 < c`, and
`A = c • 1`, every boundary point `x₀ ∈ ellipsoid (c • 1)` is a vertex of an inscribed
centred parallelepiped attaining `maxTotalFacetArea n (c • 1)`. -/
theorem exists_inscribed_hasVertex_totalFacetArea_eq_of_scalar {n : ℕ} (hn : 1 ≤ n)
    {c : ℝ} (hc : 0 < c) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ ellipsoid (c • (1 : Matrix (Fin n) (Fin n) ℝ))) :
    ∃ P : CentredParallelepiped n,
      P.IsInscribed (ellipsoid (c • (1 : Matrix (Fin n) (Fin n) ℝ))) ∧
      P.HasVertex x₀ ∧
      P.totalFacetArea = maxTotalFacetArea n (c • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  let A : Matrix (Fin n) (Fin n) ℝ := c • 1
  have hA_diag : A = Matrix.diagonal (fun _ : Fin n ↦ c) := by
    ext i j
    simp [A, Matrix.one_apply, Matrix.diagonal_apply]
  have hA : A.PosDef := by
    rw [hA_diag]
    exact Matrix.posDef_diagonal_iff.mpr fun _ ↦ hc
  let y₀ := (CFC.sqrt A)⁻¹.toEuclideanLin x₀
  have hy₀ : ‖y₀‖ = 1 :=
    mem_sphere_zero_iff_norm.mp ((mem_ellipsoid_iff_inv_sqrt_mem_sphere hA x₀).mp hx₀)
  obtain ⟨U, hU, hbary⟩ := exists_mem_orthogonalGroup_barycentric hn hy₀
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  let lam : Fin n → ℝ := fun _ ↦ 2 / √(n : ℝ)
  have hlam : ∀ i, 0 < lam i := fun _ ↦ div_pos (by norm_num) hsqrt_pos
  have hsum4 : ∑ i, lam i ^ 2 = 4 := by
    simp only [lam, div_pow, Real.sq_sqrt hn_pos.le, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hn_pos.ne']
    norm_num
  let T := ((CFC.sqrt A).toEuclideanCLE (posDef_cfcSqrt hA).det_pos.ne').toLinearEquiv
  let P := (CentredParallelepiped.ofOrthotope U hU lam hlam).mapLinearEquiv T
  have hP : P.IsInscribed (ellipsoid A) :=
    (CentredParallelepiped.isInscribed_ellipsoid_iff_exists_ofOrthotope hA P).mpr
      ⟨U, hU, lam, hlam, hsum4, rfl⟩
  have hvx : P.HasVertex x₀ := by
    have hTsymm : T.symm x₀ = y₀ :=
      Matrix.toEuclideanCLE_symm_apply (CFC.sqrt A) (posDef_cfcSqrt hA).det_pos.ne' x₀
    rw [CentredParallelepiped.hasVertex_mapLinearEquiv_iff, hTsymm,
      CentredParallelepiped.hasVertex_ofOrthotope_iff]
    refine ⟨fun _ ↦ true, fun i ↦ ?_⟩
    have hflip : flipCols U (fun _ ↦ true) = U := by
      ext r s
      simp
    rw [hflip, real_inner_comm, inner_eq_inv_sqrt_of_barycentric hU hbary i]
    dsimp only [lam]
    ring
  have hA_inv : A⁻¹ = c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    refine Matrix.inv_eq_left_inv ?_
    simp [A, smul_smul, hc.ne']
  have hdiag : ∀ i, (Uᵀ * A⁻¹ * U) i i = A⁻¹.trace / (n : ℝ) := fun i ↦ by
    have hU' : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hU
    have hconj : Uᵀ * A⁻¹ * U = c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      rw [hA_inv, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU']
    rw [hconj, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      hA_inv, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
      mul_div_cancel_right₀ _ hn_pos.ne']
  refine ⟨P, hP, hvx, ?_⟩
  rcases (by omega : n = 2 ∨ (n = 1 ∨ 3 ≤ n)) with rfl | hn13
  · refine (totalFacetArea_eq_maxTotalFacetArea_iff_fin_two hA hP).mpr
      ⟨U, hU, lam, hlam, hsum4, ?_, rfl⟩
    simp [lam, hdiag 0, hdiag 1]
  · exact (totalFacetArea_eq_maxTotalFacetArea_iff hn13 hA hP).mpr
      ⟨U, hU, lam, hlam, fun _ ↦ rfl, hdiag, rfl⟩

end ScalarCase

end Papers.arxiv_2510_16488
