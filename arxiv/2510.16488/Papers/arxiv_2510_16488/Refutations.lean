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

public import Papers.arxiv_2510_16488.FacetAreaVertex
public import Papers.arxiv_2510_16488.StabiliserAndAttainment

/-!
# Restricted Schur–Horn Obstructions, Geometric Bridges, and Non-Vacuity Witnesses

Mathematical obstruction theorems showing that orthogonal stabiliser diagonal equalisation and
general eigenvector vertex-constrained facet-area attainment fail in every odd dimension $n \ge 3$
(complementing Theorem `\label{thm:3d-obstruction}` and Section 6 `\label{prob:characterise-B}` of
`main.tex`, `arXiv:2510.16488v4`), together with bridging lemmas for
inscribed solid-ellipsoid inclusion, barycentric orthogonal frames, the planar stabiliser
classification, and unconditional non-degenerate standing-hypothesis non-vacuity witnesses on
non-scalar ellipsoids in dimensions $2$, $3$, and $4$.

## Main declarations

* **Geometric bridges and planar stabiliser classification**:
  `CentredParallelepiped.toSet_subset_solidEllipsoid_of_isInscribed`,
  `barycentric_iff_transpose_mulVec`,
  `stabiliser_fin_two_eq_one_or_swap`.
* **Odd-dimension obstructions**:
  `not_lem_stabiliser_equalise`,
  `not_prop_special_b`,
  `not_thm_attain_eigenvector`.
* **Unconditional non-degenerate standing-hypothesis non-vacuity witnesses**:
  `standing_hypotheses_nonvacuous_planar`,
  `standing_hypotheses_nonvacuous_stabiliser`,
  `standing_hypotheses_nonvacuous_odd_eigenvector`,
  `standing_hypotheses_nonvacuous_pow_two_eigenvector`,
  `standing_hypotheses_nonvacuous_scalar_perp`.

## Source correspondence

Read against `main.tex` (`arXiv:2510.16488v4`):

* Section 1 & Section 2 (`lines 98–104`, `168–182`):
  `CentredParallelepiped.toSet_subset_solidEllipsoid_of_isInscribed`.
* Section 6 (`\label{sec:restricted}`, `lines 673–709`):
  `stabiliser_fin_two_eq_one_or_swap`, `not_lem_stabiliser_equalise`,
  `standing_hypotheses_nonvacuous_stabiliser`.
* Section 5 (`\label{def:barycentric}`, `lines 529–671`) and Section 6:
  `barycentric_iff_transpose_mulVec`, `not_prop_special_b`, `not_thm_attain_eigenvector`,
  `standing_hypotheses_nonvacuous_odd_eigenvector`,
  `standing_hypotheses_nonvacuous_pow_two_eigenvector`,
  `standing_hypotheses_nonvacuous_scalar_perp`.
* Sections 3–5: `standing_hypotheses_nonvacuous_planar`.
-/

public section

open scoped InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2510_16488

/-! ### 1. Geometric Bridges and Planar Stabiliser Remark -/

section Bridges

/-- Every centred parallelepiped inscribed in the boundary ellipsoid `ellipsoid A` (`A.PosDef`)
is contained as a compact convex subset in `solidEllipsoid A`. -/
theorem CentredParallelepiped.toSet_subset_solidEllipsoid_of_isInscribed {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) {P : CentredParallelepiped n}
    (hP : P.IsInscribed (ellipsoid A)) :
    P.toSet ⊆ solidEllipsoid A := by
  have hconv : Convex ℝ (solidEllipsoid A) := by
    rw [solidEllipsoid_eq_image_closedBall hA]
    exact (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).linear_image
      (CFC.sqrt A).toEuclideanLin
  rw [P.toSet_eq_convexHull_range_vertex]
  refine convexHull_min ?_ hconv
  rintro x ⟨ε, rfl⟩
  exact ellipsoid_subset_solidEllipsoid A (hP ε)

/-- For an orthogonal matrix `U ∈ O(n)`, the column-barycentre condition
`(1 / √n) • ∑ i, orthCol U i = y₀` is equivalent to `(Uᵀ *ᵥ y₀.ofLp) i = 1 / √n` for all `i`. -/
theorem barycentric_iff_transpose_mulVec {n : ℕ}
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (y₀ : EuclideanSpace ℝ (Fin n)) :
    (1 / √(n : ℝ)) • ∑ i, orthCol U i = y₀ ↔
      ∀ i, (Uᵀ *ᵥ y₀.ofLp) i = 1 / √(n : ℝ) := by
  constructor
  · intro hbary i
    rw [← inner_orthCol_eq_transpose_mulVec, real_inner_comm]
    exact inner_eq_inv_sqrt_of_barycentric hU hbary i
  · intro hmul
    have hUT : Uᵀ *ᵥ y₀.ofLp = (1 / √(n : ℝ)) • (fun _ : Fin n ↦ (1 : ℝ)) := by
      ext i
      simp [hmul i]
    have hUvec : U *ᵥ ((1 / √(n : ℝ)) • (fun _ : Fin n ↦ (1 : ℝ))) = y₀.ofLp := by
      rw [← hUT, Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hU,
        Matrix.one_mulVec]
    ext j
    have hj := congrFun hUvec j
    simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, Finset.sum_apply, orthCol_apply,
      smul_eq_mul]
    rw [← hj]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, mul_one]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- In dimension `2`, the stabiliser of the all-ones vector in `O(2)` consists of only the identity
and the coordinate swap, so conjugating any `2 × 2` matrix `M` by a stabiliser element either
preserves or swaps its two diagonal entries (cf. Section 6). -/
theorem stabiliser_fin_two_eq_one_or_swap {V : Matrix (Fin 2) (Fin 2) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin 2) ℝ)
    (hV1 : V *ᵥ (fun _ ↦ (1 : ℝ)) = (fun _ ↦ (1 : ℝ))) :
    (V = 1 ∨ V = Matrix.of ![![(0 : ℝ), 1], ![1, 0]]) ∧
      ∀ M : Matrix (Fin 2) (Fin 2) ℝ,
        ((Vᵀ * M * V) 0 0 = M 0 0 ∧ (Vᵀ * M * V) 1 1 = M 1 1) ∨
        ((Vᵀ * M * V) 0 0 = M 1 1 ∧ (Vᵀ * M * V) 1 1 = M 0 0) := by
  have hrow0 : V 0 0 + V 0 1 = 1 := by
    have h := congrFun hV1 0
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
  have hrow1 : V 1 0 + V 1 1 = 1 := by
    have h := congrFun hV1 1
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
  have hsq0 : V 0 0 ^ 2 + V 0 1 ^ 2 = 1 := by
    have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).mp hV) 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two, sq] using h
  have hsq1 : V 1 0 ^ 2 + V 1 1 ^ 2 = 1 := by
    have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).mp hV) 1) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two, sq] using h
  have hcol0 : V 0 0 ^ 2 + V 1 0 ^ 2 = 1 := by
    have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mp hV) 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two, sq] using h
  have hprod0 : V 0 0 * V 0 1 = 0 := by nlinarith
  have hprod1 : V 1 0 * V 1 1 = 0 := by nlinarith
  have hcases : V = 1 ∨ V = Matrix.of ![![(0 : ℝ), 1], ![1, 0]] := by
    rcases mul_eq_zero.mp hprod0 with h00 | h01
    · have h01' : V 0 1 = 1 := by linarith
      have h10' : V 1 0 = 1 := by
        rcases mul_eq_zero.mp hprod1 with h10 | h11
        · exfalso; nlinarith
        · linarith
      have h11' : V 1 1 = 0 := by linarith
      right
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h00, h01', h10', h11']
    · have h00' : V 0 0 = 1 := by linarith
      have h10' : V 1 0 = 0 := by nlinarith
      have h11' : V 1 1 = 1 := by linarith
      left
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h00', h01, h10', h11']
  refine ⟨hcases, fun M ↦ ?_⟩
  rcases hcases with rfl | rfl
  · left
    simp
  · right
    constructor <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

end Bridges

/-! ### 2. Odd-Dimension Obstructions for Stabiliser Equalisation -/

section Obstructions

/-- Odd-dimension obstruction for unrestricted orthogonal stabiliser diagonal equalisation
(Section 6): even restricted to
positive-definite matrices `M` with `M *ᵥ 1 = lam • 1`, there is no general `n ≥ 3` orthogonal
stabiliser `V ∈ O(n)` equalising `diag (Vᵀ * M * V)`. -/
theorem not_lem_stabiliser_equalise :
    ¬ ∀ (n : ℕ), 3 ≤ n → ∀ (M : Matrix (Fin n) (Fin n) ℝ), M.PosDef → ∀ (lam : ℝ),
      M *ᵥ (fun _ ↦ (1 : ℝ)) = lam • (fun _ ↦ (1 : ℝ)) →
      ∃ V ∈ Matrix.orthogonalGroup (Fin n) ℝ,
        V *ᵥ (fun _ ↦ (1 : ℝ)) = (fun _ ↦ (1 : ℝ)) ∧
        ∀ i, (Vᵀ * M * V) i i = M.trace / (n : ℝ) := by
  intro h
  exact not_exists_stabiliser_equalise_of_odd (n := 3) le_rfl (by decide)
    (h 3 le_rfl (stabiliserCounterexample 3) (posDef_stabiliserCounterexample (by omega)) 1
      (mulVec_ones_stabiliserCounterexample (by omega)))

/-- Odd-dimension obstruction for barycentric equal-diagonal frames (Section 5, and Section 6):
for general `n ≥ 3`,
positive-definite `A`, and a boundary point `x₀ ∈ ellipsoid A` whose spherical preimage
`y₀ = (CFC.sqrt A)⁻¹ x₀` is an eigenvector of `A⁻¹`, there need not exist a barycentric
orthonormal basis `U ∈ O(n)` (`(1 / √n) • ∑ i, orthCol U i = y₀`) equalising
`diag (Uᵀ * A⁻¹ * U)`. -/
theorem not_prop_special_b :
    ¬ ∀ (n : ℕ), 3 ≤ n → ∀ (A : Matrix (Fin n) (Fin n) ℝ), A.PosDef →
      ∀ (x₀ : EuclideanSpace ℝ (Fin n)), x₀ ∈ ellipsoid A →
      (∃ μ : ℝ, A⁻¹ *ᵥ ((CFC.sqrt A)⁻¹.toEuclideanLin x₀).ofLp =
        μ • ((CFC.sqrt A)⁻¹.toEuclideanLin x₀).ofLp) →
      ∃ U ∈ Matrix.orthogonalGroup (Fin n) ℝ,
        (1 / √(n : ℝ)) • ∑ i, orthCol U i = (CFC.sqrt A)⁻¹.toEuclideanLin x₀ ∧
        ∀ i, (Uᵀ * A⁻¹ * U) i i = A⁻¹.trace / (n : ℝ) := by
  intro h
  obtain ⟨U, hU, hbary, hdiag⟩ :=
    h 3 le_rfl (ellipsoidCounterexample 3) posDef_ellipsoidCounterexample
      (vertexCounterexample 3 (by omega)) (vertexCounterexample_mem_ellipsoid le_rfl)
      ⟨1, vertexCounterexample_is_eigenvector le_rfl⟩
  have hbary' := (barycentric_iff_transpose_mulVec hU _).mp hbary
  exact not_exists_barycentric_diag_eq_of_odd (n := 3) le_rfl (by decide) ⟨U, hU, hbary', hdiag⟩

/-- Odd-dimension obstruction for prescribed-vertex facet-area attainment (Section 5): for odd
`n ≥ 3` (witnessed at `n = 3`), there exist
positive-definite `A` and `x₀ ∈ ellipsoid A` with `(CFC.sqrt A)⁻¹ x₀` an eigenvector of `A⁻¹`
admitting no inscribed centred parallelepiped through `x₀` attaining `maxTotalFacetArea n A`. -/
theorem not_thm_attain_eigenvector :
    ¬ ∀ (n : ℕ), 3 ≤ n → ∀ (A : Matrix (Fin n) (Fin n) ℝ), A.PosDef →
      ∀ (x₀ : EuclideanSpace ℝ (Fin n)), x₀ ∈ ellipsoid A →
      (∃ μ : ℝ, A⁻¹ *ᵥ ((CFC.sqrt A)⁻¹.toEuclideanLin x₀).ofLp =
        μ • ((CFC.sqrt A)⁻¹.toEuclideanLin x₀).ofLp) →
      ∃ P : CentredParallelepiped n,
        P.IsInscribed (ellipsoid A) ∧
        P.HasVertex x₀ ∧
        P.totalFacetArea = maxTotalFacetArea n A := by
  intro h
  exact not_exists_inscribed_hasVertex_totalFacetArea_eq_of_odd (n := 3) le_rfl (by decide)
    (h 3 le_rfl (ellipsoidCounterexample 3) posDef_ellipsoidCounterexample
      (vertexCounterexample 3 (by omega)) (vertexCounterexample_mem_ellipsoid le_rfl)
      ⟨1, vertexCounterexample_is_eigenvector le_rfl⟩)

end Obstructions

/-! ### 3. Standing-Hypothesis Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Unconditional non-degenerate planar witness (`n = 2`, non-scalar `A = diag(1, 4)`): jointly
satisfies the hypotheses of the global and vertex-constrained total-edge-length and facet-area
theorems, attaining both `maxTotalEdgeLength A` and `maxTotalFacetArea 2 A`. -/
theorem standing_hypotheses_nonvacuous_planar :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
    let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    A.PosDef ∧
      (∀ c : ℝ, A ≠ c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      x₀ ∈ ellipsoid A ∧
      ∃ P : CentredParallelepiped 2,
        P.IsInscribed (ellipsoid A) ∧
        P.HasVertex x₀ ∧
        P.toSet ⊆ solidEllipsoid A ∧
        P.totalEdgeLength = maxTotalEdgeLength A ∧
        P.totalFacetArea = maxTotalFacetArea 2 A := by
  intro A x₀
  have hA : A.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hnonscalar : ∀ c : ℝ, A ≠ c • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    intro c hc
    have h0 := congrFun (congrFun hc 0) 0
    have h1 := congrFun (congrFun hc 1) 1
    simp [A] at h0 h1
    linarith
  have hAinv : A⁻¹ = Matrix.diagonal ![1, (1 / 4 : ℝ)] := by
    refine Matrix.inv_eq_left_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hx₀ : x₀ ∈ ellipsoid A := by
    rw [mem_ellipsoid_iff, EuclideanSpace.inner_single_left]
    simp [x₀, hAinv, Matrix.toLpLin_apply]
  obtain ⟨P, hP, hvx, hSmax, _, hStr⟩ :=
    exists_inscribed_hasVertex_totalFacetArea_eq_fin_two hA hx₀
  have hLmax : P.totalEdgeLength = maxTotalEdgeLength A := by
    rw [← totalFacetArea_fin_two_eq_totalEdgeLength, hStr, maxTotalEdgeLength_def]
    norm_num
  exact ⟨hA, hnonscalar, hx₀, P, hP, hvx,
    P.toSet_subset_solidEllipsoid_of_isInscribed hA hP, hLmax, hSmax⟩

/-- Unconditional non-degenerate stabiliser witness in both odd (`n = 3`) and power-of-two
(`n = 4`) dimensions: `stabiliserCounterexample 3` and `stabiliserCounterexample 4` are
non-scalar positive-definite matrices with `M *ᵥ 1 = 1 • 1`, showing that the standing hypotheses
of `not_lem_stabiliser_equalise` and `exists_mem_orthogonalGroup_stabiliser_diag_eq_const_pow_two`
are jointly satisfiable on genuine non-scalar objects. -/
theorem standing_hypotheses_nonvacuous_stabiliser :
    (stabiliserCounterexample 3).PosDef ∧
      (∀ c : ℝ, stabiliserCounterexample 3 ≠ c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ∧
      stabiliserCounterexample 3 *ᵥ (fun _ ↦ (1 : ℝ)) = (1 : ℝ) • (fun _ ↦ (1 : ℝ)) ∧
      (stabiliserCounterexample 4).PosDef ∧
      (∀ c : ℝ, stabiliserCounterexample 4 ≠ c • (1 : Matrix (Fin 4) (Fin 4) ℝ)) ∧
      stabiliserCounterexample 4 *ᵥ (fun _ ↦ (1 : ℝ)) = (1 : ℝ) • (fun _ ↦ (1 : ℝ)) ∧
      ∃ V ∈ Matrix.orthogonalGroup (Fin 4) ℝ,
        V *ᵥ (fun _ ↦ (1 : ℝ)) = (fun _ ↦ (1 : ℝ)) ∧
        ∀ i, (Vᵀ * stabiliserCounterexample 4 * V) i i =
          (stabiliserCounterexample 4).trace / (4 : ℝ) := by
  have hns3 : ∀ c : ℝ, stabiliserCounterexample 3 ≠ c • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    intro c hc
    have h0 := congrFun (congrFun hc 0) 0
    have h2 := congrFun (congrFun hc 2) 2
    simp [stabiliserCounterexample_def] at h0 h2
    linarith
  have hns4 : ∀ c : ℝ, stabiliserCounterexample 4 ≠ c • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    intro c hc
    have h0 := congrFun (congrFun hc 0) 0
    have h2 := congrFun (congrFun hc 2) 2
    simp [stabiliserCounterexample_def] at h0 h2
    linarith
  have hM4 : (stabiliserCounterexample (2 ^ 2)).PosDef :=
    posDef_stabiliserCounterexample (by omega)
  have hM41 : stabiliserCounterexample (2 ^ 2) *ᵥ (fun _ ↦ (1 : ℝ)) =
      (1 : ℝ) • (fun _ ↦ (1 : ℝ)) :=
    mulVec_ones_stabiliserCounterexample (by omega)
  obtain ⟨V, hV, hV1, hVdiag⟩ :=
    exists_mem_orthogonalGroup_stabiliser_diag_eq_const_pow_two (k := 2) hM4.isHermitian hM41
  exact ⟨posDef_stabiliserCounterexample (by omega), hns3,
    mulVec_ones_stabiliserCounterexample (by omega),
    posDef_stabiliserCounterexample (by omega), hns4,
    mulVec_ones_stabiliserCounterexample (by omega),
    V, hV, hV1, fun i ↦ by simpa using hVdiag i⟩

/-- Unconditional non-degenerate odd-dimension witness (`n = 3`): for
`A = ellipsoidCounterexample 3` and `x₀ = vertexCounterexample 3`, `A` is non-scalar positive
definite, `x₀ ∈ ellipsoid A`, `y₀ = (CFC.sqrt A)⁻¹ x₀` is an eigenvector of both `A` and `A⁻¹`,
and there EXISTS an inscribed centred parallelepiped through `x₀` attaining `maxTotalEdgeLength A`
(confirming non-vacuity of the feasible set for `not_prop_special_b` and
`not_thm_attain_eigenvector` while witnessing Theorem `\label{thm:L-prescribed}`). -/
theorem standing_hypotheses_nonvacuous_odd_eigenvector :
    let A := ellipsoidCounterexample 3
    let x₀ := vertexCounterexample 3 (by omega)
    let y₀ := (CFC.sqrt A)⁻¹.toEuclideanLin x₀
    A.PosDef ∧
      (∀ c : ℝ, A ≠ c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ∧
      x₀ ∈ ellipsoid A ∧
      A⁻¹ *ᵥ y₀.ofLp = (1 : ℝ) • y₀.ofLp ∧
      A *ᵥ y₀.ofLp = (1 : ℝ) • y₀.ofLp ∧
      ∃ P : CentredParallelepiped 3,
        P.IsInscribed (ellipsoid A) ∧
        P.HasVertex x₀ ∧
        P.toSet ⊆ solidEllipsoid A ∧
        P.totalEdgeLength = maxTotalEdgeLength A := by
  intro A x₀ y₀
  have hA : A.PosDef := posDef_ellipsoidCounterexample
  have hns : ∀ c : ℝ, A ≠ c • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    intro c hc
    have h0 := congrFun (congrFun hc 0) 0
    have h2 := congrFun (congrFun hc 2) 2
    simp [A, ellipsoidCounterexample_def] at h0 h2
    linarith
  have hx₀ : x₀ ∈ ellipsoid A := vertexCounterexample_mem_ellipsoid le_rfl
  have heig_inv : A⁻¹ *ᵥ y₀.ofLp = (1 : ℝ) • y₀.ofLp :=
    vertexCounterexample_is_eigenvector le_rfl
  have heig_A : A *ᵥ y₀.ofLp = (1 : ℝ) • y₀.ofLp := by
    have hAA : A * A⁻¹ = 1 :=
      Matrix.mul_nonsing_inv A (IsUnit.mk0 A.det hA.det_pos.ne')
    calc
      A *ᵥ y₀.ofLp = A *ᵥ (A⁻¹ *ᵥ y₀.ofLp) := by rw [heig_inv, one_smul]
      _ = (A * A⁻¹) *ᵥ y₀.ofLp := Matrix.mulVec_mulVec _ _ _
      _ = (1 : ℝ) • y₀.ofLp := by rw [hAA, Matrix.one_mulVec, one_smul]
  obtain ⟨P, hP, hvx, hLmax⟩ :=
    exists_inscribed_hasVertex_totalEdgeLength_eq_of_eigenvector le_rfl hA hx₀ ⟨1, heig_A⟩
  exact ⟨hA, hns, hx₀, heig_inv, heig_A, P, hP, hvx,
    P.toSet_subset_solidEllipsoid_of_isInscribed hA hP, hLmax⟩

/-- Unconditional non-degenerate power-of-two witness (`n = 4 = 2^2`):
`A = ellipsoidCounterexample 4` is positive definite, non-scalar, and NOT scalar on `y₀⊥`, yet
admits an inscribed centred parallelepiped through `x₀ = vertexCounterexample 4` attaining
`maxTotalFacetArea 4 A`. -/
theorem standing_hypotheses_nonvacuous_pow_two_eigenvector :
    let A := ellipsoidCounterexample 4
    let x₀ := vertexCounterexample 4 (by omega)
    let y₀ := (CFC.sqrt A)⁻¹.toEuclideanLin x₀
    A.PosDef ∧
      (∀ c : ℝ, A ≠ c • (1 : Matrix (Fin 4) (Fin 4) ℝ)) ∧
      x₀ ∈ ellipsoid A ∧
      A⁻¹ *ᵥ y₀.ofLp = (1 : ℝ) • y₀.ofLp ∧
      ∃ P : CentredParallelepiped 4,
        P.IsInscribed (ellipsoid A) ∧
        P.HasVertex x₀ ∧
        P.totalFacetArea = maxTotalFacetArea 4 A := by
  intro A x₀ y₀
  have hA : A.PosDef := posDef_ellipsoidCounterexample
  have hns : ∀ c : ℝ, A ≠ c • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    intro c hc
    have h0 := congrFun (congrFun hc 0) 0
    have h3 := congrFun (congrFun hc 3) 3
    simp [A, ellipsoidCounterexample_def] at h0 h3
    linarith
  have hx₀ : x₀ ∈ ellipsoid A := vertexCounterexample_mem_ellipsoid (by omega)
  have heig : A⁻¹ *ᵥ y₀.ofLp = (1 : ℝ) • y₀.ofLp :=
    vertexCounterexample_is_eigenvector (by omega)
  obtain ⟨P, hP, hvx, hSmax⟩ :=
    exists_inscribed_hasVertex_totalFacetArea_eq_of_eigenvector_pow_two (k := 2) hA hx₀ ⟨1, heig⟩
  exact ⟨hA, hns, hx₀, heig, P, hP, hvx, hSmax⟩

/-- Unconditional non-degenerate axisymmetric witness in odd dimension (`n = 3`): for the
non-scalar matrix `A = diag(1, 4, 4)` and `x₀ = e₀`, `A⁻¹` acts as a scalar on `y₀⊥` and there
exists an inscribed centred parallelepiped through `x₀` attaining `maxTotalFacetArea 3 A`. -/
theorem standing_hypotheses_nonvacuous_scalar_perp :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 4, 4]
    let x₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let y₀ := (CFC.sqrt A)⁻¹.toEuclideanLin x₀
    A.PosDef ∧
      (∀ c : ℝ, A ≠ c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ∧
      x₀ ∈ ellipsoid A ∧
      A⁻¹ *ᵥ y₀.ofLp = (1 : ℝ) • y₀.ofLp ∧
      (∀ v : EuclideanSpace ℝ (Fin 3), ⟪y₀, v⟫_ℝ = 0 → A⁻¹ *ᵥ v.ofLp = (1 / 4 : ℝ) • v.ofLp) ∧
      ∃ P : CentredParallelepiped 3,
        P.IsInscribed (ellipsoid A) ∧
        P.HasVertex x₀ ∧
        P.totalFacetArea = maxTotalFacetArea 3 A := by
  intro A x₀ y₀
  have hA : A.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hns : ∀ c : ℝ, A ≠ c • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    intro c hc
    have h0 := congrFun (congrFun hc 0) 0
    have h1 := congrFun (congrFun hc 1) 1
    simp [A] at h0 h1
    linarith
  have hAinv : A⁻¹ = Matrix.diagonal ![1, (1 / 4 : ℝ), 1 / 4] := by
    refine Matrix.inv_eq_left_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hsqrt : CFC.sqrt A = Matrix.diagonal ![1, (2 : ℝ), 2] := by
    refine CFC.sqrt_unique ?_ ?_
    · rw [Matrix.diagonal_mul_diagonal]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A] <;> norm_num
    · exact Matrix.nonneg_iff_posSemidef.2
        (Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num)
  have hsqrt_inv : (CFC.sqrt A)⁻¹ = Matrix.diagonal ![1, (1 / 2 : ℝ), 1 / 2] := by
    rw [hsqrt]
    refine Matrix.inv_eq_left_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hy₀ : y₀ = x₀ := by
    ext i
    fin_cases i <;> simp [y₀, x₀, hsqrt_inv, Matrix.toLpLin_apply]
  have hx₀ : x₀ ∈ ellipsoid A := by
    rw [mem_ellipsoid_iff, EuclideanSpace.inner_single_left]
    simp [x₀, hAinv, Matrix.toLpLin_apply]
  have heig : A⁻¹ *ᵥ y₀.ofLp = (1 : ℝ) • y₀.ofLp := by
    rw [hy₀, hAinv]
    ext i
    fin_cases i <;> simp [x₀, Matrix.mulVec_diagonal]
  have hperp : ∀ v : EuclideanSpace ℝ (Fin 3),
      ⟪y₀, v⟫_ℝ = 0 → A⁻¹ *ᵥ v.ofLp = (1 / 4 : ℝ) • v.ofLp := by
    intro v hv
    rw [hy₀, EuclideanSpace.inner_single_left] at hv
    simp only [map_one, one_mul] at hv
    rw [hAinv]
    ext i
    fin_cases i
    · simp [Matrix.mulVec_diagonal, hv]
    · simp [Matrix.mulVec_diagonal]
    · simp [Matrix.mulVec_diagonal]
  obtain ⟨P, hP, hvx, hSmax⟩ :=
    exists_inscribed_hasVertex_totalFacetArea_eq_of_eigenvector_scalar_perp le_rfl hA hx₀
      ⟨1, heig⟩ ⟨1 / 4, hperp⟩
  exact ⟨hA, hns, hx₀, heig, hperp, P, hP, hvx, hSmax⟩

end NonVacuityWitnesses

end Papers.arxiv_2510_16488
