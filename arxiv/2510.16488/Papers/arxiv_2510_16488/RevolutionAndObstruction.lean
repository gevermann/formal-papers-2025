module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kania, "Parallelepipeds of maximal
   facet area and total edge length in ellipsoids, through prescribed boundary points",
   arXiv:2510.16488 (v4), https://arxiv.org/abs/2510.16488v4. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16488.FacetAreaVertex

/-!
# Ellipsoids of Revolution, Simultaneous Maximization, and the Restricted Schur–Horn Set

Formalization of Proposition `\label{prop:revolution}` (Section 5) and Section 6 of
`main.tex` (`arXiv:2510.16488v4`): simultaneous maximal
edge-length and facet-area attainment on ellipsoids of revolution and balls, the restricted
Schur–Horn barycentric set $\mathcal{B}(C, y)$ and its orthogonal-stabiliser characterization, and
an unconditional non-degenerate ellipsoid-of-revolution non-vacuity witness.

## Main declarations

* **Ellipsoids of revolution and balls**:
  `posDef_ellipsoidOfRevolution`,
  `exists_inscribed_hasVertex_simultaneous_max_of_revolution_ge_one`,
  `exists_inscribed_hasVertex_simultaneous_max_of_revolution`,
  `exists_inscribed_hasVertex_simultaneous_max_of_scalar`.
* **Restricted Schur–Horn set**:
  `barycentricEqualDiagSet`, `barycentricEqualDiagSet_def`, `mem_barycentricEqualDiagSet_iff`,
  `exists_inscribed_hasVertex_totalFacetArea_eq_iff_barycentricSet_nonempty`,
  `mem_barycentricEqualDiagSet_iff_stabiliser`.
* **Non-vacuity witness**:
  `standing_hypotheses_nonvacuous_revolution`.

## Source correspondence

Read against `main.tex` (`arXiv:2510.16488v4`):

* Section 5 (`\label{prop:revolution}`, `lines 589–617`):
  `posDef_ellipsoidOfRevolution`,
  `exists_inscribed_hasVertex_simultaneous_max_of_revolution_ge_one`,
  `exists_inscribed_hasVertex_simultaneous_max_of_revolution`,
  `exists_inscribed_hasVertex_simultaneous_max_of_scalar`.
* Section 6 (`\label{sec:restricted}`, `lines 673–709`):
  `barycentricEqualDiagSet`, `barycentricEqualDiagSet_def`, `mem_barycentricEqualDiagSet_iff`,
  `exists_inscribed_hasVertex_totalFacetArea_eq_iff_barycentricSet_nonempty`,
  `mem_barycentricEqualDiagSet_iff_stabiliser`.
-/

public section

open scoped InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2510_16488

/-! ### Common Linear-Algebra Helpers -/

private lemma cfcSqrt_linearEquiv_symm_apply {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (x : EuclideanSpace ℝ (Fin n)) :
    ((CFC.sqrt A).toEuclideanCLE (posDef_cfcSqrt hA).det_pos.ne').toLinearEquiv.symm x =
      (CFC.sqrt A)⁻¹.toEuclideanLin x :=
  Matrix.toEuclideanCLE_symm_apply (CFC.sqrt A) (posDef_cfcSqrt hA).det_pos.ne' x

private lemma trace_transpose_mul_mul_of_mem_orth {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ)
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    (Uᵀ * M * U).trace = M.trace := by
  rw [Matrix.trace_mul_comm (Uᵀ * M) U, ← Matrix.mul_assoc,
    (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hU, Matrix.one_mul]

private lemma diag_transpose_mul_vecMulVec {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (Uᵀ * Matrix.vecMulVec y.ofLp y.ofLp * U) i i = (Uᵀ *ᵥ y.ofLp) i ^ 2 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply, Matrix.mulVec,
    dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

private lemma vecMulVec_self_mul_self {n : ℕ} {y₀ : EuclideanSpace ℝ (Fin n)} (hy₀ : ‖y₀‖ = 1) :
    Matrix.vecMulVec y₀.ofLp y₀.ofLp * Matrix.vecMulVec y₀.ofLp y₀.ofLp =
      Matrix.vecMulVec y₀.ofLp y₀.ofLp := by
  have hsq : ∑ k : Fin n, y₀.ofLp k ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq y₀, hy₀, one_pow]
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
  calc
    ∑ k : Fin n, y₀.ofLp i * y₀.ofLp k * (y₀.ofLp k * y₀.ofLp j)
        = (y₀.ofLp i * y₀.ofLp j) * ∑ k : Fin n, y₀.ofLp k ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
    _ = y₀.ofLp i * y₀.ofLp j := by rw [hsq, mul_one]

private lemma inv_ellipsoidOfRevolution {n : ℕ} {y₀ : EuclideanSpace ℝ (Fin n)}
    (hy₀ : ‖y₀‖ = 1) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a • Matrix.vecMulVec y₀.ofLp y₀.ofLp +
        b • (1 - Matrix.vecMulVec y₀.ofLp y₀.ofLp))⁻¹ =
      a⁻¹ • Matrix.vecMulVec y₀.ofLp y₀.ofLp +
        b⁻¹ • (1 - Matrix.vecMulVec y₀.ofLp y₀.ofLp) := by
  let P : Matrix (Fin n) (Fin n) ℝ := Matrix.vecMulVec y₀.ofLp y₀.ofLp
  have hPP : P * P = P := vecMulVec_self_mul_self hy₀
  have hP1P : P * (1 - P) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hPP, sub_self]
  have h1PP : (1 - P) * P = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hPP, sub_self]
  have h1P1P : (1 - P) * (1 - P) = 1 - P := by
    rw [Matrix.sub_mul, Matrix.one_mul, hP1P, sub_zero]
  refine Matrix.inv_eq_left_inv ?_
  dsimp only [P] at hPP hP1P h1PP h1P1P
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [hPP, hP1P, h1PP, h1P1P, mul_inv_cancel₀ ha, mul_inv_cancel₀ hb]
  simp

/-! ### 1. Balls and Ellipsoids of Revolution -/

section Revolution

/-- An ellipsoid-of-revolution matrix `a • y₀ y₀ᵀ + b • (1 - y₀ y₀ᵀ)` is positive definite
whenever `‖y₀‖ = 1` and `a, b > 0`. -/
theorem posDef_ellipsoidOfRevolution {n : ℕ} {y₀ : EuclideanSpace ℝ (Fin n)} (hy₀ : ‖y₀‖ = 1)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a • Matrix.vecMulVec y₀.ofLp y₀.ofLp +
      b • (1 - Matrix.vecMulVec y₀.ofLp y₀.ofLp)).PosDef := by
  let P : Matrix (Fin n) (Fin n) ℝ := Matrix.vecMulVec y₀.ofLp y₀.ofLp
  let A : Matrix (Fin n) (Fin n) ℝ := a • P + b • (1 - P)
  have hsymm : A.IsHermitian := by
    ext i j
    simp only [A, P, Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.sub_apply, Matrix.one_apply, Matrix.vecMulVec_apply, smul_eq_mul, star_trivial,
      eq_comm, mul_comm]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx ↦ ?_
  let xe : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  have hnorm_pos : 0 < ‖xe‖ ^ 2 := by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_pos' (fun i _ ↦ sq_nonneg (x i)) ⟨k, Finset.mem_univ k, sq_pos_of_ne_zero hk⟩
  have hdot_one : star x ⬝ᵥ x = ‖xe‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [xe, dotProduct, sq]
  have hdot_P : star x ⬝ᵥ (P *ᵥ x) = ⟪y₀, xe⟫_ℝ ^ 2 := by
    have hinner : ⟪y₀, xe⟫_ℝ = ∑ i : Fin n, y₀.ofLp i * x i := by
      simp [xe, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hinner]
    simp only [P, star_trivial, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq,
      Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hle : ⟪y₀, xe⟫_ℝ ^ 2 ≤ ‖xe‖ ^ 2 := by
    have habs : |⟪y₀, xe⟫_ℝ| ≤ |‖xe‖| := by
      simpa [hy₀, abs_norm] using abs_real_inner_le_norm y₀ xe
    exact sq_le_sq.mpr habs
  have hdot_A :
      star x ⬝ᵥ (A *ᵥ x) = a * ⟪y₀, xe⟫_ℝ ^ 2 + b * (‖xe‖ ^ 2 - ⟪y₀, xe⟫_ℝ ^ 2) := by
    simp only [A, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul, hdot_one, hdot_P]
  rw [hdot_A]
  have hmin_pos : 0 < min a b := lt_min ha hb
  have hterm1 : min a b * ⟪y₀, xe⟫_ℝ ^ 2 ≤ a * ⟪y₀, xe⟫_ℝ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_left a b) (sq_nonneg _)
  have hterm2 : min a b * (‖xe‖ ^ 2 - ⟪y₀, xe⟫_ℝ ^ 2) ≤ b * (‖xe‖ ^ 2 - ⟪y₀, xe⟫_ℝ ^ 2) :=
    mul_le_mul_of_nonneg_right (min_le_right a b) (sub_nonneg.mpr hle)
  calc
    0 < min a b * ‖xe‖ ^ 2 := mul_pos hmin_pos hnorm_pos
    _ = min a b * ⟪y₀, xe⟫_ℝ ^ 2 + min a b * (‖xe‖ ^ 2 - ⟪y₀, xe⟫_ℝ ^ 2) := by ring
    _ ≤ a * ⟪y₀, xe⟫_ℝ ^ 2 + b * (‖xe‖ ^ 2 - ⟪y₀, xe⟫_ℝ ^ 2) := add_le_add hterm1 hterm2

/-- For every `1 ≤ n` and any ellipsoid of revolution `A = a • y₀ y₀ᵀ + b • (1 - y₀ y₀ᵀ)`
around `y₀ = (CFC.sqrt A)⁻¹ x₀` (`a, b > 0`), there exists a single inscribed centred
parallelepiped having `x₀` as a vertex that simultaneously attains `maxTotalEdgeLength A` and
`maxTotalFacetArea n A`. -/
theorem exists_inscribed_hasVertex_simultaneous_max_of_revolution_ge_one {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ ellipsoid A)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hA_rev : let y₀ := (CFC.sqrt A)⁻¹.toEuclideanLin x₀
      A = a • Matrix.vecMulVec y₀.ofLp y₀.ofLp +
        b • (1 - Matrix.vecMulVec y₀.ofLp y₀.ofLp)) :
    ∃ P : CentredParallelepiped n,
      P.IsInscribed (ellipsoid A) ∧
      P.HasVertex x₀ ∧
      P.totalEdgeLength = maxTotalEdgeLength A ∧
      P.totalFacetArea = maxTotalFacetArea n A := by
  let y₀ : EuclideanSpace ℝ (Fin n) := (CFC.sqrt A)⁻¹.toEuclideanLin x₀
  have hy₀ : ‖y₀‖ = 1 :=
    mem_sphere_zero_iff_norm.mp ((mem_ellipsoid_iff_inv_sqrt_mem_sphere hA x₀).mp hx₀)
  obtain ⟨U, hU, hbary⟩ := exists_mem_orthogonalGroup_barycentric hn hy₀
  have hU_bary : ∀ i : Fin n, (Uᵀ *ᵥ y₀.ofLp) i = 1 / √(n : ℝ) := fun i ↦ by
    rw [← inner_orthCol_eq_transpose_mulVec, real_inner_comm]
    exact inner_eq_inv_sqrt_of_barycentric hU hbary i
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  let lam : Fin n → ℝ := fun _ ↦ 2 / √(n : ℝ)
  have hlam : ∀ i, 0 < lam i := fun _ ↦ div_pos zero_lt_two hsqrt_pos
  have hsum4 : ∑ i : Fin n, lam i ^ 2 = 4 := by
    simp only [lam, div_pow, Real.sq_sqrt hn_pos.le, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hn_pos.ne']
    norm_num
  let P := (CentredParallelepiped.ofOrthotope U hU lam hlam).mapLinearEquiv
    ((CFC.sqrt A).toEuclideanCLE (posDef_cfcSqrt hA).det_pos.ne').toLinearEquiv
  have hP : P.IsInscribed (ellipsoid A) :=
    (CentredParallelepiped.isInscribed_ellipsoid_iff_exists_ofOrthotope hA P).mpr
      ⟨U, hU, lam, hlam, hsum4, rfl⟩
  have hvx : P.HasVertex x₀ := by
    rw [CentredParallelepiped.hasVertex_mapLinearEquiv_iff, cfcSqrt_linearEquiv_symm_apply hA,
      CentredParallelepiped.hasVertex_ofOrthotope_iff]
    refine ⟨fun _ ↦ true, fun i ↦ ?_⟩
    rw [show orthCol (flipCols U fun _ ↦ true) i = orthCol U i by simp,
      inner_orthCol_eq_transpose_mulVec, hU_bary i]
    dsimp only [lam]
    ring
  have hU_coord_sq : ∀ i : Fin n, (Uᵀ *ᵥ y₀.ofLp) i ^ 2 = 1 / (n : ℝ) := fun i ↦ by
    rw [hU_bary i, div_pow, one_pow, Real.sq_sqrt hn_pos.le]
  have hconj_rev : ∀ (α β : ℝ) (M : Matrix (Fin n) (Fin n) ℝ),
      M = α • Matrix.vecMulVec y₀.ofLp y₀.ofLp +
        β • (1 - Matrix.vecMulVec y₀.ofLp y₀.ofLp) →
      ∀ i : Fin n, (Uᵀ * M * U) i i = α * (1 / (n : ℝ)) + β * (1 - 1 / (n : ℝ)) := by
    intro α β M hM i
    let Py : Matrix (Fin n) (Fin n) ℝ := Matrix.vecMulVec y₀.ofLp y₀.ofLp
    have hUU : (Uᵀ * U) i i = 1 := by
      rw [(Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hU, Matrix.one_apply_eq]
    have hMP : (Uᵀ * M * U) i i =
        α * (Uᵀ * Py * U) i i + β * ((Uᵀ * U) i i - (Uᵀ * Py * U) i i) := by
      rw [hM]
      simp only [Py, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul]
    rw [hMP, hUU, diag_transpose_mul_vecMulVec U y₀ i, hU_coord_sq i]
  have hdiag_A : ∀ i : Fin n, (Uᵀ * A * U) i i = A.trace * (Uᵀ *ᵥ y₀.ofLp) i ^ 2 := by
    have hconst : ∀ i : Fin n,
        (Uᵀ * A * U) i i = a * (1 / (n : ℝ)) + b * (1 - 1 / (n : ℝ)) :=
      fun i ↦ hconj_rev a b A hA_rev i
    have htr : A.trace = (n : ℝ) * (a * (1 / (n : ℝ)) + b * (1 - 1 / (n : ℝ))) := by
      calc
        A.trace = (Uᵀ * A * U).trace := (trace_transpose_mul_mul_of_mem_orth A hU).symm
        _ = ∑ i : Fin n, (Uᵀ * A * U) i i := rfl
        _ = ∑ _i : Fin n, (a * (1 / (n : ℝ)) + b * (1 - 1 / (n : ℝ))) :=
              Finset.sum_congr rfl fun i _ ↦ hconst i
        _ = (n : ℝ) * (a * (1 / (n : ℝ)) + b * (1 - 1 / (n : ℝ))) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    intro i
    rw [hconst i, htr, hU_coord_sq i]
    field_simp [hn_pos.ne']
  have hL_max : P.totalEdgeLength = maxTotalEdgeLength A := by
    refine (totalEdgeLength_eq_of_hasVertex_iff hn hA hx₀ hP hvx).mpr ?_
    let hlam_vtx : ∀ i, 0 < 2 * (Uᵀ *ᵥ y₀.ofLp) i := fun i ↦ by
      rw [hU_bary i]
      exact mul_pos zero_lt_two (div_pos one_pos hsqrt_pos)
    have horth_eq :
        CentredParallelepiped.ofOrthotope U hU lam hlam =
          CentredParallelepiped.ofOrthotope U hU (fun i ↦ 2 * (Uᵀ *ᵥ y₀.ofLp) i) hlam_vtx := by
      ext i
      simp only [CentredParallelepiped.ofOrthotope_edgeVec, lam, hU_bary i]
      rw [show (2 : ℝ) / √(n : ℝ) = 2 * (1 / √(n : ℝ)) by ring]
    have hP_eq :
        P.toSet =
          ((CentredParallelepiped.ofOrthotope U hU (fun i ↦ 2 * (Uᵀ *ᵥ y₀.ofLp) i) hlam_vtx
            ).mapLinearEquiv ((CFC.sqrt A).toEuclideanCLE
              (posDef_cfcSqrt hA).det_pos.ne').toLinearEquiv).toSet := by
      dsimp only [P]
      rw [horth_eq]
    exact ⟨U, hU, hlam_vtx, fun i ↦ by rw [hU_bary i]; positivity, hdiag_A, hP_eq⟩
  have hA_inv :
      A⁻¹ = a⁻¹ • Matrix.vecMulVec y₀.ofLp y₀.ofLp +
        b⁻¹ • (1 - Matrix.vecMulVec y₀.ofLp y₀.ofLp) := by
    rw [show A = a • Matrix.vecMulVec y₀.ofLp y₀.ofLp +
        b • (1 - Matrix.vecMulVec y₀.ofLp y₀.ofLp) from hA_rev]
    exact inv_ellipsoidOfRevolution hy₀ ha.ne' hb.ne'
  have hdiag_inv : ∀ i : Fin n, (Uᵀ * A⁻¹ * U) i i = A⁻¹.trace / (n : ℝ) := by
    have hconst : ∀ i : Fin n,
        (Uᵀ * A⁻¹ * U) i i = a⁻¹ * (1 / (n : ℝ)) + b⁻¹ * (1 - 1 / (n : ℝ)) :=
      fun i ↦ hconj_rev a⁻¹ b⁻¹ A⁻¹ hA_inv i
    have htr : A⁻¹.trace = (n : ℝ) * (a⁻¹ * (1 / (n : ℝ)) + b⁻¹ * (1 - 1 / (n : ℝ))) := by
      calc
        A⁻¹.trace = (Uᵀ * A⁻¹ * U).trace := (trace_transpose_mul_mul_of_mem_orth A⁻¹ hU).symm
        _ = ∑ i : Fin n, (Uᵀ * A⁻¹ * U) i i := rfl
        _ = ∑ _i : Fin n, (a⁻¹ * (1 / (n : ℝ)) + b⁻¹ * (1 - 1 / (n : ℝ))) :=
              Finset.sum_congr rfl fun i _ ↦ hconst i
        _ = (n : ℝ) * (a⁻¹ * (1 / (n : ℝ)) + b⁻¹ * (1 - 1 / (n : ℝ))) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    intro i
    rw [hconst i, htr, mul_div_cancel_left₀ _ hn_pos.ne']
  have hS_max : P.totalFacetArea = maxTotalFacetArea n A := by
    rcases (by omega : n = 2 ∨ (n = 1 ∨ 3 ≤ n)) with rfl | hn13
    · refine (totalFacetArea_eq_maxTotalFacetArea_iff_fin_two hA hP).mpr
        ⟨U, hU, lam, hlam, hsum4, ?_, rfl⟩
      rw [hdiag_inv 0, hdiag_inv 1]
    · exact (totalFacetArea_eq_maxTotalFacetArea_iff hn13 hA hP).mpr
        ⟨U, hU, lam, hlam, fun _ ↦ rfl, hdiag_inv, rfl⟩
  exact ⟨P, hP, hvx, hL_max, hS_max⟩

/-- For `3 ≤ n` and any ellipsoid of revolution `A = a • y₀ y₀ᵀ + b • (1 - y₀ y₀ᵀ)` around
`y₀ = (CFC.sqrt A)⁻¹ x₀` (`a, b > 0`), there exists a single inscribed centred parallelepiped
having `x₀` as a vertex that simultaneously attains `maxTotalEdgeLength A` and
`maxTotalFacetArea n A`. -/
theorem exists_inscribed_hasVertex_simultaneous_max_of_revolution {n : ℕ} (hn : 3 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ ellipsoid A)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hA_rev : let y₀ := (CFC.sqrt A)⁻¹.toEuclideanLin x₀
      A = a • Matrix.vecMulVec y₀.ofLp y₀.ofLp +
        b • (1 - Matrix.vecMulVec y₀.ofLp y₀.ofLp)) :
    ∃ P : CentredParallelepiped n,
      P.IsInscribed (ellipsoid A) ∧
      P.HasVertex x₀ ∧
      P.totalEdgeLength = maxTotalEdgeLength A ∧
      P.totalFacetArea = maxTotalFacetArea n A :=
  exists_inscribed_hasVertex_simultaneous_max_of_revolution_ge_one (by omega) hA hx₀ ha hb hA_rev

/-- For every `1 ≤ n`, `0 < c`, and boundary point `x₀ ∈ ellipsoid (c • 1)` of a Euclidean ball,
there exists an inscribed centred parallelepiped having `x₀` as a vertex that simultaneously
attains `maxTotalEdgeLength (c • 1)` and `maxTotalFacetArea n (c • 1)`. -/
theorem exists_inscribed_hasVertex_simultaneous_max_of_scalar {n : ℕ} (hn : 1 ≤ n)
    {c : ℝ} (hc : 0 < c) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ ellipsoid (c • (1 : Matrix (Fin n) (Fin n) ℝ))) :
    ∃ P : CentredParallelepiped n,
      P.IsInscribed (ellipsoid (c • (1 : Matrix (Fin n) (Fin n) ℝ))) ∧
      P.HasVertex x₀ ∧
      P.totalEdgeLength = maxTotalEdgeLength (c • (1 : Matrix (Fin n) (Fin n) ℝ)) ∧
      P.totalFacetArea = maxTotalFacetArea n (c • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  let A : Matrix (Fin n) (Fin n) ℝ := c • 1
  have hA : A.PosDef := by
    have hdiag : A = Matrix.diagonal (fun _ : Fin n ↦ c) := by
      ext i j
      simp [A, Matrix.one_apply, Matrix.diagonal_apply]
    rw [hdiag]
    exact Matrix.posDef_diagonal_iff.mpr fun _ ↦ hc
  refine exists_inscribed_hasVertex_simultaneous_max_of_revolution_ge_one hn hA hx₀ hc hc ?_
  dsimp only
  rw [← smul_add, add_sub_cancel]

end Revolution

/-! ### 2. Restricted Schur–Horn Set `\mathcal{B}(C, y)` -/

section RestrictedSchurHorn

/-- The restricted Schur–Horn set $\mathcal{B}(C, y)$ of orthogonal matrices $U \in O(n)$ that are
barycentric with respect to $y$ and satisfy $\mathrm{diag}(U^{\top} C U) =
  \frac{\mathrm{tr}\, C}{n} \mathbf{1}$. -/
def barycentricEqualDiagSet {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {U | U ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
    (1 / √(n : ℝ)) • ∑ i, orthCol U i = y ∧
    ∀ i, (Uᵀ * C * U) i i = C.trace / (n : ℝ)}

/-- Definitional unfolding of `barycentricEqualDiagSet`. -/
theorem barycentricEqualDiagSet_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    barycentricEqualDiagSet C y =
      {U | U ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
        (1 / √(n : ℝ)) • ∑ i, orthCol U i = y ∧
        ∀ i, (Uᵀ * C * U) i i = C.trace / (n : ℝ)} :=
  (rfl)

/-- Membership characterization for `barycentricEqualDiagSet`. -/
theorem mem_barycentricEqualDiagSet_iff {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {y : EuclideanSpace ℝ (Fin n)} {U : Matrix (Fin n) (Fin n) ℝ} :
    U ∈ barycentricEqualDiagSet C y ↔
      U ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
      (1 / √(n : ℝ)) • ∑ i, orthCol U i = y ∧
      ∀ i, (Uᵀ * C * U) i i = C.trace / (n : ℝ) :=
  (Iff.rfl)

/-- For `3 ≤ n`, positive-definite `A`, and `x₀ ∈ ellipsoid A`, there exists an inscribed centred
parallelepiped through `x₀` attaining `maxTotalFacetArea n A` if and only if the restricted
Schur–Horn set `barycentricEqualDiagSet A⁻¹ ((CFC.sqrt A)⁻¹ x₀)` is nonempty. -/
theorem exists_inscribed_hasVertex_totalFacetArea_eq_iff_barycentricSet_nonempty
    {n : ℕ} (hn : 3 ≤ n) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ ellipsoid A) :
    (∃ P : CentredParallelepiped n,
      P.IsInscribed (ellipsoid A) ∧
      P.HasVertex x₀ ∧
      P.totalFacetArea = maxTotalFacetArea n A) ↔
      (barycentricEqualDiagSet A⁻¹ ((CFC.sqrt A)⁻¹.toEuclideanLin x₀)).Nonempty := by
  rw [exists_inscribed_hasVertex_totalFacetArea_eq_iff_barycentric hn hA hx₀]
  simp only [Set.Nonempty, mem_barycentricEqualDiagSet_iff]

/-- Stabiliser characterization of `barycentricEqualDiagSet C y`: relative to any fixed
barycentric basis `U₀ ∈ O(n)`, elements of `barycentricEqualDiagSet C y` are precisely
`U = U₀ * V` where `V ∈ O(n)` fixes the all-ones vector and equalizes the diagonal of
`Vᵀ * (U₀ᵀ * C * U₀) * V`. -/
theorem mem_barycentricEqualDiagSet_iff_stabiliser {n : ℕ} (hn : 1 ≤ n)
    (C : Matrix (Fin n) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin n))
    {U₀ : Matrix (Fin n) (Fin n) ℝ} (hU₀ : U₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hU₀_bary : (1 / √(n : ℝ)) • ∑ i, orthCol U₀ i = y)
    (U : Matrix (Fin n) (Fin n) ℝ) :
    U ∈ barycentricEqualDiagSet C y ↔
      ∃ V ∈ Matrix.orthogonalGroup (Fin n) ℝ,
        V *ᵥ (fun _ ↦ (1 : ℝ)) = (fun _ ↦ (1 : ℝ)) ∧
        (∀ i, (Vᵀ * (U₀ᵀ * C * U₀) * V) i i = (U₀ᵀ * C * U₀).trace / (n : ℝ)) ∧
        U = U₀ * V := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hc_ne : (1 / √(n : ℝ)) ≠ 0 := (div_pos one_pos hsqrt_pos).ne'
  have hsum_orthCol : ∀ W : Matrix (Fin n) (Fin n) ℝ,
      ((1 / √(n : ℝ)) • ∑ i, orthCol W i).ofLp =
        (1 / √(n : ℝ)) • (W *ᵥ (fun _ : Fin n ↦ (1 : ℝ))) := fun W ↦ by
    ext j
    simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, Finset.sum_apply, orthCol_apply,
      smul_eq_mul, Matrix.mulVec, dotProduct, mul_one]
  have hU₀_ones : (1 / √(n : ℝ)) • (U₀ *ᵥ (fun _ : Fin n ↦ (1 : ℝ))) = y.ofLp := by
    rw [← hsum_orthCol U₀, hU₀_bary]
  have htr : (U₀ᵀ * C * U₀).trace = C.trace := trace_transpose_mul_mul_of_mem_orth C hU₀
  rw [mem_barycentricEqualDiagSet_iff]
  constructor
  · rintro ⟨hU, hU_bary, hU_diag⟩
    let V : Matrix (Fin n) (Fin n) ℝ := U₀ᵀ * U
    have hU₀T : U₀ᵀ ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff']
      simpa using (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hU₀
    have hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ := mul_mem hU₀T hU
    have hUV : U = U₀ * V := by
      calc
        U = (U₀ * U₀ᵀ) * U := by
          rw [(Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hU₀, Matrix.one_mul]
        _ = U₀ * V := Matrix.mul_assoc _ _ _
    have hU_ones : (1 / √(n : ℝ)) • (U *ᵥ (fun _ : Fin n ↦ (1 : ℝ))) = y.ofLp := by
      rw [← hsum_orthCol U, hU_bary]
    have hones_eq : U *ᵥ (fun _ : Fin n ↦ (1 : ℝ)) = U₀ *ᵥ (fun _ : Fin n ↦ (1 : ℝ)) :=
      smul_right_injective _ hc_ne (hU_ones.trans hU₀_ones.symm)
    have hV1 : V *ᵥ (fun _ ↦ (1 : ℝ)) = (fun _ : Fin n ↦ (1 : ℝ)) := by
      calc
        V *ᵥ (fun _ ↦ (1 : ℝ)) = U₀ᵀ *ᵥ (U *ᵥ (fun _ ↦ (1 : ℝ))) := by
          dsimp only [V]; rw [Matrix.mulVec_mulVec]
        _ = U₀ᵀ *ᵥ (U₀ *ᵥ (fun _ ↦ (1 : ℝ))) := by rw [hones_eq]
        _ = (fun _ ↦ (1 : ℝ)) := by
          rw [Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hU₀,
            Matrix.one_mulVec]
    have hV_diag : ∀ i, (Vᵀ * (U₀ᵀ * C * U₀) * V) i i = (U₀ᵀ * C * U₀).trace / (n : ℝ) := by
      intro i
      have hconj : Vᵀ * (U₀ᵀ * C * U₀) * V = Uᵀ * C * U := by
        calc
          Vᵀ * (U₀ᵀ * C * U₀) * V = (U₀ * V)ᵀ * C * (U₀ * V) := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = Uᵀ * C * U := by rw [← hUV]
      rw [hconj, htr, hU_diag i]
    exact ⟨V, hV, hV1, hV_diag, hUV⟩
  · rintro ⟨V, hV, hV1, hV_diag, rfl⟩
    refine ⟨mul_mem hU₀ hV, ?_, ?_⟩
    · ext j
      have hj := congrFun (hsum_orthCol (U₀ * V)) j
      rw [← Matrix.mulVec_mulVec, hV1] at hj
      exact hj.trans (congrFun hU₀_ones j)
    · intro i
      have hconj : (U₀ * V)ᵀ * C * (U₀ * V) = Vᵀ * (U₀ᵀ * C * U₀) * V := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      rw [hconj, hV_diag i, htr]

end RestrictedSchurHorn

/-! ### 3. Unconditional Non-Degenerate Ellipsoid-of-Revolution Witness -/

section NonVacuityWitnesses

/-- Unconditional non-degenerate witness for ellipsoids of revolution (`n = 3`):
`A = 1 • (e₀ e₀ᵀ) + 4 • (1 - e₀ e₀ᵀ)` is positive definite and non-scalar, `x₀ = e₀` lies on
`ellipsoid A`, and there exists a single inscribed centred parallelepiped through `x₀`
simultaneously attaining `maxTotalEdgeLength A` and `maxTotalFacetArea 3 A`. -/
theorem standing_hypotheses_nonvacuous_revolution :
    let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let A : Matrix (Fin 3) (Fin 3) ℝ :=
      (1 : ℝ) • Matrix.vecMulVec e₀.ofLp e₀.ofLp +
        (4 : ℝ) • (1 - Matrix.vecMulVec e₀.ofLp e₀.ofLp)
    A.PosDef ∧
      (∀ c : ℝ, A ≠ c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ∧
      e₀ ∈ ellipsoid A ∧
      ∃ P : CentredParallelepiped 3,
        P.IsInscribed (ellipsoid A) ∧
        P.HasVertex e₀ ∧
        P.totalEdgeLength = maxTotalEdgeLength A ∧
        P.totalFacetArea = maxTotalFacetArea 3 A := by
  intro e₀ A
  have he₀_norm : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [e₀, PiLp.single_apply]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [hsq, one_pow])
  have hA : A.PosDef := posDef_ellipsoidOfRevolution he₀_norm zero_lt_one (by norm_num)
  have hA_diag : A = Matrix.diagonal ![1, (4 : ℝ), 4] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, e₀, Matrix.vecMulVec_apply]
  have hns : ∀ c : ℝ, A ≠ c • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    intro c hc
    have h0 := congrFun (congrFun hc 0) 0
    have h1 := congrFun (congrFun hc 1) 1
    rw [hA_diag] at h0 h1
    simp at h0 h1
    linarith
  have hAinv : A⁻¹ = Matrix.diagonal ![1, (1 / 4 : ℝ), 1 / 4] := by
    rw [hA_diag]
    refine Matrix.inv_eq_left_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hsqrt : CFC.sqrt A = Matrix.diagonal ![1, (2 : ℝ), 2] := by
    rw [hA_diag]
    refine CFC.sqrt_unique ?_ ?_
    · rw [Matrix.diagonal_mul_diagonal]
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> norm_num
    · exact Matrix.nonneg_iff_posSemidef.2
        (Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num)
  have hsqrt_inv : (CFC.sqrt A)⁻¹ = Matrix.diagonal ![1, (1 / 2 : ℝ), 1 / 2] := by
    rw [hsqrt]
    refine Matrix.inv_eq_left_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hy₀ : (CFC.sqrt A)⁻¹.toEuclideanLin e₀ = e₀ := by
    ext i
    fin_cases i <;> simp [e₀, hsqrt_inv, Matrix.toLpLin_apply]
  have hx₀ : e₀ ∈ ellipsoid A := by
    rw [mem_ellipsoid_iff, EuclideanSpace.inner_single_left]
    simp [e₀, hAinv, Matrix.toLpLin_apply]
  have hA_rev :
      let y₀ := (CFC.sqrt A)⁻¹.toEuclideanLin e₀
      A = (1 : ℝ) • Matrix.vecMulVec y₀.ofLp y₀.ofLp +
        (4 : ℝ) • (1 - Matrix.vecMulVec y₀.ofLp y₀.ofLp) := by
    dsimp only
    rw [hy₀]
  obtain ⟨P, hP, hvx, hL, hS⟩ :=
    exists_inscribed_hasVertex_simultaneous_max_of_revolution le_rfl hA hx₀ zero_lt_one
      (by norm_num) hA_rev
  exact ⟨hA, hns, hx₀, P, hP, hvx, hL, hS⟩

end NonVacuityWitnesses

end Papers.arxiv_2510_16488
