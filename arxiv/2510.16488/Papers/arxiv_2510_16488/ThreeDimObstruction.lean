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
public import Papers.arxiv_2510_16488.StabiliserAndAttainment

import TauCeti.Analysis.InnerProductSpace.CourantFischer

/-!
# Three-Dimensional Spectral Obstruction and Triaxial Ellipsoids

Formalization of Theorem `\label{thm:3d-obstruction}` from Section 5 of
`main.tex` (`arXiv:2510.16488v4`): the full `n = 3`
characterization that an inscribed parallelepiped through a principal-axis endpoint
`x₀ = A^{1/2} y₀` attains `S_max(E_A)` if and only if the two eigenvalues `γ₂, γ₃` of `A⁻¹` on
`y₀⊥` coincide, together with the triaxial ellipsoid corollary and unconditional non-degenerate
triaxial non-vacuity witnesses.

## Main declarations

* **Three-dimensional obstruction**:
  `exists_inscribed_hasVertex_totalFacetArea_eq_fin_three_iff_of_eigenbasis`,
  `exists_inscribed_hasVertex_totalFacetArea_eq_fin_three_iff`,
  `not_exists_inscribed_hasVertex_totalFacetArea_eq_of_triaxial`,
  `not_exists_inscribed_hasVertex_totalFacetArea_eq_of_diagonal_triaxial_pm`,
  `not_exists_inscribed_hasVertex_totalFacetArea_eq_of_diagonal_triaxial`.
* **Non-vacuity witnesses**:
  `standing_hypotheses_nonvacuous_triaxial`,
  `standing_hypotheses_nonvacuous_prescribed_L_non_eigenvector`.

## Source correspondence

Read against `main.tex` (`arXiv:2510.16488v4`):

* Section 5 (`\label{thm:3d-obstruction}`, `lines 622–671`):
  `exists_inscribed_hasVertex_totalFacetArea_eq_fin_three_iff_of_eigenbasis`,
  `exists_inscribed_hasVertex_totalFacetArea_eq_fin_three_iff`,
  `not_exists_inscribed_hasVertex_totalFacetArea_eq_of_triaxial`,
  `not_exists_inscribed_hasVertex_totalFacetArea_eq_of_diagonal_triaxial_pm`,
  `not_exists_inscribed_hasVertex_totalFacetArea_eq_of_diagonal_triaxial`.
* Section 3 (`\label{thm:L-prescribed}`, `lines 349–355`) and Section 5:
  `standing_hypotheses_nonvacuous_triaxial`,
  `standing_hypotheses_nonvacuous_prescribed_L_non_eigenvector`.
-/

public section

open scoped InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2510_16488

/-! ### Common Linear-Algebra Helpers -/

private lemma cfcSqrt_toEuclideanLin_inv_apply {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (y : EuclideanSpace ℝ (Fin n)) :
    (CFC.sqrt A)⁻¹.toEuclideanLin ((CFC.sqrt A).toEuclideanLin y) = y := by
  have hmul : (CFC.sqrt A)⁻¹ * CFC.sqrt A = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (posDef_cfcSqrt hA).det_pos.ne')
  rw [show (CFC.sqrt A)⁻¹.toEuclideanLin ((CFC.sqrt A).toEuclideanLin y) =
      ((CFC.sqrt A)⁻¹ * CFC.sqrt A).toEuclideanLin y by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same], hmul]
  simp

private lemma trace_transpose_mul_mul_of_mem_orth {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ)
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    (Uᵀ * M * U).trace = M.trace := by
  rw [Matrix.trace_mul_comm (Uᵀ * M) U, ← Matrix.mul_assoc,
    (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hU, Matrix.one_mul]

private lemma inner_orthCol_toEuclideanLin {n : ℕ} (U M : Matrix (Fin n) (Fin n) ℝ)
    (a b : Fin n) :
    ⟪orthCol U a, M.toEuclideanLin (orthCol U b)⟫_ℝ = (Uᵀ * M * U) a b := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, orthCol_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Finset.sum_mul]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun r _ ↦
    Finset.sum_congr rfl fun s _ ↦ by ring)

/-! ### 1. Three-Dimensional Obstruction & Triaxial Ellipsoid -/

section ThreeDimObstruction

/-- Eigenbasis form of the three-dimensional obstruction: when `(y₀, e₂, e₃)` is an orthonormal
eigenbasis of `A⁻¹` with eigenvalues `γ₁, γ₂, γ₃`, an inscribed parallelepiped through
`(CFC.sqrt A) y₀` attains `maxTotalFacetArea 3 A` if and only if `γ₂ = γ₃`. -/
theorem exists_inscribed_hasVertex_totalFacetArea_eq_fin_three_iff_of_eigenbasis
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.PosDef)
    {y₀ e₂ e₃ : EuclideanSpace ℝ (Fin 3)}
    (hy₀ : ‖y₀‖ = 1) (he₂ : ‖e₂‖ = 1) (he₃ : ‖e₃‖ = 1)
    (hy₂ : ⟪y₀, e₂⟫_ℝ = 0) (hy₃ : ⟪y₀, e₃⟫_ℝ = 0) (h₂₃ : ⟪e₂, e₃⟫_ℝ = 0)
    {γ₁ γ₂ γ₃ : ℝ}
    (hγ₁ : A⁻¹ *ᵥ y₀.ofLp = γ₁ • y₀.ofLp)
    (hγ₂ : A⁻¹ *ᵥ e₂.ofLp = γ₂ • e₂.ofLp)
    (hγ₃ : A⁻¹ *ᵥ e₃.ofLp = γ₃ • e₃.ofLp) :
    (∃ P : CentredParallelepiped 3,
      P.IsInscribed (ellipsoid A) ∧
      P.HasVertex ((CFC.sqrt A).toEuclideanLin y₀) ∧
      P.totalFacetArea = maxTotalFacetArea 3 A) ↔ γ₂ = γ₃ := by
  let x₀ : EuclideanSpace ℝ (Fin 3) := (CFC.sqrt A).toEuclideanLin y₀
  have hx₀ : x₀ ∈ ellipsoid A := by
    rw [ellipsoid_eq_image_sphere hA]
    exact ⟨y₀, mem_sphere_zero_iff_norm.mpr hy₀, rfl⟩
  have hy₀_eq : (CFC.sqrt A)⁻¹.toEuclideanLin x₀ = y₀ := cfcSqrt_toEuclideanLin_inv_apply hA y₀
  let v : Fin 3 → EuclideanSpace ℝ (Fin 3) := ![y₀, e₂, e₃]
  let Q₀ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun r c ↦ (v c).ofLp r
  have hQ₀_col : ∀ c : Fin 3, orthCol Q₀ c = v c := fun c ↦ by ext r; rfl
  have hv_orth : ∀ i j : Fin 3, ⟪v i, v j⟫_ℝ = if i = j then 1 else 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [v]
    · simp [hy₀]
    · simp [hy₂]
    · simp [hy₃]
    · simp [real_inner_comm, hy₂]
    · simp [he₂]
    · simp [h₂₃]
    · simp [real_inner_comm, hy₃]
    · simp [real_inner_comm, h₂₃]
    · simp [he₃]
  have hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    ext i j
    rw [← inner_orthCol_eq, hQ₀_col i, hQ₀_col j, hv_orth i j, Matrix.one_apply]
  have hQ₀T : Q₀ᵀ ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    simpa using (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hQ₀
  have hQ₀_diag : Q₀ᵀ * A⁻¹ * Q₀ = Matrix.diagonal ![γ₁, γ₂, γ₃] := by
    ext i j
    rw [← inner_orthCol_toEuclideanLin, hQ₀_col i, hQ₀_col j]
    have hAv : A⁻¹.toEuclideanLin (v j) = (![γ₁, γ₂, γ₃] j) • v j := by
      fin_cases j
      · ext k; exact congrFun hγ₁ k
      · ext k; exact congrFun hγ₂ k
      · ext k; exact congrFun hγ₃ k
    rw [hAv, real_inner_smul_right, hv_orth i j]
    by_cases hij : i = j <;> simp [hij]
  constructor
  · intro hP
    obtain ⟨U, hU, hbary, hdiag⟩ :=
      (exists_inscribed_hasVertex_totalFacetArea_eq_iff (by omega) hA hx₀).mp hP
    rw [hy₀_eq] at hbary
    let W : Matrix (Fin 3) (Fin 3) ℝ := Q₀ᵀ * U
    have hW : W ∈ Matrix.orthogonalGroup (Fin 3) ℝ := mul_mem hQ₀T hU
    have hW0 : ∀ i : Fin 3, W 0 i = 1 / √(3 : ℝ) := fun i ↦ by
      have h0 : W 0 i = (Uᵀ *ᵥ y₀.ofLp) i := by
        dsimp only [W]
        rw [Matrix.mul_apply]
        simp only [Matrix.transpose_apply, Matrix.mulVec, dotProduct, Q₀, Matrix.of_apply,
          v, Matrix.cons_val_zero]
        exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
      exact h0.trans (hbary i)
    have hW1_sum : ∑ i : Fin 3, W 1 i = 0 := by
      have hWW := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hW) 0) 1
      rw [Matrix.mul_apply, Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 1)] at hWW
      have hmul : ∑ i : Fin 3, W 0 i * Wᵀ i 1 = (1 / √(3 : ℝ)) * ∑ i : Fin 3, W 1 i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Matrix.transpose_apply, hW0 i]
      rw [hmul] at hWW
      exact (mul_eq_zero.mp hWW).resolve_left
        (one_div_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne')
    have hW_col : ∀ i : Fin 3, W 2 i ^ 2 = 2 / 3 - W 1 i ^ 2 := fun i ↦ by
      have hWTW := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hW) i) i
      rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply_eq] at hWTW
      have h0sq : W 0 i ^ 2 = (1 / 3 : ℝ) := by
        rw [hW0 i, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      have hsum : W 0 i ^ 2 + W 1 i ^ 2 + W 2 i ^ 2 = 1 := by
        simpa [Matrix.transpose_apply, sq] using hWTW
      linarith
    have hU_eq : U = Q₀ * W := by
      calc
        U = (Q₀ * Q₀ᵀ) * U := by
          rw [(Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hQ₀, Matrix.one_mul]
        _ = Q₀ * W := Matrix.mul_assoc _ _ _
    have hconj : Uᵀ * A⁻¹ * U = Wᵀ * Matrix.diagonal ![γ₁, γ₂, γ₃] * W := by
      calc
        Uᵀ * A⁻¹ * U = (Wᵀ * Q₀ᵀ) * A⁻¹ * (Q₀ * W) := by
          conv_lhs => rw [hU_eq, Matrix.transpose_mul]
        _ = Wᵀ * (Q₀ᵀ * A⁻¹ * Q₀) * W := by simp only [Matrix.mul_assoc]
        _ = Wᵀ * Matrix.diagonal ![γ₁, γ₂, γ₃] * W := by rw [hQ₀_diag]
    have htr : A⁻¹.trace = γ₁ + γ₂ + γ₃ := by
      calc
        A⁻¹.trace = (Q₀ᵀ * A⁻¹ * Q₀).trace :=
          (trace_transpose_mul_mul_of_mem_orth A⁻¹ hQ₀).symm
        _ = (Matrix.diagonal ![γ₁, γ₂, γ₃]).trace := by rw [hQ₀_diag]
        _ = γ₁ + γ₂ + γ₃ := by
          rw [Matrix.trace_diagonal, Fin.sum_univ_three]
          rfl
    have hdiag_val : ∀ i : Fin 3,
        (Uᵀ * A⁻¹ * U) i i = (γ₁ + 2 * γ₃) / 3 + (γ₂ - γ₃) * W 1 i ^ 2 := fun i ↦ by
      rw [hconj]
      have hsum :
          (Wᵀ * Matrix.diagonal ![γ₁, γ₂, γ₃] * W) i i =
            γ₁ * W 0 i ^ 2 + γ₂ * W 1 i ^ 2 + γ₃ * W 2 i ^ 2 := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, mul_ite,
          mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Fin.sum_univ_three]
        change W 0 i * γ₁ * W 0 i + W 1 i * γ₂ * W 1 i + W 2 i * γ₃ * W 2 i = _
        ring
      have h0sq : W 0 i ^ 2 = (1 / 3 : ℝ) := by
        rw [hW0 i, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      rw [hsum, h0sq, hW_col i]
      ring
    by_contra hne
    have hsub_ne : γ₂ - γ₃ ≠ 0 := sub_ne_zero.mpr hne
    have hW1_sq : ∀ i : Fin 3, W 1 i ^ 2 = (1 / 3 : ℝ) := fun i ↦ by
      have hi := hdiag i
      rw [hdiag_val i, htr] at hi
      have hmul : (γ₂ - γ₃) * W 1 i ^ 2 = (γ₂ - γ₃) * (1 / 3 : ℝ) := by linarith
      exact mul_left_cancel₀ hsub_ne hmul
    have hc_pos : 0 < √(1 / 3 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    have hsign : ∀ i : Fin 3, W 1 i = √(1 / 3 : ℝ) ∨ W 1 i = -√(1 / 3 : ℝ) := fun i ↦
      sq_eq_sq_iff_eq_or_eq_neg.mp
        ((hW1_sq i).trans (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 3)).symm)
    rw [Fin.sum_univ_three] at hW1_sum
    rcases hsign 0 with h0 | h0 <;> rcases hsign 1 with h1 | h1 <;>
      rcases hsign 2 with h2 | h2 <;> linarith
  · intro h23_eq
    refine exists_inscribed_hasVertex_totalFacetArea_eq_of_eigenvector_scalar_perp le_rfl hA hx₀
      ⟨γ₁, by rw [hy₀_eq]; exact hγ₁⟩ ⟨γ₂, fun w hw ↦ ?_⟩
    rw [hy₀_eq] at hw
    have hQQ : Q₀ * Q₀ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hQ₀
    have hAinv_Q₀ : A⁻¹ * Q₀ = Q₀ * Matrix.diagonal ![γ₁, γ₂, γ₂] := by
      calc
        A⁻¹ * Q₀ = (Q₀ * Q₀ᵀ) * A⁻¹ * Q₀ := by rw [hQQ, Matrix.one_mul]
        _ = Q₀ * (Q₀ᵀ * A⁻¹ * Q₀) := by simp only [Matrix.mul_assoc]
        _ = Q₀ * Matrix.diagonal ![γ₁, γ₂, γ₂] := by rw [hQ₀_diag, h23_eq]
    have hcoord0 : (Q₀ᵀ *ᵥ w.ofLp) 0 = 0 := by
      have h0 : (Q₀ᵀ *ᵥ w.ofLp) 0 = ⟪orthCol Q₀ 0, w⟫_ℝ :=
        (inner_orthCol_eq_transpose_mulVec Q₀ 0 w).symm
      rw [h0, hQ₀_col 0]
      exact hw
    have hdiag_mul :
        Matrix.diagonal ![γ₁, γ₂, γ₂] *ᵥ (Q₀ᵀ *ᵥ w.ofLp) = γ₂ • (Q₀ᵀ *ᵥ w.ofLp) := by
      ext i
      fin_cases i
      · simp [Matrix.mulVec_diagonal, hcoord0]
      · simp [Matrix.mulVec_diagonal]
      · simp [Matrix.mulVec_diagonal]
    calc
      A⁻¹ *ᵥ w.ofLp = A⁻¹ *ᵥ ((Q₀ * Q₀ᵀ) *ᵥ w.ofLp) := by rw [hQQ, Matrix.one_mulVec]
      _ = (A⁻¹ * (Q₀ * Q₀ᵀ)) *ᵥ w.ofLp := Matrix.mulVec_mulVec _ _ _
      _ = ((A⁻¹ * Q₀) * Q₀ᵀ) *ᵥ w.ofLp := by rw [Matrix.mul_assoc]
      _ = (A⁻¹ * Q₀) *ᵥ (Q₀ᵀ *ᵥ w.ofLp) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = Q₀ *ᵥ (Matrix.diagonal ![γ₁, γ₂, γ₂] *ᵥ (Q₀ᵀ *ᵥ w.ofLp)) := by
            rw [hAinv_Q₀, ← Matrix.mulVec_mulVec]
      _ = Q₀ *ᵥ (γ₂ • (Q₀ᵀ *ᵥ w.ofLp)) := by rw [hdiag_mul]
      _ = γ₂ • ((Q₀ * Q₀ᵀ) *ᵥ w.ofLp) := by rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
      _ = γ₂ • w.ofLp := by rw [hQQ, Matrix.one_mulVec]

/-- Canonical spectral form of the three-dimensional obstruction requiring no choice of auxiliary
orthonormal basis on `y₀⊥`: when `y₀` is a unit eigenvector of `A⁻¹`, an inscribed
parallelepiped through `(CFC.sqrt A) y₀` attains `maxTotalFacetArea 3 A` if and only if the
two eigenvalues of the restriction of `A⁻¹` to `(ℝ ∙ y₀)ᗮ` coincide. -/
theorem exists_inscribed_hasVertex_totalFacetArea_eq_fin_three_iff
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.PosDef)
    {y₀ : EuclideanSpace ℝ (Fin 3)} (hy₀ : ‖y₀‖ = 1)
    (heig : ∃ γ₁ : ℝ, A⁻¹ *ᵥ y₀.ofLp = γ₁ • y₀.ofLp) :
    (∃ P : CentredParallelepiped 3,
      P.IsInscribed (ellipsoid A) ∧
      P.HasVertex ((CFC.sqrt A).toEuclideanLin y₀) ∧
      P.totalFacetArea = maxTotalFacetArea 3 A) ↔
      let T : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := A⁻¹.toEuclideanLin
      have hT : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA.inv.isHermitian
      have hinv : ∀ v ∈ (ℝ ∙ y₀)ᗮ, T v ∈ (ℝ ∙ y₀)ᗮ := fun v hv ↦
        Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
          (Exists.elim heig fun γ₁ hγ₁ ↦
            let hTy₀ : T y₀ = γ₁ • y₀ := (WithLp.equiv 2 (Fin 3 → ℝ)).injective hγ₁
            (hT v y₀).trans <|
              (congrArg (⟪v, ·⟫_ℝ) hTy₀).trans <|
                (real_inner_smul_right v y₀ γ₁).trans <|
                  (congrArg (γ₁ * ·)
                    (Submodule.mem_orthogonal_singleton_iff_inner_left.mp hv)).trans (mul_zero γ₁))
      let hT_perp := hT.restrict_invariant hinv
      have hy₀_ne : y₀ ≠ 0 := fun hz ↦ one_ne_zero (hy₀.symm.trans (hz ▸ norm_zero))
      have hfin : Module.finrank ℝ ↥(ℝ ∙ y₀)ᗮ = 2 :=
        Nat.add_left_cancel
          ((congrArg (· + Module.finrank ℝ ↥(ℝ ∙ y₀)ᗮ) (finrank_span_singleton hy₀_ne)).symm.trans
            ((Submodule.finrank_add_finrank_orthogonal (ℝ ∙ y₀)).trans finrank_euclideanSpace_fin))
      hT_perp.eigenvalues hfin 0 = hT_perp.eigenvalues hfin 1 := by
  dsimp only
  obtain ⟨γ₁, hγ₁⟩ := heig
  let T : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := A⁻¹.toEuclideanLin
  have hT : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA.inv.isHermitian
  have hinv : ∀ v ∈ (ℝ ∙ y₀)ᗮ, T v ∈ (ℝ ∙ y₀)ᗮ := fun v hv ↦
    Submodule.mem_orthogonal_singleton_iff_inner_left.mpr <| by
      have hTy₀ : T y₀ = γ₁ • y₀ := by ext k; exact congrFun hγ₁ k
      rw [hT v y₀, hTy₀, real_inner_smul_right,
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp hv, mul_zero]
  let hT_perp := hT.restrict_invariant hinv
  have hy₀_ne : y₀ ≠ 0 := fun hz ↦ one_ne_zero (hy₀.symm.trans (hz ▸ norm_zero))
  have hfin : Module.finrank ℝ ↥(ℝ ∙ y₀)ᗮ = 2 :=
    Nat.add_left_cancel
      ((congrArg (· + Module.finrank ℝ ↥(ℝ ∙ y₀)ᗮ) (finrank_span_singleton hy₀_ne)).symm.trans
        ((Submodule.finrank_add_finrank_orthogonal (ℝ ∙ y₀)).trans finrank_euclideanSpace_fin))
  let b := hT_perp.eigenvectorBasis hfin
  let e₂ : EuclideanSpace ℝ (Fin 3) := (b 0 : EuclideanSpace ℝ (Fin 3))
  let e₃ : EuclideanSpace ℝ (Fin 3) := (b 1 : EuclideanSpace ℝ (Fin 3))
  have he₂ : ‖e₂‖ = 1 := b.orthonormal.1 0
  have he₃ : ‖e₃‖ = 1 := b.orthonormal.1 1
  have hy₂ : ⟪y₀, e₂⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b 0).2
  have hy₃ : ⟪y₀, e₃⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b 1).2
  have h₂₃ : ⟪e₂, e₃⟫_ℝ = 0 := b.orthonormal.inner_eq_zero (by decide)
  have hγ₂ : A⁻¹ *ᵥ e₂.ofLp = hT_perp.eigenvalues hfin 0 • e₂.ofLp := by
    have h := congrArg Subtype.val (hT_perp.apply_eigenvectorBasis hfin 0)
    ext k
    exact congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z.ofLp k) h
  have hγ₃ : A⁻¹ *ᵥ e₃.ofLp = hT_perp.eigenvalues hfin 1 • e₃.ofLp := by
    have h := congrArg Subtype.val (hT_perp.apply_eigenvectorBasis hfin 1)
    ext k
    exact congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z.ofLp k) h
  exact exists_inscribed_hasVertex_totalFacetArea_eq_fin_three_iff_of_eigenbasis
    hA hy₀ he₂ he₃ hy₂ hy₃ h₂₃ hγ₁ hγ₂ hγ₃

private noncomputable def orthonormalBasis_fin_three_of_vectors
    {v₀ v₁ v₂ : EuclideanSpace ℝ (Fin 3)}
    (hv₀ : ‖v₀‖ = 1) (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1)
    (h01 : ⟪v₀, v₁⟫_ℝ = 0) (h02 : ⟪v₀, v₂⟫_ℝ = 0) (h12 : ⟪v₁, v₂⟫_ℝ = 0) :
    OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
  let v : Fin 3 → EuclideanSpace ℝ (Fin 3) := ![v₀, v₁, v₂]
  have hon : Orthonormal ℝ v := orthonormal_iff_ite.mpr fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp only [v]
    · simp [hv₀]
    · simp [h01]
    · simp [h02]
    · simp [real_inner_comm, h01]
    · simp [hv₁]
    · simp [h12]
    · simp [real_inner_comm, h02]
    · simp [real_inner_comm, h12]
    · simp [hv₂]
  OrthonormalBasis.mk hon
    (hon.linearIndependent.span_eq_top_of_card_eq_finrank'
      (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])).ge

private lemma orthonormalBasis_fin_three_of_vectors_apply
    {v₀ v₁ v₂ : EuclideanSpace ℝ (Fin 3)}
    (hv₀ : ‖v₀‖ = 1) (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1)
    (h01 : ⟪v₀, v₁⟫_ℝ = 0) (h02 : ⟪v₀, v₂⟫_ℝ = 0) (h12 : ⟪v₁, v₂⟫_ℝ = 0) (i : Fin 3) :
    orthonormalBasis_fin_three_of_vectors hv₀ hv₁ hv₂ h01 h02 h12 i = ![v₀, v₁, v₂] i := by
  simp [orthonormalBasis_fin_three_of_vectors]

/-- A triaxial ellipsoid in `ℝ³` (meaning `A.PosDef` with three pairwise distinct eigenvalues)
admits no inscribed centred parallelepiped of maximal facet area through any principal-axis
endpoint `(CFC.sqrt A) y₀`. -/
theorem not_exists_inscribed_hasVertex_totalFacetArea_eq_of_triaxial
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.PosDef)
    (hinj : Function.Injective
      ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian).eigenvalues
        finrank_euclideanSpace_fin))
    {y₀ : EuclideanSpace ℝ (Fin 3)} (hy₀ : ‖y₀‖ = 1)
    (heig : ∃ μ : ℝ, A *ᵥ y₀.ofLp = μ • y₀.ofLp) :
    ¬ ∃ P : CentredParallelepiped 3,
      P.IsInscribed (ellipsoid A) ∧
      P.HasVertex ((CFC.sqrt A).toEuclideanLin y₀) ∧
      P.totalFacetArea = maxTotalFacetArea 3 A := by
  obtain ⟨μ, hμ⟩ := heig
  have hpos_eig : ∀ (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : M.PosDef)
      (v : EuclideanSpace ℝ (Fin 3)) (hv : ‖v‖ = 1) (c : ℝ),
      M *ᵥ v.ofLp = c • v.ofLp → c ≠ 0 := by
    intro M hM v hv c hc
    have hv0 : v.ofLp ≠ 0 := fun h ↦ by
      have hv_zero : v = 0 := by ext i; exact congrFun h i
      rw [hv_zero, norm_zero] at hv
      exact zero_ne_one hv
    have hdot_pos : 0 < star v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := hM.dotProduct_mulVec_pos hv0
    have hdot_eq : star v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) = c := by
      rw [hc, dotProduct_smul, smul_eq_mul]
      have hnorm : star v.ofLp ⬝ᵥ v.ofLp = 1 := by
        have hsq : ∑ i : Fin 3, v.ofLp i ^ 2 = 1 := by
          rw [← EuclideanSpace.real_norm_sq_eq v, hv, one_pow]
        simpa [dotProduct, sq] using hsq
      rw [hnorm, mul_one]
    exact (hdot_eq ▸ hdot_pos).ne'
  have hμ_ne : μ ≠ 0 := hpos_eig A hA y₀ hy₀ μ hμ
  have hAAinv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (IsUnit.mk0 A.det hA.det_pos.ne')
  have hAinv_A : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (IsUnit.mk0 A.det hA.det_pos.ne')
  have hμ_inv : A⁻¹ *ᵥ y₀.ofLp = μ⁻¹ • y₀.ofLp := by
    calc
      A⁻¹ *ᵥ y₀.ofLp = A⁻¹ *ᵥ (μ⁻¹ • (μ • y₀.ofLp)) := by
        rw [smul_smul, inv_mul_cancel₀ hμ_ne, one_smul]
      _ = μ⁻¹ • (A⁻¹ *ᵥ (A *ᵥ y₀.ofLp)) := by rw [← hμ, Matrix.mulVec_smul]
      _ = μ⁻¹ • y₀.ofLp := by rw [Matrix.mulVec_mulVec, hAAinv, Matrix.one_mulVec]
  intro hP
  have hperp_eq :=
    (exists_inscribed_hasVertex_totalFacetArea_eq_fin_three_iff hA hy₀ ⟨μ⁻¹, hμ_inv⟩).mp hP
  let T : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := A⁻¹.toEuclideanLin
  have hT : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA.inv.isHermitian
  have hinv : ∀ v ∈ (ℝ ∙ y₀)ᗮ, T v ∈ (ℝ ∙ y₀)ᗮ := fun v hv ↦
    Submodule.mem_orthogonal_singleton_iff_inner_left.mpr <| by
      have hTy₀ : T y₀ = μ⁻¹ • y₀ := by ext k; exact congrFun hμ_inv k
      rw [hT v y₀, hTy₀, real_inner_smul_right,
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp hv, mul_zero]
  let hT_perp := hT.restrict_invariant hinv
  have hy₀_ne : y₀ ≠ 0 := fun hz ↦ one_ne_zero (hy₀.symm.trans (hz ▸ norm_zero))
  have hfin : Module.finrank ℝ ↥(ℝ ∙ y₀)ᗮ = 2 :=
    Nat.add_left_cancel
      ((congrArg (· + Module.finrank ℝ ↥(ℝ ∙ y₀)ᗮ) (finrank_span_singleton hy₀_ne)).symm.trans
        ((Submodule.finrank_add_finrank_orthogonal (ℝ ∙ y₀)).trans finrank_euclideanSpace_fin))
  let γ : ℝ := hT_perp.eigenvalues hfin 0
  have hγ_eq : hT_perp.eigenvalues hfin 1 = γ := hperp_eq.symm
  let b := hT_perp.eigenvectorBasis hfin
  let e₂ : EuclideanSpace ℝ (Fin 3) := (b 0 : EuclideanSpace ℝ (Fin 3))
  let e₃ : EuclideanSpace ℝ (Fin 3) := (b 1 : EuclideanSpace ℝ (Fin 3))
  have he₂ : ‖e₂‖ = 1 := b.orthonormal.1 0
  have he₃ : ‖e₃‖ = 1 := b.orthonormal.1 1
  have hy₂ : ⟪y₀, e₂⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b 0).2
  have hy₃ : ⟪y₀, e₃⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b 1).2
  have h₂₃ : ⟪e₂, e₃⟫_ℝ = 0 := b.orthonormal.inner_eq_zero (by decide)
  have hAe₂_inv : A⁻¹ *ᵥ e₂.ofLp = γ • e₂.ofLp := by
    have h := congrArg Subtype.val (hT_perp.apply_eigenvectorBasis hfin 0)
    ext k
    exact congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z.ofLp k) h
  have hAe₃_inv : A⁻¹ *ᵥ e₃.ofLp = γ • e₃.ofLp := by
    have h := congrArg Subtype.val (hT_perp.apply_eigenvectorBasis hfin 1)
    rw [hγ_eq] at h
    ext k
    exact congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z.ofLp k) h
  have hγ_ne : γ ≠ 0 := hpos_eig A⁻¹ hA.inv e₂ he₂ γ hAe₂_inv
  have hAe₂ : A *ᵥ e₂.ofLp = γ⁻¹ • e₂.ofLp := by
    calc
      A *ᵥ e₂.ofLp = A *ᵥ (γ⁻¹ • (γ • e₂.ofLp)) := by
        rw [smul_smul, inv_mul_cancel₀ hγ_ne, one_smul]
      _ = γ⁻¹ • (A *ᵥ (A⁻¹ *ᵥ e₂.ofLp)) := by rw [← hAe₂_inv, Matrix.mulVec_smul]
      _ = γ⁻¹ • e₂.ofLp := by rw [Matrix.mulVec_mulVec, hAinv_A, Matrix.one_mulVec]
  have hAe₃ : A *ᵥ e₃.ofLp = γ⁻¹ • e₃.ofLp := by
    calc
      A *ᵥ e₃.ofLp = A *ᵥ (γ⁻¹ • (γ • e₃.ofLp)) := by
        rw [smul_smul, inv_mul_cancel₀ hγ_ne, one_smul]
      _ = γ⁻¹ • (A *ᵥ (A⁻¹ *ᵥ e₃.ofLp)) := by rw [← hAe₃_inv, Matrix.mulVec_smul]
      _ = γ⁻¹ • e₃.ofLp := by rw [Matrix.mulVec_mulVec, hAinv_A, Matrix.one_mulVec]
  let hA_symm := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian
  rcases le_total γ⁻¹ μ with hle | hle
  · let w := orthonormalBasis_fin_three_of_vectors hy₀ he₂ he₃ hy₂ hy₃ h₂₃
    let ev : Fin 3 → ℝ := ![μ, γ⁻¹, γ⁻¹]
    have hanti : Antitone ev := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [ev]
    have hw : ∀ i : Fin 3, A.toEuclideanLin (w i) = ev i • w i := fun i ↦ by
      dsimp only [w]
      rw [orthonormalBasis_fin_three_of_vectors_apply]
      fin_cases i <;> ext k
      · exact congrFun hμ k
      · exact congrFun hAe₂ k
      · exact congrFun hAe₃ k
    have hev_eq := hA_symm.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace_fin w hanti hw
    have h12 : hA_symm.eigenvalues finrank_euclideanSpace_fin 1 =
        hA_symm.eigenvalues finrank_euclideanSpace_fin 2 := by
      rw [hev_eq]
      rfl
    exact absurd (hinj h12) (by decide)
  · let w := orthonormalBasis_fin_three_of_vectors he₂ he₃ hy₀ h₂₃
      (real_inner_comm y₀ e₂ ▸ hy₂) (real_inner_comm y₀ e₃ ▸ hy₃)
    let ev : Fin 3 → ℝ := ![γ⁻¹, γ⁻¹, μ]
    have hanti : Antitone ev := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [ev]
    have hw : ∀ i : Fin 3, A.toEuclideanLin (w i) = ev i • w i := fun i ↦ by
      dsimp only [w]
      rw [orthonormalBasis_fin_three_of_vectors_apply]
      fin_cases i <;> ext k
      · exact congrFun hAe₂ k
      · exact congrFun hAe₃ k
      · exact congrFun hμ k
    have hev_eq := hA_symm.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace_fin w hanti hw
    have h01 : hA_symm.eigenvalues finrank_euclideanSpace_fin 0 =
        hA_symm.eigenvalues finrank_euclideanSpace_fin 1 := by
      rw [hev_eq]
      rfl
    exact absurd (hinj h01) (by decide)

private lemma cfcSqrt_diagonal_fin_three {d : Fin 3 → ℝ} (hd : ∀ i, 0 ≤ d i) :
    CFC.sqrt (Matrix.diagonal d) = Matrix.diagonal (fun i ↦ √(d i)) :=
  CFC.sqrt_unique
    (by rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; exact Real.mul_self_sqrt (hd i))
    (Matrix.nonneg_iff_posSemidef.2 (Matrix.PosSemidef.diagonal fun i ↦ Real.sqrt_nonneg (d i)))

private lemma injective_eigenvalues_diagonal_fin_three {d : Fin 3 → ℝ}
    (hd : Function.Injective d) (hHerm : (Matrix.diagonal d).IsHermitian) :
    Function.Injective
      ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hHerm).eigenvalues
        finrank_euclideanSpace_fin) := by
  have hanti_of : ∀ (σ : Equiv.Perm (Fin 3)),
      d (σ 1) ≤ d (σ 0) → d (σ 2) ≤ d (σ 1) → Antitone (d ∘ σ) := by
    intro σ h10 h21 i j hij
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · exact h10
    · exact h21.trans h10
    · exact absurd hij (by decide)
    · exact le_rfl
    · exact h21
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact le_rfl
  have hex : ∃ σ : Equiv.Perm (Fin 3), Antitone (d ∘ σ) := by
    rcases le_total (d 1) (d 0) with h10 | h01 <;>
      rcases le_total (d 2) (d 1) with h21 | h12 <;>
      rcases le_total (d 2) (d 0) with h20 | h02
    · exact ⟨Equiv.refl _, hanti_of (Equiv.refl _) h10 h21⟩
    · exact ⟨Equiv.refl _, hanti_of (Equiv.refl _) h10 h21⟩
    · exact ⟨Equiv.swap 1 2, hanti_of (Equiv.swap 1 2)
        (by rw [show Equiv.swap (1 : Fin 3) 2 1 = 2 from by decide,
          show Equiv.swap (1 : Fin 3) 2 0 = 0 from by decide]; exact h20)
        (by rw [show Equiv.swap (1 : Fin 3) 2 2 = 1 from by decide,
          show Equiv.swap (1 : Fin 3) 2 1 = 2 from by decide]; exact h12)⟩
    · have h10' : (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 1 = 0 := by
        decide
      have h00' : (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 0 = 2 := by
        decide
      have h20' : (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 2 = 1 := by
        decide
      exact ⟨Equiv.swap 1 2 * Equiv.swap 0 1, hanti_of (Equiv.swap 1 2 * Equiv.swap 0 1)
        (by rw [h10', h00']; exact h02)
        (by rw [h20', h10']; exact h10)⟩
    · exact ⟨Equiv.swap 0 1, hanti_of (Equiv.swap 0 1)
        (by rw [show Equiv.swap (0 : Fin 3) 1 1 = 0 from by decide,
          show Equiv.swap (0 : Fin 3) 1 0 = 1 from by decide]; exact h01)
        (by rw [show Equiv.swap (0 : Fin 3) 1 2 = 2 from by decide,
          show Equiv.swap (0 : Fin 3) 1 1 = 0 from by decide]; exact h20)⟩
    · have h11' : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 1 = 2 := by
        decide
      have h01' : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 0 = 1 := by
        decide
      have h21' : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 2 = 0 := by
        decide
      exact ⟨Equiv.swap 0 1 * Equiv.swap 1 2, hanti_of (Equiv.swap 0 1 * Equiv.swap 1 2)
        (by rw [h11', h01']; exact h21)
        (by rw [h21', h11']; exact h02)⟩
    · exact ⟨Equiv.refl _, hanti_of (Equiv.refl _)
        (by simp only [Equiv.refl_apply]; linarith)
        (by simp only [Equiv.refl_apply]; linarith)⟩
    · exact ⟨Equiv.swap 0 2, hanti_of (Equiv.swap 0 2)
        (by rw [show Equiv.swap (0 : Fin 3) 2 1 = 1 from by decide,
          show Equiv.swap (0 : Fin 3) 2 0 = 2 from by decide]; exact h12)
        (by rw [show Equiv.swap (0 : Fin 3) 2 2 = 0 from by decide,
          show Equiv.swap (0 : Fin 3) 2 1 = 1 from by decide]; exact h01)⟩
  obtain ⟨σ, hanti⟩ := hex
  let w : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).reindex σ.symm
  have hw : ∀ i : Fin 3, (Matrix.diagonal d).toEuclideanLin (w i) = (d ∘ σ) i • w i := fun i ↦ by
    rw [OrthonormalBasis.reindex_apply, Equiv.symm_symm, EuclideanSpace.basisFun_apply]
    ext k
    simp only [Matrix.toLpLin_apply, Matrix.mulVec_diagonal, PiLp.single_apply, Function.comp_apply]
    by_cases hk : k = σ i
    · subst hk; simp
    · simp [hk]
  let hA_symm := Matrix.isSymmetric_toEuclideanLin_iff.mpr hHerm
  rw [hA_symm.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace_fin w hanti hw]
  exact hd.comp σ.injective

/-- Specialization of the three-dimensional obstruction to diagonal triaxial ellipsoids
`A = Matrix.diagonal ![a, b, c]` (`0 < a, b, c`, pairwise distinct) at any signed coordinate
principal-axis endpoint `s • EuclideanSpace.single i (√(![a, b, c] i))` (`s ^ 2 = 1`). -/
theorem not_exists_inscribed_hasVertex_totalFacetArea_eq_of_diagonal_triaxial_pm
    {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (i : Fin 3) {s : ℝ} (hs : s ^ 2 = 1) :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![a, b, c]
    let x₀ : EuclideanSpace ℝ (Fin 3) := s • EuclideanSpace.single i (√(![a, b, c] i))
    ¬ ∃ P : CentredParallelepiped 3,
      P.IsInscribed (ellipsoid A) ∧
      P.HasVertex x₀ ∧
      P.totalFacetArea = maxTotalFacetArea 3 A := by
  intro A x₀
  have hd_pos : ∀ j : Fin 3, 0 < ![a, b, c] j := fun j ↦ by
    fin_cases j <;> assumption
  have hA : A.PosDef := Matrix.posDef_diagonal_iff.mpr hd_pos
  have hd_inj : Function.Injective (![a, b, c] : Fin 3 → ℝ) := fun j k hjk ↦ by
    fin_cases j <;> fin_cases k <;> simp_all
  have hinj : Function.Injective
      ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian).eigenvalues
        finrank_euclideanSpace_fin) :=
    injective_eigenvalues_diagonal_fin_three hd_inj hA.isHermitian
  let y₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i s
  have hy₀ : ‖y₀‖ = 1 := by
    have hsq : ‖y₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [y₀, PiLp.single_apply, hs]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [hsq, one_pow])
  have heig : ∃ μ : ℝ, A *ᵥ y₀.ofLp = μ • y₀.ofLp := by
    refine ⟨![a, b, c] i, ?_⟩
    ext k
    simp only [A, y₀, Matrix.mulVec_diagonal, PiLp.single_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hk : k = i
    · subst hk; simp
    · simp [hk]
  have hx₀_eq : (CFC.sqrt A).toEuclideanLin y₀ = x₀ := by
    have hsqrt : CFC.sqrt A = Matrix.diagonal (fun j ↦ √(![a, b, c] j)) :=
      cfcSqrt_diagonal_fin_three fun j ↦ (hd_pos j).le
    ext k
    simp only [hsqrt, Matrix.toLpLin_apply, Matrix.mulVec_diagonal, y₀, x₀, WithLp.ofLp_smul,
      PiLp.single_apply]
    by_cases hk : k = i
    · subst hk; simp [mul_comm]
    · simp [hk]
  rw [← hx₀_eq]
  exact not_exists_inscribed_hasVertex_totalFacetArea_eq_of_triaxial hA hinj hy₀ heig

/-- Specialization of the three-dimensional obstruction to diagonal triaxial ellipsoids
`A = Matrix.diagonal ![a, b, c]` (`0 < a, b, c`, pairwise distinct) at the positive principal-axis
endpoint `EuclideanSpace.single i (√(![a, b, c] i))`. -/
theorem not_exists_inscribed_hasVertex_totalFacetArea_eq_of_diagonal_triaxial
    {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (i : Fin 3) :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![a, b, c]
    let x₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i (√(![a, b, c] i))
    ¬ ∃ P : CentredParallelepiped 3,
      P.IsInscribed (ellipsoid A) ∧
      P.HasVertex x₀ ∧
      P.totalFacetArea = maxTotalFacetArea 3 A := by
  simpa using not_exists_inscribed_hasVertex_totalFacetArea_eq_of_diagonal_triaxial_pm
    ha hb hc hab hac hbc i (s := 1) (one_pow 2)

end ThreeDimObstruction

/-! ### 2. Unconditional Non-Degenerate Triaxial & Non-Eigenvector Witnesses -/

section NonVacuityWitnesses

/-- Unconditional non-degenerate triaxial witness (`n = 3`): `A = Matrix.diagonal ![1, 2, 5]`
is positive definite with pairwise distinct eigenvalues, `x₀ = e₀` is a principal-axis endpoint on
`ellipsoid A`, there is NO inscribed centred parallelepiped through `x₀` attaining
`maxTotalFacetArea 3 A`, whereas there DOES exist one attaining `maxTotalEdgeLength A`. -/
theorem standing_hypotheses_nonvacuous_triaxial :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 2, 5]
    let x₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    ∃ hA : A.PosDef,
      Function.Injective
        ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian).eigenvalues
          finrank_euclideanSpace_fin) ∧
      x₀ ∈ ellipsoid A ∧
      (¬ ∃ P : CentredParallelepiped 3,
        P.IsInscribed (ellipsoid A) ∧
        P.HasVertex x₀ ∧
        P.totalFacetArea = maxTotalFacetArea 3 A) ∧
      (∃ P : CentredParallelepiped 3,
        P.IsInscribed (ellipsoid A) ∧
        P.HasVertex x₀ ∧
        P.totalEdgeLength = maxTotalEdgeLength A) := by
  intro A x₀
  have hA : A.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hd_inj : Function.Injective (![1, 2, 5] : Fin 3 → ℝ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl | (norm_num at hij)
  have hinj : Function.Injective
      ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian).eigenvalues
        finrank_euclideanSpace_fin) :=
    injective_eigenvalues_diagonal_fin_three hd_inj hA.isHermitian
  have hAinv : A⁻¹ = Matrix.diagonal ![1, (1 / 2 : ℝ), 1 / 5] := by
    refine Matrix.inv_eq_left_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hx₀ : x₀ ∈ ellipsoid A := by
    rw [mem_ellipsoid_iff, EuclideanSpace.inner_single_left]
    simp [x₀, hAinv, Matrix.toLpLin_apply]
  have hx₀_eq : EuclideanSpace.single (0 : Fin 3) (√(![(1 : ℝ), 2, 5] 0)) = x₀ := by
    simp [x₀]
  have hnoS :
      ¬ ∃ P : CentredParallelepiped 3,
        P.IsInscribed (ellipsoid A) ∧
        P.HasVertex x₀ ∧
        P.totalFacetArea = maxTotalFacetArea 3 A := by
    rw [← hx₀_eq]
    exact not_exists_inscribed_hasVertex_totalFacetArea_eq_of_diagonal_triaxial
      zero_lt_one (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 0
  obtain ⟨P, hP, hvx, hL⟩ := exists_inscribed_hasVertex_totalEdgeLength_eq (by omega) hA hx₀
  refine ⟨hA, hinj, hx₀, ?_, ⟨P, hP, hvx, hL⟩⟩
  exact hnoS

/-- Unconditional non-degenerate non-eigenvector witness for Theorem `\label{thm:L-prescribed}`
(`n = 3`): for `A = Matrix.diagonal ![1, 2, 3]` and `x₀ = ![1 / √3, √(2 / 3), 1]`, the spherical
preimage `y₀ = (CFC.sqrt A)⁻¹ x₀ = ![1 / √3, 1 / √3, 1 / √3]` is NOT an eigenvector of `A`, yet
there exists an inscribed centred parallelepiped through `x₀` attaining `maxTotalEdgeLength A`. -/
theorem standing_hypotheses_nonvacuous_prescribed_L_non_eigenvector :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 2, 3]
    let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / √(3 : ℝ), √(2 / 3 : ℝ), 1]
    let y₀ := (CFC.sqrt A)⁻¹.toEuclideanLin x₀
    A.PosDef ∧
      x₀ ∈ ellipsoid A ∧
      (¬ ∃ μ : ℝ, A *ᵥ y₀.ofLp = μ • y₀.ofLp) ∧
      ∃ P : CentredParallelepiped 3,
        P.IsInscribed (ellipsoid A) ∧
        P.HasVertex x₀ ∧
        P.totalEdgeLength = maxTotalEdgeLength A := by
  intro A x₀ y₀
  have hA : A.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hAinv : A⁻¹ = Matrix.diagonal ![1, (1 / 2 : ℝ), 1 / 3] := by
    refine Matrix.inv_eq_left_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hx₀ : x₀ ∈ ellipsoid A := by
    rw [mem_ellipsoid_iff, PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, hAinv,
      Matrix.mulVec_diagonal, x₀, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    have h13 : (1 / √(3 : ℝ)) * (1 / √(3 : ℝ)) = 1 / 3 := by
      rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
    have h23 : √(2 / 3 : ℝ) * √(2 / 3 : ℝ) = 2 / 3 := Real.mul_self_sqrt (by norm_num)
    have h13' : 1 * (1 / √(3 : ℝ)) * (1 / √(3 : ℝ)) = 1 / 3 := by rw [one_mul, h13]
    have h23' : (1 / 2 : ℝ) * √(2 / 3 : ℝ) * √(2 / 3 : ℝ) = 1 / 3 := by
      rw [mul_assoc, h23]; norm_num
    rw [h13', h23']
    norm_num
  have hsqrt : CFC.sqrt A = Matrix.diagonal ![1, √(2 : ℝ), √(3 : ℝ)] := by
    rw [show A = Matrix.diagonal ![1, (2 : ℝ), 3] from rfl,
      cfcSqrt_diagonal_fin_three (fun i ↦ by fin_cases i <;> norm_num)]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hsqrt_inv : (CFC.sqrt A)⁻¹ = Matrix.diagonal ![1, (√(2 : ℝ))⁻¹, (√(3 : ℝ))⁻¹] := by
    rw [hsqrt]
    refine Matrix.inv_eq_left_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hy₀ : y₀ = WithLp.toLp 2 ![1 / √(3 : ℝ), 1 / √(3 : ℝ), 1 / √(3 : ℝ)] := by
    ext i
    have h23 : √(2 / 3 : ℝ) = √(2 : ℝ) / √(3 : ℝ) := Real.sqrt_div (by norm_num) 3
    have h2_ne : √(2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    fin_cases i
    · simp [y₀, x₀, hsqrt_inv, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
    · simp only [y₀, x₀, hsqrt_inv, Matrix.toLpLin_apply, Matrix.mulVec_diagonal, Fin.mk_one,
        Matrix.cons_val_one, Matrix.cons_val_zero, one_div, h23]
      rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ h2_ne, one_mul]
    · simp [y₀, x₀, hsqrt_inv, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  have hno_eig : ¬ ∃ μ : ℝ, A *ᵥ y₀.ofLp = μ • y₀.ofLp := by
    rintro ⟨μ, hμ⟩
    have h0 := congrFun hμ 0
    have h1 := congrFun hμ 1
    simp only [A, hy₀, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have hsqrt_pos : 0 < (1 / √(3 : ℝ)) := div_pos one_pos (Real.sqrt_pos.mpr (by norm_num))
    have hμ1 : 1 = μ := mul_right_cancel₀ hsqrt_pos.ne' (by linarith)
    have hμ2 : 2 = μ := mul_right_cancel₀ hsqrt_pos.ne' (by linarith)
    linarith
  obtain ⟨P, hP, hvx, hL⟩ := exists_inscribed_hasVertex_totalEdgeLength_eq (by omega) hA hx₀
  exact ⟨hA, hx₀, hno_eig, P, hP, hvx, hL⟩

end NonVacuityWitnesses

end Papers.arxiv_2510_16488
