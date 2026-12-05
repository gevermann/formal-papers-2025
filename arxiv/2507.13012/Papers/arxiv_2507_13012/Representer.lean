module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhuolin Du, Yisheng Song, "A Nonparallel
   Support Tensor Machine for Binary Classification based Large Margin Distribution and
   Iterative Optimization", arXiv:2507.13012 (v1), https://arxiv.org/abs/2507.13012. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_13012.Model

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Representer Theorem and Reduced Coefficient-Space Quadratic Program

This module formalizes the orthogonal projection decomposition, Theorem 3.1 (`\label{th4.1}`,
Representer Theorem), Equation (3.22), and the matrix identities and reduced coefficient-space
quadratic program (Equations (3.23)–(3.27)) of Zhuolin Du and Yisheng Song, *A Nonparallel
Support Tensor Machine for Binary Classification based Large Margin Distribution and Iterative
Optimization* (`arXiv:2507.13012v1`).

## Main declarations

* `Papers.arxiv_2507_13012.exists_sampleMatrix_add_orth`,
  `Papers.arxiv_2507_13012.dotProduct_orth_same_eq_zero`,
  `Papers.arxiv_2507_13012.dotProduct_orth_opp_eq_zero`,
  `Papers.arxiv_2507_13012.transpose_oppMat_mulVec_of_orth`: orthogonal projection of a weight
  vector onto the column space of the combined sample matrix `V^{(j)}`.
* `Papers.arxiv_2507_13012.dotProduct_sampleMatrix_mulVec`,
  `Papers.arxiv_2507_13012.dotProduct_add_orth_eq`,
  `Papers.arxiv_2507_13012.vecSubObj_add_orth_eq`,
  `Papers.arxiv_2507_13012.isVecSubFeasible_add_orth_iff`: Equation (3.22) quadratic splitting
  and invariance of all non-regularization objective terms and feasibility constraints under
  orthogonal perturbations.
* `Papers.arxiv_2507_13012.representer_vecSubOpt`,
  `Papers.arxiv_2507_13012.representer_modeSubOpt`,
  `Papers.arxiv_2507_13012.representer_modeSubOpt_trueVar`,
  `Papers.arxiv_2507_13012.representer_modeSubOpt_paperDiag`: Theorem 3.1 in
  vectorized and mode-`j` CP forms, for a general variance weighting matrix `S` and specialized to
  both `centeringMat` and `diagVarMat`.
* `Papers.arxiv_2507_13012.sum_sq_dotProduct_same_sampleMatrix_mulVec`,
  `Papers.arxiv_2507_13012.sum_mul_dotProduct_opp_sampleMatrix_mulVec`,
  `Papers.arxiv_2507_13012.quadForm_opp_sampleMatrix_mulVec`,
  `Papers.arxiv_2507_13012.sum_sq_dotProduct_opp_sampleMatrix_mulVec`: matrix identities
  (Equations (3.23)–(3.25)).
* `Papers.arxiv_2507_13012.coeffSubObj`,
  `Papers.arxiv_2507_13012.IsCoeffSubFeasible`,
  `Papers.arxiv_2507_13012.IsCoeffSubOpt`,
  `Papers.arxiv_2507_13012.coeffSubObj_eq_expanded`,
  `Papers.arxiv_2507_13012.vecSubObj_sampleMatrix_mulVec`,
  `Papers.arxiv_2507_13012.isVecSubFeasible_sampleMatrix_mulVec_iff`,
  `Papers.arxiv_2507_13012.isCoeffSubOpt_iff_isVecSubOpt`: reduced coefficient-space quadratic
  program (Equations (3.26)–(3.27)) and exact optimality equivalence with the vectorized primal
  subproblem.

## Source correspondence

Compiled source `STM1.tex` (`arXiv:2507.13012v1`):
* Theorem 3.1 (`\label{th4.1}`, L575–607) and Equation (3.22) (L589–599):
  `exists_sampleMatrix_add_orth`, `dotProduct_add_orth_eq`, `vecSubObj_add_orth_eq`,
  `isVecSubFeasible_add_orth_iff`, `representer_vecSubOpt`, `representer_modeSubOpt`.
* Equations (3.23)–(3.25) (L636–664):
  `sum_sq_dotProduct_same_sampleMatrix_mulVec`, `sum_mul_dotProduct_opp_sampleMatrix_mulVec`,
  `quadForm_opp_sampleMatrix_mulVec`, `sum_sq_dotProduct_opp_sampleMatrix_mulVec`.
* Equations (3.26)–(3.27) (L666–683):
  `coeffSubObj`, `IsCoeffSubFeasible`, `IsCoeffSubOpt`, `coeffSubObj_eq_expanded`,
  `vecSubObj_sampleMatrix_mulVec`, `isVecSubFeasible_sampleMatrix_mulVec_iff`,
  `isCoeffSubOpt_iff_isVecSubOpt`.

## Formalization Notes

None in this module (Theorem 3.1 and Equations (3.22)–(3.27) hold for any variance matrix `S`
whenever `0 < c_reg`, covering both the exact centering matrix `centeringMat` and the paper's
diagonal proxy `diagVarMat`).
-/

public section

namespace Papers.arxiv_2507_13012

open scoped Matrix

/-! ### 1. Orthogonal Projection Decomposition and Equation (3.22) -/

section OrthogonalDecomposition

variable {ι : Type*} [Fintype ι] {m_same m_opp : ℕ}

/-- Orthogonal projection decomposition: any vector `w : ι → ℝ` decomposes as
`w = V^{(j)} β + η` with `(V^{(j)})ᵀ η = 0`. -/
theorem exists_sampleMatrix_add_orth
    (X_vec : Fin m_same → ι → ℝ) (Y_vec : Fin m_opp → ι → ℝ) (w : ι → ℝ) :
    ∃ (β : Fin m_same ⊕ Fin m_opp → ℝ) (η : ι → ℝ),
      w = sampleMatrix X_vec Y_vec *ᵥ β + η ∧
        (sampleMatrix X_vec Y_vec)ᵀ *ᵥ η = 0 := by
  set V := sampleMatrix X_vec Y_vec
  let K : Submodule ℝ (EuclideanSpace ℝ ι) := LinearMap.range V.toEuclideanLin
  obtain ⟨y, hyK, z, hzK, hw⟩ := K.exists_add_mem_mem_orthogonal (WithLp.toLp 2 w)
  obtain ⟨u, hu⟩ := hyK
  refine ⟨WithLp.ofLp u, WithLp.ofLp z, ?_, ?_⟩
  · funext i
    have hi := congrFun (congrArg WithLp.ofLp hw) i
    simpa [← hu, Matrix.toLpLin_apply] using hi
  · funext s
    have hmem : V.toEuclideanLin (WithLp.toLp 2 (Pi.single s (1 : ℝ))) ∈ K :=
      ⟨WithLp.toLp 2 (Pi.single s (1 : ℝ)), rfl⟩
    have horth := (Submodule.mem_orthogonal' K z).mp hzK _ hmem
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at horth
    have hcol : WithLp.ofLp (V.toEuclideanLin (WithLp.toLp 2 (Pi.single s (1 : ℝ)))) =
        fun i ↦ V i s := by
      funext i
      simp [Matrix.toLpLin_apply]
    rw [hcol] at horth
    simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm] using horth

/-- Orthogonality `(V^{(j)})ᵀ η = 0` implies `η ⬝ᵥ X_vec p = 0` for every same-class sample
`p`. -/
theorem dotProduct_orth_same_eq_zero
    {X_vec : Fin m_same → ι → ℝ} {Y_vec : Fin m_opp → ι → ℝ} {η : ι → ℝ}
    (hη : (sampleMatrix X_vec Y_vec)ᵀ *ᵥ η = 0) (p : Fin m_same) :
    η ⬝ᵥ X_vec p = 0 := by
  have h := congrFun hη (Sum.inl p)
  rw [dotProduct_comm]
  simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, sampleMatrix_apply_inl] using h

/-- Orthogonality `(V^{(j)})ᵀ η = 0` implies `η ⬝ᵥ Y_vec q = 0` for every opposite-class sample
`q`. -/
theorem dotProduct_orth_opp_eq_zero
    {X_vec : Fin m_same → ι → ℝ} {Y_vec : Fin m_opp → ι → ℝ} {η : ι → ℝ}
    (hη : (sampleMatrix X_vec Y_vec)ᵀ *ᵥ η = 0) (q : Fin m_opp) :
    η ⬝ᵥ Y_vec q = 0 := by
  have h := congrFun hη (Sum.inr q)
  rw [dotProduct_comm]
  simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, sampleMatrix_apply_inr] using h

/-- Orthogonality `(V^{(j)})ᵀ η = 0` implies `(oppMat Y_vec)ᵀ *ᵥ η = 0`. -/
theorem transpose_oppMat_mulVec_of_orth
    {X_vec : Fin m_same → ι → ℝ} {Y_vec : Fin m_opp → ι → ℝ} {η : ι → ℝ}
    (hη : (sampleMatrix X_vec Y_vec)ᵀ *ᵥ η = 0) :
    (oppMat Y_vec)ᵀ *ᵥ η = 0 := by
  funext q
  rw [transpose_oppMat_mulVec, dotProduct_orth_opp_eq_zero hη q, Pi.zero_apply]

/-- Gram-matrix identity `(V^{(j)} β)ᵀ (V^{(j)} β) = βᵀ K β` for `K = (V^{(j)})ᵀ V^{(j)}`. -/
theorem dotProduct_sampleMatrix_mulVec
    (X_vec : Fin m_same → ι → ℝ) (Y_vec : Fin m_opp → ι → ℝ)
    (β : Fin m_same ⊕ Fin m_opp → ℝ) :
    (sampleMatrix X_vec Y_vec *ᵥ β) ⬝ᵥ (sampleMatrix X_vec Y_vec *ᵥ β) =
      β ⬝ᵥ (gramSampleMat X_vec Y_vec *ᵥ β) := by
  symm
  rw [gramSampleMat_def, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- Quadratic orthogonal splitting: if `w = V^{(j)} β + η` with `(V^{(j)})ᵀ η = 0`, then the
cross terms vanish and `wᵀ w = βᵀ K β + ηᵀ η`, where `K = (V^{(j)})ᵀ V^{(j)}`. -/
theorem dotProduct_add_orth_eq
    {X_vec : Fin m_same → ι → ℝ} {Y_vec : Fin m_opp → ι → ℝ}
    {w η : ι → ℝ} {β : Fin m_same ⊕ Fin m_opp → ℝ}
    (hw : w = sampleMatrix X_vec Y_vec *ᵥ β + η)
    (hη : (sampleMatrix X_vec Y_vec)ᵀ *ᵥ η = 0) :
    w ⬝ᵥ w = β ⬝ᵥ (gramSampleMat X_vec Y_vec *ᵥ β) + η ⬝ᵥ η := by
  set V := sampleMatrix X_vec Y_vec
  have hcross : (V *ᵥ β) ⬝ᵥ η = 0 := by
    rw [← Matrix.vecMul_transpose V β, ← Matrix.dotProduct_mulVec, hη, dotProduct_zero]
  have hcross' : η ⬝ᵥ (V *ᵥ β) = 0 := by
    rw [dotProduct_comm, hcross]
  rw [hw, add_dotProduct, dotProduct_add, dotProduct_add,
    dotProduct_sampleMatrix_mulVec X_vec Y_vec β, hcross, hcross']
  ring

/-- Splitting of the vectorized subproblem objective under `w = V^{(j)} β + η` with
`(V^{(j)})ᵀ η = 0`: every term except the quadratic regularization is independent of `η`, while
the regularization contributes `+(c_reg / 2) * (η ⬝ᵥ η)`. -/
theorem vecSubObj_add_orth_eq
    {X_vec : Fin m_same → ι → ℝ} {Y_vec : Fin m_opp → ι → ℝ}
    {y_opp : Fin m_opp → ℝ} {S : Matrix (Fin m_opp) (Fin m_opp) ℝ}
    {c_reg c_slack lam_var lam_mean : ℝ}
    {η : ι → ℝ} (hη : (sampleMatrix X_vec Y_vec)ᵀ *ᵥ η = 0)
    (β : Fin m_same ⊕ Fin m_opp → ℝ) (ξ : Fin m_opp → ℝ) :
    vecSubObj X_vec Y_vec y_opp S c_reg c_slack lam_var lam_mean
        (sampleMatrix X_vec Y_vec *ᵥ β + η) ξ =
      vecSubObj X_vec Y_vec y_opp S c_reg c_slack lam_var lam_mean
        (sampleMatrix X_vec Y_vec *ᵥ β) ξ + (c_reg / 2) * (η ⬝ᵥ η) := by
  have hopp : (oppMat Y_vec)ᵀ *ᵥ (sampleMatrix X_vec Y_vec *ᵥ β + η) =
      (oppMat Y_vec)ᵀ *ᵥ (sampleMatrix X_vec Y_vec *ᵥ β) := by
    rw [Matrix.mulVec_add, transpose_oppMat_mulVec_of_orth hη, add_zero]
  rw [vecSubObj_def, vecSubObj_def, dotProduct_add_orth_eq rfl hη,
    dotProduct_sampleMatrix_mulVec X_vec Y_vec β, hopp]
  simp only [add_dotProduct, dotProduct_orth_same_eq_zero hη, dotProduct_orth_opp_eq_zero hη,
    add_zero]
  ring

/-- Adding an orthogonal component `η` with `(V^{(j)})ᵀ η = 0` leaves vectorized subproblem
feasibility unchanged. -/
theorem isVecSubFeasible_add_orth_iff
    {X_vec : Fin m_same → ι → ℝ} {Y_vec : Fin m_opp → ι → ℝ}
    {η : ι → ℝ} (hη : (sampleMatrix X_vec Y_vec)ᵀ *ᵥ η = 0)
    (β : Fin m_same ⊕ Fin m_opp → ℝ) (ξ : Fin m_opp → ℝ) :
    IsVecSubFeasible Y_vec (sampleMatrix X_vec Y_vec *ᵥ β + η) ξ ↔
      IsVecSubFeasible Y_vec (sampleMatrix X_vec Y_vec *ᵥ β) ξ := by
  simp only [isVecSubFeasible_iff, add_dotProduct, dotProduct_orth_opp_eq_zero hη, add_zero]

/-! ### 2. Representer Theorem -/

/-- Representer theorem (vectorized form): for `0 < c_reg`, any optimal weight vector `w` of the
vectorized mode-`j` subproblem lies in the column space of the combined sample matrix `V^{(j)}`,
i.e., `w = V^{(j)} β` for some `β : Fin m_same ⊕ Fin m_opp → ℝ`. -/
theorem representer_vecSubOpt
    {X_vec : Fin m_same → ι → ℝ} {Y_vec : Fin m_opp → ι → ℝ}
    {y_opp : Fin m_opp → ℝ} {S : Matrix (Fin m_opp) (Fin m_opp) ℝ}
    {c_reg c_slack lam_var lam_mean : ℝ} (hc : 0 < c_reg)
    {w : ι → ℝ} {ξ : Fin m_opp → ℝ}
    (hopt : IsVecSubOpt X_vec Y_vec y_opp S c_reg c_slack lam_var lam_mean w ξ) :
    ∃ β : Fin m_same ⊕ Fin m_opp → ℝ, w = sampleMatrix X_vec Y_vec *ᵥ β := by
  obtain ⟨β, η, hw, hη⟩ := exists_sampleMatrix_add_orth X_vec Y_vec w
  rw [isVecSubOpt_def] at hopt
  rcases hopt with ⟨hfeas, hmin⟩
  have hfeas_proj : IsVecSubFeasible Y_vec (sampleMatrix X_vec Y_vec *ᵥ β) ξ := by
    rw [hw] at hfeas
    exact (isVecSubFeasible_add_orth_iff hη β ξ).mp hfeas
  have hle := hmin (sampleMatrix X_vec Y_vec *ᵥ β) ξ hfeas_proj
  rw [hw, vecSubObj_add_orth_eq hη β ξ] at hle
  have hη_eq : η = 0 := by
    by_contra hne
    have hpos : 0 < η ⬝ᵥ η := by
      simpa [star_trivial] using Matrix.dotProduct_self_star_pos_iff.mpr hne
    have hreg : 0 < (c_reg / 2) * (η ⬝ᵥ η) := mul_pos (half_pos hc) hpos
    linarith
  exact ⟨β, by rw [hw, hη_eq, add_zero]⟩

end OrthogonalDecomposition

/-- Representer theorem (tensor mode-`j` CP form): given `A = (U^{(-j)})ᵀ U^{(-j)} ≻ 0` and
`0 < c_reg`, any optimal mode-`j` factor `Uj` of the CP subproblem satisfies
`vec(Ũ^{(j)}) = V^{(j)} β` for some coefficient vector `β : Fin m_same ⊕ Fin m_opp → ℝ`. -/
theorem representer_modeSubOpt {M R m_same m_opp : ℕ} {I : Fin M → ℕ}
    {X_same : Fin m_same → Tensor I} {X_opp : Fin m_opp → Tensor I}
    {y_opp : Fin m_opp → ℝ} {S : Matrix (Fin m_opp) (Fin m_opp) ℝ}
    {c_reg c_slack lam_var lam_mean : ℝ}
    {U : (k : Fin M) → Matrix (Fin (I k)) (Fin R) ℝ} {j : Fin M}
    {Uj : Matrix (Fin (I j)) (Fin R) ℝ} {ξ : Fin m_opp → ℝ}
    (hA : (gramOther (otherModesKhatriRao U j)).PosDef) (hc : 0 < c_reg)
    (hopt : IsModeSubOpt X_same X_opp y_opp S c_reg c_slack lam_var lam_mean U j Uj ξ) :
    ∃ β : Fin m_same ⊕ Fin m_opp → ℝ,
      (tildeFactor (otherModesKhatriRao U j) Uj).vec =
        sampleMatrix (fun p ↦ tildeSampleVec U j (X_same p))
          (fun q ↦ tildeSampleVec U j (X_opp q)) *ᵥ β :=
  representer_vecSubOpt hc
    ((isModeSubOpt_iff_isVecSubOpt X_same X_opp y_opp S c_reg c_slack lam_var lam_mean
      hA Uj ξ).mp hopt)

/-- Representer theorem specialized to the exact empirical margin variance matrix
`S = centeringMat m_opp`. -/
theorem representer_modeSubOpt_trueVar {M R m_same m_opp : ℕ} {I : Fin M → ℕ}
    {X_same : Fin m_same → Tensor I} {X_opp : Fin m_opp → Tensor I}
    {y_opp : Fin m_opp → ℝ} {c_reg c_slack lam_var lam_mean : ℝ}
    {U : (k : Fin M) → Matrix (Fin (I k)) (Fin R) ℝ} {j : Fin M}
    {Uj : Matrix (Fin (I j)) (Fin R) ℝ} {ξ : Fin m_opp → ℝ}
    (hA : (gramOther (otherModesKhatriRao U j)).PosDef) (hc : 0 < c_reg)
    (hopt : IsModeSubOpt X_same X_opp y_opp (centeringMat m_opp)
      c_reg c_slack lam_var lam_mean U j Uj ξ) :
    ∃ β : Fin m_same ⊕ Fin m_opp → ℝ,
      (tildeFactor (otherModesKhatriRao U j) Uj).vec =
        sampleMatrix (fun p ↦ tildeSampleVec U j (X_same p))
          (fun q ↦ tildeSampleVec U j (X_opp q)) *ᵥ β :=
  representer_modeSubOpt hA hc hopt

/-- Representer theorem specialized to the diagonal variance matrix `S = diagVarMat m_opp`. -/
theorem representer_modeSubOpt_paperDiag {M R m_same m_opp : ℕ} {I : Fin M → ℕ}
    {X_same : Fin m_same → Tensor I} {X_opp : Fin m_opp → Tensor I}
    {y_opp : Fin m_opp → ℝ} {c_reg c_slack lam_var lam_mean : ℝ}
    {U : (k : Fin M) → Matrix (Fin (I k)) (Fin R) ℝ} {j : Fin M}
    {Uj : Matrix (Fin (I j)) (Fin R) ℝ} {ξ : Fin m_opp → ℝ}
    (hA : (gramOther (otherModesKhatriRao U j)).PosDef) (hc : 0 < c_reg)
    (hopt : IsModeSubOpt X_same X_opp y_opp (diagVarMat m_opp)
      c_reg c_slack lam_var lam_mean U j Uj ξ) :
    ∃ β : Fin m_same ⊕ Fin m_opp → ℝ,
      (tildeFactor (otherModesKhatriRao U j) Uj).vec =
        sampleMatrix (fun p ↦ tildeSampleVec U j (X_same p))
          (fun q ↦ tildeSampleVec U j (X_opp q)) *ᵥ β :=
  representer_modeSubOpt hA hc hopt

/-! ### 3. Matrix Identities and Reduced Coefficient-Space Quadratic Program -/

section ReducedCoefficientQP

variable {ι : Type*} [Fintype ι] {m_same m_opp : ℕ}

/-- Entrywise action of `sameKernelMat X_vec Y_vec` on `β` equals the inner products of
`V^{(j)} β` against the same-class samples `X_vec`. -/
theorem sameKernelMat_mulVec_apply (X_vec : Fin m_same → ι → ℝ) (Y_vec : Fin m_opp → ι → ℝ)
    (β : Fin m_same ⊕ Fin m_opp → ℝ) (p : Fin m_same) :
    (sameKernelMat X_vec Y_vec *ᵥ β) p = (sampleMatrix X_vec Y_vec *ᵥ β) ⬝ᵥ X_vec p := by
  rw [sameKernelMat_def, ← Matrix.mulVec_mulVec, transpose_sameMat_mulVec]

/-- Entrywise action of `oppKernelMat X_vec Y_vec` on `β` equals the inner products of
`V^{(j)} β` against the opposite-class samples `Y_vec`. -/
theorem oppKernelMat_mulVec_apply (X_vec : Fin m_same → ι → ℝ) (Y_vec : Fin m_opp → ι → ℝ)
    (β : Fin m_same ⊕ Fin m_opp → ℝ) (q : Fin m_opp) :
    (oppKernelMat X_vec Y_vec *ᵥ β) q = (sampleMatrix X_vec Y_vec *ᵥ β) ⬝ᵥ Y_vec q := by
  rw [oppKernelMat_def, ← Matrix.mulVec_mulVec, transpose_oppMat_mulVec]

/-- For `w = V^{(j)} β`, the same-class quadratic sum equals `βᵀ K₁ᵀ K₁ β`, where
`K₁ = sameKernelMat X_vec Y_vec = X̃ᵀ V^{(j)}`. -/
theorem sum_sq_dotProduct_same_sampleMatrix_mulVec
    (X_vec : Fin m_same → ι → ℝ) (Y_vec : Fin m_opp → ι → ℝ)
    (β : Fin m_same ⊕ Fin m_opp → ℝ) :
    ∑ p : Fin m_same, ((sampleMatrix X_vec Y_vec *ᵥ β) ⬝ᵥ X_vec p) ^ 2 =
      β ⬝ᵥ (((sameKernelMat X_vec Y_vec)ᵀ * sameKernelMat X_vec Y_vec) *ᵥ β) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp only [dotProduct, sameKernelMat_mulVec_apply, sq]

/-- For `w = V^{(j)} β`, the opposite-class weighted inner-product sum equals `y_oppᵀ M₁ β`, where
`M₁ = oppKernelMat X_vec Y_vec = Ỹᵀ V^{(j)}`. -/
theorem sum_mul_dotProduct_opp_sampleMatrix_mulVec
    (X_vec : Fin m_same → ι → ℝ) (Y_vec : Fin m_opp → ι → ℝ)
    (y_opp : Fin m_opp → ℝ) (β : Fin m_same ⊕ Fin m_opp → ℝ) :
    ∑ q : Fin m_opp, y_opp q * ((sampleMatrix X_vec Y_vec *ᵥ β) ⬝ᵥ Y_vec q) =
      y_opp ⬝ᵥ (oppKernelMat X_vec Y_vec *ᵥ β) := by
  simp only [dotProduct, oppKernelMat_mulVec_apply]

/-- For any variance weighting matrix `S` and `w = V^{(j)} β`, the opposite-class quadratic form
`(Ỹᵀ w)ᵀ S (Ỹᵀ w)` equals `βᵀ (M₁ᵀ S M₁) β`, where `M₁ = oppKernelMat X_vec Y_vec = Ỹᵀ V^{(j)}`. -/
theorem quadForm_opp_sampleMatrix_mulVec
    (X_vec : Fin m_same → ι → ℝ) (Y_vec : Fin m_opp → ι → ℝ)
    (S : Matrix (Fin m_opp) (Fin m_opp) ℝ) (β : Fin m_same ⊕ Fin m_opp → ℝ) :
    ((oppMat Y_vec)ᵀ *ᵥ (sampleMatrix X_vec Y_vec *ᵥ β)) ⬝ᵥ
        (S *ᵥ ((oppMat Y_vec)ᵀ *ᵥ (sampleMatrix X_vec Y_vec *ᵥ β))) =
      β ⬝ᵥ (((oppKernelMat X_vec Y_vec)ᵀ * S * oppKernelMat X_vec Y_vec) *ᵥ β) := by
  symm
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, oppKernelMat_def, ← Matrix.mulVec_mulVec]

/-- For `w = V^{(j)} β`, the opposite-class squared inner-product sum equals `βᵀ M₁ᵀ M₁ β`, where
`M₁ = oppKernelMat X_vec Y_vec = Ỹᵀ V^{(j)}`. -/
theorem sum_sq_dotProduct_opp_sampleMatrix_mulVec
    (X_vec : Fin m_same → ι → ℝ) (Y_vec : Fin m_opp → ι → ℝ)
    (β : Fin m_same ⊕ Fin m_opp → ℝ) :
    ∑ q : Fin m_opp, ((sampleMatrix X_vec Y_vec *ᵥ β) ⬝ᵥ Y_vec q) ^ 2 =
      β ⬝ᵥ (((oppKernelMat X_vec Y_vec)ᵀ * oppKernelMat X_vec Y_vec) *ᵥ β) := by
  have h := quadForm_opp_sampleMatrix_mulVec X_vec Y_vec (1 : Matrix (Fin m_opp) (Fin m_opp) ℝ) β
  rw [Matrix.one_mulVec, Matrix.mul_one] at h
  rw [← h]
  simp only [dotProduct, transpose_oppMat_mulVec, sq]

/-- Objective of the reduced coefficient-space quadratic program:
`(1 / 2) βᵀ G β - (λ_mean / m_opp) y_oppᵀ M₁ β + c_slack ∑_q ξ_q`, where `G = coeffHessian`. -/
noncomputable def coeffSubObj (X_vec : Fin m_same → ι → ℝ) (Y_vec : Fin m_opp → ι → ℝ)
    (y_opp : Fin m_opp → ℝ) (S : Matrix (Fin m_opp) (Fin m_opp) ℝ)
    (c_reg c_slack lam_var lam_mean : ℝ)
    (β : Fin m_same ⊕ Fin m_opp → ℝ) (ξ : Fin m_opp → ℝ) : ℝ :=
  (1 / 2) * (β ⬝ᵥ (coeffHessian X_vec Y_vec S c_reg lam_var *ᵥ β)) -
    (lam_mean / (m_opp : ℝ)) * (y_opp ⬝ᵥ (oppKernelMat X_vec Y_vec *ᵥ β)) +
    c_slack * ∑ q : Fin m_opp, ξ q

/-- Definitional expansion of `coeffSubObj`. -/
theorem coeffSubObj_def (X_vec : Fin m_same → ι → ℝ) (Y_vec : Fin m_opp → ι → ℝ)
    (y_opp : Fin m_opp → ℝ) (S : Matrix (Fin m_opp) (Fin m_opp) ℝ)
    (c_reg c_slack lam_var lam_mean : ℝ)
    (β : Fin m_same ⊕ Fin m_opp → ℝ) (ξ : Fin m_opp → ℝ) :
    coeffSubObj X_vec Y_vec y_opp S c_reg c_slack lam_var lam_mean β ξ =
      (1 / 2) * (β ⬝ᵥ (coeffHessian X_vec Y_vec S c_reg lam_var *ᵥ β)) -
        (lam_mean / (m_opp : ℝ)) * (y_opp ⬝ᵥ (oppKernelMat X_vec Y_vec *ᵥ β)) +
        c_slack * ∑ q : Fin m_opp, ξ q := by rfl

/-- Expanding `coeffHessian` splits the quadratic term of `coeffSubObj` into the same-class,
regularization, and variance contributions. -/
theorem coeffSubObj_eq_expanded (X_vec : Fin m_same → ι → ℝ) (Y_vec : Fin m_opp → ι → ℝ)
    (y_opp : Fin m_opp → ℝ) (S : Matrix (Fin m_opp) (Fin m_opp) ℝ)
    (c_reg c_slack lam_var lam_mean : ℝ)
    (β : Fin m_same ⊕ Fin m_opp → ℝ) (ξ : Fin m_opp → ℝ) :
    coeffSubObj X_vec Y_vec y_opp S c_reg c_slack lam_var lam_mean β ξ =
      (1 / 2) * (β ⬝ᵥ (((sameKernelMat X_vec Y_vec)ᵀ * sameKernelMat X_vec Y_vec) *ᵥ β)) +
        (c_reg / 2) * (β ⬝ᵥ (gramSampleMat X_vec Y_vec *ᵥ β)) +
        lam_var * (β ⬝ᵥ (((oppKernelMat X_vec Y_vec)ᵀ * S * oppKernelMat X_vec Y_vec) *ᵥ β)) -
        (lam_mean / (m_opp : ℝ)) * (y_opp ⬝ᵥ (oppKernelMat X_vec Y_vec *ᵥ β)) +
        c_slack * ∑ q : Fin m_opp, ξ q := by
  rw [coeffSubObj_def, coeffHessian_def, Matrix.add_mulVec, Matrix.add_mulVec,
    Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_add,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- Feasibility predicate for the reduced coefficient-space quadratic program:
`-(M₁ β)_q + ξ_q ≥ 1` and `ξ_q ≥ 0` for all `q`. -/
def IsCoeffSubFeasible (X_vec : Fin m_same → ι → ℝ) (Y_vec : Fin m_opp → ι → ℝ)
    (β : Fin m_same ⊕ Fin m_opp → ℝ) (ξ : Fin m_opp → ℝ) : Prop :=
  (∀ q : Fin m_opp, 1 ≤ -(oppKernelMat X_vec Y_vec *ᵥ β) q + ξ q) ∧
  (∀ q : Fin m_opp, 0 ≤ ξ q)

/-- Definitional expansion of `IsCoeffSubFeasible`. -/
theorem isCoeffSubFeasible_def (X_vec : Fin m_same → ι → ℝ) (Y_vec : Fin m_opp → ι → ℝ)
    (β : Fin m_same ⊕ Fin m_opp → ℝ) (ξ : Fin m_opp → ℝ) :
    IsCoeffSubFeasible X_vec Y_vec β ξ =
      ((∀ q : Fin m_opp, 1 ≤ -(oppKernelMat X_vec Y_vec *ᵥ β) q + ξ q) ∧
        (∀ q : Fin m_opp, 0 ≤ ξ q)) := by rfl

/-- Characterization of `IsCoeffSubFeasible`. -/
@[simp]
theorem isCoeffSubFeasible_iff {X_vec : Fin m_same → ι → ℝ} {Y_vec : Fin m_opp → ι → ℝ}
    {β : Fin m_same ⊕ Fin m_opp → ℝ} {ξ : Fin m_opp → ℝ} :
    IsCoeffSubFeasible X_vec Y_vec β ξ ↔
      (∀ q : Fin m_opp, 1 ≤ -(oppKernelMat X_vec Y_vec *ᵥ β) q + ξ q) ∧
      (∀ q : Fin m_opp, 0 ≤ ξ q) := by rfl

/-- Optimality predicate for the reduced coefficient-space quadratic program. -/
def IsCoeffSubOpt (X_vec : Fin m_same → ι → ℝ) (Y_vec : Fin m_opp → ι → ℝ)
    (y_opp : Fin m_opp → ℝ) (S : Matrix (Fin m_opp) (Fin m_opp) ℝ)
    (c_reg c_slack lam_var lam_mean : ℝ)
    (β : Fin m_same ⊕ Fin m_opp → ℝ) (ξ : Fin m_opp → ℝ) : Prop :=
  IsCoeffSubFeasible X_vec Y_vec β ξ ∧
  ∀ (β' : Fin m_same ⊕ Fin m_opp → ℝ) (η : Fin m_opp → ℝ),
    IsCoeffSubFeasible X_vec Y_vec β' η →
    coeffSubObj X_vec Y_vec y_opp S c_reg c_slack lam_var lam_mean β ξ ≤
      coeffSubObj X_vec Y_vec y_opp S c_reg c_slack lam_var lam_mean β' η

/-- Definitional expansion of `IsCoeffSubOpt`. -/
theorem isCoeffSubOpt_def (X_vec : Fin m_same → ι → ℝ) (Y_vec : Fin m_opp → ι → ℝ)
    (y_opp : Fin m_opp → ℝ) (S : Matrix (Fin m_opp) (Fin m_opp) ℝ)
    (c_reg c_slack lam_var lam_mean : ℝ)
    (β : Fin m_same ⊕ Fin m_opp → ℝ) (ξ : Fin m_opp → ℝ) :
    IsCoeffSubOpt X_vec Y_vec y_opp S c_reg c_slack lam_var lam_mean β ξ =
      (IsCoeffSubFeasible X_vec Y_vec β ξ ∧
        ∀ (β' : Fin m_same ⊕ Fin m_opp → ℝ) (η : Fin m_opp → ℝ),
          IsCoeffSubFeasible X_vec Y_vec β' η →
          coeffSubObj X_vec Y_vec y_opp S c_reg c_slack lam_var lam_mean β ξ ≤
            coeffSubObj X_vec Y_vec y_opp S c_reg c_slack lam_var lam_mean β' η) := by rfl

/-- Substituting `w = V^{(j)} β` transforms the vectorized subproblem objective identically into
the reduced coefficient-space objective `coeffSubObj`. -/
theorem vecSubObj_sampleMatrix_mulVec (X_vec : Fin m_same → ι → ℝ) (Y_vec : Fin m_opp → ι → ℝ)
    (y_opp : Fin m_opp → ℝ) (S : Matrix (Fin m_opp) (Fin m_opp) ℝ)
    (c_reg c_slack lam_var lam_mean : ℝ)
    (β : Fin m_same ⊕ Fin m_opp → ℝ) (ξ : Fin m_opp → ℝ) :
    vecSubObj X_vec Y_vec y_opp S c_reg c_slack lam_var lam_mean
        (sampleMatrix X_vec Y_vec *ᵥ β) ξ =
      coeffSubObj X_vec Y_vec y_opp S c_reg c_slack lam_var lam_mean β ξ := by
  rw [vecSubObj_def, coeffSubObj_eq_expanded, dotProduct_sampleMatrix_mulVec,
    sum_sq_dotProduct_same_sampleMatrix_mulVec,
    quadForm_opp_sampleMatrix_mulVec,
    sum_mul_dotProduct_opp_sampleMatrix_mulVec]

/-- Substituting `w = V^{(j)} β` equates vectorized subproblem feasibility with coefficient-space
feasibility. -/
theorem isVecSubFeasible_sampleMatrix_mulVec_iff
    (X_vec : Fin m_same → ι → ℝ) (Y_vec : Fin m_opp → ι → ℝ)
    (β : Fin m_same ⊕ Fin m_opp → ℝ) (ξ : Fin m_opp → ℝ) :
    IsVecSubFeasible Y_vec (sampleMatrix X_vec Y_vec *ᵥ β) ξ ↔
      IsCoeffSubFeasible X_vec Y_vec β ξ := by
  simp only [isVecSubFeasible_iff, isCoeffSubFeasible_iff, oppKernelMat_mulVec_apply]

/-- Exact optimality equivalence between the reduced coefficient-space quadratic program and the
vectorized mode-`j` subproblem: for `0 < c_reg`, `(β, ξ)` is optimal in coefficient space if and
only if `(V^{(j)} β, ξ)` is optimal in vectorized primal space. -/
theorem isCoeffSubOpt_iff_isVecSubOpt
    {X_vec : Fin m_same → ι → ℝ} {Y_vec : Fin m_opp → ι → ℝ}
    {y_opp : Fin m_opp → ℝ} {S : Matrix (Fin m_opp) (Fin m_opp) ℝ}
    {c_reg c_slack lam_var lam_mean : ℝ} (hc : 0 < c_reg)
    {β : Fin m_same ⊕ Fin m_opp → ℝ} {ξ : Fin m_opp → ℝ} :
    IsCoeffSubOpt X_vec Y_vec y_opp S c_reg c_slack lam_var lam_mean β ξ ↔
      IsVecSubOpt X_vec Y_vec y_opp S c_reg c_slack lam_var lam_mean
        (sampleMatrix X_vec Y_vec *ᵥ β) ξ := by
  rw [isCoeffSubOpt_def, isVecSubOpt_def, isVecSubFeasible_sampleMatrix_mulVec_iff]
  refine and_congr_right fun _ ↦ ⟨fun h w' η hη ↦ ?_, fun h β' η hη ↦ ?_⟩
  · obtain ⟨β', η_orth, hw', hη_orth⟩ := exists_sampleMatrix_add_orth X_vec Y_vec w'
    have hfeas' : IsCoeffSubFeasible X_vec Y_vec β' η := by
      rw [hw'] at hη
      exact (isVecSubFeasible_sampleMatrix_mulVec_iff X_vec Y_vec β' η).mp
        ((isVecSubFeasible_add_orth_iff hη_orth β' η).mp hη)
    have hle := h β' η hfeas'
    rw [← vecSubObj_sampleMatrix_mulVec, ← vecSubObj_sampleMatrix_mulVec] at hle
    rw [hw', vecSubObj_add_orth_eq hη_orth β' η]
    have hdot : 0 ≤ η_orth ⬝ᵥ η_orth :=
      Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (η_orth i)
    have hreg : 0 ≤ (c_reg / 2) * (η_orth ⬝ᵥ η_orth) := mul_nonneg (half_pos hc).le hdot
    linarith
  · have hfeas' : IsVecSubFeasible Y_vec (sampleMatrix X_vec Y_vec *ᵥ β') η :=
      (isVecSubFeasible_sampleMatrix_mulVec_iff X_vec Y_vec β' η).mpr hη
    have hle := h (sampleMatrix X_vec Y_vec *ᵥ β') η hfeas'
    rwa [vecSubObj_sampleMatrix_mulVec, vecSubObj_sampleMatrix_mulVec] at hle

end ReducedCoefficientQP

end Papers.arxiv_2507_13012
