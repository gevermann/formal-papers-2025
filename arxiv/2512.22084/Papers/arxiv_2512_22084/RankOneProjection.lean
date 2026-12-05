module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   John M. Mango and Ronald Katende, "A Frobenius-Optimal Projection for Enforcing Linear
   Conservation in Learned Dynamical Models", arXiv:2512.22084 (v1),
   https://arxiv.org/abs/2512.22084. Original paper copyright (c) 2025 John M. Mango and Ronald
   Katende, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.OrthogonalProjectionMinor
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Rank-One Frobenius-Optimal Conservation Projection

Given a nonzero conservation vector `c : ι → ℝ` on a finite index type `ι` and an arbitrary square
matrix `A : Matrix ι ι ℝ`, this module formalizes the Frobenius-optimal linear conservation
projection `A⋆ = A - (‖c‖₂²)⁻¹ • (c cᵀ A)` enforcing the left-nullspace conservation constraint
`c ᵥ* A⋆ = 0`:

1. **Single-invariant hyperplane orthogonal projector**:
   `Papers.«arxiv-2512.22084».hyperplaneSubmodule c`, its orthogonal complement
   `Papers.«arxiv-2512.22084».orthogonal_hyperplaneSubmodule_eq_span` (`Sᗮ = span{c}`), and
   `Papers.«arxiv-2512.22084».singleConservationProjector c` (`P = I - (‖c‖₂²)⁻¹ c cᵀ`), its
   identification with `Submodule.starProjectionMatrix`, symmetry, idempotence, kernel on `c`,
   hyperplane range `{v | c ⬝ᵥ v = 0}`, and columnwise Euclidean Pythagorean best-approximation
   theorems.
2. **Rank-one conservation correction**:
   `Papers.«arxiv-2512.22084».rankOneConservationCorrection c A`, columnwise decomposition
   `(A⋆).col j = P *ᵥ A.col j`, exact left conservation `c ᵥ* A⋆ = 0`, Frobenius inner-product
   orthogonality, Pythagorean optimality and uniqueness over `{M | c ᵥ* M = 0}`, closed-form
   Frobenius perturbation norm `‖A⋆ - A‖_F = ‖c ᵥ* A‖₂ / ‖c‖₂`, rank-at-most-one bound, exact
   rank-one criterion `(A⋆ - A).rank = 1 ↔ c ᵥ* A ≠ 0`, and the combined theorem
   `Papers.«arxiv-2512.22084».thm_rankOne_conservation_correction` (free of `[DecidableEq ι]`).
3. **Trace formula, spectral preservation, all-ones row-sum centering, and witness**:
   exact trace shift `trace(A⋆) = trace(A) - (cᵀ A c) / ‖c‖₂²`, singularity `det A⋆ = 0`, zero
   eigenvalue of `(A⋆)ᵀ` and `A⋆`, eigenvector and eigenvalue preservation on `ker(cᵀ)`
   (`Papers.«arxiv-2512.22084».rankOneConservationCorrection_mulVec_of_mulVec_eq_smul`,
   `Papers.«arxiv-2512.22084».hasEigenvector_rankOneConservationCorrection_of_dotProduct_eq_zero`,
   `Papers.«arxiv-2512.22084».hasEigenvalue_rankOneConservationCorrection_of_dotProduct_eq_zero`),
   exact mean-centering of row sums `A⋆ 1` when `c = 1`, and an unconditional `Fin 3` non-vacuity
   witness `Papers.«arxiv-2512.22084».rankOne_conservation_nonvacuity_witness`.

## Main declarations

* `Papers.«arxiv-2512.22084».hyperplaneSubmodule`,
  `Papers.«arxiv-2512.22084».mem_hyperplaneSubmodule_iff`,
  `Papers.«arxiv-2512.22084».orthogonal_hyperplaneSubmodule_eq_span`.
* `Papers.«arxiv-2512.22084».singleConservationProjector`,
  `Papers.«arxiv-2512.22084».singleConservationProjector_eq_starProjectionMatrix`,
  `Papers.«arxiv-2512.22084».isSymm_singleConservationProjector`,
  `Papers.«arxiv-2512.22084».isIdempotentElem_singleConservationProjector`,
  `Papers.«arxiv-2512.22084».singleConservationProjector_mulVec_self`,
  `Papers.«arxiv-2512.22084».range_mulVec_singleConservationProjector`,
  `Papers.«arxiv-2512.22084».range_mulVecLin_singleConservationProjector`,
  `Papers.«arxiv-2512.22084».norm_toLp_sub_sq_eq_singleConservationProjector`,
  `Papers.«arxiv-2512.22084».norm_toLp_singleConservationProjector_sub_le`,
  `Papers.«arxiv-2512.22084».norm_toLp_sub_eq_iff_eq_singleConservationProjector`.
* `Papers.«arxiv-2512.22084».rankOneConservationCorrection`,
  `Papers.«arxiv-2512.22084».col_rankOneConservationCorrection`,
  `Papers.«arxiv-2512.22084».vecMul_rankOneConservationCorrection`,
  `Papers.«arxiv-2512.22084».frobenius_inner_sub_rankOneConservationCorrection`,
  `Papers.«arxiv-2512.22084».frobenius_norm_sub_sq_eq_rankOneConservationCorrection`,
  `Papers.«arxiv-2512.22084».frobenius_norm_rankOneConservationCorrection_sub_le`,
  `Papers.«arxiv-2512.22084».forall_frobenius_norm_sub_le_iff_eq_rankOneConservationCorrection`,
  `Papers.«arxiv-2512.22084».existsUnique_frobenius_norm_sub_le_rankOneConservationCorrection`,
  `Papers.«arxiv-2512.22084».frobenius_norm_rankOneConservationCorrection_sub`,
  `Papers.«arxiv-2512.22084».rank_rankOneConservationCorrection_sub_le_one`,
  `Papers.«arxiv-2512.22084».rank_rankOneConservationCorrection_sub_eq_one_iff`,
  `Papers.«arxiv-2512.22084».thm_rankOne_conservation_correction`.
* `Papers.«arxiv-2512.22084».trace_rankOneConservationCorrection`,
  `Papers.«arxiv-2512.22084».det_rankOneConservationCorrection`,
  `Papers.«arxiv-2512.22084».hasEigenvalue_transpose_rankOneConservationCorrection_zero`,
  `Papers.«arxiv-2512.22084».hasEigenvalue_rankOneConservationCorrection_zero`,
  `Papers.«arxiv-2512.22084».rankOneConservationCorrection_mulVec_of_mulVec_eq_smul`,
  `Papers.«arxiv-2512.22084».hasEigenvector_rankOneConservationCorrection_of_dotProduct_eq_zero`,
  `Papers.«arxiv-2512.22084».hasEigenvalue_rankOneConservationCorrection_of_dotProduct_eq_zero`,
  `Papers.«arxiv-2512.22084».rankOneConservationCorrection_ones_mulVec`,
  `Papers.«arxiv-2512.22084».ones_dotProduct_rankOneConservationCorrection_ones_mulVec`,
  `Papers.«arxiv-2512.22084».rankOne_conservation_nonvacuity_witness`.

## Source correspondence

* `cond_preprint.tex`, `\label{sec:projection}`:
  * `\label{eq:P-def}`, `\label{eq:column-problem}`: `hyperplaneSubmodule`,
    `orthogonal_hyperplaneSubmodule_eq_span`, `singleConservationProjector`,
    `singleConservationProjector_eq_starProjectionMatrix`, and columnwise Euclidean projection
    optimality lemmas.
  * `\label{eq:rank1-problem}`, `\label{eq:Astar-rank1}`, `\label{thm:rank1}`:
    `rankOneConservationCorrection`, `col_rankOneConservationCorrection`, Frobenius optimality and
    existence-uniqueness (`existsUnique_frobenius_norm_sub_le_rankOneConservationCorrection`),
    rank-one characterization, and `thm_rankOne_conservation_correction`.
* `cond_preprint.tex`, `\label{sec:examples}`,
  `\label{tab:rowsums1}`, `\label{tab:rowsums2}`:
  `trace_rankOneConservationCorrection`, `det_rankOneConservationCorrection`,
  `hasEigenvalue_transpose_rankOneConservationCorrection_zero`,
  `hasEigenvalue_rankOneConservationCorrection_zero`,
  `rankOneConservationCorrection_mulVec_of_mulVec_eq_smul`,
  `hasEigenvector_rankOneConservationCorrection_of_dotProduct_eq_zero`,
  `hasEigenvalue_rankOneConservationCorrection_of_dotProduct_eq_zero`,
  `rankOneConservationCorrection_ones_mulVec`,
  `ones_dotProduct_rankOneConservationCorrection_ones_mulVec`, and
  `rankOne_conservation_nonvacuity_witness`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_22084

open Matrix

section Helpers

open scoped InnerProductSpace

variable {ι : Type*} [Fintype ι]

private lemma inner_toLp_two (u v : ι → ℝ) :
    ⟪WithLp.toLp 2 u, WithLp.toLp 2 v⟫_ℝ = u ⬝ᵥ v := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm (v i) (u i)

private lemma norm_toLp_two_sq (c : ι → ℝ) : ‖WithLp.toLp 2 c‖ ^ 2 = c ⬝ᵥ c := by
  rw [← real_inner_self_eq_norm_sq, inner_toLp_two]

private lemma dotProduct_self_pos_of_ne_zero {c : ι → ℝ} (hc : c ≠ 0) : 0 < c ⬝ᵥ c := by
  rw [← norm_toLp_two_sq]
  exact pow_pos (norm_pos_iff.mpr ((WithLp.toLp_eq_zero 2).not.mpr hc)) 2

private lemma frobenius_norm_vecMulVec (u v : ι → ℝ) :
    open scoped Matrix.Norms.Frobenius in
    ‖vecMulVec u v‖ = ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ := by
  open scoped Matrix.Norms.Frobenius in
  refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [mul_pow, norm_toLp_two_sq, norm_toLp_two_sq, ← real_inner_self_eq_norm_sq,
    frobenius_real_inner_eq_sum_mul, dotProduct, dotProduct, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [vecMulVec_apply]
  ring

end Helpers

/-! ### 1. Single-invariant hyperplane orthogonal projector -/

section SingleConservationProjector

/-- Conservation hyperplane `{v : EuclideanSpace ℝ ι | c ⬝ᵥ v.ofLp = 0}` associated to
`c : ι → ℝ`. -/
noncomputable def hyperplaneSubmodule {ι : Type*} [Fintype ι] (c : ι → ℝ) :
    Submodule ℝ (EuclideanSpace ℝ ι) where
  carrier := {v | c ⬝ᵥ v.ofLp = 0}
  zero_mem' := by simp
  add_mem' {u v} hu hv := by
    change c ⬝ᵥ u.ofLp = 0 at hu
    change c ⬝ᵥ v.ofLp = 0 at hv
    simp [dotProduct_add, hu, hv]
  smul_mem' r {v} hv := by
    change c ⬝ᵥ v.ofLp = 0 at hv
    simp [dotProduct_smul, hv]

/-- Membership characterization for `hyperplaneSubmodule`. -/
@[simp]
theorem mem_hyperplaneSubmodule_iff {ι : Type*} [Fintype ι] (c : ι → ℝ)
    (v : EuclideanSpace ℝ ι) :
    v ∈ hyperplaneSubmodule c ↔ c ⬝ᵥ v.ofLp = 0 :=
  Iff.rfl

/-- Orthogonal complement of `hyperplaneSubmodule c`: `(hyperplaneSubmodule c)ᗮ` equals the span
of `WithLp.toLp 2 c`. -/
theorem orthogonal_hyperplaneSubmodule_eq_span {ι : Type*} [Fintype ι] (c : ι → ℝ) :
    (hyperplaneSubmodule c)ᗮ = Submodule.span ℝ {WithLp.toLp 2 c} := by
  open scoped InnerProductSpace in
  by_cases hc : c = 0
  · subst hc
    have htop : hyperplaneSubmodule (0 : ι → ℝ) = ⊤ := by
      ext v
      simp
    have hzero : WithLp.toLp 2 (0 : ι → ℝ) = 0 := rfl
    rw [htop, Submodule.top_orthogonal_eq_bot, hzero, Submodule.span_zero_singleton]
  · refine le_antisymm ?_ ?_
    · intro v hv
      let t : ℝ := (c ⬝ᵥ c)⁻¹ * (c ⬝ᵥ v.ofLp)
      let w : EuclideanSpace ℝ ι := v - t • WithLp.toLp 2 c
      have hw_mem : w ∈ hyperplaneSubmodule c := by
        rw [mem_hyperplaneSubmodule_iff]
        have hcpos : c ⬝ᵥ c ≠ 0 := (dotProduct_self_pos_of_ne_zero hc).ne'
        simp only [w, t, WithLp.ofLp_sub, WithLp.ofLp_smul, dotProduct_sub, dotProduct_smul,
          smul_eq_mul]
        rw [mul_right_comm, inv_mul_cancel₀ hcpos, one_mul, sub_self]
      have hw_inner : ⟪w, v⟫_ℝ = 0 := by
        rw [Submodule.mem_orthogonal] at hv
        exact hv w hw_mem
      have hwc : ⟪w, WithLp.toLp 2 c⟫_ℝ = 0 := by
        rw [← WithLp.toLp_ofLp 2 w, inner_toLp_two, dotProduct_comm]
        exact (mem_hyperplaneSubmodule_iff c w).mp hw_mem
      have hw_self : ⟪w, w⟫_ℝ = 0 := by
        calc
          ⟪w, w⟫_ℝ = ⟪w, v - t • WithLp.toLp 2 c⟫_ℝ := rfl
          _ = ⟪w, v⟫_ℝ - t * ⟪w, WithLp.toLp 2 c⟫_ℝ := by
                rw [inner_sub_right, inner_smul_right]
          _ = 0 := by rw [hw_inner, hwc, mul_zero, sub_zero]
      have hw0 : w = 0 := inner_self_eq_zero.mp hw_self
      have hv_eq : t • WithLp.toLp 2 c = v := (sub_eq_zero.mp hw0).symm
      exact Submodule.mem_span_singleton.mpr ⟨t, hv_eq⟩
    · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Submodule.mem_orthogonal]
      intro u hu
      rw [mem_hyperplaneSubmodule_iff] at hu
      rw [← WithLp.toLp_ofLp 2 u, inner_toLp_two, dotProduct_comm, hu]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Orthogonal projector `I - (‖c‖₂²)⁻¹ • (c cᵀ)` onto the single-invariant conservation hyperplane
`{v : ι → ℝ | c ⬝ᵥ v = 0}`. -/
noncomputable def singleConservationProjector (c : ι → ℝ) : Matrix ι ι ℝ :=
  1 - (‖WithLp.toLp 2 c‖ ^ 2)⁻¹ • vecMulVec c c

/-- Definitional formula for `singleConservationProjector`. -/
theorem singleConservationProjector_def (c : ι → ℝ) :
    singleConservationProjector c = 1 - (‖WithLp.toLp 2 c‖ ^ 2)⁻¹ • vecMulVec c c :=
  rfl

/-- Dot-product formula `1 - (c ⬝ᵥ c)⁻¹ • vecMulVec c c` for `singleConservationProjector`. -/
theorem singleConservationProjector_eq_one_sub_dotProduct (c : ι → ℝ) :
    singleConservationProjector c = 1 - (c ⬝ᵥ c)⁻¹ • vecMulVec c c := by
  rw [singleConservationProjector_def, norm_toLp_two_sq]

/-- `singleConservationProjector c` equals its transpose. -/
@[simp, grind =]
theorem transpose_singleConservationProjector (c : ι → ℝ) :
    (singleConservationProjector c)ᵀ = singleConservationProjector c := by
  simp [singleConservationProjector_def, transpose_vecMulVec]

/-- `singleConservationProjector c` is symmetric. -/
@[simp]
theorem isSymm_singleConservationProjector (c : ι → ℝ) :
    (singleConservationProjector c).IsSymm :=
  transpose_singleConservationProjector c

/-- For `c ≠ 0`, `singleConservationProjector c` is idempotent (`P * P = P`). -/
theorem isIdempotentElem_singleConservationProjector {c : ι → ℝ} (hc : c ≠ 0) :
    IsIdempotentElem (singleConservationProjector c) := by
  have hpos : c ⬝ᵥ c ≠ 0 := (dotProduct_self_pos_of_ne_zero hc).ne'
  rw [IsIdempotentElem, singleConservationProjector_eq_one_sub_dotProduct]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.mul_smul, vecMulVec_mul_vecMulVec, vecMulVec_smul, smul_smul]
  rw [inv_mul_cancel₀ hpos, one_smul, sub_self, smul_zero, sub_zero]

/-- For `c ≠ 0`, `singleConservationProjector c` annihilates `c` on the right. -/
@[simp, grind =]
theorem singleConservationProjector_mulVec_self {c : ι → ℝ} (hc : c ≠ 0) :
    singleConservationProjector c *ᵥ c = 0 := by
  rw [singleConservationProjector_eq_one_sub_dotProduct, sub_mulVec, one_mulVec, smul_mulVec,
    vecMulVec_mulVec, op_smul_eq_smul, smul_smul,
    inv_mul_cancel₀ (dotProduct_self_pos_of_ne_zero hc).ne', one_smul, sub_self]

/-- For `c ≠ 0`, `singleConservationProjector c` annihilates `c` on the left. -/
@[simp, grind =]
theorem vecMul_singleConservationProjector_self {c : ι → ℝ} (hc : c ≠ 0) :
    c ᵥ* singleConservationProjector c = 0 := by
  rw [← mulVec_transpose, transpose_singleConservationProjector,
    singleConservationProjector_mulVec_self hc]

/-- For `c ≠ 0`, every projected vector `singleConservationProjector c *ᵥ v` is orthogonal to
`c`. -/
@[simp]
theorem dotProduct_singleConservationProjector_mulVec {c : ι → ℝ} (hc : c ≠ 0) (v : ι → ℝ) :
    c ⬝ᵥ (singleConservationProjector c *ᵥ v) = 0 := by
  rw [dotProduct_mulVec, vecMul_singleConservationProjector_self hc, zero_dotProduct]

/-- For `c ≠ 0`, `singleConservationProjector c` fixes `v` if and only if `c ⬝ᵥ v = 0`. -/
theorem singleConservationProjector_mulVec_eq_self_iff {c : ι → ℝ} (hc : c ≠ 0) (v : ι → ℝ) :
    singleConservationProjector c *ᵥ v = v ↔ c ⬝ᵥ v = 0 := by
  refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
  · rw [← hv, dotProduct_singleConservationProjector_mulVec hc]
  · rw [singleConservationProjector_eq_one_sub_dotProduct, sub_mulVec, one_mulVec, smul_mulVec,
      vecMulVec_mulVec, op_smul_eq_smul, hv, zero_smul, smul_zero, sub_zero]

/-- For `c ≠ 0`, `singleConservationProjector c` coincides with the orthogonal projection matrix
`(hyperplaneSubmodule c).starProjectionMatrix` onto the hyperplane `{v | c ⬝ᵥ v = 0}`. -/
theorem singleConservationProjector_eq_starProjectionMatrix {c : ι → ℝ} (hc : c ≠ 0) :
    singleConservationProjector c = (hyperplaneSubmodule c).starProjectionMatrix := by
  open scoped InnerProductSpace in
  have hmulVec : ∀ v : ι → ℝ,
      singleConservationProjector c *ᵥ v = (hyperplaneSubmodule c).starProjectionMatrix *ᵥ v := by
    intro v
    rw [Submodule.starProjectionMatrix_mulVec]
    let x : EuclideanSpace ℝ ι := WithLp.toLp 2 v
    let p : EuclideanSpace ℝ ι := WithLp.toLp 2 (singleConservationProjector c *ᵥ v)
    have hp : p ∈ hyperplaneSubmodule c := by
      rw [mem_hyperplaneSubmodule_iff]
      exact dotProduct_singleConservationProjector_mulVec hc v
    have hsub : x - p = ((c ⬝ᵥ c)⁻¹ * (c ⬝ᵥ v)) • WithLp.toLp 2 c := by
      ext i
      simp only [x, p, singleConservationProjector_eq_one_sub_dotProduct, sub_mulVec, one_mulVec,
        smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, smul_smul, WithLp.ofLp_sub,
        Pi.sub_apply, sub_sub_cancel, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    have horth : x - p ∈ (hyperplaneSubmodule c)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro y hy
      rw [mem_hyperplaneSubmodule_iff] at hy
      rw [hsub, inner_smul_right, inner_toLp_two, dotProduct_comm y.ofLp c, hy, mul_zero]
    have hproj : (hyperplaneSubmodule c).starProjection x = p := by
      have hsplit : x = p + (x - p) := (add_sub_cancel p x).symm
      calc
        (hyperplaneSubmodule c).starProjection x
            = (hyperplaneSubmodule c).starProjection (p + (x - p)) := by rw [← hsplit]
        _ = (hyperplaneSubmodule c).starProjection p +
              (hyperplaneSubmodule c).starProjection (x - p) := map_add _ _ _
        _ = p + 0 := by
              rw [(hyperplaneSubmodule c).starProjection_eq_self_iff.mpr hp,
                (hyperplaneSubmodule c).starProjection_apply_eq_zero_iff.mpr horth]
        _ = p := add_zero p
    rw [hproj]
  ext i j
  have hcol := congrFun (hmulVec (Pi.single j 1)) i
  simpa only [mulVec_single, MulOpposite.op_one, one_smul, col_apply] using hcol

/-- For `c ≠ 0`, the range of `(singleConservationProjector c).mulVec` is the hyperplane
`{v : ι → ℝ | c ⬝ᵥ v = 0}`. -/
theorem range_mulVec_singleConservationProjector {c : ι → ℝ} (hc : c ≠ 0) :
    Set.range (singleConservationProjector c).mulVec = {v : ι → ℝ | c ⬝ᵥ v = 0} := by
  ext v
  simp only [Set.mem_range]
  exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ dotProduct_singleConservationProjector_mulVec hc u,
    fun hv ↦ ⟨v, (singleConservationProjector_mulVec_eq_self_iff hc v).mpr hv⟩⟩

/-- For `c ≠ 0`, the linear range of `(singleConservationProjector c).mulVecLin` equals the kernel
of the single-row constraint map `(Matrix.replicateRow (Fin 1) c).mulVecLin`. -/
theorem range_mulVecLin_singleConservationProjector {c : ι → ℝ} (hc : c ≠ 0) :
    LinearMap.range (singleConservationProjector c).mulVecLin =
      LinearMap.ker (Matrix.replicateRow (Fin 1) c).mulVecLin := by
  ext v
  rw [LinearMap.mem_range, LinearMap.mem_ker]
  simp only [mulVecLin_apply, replicateRow_mulVec_eq_const]
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun h0 ↦ ?_⟩
  · have hdot : c ⬝ᵥ v = 0 := hu ▸ dotProduct_singleConservationProjector_mulVec hc u
    ext i
    simp [hdot]
  · have hdot : c ⬝ᵥ v = 0 := congrFun h0 0
    exact ⟨v, (singleConservationProjector_mulVec_eq_self_iff hc v).mpr hdot⟩

/-- Euclidean Pythagorean identity for projecting a column `a : ι → ℝ` onto the hyperplane
`{m : ι → ℝ | c ⬝ᵥ m = 0}` via `singleConservationProjector c`. -/
theorem norm_toLp_sub_sq_eq_singleConservationProjector {c : ι → ℝ} (hc : c ≠ 0) (a : ι → ℝ)
    {m : ι → ℝ} (hm : c ⬝ᵥ m = 0) :
    ‖WithLp.toLp 2 (m - a)‖ ^ 2 =
      ‖WithLp.toLp 2 (m - singleConservationProjector c *ᵥ a)‖ ^ 2 +
        ‖WithLp.toLp 2 (singleConservationProjector c *ᵥ a - a)‖ ^ 2 := by
  open scoped InnerProductSpace in
  let p : ι → ℝ := singleConservationProjector c *ᵥ a
  have hsplit : WithLp.toLp 2 (m - a) = WithLp.toLp 2 (m - p) + WithLp.toLp 2 (p - a) := by
    rw [← WithLp.toLp_add]
    congr 1
    abel
  have hp_sub : p - a = -((c ⬝ᵥ c)⁻¹ * (c ⬝ᵥ a)) • c := by
    simp only [p, singleConservationProjector_eq_one_sub_dotProduct, sub_mulVec, one_mulVec,
      smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, smul_smul, sub_sub_cancel_left, ← neg_smul]
  have horth : ⟪WithLp.toLp 2 (m - p), WithLp.toLp 2 (p - a)⟫_ℝ = 0 := by
    rw [inner_toLp_two, hp_sub, dotProduct_smul, dotProduct_comm (m - p) c, dotProduct_sub, hm,
      dotProduct_singleConservationProjector_mulVec hc, sub_self, smul_zero]
  rw [hsplit, norm_add_sq_real, horth, mul_zero, add_zero]

/-- Columnwise Euclidean optimality of `singleConservationProjector c`: among all vectors `m`
satisfying `c ⬝ᵥ m = 0`, `singleConservationProjector c *ᵥ a` minimizes the Euclidean distance to
`a`. -/
theorem norm_toLp_singleConservationProjector_sub_le {c : ι → ℝ} (hc : c ≠ 0) (a : ι → ℝ)
    {m : ι → ℝ} (hm : c ⬝ᵥ m = 0) :
    ‖WithLp.toLp 2 (singleConservationProjector c *ᵥ a - a)‖ ≤ ‖WithLp.toLp 2 (m - a)‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_toLp_sub_sq_eq_singleConservationProjector hc a hm]
  linarith [sq_nonneg ‖WithLp.toLp 2 (m - singleConservationProjector c *ᵥ a)‖]

/-- Columnwise Euclidean uniqueness of `singleConservationProjector c`: for `c ≠ 0` and
`c ⬝ᵥ m = 0`, `‖m - a‖₂ = ‖P a - a‖₂` holds if and only if `m = P a`. -/
theorem norm_toLp_sub_eq_iff_eq_singleConservationProjector {c : ι → ℝ} (hc : c ≠ 0) (a : ι → ℝ)
    {m : ι → ℝ} (hm : c ⬝ᵥ m = 0) :
    ‖WithLp.toLp 2 (m - a)‖ = ‖WithLp.toLp 2 (singleConservationProjector c *ᵥ a - a)‖ ↔
      m = singleConservationProjector c *ᵥ a := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hsq := norm_toLp_sub_sq_eq_singleConservationProjector hc a hm
  rw [heq] at hsq
  have hzero : ‖WithLp.toLp 2 (m - singleConservationProjector c *ᵥ a)‖ = 0 := by
    nlinarith [norm_nonneg (WithLp.toLp 2 (m - singleConservationProjector c *ᵥ a))]
  exact sub_eq_zero.mp ((WithLp.toLp_eq_zero 2).mp (norm_eq_zero.mp hzero))

end SingleConservationProjector

/-! ### 2. Rank-one conservation correction -/

section RankOneConservationCorrection

open scoped Matrix.Norms.Frobenius InnerProductSpace

variable {ι : Type*} [Fintype ι]

/-- Frobenius-optimal rank-one conservation correction `A - (‖c‖₂²)⁻¹ • (c cᵀ * A)` enforcing
`c ᵥ* A⋆ = 0` for a nonzero conservation vector `c : ι → ℝ`. -/
noncomputable def rankOneConservationCorrection (c : ι → ℝ) (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  A - (‖WithLp.toLp 2 c‖ ^ 2)⁻¹ • (vecMulVec c c * A)

/-- Definitional formula for `rankOneConservationCorrection`. -/
theorem rankOneConservationCorrection_def (c : ι → ℝ) (A : Matrix ι ι ℝ) :
    rankOneConservationCorrection c A = A - (‖WithLp.toLp 2 c‖ ^ 2)⁻¹ • (vecMulVec c c * A) :=
  rfl

/-- Factorization `rankOneConservationCorrection c A = singleConservationProjector c * A`. -/
theorem rankOneConservationCorrection_eq_projector_mul [DecidableEq ι] (c : ι → ℝ)
    (A : Matrix ι ι ℝ) :
    rankOneConservationCorrection c A = singleConservationProjector c * A := by
  rw [singleConservationProjector_def, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul,
    rankOneConservationCorrection_def]

/-- Columnwise action of `rankOneConservationCorrection`: each column `j` of `A⋆` is the orthogonal
projection `singleConservationProjector c *ᵥ A.col j`. -/
theorem col_rankOneConservationCorrection [DecidableEq ι] (c : ι → ℝ) (A : Matrix ι ι ℝ)
    (j : ι) :
    (rankOneConservationCorrection c A).col j = singleConservationProjector c *ᵥ A.col j := by
  ext i
  simp only [rankOneConservationCorrection_eq_projector_mul, col_apply, Matrix.mul_apply, mulVec,
    dotProduct]

/-- Outer-product update representation
`rankOneConservationCorrection c A = A - (‖c‖₂²)⁻¹ • vecMulVec c (c ᵥ* A)`. -/
theorem rankOneConservationCorrection_eq_sub_vecMulVec (c : ι → ℝ) (A : Matrix ι ι ℝ) :
    rankOneConservationCorrection c A = A - (‖WithLp.toLp 2 c‖ ^ 2)⁻¹ • vecMulVec c (c ᵥ* A) := by
  rw [rankOneConservationCorrection_def, vecMulVec_mul]

/-- Perturbation formula `A⋆ - A = -(‖c‖₂²)⁻¹ • (vecMulVec c c * A)`. -/
theorem rankOneConservationCorrection_sub_self (c : ι → ℝ) (A : Matrix ι ι ℝ) :
    rankOneConservationCorrection c A - A = -(‖WithLp.toLp 2 c‖ ^ 2)⁻¹ • (vecMulVec c c * A) := by
  rw [rankOneConservationCorrection_def, sub_sub_cancel_left, neg_smul]

/-- Feasibility of `rankOneConservationCorrection`: for `c ≠ 0`, `c ᵥ* A⋆ = 0`. -/
@[simp, grind =]
theorem vecMul_rankOneConservationCorrection {c : ι → ℝ} (hc : c ≠ 0) (A : Matrix ι ι ℝ) :
    c ᵥ* rankOneConservationCorrection c A = 0 := by
  rw [rankOneConservationCorrection_eq_sub_vecMulVec, vecMul_sub, vecMul_smul, vecMul_vecMulVec,
    norm_toLp_two_sq, smul_smul, inv_mul_cancel₀ (dotProduct_self_pos_of_ne_zero hc).ne', one_smul,
    sub_self]

/-- Transpose kernel form of conservation feasibility: for `c ≠ 0`, `(A⋆)ᵀ *ᵥ c = 0`. -/
theorem transpose_mulVec_rankOneConservationCorrection {c : ι → ℝ} (hc : c ≠ 0)
    (A : Matrix ι ι ℝ) :
    (rankOneConservationCorrection c A)ᵀ *ᵥ c = 0 := by
  rw [mulVec_transpose, vecMul_rankOneConservationCorrection hc]

/-- Frobenius inner-product orthogonality between any conservative difference `M - A⋆`
(`c ᵥ* M = 0`) and the projection residual `A⋆ - A`. -/
theorem frobenius_inner_sub_rankOneConservationCorrection {c : ι → ℝ} (hc : c ≠ 0)
    (A : Matrix ι ι ℝ) {M : Matrix ι ι ℝ} (hM : c ᵥ* M = 0) :
    ⟪M - rankOneConservationCorrection c A, rankOneConservationCorrection c A - A⟫_ℝ = 0 := by
  let X : Matrix ι ι ℝ := M - rankOneConservationCorrection c A
  let v : ι → ℝ := c ᵥ* A
  have hdiff : c ᵥ* X = 0 := by
    rw [vecMul_sub, hM, vecMul_rankOneConservationCorrection hc, sub_zero]
  have hsub : rankOneConservationCorrection c A - A =
      -(‖WithLp.toLp 2 c‖ ^ 2)⁻¹ • vecMulVec c v := by
    rw [rankOneConservationCorrection_eq_sub_vecMulVec, sub_sub_cancel_left, neg_smul]
  rw [show M - rankOneConservationCorrection c A = X from rfl, hsub,
    frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hj : (∑ i : ι, X i j * (-(‖WithLp.toLp 2 c‖ ^ 2)⁻¹ • vecMulVec c v) i j) =
      -((‖WithLp.toLp 2 c‖ ^ 2)⁻¹ * v j) * (c ᵥ* X) j := by
    simp only [Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, vecMul, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hj, hdiff, Pi.zero_apply, mul_zero]

/-- Frobenius Pythagorean decomposition for any conservative matrix `M` (`c ᵥ* M = 0`):
`‖M - A‖_F² = ‖M - A⋆‖_F² + ‖A⋆ - A‖_F²`. -/
theorem frobenius_norm_sub_sq_eq_rankOneConservationCorrection {c : ι → ℝ} (hc : c ≠ 0)
    (A : Matrix ι ι ℝ) {M : Matrix ι ι ℝ} (hM : c ᵥ* M = 0) :
    ‖M - A‖ ^ 2 =
      ‖M - rankOneConservationCorrection c A‖ ^ 2 +
        ‖rankOneConservationCorrection c A - A‖ ^ 2 := by
  have hsplit : M - A =
      (M - rankOneConservationCorrection c A) + (rankOneConservationCorrection c A - A) := by
    abel
  rw [hsplit, norm_add_sq_real, frobenius_inner_sub_rankOneConservationCorrection hc A hM,
    mul_zero, add_zero]

/-- Frobenius optimality of `rankOneConservationCorrection`: for `c ≠ 0` and `c ᵥ* M = 0`,
`‖A⋆ - A‖_F ≤ ‖M - A‖_F`. -/
theorem frobenius_norm_rankOneConservationCorrection_sub_le {c : ι → ℝ} (hc : c ≠ 0)
    (A : Matrix ι ι ℝ) {M : Matrix ι ι ℝ} (hM : c ᵥ* M = 0) :
    ‖rankOneConservationCorrection c A - A‖ ≤ ‖M - A‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sub_sq_eq_rankOneConservationCorrection hc A hM]
  linarith [sq_nonneg ‖M - rankOneConservationCorrection c A‖]

/-- Frobenius uniqueness of `rankOneConservationCorrection`: for `c ≠ 0` and `c ᵥ* M = 0`,
`‖M - A‖_F = ‖A⋆ - A‖_F` holds if and only if `M = A⋆`. -/
theorem frobenius_norm_sub_eq_iff_eq_rankOneConservationCorrection {c : ι → ℝ} (hc : c ≠ 0)
    (A : Matrix ι ι ℝ) {M : Matrix ι ι ℝ} (hM : c ᵥ* M = 0) :
    ‖M - A‖ = ‖rankOneConservationCorrection c A - A‖ ↔ M = rankOneConservationCorrection c A := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hsq := frobenius_norm_sub_sq_eq_rankOneConservationCorrection hc A hM
  rw [heq] at hsq
  have hzero : ‖M - rankOneConservationCorrection c A‖ = 0 := by
    nlinarith [norm_nonneg (M - rankOneConservationCorrection c A)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-- Strict Frobenius optimality of `rankOneConservationCorrection`: every conservative matrix
`M ≠ A⋆` satisfies `‖A⋆ - A‖_F < ‖M - A‖_F`. -/
theorem frobenius_norm_rankOneConservationCorrection_sub_lt_of_ne {c : ι → ℝ} (hc : c ≠ 0)
    (A : Matrix ι ι ℝ) {M : Matrix ι ι ℝ} (hM : c ᵥ* M = 0)
    (hne : M ≠ rankOneConservationCorrection c A) :
    ‖rankOneConservationCorrection c A - A‖ < ‖M - A‖ :=
  lt_of_le_of_ne (frobenius_norm_rankOneConservationCorrection_sub_le hc A hM) fun heq ↦
    hne ((frobenius_norm_sub_eq_iff_eq_rankOneConservationCorrection hc A hM).mp heq.symm)

/-- Variational characterization of `rankOneConservationCorrection` as the unique Frobenius
minimizer of `‖M - A‖_F` subject to `c ᵥ* M = 0`. -/
theorem forall_frobenius_norm_sub_le_iff_eq_rankOneConservationCorrection {c : ι → ℝ} (hc : c ≠ 0)
    (A M : Matrix ι ι ℝ) :
    (c ᵥ* M = 0 ∧ ∀ N : Matrix ι ι ℝ, c ᵥ* N = 0 → ‖M - A‖ ≤ ‖N - A‖) ↔
      M = rankOneConservationCorrection c A := by
  refine ⟨fun ⟨hM, hmin⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hle : ‖M - A‖ ≤ ‖rankOneConservationCorrection c A - A‖ :=
      hmin _ (vecMul_rankOneConservationCorrection hc A)
    have hge : ‖rankOneConservationCorrection c A - A‖ ≤ ‖M - A‖ :=
      frobenius_norm_rankOneConservationCorrection_sub_le hc A hM
    exact (frobenius_norm_sub_eq_iff_eq_rankOneConservationCorrection hc A hM).mp
      (le_antisymm hle hge)
  · rw [h]
    exact ⟨vecMul_rankOneConservationCorrection hc A,
      fun N hN ↦ frobenius_norm_rankOneConservationCorrection_sub_le hc A hN⟩

/-- Existence and uniqueness of the Frobenius-norm minimizer over `{M | c ᵥ* M = 0}` for `c ≠ 0`.
-/
theorem existsUnique_frobenius_norm_sub_le_rankOneConservationCorrection {c : ι → ℝ} (hc : c ≠ 0)
    (A : Matrix ι ι ℝ) :
    ∃! M : Matrix ι ι ℝ, c ᵥ* M = 0 ∧ ∀ N : Matrix ι ι ℝ, c ᵥ* N = 0 → ‖M - A‖ ≤ ‖N - A‖ :=
  ⟨rankOneConservationCorrection c A,
    (forall_frobenius_norm_sub_le_iff_eq_rankOneConservationCorrection hc A _).mpr rfl,
    fun M hM ↦ (forall_frobenius_norm_sub_le_iff_eq_rankOneConservationCorrection hc A M).mp hM⟩

/-- Closed-form Frobenius distance `‖A⋆ - A‖_F = ‖c ᵥ* A‖₂ / ‖c‖₂` for `c ≠ 0`. -/
theorem frobenius_norm_rankOneConservationCorrection_sub {c : ι → ℝ} (hc : c ≠ 0)
    (A : Matrix ι ι ℝ) :
    ‖rankOneConservationCorrection c A - A‖ =
      ‖WithLp.toLp 2 (c ᵥ* A)‖ / ‖WithLp.toLp 2 c‖ := by
  have hc_pos : 0 < ‖WithLp.toLp 2 c‖ := norm_pos_iff.mpr ((WithLp.toLp_eq_zero 2).not.mpr hc)
  have hsub : rankOneConservationCorrection c A - A =
      -(‖WithLp.toLp 2 c‖ ^ 2)⁻¹ • vecMulVec c (c ᵥ* A) := by
    rw [rankOneConservationCorrection_eq_sub_vecMulVec, sub_sub_cancel_left, neg_smul]
  rw [hsub, norm_smul, frobenius_norm_vecMulVec, Real.norm_eq_abs, abs_neg, abs_inv, abs_sq]
  have hne : ‖WithLp.toLp 2 c‖ ≠ 0 := hc_pos.ne'
  field_simp

/-- The conservation update `rankOneConservationCorrection c A - A` has rank at most `1`. -/
theorem rank_rankOneConservationCorrection_sub_le_one (c : ι → ℝ) (A : Matrix ι ι ℝ) :
    (rankOneConservationCorrection c A - A).rank ≤ 1 := by
  rw [rankOneConservationCorrection_eq_sub_vecMulVec, sub_sub_cancel_left, ← neg_smul,
    ← smul_vecMulVec]
  exact rank_vecMulVec_le _ _

/-- For `c ≠ 0`, `rankOneConservationCorrection c A - A` has rank `0` if and only if `A` already
satisfies `c ᵥ* A = 0`. -/
theorem rank_rankOneConservationCorrection_sub_eq_zero_iff {c : ι → ℝ} (hc : c ≠ 0)
    (A : Matrix ι ι ℝ) :
    (rankOneConservationCorrection c A - A).rank = 0 ↔ c ᵥ* A = 0 := by
  have hsub : rankOneConservationCorrection c A - A =
      -(‖WithLp.toLp 2 c‖ ^ 2)⁻¹ • vecMulVec c (c ᵥ* A) := by
    rw [rankOneConservationCorrection_eq_sub_vecMulVec, sub_sub_cancel_left, neg_smul]
  refine ⟨fun hrank ↦ ?_, fun hzero ↦ ?_⟩
  · rw [Matrix.rank, Submodule.finrank_eq_zero] at hrank
    have hmul : (rankOneConservationCorrection c A - A) *ᵥ (c ᵥ* A) = 0 := by
      have hmem : (rankOneConservationCorrection c A - A).mulVecLin (c ᵥ* A) ∈
          LinearMap.range (rankOneConservationCorrection c A - A).mulVecLin :=
        LinearMap.mem_range_self _ _
      rwa [hrank, Submodule.mem_bot, mulVecLin_apply] at hmem
    rw [hsub, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, smul_smul] at hmul
    have hc_ne : -(‖WithLp.toLp 2 c‖ ^ 2)⁻¹ ≠ 0 := by
      rw [norm_toLp_two_sq]
      exact neg_ne_zero.mpr (inv_ne_zero (dotProduct_self_pos_of_ne_zero hc).ne')
    have hscalar : -(‖WithLp.toLp 2 c‖ ^ 2)⁻¹ * ((c ᵥ* A) ⬝ᵥ (c ᵥ* A)) = 0 := by
      by_contra hne
      exact hc ((smul_eq_zero.mp hmul).resolve_left hne)
    exact dotProduct_self_eq_zero.mp ((mul_eq_zero.mp hscalar).resolve_left hc_ne)
  · rw [hsub, hzero, vecMulVec_zero, smul_zero, Matrix.rank_zero]

/-- For `c ≠ 0`, `rankOneConservationCorrection c A - A` has rank `1` if and only if `c ᵥ* A ≠ 0`.
-/
theorem rank_rankOneConservationCorrection_sub_eq_one_iff {c : ι → ℝ} (hc : c ≠ 0)
    (A : Matrix ι ι ℝ) :
    (rankOneConservationCorrection c A - A).rank = 1 ↔ c ᵥ* A ≠ 0 := by
  have hle := rank_rankOneConservationCorrection_sub_le_one c A
  rw [ne_eq, ← rank_rankOneConservationCorrection_sub_eq_zero_iff hc A]
  omega

/-- **Rank-one conservation correction**: for any nonzero vector `c : ι → ℝ` and matrix
`A : Matrix ι ι ℝ`, `rankOneConservationCorrection c A` is the unique Frobenius-norm minimizer of
`‖M - A‖_F` over `{M | c ᵥ* M = 0}`, satisfies `c ᵥ* A⋆ = 0`, differs from `A` by
`-(‖c‖₂²)⁻¹ • (vecMulVec c c * A)` of rank at most `1`, and has perturbation rank `1` if and only
if `c ᵥ* A ≠ 0`. -/
theorem thm_rankOne_conservation_correction {c : ι → ℝ} (hc : c ≠ 0) (A : Matrix ι ι ℝ) :
    (∀ M : Matrix ι ι ℝ,
      (c ᵥ* M = 0 ∧ ∀ N : Matrix ι ι ℝ, c ᵥ* N = 0 → ‖M - A‖ ≤ ‖N - A‖) ↔
        M = rankOneConservationCorrection c A) ∧
      c ᵥ* rankOneConservationCorrection c A = 0 ∧
      rankOneConservationCorrection c A - A =
        -(‖WithLp.toLp 2 c‖ ^ 2)⁻¹ • (vecMulVec c c * A) ∧
      (rankOneConservationCorrection c A - A).rank ≤ 1 ∧
      ((rankOneConservationCorrection c A - A).rank = 1 ↔ c ᵥ* A ≠ 0) :=
  ⟨forall_frobenius_norm_sub_le_iff_eq_rankOneConservationCorrection hc A,
    vecMul_rankOneConservationCorrection hc A,
    rankOneConservationCorrection_sub_self c A,
    rank_rankOneConservationCorrection_sub_le_one c A,
    rank_rankOneConservationCorrection_sub_eq_one_iff hc A⟩

end RankOneConservationCorrection

/-! ### 3. Trace formula, spectral preservation, and all-ones row-sum centering -/

section SpectralProperties

variable {ι : Type*} [Fintype ι]

/-- Trace shift identity for `rankOneConservationCorrection`: for `c ≠ 0`,
`trace(A⋆) = trace(A) - (c ⬝ᵥ (A *ᵥ c)) / ‖c‖₂²`. -/
theorem trace_rankOneConservationCorrection {c : ι → ℝ} (hc : c ≠ 0) (A : Matrix ι ι ℝ) :
    (rankOneConservationCorrection c A).trace =
      A.trace - (c ⬝ᵥ (A *ᵥ c)) / ‖WithLp.toLp 2 c‖ ^ 2 := by
  have hnorm_ne : ‖WithLp.toLp 2 c‖ ^ 2 ≠ 0 := by
    rw [norm_toLp_two_sq]
    exact (dotProduct_self_pos_of_ne_zero hc).ne'
  rw [rankOneConservationCorrection_def, trace_sub, trace_smul, smul_eq_mul, inv_mul_eq_div]
  congr 2
  simp only [trace, diag_apply, dotProduct, mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [vecMulVec, of_apply]
  ring

variable [DecidableEq ι]

/-- For `c ≠ 0`, `rankOneConservationCorrection c A` is singular (`det A⋆ = 0`). -/
theorem det_rankOneConservationCorrection {c : ι → ℝ} (hc : c ≠ 0) (A : Matrix ι ι ℝ) :
    (rankOneConservationCorrection c A).det = 0 := by
  by_contra hdet
  have hdetT : IsUnit (rankOneConservationCorrection c A)ᵀ.det := by
    rw [det_transpose]
    exact Ne.isUnit hdet
  have hinj := mulVec_injective_of_det_mem_nonZeroDivisors hdetT.mem_nonZeroDivisors
  exact hc (hinj ((transpose_mulVec_rankOneConservationCorrection hc A).trans
    (mulVec_zero _).symm))

/-- For `c ≠ 0`, `0` is an eigenvalue of `(rankOneConservationCorrection c A)ᵀ.toLin'` (with
eigenvector `c`). -/
theorem hasEigenvalue_transpose_rankOneConservationCorrection_zero {c : ι → ℝ} (hc : c ≠ 0)
    (A : Matrix ι ι ℝ) :
    Module.End.HasEigenvalue (rankOneConservationCorrection c A)ᵀ.toLin' 0 := by
  refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hc⟩
  rw [Module.End.mem_eigenspace_iff, zero_smul, toLin'_apply]
  exact transpose_mulVec_rankOneConservationCorrection hc A

/-- For `c ≠ 0`, `0` is an eigenvalue of `(rankOneConservationCorrection c A).toLin'`. -/
theorem hasEigenvalue_rankOneConservationCorrection_zero {c : ι → ℝ} (hc : c ≠ 0)
    (A : Matrix ι ι ℝ) :
    Module.End.HasEigenvalue (rankOneConservationCorrection c A).toLin' 0 := by
  let B : Matrix ι ι ℝ := rankOneConservationCorrection c A
  rw [Module.End.hasEigenvalue_iff, Module.End.eigenspace_zero]
  intro hker
  have hker_mulVec : LinearMap.ker B.mulVecLin = ⊥ := by
    ext x
    simpa only [Submodule.mem_bot, LinearMap.mem_ker, toLin'_apply, mulVecLin_apply] using
      (Submodule.ext_iff.mp hker x)
  have hdimB := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  rw [hker_mulVec, finrank_bot, add_zero, ← Matrix.rank] at hdimB
  have hdimBT := LinearMap.finrank_range_add_finrank_ker Bᵀ.mulVecLin
  rw [← Matrix.rank, rank_transpose, hdimB] at hdimBT
  have hkerBT_zero : Module.finrank ℝ (LinearMap.ker Bᵀ.mulVecLin) = 0 := by
    have hcard : Module.finrank ℝ (ι → ℝ) = Fintype.card ι := Module.finrank_fintype_fun_eq_card ℝ
    omega
  rw [Submodule.finrank_eq_zero] at hkerBT_zero
  have hc_ker : c ∈ LinearMap.ker Bᵀ.mulVecLin := by
    rw [LinearMap.mem_ker, mulVecLin_apply]
    exact transpose_mulVec_rankOneConservationCorrection hc A
  rw [hkerBT_zero, Submodule.mem_bot] at hc_ker
  exact hc hc_ker

omit [DecidableEq ι] in
/-- Any `A`-invariant direction `v ∈ ker(cᵀ)` (`c ⬝ᵥ v = 0`) with `A *ᵥ v = μ • v` satisfies
`rankOneConservationCorrection c A *ᵥ v = μ • v`. -/
theorem rankOneConservationCorrection_mulVec_of_mulVec_eq_smul {c v : ι → ℝ}
    (A : Matrix ι ι ℝ) (μ : ℝ) (hv : A *ᵥ v = μ • v) (hcv : c ⬝ᵥ v = 0) :
    rankOneConservationCorrection c A *ᵥ v = μ • v := by
  rw [rankOneConservationCorrection_def, sub_mulVec, hv, smul_mulVec, ← mulVec_mulVec, hv,
    vecMulVec_mulVec, dotProduct_smul, hcv, smul_zero, MulOpposite.op_zero, zero_smul,
    smul_zero, sub_zero]

/-- Any eigenvector `v` of `A.toLin'` lying in `ker(cᵀ)` (`c ⬝ᵥ v = 0`) remains an eigenvector
of `(rankOneConservationCorrection c A).toLin'` with the same eigenvalue `μ`. -/
theorem hasEigenvector_rankOneConservationCorrection_of_dotProduct_eq_zero {c v : ι → ℝ}
    (A : Matrix ι ι ℝ) {μ : ℝ} (hv : Module.End.HasEigenvector A.toLin' μ v)
    (hcv : c ⬝ᵥ v = 0) :
    Module.End.HasEigenvector (rankOneConservationCorrection c A).toLin' μ v := by
  refine ⟨?_, hv.2⟩
  rw [Module.End.mem_eigenspace_iff, toLin'_apply]
  have hv' : A *ᵥ v = μ • v := by
    simpa only [Module.End.mem_eigenspace_iff, toLin'_apply] using hv.1
  exact rankOneConservationCorrection_mulVec_of_mulVec_eq_smul A μ hv' hcv

/-- Any eigenvalue `μ` of `A.toLin'` admitting an eigenvector `v ∈ ker(cᵀ)` (`c ⬝ᵥ v = 0`)
remains an eigenvalue of `(rankOneConservationCorrection c A).toLin'`. -/
theorem hasEigenvalue_rankOneConservationCorrection_of_dotProduct_eq_zero {c v : ι → ℝ}
    (A : Matrix ι ι ℝ) {μ : ℝ} (hv : Module.End.HasEigenvector A.toLin' μ v)
    (hcv : c ⬝ᵥ v = 0) :
    Module.End.HasEigenvalue (rankOneConservationCorrection c A).toLin' μ :=
  Module.End.hasEigenvalue_of_hasEigenvector
    (hasEigenvector_rankOneConservationCorrection_of_dotProduct_eq_zero A hv hcv)

end SpectralProperties

section AllOnesCentering

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Row-sum mean-centering formula for the all-ones conservation vector `c = 1`: applying
`rankOneConservationCorrection (Function.const ι 1) A` to the all-ones vector subtracts the uniform
average row sum `(1 ⬝ᵥ (A *ᵥ 1)) / |ι|` from every entry of `A *ᵥ 1`. -/
theorem rankOneConservationCorrection_ones_mulVec (A : Matrix ι ι ℝ) :
    rankOneConservationCorrection (Function.const ι (1 : ℝ)) A *ᵥ Function.const ι 1 =
      A *ᵥ Function.const ι 1 -
        ((Function.const ι 1 ⬝ᵥ (A *ᵥ Function.const ι 1)) / Fintype.card ι) •
          Function.const ι 1 := by
  have hcard_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hnorm_sq : ‖WithLp.toLp 2 (Function.const ι (1 : ℝ))‖ ^ 2 = Fintype.card ι := by
    rw [norm_toLp_two_sq, dotProduct]
    simp
  rw [rankOneConservationCorrection_eq_sub_vecMulVec, sub_mulVec, smul_mulVec,
    vecMulVec_mulVec, op_smul_eq_smul, smul_smul, hnorm_sq, ← dotProduct_mulVec]
  congr 2
  field_simp [hcard_ne]

/-- For the all-ones conservation vector `c = 1` on a nonempty finite index type `ι`, the row sums
`rankOneConservationCorrection 1 A *ᵥ 1` sum to zero (`1 ⬝ᵥ (A⋆ *ᵥ 1) = 0`). -/
theorem ones_dotProduct_rankOneConservationCorrection_ones_mulVec (A : Matrix ι ι ℝ) :
    Function.const ι (1 : ℝ) ⬝ᵥ
      (rankOneConservationCorrection (Function.const ι (1 : ℝ)) A *ᵥ Function.const ι 1) = 0 := by
  have hc : Function.const ι (1 : ℝ) ≠ 0 := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    intro h
    have hi := congrFun h i₀
    simp at hi
  rw [dotProduct_mulVec, vecMul_rankOneConservationCorrection hc, zero_dotProduct]

end AllOnesCentering

/-! ### 4. Non-vacuity witness -/

section NonVacuity

/-- Unconditional non-vacuity witness on `Fin 3` (`Nontrivial (Fin 3)`): for the all-ones
conservation vector `c = 1` and a non-conservative `3 × 3` matrix `A`,
`rankOneConservationCorrection c A` enforces exact conservation `c ᵥ* A⋆ = 0` via a genuine
rank-one correction `(A⋆ - A).rank = 1`. -/
theorem rankOne_conservation_nonvacuity_witness :
    Nontrivial (Fin 3) ∧
      ∃ (c : Fin 3 → ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ),
        c ≠ 0 ∧
        c ᵥ* A ≠ 0 ∧
        c ᵥ* rankOneConservationCorrection c A = 0 ∧
        (rankOneConservationCorrection c A - A).rank = 1 := by
  let c : Fin 3 → ℝ := Function.const (Fin 3) 1
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.single 0 0 1
  have hc : c ≠ 0 := fun h ↦ by simpa [c] using congrFun h 0
  have hA : c ᵥ* A ≠ 0 := fun h ↦ by
    simpa [c, A, vecMul, dotProduct, Fin.sum_univ_three] using congrFun h 0
  exact ⟨inferInstance, c, A, hc, hA, vecMul_rankOneConservationCorrection hc A,
    (rank_rankOneConservationCorrection_sub_eq_one_iff hc A).mpr hA⟩

end NonVacuity

end Papers.arxiv_2512_22084
