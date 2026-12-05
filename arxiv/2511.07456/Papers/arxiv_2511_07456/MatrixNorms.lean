module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilijas Farah, "Games in the matrix:
   Director's cut", arXiv:2511.07456 (v1), https://arxiv.org/abs/2511.07456v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Lp.Matrix
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace

import PaperLib.Analysis.Matrix.HermitianSpectralCount
import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import Mathlib.Analysis.CStarAlgebra.Hom
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Matrix Norms, Partial Isometries, Spectral Stability, and Traceless Commutators

Foundations and spectral/norm prerequisites from Section 2 (plus the traceless commutator
decomposition used in Section 4) of Ilijas Farah, *"Games in the matrix: Director's cut"*
(`arXiv:2511.07456v1`).

## Main declarations

- **Plane examples & linear maps vs. matrices**: `projLineXY`, `isStarProjection_projLineXY`,
  `rotMatrix`, `rotMatrix_conjTranspose`, `rotMatrix_mem_unitaryGroup`, `linearMapMatrixEquiv`,
  `linearMap_eq_mulVec_and_comp`.
- **Operator & normalized Hilbert--Schmidt norms**: `opNorm`, `opNorm_eq_cstarMatrix`, `hsNorm`,
  `hsNorm_one`, `opNorm_one`, `hsNorm_le_opNorm`, `hsNorm_star`, `hsNorm_add_le`, `hsNorm_smul`,
  `hsNorm_mul_left_le`, `hsNorm_mul_right_le`, `hsNorm_eq_sqrt_re_normalizedTrace`,
  `hsNorm_eq_sqrt_sum`, `singleEntry_opNorm`, `singleEntry_hsNorm`, `singleEntry_m_witness`,
  `singleEntry_sqrt_witness`.
- **Projections & partial isometries**: `isStarProjection_mul_conjTranspose_iff`,
  `rank_conjTranspose_mul_self_eq`, `partialIsometryWitness2`, `partialIsometryWitness2_spec`,
  `exists_partialIsometry_sum_eq_one_iff`.
- **Spectral projection stability & divisibility obstructions**: `spectralProjGt`,
  `isStarProjection_spectralProjGt`, `spectralProjGt_rank`, `opNorm_sub_spectralProjGt_lt`,
  `opNorm_sub_spectralProjGt_of_idem_err`, `rank_spectralProjGt_conjTranspose_mul_self`,
  `rank_eq_of_isStarProjection_opNorm_sub_lt_one`, `odd_dim_partialIsometry_obstruction`,
  `odd_dim_partialIsometry_obstruction_fifth`, `line348_quarter_counterexample`,
  `not_dvd_partialIsometry_obstruction`.
- **Traceless commutator decomposition**: `exists_commutator_of_isHermitian_trace_eq_zero`,
  `exists_commutator_sum_of_trace_eq_zero`.

## Source correspondence

Corresponds to `games-in-the-matrix.tex` lines 182--375
(`arXiv:2511.07456v1`), including Fig. 1, the linear-map
to matrix lemma (line 278), normalized Hilbert--Schmidt and operator norms (lines 297--316),
projections and partial isometries (line 334), spectral stability for `\label{T.evenodd}` and
`k`-divisibility (lines 337--374), and the two-commutator decomposition for traceless matrices.
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix ComplexOrder

namespace Papers.arxiv_2511_07456

/-! ### 1. Plane Examples and Linear Maps vs. Matrices -/

section PlaneExamples

/-- Orthogonal projection matrix onto the line `x = y` in `ℂ²`. -/
@[expose] def projLineXY : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun _ _ : Fin 2 ↦ (1 / 2 : ℂ)

/-- Unfolded formula for `projLineXY`. -/
theorem projLineXY_def : projLineXY = Matrix.of fun _ _ : Fin 2 ↦ (1 / 2 : ℂ) := rfl

@[simp, grind =]
theorem projLineXY_apply (i j : Fin 2) : projLineXY i j = (1 / 2 : ℂ) := rfl

/-- Action of `projLineXY` on a vector `v : Fin 2 → ℂ`. -/
theorem projLineXY_mulVec (v : Fin 2 → ℂ) : projLineXY *ᵥ v = fun _ ↦ (v 0 + v 1) / 2 := by
  ext i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

/-- `projLineXY` is a star projection (self-adjoint and idempotent). -/
theorem isStarProjection_projLineXY : IsStarProjection projLineXY := by
  refine ⟨?_, ?_⟩
  · change projLineXY * projLineXY = projLineXY
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  · change projLineXYᴴ = projLineXY
    ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Rotation matrix by real angle `α` in the plane. -/
@[expose] def rotMatrix (α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then if j = 0 then (Real.cos α : ℂ) else -(Real.sin α : ℂ)
    else if j = 0 then (Real.sin α : ℂ) else (Real.cos α : ℂ)

/-- Unfolded formula for `rotMatrix`. -/
theorem rotMatrix_def (α : ℝ) :
    rotMatrix α = Matrix.of fun i j : Fin 2 ↦
      if i = 0 then if j = 0 then (Real.cos α : ℂ) else -(Real.sin α : ℂ)
      else if j = 0 then (Real.sin α : ℂ) else (Real.cos α : ℂ) := rfl

/-- The adjoint of `rotMatrix α` is `rotMatrix (-α)`. -/
@[simp, grind =]
theorem rotMatrix_conjTranspose (α : ℝ) : (rotMatrix α)ᴴ = rotMatrix (-α) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotMatrix_def, Real.cos_neg, Real.sin_neg,
    -Complex.ofReal_cos, -Complex.ofReal_sin, Complex.conj_ofReal]

/-- Every plane rotation matrix `rotMatrix α` is unitary. -/
theorem rotMatrix_mem_unitaryGroup (α : ℝ) : rotMatrix α ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']; ext i j
  have hsc : (Real.cos α : ℂ) ^ 2 + (Real.sin α : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq α
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, rotMatrix_def,
    -Complex.ofReal_cos, -Complex.ofReal_sin, Complex.conj_ofReal]
  · linear_combination hsc
  · ring
  · ring
  · linear_combination hsc
end PlaneExamples
section LinearMapMatrix

/-- Algebra equivalence identifying complex linear endomorphisms of `EuclideanSpace ℂ (Fin m)`
with `m × m` complex matrices, sending composition to matrix multiplication. -/
@[expose] def linearMapMatrixEquiv (m : ℕ) :
    (EuclideanSpace ℂ (Fin m) →ₗ[ℂ] EuclideanSpace ℂ (Fin m)) ≃ₐ[ℂ] Matrix (Fin m) (Fin m) ℂ :=
  (Matrix.toLpLinAlgEquiv 2 (n := Fin m) (R := ℂ)).symm

@[simp, grind =]
theorem linearMapMatrixEquiv_apply {m : ℕ}
    (T : EuclideanSpace ℂ (Fin m) →ₗ[ℂ] EuclideanSpace ℂ (Fin m)) :
    linearMapMatrixEquiv m T = Matrix.toEuclideanLin.symm T := rfl

@[simp, grind =]
theorem linearMapMatrixEquiv_symm_apply {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    (linearMapMatrixEquiv m).symm A = Matrix.toEuclideanLin A := rfl

/-- **Linear transformations vs. matrices**: every linear endomorphism of `ℂ^m` is uniquely
implemented via `Matrix.toEuclideanLin`, and matrix multiplication corresponds to composition. -/
theorem linearMap_eq_mulVec_and_comp (m : ℕ) :
    (∀ T : EuclideanSpace ℂ (Fin m) →ₗ[ℂ] EuclideanSpace ℂ (Fin m),
      ∃! A : Matrix (Fin m) (Fin m) ℂ, T = Matrix.toEuclideanLin A ∧
        ∀ x : EuclideanSpace ℂ (Fin m), (T x).ofLp = A *ᵥ x.ofLp) ∧
    (∀ A B : Matrix (Fin m) (Fin m) ℂ,
      Matrix.toEuclideanLin (A * B) =
        (Matrix.toEuclideanLin A).comp (Matrix.toEuclideanLin B) ∧
      Matrix.toLin' (A * B) = (Matrix.toLin' A).comp (Matrix.toLin' B)) ∧
    (∀ T S : (Fin m → ℂ) →ₗ[ℂ] (Fin m → ℂ),
      LinearMap.toMatrix' (T.comp S) = LinearMap.toMatrix' T * LinearMap.toMatrix' S) := by
  refine ⟨fun T ↦ ⟨Matrix.toEuclideanLin.symm T, ?_, ?_⟩, fun A B ↦ ⟨?_, ?_⟩, fun T S ↦ ?_⟩
  · refine ⟨(Matrix.toEuclideanLin.apply_symm_apply T).symm, fun x ↦ ?_⟩
    change (T x).ofLp = (Matrix.toEuclideanLin (Matrix.toEuclideanLin.symm T) x).ofLp
    rw [Matrix.toEuclideanLin.apply_symm_apply]
  · rintro A ⟨rfl, _⟩; exact (Matrix.toEuclideanLin.symm_apply_apply A).symm
  · exact Matrix.toLpLin_mul_same 2 A B
  · exact Matrix.toLin'_mul A B
  · exact LinearMap.toMatrix'_comp T S

end LinearMapMatrix

/-! ### 2. Operator Norm and Normalized Hilbert--Schmidt Norm -/

section Norms

/-- Euclidean operator norm `‖A‖_OP` on `Matrix (Fin m) (Fin m) ℂ`. -/
@[expose] def opNorm {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) : ℝ :=
  @Norm.norm (Matrix (Fin m) (Fin m) ℂ) Matrix.instL2OpNormedAddCommGroup.toNorm A

/-- Definitional formula for `opNorm`. -/
theorem opNorm_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    opNorm A = @Norm.norm (Matrix (Fin m) (Fin m) ℂ) Matrix.instL2OpNormedAddCommGroup.toNorm A :=
  rfl

/-- `opNorm` coincides with the C⋆-algebra norm on `CStarMatrix (Fin m) (Fin m) ℂ`. -/
theorem opNorm_eq_cstarMatrix {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    opNorm A = ‖CStarMatrix.ofMatrix A‖ := by
  open scoped Matrix.Norms.L2Operator in
  exact (NonUnitalStarAlgHom.norm_map
    (CStarMatrix.ofMatrixStarAlgEquiv (n := Fin m) (A := ℂ)) (EquivLike.injective _) A).symm

/-- Normalized Hilbert--Schmidt norm `‖A‖_HS = ‖A‖_F / √m` on `Matrix (Fin m) (Fin m) ℂ`. -/
@[expose] def hsNorm {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) : ℝ :=
  @Norm.norm (Matrix (Fin m) (Fin m) ℂ)
    Matrix.frobeniusSeminormedAddCommGroup.toNorm A / Real.sqrt (m : ℝ)

/-- Definitional formula for `hsNorm`. -/
theorem hsNorm_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    hsNorm A = @Norm.norm (Matrix (Fin m) (Fin m) ℂ)
      Matrix.frobeniusSeminormedAddCommGroup.toNorm A / Real.sqrt (m : ℝ) := rfl

section L2OpHelpers
open scoped Matrix.Norms.L2Operator
variable {m : ℕ}
private lemma opNorm_nonneg (A : Matrix (Fin m) (Fin m) ℂ) : 0 ≤ opNorm A := norm_nonneg A
private lemma opNorm_neg (A : Matrix (Fin m) (Fin m) ℂ) : opNorm (-A) = opNorm A := norm_neg A
private lemma opNorm_add_le (A B : Matrix (Fin m) (Fin m) ℂ) :
    opNorm (A + B) ≤ opNorm A + opNorm B := norm_add_le A B
private lemma opNorm_smul (c : ℂ) (A : Matrix (Fin m) (Fin m) ℂ) :
    opNorm (c • A) = ‖c‖ * opNorm A := norm_smul c A
private lemma opNorm_mul_le (A B : Matrix (Fin m) (Fin m) ℂ) :
    opNorm (A * B) ≤ opNorm A * opNorm B := Matrix.l2_opNorm_mul A B
private lemma opNorm_conjTranspose (A : Matrix (Fin m) (Fin m) ℂ) :
    opNorm Aᴴ = opNorm A := Matrix.l2_opNorm_conjTranspose A
private lemma opNorm_conjTranspose_mul_self (A : Matrix (Fin m) (Fin m) ℂ) :
    opNorm (Aᴴ * A) = opNorm A * opNorm A := Matrix.l2_opNorm_conjTranspose_mul_self A
private lemma opNorm_diagonal (v : Fin m → ℂ) :
    opNorm (Matrix.diagonal v) = ‖v‖ := Matrix.l2_opNorm_diagonal v
private lemma opNorm_unitary_conj (U : Matrix.unitaryGroup (Fin m) ℂ)
    (A : Matrix (Fin m) (Fin m) ℂ) :
    opNorm ((U : Matrix (Fin m) (Fin m) ℂ) * A * (U : Matrix (Fin m) (Fin m) ℂ)ᴴ) = opNorm A :=
  Matrix.l2_opNorm_unitary_conj U A
private lemma opNorm_mulVec_le (A : Matrix (Fin m) (Fin m) ℂ) (x : EuclideanSpace ℂ (Fin m)) :
    ‖A.toEuclideanLin x‖ ≤ opNorm A * ‖x‖ := Matrix.l2_opNorm_mulVec A x
end L2OpHelpers

/-- For `0 < m`, `opNorm (1 : Matrix (Fin m) (Fin m) ℂ) = 1`. -/
@[simp]
theorem opNorm_one {m : ℕ} (hm : 0 < m) : opNorm (1 : Matrix (Fin m) (Fin m) ℂ) = 1 := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  open scoped Matrix.Norms.L2Operator in exact Matrix.l2_opNorm_one (𝕜 := ℂ) (n := Fin m)

/-- For `0 < m`, `hsNorm (1 : Matrix (Fin m) (Fin m) ℂ) = 1`. -/
@[simp]
theorem hsNorm_one {m : ℕ} (hm : 0 < m) : hsNorm (1 : Matrix (Fin m) (Fin m) ℂ) = 1 := by
  have hm_pos : (0 : ℝ) < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  open scoped Matrix.Norms.Frobenius in
  rw [hsNorm_def, Matrix.frobenius_norm_one, Fintype.card_fin, div_self hm_pos.ne']

/-- The normalized Hilbert--Schmidt norm never exceeds the operator norm. -/
theorem hsNorm_le_opNorm {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) : hsNorm A ≤ opNorm A := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [hsNorm_def, opNorm_nonneg A]
  · have hsqrt : (0 : ℝ) < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
    open scoped Matrix.Norms.Frobenius in
    have hle : ‖A‖ ≤ Real.sqrt (m : ℝ) * opNorm A := by
      simpa [opNorm_def, Fintype.card_fin] using
        Matrix.frobenius_norm_le_sqrt_card_mul_l2_opNorm A
    rw [hsNorm_def, div_le_iff₀ hsqrt, mul_comm]; exact hle

/-- Conjugate transposition preserves `hsNorm`. -/
@[simp]
theorem hsNorm_star {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) : hsNorm Aᴴ = hsNorm A := by
  open scoped Matrix.Norms.Frobenius in
  rw [hsNorm_def, hsNorm_def, Matrix.frobenius_norm_conjTranspose]

/-- Triangle inequality for `hsNorm`. -/
theorem hsNorm_add_le {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ) :
    hsNorm (A + B) ≤ hsNorm A + hsNorm B := by
  open scoped Matrix.Norms.Frobenius in
  rw [hsNorm_def, hsNorm_def, hsNorm_def, ← add_div]
  exact div_le_div_of_nonneg_right (norm_add_le A B) (Real.sqrt_nonneg _)

/-- Entrywise sum formula: `hsNorm A = √(m⁻¹ * ∑ i j, ‖A i j‖ ^ 2)`. -/
theorem hsNorm_eq_sqrt_sum {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    hsNorm A = Real.sqrt ((m : ℝ)⁻¹ * ∑ i : Fin m, ∑ j : Fin m, ‖A i j‖ ^ 2) := by
  rcases Nat.eq_zero_or_pos m with rfl | _
  · simp [hsNorm_def]
  · open scoped Matrix.Norms.Frobenius in
    have hsum : ‖A‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin m, ‖A i j‖ ^ 2 := by
      rw [Matrix.frobenius_norm_sq_eq_sum_normSq]; simp_rw [Complex.normSq_eq_norm_sq]
    open scoped Matrix.Norms.Frobenius in
    rw [hsNorm_def, div_eq_mul_inv, ← Real.sqrt_inv, ← Real.sqrt_sq (norm_nonneg A),
      ← Real.sqrt_mul (sq_nonneg _), hsum, mul_comm]

/-- Homogeneity of `hsNorm` under complex scalar multiplication. -/
@[simp]
theorem hsNorm_smul {m : ℕ} (c : ℂ) (A : Matrix (Fin m) (Fin m) ℂ) :
    hsNorm (c • A) = ‖c‖ * hsNorm A := by
  rw [hsNorm_eq_sqrt_sum, hsNorm_eq_sqrt_sum]
  simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
  rw [mul_left_comm, Real.sqrt_mul (sq_nonneg ‖c‖), Real.sqrt_sq (norm_nonneg c)]

/-- Left operator-norm submultiplicativity for `hsNorm`: `hsNorm (A * B) ≤ opNorm A * hsNorm B`. -/
theorem hsNorm_mul_left_le {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ) :
    hsNorm (A * B) ≤ opNorm A * hsNorm B := by
  open scoped Matrix.Norms.Frobenius in
  have hcol : ∀ j : Fin m, ∑ i : Fin m, ‖(A * B) i j‖ ^ 2 ≤
      opNorm A ^ 2 * ∑ k : Fin m, ‖B k j‖ ^ 2 := fun j ↦ by
    let col : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 (fun k ↦ B k j)
    have h1 : ∑ i : Fin m, ‖(A * B) i j‖ ^ 2 = ‖A.toEuclideanLin col‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [col, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]
    have h2 : ∑ k : Fin m, ‖B k j‖ ^ 2 = ‖col‖ ^ 2 := (EuclideanSpace.norm_sq_eq col).symm
    rw [h1, h2, ← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (opNorm_mulVec_le A col) 2
  open scoped Matrix.Norms.Frobenius in
  have hfrob : ‖A * B‖ ^ 2 ≤ (opNorm A * ‖B‖) ^ 2 := by
    rw [mul_pow, Matrix.frobenius_norm_sq_eq_sum_normSq, Matrix.frobenius_norm_sq_eq_sum_normSq]
    simp_rw [Complex.normSq_eq_norm_sq]
    rw [Finset.sum_comm, Finset.sum_comm (f := fun i j ↦ ‖B i j‖ ^ 2), Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ hcol j
  open scoped Matrix.Norms.Frobenius in
  have hfrob_le : ‖A * B‖ ≤ opNorm A * ‖B‖ :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (opNorm_nonneg A) (norm_nonneg _))).mp hfrob
  rw [hsNorm_def, hsNorm_def, mul_div_assoc']
  exact div_le_div_of_nonneg_right hfrob_le (Real.sqrt_nonneg _)

/-- Right operator-norm submultiplicativity for `hsNorm`: `hsNorm (A * B) ≤ hsNorm A * opNorm B`. -/
theorem hsNorm_mul_right_le {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ) :
    hsNorm (A * B) ≤ hsNorm A * opNorm B := by
  calc hsNorm (A * B) = hsNorm ((A * B)ᴴ) := (hsNorm_star (A * B)).symm
    _ = hsNorm (Bᴴ * Aᴴ) := by rw [Matrix.conjTranspose_mul]
    _ ≤ opNorm Bᴴ * hsNorm Aᴴ := hsNorm_mul_left_le Bᴴ Aᴴ
    _ = hsNorm A * opNorm B := by rw [opNorm_conjTranspose, hsNorm_star, mul_comm]

/-- Normalized trace formula: `hsNorm A = √(m⁻¹ * Re tr(Aᴴ * A))`. -/
theorem hsNorm_eq_sqrt_re_normalizedTrace {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    hsNorm A = Real.sqrt ((m : ℝ)⁻¹ * (Aᴴ * A).trace.re) := by
  rcases Nat.eq_zero_or_pos m with rfl | _
  · simp [hsNorm_def]
  · open scoped Matrix.Norms.Frobenius in
    have htr : ‖A‖ ^ 2 = (Aᴴ * A).trace.re := by
      have hc := (Matrix.frobenius_inner_eq_trace_conjTranspose_mul A A).symm
      rw [← RCLike.re_to_complex, congrArg RCLike.re hc, ← norm_sq_eq_re_inner (𝕜 := ℂ)]
    open scoped Matrix.Norms.Frobenius in
    rw [hsNorm_def, div_eq_mul_inv, ← Real.sqrt_inv, ← Real.sqrt_sq (norm_nonneg A),
      ← Real.sqrt_mul (sq_nonneg _), htr, mul_comm]

/-- Operator norm of a single-entry matrix `Matrix.single i₀ j₀ c` equals `‖c‖`. -/
theorem singleEntry_opNorm {m : ℕ} {i₀ j₀ : Fin m} (c : ℂ) :
    opNorm (Matrix.single i₀ j₀ c) = ‖c‖ := by
  open scoped Matrix.Norms.L2Operator in
  refine le_antisymm ?_ (by
    rw [opNorm_def]
    simpa only [Matrix.single_apply, ↓reduceIte, and_self] using
      Matrix.norm_apply_le_l2_opNorm (Matrix.single i₀ j₀ c) i₀ j₀)
  open scoped Matrix.Norms.L2Operator in
  refine (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ) (Matrix.single i₀ j₀ c)).opNorm_le_bound
    (norm_nonneg c) fun x ↦ (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Matrix.single_apply]
  have hrow : ∀ i : Fin m,
      ‖∑ j : Fin m, (if i₀ = i ∧ j₀ = j then c else 0) * x j‖ ^ 2 =
        if i₀ = i then ‖c‖ ^ 2 * ‖x j₀‖ ^ 2 else 0 := fun i ↦ by
    by_cases hi : i₀ = i <;> simp [hi, mul_pow]
  simp only [hrow, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖x j‖) (Finset.mem_univ j₀)) (sq_nonneg ‖c‖)

/-- Normalized Hilbert--Schmidt norm of `Matrix.single i₀ j₀ c` equals `‖c‖ / √m`. -/
theorem singleEntry_hsNorm {m : ℕ} {i₀ j₀ : Fin m} (c : ℂ) :
    hsNorm (Matrix.single i₀ j₀ c) = ‖c‖ / Real.sqrt (m : ℝ) := by
  rw [hsNorm_eq_sqrt_sum]
  have hsum : ∑ i : Fin m, ∑ j : Fin m, ‖(Matrix.single i₀ j₀ c) i j‖ ^ 2 = ‖c‖ ^ 2 := by
    rw [Finset.sum_eq_single i₀]
    · rw [Finset.sum_eq_single j₀]
      · simp
      · intro j _ hj; simp [hj.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro i _ hi; refine Finset.sum_eq_zero fun j _ ↦ ?_; simp [hi.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hsum, Real.sqrt_mul (inv_nonneg.mpr (Nat.cast_nonneg m)), Real.sqrt_inv,
    Real.sqrt_sq (norm_nonneg c), div_eq_mul_inv, mul_comm]

/-- Single-entry separation witness with entry `m`: `opNorm = m` and `hsNorm = √m` (disproving
the literal claim `hsNorm = 1` when `2 ≤ m`). -/
theorem singleEntry_m_witness {m : ℕ} (hm : 0 < m) :
    let a : Matrix (Fin m) (Fin m) ℂ := Matrix.single ⟨0, hm⟩ ⟨0, hm⟩ (m : ℂ)
    hsNorm a = Real.sqrt (m : ℝ) ∧ opNorm a = (m : ℝ) ∧ (2 ≤ m → hsNorm a ≠ 1) := by
  intro a
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hhs : hsNorm a = Real.sqrt (m : ℝ) := by
    rw [singleEntry_hsNorm, Complex.norm_natCast, div_eq_iff (Real.sqrt_ne_zero'.mpr hmpos),
      Real.mul_self_sqrt hmpos.le]
  refine ⟨hhs, by rw [singleEntry_opNorm, Complex.norm_natCast], fun hm2 h1 ↦ ?_⟩
  have hsq := congrArg (· ^ 2) (hhs ▸ h1)
  rw [Real.sq_sqrt hmpos.le, one_pow] at hsq
  have hm2' : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm2
  linarith

/-- Sharp single-entry separation witness with entry `√m`: `hsNorm = 1` and `opNorm = √m`. -/
theorem singleEntry_sqrt_witness {m : ℕ} (hm : 0 < m) :
    let a : Matrix (Fin m) (Fin m) ℂ :=
      Matrix.single ⟨0, hm⟩ ⟨0, hm⟩ ((Real.sqrt (m : ℝ) : ℝ) : ℂ)
    hsNorm a = 1 ∧ opNorm a = Real.sqrt (m : ℝ) := by
  intro a
  have hsqrt : (0 : ℝ) < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  have hnorm : ‖((Real.sqrt (m : ℝ) : ℝ) : ℂ)‖ = Real.sqrt (m : ℝ) := by
    rw [Complex.norm_real, Real.norm_of_nonneg hsqrt.le]
  exact ⟨by rw [singleEntry_hsNorm, hnorm, div_self hsqrt.ne'],
    by rw [singleEntry_opNorm, hnorm]⟩

end Norms

/-! ### 3. Projections and Partial Isometries -/

section PartialIsometries

private lemma isStarProjection_mul_conjTranspose_of {m : ℕ} {v : Matrix (Fin m) (Fin m) ℂ}
    (hv : IsStarProjection (vᴴ * v)) : IsStarProjection (v * vᴴ) := by
  let p := vᴴ * v
  have hpH : pᴴ = p := hv.isHermitian.eq
  have hp2 : p * p = p := hv.isIdempotentElem.eq
  have hw0 : (v * (1 - p))ᴴ * (v * (1 - p)) = 0 := by
    calc (v * (1 - p))ᴴ * (v * (1 - p))
        = (1 - p)ᴴ * p * (1 - p) := by simp [p, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (p - p * p) * (1 - p) := by rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hpH,
          Matrix.sub_mul, Matrix.one_mul]
      _ = 0 := by rw [hp2, sub_self, Matrix.zero_mul]
  have hvp : v * p = v := by
    open scoped Matrix.Norms.L2Operator in
    have hop : opNorm (v * (1 - p)) * opNorm (v * (1 - p)) = 0 := by
      rw [← opNorm_conjTranspose_mul_self, hw0, opNorm_def]
      exact norm_zero (E := Matrix (Fin m) (Fin m) ℂ)
    open scoped Matrix.Norms.L2Operator in
    rw [opNorm_def] at hop
    have hzero : v * (1 - p) = 0 := norm_eq_zero.mp (mul_self_eq_zero.mp hop)
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hzero; exact hzero.symm
  refine ⟨?_, ?_⟩
  · change (v * vᴴ) * (v * vᴴ) = v * vᴴ
    calc (v * vᴴ) * (v * vᴴ) = (v * p) * vᴴ := by simp only [p, Matrix.mul_assoc]
      _ = v * vᴴ := by rw [hvp]
  · change (v * vᴴ)ᴴ = v * vᴴ; simp [Matrix.conjTranspose_mul]

/-- `v` is a partial isometry (`vᴴ * v` is a star projection) if and only if `v * vᴴ` is a star
projection. -/
theorem isStarProjection_mul_conjTranspose_iff {m : ℕ} (v : Matrix (Fin m) (Fin m) ℂ) :
    IsStarProjection (vᴴ * v) ↔ IsStarProjection (v * vᴴ) :=
  ⟨isStarProjection_mul_conjTranspose_of, fun h ↦ by
    simpa [Matrix.conjTranspose_conjTranspose] using
      isStarProjection_mul_conjTranspose_of (v := vᴴ) (by simpa using h)⟩

/-- The initial and final projections `vᴴ * v` and `v * vᴴ` of a partial isometry have equal
rank. -/
theorem rank_conjTranspose_mul_self_eq {m : ℕ} {v : Matrix (Fin m) (Fin m) ℂ}
    (hv : IsStarProjection (vᴴ * v)) : (vᴴ * v).rank = (v * vᴴ).rank := by
  have hv' := (isStarProjection_mul_conjTranspose_iff v).mp hv
  have h1 := Matrix.isStarProjection_trace_eq_rank hv
  rw [Matrix.trace_mul_comm, Matrix.isStarProjection_trace_eq_rank hv'] at h1
  exact (Nat.cast_injective h1).symm

/-- Explicit `2 × 2` upper-shift partial isometry `![![0, 1], ![0, 0]]`. -/
def partialIsometryWitness2 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 1 else 0

/-- `partialIsometryWitness2` is a partial isometry with `vᴴ * v` and `v * vᴴ` rank-1 projections
summing to `1`. -/
theorem partialIsometryWitness2_spec :
    let v := partialIsometryWitness2
    IsStarProjection (vᴴ * v) ∧ IsStarProjection (v * vᴴ) ∧
      (vᴴ * v).rank = 1 ∧ (v * vᴴ).rank = 1 ∧ vᴴ * v + v * vᴴ = 1 := by
  intro v
  have hvv : vᴴ * v = Matrix.diagonal ![0, (1 : ℂ)] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [v, partialIsometryWitness2, Matrix.mul_apply]
  have hvv' : v * vᴴ = Matrix.diagonal ![(1 : ℂ), 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [v, partialIsometryWitness2, Matrix.mul_apply]
  have hp : IsStarProjection (vᴴ * v) := by
    refine ⟨?_, ?_⟩
    · change (vᴴ * v) * (vᴴ * v) = vᴴ * v
      rw [hvv, Matrix.diagonal_mul_diagonal]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    · change (vᴴ * v)ᴴ = vᴴ * v; rw [hvv]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hrp : (vᴴ * v).rank = 1 := by
    have htr := Matrix.isStarProjection_trace_eq_rank hp
    have htr' : ((vᴴ * v).rank : ℂ) = ((1 : ℕ) : ℂ) := by
      rw [← htr, hvv, Matrix.trace_diagonal, Fin.sum_univ_two]; norm_num
    exact Nat.cast_injective htr'
  have hsum : vᴴ * v + v * vᴴ = 1 := by
    rw [hvv, hvv']; ext i j; fin_cases i <;> fin_cases j <;> simp
  exact ⟨hp, (isStarProjection_mul_conjTranspose_iff v).mp hp, hrp,
    (rank_conjTranspose_mul_self_eq hp).symm.trans hrp, hsum⟩

/-- A partial isometry `v ∈ M_m(ℂ)` satisfying `vᴴ * v + v * vᴴ = 1` exists if and only if
`m` is even. -/
theorem exists_partialIsometry_sum_eq_one_iff (m : ℕ) :
    (∃ v : Matrix (Fin m) (Fin m) ℂ, IsStarProjection (vᴴ * v) ∧ vᴴ * v + v * vᴴ = 1) ↔
      Even m := by
  constructor
  · rintro ⟨v, hv, hsum⟩
    have hv' := (isStarProjection_mul_conjTranspose_iff v).mp hv
    have htr := congrArg Matrix.trace hsum
    rw [Matrix.trace_add, Matrix.isStarProjection_trace_eq_rank hv,
      Matrix.isStarProjection_trace_eq_rank hv', rank_conjTranspose_mul_self_eq hv,
      Matrix.trace_one, Fintype.card_fin] at htr
    exact ⟨(v * vᴴ).rank, by
      exact_mod_cast (by simpa [two_mul] using htr.symm :
        (m : ℂ) = (v * vᴴ).rank + (v * vᴴ).rank)⟩
  · rintro ⟨k, rfl⟩
    let v : Matrix (Fin (k + k)) (Fin (k + k)) ℂ :=
      Matrix.of fun i j ↦ if (i : ℕ) + k = (j : ℕ) then 1 else 0
    have hvv : vᴴ * v = Matrix.diagonal fun i : Fin (k + k) ↦ if k ≤ (i : ℕ) then 1 else 0 := by
      ext i j; rw [Matrix.mul_apply, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; by_cases hi : k ≤ (i : ℕ)
        · rw [Finset.sum_eq_single ⟨(i : ℕ) - k, by omega⟩] <;>
            simp [v, hi, Fin.ext_iff]; omega
        · simp only [hi, ↓reduceIte]; refine Finset.sum_eq_zero fun r _ ↦ ?_
          have : (r : ℕ) + k ≠ (i : ℕ) := by omega
          simp [v, this]
      · simp only [hij, ↓reduceIte]; refine Finset.sum_eq_zero fun r _ ↦ ?_
        by_cases hri : (r : ℕ) + k = (i : ℕ)
        · have hij' : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hij
          simp [v, hri, hij']
        · simp [v, hri]
    have hvv' : v * vᴴ = Matrix.diagonal fun i : Fin (k + k) ↦ if (i : ℕ) < k then 1 else 0 := by
      ext i j; rw [Matrix.mul_apply, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; by_cases hi : (i : ℕ) < k
        · rw [Finset.sum_eq_single ⟨(i : ℕ) + k, by omega⟩] <;>
            simp [v, hi, Fin.ext_iff]; omega
        · simp only [hi, ↓reduceIte]; refine Finset.sum_eq_zero fun r _ ↦ ?_
          have : (i : ℕ) + k ≠ (r : ℕ) := by omega
          simp [v, this]
      · simp only [hij, ↓reduceIte]; refine Finset.sum_eq_zero fun r _ ↦ ?_
        by_cases hir : (i : ℕ) + k = (r : ℕ)
        · have : (j : ℕ) + k ≠ (r : ℕ) := fun h ↦ hij (Fin.ext (by omega))
          simp [v, hir, this]
        · simp [v, hir]
    refine ⟨v, ⟨?_, ?_⟩, ?_⟩
    · change (vᴴ * v) * (vᴴ * v) = vᴴ * v
      rw [hvv, Matrix.diagonal_mul_diagonal]; congr 1; ext i; split_ifs <;> simp
    · change (vᴴ * v)ᴴ = vᴴ * v
      rw [hvv]; ext i j; by_cases hij : i = j
      · subst hij; simp
      · simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ hij,
          Matrix.diagonal_apply_ne _ (Ne.symm hij)]
    · rw [hvv, hvv']; ext i j; by_cases hij : i = j
      · subst hij; by_cases hi : k ≤ (i : ℕ) <;>
          simp [hi, show ¬ ((i : ℕ) < k) ↔ k ≤ (i : ℕ) by omega]
      · simp [hij]

end PartialIsometries

/-! ### 4. Spectral Projection Stability for `T.evenodd` and `k`-Divisibility -/

section SpectralStability

/-- Spectral threshold projection of a Hermitian matrix `H` onto eigenvalues `> c`. -/
@[expose] def spectralProjGt {m : ℕ} (H : Matrix (Fin m) (Fin m) ℂ) (hH : H.IsHermitian) (c : ℝ) :
    Matrix (Fin m) (Fin m) ℂ :=
  (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) *
    Matrix.diagonal (fun i ↦ if c < hH.eigenvalues i then (1 : ℂ) else 0) *
    (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ)ᴴ

/-- Unfolded formula for `spectralProjGt`. -/
theorem spectralProjGt_def {m : ℕ} (H : Matrix (Fin m) (Fin m) ℂ) (hH : H.IsHermitian) (c : ℝ) :
    spectralProjGt H hH c =
      (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) *
        Matrix.diagonal (fun i ↦ if c < hH.eigenvalues i then (1 : ℂ) else 0) *
        (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ)ᴴ := rfl

private lemma spectral_theorem_mul_form {m : ℕ} {H : Matrix (Fin m) (Fin m) ℂ}
    (hH : H.IsHermitian) :
    H = (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) *
      Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) *
      (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ)ᴴ := by
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
    hH.spectral_theorem

/-- Every spectral threshold projection `spectralProjGt H hH c` is a star projection. -/
theorem isStarProjection_spectralProjGt {m : ℕ} (H : Matrix (Fin m) (Fin m) ℂ)
    (hH : H.IsHermitian) (c : ℝ) : IsStarProjection (spectralProjGt H hH c) := by
  let U : Matrix (Fin m) (Fin m) ℂ := hH.eigenvectorUnitary
  let D : Matrix (Fin m) (Fin m) ℂ :=
    Matrix.diagonal (fun i ↦ if c < hH.eigenvalues i then 1 else 0)
  have hU : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hD2 : D * D = D := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; split_ifs <;> simp
  have hDH : Dᴴ = D := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [D]
    · simp [D, Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ hij,
        Matrix.diagonal_apply_ne _ (Ne.symm hij)]
  refine ⟨?_, ?_⟩
  · change (U * D * Uᴴ) * (U * D * Uᴴ) = U * D * Uᴴ
    calc (U * D * Uᴴ) * (U * D * Uᴴ) = U * D * (Uᴴ * U) * D * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * D * Uᴴ := by simp only [hU, Matrix.mul_one, Matrix.mul_assoc, hD2]
  · change (U * D * Uᴴ)ᴴ = U * D * Uᴴ
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, hDH]

/-- The rank of `spectralProjGt H hH c` counts eigenvalues strictly above `c`. -/
theorem spectralProjGt_rank {m : ℕ} (H : Matrix (Fin m) (Fin m) ℂ) (hH : H.IsHermitian)
    (c : ℝ) : (spectralProjGt H hH c).rank =
      (Finset.univ.filter fun i : Fin m ↦ c < hH.eigenvalues i).card := by
  have hU : (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ)ᴴ *
      (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have htr := Matrix.isStarProjection_trace_eq_rank (isStarProjection_spectralProjGt H hH c)
  rw [spectralProjGt_def, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul,
    Matrix.trace_diagonal] at htr
  have hsum : (∑ x : Fin m, if c < hH.eigenvalues x then (1 : ℂ) else 0) =
      ((∑ x : Fin m, if c < hH.eigenvalues x then 1 else 0 : ℕ) : ℂ) := by push_cast; rfl
  rw [hsum] at htr
  rw [Finset.card_filter]
  exact Nat.cast_injective htr.symm

/-- Spectral threshold approximation error in `opNorm` when all eigenvalues lie in
`(-r, r) ∪ (1 - r, 1 + r)`. -/
theorem opNorm_sub_spectralProjGt_lt {m : ℕ} (H : Matrix (Fin m) (Fin m) ℂ)
    (hH : H.IsHermitian) {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 2)
    (hband : ∀ i : Fin m, |hH.eigenvalues i| < r ∨ |hH.eigenvalues i - 1| < r) :
    opNorm (H - spectralProjGt H hH (1 / 2)) < r := by
  have hdiff : H - spectralProjGt H hH (1 / 2) =
      (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) *
        Matrix.diagonal (fun i ↦
          ((hH.eigenvalues i - if 1 / 2 < hH.eigenvalues i then 1 else 0 : ℝ) : ℂ)) *
        (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ)ᴴ := by
    rw [spectralProjGt_def]
    conv_lhs => lhs; rw [spectral_theorem_mul_form hH]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext i j; by_cases hij : i = j <;> simp [hij]; split_ifs <;> simp
  rw [hdiff, opNorm_unitary_conj, opNorm_diagonal, pi_norm_lt_iff hr0]
  intro i; rw [Complex.norm_real, Real.norm_eq_abs]
  rcases hband i with h0 | h1
  · have hlt : ¬ (1 / 2 < hH.eigenvalues i) := by linarith [(abs_lt.mp h0).2]
    simp only [hlt, ↓reduceIte, sub_zero]; exact h0
  · have hgt : 1 / 2 < hH.eigenvalues i := by linarith [(abs_lt.mp h1).1]
    simp only [hgt, ↓reduceIte]; exact h1

private lemma opNorm_sub_sq_eq {m : ℕ} {H : Matrix (Fin m) (Fin m) ℂ} (hH : H.IsHermitian) :
    opNorm (H - H ^ 2) = ‖fun i ↦ ((hH.eigenvalues i - hH.eigenvalues i ^ 2 : ℝ) : ℂ)‖ := by
  let U := hH.eigenvectorUnitary
  have hspec := spectral_theorem_mul_form hH
  have hU : (U : Matrix (Fin m) (Fin m) ℂ)ᴴ * (U : Matrix (Fin m) (Fin m) ℂ) = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self U
  have hH2 : H ^ 2 = (U : Matrix (Fin m) (Fin m) ℂ) *
      Matrix.diagonal (fun i ↦ ((hH.eigenvalues i ^ 2 : ℝ) : ℂ)) *
      (U : Matrix (Fin m) (Fin m) ℂ)ᴴ := by
    rw [sq]; conv_lhs => rw [hspec]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (U : Matrix (Fin m) (Fin m) ℂ)ᴴ, hU, Matrix.one_mul,
      ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
    congr 2; ext j; simp [sq]
  have hdiff : H - H ^ 2 = (U : Matrix (Fin m) (Fin m) ℂ) *
      Matrix.diagonal (fun i ↦ ((hH.eigenvalues i - hH.eigenvalues i ^ 2 : ℝ) : ℂ)) *
      (U : Matrix (Fin m) (Fin m) ℂ)ᴴ := by
    conv_lhs => lhs; rw [hspec]
    conv_lhs => rhs; rw [hH2]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext x y; by_cases hxy : x = y <;> simp [hxy]
  rw [hdiff, opNorm_unitary_conj, opNorm_diagonal]

private lemma opNorm_mul_conjTranspose_sub_sq_lt {m : ℕ} {b : Matrix (Fin m) (Fin m) ℂ} {δ : ℝ}
    (hidem : opNorm (bᴴ * b - (bᴴ * b) ^ 2) < δ) :
    opNorm (b * bᴴ - (b * bᴴ) ^ 2) < δ := by
  have heig : (Matrix.isHermitian_conjTranspose_mul_self b).eigenvalues =
      (Matrix.isHermitian_mul_conjTranspose_self b).eigenvalues :=
    (Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff _ _).mpr (Matrix.charpoly_mul_comm bᴴ b)
  rw [opNorm_sub_sq_eq (Matrix.isHermitian_mul_conjTranspose_self b), ← heig,
    ← opNorm_sub_sq_eq (Matrix.isHermitian_conjTranspose_mul_self b)]
  exact hidem

/-- Spectral threshold approximation error from approximate idempotence `opNorm (H - H^2) < δ`
for positive semidefinite `H` with `opNorm H ≤ 1`. -/
theorem opNorm_sub_spectralProjGt_of_idem_err {m : ℕ} {H : Matrix (Fin m) (Fin m) ℂ}
    (hHpsd : H.PosSemidef) (hHnorm : opNorm H ≤ 1) {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    (hidem : opNorm (H - H ^ 2) < δ) :
    opNorm (H - spectralProjGt H hHpsd.isHermitian (1 / 2)) <
      (1 - Real.sqrt (1 - 4 * δ)) / 2 := by
  let hH := hHpsd.isHermitian
  let r := (1 - Real.sqrt (1 - 4 * δ)) / 2
  have hsq1 : Real.sqrt (1 - 4 * δ) < 1 := by rw [Real.sqrt_lt' zero_lt_one]; linarith
  have hr0 : 0 < r := by dsimp [r]; linarith
  have hr_le : r ≤ 1 / 2 := by have := Real.sqrt_nonneg (1 - 4 * δ); dsimp [r]; linarith
  refine opNorm_sub_spectralProjGt_lt H hH hr0 hr_le fun i ↦ ?_
  have hle1 : hH.eigenvalues i ≤ 1 := by
    have hnorm_eq : opNorm H = ‖hH.eigenvalues‖ := by
      open scoped Matrix.Norms.L2Operator in exact hH.l2_opNorm_eq_norm_eigenvalues
    rw [hnorm_eq] at hHnorm
    exact (abs_le.mp (by simpa [Real.norm_eq_abs] using
      (norm_le_pi_norm hH.eigenvalues i).trans hHnorm)).2
  have hnn : 0 ≤ hH.eigenvalues i := hHpsd.eigenvalues_nonneg i
  rw [opNorm_sub_sq_eq hH, pi_norm_lt_iff hδ0] at hidem
  have heig_err : hH.eigenvalues i - hH.eigenvalues i ^ 2 < δ := by
    have hi := hidem i
    norm_cast at hi
    exact (abs_lt.mp hi).2
  have hhalf : (Real.sqrt (1 - 4 * δ) / 2) ^ 2 < (hH.eigenvalues i - 1 / 2) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by linarith)]; linarith
  have habs : Real.sqrt (1 - 4 * δ) / 2 < |hH.eigenvalues i - 1 / 2| :=
    (sq_lt_sq₀ (by positivity) (abs_nonneg _)).mp (by simpa [sq_abs] using hhalf)
  rcases le_or_gt (hH.eigenvalues i) (1 / 2) with hle | hgt
  · left; rw [abs_of_nonpos (sub_nonpos.mpr hle)] at habs; rw [abs_of_nonneg hnn]; linarith
  · right; rw [abs_of_pos (sub_pos.mpr hgt)] at habs; rw [abs_of_nonpos (sub_nonpos.mpr hle1)]
    linarith

/-- The spectral projections of `bᴴ * b` and `b * bᴴ` strictly above `c` have equal rank. -/
theorem rank_spectralProjGt_conjTranspose_mul_self {m : ℕ}
    (b : Matrix (Fin m) (Fin m) ℂ) (c : ℝ) :
    (spectralProjGt (bᴴ * b) (Matrix.isHermitian_conjTranspose_mul_self b) c).rank =
      (spectralProjGt (b * bᴴ) (Matrix.isHermitian_mul_conjTranspose_self b) c).rank := by
  have heig : (Matrix.isHermitian_conjTranspose_mul_self b).eigenvalues =
      (Matrix.isHermitian_mul_conjTranspose_self b).eigenvalues :=
    (Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff _ _).mpr (Matrix.charpoly_mul_comm bᴴ b)
  rw [spectralProjGt_rank, spectralProjGt_rank, heig]

/-- Nearby star projections (`opNorm (p - q) < 1`) have equal rank. -/
theorem rank_eq_of_isStarProjection_opNorm_sub_lt_one {m : ℕ} {p q : Matrix (Fin m) (Fin m) ℂ}
    (hp : IsStarProjection p) (hq : IsStarProjection q) (h : opNorm (p - q) < 1) :
    p.rank = q.rank := by
  have hle : ∀ {a b : Matrix (Fin m) (Fin m) ℂ},
      IsStarProjection a → IsStarProjection b → opNorm (a - b) < 1 → a.rank ≤ b.rank := by
    intro a b ha hb hab
    rw [Matrix.rank_eq_finrank_range_toEuclideanLin, Matrix.rank_eq_finrank_range_toEuclideanLin]
    let T : LinearMap.range a.toEuclideanLin →ₗ[ℂ] LinearMap.range b.toEuclideanLin :=
      LinearMap.codRestrict _ (b.toEuclideanLin.comp (LinearMap.range a.toEuclideanLin).subtype)
        fun x ↦ LinearMap.mem_range_self _ _
    refine LinearMap.finrank_le_finrank_of_injective ((injective_iff_map_eq_zero T).mpr ?_)
    rintro ⟨x, y, rfl⟩ hTx
    have hbx : b.toEuclideanLin (a.toEuclideanLin y) = 0 := by
      simpa [T] using congrArg Subtype.val hTx
    have hax : a.toEuclideanLin (a.toEuclideanLin y) = a.toEuclideanLin y := by
      rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, ha.isIdempotentElem.eq]
    have hdiff : (a - b).toEuclideanLin (a.toEuclideanLin y) = a.toEuclideanLin y := by
      rw [map_sub, LinearMap.sub_apply, hax, hbx, sub_zero]
    have hnorm : ‖a.toEuclideanLin y‖ ≤ opNorm (a - b) * ‖a.toEuclideanLin y‖ := by
      conv_lhs => rw [← hdiff]
      exact opNorm_mulVec_le (a - b) (a.toEuclideanLin y)
    exact Subtype.ext (by_contra fun hne ↦ by have := norm_pos_iff.mpr hne; nlinarith)
  exact le_antisymm (hle hp hq h) (hle hq hp (by rwa [← opNorm_neg, neg_sub]))

private lemma one_sub_sqrt_lt_of_lt_sqrt_five_sub_two {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ < Real.sqrt 5 - 2) :
    2 * ((1 - Real.sqrt (1 - 4 * δ)) / 2) + δ < 1 := by
  have hsq : (δ + 2) ^ 2 < 5 := by
    have h1 := pow_lt_pow_left₀ (by linarith : δ + 2 < Real.sqrt 5) (by linarith) two_ne_zero
    rwa [Real.sq_sqrt (by norm_num)] at h1
  have hrt : δ < Real.sqrt (1 - 4 * δ) := by rw [Real.lt_sqrt hδ0.le]; linarith
  linarith

/-- **Odd-dimension partial isometry stability obstruction** (sharp threshold `√5 - 2`):
in odd dimension `l`, no `b` with `opNorm b ≤ 1` can simultaneously satisfy
`opNorm (bᴴ * b - (bᴴ * b)^2) < δ` and `opNorm (bᴴ * b + b * bᴴ - 1) < δ` for `0 < δ < √5 - 2`. -/
theorem odd_dim_partialIsometry_obstruction {l : ℕ} (hl : Odd l)
    (b : Matrix (Fin l) (Fin l) ℂ) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < Real.sqrt 5 - 2)
    (hb : opNorm b ≤ 1) (hidem : opNorm (bᴴ * b - (bᴴ * b) ^ 2) < δ)
    (hsum : opNorm (bᴴ * b + b * bᴴ - 1) < δ) : False := by
  open scoped ComplexOrder in
  have hsq5 : Real.sqrt 5 < 9 / 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hδ4 : δ ≤ 1 / 4 := by linarith
  have h1_norm : opNorm (bᴴ * b) ≤ 1 := by
    rw [opNorm_conjTranspose_mul_self]; nlinarith [opNorm_nonneg b]
  have h2_norm : opNorm (b * bᴴ) ≤ 1 :=
    (opNorm_mul_le b bᴴ).trans (by rw [opNorm_conjTranspose]; nlinarith [opNorm_nonneg b])
  let p := spectralProjGt (bᴴ * b) (Matrix.isHermitian_conjTranspose_mul_self b) (1 / 2)
  let q := spectralProjGt (b * bᴴ) (Matrix.isHermitian_mul_conjTranspose_self b) (1 / 2)
  have hp : IsStarProjection p := isStarProjection_spectralProjGt _ _ _
  have hq : IsStarProjection q := isStarProjection_spectralProjGt _ _ _
  have hp_err := opNorm_sub_spectralProjGt_of_idem_err
    (Matrix.posSemidef_conjTranspose_mul_self b) h1_norm hδ0 hδ4 hidem
  have hq_psd : (b * bᴴ).PosSemidef := by simpa using Matrix.posSemidef_conjTranspose_mul_self bᴴ
  have hq_err := opNorm_sub_spectralProjGt_of_idem_err
    hq_psd h2_norm hδ0 hδ4 (opNorm_mul_conjTranspose_sub_sq_lt hidem)
  have hclose : opNorm (p - (1 - q)) < 1 := by
    have hsplit : p - (1 - q) = -(bᴴ * b - p) + -(b * bᴴ - q) + (bᴴ * b + b * bᴴ - 1) := by abel
    have htri : opNorm (p - (1 - q)) ≤
        opNorm (bᴴ * b - p) + opNorm (b * bᴴ - q) + opNorm (bᴴ * b + b * bᴴ - 1) := by
      rw [hsplit]
      exact (opNorm_add_le _ _).trans
        (add_le_add ((opNorm_add_le _ _).trans (by rw [opNorm_neg, opNorm_neg])) le_rfl)
    linarith [one_sub_sqrt_lt_of_lt_sqrt_five_sub_two hδ0 hδ]
  have hrk := rank_eq_of_isStarProjection_opNorm_sub_lt_one hp hq.one_sub hclose
  have hrpq : q.rank = p.rank := (rank_spectralProjGt_conjTranspose_mul_self b (1 / 2)).symm
  have htr1 := Matrix.isStarProjection_trace_eq_rank hq.one_sub
  rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin,
    Matrix.isStarProjection_trace_eq_rank hq, hrpq, ← hrk] at htr1
  exact (Nat.not_odd_iff_even.mpr ⟨p.rank, by
    exact_mod_cast (by linear_combination htr1 : (l : ℂ) = p.rank + p.rank)⟩) hl

/-- Concrete rational corollary of `odd_dim_partialIsometry_obstruction` at `δ = 1 / 5`. -/
theorem odd_dim_partialIsometry_obstruction_fifth {l : ℕ} (hl : Odd l)
    (b : Matrix (Fin l) (Fin l) ℂ) (hb : opNorm b ≤ 1)
    (hidem : opNorm (bᴴ * b - (bᴴ * b) ^ 2) < 1 / 5)
    (hsum : opNorm (bᴴ * b + b * bᴴ - 1) < 1 / 5) : False := by
  have hsq : (11 / 5 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  exact odd_dim_partialIsometry_obstruction hl b (by norm_num) (by linarith) hb hidem hsum

/-- Counterexample in odd dimension `3` showing that `< 1 / 4` (line 348 of the paper) is not
small enough: `b = (7 / 10) • 1_3` satisfies `opNorm b ≤ 1` and both `< 1 / 4` inequalities, yet
no `v` satisfies `(vᴴ * v)^2 = vᴴ * v` and `vᴴ * v + v * vᴴ = 1`. -/
theorem line348_quarter_counterexample :
    let b : Matrix (Fin 3) (Fin 3) ℂ := (7 / 10 : ℂ) • 1
    Odd 3 ∧ opNorm b ≤ 1 ∧ opNorm (bᴴ * b - (bᴴ * b) ^ 2) < 1 / 4 ∧
      opNorm (bᴴ * b + b * bᴴ - 1) < 1 / 4 ∧
      ¬ ∃ v : Matrix (Fin 3) (Fin 3) ℂ, (vᴴ * v) ^ 2 = vᴴ * v ∧ vᴴ * v + v * vᴴ = 1 := by
  intro b
  have hnorm_c : ∀ c : ℂ, opNorm (c • (1 : Matrix (Fin 3) (Fin 3) ℂ)) = ‖c‖ := fun c ↦ by
    rw [opNorm_smul, opNorm_one (by norm_num), mul_one]
  have hidem_eq : bᴴ * b - (bᴴ * b) ^ 2 = (2499 / 10000 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [b, sq] <;> norm_num
  have hsum_eq : bᴴ * b + b * bᴴ - 1 = (-1 / 50 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [b] <;> norm_num
  refine ⟨⟨1, by norm_num⟩, ?_, ?_, ?_, ?_⟩
  · rw [hnorm_c]; norm_num [Complex.norm_div, Complex.norm_ofNat]
  · rw [hidem_eq, hnorm_c]; norm_num [Complex.norm_div, Complex.norm_ofNat]
  · rw [hsum_eq, hnorm_c]; norm_num [norm_neg, Complex.norm_div, Complex.norm_ofNat]
  · rintro ⟨v, hv2, hvsum⟩
    have hv_idem : IsIdempotentElem (vᴴ * v) := by
      change (vᴴ * v) * (vᴴ * v) = vᴴ * v; rw [← sq]; exact hv2
    have heven := (exists_partialIsometry_sum_eq_one_iff 3).mp
      ⟨v, ⟨hv_idem, Matrix.isHermitian_conjTranspose_mul_self v⟩, hvsum⟩
    exact (Nat.not_odd_iff_even.mpr heven) ⟨1, by norm_num⟩

/-- **`k`-divisibility obstruction**: if `k ≥ 2` and `¬ (k ∣ l)`, then no family
`b : Fin (k - 1) → M_l(ℂ)` in the operator unit ball can satisfy the approximate partial-isometry
and partition-of-unity relations within `δ ≤ 1 / (16 * k^4)`. -/
theorem not_dvd_partialIsometry_obstruction {k l : ℕ} (hk : 2 ≤ k) (hndvd : ¬ k ∣ l)
    (b : Fin (k - 1) → Matrix (Fin l) (Fin l) ℂ) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ ≤ 1 / (16 * (k : ℝ) ^ 4))
    (hb : ∀ j, opNorm (b j) ≤ 1)
    (hidem : ∀ j, opNorm ((b j)ᴴ * b j - ((b j)ᴴ * b j) ^ 2) < δ)
    (hsame : ∀ j, opNorm ((b j)ᴴ * b j - (b ⟨0, Nat.sub_pos_of_lt hk⟩)ᴴ *
      b ⟨0, Nat.sub_pos_of_lt hk⟩) < δ)
    (hsum : opNorm ((b ⟨0, Nat.sub_pos_of_lt hk⟩)ᴴ * b ⟨0, Nat.sub_pos_of_lt hk⟩ +
      ∑ j : Fin (k - 1), b j * (b j)ᴴ - 1) < δ) : False := by
  open scoped ComplexOrder in
  let j0 : Fin (k - 1) := ⟨0, Nat.sub_pos_of_lt hk⟩
  have hk_real : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hδ_256 : δ ≤ 1 / 256 := hδ.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (16 : ℝ) ≤ (k : ℝ) ^ 4 := by
      have h2 : (2 : ℝ) ^ 4 ≤ (k : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hk_real 4
      linarith
    nlinarith)
  have hδ4 : δ ≤ 1 / 4 := by linarith
  let r : ℝ := (1 - Real.sqrt (1 - 4 * δ)) / 2
  have hr_lt_2δ : r < 2 * δ := by
    have h1 : 0 < 1 - 4 * δ := by linarith
    have hsq := Real.sq_sqrt h1.le
    have hsq_gt : 1 - 4 * δ < Real.sqrt (1 - 4 * δ) := by
      nlinarith [Real.sqrt_nonneg (1 - 4 * δ)]
    dsimp [r]; linarith
  let p : Fin (k - 1) → Matrix (Fin l) (Fin l) ℂ := fun j ↦
    spectralProjGt ((b j)ᴴ * b j) (Matrix.isHermitian_conjTranspose_mul_self (b j)) (1 / 2)
  let q : Fin (k - 1) → Matrix (Fin l) (Fin l) ℂ := fun j ↦
    spectralProjGt (b j * (b j)ᴴ) (Matrix.isHermitian_mul_conjTranspose_self (b j)) (1 / 2)
  have hp_proj : ∀ j, IsStarProjection (p j) := fun j ↦ isStarProjection_spectralProjGt _ _ _
  have hq_proj : ∀ j, IsStarProjection (q j) := fun j ↦ isStarProjection_spectralProjGt _ _ _
  have hp_err : ∀ j, opNorm ((b j)ᴴ * b j - p j) < r := fun j ↦
    opNorm_sub_spectralProjGt_of_idem_err (Matrix.posSemidef_conjTranspose_mul_self (b j))
      (by rw [opNorm_conjTranspose_mul_self]; nlinarith [opNorm_nonneg (b j), hb j]) hδ0 hδ4
      (hidem j)
  have hq_psd : ∀ j, (b j * (b j)ᴴ).PosSemidef := fun j ↦ by
    simpa using Matrix.posSemidef_conjTranspose_mul_self (b j)ᴴ
  have hq_err : ∀ j, opNorm (b j * (b j)ᴴ - q j) < r := fun j ↦
    opNorm_sub_spectralProjGt_of_idem_err (hq_psd j)
      ((opNorm_mul_le _ _).trans (by
        rw [opNorm_conjTranspose]; nlinarith [opNorm_nonneg (b j), hb j]))
      hδ0 hδ4 (opNorm_mul_conjTranspose_sub_sq_lt (hidem j))
  have hp_rank : ∀ j, (p j).rank = (p j0).rank := fun j ↦ by
    have hclose : opNorm (p j - p j0) < 1 := by
      have hsp : p j - p j0 =
          -((b j)ᴴ * b j - p j) + ((b j)ᴴ * b j - (b j0)ᴴ * b j0) +
            ((b j0)ᴴ * b j0 - p j0) := by abel
      have htri : opNorm (p j - p j0) ≤
          opNorm ((b j)ᴴ * b j - p j) + opNorm ((b j)ᴴ * b j - (b j0)ᴴ * b j0) +
            opNorm ((b j0)ᴴ * b j0 - p j0) := by
        rw [hsp]; exact (opNorm_add_le _ _).trans (add_le_add ((opNorm_add_le _ _).trans
          (by rw [opNorm_neg])) le_rfl)
      linarith [hp_err j, hp_err j0, hsame j]
    exact rank_eq_of_isStarProjection_opNorm_sub_lt_one (hp_proj j) (hp_proj j0) hclose
  let P : Fin k → Matrix (Fin l) (Fin l) ℂ := fun i ↦
    if hi : i.1 = 0 then p j0 else q ⟨i.1 - 1, by omega⟩
  have hP_proj : ∀ i, IsStarProjection (P i) := fun i ↦ by
    dsimp [P]; split_ifs; exacts [hp_proj j0, hq_proj _]
  have hP_rank : ∀ i, (P i).rank = (p j0).rank := fun i ↦ by
    dsimp [P]; split_ifs
    · rfl
    · exact (rank_spectralProjGt_conjTranspose_mul_self (b _) (1 / 2)).symm.trans (hp_rank _)
  let S : Matrix (Fin l) (Fin l) ℂ := ∑ i : Fin k, P i
  let η : ℝ := (k : ℝ) * r + δ
  have hS_sum : S = p j0 + ∑ j : Fin (k - 1), q j := by
    have hreidx : ∑ i : Fin k, P i = ∑ i : Fin ((k - 1) + 1), P (finCongr (by omega) i) :=
      (Equiv.sum_comp (finCongr (by omega : (k - 1) + 1 = k)) P).symm
    dsimp [S]; rw [hreidx, Fin.sum_univ_succ]; simp [P]
  have hS_err : opNorm (S - 1) < η := by
    have hdiff : S - 1 = -((b j0)ᴴ * b j0 - p j0) +
        ∑ j : Fin (k - 1), -(b j * (b j)ᴴ - q j) +
        ((b j0)ᴴ * b j0 + ∑ j : Fin (k - 1), b j * (b j)ᴴ - 1) := by
      rw [hS_sum]; simp only [neg_sub, Finset.sum_sub_distrib]; abel
    have htri_sum : ∀ s : Finset (Fin (k - 1)),
        opNorm (∑ j ∈ s, -(b j * (b j)ᴴ - q j)) ≤ ∑ j ∈ s, opNorm (b j * (b j)ᴴ - q j) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]; rw [opNorm_def]; open scoped Matrix.Norms.L2Operator in simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact (opNorm_add_le _ _).trans (add_le_add (by rw [opNorm_neg]) ih)
    have htri : opNorm (S - 1) ≤ opNorm ((b j0)ᴴ * b j0 - p j0) +
        (∑ j : Fin (k - 1), opNorm (b j * (b j)ᴴ - q j)) +
        opNorm ((b j0)ᴴ * b j0 + ∑ j : Fin (k - 1), b j * (b j)ᴴ - 1) := by
      rw [hdiff]
      exact (opNorm_add_le _ _).trans (add_le_add ((opNorm_add_le _ _).trans
        (add_le_add (by rw [opNorm_neg]) (htri_sum Finset.univ))) le_rfl)
    have hsum_lt : ∑ j : Fin (k - 1), opNorm (b j * (b j)ᴴ - q j) < ((k - 1 : ℕ) : ℝ) * r := by
      simpa [nsmul_eq_mul] using Finset.sum_lt_sum_of_nonempty ⟨j0, Finset.mem_univ j0⟩
        fun j _ ↦ hq_err j
    have hk1 : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast (by omega : k - 1 + 1 = k)
    have hr_bound : opNorm ((b j0)ᴴ * b j0 - p j0) + ((k - 1 : ℕ) : ℝ) * r < (k : ℝ) * r := by
      rw [← hk1]; linarith [hp_err j0]
    dsimp [η]; linarith
  have hη_small : ((k : ℝ) - 1) * η < 1 := by
    have hη_le : η < (2 * (k : ℝ) + 1) * δ := by dsimp [η]; nlinarith
    have h1 : ((k : ℝ) - 1) * (2 * (k : ℝ) + 1) ≤ 2 * (k : ℝ) ^ 2 := by nlinarith
    have h2 : 2 * (k : ℝ) ^ 2 * δ ≤ 1 / (8 * (k : ℝ) ^ 2) := by
      calc 2 * (k : ℝ) ^ 2 * δ ≤ 2 * (k : ℝ) ^ 2 * (1 / (16 * (k : ℝ) ^ 4)) := by gcongr
        _ = 1 / (8 * (k : ℝ) ^ 2) := by field_simp; ring
    have h3 : (1 : ℝ) / (8 * (k : ℝ) ^ 2) ≤ 1 / 32 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h1 hδ0.le, show (0 : ℝ) ≤ (k : ℝ) - 1 by linarith]
  have hη_lt1 : η < 1 := by
    nlinarith [opNorm_nonneg (S - 1), show (1 : ℝ) ≤ (k : ℝ) - 1 by linarith]
  let U : Fin k → Submodule ℂ (EuclideanSpace ℂ (Fin l)) := fun i ↦
    LinearMap.range (P i).toEuclideanLin
  let Φ : ((i : Fin k) → U i) →ₗ[ℂ] EuclideanSpace ℂ (Fin l) :=
    { toFun := fun v ↦ ∑ i : Fin k, (v i : EuclideanSpace ℂ (Fin l))
      map_add' := fun _ _ ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [Finset.smul_sum] }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]; intro v hv
    have hfix : ∀ i, (P i).toEuclideanLin (v i : EuclideanSpace ℂ (Fin l)) =
        (v i : EuclideanSpace ℂ (Fin l)) := fun i ↦ by
      obtain ⟨y, hy⟩ := (v i).2
      rw [← hy, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, (hP_proj i).isIdempotentElem.eq]
    have hP_re : ∀ i : Fin k, ∀ x : EuclideanSpace ℂ (Fin l),
        ‖(P i).toEuclideanLin x‖ ^ 2 = Complex.re ⟪x, (P i).toEuclideanLin x⟫_ℂ := fun i x ↦ by
      have hinner : ⟪x, (P i).toEuclideanLin x⟫_ℂ =
          ⟪(P i).toEuclideanLin x, (P i).toEuclideanLin x⟫_ℂ := by
        calc ⟪x, (P i).toEuclideanLin x⟫_ℂ
            = ⟪x, (P i).toEuclideanLin ((P i).toEuclideanLin x)⟫_ℂ := by
              rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
                (hP_proj i).isIdempotentElem.eq]
          _ = ⟪(P i)ᴴ.toEuclideanLin x, (P i).toEuclideanLin x⟫_ℂ := by
              rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
          _ = _ := by rw [(hP_proj i).isHermitian.eq]
      rw [hinner, ← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_to_complex]
    have hcross : ∀ j : Fin k, ∑ i : Fin k, (if i = j then 0 else
        ‖(P i).toEuclideanLin (v j : EuclideanSpace ℂ (Fin l))‖ ^ 2) ≤
          η * ‖(v j : EuclideanSpace ℂ (Fin l))‖ ^ 2 := fun j ↦ by
      let vj : EuclideanSpace ℂ (Fin l) := v j
      have hre_sum : ∀ s : Finset (Fin k), ∀ f : Fin k → ℂ,
          ∑ i ∈ s, Complex.re (f i) = Complex.re (∑ i ∈ s, f i) := fun s f ↦ by
        induction s using Finset.induction_on with
        | empty => simp only [Finset.sum_empty, Complex.zero_re]
        | insert a s ha ih => simp only [Finset.sum_insert ha, Complex.add_re, ih]
      have hS_lin_aux : ∀ s : Finset (Fin k),
          ∑ i ∈ s, (P i).toEuclideanLin = (∑ i ∈ s, P i).toEuclideanLin := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp only [Finset.sum_empty, map_zero]
        | insert a s ha ih => simp only [Finset.sum_insert ha, map_add, ih]
      have hS_lin : ∑ i : Fin k, (P i).toEuclideanLin = S.toEuclideanLin := hS_lin_aux Finset.univ
      have hinner_S_aux : ∀ s : Finset (Fin k),
          ∑ i ∈ s, ⟪vj, (P i).toEuclideanLin vj⟫_ℂ =
            ⟪vj, (∑ i ∈ s, (P i).toEuclideanLin) vj⟫_ℂ := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp only [Finset.sum_empty, LinearMap.zero_apply, inner_zero_right]
        | insert a s ha ih =>
            simp only [Finset.sum_insert ha, LinearMap.add_apply, inner_add_right, ih]
      have hinner_S : ∑ i : Fin k, ⟪vj, (P i).toEuclideanLin vj⟫_ℂ = ⟪vj, S.toEuclideanLin vj⟫_ℂ :=
        (hinner_S_aux Finset.univ).trans (by rw [hS_lin])
      have hP_sum : ∑ i : Fin k, ‖(P i).toEuclideanLin vj‖ ^ 2 =
          ∑ i : Fin k, Complex.re ⟪vj, (P i).toEuclideanLin vj⟫_ℂ :=
        Finset.sum_congr rfl fun i _ ↦ hP_re i vj
      have hsum_P : ∑ i : Fin k, ‖(P i).toEuclideanLin vj‖ ^ 2 =
          Complex.re ⟪vj, S.toEuclideanLin vj⟫_ℂ := by
        rw [hP_sum]
        exact (hre_sum Finset.univ fun i ↦ ⟪vj, (P i).toEuclideanLin vj⟫_ℂ).trans
          (congrArg Complex.re hinner_S)
      have hj_eq : ∑ i : Fin k, ‖(P i).toEuclideanLin vj‖ ^ 2 = ‖vj‖ ^ 2 +
          ∑ i : Fin k, (if i = j then 0 else ‖(P i).toEuclideanLin vj‖ ^ 2) := by
        calc ∑ i : Fin k, ‖(P i).toEuclideanLin vj‖ ^ 2
            = ∑ i : Fin k, ((if i = j then ‖vj‖ ^ 2 else 0) +
                (if i = j then 0 else ‖(P i).toEuclideanLin vj‖ ^ 2)) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              by_cases hij : i = j
              · subst hij; simp [vj, hfix i]
              · simp [hij]
          _ = _ := by
              simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hS1 : Complex.re ⟪vj, (S - 1).toEuclideanLin vj⟫_ℂ =
          Complex.re ⟪vj, S.toEuclideanLin vj⟫_ℂ - ‖vj‖ ^ 2 := by
        rw [map_sub, LinearMap.sub_apply, Matrix.toLpLin_one, LinearMap.id_apply, inner_sub_right,
          Complex.sub_re, ← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_to_complex]
      have hbd : Complex.re ⟪vj, (S - 1).toEuclideanLin vj⟫_ℂ ≤ η * ‖vj‖ ^ 2 := by
        calc Complex.re ⟪vj, (S - 1).toEuclideanLin vj⟫_ℂ
            ≤ ‖⟪vj, (S - 1).toEuclideanLin vj⟫_ℂ‖ := Complex.re_le_norm _
          _ ≤ ‖vj‖ * ‖(S - 1).toEuclideanLin vj‖ := norm_inner_le_norm _ _
          _ ≤ ‖vj‖ * (opNorm (S - 1) * ‖vj‖) :=
              mul_le_mul_of_nonneg_left (opNorm_mulVec_le (S - 1) vj) (norm_nonneg _)
          _ ≤ ‖vj‖ * (η * ‖vj‖) := by gcongr
          _ = η * ‖vj‖ ^ 2 := by ring
      linarith
    have hoff : ∀ i j : Fin k, -Complex.re ⟪(v i : EuclideanSpace ℂ (Fin l)),
          (v j : EuclideanSpace ℂ (Fin l))⟫_ℂ ≤
        1 / (2 * ((k : ℝ) - 1)) * ‖(v i : EuclideanSpace ℂ (Fin l))‖ ^ 2 +
          (((k : ℝ) - 1) / 2) * ‖(P i).toEuclideanLin (v j : EuclideanSpace ℂ (Fin l))‖ ^ 2 := by
      intro i j
      have hinner : ⟪(v i : EuclideanSpace ℂ (Fin l)), (v j : EuclideanSpace ℂ (Fin l))⟫_ℂ =
          ⟪(v i : EuclideanSpace ℂ (Fin l)),
            (P i).toEuclideanLin (v j : EuclideanSpace ℂ (Fin l))⟫_ℂ := by
        calc ⟪(v i : EuclideanSpace ℂ (Fin l)), (v j : EuclideanSpace ℂ (Fin l))⟫_ℂ
            = ⟪(P i).toEuclideanLin (v i : EuclideanSpace ℂ (Fin l)),
                (v j : EuclideanSpace ℂ (Fin l))⟫_ℂ := by rw [hfix i]
          _ = ⟪(v i : EuclideanSpace ℂ (Fin l)),
                (P i)ᴴ.toEuclideanLin (v j : EuclideanSpace ℂ (Fin l))⟫_ℂ := by
              rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
          _ = _ := by rw [(hP_proj i).isHermitian.eq]
      have hneg_re : -Complex.re ⟪(v i : EuclideanSpace ℂ (Fin l)),
          (P i).toEuclideanLin (v j : EuclideanSpace ℂ (Fin l))⟫_ℂ ≤
        ‖⟪(v i : EuclideanSpace ℂ (Fin l)),
          (P i).toEuclideanLin (v j : EuclideanSpace ℂ (Fin l))⟫_ℂ‖ := by
        simpa using Complex.re_le_norm (-⟪(v i : EuclideanSpace ℂ (Fin l)),
          (P i).toEuclideanLin (v j : EuclideanSpace ℂ (Fin l))⟫_ℂ)
      have hre : -Complex.re ⟪(v i : EuclideanSpace ℂ (Fin l)),
            (v j : EuclideanSpace ℂ (Fin l))⟫_ℂ ≤
          ‖(v i : EuclideanSpace ℂ (Fin l))‖ *
            ‖(P i).toEuclideanLin (v j : EuclideanSpace ℂ (Fin l))‖ := by
        rw [hinner]; exact hneg_re.trans (norm_inner_le_norm _ _)
      have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
      have hamgm : ∀ a b : ℝ, a * b ≤
          1 / (2 * ((k : ℝ) - 1)) * a ^ 2 + (((k : ℝ) - 1) / 2) * b ^ 2 := fun a b ↦ by
        have hdiff_eq : 1 / (2 * ((k : ℝ) - 1)) * a ^ 2 + (((k : ℝ) - 1) / 2) * b ^ 2 - a * b =
            (a - ((k : ℝ) - 1) * b) ^ 2 / (2 * ((k : ℝ) - 1)) := by field_simp; ring
        have hnonneg : 0 ≤ (a - ((k : ℝ) - 1) * b) ^ 2 / (2 * ((k : ℝ) - 1)) :=
          div_nonneg (sq_nonneg _) (by linarith)
        linarith
      exact hre.trans (hamgm _ _)
    have hzero_sq : ‖Φ v‖ ^ 2 = 0 := by rw [hv, norm_zero, zero_pow two_ne_zero]
    have hexpand : ‖Φ v‖ ^ 2 = ∑ i : Fin k, ‖(v i : EuclideanSpace ℂ (Fin l))‖ ^ 2 +
        ∑ i : Fin k, ∑ j : Fin k, (if i = j then 0 else
          Complex.re ⟪(v i : EuclideanSpace ℂ (Fin l)), (v j : EuclideanSpace ℂ (Fin l))⟫_ℂ) := by
      have hre_sum : ∀ s : Finset (Fin k), ∀ f : Fin k → ℂ,
          Complex.re (∑ i ∈ s, f i) = ∑ i ∈ s, Complex.re (f i) := fun s f ↦ by
        induction s using Finset.induction_on with
        | empty => simp only [Finset.sum_empty, Complex.zero_re]
        | insert a s ha ih => simp only [Finset.sum_insert ha, Complex.add_re, ih]
      have h1 : ‖Φ v‖ ^ 2 = ∑ i : Fin k, ∑ j : Fin k,
          Complex.re ⟪(v i : EuclideanSpace ℂ (Fin l)), (v j : EuclideanSpace ℂ (Fin l))⟫_ℂ := by
        dsimp [Φ]
        rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
        simp_rw [sum_inner, inner_sum]
        exact (hre_sum Finset.univ _).trans (Finset.sum_congr rfl fun i _ ↦ hre_sum _ _)
      rw [h1, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      calc ∑ j : Fin k, Complex.re ⟪(v i : EuclideanSpace ℂ (Fin l)),
              (v j : EuclideanSpace ℂ (Fin l))⟫_ℂ
          = ∑ j : Fin k, ((if i = j then ‖(v i : EuclideanSpace ℂ (Fin l))‖ ^ 2 else 0) +
              (if i = j then 0 else Complex.re ⟪(v i : EuclideanSpace ℂ (Fin l)),
                (v j : EuclideanSpace ℂ (Fin l))⟫_ℂ)) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            by_cases hij : i = j
            · subst hij; rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]; simp
            · simp [hij]
        _ = _ := by
            simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hneg_off : ∑ i : Fin k, ∑ j : Fin k, (if i = j then 0 else
          -Complex.re ⟪(v i : EuclideanSpace ℂ (Fin l)), (v j : EuclideanSpace ℂ (Fin l))⟫_ℂ) ≤
        ((1 + ((k : ℝ) - 1) * η) / 2) * ∑ i : Fin k, ‖(v i : EuclideanSpace ℂ (Fin l))‖ ^ 2 := by
      have hle1 : ∑ i : Fin k, ∑ j : Fin k, (if i = j then 0 else
            -Complex.re ⟪(v i : EuclideanSpace ℂ (Fin l)), (v j : EuclideanSpace ℂ (Fin l))⟫_ℂ) ≤
          ∑ i : Fin k, ∑ j : Fin k, (if i = j then 0 else
            1 / (2 * ((k : ℝ) - 1)) * ‖(v i : EuclideanSpace ℂ (Fin l))‖ ^ 2) +
          ∑ i : Fin k, ∑ j : Fin k, (if i = j then 0 else
            (((k : ℝ) - 1) / 2) *
              ‖(P i).toEuclideanLin (v j : EuclideanSpace ℂ (Fin l))‖ ^ 2) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun j _ ↦ ?_
        split_ifs
        · norm_num
        · exact hoff i j
      have hterm1 : (∑ i : Fin k, ∑ j : Fin k, if i = j then 0 else
            1 / (2 * ((k : ℝ) - 1)) * ‖(v i : EuclideanSpace ℂ (Fin l))‖ ^ 2) =
          (1 / 2) * ∑ i : Fin k, ‖(v i : EuclideanSpace ℂ (Fin l))‖ ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hcount : ∑ j : Fin k, (if i = j then (0 : ℝ) else 1) = (k : ℝ) - 1 := by
          have h1_ite : (1 : ℝ) = ∑ j : Fin k, (if i = j then (1 : ℝ) else 0) := by
            rw [Finset.sum_ite_eq]; simp
          have : ∑ j : Fin k, (if i = j then (0 : ℝ) else 1) + 1 = ∑ _ : Fin k, (1 : ℝ) := by
            conv_lhs => rhs; rw [h1_ite]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_one] at this
          linarith
        calc ∑ j : Fin k, (if i = j then 0 else
                1 / (2 * ((k : ℝ) - 1)) * ‖(v i : EuclideanSpace ℂ (Fin l))‖ ^ 2)
            = ∑ j : Fin k, (if i = j then (0 : ℝ) else 1) *
                (1 / (2 * ((k : ℝ) - 1)) * ‖(v i : EuclideanSpace ℂ (Fin l))‖ ^ 2) := by
              refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
          _ = ((k : ℝ) - 1) * (1 / (2 * ((k : ℝ) - 1)) *
                ‖(v i : EuclideanSpace ℂ (Fin l))‖ ^ 2) := by rw [← Finset.sum_mul, hcount]
          _ = (1 / 2) * ‖(v i : EuclideanSpace ℂ (Fin l))‖ ^ 2 := by
              have : (k : ℝ) - 1 ≠ 0 := by linarith
              field_simp
      have hterm2 : ∑ i : Fin k, ∑ j : Fin k, (if i = j then 0 else
            (((k : ℝ) - 1) / 2) *
              ‖(P i).toEuclideanLin (v j : EuclideanSpace ℂ (Fin l))‖ ^ 2) ≤
          (((k : ℝ) - 1) * η / 2) * ∑ j : Fin k, ‖(v j : EuclideanSpace ℂ (Fin l))‖ ^ 2 := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hpull : ∑ i : Fin k, (if i = j then 0 else
              (((k : ℝ) - 1) / 2) *
                ‖(P i).toEuclideanLin (v j : EuclideanSpace ℂ (Fin l))‖ ^ 2) =
            (((k : ℝ) - 1) / 2) * ∑ i : Fin k, (if i = j then 0 else
              ‖(P i).toEuclideanLin (v j : EuclideanSpace ℂ (Fin l))‖ ^ 2) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
        rw [hpull]
        calc (((k : ℝ) - 1) / 2) * ∑ i : Fin k, (if i = j then 0 else
                ‖(P i).toEuclideanLin (v j : EuclideanSpace ℂ (Fin l))‖ ^ 2)
            ≤ (((k : ℝ) - 1) / 2) * (η * ‖(v j : EuclideanSpace ℂ (Fin l))‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (hcross j) (by linarith)
          _ = (((k : ℝ) - 1) * η / 2) * ‖(v j : EuclideanSpace ℂ (Fin l))‖ ^ 2 := by ring
      linarith
    have hsum_neg : (∑ i : Fin k, ∑ j : Fin k, (if i = j then 0 else
          -Complex.re ⟪(v i : EuclideanSpace ℂ (Fin l)), (v j : EuclideanSpace ℂ (Fin l))⟫_ℂ)) =
        -(∑ i : Fin k, ∑ j : Fin k, (if i = j then 0 else
          Complex.re ⟪(v i : EuclideanSpace ℂ (Fin l)), (v j : EuclideanSpace ℂ (Fin l))⟫_ℂ)) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
    have htot_nonpos : (1 - (1 + ((k : ℝ) - 1) * η) / 2) *
        ∑ i : Fin k, ‖(v i : EuclideanSpace ℂ (Fin l))‖ ^ 2 ≤ 0 := by linarith
    have hc_pos : 0 < 1 - (1 + ((k : ℝ) - 1) * η) / 2 := by linarith
    have hsum_v : ∑ i : Fin k, ‖(v i : EuclideanSpace ℂ (Fin l))‖ ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right htot_nonpos hc_pos)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    funext i
    have hi0 : ‖(v i : EuclideanSpace ℂ (Fin l))‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum_v i (Finset.mem_univ i)
    exact Subtype.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp hi0))
  have hΦ_surj : Function.Surjective Φ := fun y ↦ by
    have hS_inj : Function.Injective S.toEuclideanLin := by
      rw [injective_iff_map_eq_zero]; intro x hx
      have hx1 : (S - 1).toEuclideanLin x = -x := by
        rw [map_sub, LinearMap.sub_apply, hx, Matrix.toLpLin_one, LinearMap.id_apply, zero_sub]
      have hnorm : ‖x‖ ≤ η * ‖x‖ := by
        calc ‖x‖ = ‖(S - 1).toEuclideanLin x‖ := by rw [hx1, norm_neg]
          _ ≤ opNorm (S - 1) * ‖x‖ := opNorm_mulVec_le (S - 1) x
          _ ≤ η * ‖x‖ := by gcongr
      by_contra hne
      have : 0 < ‖x‖ := norm_pos_iff.mpr hne
      nlinarith
    obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective.mp hS_inj) y
    refine ⟨fun i ↦ ⟨(P i).toEuclideanLin x, LinearMap.mem_range_self _ x⟩, ?_⟩
    change ∑ i : Fin k, (P i).toEuclideanLin x = y
    rw [← LinearMap.sum_apply, ← map_sum]
    exact hx
  let e : ((i : Fin k) → U i) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin l) :=
    LinearEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩
  have hfin := e.finrank_eq
  rw [Module.finrank_pi_fintype, finrank_euclideanSpace_fin] at hfin
  have hsum_rk : ∑ i : Fin k, Module.finrank ℂ (U i) = k * (p j0).rank := by
    calc ∑ i : Fin k, Module.finrank ℂ (U i)
        = ∑ i : Fin k, (P i).rank := Finset.sum_congr rfl fun i _ ↦
            (Matrix.rank_eq_finrank_range_toEuclideanLin (P i)).symm
      _ = ∑ _ : Fin k, (p j0).rank := Finset.sum_congr rfl fun i _ ↦ hP_rank i
      _ = k * (p j0).rank := by simp
  rw [hsum_rk] at hfin
  exact hndvd ⟨(p j0).rank, hfin.symm⟩

end SpectralStability

/-! ### 5. Traceless Commutator Decomposition -/

section Commutators

private lemma list_take_map_sum {m : ℕ} (a : Fin m → ℝ) (L : List (Fin m)) (hlen : L.length = m) :
    ∀ t (_ht : t ≤ m), ((L.take t).map a).sum =
      ∑ j : Fin m, if (j : ℕ) < t then a (L[j.1]'(by omega)) else 0 := by
  intro t _ht
  induction t with
  | zero => simp
  | succ t ih =>
    have ht_lt : t < L.length := by omega
    rw [List.take_add_one, List.getElem?_eq_getElem ht_lt, Option.toList_some, List.map_append,
      List.sum_append, List.map_singleton, List.sum_singleton, ih (by omega)]
    have hsplit : ∀ j : Fin m, (if (j : ℕ) < t + 1 then a (L[j.1]'(by omega)) else 0) =
        (if (j : ℕ) < t then a (L[j.1]'(by omega)) else 0) +
          (if j = ⟨t, by omega⟩ then a (L[j.1]'(by omega)) else 0) := fun j ↦ by
      by_cases hlt : (j : ℕ) < t
      · have hne : j ≠ ⟨t, by omega⟩ := fun h ↦ by simp [h] at hlt
        simp [hlt, hne, show (j : ℕ) < t + 1 by omega]
      · by_cases heq : j = ⟨t, by omega⟩
        · rw [heq]; simp
        · have : ¬ ((j : ℕ) < t + 1) := by intro h; exact heq (Fin.ext (by dsimp; omega))
          simp [hlt, heq, this]
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma exists_perm_prefix_sum_abs_le {m : ℕ} (a : Fin m → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (ha : ∀ i, |a i| ≤ M) (hsum : ∑ i : Fin m, a i = 0) :
    ∃ σ : Equiv.Perm (Fin m),
      ∀ k : Fin m, |∑ j : Fin m, if j ≤ k then a (σ j) else 0| ≤ M := by
  have hbuild : ∀ n ≤ m, ∃ L : List (Fin m),
      L.length = n ∧ L.Nodup ∧ ∀ t ≤ n, |((L.take t).map a).sum| ≤ M := by
    intro n hn
    induction n with
    | zero => exact ⟨[], rfl, List.nodup_nil, fun t ht ↦ by simp [Nat.eq_zero_of_le_zero ht, hM]⟩
    | succ n ih =>
      obtain ⟨L, hlen, hnodup, hpre⟩ := ih (by omega)
      let s := (L.map a).sum
      have hs : |s| ≤ M := by simpa [s, List.take_of_length_le hlen.le] using hpre n le_rfl
      let R : Finset (Fin m) := Finset.univ \ L.toFinset
      have hR_ne : R.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
        have hc := Finset.card_le_card hempty
        rw [Finset.card_univ, Fintype.card_fin] at hc
        have := (List.toFinset_card_le L).trans_eq hlen
        omega
      have hL_sum : ∑ i ∈ L.toFinset, a i = s := by
        simpa [s] using List.sum_toFinset a hnodup
      have hR_sum : ∑ i ∈ R, a i = -s := by
        have htot := Finset.sum_sdiff (f := a) (Finset.subset_univ L.toFinset)
        change ∑ i ∈ R, a i + ∑ i ∈ L.toFinset, a i = ∑ i ∈ Finset.univ, a i at htot
        linarith
      have hpick : ∃ i ∈ R, |s + a i| ≤ M := by
        rcases le_or_gt s 0 with hs0 | hs0
        · have hR_ge : 0 ≤ ∑ i ∈ R, a i := by linarith
          obtain ⟨i, hiR, hai⟩ : ∃ i ∈ R, 0 ≤ a i := by
            by_contra hneg; push Not at hneg
            have hlt := Finset.sum_lt_sum_of_nonempty hR_ne fun i hi ↦ hneg i hi
            simp only [Finset.sum_const_zero] at hlt
            linarith
          exact ⟨i, hiR, abs_le.mpr ⟨by linarith [(abs_le.mp hs).1],
            by linarith [(abs_le.mp (ha i)).2]⟩⟩
        · have hR_lt : ∑ i ∈ R, a i < 0 := by linarith
          obtain ⟨i, hiR, hai⟩ : ∃ i ∈ R, a i ≤ 0 := by
            by_contra hpos; push Not at hpos
            linarith [Finset.sum_nonneg fun i hi ↦ (hpos i hi).le]
          exact ⟨i, hiR, abs_le.mpr ⟨by linarith [(abs_le.mp (ha i)).1],
            by linarith [(abs_le.mp hs).2]⟩⟩
      obtain ⟨i, hiR, hsi⟩ := hpick
      have hiL : i ∉ L := by
        have := (Finset.mem_sdiff.mp hiR).2
        simpa [List.mem_toFinset] using this
      refine ⟨L ++ [i], by simp [hlen], ?_, fun t ht ↦ ?_⟩
      · refine List.nodup_append.mpr ⟨hnodup, List.nodup_singleton i, fun x hx y hy hxy ↦ ?_⟩
        have hyi : y = i := List.mem_singleton.mp hy
        subst hxy hyi; exact hiL hx
      · rcases Nat.lt_or_eq_of_le ht with hlt | rfl
        · rw [List.take_append_of_le_length (by omega)]; exact hpre t (by omega)
        · rw [List.take_of_length_le (by simp [hlen]), List.map_append, List.sum_append,
            List.map_singleton, List.sum_singleton]
          exact hsi
  obtain ⟨L, hlen, hnodup, hpre⟩ := hbuild m le_rfl
  let f : Fin m → Fin m := fun j ↦ L[j.1]'(by omega)
  have hf_inj : Function.Injective f := fun j₁ j₂ h ↦
    Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp h)
  let σ : Equiv.Perm (Fin m) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
  refine ⟨σ, fun k ↦ ?_⟩
  have htake := list_take_map_sum a L hlen (k.1 + 1) k.2
  have hsum_eq : ∑ j : Fin m, (if j ≤ k then a (σ j) else 0) =
      ((L.take (k.1 + 1)).map a).sum := by
    rw [htake]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [σ, f]
  rw [hsum_eq]; exact hpre (k.1 + 1) k.2

/-- Every traceless Hermitian matrix `H` is a single commutator `X * Y - Y * X` with
`opNorm X ≤ 1` and `opNorm Y ≤ opNorm H`. -/
theorem exists_commutator_of_isHermitian_trace_eq_zero {m : ℕ}
    (H : Matrix (Fin m) (Fin m) ℂ) (hH : H.IsHermitian) (htr : H.trace = 0) :
    ∃ X Y : Matrix (Fin m) (Fin m) ℂ,
      opNorm X ≤ 1 ∧ opNorm Y ≤ opNorm H ∧ H = X * Y - Y * X := by
  rcases m with _ | n
  · have hop0 : opNorm (0 : Matrix (Fin 0) (Fin 0) ℂ) = 0 := by
      rw [opNorm_def]; open scoped Matrix.Norms.L2Operator in simp
    exact ⟨0, 0, by linarith, by rw [hop0]; exact opNorm_nonneg H, Subsingleton.elim _ _⟩
  · let a : Fin (n + 1) → ℝ := hH.eigenvalues
    have hsum_re : ∑ i : Fin (n + 1), a i = 0 := by
      have htr_eigs := hH.trace_eq_sum_eigenvalues
      rw [htr] at htr_eigs
      have hcast : ((∑ i : Fin (n + 1), a i : ℝ) : ℂ) = 0 := by push_cast; exact htr_eigs.symm
      exact Complex.ofReal_eq_zero.mp hcast
    have ha_le : ∀ i : Fin (n + 1), |a i| ≤ opNorm H := fun i ↦ by
      have hnorm : opNorm H = ‖a‖ := by
        open scoped Matrix.Norms.L2Operator in
        rw [opNorm_def]; exact hH.l2_opNorm_eq_norm_eigenvalues
      simpa [Real.norm_eq_abs, hnorm] using norm_le_pi_norm a i
    obtain ⟨σ, hs_bd⟩ := exists_perm_prefix_sum_abs_le a (opNorm_nonneg H) ha_le hsum_re
    let s : Fin (n + 1) → ℝ := fun k ↦ ∑ j : Fin (n + 1), if j ≤ k then a (σ j) else 0
    let P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of fun i j ↦ if i = σ j then 1 else 0
    have hP_unitary : P ∈ Matrix.unitaryGroup (Fin (n + 1)) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff']; ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; rw [Finset.sum_eq_single (σ i)]
        · simp [P]
        · intro r _ hr; simp [P, hr]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp only [hij, ↓reduceIte]; refine Finset.sum_eq_zero fun r _ ↦ ?_
        by_cases hri : r = σ i
        · subst hri; simp [P, hij]
        · simp [P, hri]
    let Pu : Matrix.unitaryGroup (Fin (n + 1)) ℂ := ⟨P, hP_unitary⟩
    let V : Matrix.unitaryGroup (Fin (n + 1)) ℂ := hH.eigenvectorUnitary * Pu
    let N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
      Matrix.of fun i j ↦ if (i : ℕ) + 1 = (j : ℕ) then 1 else 0
    let D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.diagonal fun i ↦ (s i : ℂ)
    have hN_op : opNorm N ≤ 1 := by
      open scoped Matrix.Norms.L2Operator in
      rw [opNorm_def]
      refine (Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ) N).opNorm_le_bound zero_le_one
        fun x ↦ (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [one_mul, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc,
        Fin.sum_univ_succ]
      have hterm : ∀ i : Fin n,
          ‖(Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ) N x).ofLp i.castSucc‖ ^ 2 =
            ‖x.ofLp i.succ‖ ^ 2 := fun i ↦ by
        simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, N, Matrix.of_apply]
        rw [Finset.sum_eq_single i.succ]
        · simp
        · intro j _ hj
          have hne : (i : ℕ) + 1 ≠ (j : ℕ) := fun h ↦ hj (Fin.ext (by dsimp; omega))
          simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hlast :
          ‖(Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ) N x).ofLp (Fin.last n)‖ ^ 2 = 0 := by
        simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, N, Matrix.of_apply,
          Fin.val_last]
        rw [Finset.sum_eq_zero]
        · simp
        · intro i _
          have hne : n + 1 ≠ (i : ℕ) := by omega
          simp [hne]
      simp_rw [hterm, hlast, add_zero]
      exact le_add_of_nonneg_left (sq_nonneg _)
    have hD_op : opNorm D ≤ opNorm H := by
      rw [opNorm_diagonal, pi_norm_le_iff_of_nonneg (opNorm_nonneg H)]
      intro k; simpa [Complex.norm_real, Real.norm_eq_abs] using hs_bd k
    have hs_last : s (Fin.last n) = 0 := by
      calc s (Fin.last n) = ∑ j : Fin (n + 1), a (σ j) :=
            Finset.sum_congr rfl fun j _ ↦ by simp [Fin.le_last]
        _ = ∑ i : Fin (n + 1), a i := Equiv.sum_comp σ a
        _ = 0 := hsum_re
    have hNND : N * Nᴴ * D = D := by
      have hNN : N * Nᴴ = Matrix.diagonal fun i : Fin (n + 1) ↦
          if (i : ℕ) + 1 < n + 1 then (1 : ℂ) else 0 := by
        ext i j; rw [Matrix.mul_apply, Matrix.diagonal_apply]
        by_cases hij : i = j
        · subst hij; by_cases hi : (i : ℕ) + 1 < n + 1
          · rw [Finset.sum_eq_single ⟨i.1 + 1, hi⟩] <;> simp [N, hi, Fin.ext_iff]; omega
          · simp only [hi, ↓reduceIte]; refine Finset.sum_eq_zero fun r _ ↦ ?_
            have : (i : ℕ) + 1 ≠ (r : ℕ) := by omega
            simp [N, this]
        · simp only [hij, ↓reduceIte]; refine Finset.sum_eq_zero fun r _ ↦ ?_
          by_cases hri : (i : ℕ) + 1 = (r : ℕ)
          · have : (j : ℕ) + 1 ≠ (r : ℕ) := fun h ↦ hij (Fin.ext (by omega))
            simp [N, hri, this]
          · simp [N, hri]
      rw [hNN, Matrix.diagonal_mul_diagonal]
      congr 1; ext i; by_cases hi : (i : ℕ) + 1 < n + 1
      · simp [hi]
      · have hlast : i = Fin.last n := Fin.ext (by simp; omega)
        simp [hlast, hs_last]
    have hNDN : Nᴴ * D * N = Matrix.diagonal fun i : Fin (n + 1) ↦
        if h : 0 < (i : ℕ) then (s ⟨(i : ℕ) - 1, by omega⟩ : ℂ) else 0 := by
      rw [Matrix.mul_assoc]; ext i j
      rw [Matrix.mul_apply, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; by_cases hi : 0 < (i : ℕ)
        · rw [Finset.sum_eq_single ⟨i.1 - 1, by omega⟩]
          · simp [N, D, hi, show (i.1 - 1) + 1 = i.1 by omega]
          · intro r _ hr
            have hne : (r : ℕ) + 1 ≠ (i : ℕ) := fun h ↦ hr (Fin.ext (by dsimp; omega))
            simp [N, D, hne]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · simp only [hi, ↓reduceIte]; refine Finset.sum_eq_zero fun r _ ↦ ?_
          have hne : (r : ℕ) + 1 ≠ (i : ℕ) := by omega
          simp [N, hne]
      · simp only [hij, ↓reduceIte]; refine Finset.sum_eq_zero fun r _ ↦ ?_
        by_cases hri : (r : ℕ) + 1 = (i : ℕ)
        · have hNrj : N r j = 0 := by
            have hrj : (r : ℕ) + 1 ≠ (j : ℕ) := fun h ↦ hij (Fin.ext (by omega))
            simp [N, hrj]
          simp [D, hNrj]
        · simp [N, hri]
    have hcomm_diag : N * (Nᴴ * D) - (Nᴴ * D) * N = Matrix.diagonal fun i ↦ (a (σ i) : ℂ) := by
      rw [← Matrix.mul_assoc N Nᴴ D, hNND, hNDN]
      ext i j; by_cases hij : i = j
      · subst hij; by_cases hi : 0 < (i : ℕ)
        · simp only [Matrix.sub_apply, D, Matrix.diagonal_apply, ↓reduceIte, hi, ↓reduceDIte]
          have hstep : s i - s ⟨i.1 - 1, by omega⟩ = a (σ i) := by
            dsimp [s]; rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
            · have hnotle : ¬ i ≤ ⟨i.1 - 1, by omega⟩ := by rw [Fin.le_def]; dsimp; omega
              simp [hnotle]
            · intro r _ hri
              have hiff : r ≤ i ↔ r ≤ ⟨i.1 - 1, by omega⟩ := by
                rw [Fin.le_def, Fin.le_def]; dsimp
                have hne : (r : ℕ) ≠ i.1 := fun heq ↦ hri (Fin.ext heq)
                omega
              by_cases hr : r ≤ ⟨i.1 - 1, by omega⟩ <;> simp [hr, hiff.mpr, hiff]
            · intro h; exact (h (Finset.mem_univ _)).elim
          exact_mod_cast hstep
        · have hi0 : i = 0 := Fin.ext (by dsimp; omega)
          subst hi0
          simp only [Matrix.sub_apply, D, Matrix.diagonal_apply, ↓reduceIte, hi, ↓reduceDIte,
            sub_zero]
          have hs0 : s 0 = a (σ 0) := by
            dsimp [s]; rw [Finset.sum_eq_single 0]
            · simp
            · intro r _ hr; simp [hr]
            · intro h; exact (h (Finset.mem_univ _)).elim
          exact_mod_cast hs0
      · simp [D, hij]
    have hP_conj : P * Matrix.diagonal (fun i ↦ (a (σ i) : ℂ)) * Pᴴ =
        Matrix.diagonal (fun i ↦ (a i : ℂ)) := by
      ext i j; rw [Matrix.mul_apply, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; rw [Finset.sum_eq_single (σ.symm i)]
        · simp [P, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply]
        · intro r _ hr; have hne : i ≠ σ r := fun h ↦ hr (by simp [h]); simp [P, hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp only [hij, ↓reduceIte]; refine Finset.sum_eq_zero fun r _ ↦ ?_
        by_cases hir : i = σ r
        · have hjr : j ≠ σ r := fun h ↦ hij (hir.trans h.symm)
          simp [P, Matrix.mul_apply, Matrix.conjTranspose_apply, hjr]
        · simp [P, hir]
    let Vm : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := V
    let X := Vm * N * Vmᴴ
    let Y := Vm * (Nᴴ * D) * Vmᴴ
    refine ⟨X, Y, by rw [opNorm_unitary_conj]; exact hN_op, ?_, ?_⟩
    · rw [opNorm_unitary_conj]
      exact (opNorm_mul_le Nᴴ D).trans (by rw [opNorm_conjTranspose]; nlinarith [opNorm_nonneg D])
    · have hV : Vmᴴ * Vm = 1 := by
        simpa [Vm, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self V
      have h1 : X * Y = Vm * (N * (Nᴴ * D)) * Vmᴴ := by
        calc (Vm * N * Vmᴴ) * (Vm * (Nᴴ * D) * Vmᴴ)
            = Vm * (N * ((Vmᴴ * Vm) * (Nᴴ * D))) * Vmᴴ := by simp only [Matrix.mul_assoc]
          _ = Vm * (N * (Nᴴ * D)) * Vmᴴ := by rw [hV, Matrix.one_mul]
      have h2 : Y * X = Vm * ((Nᴴ * D) * N) * Vmᴴ := by
        calc (Vm * (Nᴴ * D) * Vmᴴ) * (Vm * N * Vmᴴ)
            = Vm * ((Nᴴ * D) * ((Vmᴴ * Vm) * N)) * Vmᴴ := by simp only [Matrix.mul_assoc]
          _ = Vm * ((Nᴴ * D) * N) * Vmᴴ := by rw [hV, Matrix.one_mul]
      rw [h1, h2, ← Matrix.sub_mul, ← Matrix.mul_sub, hcomm_diag]
      have hVm : Vm = (hH.eigenvectorUnitary : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) * P := rfl
      calc H = (hH.eigenvectorUnitary : Matrix _ _ ℂ) * Matrix.diagonal (fun i ↦ (a i : ℂ)) *
              (hH.eigenvectorUnitary : Matrix _ _ ℂ)ᴴ := spectral_theorem_mul_form hH
        _ = (hH.eigenvectorUnitary : Matrix _ _ ℂ) *
              (P * Matrix.diagonal (fun i ↦ (a (σ i) : ℂ)) * Pᴴ) *
              (hH.eigenvectorUnitary : Matrix _ _ ℂ)ᴴ := by rw [← hP_conj]
        _ = Vm * Matrix.diagonal (fun i ↦ (a (σ i) : ℂ)) * Vmᴴ := by
              rw [hVm, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]

/-- Every traceless matrix `A : Matrix (Fin m) (Fin m) ℂ` is a sum of two commutators
`(X₁ * Y₁ - Y₁ * X₁) + (X₂ * Y₂ - Y₂ * X₂)` with `opNorm X₁ ≤ 1`, `opNorm X₂ ≤ 1`,
`opNorm Y₁ ≤ opNorm A`, and `opNorm Y₂ ≤ opNorm A`. -/
theorem exists_commutator_sum_of_trace_eq_zero {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℂ) (htr : A.trace = 0) :
    ∃ X₁ Y₁ X₂ Y₂ : Matrix (Fin m) (Fin m) ℂ,
      opNorm X₁ ≤ 1 ∧ opNorm X₂ ≤ 1 ∧ opNorm Y₁ ≤ opNorm A ∧ opNorm Y₂ ≤ opNorm A ∧
      A = (X₁ * Y₁ - Y₁ * X₁) + (X₂ * Y₂ - Y₂ * X₂) := by
  let H₁ : Matrix (Fin m) (Fin m) ℂ := (1 / 2 : ℂ) • (A + Aᴴ)
  let H₂ : Matrix (Fin m) (Fin m) ℂ := (-Complex.I / 2 : ℂ) • (A - Aᴴ)
  have hH1 : H₁.IsHermitian := by
    change H₁ᴴ = H₁; dsimp [H₁]
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose,
      add_comm]; simp
  have hH2 : H₂.IsHermitian := by
    change H₂ᴴ = H₂; dsimp [H₂]
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]
    ext i j; simp; ring
  have htr_star : Aᴴ.trace = 0 := by rw [Matrix.trace_conjTranspose, htr, star_zero]
  have htr1 : H₁.trace = 0 := by simp [H₁, Matrix.trace_smul, Matrix.trace_add, htr, htr_star]
  have htr2 : H₂.trace = 0 := by simp [H₂, Matrix.trace_smul, Matrix.trace_sub, htr, htr_star]
  have hnorm1 : opNorm H₁ ≤ opNorm A := by
    rw [show H₁ = (1 / 2 : ℂ) • (A + Aᴴ) from rfl, opNorm_smul]
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [hhalf]; linarith [opNorm_add_le A Aᴴ, opNorm_conjTranspose A]
  have hnorm2 : opNorm H₂ ≤ opNorm A := by
    rw [show H₂ = (-Complex.I / 2 : ℂ) • (A - Aᴴ) from rfl, opNorm_smul,
      show ‖(-Complex.I / 2 : ℂ)‖ = 1 / 2 by norm_num, sub_eq_add_neg]
    linarith [opNorm_add_le A (-Aᴴ), opNorm_neg Aᴴ, opNorm_conjTranspose A]
  obtain ⟨X₁, Y₁, hX1, hY1, hH1_eq⟩ := exists_commutator_of_isHermitian_trace_eq_zero H₁ hH1 htr1
  obtain ⟨X₂, Y₂', hX2, hY2', hH2_eq⟩ := exists_commutator_of_isHermitian_trace_eq_zero H₂ hH2 htr2
  refine ⟨X₁, Y₁, X₂, Complex.I • Y₂', hX1, hX2, hY1.trans hnorm1, ?_, ?_⟩
  · rw [opNorm_smul, Complex.norm_I, one_mul]; exact hY2'.trans hnorm2
  · have h2 : X₂ * (Complex.I • Y₂') - (Complex.I • Y₂') * X₂ = Complex.I • H₂ := by
      rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, ← hH2_eq]
    rw [← hH1_eq, h2]; ext i j; simp [H₁, H₂]
    linear_combination ((A i j - starRingEnd ℂ (A j i)) / 2) * Complex.I_sq
end Commutators
end Papers.arxiv_2511_07456
