module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Bienstock, Matias Villagra,
   "Advanced Cutting-Plane Algorithms for ACOPF", arXiv:2510.21698 (v1),
   https://arxiv.org/abs/2510.21698v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.HermitianSemidefinite
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Hermitian SDP Cutting Planes: Eigen-Cuts, Projection Cuts, and Real Coordinate Form

Linear cutting-plane outer approximations of the complex Hermitian positive semidefinite cone
$\mathbb{H}_+^n$ (`ProperCone.hermPsdCone B` inside `Matrix.HermFrobenius B`), proved under
standard Lean axioms:

1. **Eigenvector-based cuts** (`\label{eigen_cut}`, `pscc2026.tex:799-806`): sorted spectral
   decomposition (`sortedEigenvalue`, `sortedEigenvector`, `minEigenvalue`, `minEigenvector`),
   rank-one cut matrix `eigenCutMatrix`, validity (`eigenCut_valid`), violation
   (`eigenCut_eval_minEigenvector`), and exact Frobenius distance `|minEigenvalue X₀|` to the
   eigen-cut halfspace (`infDist_eigenCutHalfspace_eq_abs_minEigenvalue`).
2. **Projection-based (maximum-distance) cuts** (`\label{projection_based_cut}`,
`pscc2026.tex:811-822`): Frobenius metric
   projection `hermPsdProj`, cut normal `projCutMatrix`, Moreau–Eckart–Young positive/negative
   spectral decompositions (`hermPsdProj_eq_sum_pos_eigenvalues`,
   `projCutMatrix_eq_sum_neg_eigenvalues`), variational inequality (`proj_variational_ineq`),
   complementarity (`inner_projCutMatrix_hermPsdProj`), exact Frobenius distance
   `√(∑_{λ_i < 0} λ_i ^ 2)` to both `ProperCone.hermPsdCone B` and the projection-cut halfspace,
   and maximum-distance optimality (`infDist_cutHalfspace_le_infDist_hermPsdCone`,
   `infDist_cutHalfspace_le_infDist_projCutHalfspace`,
   `infDist_eigenCutHalfspace_le_infDist_projCutHalfspace`).
3. **Real coordinate linear form** (`\label{sdp_cuts}`, `pscc2026.tex:823-840`):
   `sdpCutLinearForm`, `inner_eq_sdpCutLinearForm`, `sdpCutLinearForm_nonneg_iff`.

The $2 \times 2$ eigen-cut/Jabr equivalence and $3 \times 3$ robustness theory live in
`Papers.arxiv_2510_21698.SdpCutsSpecial`.
-/

@[expose] public section

namespace Papers.arxiv_2510_21698

open scoped ComplexConjugate ComplexOrder Matrix

/-! ### Metric distance from a point to a homogeneous linear halfspace -/

private theorem infDist_halfspace_eq_neg_inner_div_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {a x₀ : E} (ha : a ≠ 0) (hx₀ : inner ℝ a x₀ < 0) :
    Metric.infDist x₀ {x : E | 0 ≤ inner ℝ a x} = -inner ℝ a x₀ / ‖a‖ := by
  have hnorm_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hsq_pos : 0 < ‖a‖ ^ 2 := sq_pos_of_pos hnorm_pos
  apply le_antisymm
  · let t : ℝ := -inner ℝ a x₀ / ‖a‖ ^ 2
    have ht_pos : 0 < t := div_pos (neg_pos.mpr hx₀) hsq_pos
    let x₁ : E := x₀ + t • a
    have hx₁_mem : x₁ ∈ {x : E | 0 ≤ inner ℝ a x} := by
      change 0 ≤ inner ℝ a (x₀ + t • a)
      rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
      have ht_mul : t * ‖a‖ ^ 2 = -inner ℝ a x₀ := div_mul_cancel₀ _ hsq_pos.ne'
      linarith
    calc Metric.infDist x₀ {x : E | 0 ≤ inner ℝ a x}
        ≤ dist x₀ x₁ := Metric.infDist_le_dist_of_mem hx₁_mem
      _ = ‖-(t • a)‖ := by simp [x₁, dist_eq_norm]
      _ = t * ‖a‖ := by rw [norm_neg, norm_smul, Real.norm_of_nonneg ht_pos.le]
      _ = -inner ℝ a x₀ / ‖a‖ := by dsimp [t]; field_simp [hnorm_pos.ne']
  · rw [Metric.le_infDist ⟨0, by simp⟩]
    intro x hx
    rw [div_le_iff₀ hnorm_pos]
    have hdiff : -inner ℝ a x₀ ≤ inner ℝ a (x - x₀) := by
      rw [inner_sub_right]
      linarith [show 0 ≤ inner ℝ a x from hx]
    calc -inner ℝ a x₀
        ≤ inner ℝ a (x - x₀) := hdiff
      _ ≤ ‖a‖ * ‖x - x₀‖ := real_inner_le_norm a (x - x₀)
      _ = dist x₀ x * ‖a‖ := by rw [dist_comm, dist_eq_norm, mul_comm]

/-! ### Spectral enumeration and eigenvector-based cuts -/

private noncomputable def sortedEigenvectorBasis {B : Type*} [Fintype B]
    (X₀ : Matrix.HermFrobenius B) :
    OrthonormalBasis (Fin (Fintype.card B)) ℂ (EuclideanSpace ℂ B) :=
  let _ := Classical.decEq B
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr X₀.isHermitian_toMatrix).eigenvectorBasis
    finrank_euclideanSpace

/-- Non-increasingly sorted real eigenvalues $\lambda_1 \ge \cdots \ge \lambda_n$ of a Hermitian
matrix `X₀ : Matrix.HermFrobenius B`, indexed by `Fin (Fintype.card B)`. -/
noncomputable def sortedEigenvalue {B : Type*} [Fintype B] (X₀ : Matrix.HermFrobenius B)
    (i : Fin (Fintype.card B)) : ℝ :=
  let _ := Classical.decEq B
  X₀.isHermitian_toMatrix.eigenvalues₀ i

/-- Definitional formula for `sortedEigenvalue`. -/
lemma sortedEigenvalue_def {B : Type*} [Fintype B] (X₀ : Matrix.HermFrobenius B)
    (i : Fin (Fintype.card B)) :
    sortedEigenvalue X₀ i =
      (let _ := Classical.decEq B; X₀.isHermitian_toMatrix.eigenvalues₀ i) := rfl

/-- Orthonormal eigenvectors $q_1, \dots, q_n \in \mathbb{C}^B$ of `X₀ : Matrix.HermFrobenius B`
associated with `sortedEigenvalue X₀`. -/
noncomputable def sortedEigenvector {B : Type*} [Fintype B] (X₀ : Matrix.HermFrobenius B)
    (i : Fin (Fintype.card B)) : EuclideanSpace ℂ B :=
  let _ := Classical.decEq B
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr X₀.isHermitian_toMatrix).eigenvectorBasis
    finrank_euclideanSpace i

/-- Definitional formula for `sortedEigenvector`. -/
lemma sortedEigenvector_def {B : Type*} [Fintype B] (X₀ : Matrix.HermFrobenius B)
    (i : Fin (Fintype.card B)) :
    sortedEigenvector X₀ i =
      (let _ := Classical.decEq B
       (Matrix.isSymmetric_toEuclideanLin_iff.mpr X₀.isHermitian_toMatrix).eigenvectorBasis
         finrank_euclideanSpace i) := rfl

private lemma coe_sortedEigenvectorBasis {B : Type*} [Fintype B] (X₀ : Matrix.HermFrobenius B) :
    ⇑(sortedEigenvectorBasis X₀) = sortedEigenvector X₀ := rfl

/-- `sortedEigenvalue X₀` is sorted in non-increasing (`Antitone`) order. -/
theorem sortedEigenvalue_antitone {B : Type*} [Fintype B] (X₀ : Matrix.HermFrobenius B) :
    Antitone (sortedEigenvalue X₀) := by
  let _ := Classical.decEq B
  exact X₀.isHermitian_toMatrix.eigenvalues₀_antitone

/-- The eigenvectors `sortedEigenvector X₀` form an orthonormal family in `EuclideanSpace ℂ B`. -/
theorem orthonormal_sortedEigenvector {B : Type*} [Fintype B] (X₀ : Matrix.HermFrobenius B) :
    Orthonormal ℂ (sortedEigenvector X₀) := by
  rw [← coe_sortedEigenvectorBasis]
  exact (sortedEigenvectorBasis X₀).orthonormal

/-- Each `sortedEigenvector X₀ i` has unit Euclidean norm. -/
@[simp, grind =] theorem norm_sortedEigenvector {B : Type*} [Fintype B]
    (X₀ : Matrix.HermFrobenius B) (i : Fin (Fintype.card B)) :
    ‖sortedEigenvector X₀ i‖ = 1 :=
  (orthonormal_sortedEigenvector X₀).1 i

/-- Eigenvalue–eigenvector equation `X₀ *ᵥ q_i = λ_i • q_i` for `sortedEigenvector X₀ i`. -/
theorem mulVec_sortedEigenvector {B : Type*} [Fintype B] (X₀ : Matrix.HermFrobenius B)
    (i : Fin (Fintype.card B)) :
    X₀.toMatrix *ᵥ (sortedEigenvector X₀ i).ofLp =
      (sortedEigenvalue X₀ i : ℂ) • (sortedEigenvector X₀ i).ofLp := by
  let _ := Classical.decEq B
  have happ := (Matrix.isSymmetric_toEuclideanLin_iff.mpr
    X₀.isHermitian_toMatrix).apply_eigenvectorBasis finrank_euclideanSpace i
  simpa only [sortedEigenvector, sortedEigenvalue, Matrix.IsHermitian.eigenvalues₀,
    Matrix.toLpLin_apply, WithLp.ofLp_smul, RCLike.ofReal_eq_complex_ofReal] using
    congrArg WithLp.ofLp happ

/-- Smallest eigenvalue $\lambda_n$ of `X₀ : Matrix.HermFrobenius B` on a nonempty index type
`B`. -/
noncomputable def minEigenvalue {B : Type*} [Fintype B] [Nonempty B]
    (X₀ : Matrix.HermFrobenius B) : ℝ :=
  sortedEigenvalue X₀ ⟨Fintype.card B - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩

/-- Definitional formula for `minEigenvalue`. -/
lemma minEigenvalue_def {B : Type*} [Fintype B] [Nonempty B] (X₀ : Matrix.HermFrobenius B) :
    minEigenvalue X₀ =
      sortedEigenvalue X₀ ⟨Fintype.card B - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := rfl

/-- Unit eigenvector $q_n$ associated with `minEigenvalue X₀`. -/
noncomputable def minEigenvector {B : Type*} [Fintype B] [Nonempty B]
    (X₀ : Matrix.HermFrobenius B) : EuclideanSpace ℂ B :=
  sortedEigenvector X₀ ⟨Fintype.card B - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩

/-- Definitional formula for `minEigenvector`. -/
lemma minEigenvector_def {B : Type*} [Fintype B] [Nonempty B] (X₀ : Matrix.HermFrobenius B) :
    minEigenvector X₀ =
      sortedEigenvector X₀ ⟨Fintype.card B - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := rfl

/-- `minEigenvalue X₀` is a lower bound on every `sortedEigenvalue X₀ i`. -/
theorem minEigenvalue_le_sortedEigenvalue {B : Type*} [Fintype B] [Nonempty B]
    (X₀ : Matrix.HermFrobenius B) (i : Fin (Fintype.card B)) :
    minEigenvalue X₀ ≤ sortedEigenvalue X₀ i :=
  sortedEigenvalue_antitone X₀ (Fin.le_def.mpr (Nat.le_sub_one_of_lt i.isLt))

/-- Rank-one Hermitian cut matrix $A = q q^* \in \mathbb{H}^B$ associated with a vector
`q : EuclideanSpace ℂ B`. -/
def eigenCutMatrix {B : Type*} (q : EuclideanSpace ℂ B) : Matrix.HermFrobenius B :=
  Matrix.HermFrobenius.outerSelf q

/-- Definitional formula for `eigenCutMatrix`. -/
lemma eigenCutMatrix_def {B : Type*} (q : EuclideanSpace ℂ B) :
    eigenCutMatrix q = Matrix.HermFrobenius.outerSelf q := rfl

/-- Underlying complex matrix of `eigenCutMatrix q`. -/
@[simp, grind =] lemma toMatrix_eigenCutMatrix {B : Type*} (q : EuclideanSpace ℂ B) :
    (eigenCutMatrix q).toMatrix = Matrix.vecMulVec q.ofLp (star q.ofLp) := rfl

/-- `eigenCutMatrix q` belongs to `ProperCone.hermPsdCone B`. -/
theorem eigenCutMatrix_mem_hermPsdCone {B : Type*} [Fintype B] (q : EuclideanSpace ℂ B) :
    eigenCutMatrix q ∈ ProperCone.hermPsdCone B :=
  Matrix.HermFrobenius.posSemidef_toMatrix_outerSelf q

/-- The real Frobenius inner product against `eigenCutMatrix q` equals the real quadratic form
`(star q ⬝ᵥ (X *ᵥ q)).re`. -/
@[simp, grind =] theorem eigenCut_eq_re_quadForm {B : Type*} [Fintype B]
    (q : EuclideanSpace ℂ B) (X : Matrix.HermFrobenius B) :
    inner ℝ (eigenCutMatrix q) X = (star q.ofLp ⬝ᵥ (X.toMatrix *ᵥ q.ofLp)).re := by
  rw [real_inner_comm, eigenCutMatrix_def, Matrix.HermFrobenius.inner_outerSelf_eq]

private lemma star_dotProduct_eq_inner {B : Type*} [Fintype B] (u v : EuclideanSpace ℂ B) :
    star u.ofLp ⬝ᵥ v.ofLp = inner ℂ u v := by
  rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]

private lemma star_dotProduct_self {B : Type*} [Fintype B] (q : EuclideanSpace ℂ B) :
    star q.ofLp ⬝ᵥ q.ofLp = (‖q‖ : ℂ) ^ 2 := by
  rw [star_dotProduct_eq_inner, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal]

private lemma mulVec_eigenCutMatrix {B : Type*} [Fintype B] (q v : EuclideanSpace ℂ B) :
    (eigenCutMatrix q).toMatrix *ᵥ v.ofLp = (inner ℂ q v) • q.ofLp := by
  ext k
  simp only [toMatrix_eigenCutMatrix, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
    Pi.smul_apply, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, Pi.star_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ring

private lemma inner_eigenCutMatrix_eigenCutMatrix {B : Type*} [Fintype B]
    (u v : EuclideanSpace ℂ B) :
    inner ℝ (eigenCutMatrix u) (eigenCutMatrix v) = ‖inner ℂ u v‖ ^ 2 := by
  rw [eigenCut_eq_re_quadForm, mulVec_eigenCutMatrix, dotProduct_smul,
    star_dotProduct_eq_inner, smul_eq_mul, ← inner_conj_symm v u, mul_comm, Complex.mul_conj,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma inner_eigenCutMatrix_sortedEigenvector {B : Type*} [Fintype B]
    (X₀ : Matrix.HermFrobenius B) (i j : Fin (Fintype.card B)) :
    inner ℝ (eigenCutMatrix (sortedEigenvector X₀ i))
      (eigenCutMatrix (sortedEigenvector X₀ j)) = if i = j then 1 else 0 := by
  rw [inner_eigenCutMatrix_eigenCutMatrix,
    orthonormal_iff_ite.mp (orthonormal_sortedEigenvector X₀)]
  split_ifs <;> simp

private lemma inner_sum_eigenCutMatrix_sortedEigenvector {B : Type*} [Fintype B]
    (X₀ : Matrix.HermFrobenius B) (f g : Fin (Fintype.card B) → ℝ) :
    inner ℝ (∑ i : Fin (Fintype.card B), f i • eigenCutMatrix (sortedEigenvector X₀ i))
      (∑ j : Fin (Fintype.card B), g j • eigenCutMatrix (sortedEigenvector X₀ j)) =
      ∑ i : Fin (Fintype.card B), f i * g i := by
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      inner_eigenCutMatrix_sortedEigenvector]
    simp
  · intro j _ hji
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      inner_eigenCutMatrix_sortedEigenvector]
    simp [hji.symm]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- Normalized spectral outer-product expansion $X_0 = \sum_i \lambda_i q_i q_i^*$ in
`Matrix.HermFrobenius B`. -/
theorem spectral_sum_sortedEigenvalue {B : Type*} [Fintype B] (X₀ : Matrix.HermFrobenius B) :
    X₀ = ∑ i : Fin (Fintype.card B),
      sortedEigenvalue X₀ i • eigenCutMatrix (sortedEigenvector X₀ i) := by
  let _ := Classical.decEq B
  apply Matrix.HermFrobenius.toMatrix_injective
  apply Matrix.ext_of_mulVec_single
  intro j
  let v : EuclideanSpace ℂ B := EuclideanSpace.single j (1 : ℂ)
  have hv_sum : ∑ i : Fin (Fintype.card B),
      inner ℂ (sortedEigenvector X₀ i) v • sortedEigenvector X₀ i = v := by
    simpa only [coe_sortedEigenvectorBasis] using (sortedEigenvectorBasis X₀).sum_repr' v
  have hmul : X₀.toMatrix *ᵥ v.ofLp =
      ∑ i : Fin (Fintype.card B),
        inner ℂ (sortedEigenvector X₀ i) v •
          ((sortedEigenvalue X₀ i : ℂ) • (sortedEigenvector X₀ i).ofLp) := by
    conv_lhs => rw [← hv_sum]
    rw [WithLp.ofLp_sum, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [WithLp.ofLp_smul, Matrix.mulVec_smul, mulVec_sortedEigenvector]
  have hrhs : (∑ i : Fin (Fintype.card B),
      sortedEigenvalue X₀ i • eigenCutMatrix (sortedEigenvector X₀ i)).toMatrix *ᵥ v.ofLp =
      ∑ i : Fin (Fintype.card B),
        inner ℂ (sortedEigenvector X₀ i) v •
          ((sortedEigenvalue X₀ i : ℂ) • (sortedEigenvector X₀ i).ofLp) := by
    rw [map_sum, Matrix.sum_mulVec]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, Matrix.smul_mulVec, mulVec_eigenCutMatrix]
    ext k; simp [Complex.real_smul, mul_left_comm]
  have hv_ofLp : v.ofLp = Pi.single j (1 : ℂ) := by
    ext k; simp [v, Pi.single_apply]
  simpa only [hv_ofLp] using hmul.trans hrhs.symm

/-- The real trace of `X₀ : Matrix.HermFrobenius B` equals the sum of its sorted eigenvalues. -/
theorem re_trace_eq_sum_sortedEigenvalue {B : Type*} [Fintype B] (X₀ : Matrix.HermFrobenius B) :
    (X₀.toMatrix.trace).re = ∑ i : Fin (Fintype.card B), sortedEigenvalue X₀ i := by
  have htr_outer (q : EuclideanSpace ℂ B) :
      ((eigenCutMatrix q).toMatrix.trace).re = ‖q‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [toMatrix_eigenCutMatrix, Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, RCLike.star_def, Complex.mul_conj, Complex.re_sum, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  conv_lhs => rw [spectral_sum_sortedEigenvalue X₀]
  rw [map_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul, htr_outer,
    norm_sortedEigenvector, one_pow, mul_one]

/-- `X₀.toMatrix` is positive semidefinite if and only if every `sortedEigenvalue X₀ i` is
nonnegative. -/
theorem posSemidef_iff_forall_sortedEigenvalue_nonneg {B : Type*} [Fintype B]
    (X₀ : Matrix.HermFrobenius B) :
    X₀.toMatrix.PosSemidef ↔ ∀ i : Fin (Fintype.card B), 0 ≤ sortedEigenvalue X₀ i := by
  refine ⟨fun hX i ↦ ?_, fun hnonneg ↦ ?_⟩
  · have hq := hX.re_dotProduct_nonneg (sortedEigenvector X₀ i).ofLp
    rw [RCLike.re_eq_complex_re, mulVec_sortedEigenvector, dotProduct_smul,
      star_dotProduct_self, norm_sortedEigenvector] at hq
    simpa using hq
  · rw [← ProperCone.mem_hermPsdCone_iff, spectral_sum_sortedEigenvalue X₀]
    exact Submodule.sum_mem (ProperCone.hermPsdCone B).toSubmodule fun i _ ↦
      (ProperCone.hermPsdCone B).smul_mem (eigenCutMatrix_mem_hermPsdCone _) (hnonneg i)

/-- Any Hermitian matrix `X₀` that is not positive semidefinite lives on a nonempty index type. -/
theorem nonempty_of_not_posSemidef {B : Type*} {X₀ : Matrix.HermFrobenius B}
    (hnot : ¬ X₀.toMatrix.PosSemidef) : Nonempty B := by
  by_contra hempty
  have : IsEmpty B := not_nonempty_iff.mp hempty
  have hzero : X₀.toMatrix = 0 := by ext i; exact isEmptyElim i
  exact hnot (hzero ▸ Matrix.PosSemidef.zero)

/-- A Hermitian matrix `X₀` that is not positive semidefinite has strictly negative minimum
eigenvalue `minEigenvalue X₀ < 0`. -/
theorem minEigenvalue_lt_zero_of_not_posSemidef {B : Type*} [Fintype B] [Nonempty B]
    {X₀ : Matrix.HermFrobenius B} (hnot : ¬ X₀.toMatrix.PosSemidef) :
    minEigenvalue X₀ < 0 := by
  rw [posSemidef_iff_forall_sortedEigenvalue_nonneg] at hnot
  push Not at hnot
  obtain ⟨i, hi⟩ := hnot
  exact (minEigenvalue_le_sortedEigenvalue X₀ i).trans_lt hi

/-- `minEigenvector X₀` has unit Euclidean norm. -/
@[simp, grind =] theorem norm_minEigenvector {B : Type*} [Fintype B] [Nonempty B]
    (X₀ : Matrix.HermFrobenius B) : ‖minEigenvector X₀‖ = 1 :=
  norm_sortedEigenvector X₀ _

/-- Eigenvalue–eigenvector equation `X₀ *ᵥ q_min = λ_min • q_min` for `minEigenvector X₀`. -/
theorem mulVec_minEigenvector {B : Type*} [Fintype B] [Nonempty B]
    (X₀ : Matrix.HermFrobenius B) :
    X₀.toMatrix *ᵥ (minEigenvector X₀).ofLp =
      (minEigenvalue X₀ : ℂ) • (minEigenvector X₀).ofLp :=
  mulVec_sortedEigenvector X₀ _

/-- Rayleigh-quotient lower bound: for any unit vector `q`, `minEigenvalue X₀` bounds
`inner ℝ (eigenCutMatrix q) X₀` from below. -/
theorem minEigenvalue_le_eigenCut {B : Type*} [Fintype B] [Nonempty B]
    (X₀ : Matrix.HermFrobenius B) {q : EuclideanSpace ℂ B} (hq : ‖q‖ = 1) :
    minEigenvalue X₀ ≤ inner ℝ (eigenCutMatrix q) X₀ := by
  have hparseval : ∑ i : Fin (Fintype.card B), ‖inner ℂ q (sortedEigenvector X₀ i)‖ ^ 2 = 1 := by
    have hsum := (sortedEigenvectorBasis X₀).sum_sq_norm_inner_right q
    rw [coe_sortedEigenvectorBasis] at hsum
    simp_rw [norm_inner_symm q]
    simpa only [hq, one_pow] using hsum
  have hexp : inner ℝ (eigenCutMatrix q) X₀ =
      ∑ i : Fin (Fintype.card B),
        sortedEigenvalue X₀ i * ‖inner ℂ q (sortedEigenvector X₀ i)‖ ^ 2 := by
    conv_lhs => rw [spectral_sum_sortedEigenvalue X₀]
    rw [inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_right, inner_eigenCutMatrix_eigenCutMatrix]
  rw [hexp]
  calc minEigenvalue X₀
      = minEigenvalue X₀ * 1 := (mul_one _).symm
    _ = minEigenvalue X₀ *
          ∑ i : Fin (Fintype.card B), ‖inner ℂ q (sortedEigenvector X₀ i)‖ ^ 2 := by
        rw [hparseval]
    _ = ∑ i : Fin (Fintype.card B),
          minEigenvalue X₀ * ‖inner ℂ q (sortedEigenvector X₀ i)‖ ^ 2 := Finset.mul_sum _ _ _
    _ ≤ ∑ i : Fin (Fintype.card B),
          sortedEigenvalue X₀ i * ‖inner ℂ q (sortedEigenvector X₀ i)‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (minEigenvalue_le_sortedEigenvalue X₀ i) (sq_nonneg _)

/-- Validity of the eigenvector-based cut: `0 ≤ inner ℝ (eigenCutMatrix q) X` for every
`X ∈ ProperCone.hermPsdCone B`. -/
theorem eigenCut_valid {B : Type*} [Fintype B] (q : EuclideanSpace ℂ B)
    {X : Matrix.HermFrobenius B} (hX : X ∈ ProperCone.hermPsdCone B) :
    0 ≤ inner ℝ (eigenCutMatrix q) X :=
  ProperCone.inner_nonneg_of_mem_hermPsdCone (eigenCutMatrix_mem_hermPsdCone q) hX

/-- Frobenius norm of `eigenCutMatrix q` equals `‖q‖ ^ 2`. -/
@[simp, grind =] theorem norm_eigenCutMatrix {B : Type*} [Fintype B] (q : EuclideanSpace ℂ B) :
    ‖eigenCutMatrix q‖ = ‖q‖ ^ 2 := by
  have hsq : ‖eigenCutMatrix q‖ ^ 2 = (‖q‖ ^ 2) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_eigenCutMatrix_eigenCutMatrix,
      inner_self_eq_norm_sq_to_K]
    norm_cast
    rw [abs_of_nonneg (sq_nonneg _)]
  exact (sq_eq_sq₀ (norm_nonneg _) (sq_nonneg _)).mp hsq

/-- When `q` is a unit vector, `eigenCutMatrix q` has unit Frobenius norm. -/
theorem norm_eigenCutMatrix_of_norm_eq_one {B : Type*} [Fintype B] {q : EuclideanSpace ℂ B}
    (hq : ‖q‖ = 1) : ‖eigenCutMatrix q‖ = 1 := by
  rw [norm_eigenCutMatrix, hq, one_pow]

/-- Evaluating the minimum-eigenvector cut on `X₀` itself yields `minEigenvalue X₀`. -/
@[grind =] theorem eigenCut_eval_minEigenvector {B : Type*} [Fintype B] [Nonempty B]
    (X₀ : Matrix.HermFrobenius B) :
    inner ℝ (eigenCutMatrix (minEigenvector X₀)) X₀ = minEigenvalue X₀ := by
  rw [eigenCut_eq_re_quadForm, mulVec_minEigenvector, dotProduct_smul, star_dotProduct_self,
    norm_minEigenvector]
  simp

/-- Frobenius distance from a non-PSD Hermitian matrix `X₀` to its minimum-eigenvector cut
halfspace `{X | 0 ≤ inner ℝ (eigenCutMatrix (minEigenvector X₀)) X}` equals `|minEigenvalue X₀|`. -/
theorem infDist_eigenCutHalfspace_eq_abs_minEigenvalue {B : Type*} [Fintype B] [Nonempty B]
    {X₀ : Matrix.HermFrobenius B} (hnot : ¬ X₀.toMatrix.PosSemidef) :
    Metric.infDist X₀
      {X : Matrix.HermFrobenius B | 0 ≤ inner ℝ (eigenCutMatrix (minEigenvector X₀)) X} =
      |minEigenvalue X₀| := by
  have hlt : minEigenvalue X₀ < 0 := minEigenvalue_lt_zero_of_not_posSemidef hnot
  have hnorm : ‖eigenCutMatrix (minEigenvector X₀)‖ = 1 :=
    norm_eigenCutMatrix_of_norm_eq_one (norm_minEigenvector X₀)
  have hne : eigenCutMatrix (minEigenvector X₀) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hnorm; norm_num at hnorm
  have hinner_lt : inner ℝ (eigenCutMatrix (minEigenvector X₀)) X₀ < 0 := by
    rwa [eigenCut_eval_minEigenvector]
  rw [infDist_halfspace_eq_neg_inner_div_norm hne hinner_lt, eigenCut_eval_minEigenvector,
    hnorm, div_one, abs_of_neg hlt]

/-! ### Projection-based cuts -/

/-- Frobenius metric projection $X^* = \Pi_{\mathbb{H}_+^B}(X_0)$ of `X₀ : Matrix.HermFrobenius B`
onto `ProperCone.hermPsdCone B`. -/
noncomputable def hermPsdProj {B : Type*} [Fintype B] (X₀ : Matrix.HermFrobenius B) :
    Matrix.HermFrobenius B :=
  (ProperCone.hermPsdCone B).proj X₀

/-- Definitional formula for `hermPsdProj`. -/
lemma hermPsdProj_def {B : Type*} [Fintype B] (X₀ : Matrix.HermFrobenius B) :
    hermPsdProj X₀ = (ProperCone.hermPsdCone B).proj X₀ := rfl

/-- Projection-based (maximum-distance) cut normal $A = X^* - X_0$ in `Matrix.HermFrobenius B`. -/
noncomputable def projCutMatrix {B : Type*} [Fintype B] (X₀ : Matrix.HermFrobenius B) :
    Matrix.HermFrobenius B :=
  hermPsdProj X₀ - X₀

/-- Definitional formula for `projCutMatrix`. -/
lemma projCutMatrix_def {B : Type*} [Fintype B] (X₀ : Matrix.HermFrobenius B) :
    projCutMatrix X₀ = hermPsdProj X₀ - X₀ := rfl

/-- `hermPsdProj X₀` belongs to `ProperCone.hermPsdCone B`. -/
theorem hermPsdProj_mem_hermPsdCone {B : Type*} [Fintype B] (X₀ : Matrix.HermFrobenius B) :
    hermPsdProj X₀ ∈ ProperCone.hermPsdCone B :=
  (ProperCone.hermPsdCone B).proj_mem X₀

/-- Obtuse-angle variational inequality for `hermPsdProj X₀` over `ProperCone.hermPsdCone B`. -/
theorem proj_variational_ineq {B : Type*} [Fintype B] (X₀ : Matrix.HermFrobenius B)
    {X : Matrix.HermFrobenius B} (hX : X ∈ ProperCone.hermPsdCone B) :
    inner ℝ (X₀ - hermPsdProj X₀) (X - hermPsdProj X₀) ≤ 0 :=
  ProperCone.inner_sub_proj_le_zero hX

/-- `hermPsdProj X₀` minimizes the squared Frobenius distance `‖X - X₀‖ ^ 2` over
`X ∈ ProperCone.hermPsdCone B`. -/
theorem norm_sub_hermPsdProj_sq_le {B : Type*} [Fintype B] (X₀ : Matrix.HermFrobenius B)
    {X : Matrix.HermFrobenius B} (hX : X ∈ ProperCone.hermPsdCone B) :
    ‖hermPsdProj X₀ - X₀‖ ^ 2 ≤ ‖X - X₀‖ ^ 2 := by
  have hdecomp : X - X₀ = (X - hermPsdProj X₀) + (hermPsdProj X₀ - X₀) := by abel
  have hvar : 0 ≤ inner ℝ (X - hermPsdProj X₀) (hermPsdProj X₀ - X₀) := by
    rw [show hermPsdProj X₀ - X₀ = -(X₀ - hermPsdProj X₀) by abel, inner_neg_right,
      real_inner_comm]
    linarith [proj_variational_ineq X₀ hX]
  rw [hdecomp, norm_add_sq_real]
  nlinarith [sq_nonneg ‖X - hermPsdProj X₀‖]

/-- Unique Frobenius-norm-squared minimizer characterization of `hermPsdProj X₀` over
`ProperCone.hermPsdCone B`. -/
theorem eq_hermPsdProj_iff_forall_norm_sub_sq_le {B : Type*} [Fintype B]
    {X₀ XStar : Matrix.HermFrobenius B} :
    XStar = hermPsdProj X₀ ↔
      XStar ∈ ProperCone.hermPsdCone B ∧
        ∀ X ∈ ProperCone.hermPsdCone B, ‖XStar - X₀‖ ^ 2 ≤ ‖X - X₀‖ ^ 2 := by
  refine ⟨?_, fun ⟨hmem, hmin⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨hermPsdProj_mem_hermPsdCone X₀, fun _ hX ↦ norm_sub_hermPsdProj_sq_le X₀ hX⟩
  · have hle : ‖XStar - X₀‖ ^ 2 ≤ ‖hermPsdProj X₀ - X₀‖ ^ 2 :=
      hmin (hermPsdProj X₀) (hermPsdProj_mem_hermPsdCone X₀)
    have hdecomp : XStar - X₀ = (XStar - hermPsdProj X₀) + (hermPsdProj X₀ - X₀) := by abel
    have hvar : 0 ≤ inner ℝ (XStar - hermPsdProj X₀) (hermPsdProj X₀ - X₀) := by
      rw [show hermPsdProj X₀ - X₀ = -(X₀ - hermPsdProj X₀) by abel, inner_neg_right,
        real_inner_comm]
      linarith [proj_variational_ineq X₀ hmem]
    rw [hdecomp, norm_add_sq_real] at hle
    have hzero : ‖XStar - hermPsdProj X₀‖ ^ 2 ≤ 0 := by nlinarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm hzero (sq_nonneg _))))

private theorem moreau_spectral_split {B : Type*} [Fintype B] (X₀ : Matrix.HermFrobenius B) :
    (∑ i : Fin (Fintype.card B),
        (if 0 < sortedEigenvalue X₀ i then sortedEigenvalue X₀ i else 0) •
          eigenCutMatrix (sortedEigenvector X₀ i)) = hermPsdProj X₀ ∧
    (∑ i : Fin (Fintype.card B),
        (if sortedEigenvalue X₀ i < 0 then sortedEigenvalue X₀ i else 0) •
          eigenCutMatrix (sortedEigenvector X₀ i)) =
      (ProperCone.hermPsdCone B).polar.proj X₀ := by
  rw [hermPsdProj_def, ProperCone.eq_proj_and_polar_proj_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Submodule.sum_mem (ProperCone.hermPsdCone B).toSubmodule fun i _ ↦ ?_
    refine (ProperCone.hermPsdCone B).smul_mem (eigenCutMatrix_mem_hermPsdCone _) ?_
    split_ifs with h
    · exact h.le
    · exact le_rfl
  · rw [ProperCone.mem_polar_iff_neg_mem_innerDual, ProperCone.innerDual_hermPsdCone,
      ← Finset.sum_neg_distrib]
    refine Submodule.sum_mem (ProperCone.hermPsdCone B).toSubmodule fun i _ ↦ ?_
    rw [← neg_smul]
    refine (ProperCone.hermPsdCone B).smul_mem (eigenCutMatrix_mem_hermPsdCone _) ?_
    split_ifs with h
    · linarith
    · simp
  · rw [inner_sum_eigenCutMatrix_sortedEigenvector]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    split_ifs with hpos hneg
    · exact False.elim (lt_asymm hpos hneg)
    · ring
    · ring
    · ring
  · conv_lhs => rw [spectral_sum_sortedEigenvalue X₀]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← add_smul]
    congr 1
    rcases lt_trichotomy (sortedEigenvalue X₀ i) 0 with hlt | heq | hgt
    · have hnot : ¬ (0 < sortedEigenvalue X₀ i) := not_lt.mpr hlt.le
      simp [hlt, hnot]
    · simp [heq]
    · have hnot : ¬ (sortedEigenvalue X₀ i < 0) := not_lt.mpr hgt.le
      simp [hgt, hnot]

/-- Moreau–Eckart–Young positive spectral decomposition
$X^* = \sum_{\lambda_i > 0} \lambda_i q_i q_i^*$ of `hermPsdProj X₀`. -/
theorem hermPsdProj_eq_sum_pos_eigenvalues {B : Type*} [Fintype B]
    (X₀ : Matrix.HermFrobenius B) :
    hermPsdProj X₀ = ∑ i : Fin (Fintype.card B),
      (if 0 < sortedEigenvalue X₀ i then sortedEigenvalue X₀ i else 0) •
        eigenCutMatrix (sortedEigenvector X₀ i) :=
  (moreau_spectral_split X₀).1.symm

/-- Moreau–Eckart–Young negative spectral decomposition
$X^* - X_0 = \sum_{\lambda_i < 0} (-\lambda_i) q_i q_i^*$ of `projCutMatrix X₀`. -/
theorem projCutMatrix_eq_sum_neg_eigenvalues {B : Type*} [Fintype B]
    (X₀ : Matrix.HermFrobenius B) :
    projCutMatrix X₀ = ∑ i : Fin (Fintype.card B),
      (if sortedEigenvalue X₀ i < 0 then -sortedEigenvalue X₀ i else 0) •
        eigenCutMatrix (sortedEigenvector X₀ i) := by
  have hpol : projCutMatrix X₀ = -(ProperCone.hermPsdCone B).polar.proj X₀ := by
    have hsum := (ProperCone.hermPsdCone B).add_polar_proj_eq_self X₀
    rw [projCutMatrix_def, hermPsdProj_def]
    nth_rw 2 [← hsum]
    abel
  rw [hpol, ← (moreau_spectral_split X₀).2, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← neg_smul]
  congr 1
  split_ifs <;> ring

/-- Cone complementarity orthogonality `inner ℝ (projCutMatrix X₀) (hermPsdProj X₀) = 0`. -/
@[simp, grind =] theorem inner_projCutMatrix_hermPsdProj {B : Type*} [Fintype B]
    (X₀ : Matrix.HermFrobenius B) :
    inner ℝ (projCutMatrix X₀) (hermPsdProj X₀) = 0 := by
  rw [projCutMatrix_def, hermPsdProj_def,
    show (ProperCone.hermPsdCone B).proj X₀ - X₀ =
      -(X₀ - (ProperCone.hermPsdCone B).proj X₀) by abel,
    inner_neg_left, (ProperCone.hermPsdCone B).inner_sub_proj_self, neg_zero]

/-- `projCutMatrix X₀` belongs to `ProperCone.hermPsdCone B`. -/
theorem projCutMatrix_mem_hermPsdCone {B : Type*} [Fintype B] (X₀ : Matrix.HermFrobenius B) :
    projCutMatrix X₀ ∈ ProperCone.hermPsdCone B := by
  have hpol := (ProperCone.hermPsdCone B).sub_proj_mem_polar X₀
  rw [ProperCone.mem_polar_iff_neg_mem_innerDual, ProperCone.innerDual_hermPsdCone] at hpol
  rwa [show -(X₀ - (ProperCone.hermPsdCone B).proj X₀) = projCutMatrix X₀ by
    rw [projCutMatrix_def, hermPsdProj_def]; abel] at hpol

/-- Validity of the projection-based cut: `0 ≤ inner ℝ (projCutMatrix X₀) X` for every
`X ∈ ProperCone.hermPsdCone B`. -/
theorem projCut_valid {B : Type*} [Fintype B] (X₀ : Matrix.HermFrobenius B)
    {X : Matrix.HermFrobenius B} (hX : X ∈ ProperCone.hermPsdCone B) :
    0 ≤ inner ℝ (projCutMatrix X₀) X :=
  ProperCone.inner_nonneg_of_mem_hermPsdCone (projCutMatrix_mem_hermPsdCone X₀) hX

/-- `projCutMatrix X₀ = 0` if and only if `X₀.toMatrix` is positive semidefinite. -/
@[simp, grind =] theorem projCutMatrix_eq_zero_iff {B : Type*} [Fintype B]
    {X₀ : Matrix.HermFrobenius B} :
    projCutMatrix X₀ = 0 ↔ X₀.toMatrix.PosSemidef := by
  rw [projCutMatrix_def, sub_eq_zero, hermPsdProj_def, ProperCone.proj_eq_self_iff,
    ProperCone.mem_hermPsdCone_iff]

/-- Squared Frobenius norm of `projCutMatrix X₀` equals the sum of squares of the strictly
negative eigenvalues of `X₀`. -/
theorem norm_sq_projCutMatrix_eq_sum_neg_sq {B : Type*} [Fintype B]
    (X₀ : Matrix.HermFrobenius B) :
    ‖projCutMatrix X₀‖ ^ 2 =
      ∑ i ∈ Finset.univ.filter (fun i ↦ sortedEigenvalue X₀ i < 0),
        (sortedEigenvalue X₀ i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, projCutMatrix_eq_sum_neg_eigenvalues,
    inner_sum_eigenCutMatrix_sortedEigenvector, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> ring

/-- Evaluating the projection-cut functional on `X₀` gives $-\sum_{\lambda_i < 0} \lambda_i^2$. -/
theorem projCut_eval_self {B : Type*} [Fintype B] (X₀ : Matrix.HermFrobenius B) :
    inner ℝ (projCutMatrix X₀) X₀ =
      - ∑ i ∈ Finset.univ.filter (fun i ↦ sortedEigenvalue X₀ i < 0),
          (sortedEigenvalue X₀ i) ^ 2 := by
  have hx₀ : X₀ = hermPsdProj X₀ - projCutMatrix X₀ := by
    rw [projCutMatrix_def]; abel
  nth_rw 2 [hx₀]
  rw [inner_sub_right, inner_projCutMatrix_hermPsdProj, zero_sub, real_inner_self_eq_norm_sq,
    norm_sq_projCutMatrix_eq_sum_neg_sq]

/-- Frobenius distance from `X₀` to `ProperCone.hermPsdCone B` equals
$\sqrt{\sum_{\lambda_i < 0} \lambda_i^2}$. -/
theorem infDist_hermPsdCone_eq_sqrt_sum_neg_sq {B : Type*} [Fintype B]
    (X₀ : Matrix.HermFrobenius B) :
    Metric.infDist X₀ (ProperCone.hermPsdCone B : Set (Matrix.HermFrobenius B)) =
      Real.sqrt (∑ i ∈ Finset.univ.filter (fun i ↦ sortedEigenvalue X₀ i < 0),
        (sortedEigenvalue X₀ i) ^ 2) := by
  rw [Metric.infDist_eq_iInf]
  simp_rw [dist_eq_norm]
  rw [← (ProperCone.hermPsdCone B).norm_sub_proj_eq_iInf X₀, norm_sub_rev,
    ← hermPsdProj_def, ← projCutMatrix_def, ← Real.sqrt_sq (norm_nonneg _),
    norm_sq_projCutMatrix_eq_sum_neg_sq]

/-- Frobenius distance from a non-PSD matrix `X₀` to its projection-cut halfspace
`{X | 0 ≤ inner ℝ (projCutMatrix X₀) X}` equals $\sqrt{\sum_{\lambda_i < 0} \lambda_i^2}$,
matching its Frobenius distance to `ProperCone.hermPsdCone B`. -/
theorem infDist_projCutHalfspace_eq_sqrt_sum_neg_sq {B : Type*} [Fintype B]
    {X₀ : Matrix.HermFrobenius B} (hnot : ¬ X₀.toMatrix.PosSemidef) :
    Metric.infDist X₀ {X : Matrix.HermFrobenius B | 0 ≤ inner ℝ (projCutMatrix X₀) X} =
      Real.sqrt (∑ i ∈ Finset.univ.filter (fun i ↦ sortedEigenvalue X₀ i < 0),
        (sortedEigenvalue X₀ i) ^ 2) := by
  have hne : projCutMatrix X₀ ≠ 0 := projCutMatrix_eq_zero_iff.not.mpr hnot
  have hnorm_pos : 0 < ‖projCutMatrix X₀‖ := norm_pos_iff.mpr hne
  have hinner_eq : inner ℝ (projCutMatrix X₀) X₀ = -‖projCutMatrix X₀‖ ^ 2 := by
    rw [projCut_eval_self, norm_sq_projCutMatrix_eq_sum_neg_sq]
  have hinner_lt : inner ℝ (projCutMatrix X₀) X₀ < 0 := by
    rw [hinner_eq]; linarith [sq_pos_of_pos hnorm_pos]
  rw [infDist_halfspace_eq_neg_inner_div_norm hne hinner_lt, hinner_eq, neg_neg, sq,
    mul_div_cancel_right₀ _ hnorm_pos.ne', ← Real.sqrt_sq (norm_nonneg _),
    norm_sq_projCutMatrix_eq_sum_neg_sq]

/-! ### Maximum-distance optimality of projection-based cuts -/

/-- Any valid PSD cut halfspace `{X | 0 ≤ inner ℝ A X}` (with `A ∈ ProperCone.hermPsdCone B`)
contains `ProperCone.hermPsdCone B`, so the Frobenius distance from `X₀` to the halfspace is at
most the Frobenius distance from `X₀` to `ProperCone.hermPsdCone B`. -/
theorem infDist_cutHalfspace_le_infDist_hermPsdCone {B : Type*} [Fintype B]
    (X₀ : Matrix.HermFrobenius B) {A : Matrix.HermFrobenius B}
    (hA : A ∈ ProperCone.hermPsdCone B) :
    Metric.infDist X₀ {X : Matrix.HermFrobenius B | 0 ≤ inner ℝ A X} ≤
      Metric.infDist X₀ (ProperCone.hermPsdCone B : Set (Matrix.HermFrobenius B)) :=
  Metric.infDist_le_infDist_of_subset
    (fun _ hX ↦ ProperCone.inner_nonneg_of_mem_hermPsdCone hA hX)
    (ProperCone.hermPsdCone B).nonempty

/-- Maximum-distance optimality of the projection-based cut: for any non-PSD matrix `X₀` and any
valid PSD cut normal `A ∈ ProperCone.hermPsdCone B`, the Frobenius distance from `X₀` to the cut
halfspace `{X | 0 ≤ inner ℝ A X}` is at most the Frobenius distance to the projection-cut
halfspace `{X | 0 ≤ inner ℝ (projCutMatrix X₀) X}`. -/
theorem infDist_cutHalfspace_le_infDist_projCutHalfspace {B : Type*} [Fintype B]
    {X₀ : Matrix.HermFrobenius B} (hnot : ¬ X₀.toMatrix.PosSemidef)
    {A : Matrix.HermFrobenius B} (hA : A ∈ ProperCone.hermPsdCone B) :
    Metric.infDist X₀ {X : Matrix.HermFrobenius B | 0 ≤ inner ℝ A X} ≤
      Metric.infDist X₀ {X : Matrix.HermFrobenius B | 0 ≤ inner ℝ (projCutMatrix X₀) X} := by
  calc Metric.infDist X₀ {X : Matrix.HermFrobenius B | 0 ≤ inner ℝ A X}
      ≤ Metric.infDist X₀ (ProperCone.hermPsdCone B : Set (Matrix.HermFrobenius B)) :=
        infDist_cutHalfspace_le_infDist_hermPsdCone X₀ hA
    _ = Metric.infDist X₀ {X : Matrix.HermFrobenius B | 0 ≤ inner ℝ (projCutMatrix X₀) X} := by
        rw [infDist_hermPsdCone_eq_sqrt_sum_neg_sq,
          infDist_projCutHalfspace_eq_sqrt_sum_neg_sq hnot]

/-- The projection-based cut separates a non-PSD matrix `X₀` by at least the Frobenius distance
achieved by the minimum-eigenvector cut. -/
theorem infDist_eigenCutHalfspace_le_infDist_projCutHalfspace {B : Type*} [Fintype B] [Nonempty B]
    {X₀ : Matrix.HermFrobenius B} (hnot : ¬ X₀.toMatrix.PosSemidef) :
    Metric.infDist X₀
        {X : Matrix.HermFrobenius B | 0 ≤ inner ℝ (eigenCutMatrix (minEigenvector X₀)) X} ≤
      Metric.infDist X₀ {X : Matrix.HermFrobenius B | 0 ≤ inner ℝ (projCutMatrix X₀) X} :=
  infDist_cutHalfspace_le_infDist_projCutHalfspace hnot
    (eigenCutMatrix_mem_hermPsdCone (minEigenvector X₀))

/-! ### Cut computations in real bus and branch variables -/

/-- Explicit real linear form representing a Hermitian SDP cut `0 ≤ inner ℝ A X` in terms of bus
squared-voltage variables `vSq k` and upper-triangular branch variables `c k m`, `s k m`
(`k < m`). -/
noncomputable def sdpCutLinearForm {B : Type*} [Fintype B] [LinearOrder B]
    (A : Matrix.HermFrobenius B) (vSq : B → ℝ) (c s : B → B → ℝ) : ℝ :=
  (∑ k : B, (A.toMatrix k k).re * vSq k) +
    ∑ p ∈ Finset.univ.filter (fun p : B × B ↦ p.1 < p.2),
      2 * ((A.toMatrix p.1 p.2).re * c p.1 p.2 + (A.toMatrix p.1 p.2).im * s p.1 p.2)

/-- Definitional formula for `sdpCutLinearForm`. -/
lemma sdpCutLinearForm_def {B : Type*} [Fintype B] [LinearOrder B]
    (A : Matrix.HermFrobenius B) (vSq : B → ℝ) (c s : B → B → ℝ) :
    sdpCutLinearForm A vSq c s =
      (∑ k : B, (A.toMatrix k k).re * vSq k) +
        ∑ p ∈ Finset.univ.filter (fun p : B × B ↦ p.1 < p.2),
          2 * ((A.toMatrix p.1 p.2).re * c p.1 p.2 + (A.toMatrix p.1 p.2).im * s p.1 p.2) := rfl

private lemma im_diag_eq_zero {B : Type*} (A : Matrix.HermFrobenius B) (k : B) :
    (A.toMatrix k k).im = 0 := by
  have hdiag := A.isHermitian_toMatrix.coe_re_apply_self k
  have him := congrArg Complex.im hdiag
  simpa using him.symm

/-- For any Hermitian matrices `A, X : Matrix.HermFrobenius B`, the real Frobenius inner product
`inner ℝ A X` equals `sdpCutLinearForm A` evaluated on `(X k k).re`, `(X k m).re`, `(X k m).im`. -/
theorem inner_eq_sdpCutLinearForm {B : Type*} [Fintype B] [LinearOrder B]
    (A X : Matrix.HermFrobenius B) :
    inner ℝ A X = sdpCutLinearForm A
      (fun k ↦ (X.toMatrix k k).re)
      (fun k m ↦ (X.toMatrix k m).re)
      (fun k m ↦ (X.toMatrix k m).im) := by
  rw [Matrix.HermFrobenius.inner_eq_re_sum, ← Fintype.sum_prod_type', sdpCutLinearForm_def]
  let f : B × B → ℝ := fun p ↦ (conj (A.toMatrix p.1 p.2) * X.toMatrix p.1 p.2).re
  change ∑ p : B × B, f p = _
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : B × B ↦ p.1 = p.2)]
  congr 1
  · have hbij : ∑ p ∈ Finset.univ.filter (fun p : B × B ↦ p.1 = p.2), f p =
        ∑ k : B, f (k, k) := by
      symm
      refine Finset.sum_bij (fun k _ ↦ (k, k))
        (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
        (fun a _ b _ hab ↦ congrArg Prod.fst hab)
        (fun ⟨a, b⟩ hp ↦ ⟨a, Finset.mem_univ a, Prod.ext rfl (Finset.mem_filter.mp hp).2⟩)
        (fun _ _ ↦ rfl)
    rw [hbij]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [f, Complex.mul_re, Complex.conj_re, Complex.conj_im, im_diag_eq_zero]
    ring
  · have hpart : Finset.univ.filter (fun p : B × B ↦ ¬ p.1 = p.2) =
        Finset.univ.filter (fun p : B × B ↦ p.1 < p.2) ∪
          Finset.univ.filter (fun p : B × B ↦ p.2 < p.1) := by
      ext ⟨k, m⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      exact ne_iff_lt_or_gt
    have hdisj : Disjoint (Finset.univ.filter (fun p : B × B ↦ p.1 < p.2))
        (Finset.univ.filter (fun p : B × B ↦ p.2 < p.1)) := by
      rw [Finset.disjoint_filter]
      intro p _ h1 h2
      exact lt_asymm h1 h2
    rw [hpart, Finset.sum_union hdisj]
    have hswap : ∑ p ∈ Finset.univ.filter (fun p : B × B ↦ p.2 < p.1), f p =
        ∑ p ∈ Finset.univ.filter (fun p : B × B ↦ p.1 < p.2), f (p.2, p.1) := by
      refine Finset.sum_bij (fun p _ ↦ (p.2, p.1))
        (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
        (fun ⟨a1, a2⟩ _ ⟨b1, b2⟩ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        (fun ⟨a, b⟩ hp ↦ ⟨(b, a),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ⟨k, m⟩ _ ↦ ?_
    have hAkm : A.toMatrix m k = conj (A.toMatrix k m) := by
      simpa only [Matrix.conjTranspose_apply, RCLike.star_def] using
        congrFun (congrFun A.isHermitian_toMatrix.symm m) k
    have hXkm : X.toMatrix m k = conj (X.toMatrix k m) := by
      simpa only [Matrix.conjTranspose_apply, RCLike.star_def] using
        congrFun (congrFun X.isHermitian_toMatrix.symm m) k
    simp only [f, hAkm, hXkm, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring

/-- Coordinate reformulation of the linear SDP cut `0 ≤ inner ℝ A X`. -/
theorem sdpCutLinearForm_nonneg_iff {B : Type*} [Fintype B] [LinearOrder B]
    (A X : Matrix.HermFrobenius B) :
    0 ≤ sdpCutLinearForm A
        (fun k ↦ (X.toMatrix k k).re)
        (fun k m ↦ (X.toMatrix k m).re)
        (fun k m ↦ (X.toMatrix k m).im) ↔
      0 ≤ inner ℝ A X := by
  rw [inner_eq_sdpCutLinearForm]

end Papers.arxiv_2510_21698
