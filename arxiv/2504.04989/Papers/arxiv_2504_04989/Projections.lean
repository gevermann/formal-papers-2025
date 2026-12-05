module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malihe Nobakht Kooshkghazi, Salman
   Ahmadi-Asl, Andre L. F. de Almeida, "Randomized block Krylov method for approximation of
   truncated tensor SVD", arXiv:2504.04989, https://arxiv.org/abs/2504.04989. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04989.Norms

import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Matrix.Spectrum

/-!
# T-Projections, T-Orthogonal Projections, and Power Inequalities

Builds T-projections, T-orthogonal projections, spectral-norm characterizations of orthogonal
projections, and the power-iteration spectral-norm inequality (Lemma 9) of `arXiv:2504.04989`
directly on `Matrix.tMul`, `Matrix.IsTSymmetric`, `Matrix.IsTOrthonormalCols`,
`Matrix.IsTOrthogonal`, and `tSpectralNorm` under standard Lean axioms.

## Main declarations

- `IsTProjection`, `isTProjection_def`, `isTProjection_iff`.
- `IsTOrthogonalProjection`, `isTOrthogonalProjection_def`, `isTOrthogonalProjection_iff`,
  `IsTOrthogonalProjection.isTSymmetric`, `IsTOrthogonalProjection.isTProjection`,
  `IsTOrthogonalProjection.tCirc_isHermitian`, `IsTOrthogonalProjection.tCirc_mul_self`.
- `isTOrthogonalProjection_zero`, `isTOrthogonalProjection_tIdentity`,
  `IsTOrthogonalProjection.tIdentity_sub`, `IsTOrthogonalProjection.conj_isTOrthogonal`,
  `isTOrthogonalProjection_tMul_tTranspose`.
- `IsTOrthogonalProjection.tSpectralNorm_le_one`,
  `IsTOrthogonalProjection.tSpectralNorm_eq_one_of_ne_zero`.
- **Lemma 9**: `tSpectralNorm_tMul_le_pow`.

## Source correspondence

- `elsarticle-template-num.tex`, Section 4:
  - Definitions 12--13 (lines 515--520): `IsTProjection`, `IsTOrthogonalProjection`.
  - Lemma 9 (, line 566): `tSpectralNorm_tMul_le_pow`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2504_04989

private lemma dotProduct_mulVec_eq {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (v : m → ℝ) (w : n → ℝ) :
    v ⬝ᵥ (M *ᵥ w) = (Mᵀ *ᵥ v) ⬝ᵥ w := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

/-- A square third-order tensor `P` is a T-projection if `P * P = P` (Definition 12). -/
def IsTProjection {n n₃ : ℕ} {R : Type*} [Semiring R]
    (P : Fin n₃ → Matrix (Fin n) (Fin n) R) : Prop :=
  Matrix.tMul P P = P

theorem isTProjection_def {n n₃ : ℕ} {R : Type*} [Semiring R]
    (P : Fin n₃ → Matrix (Fin n) (Fin n) R) :
    IsTProjection P ↔ Matrix.tMul P P = P := by exact Iff.rfl

@[simp, grind =]
theorem isTProjection_iff {n n₃ : ℕ} {R : Type*} [Semiring R]
    {P : Fin n₃ → Matrix (Fin n) (Fin n) R} :
    IsTProjection P ↔ Matrix.tMul P P = P := by exact Iff.rfl

/-- A square third-order tensor `P` is a T-orthogonal projection if it is both T-symmetric
and a T-projection (Definition 13). -/
def IsTOrthogonalProjection {n n₃ : ℕ} {R : Type*} [Semiring R]
    (P : Fin n₃ → Matrix (Fin n) (Fin n) R) : Prop :=
  Matrix.IsTSymmetric P ∧ IsTProjection P

theorem isTOrthogonalProjection_def {n n₃ : ℕ} {R : Type*} [Semiring R]
    (P : Fin n₃ → Matrix (Fin n) (Fin n) R) :
    IsTOrthogonalProjection P ↔ Matrix.IsTSymmetric P ∧ IsTProjection P := by exact Iff.rfl

@[simp, grind =]
theorem isTOrthogonalProjection_iff {n n₃ : ℕ} {R : Type*} [Semiring R]
    {P : Fin n₃ → Matrix (Fin n) (Fin n) R} :
    IsTOrthogonalProjection P ↔ Matrix.IsTSymmetric P ∧ IsTProjection P := by exact Iff.rfl

theorem IsTOrthogonalProjection.isTSymmetric {n n₃ : ℕ} {R : Type*} [Semiring R]
    {P : Fin n₃ → Matrix (Fin n) (Fin n) R} (hP : IsTOrthogonalProjection P) :
    Matrix.IsTSymmetric P :=
  hP.1

theorem IsTOrthogonalProjection.isTProjection {n n₃ : ℕ} {R : Type*} [Semiring R]
    {P : Fin n₃ → Matrix (Fin n) (Fin n) R} (hP : IsTOrthogonalProjection P) :
    IsTProjection P :=
  hP.2

theorem IsTOrthogonalProjection.tCirc_isHermitian {n n₃ : ℕ}
    {P : Fin n₃ → Matrix (Fin n) (Fin n) ℝ} (hP : IsTOrthogonalProjection P) :
    (Matrix.tCirc P).IsHermitian := by
  rcases Nat.eq_zero_or_pos n₃ with rfl | hn₃
  · ext ⟨k, _⟩; exact k.elim0
  · have : NeZero n₃ := ⟨hn₃.ne'⟩
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      ← Matrix.tCirc_tTranspose, Matrix.isTSymmetric_iff.mp hP.1]

theorem IsTOrthogonalProjection.tCirc_mul_self {n n₃ : ℕ} {R : Type*} [Semiring R]
    {P : Fin n₃ → Matrix (Fin n) (Fin n) R} (hP : IsTOrthogonalProjection P) :
    Matrix.tCirc P * Matrix.tCirc P = Matrix.tCirc P := by
  rcases Nat.eq_zero_or_pos n₃ with rfl | hn₃
  · ext ⟨k, _⟩; exact k.elim0
  · have : NeZero n₃ := ⟨hn₃.ne'⟩
    rw [← Matrix.tCirc_tMul, isTProjection_iff.mp hP.2]

theorem isTOrthogonalProjection_zero {n n₃ : ℕ} {R : Type*} [Semiring R] :
    IsTOrthogonalProjection (0 : Fin n₃ → Matrix (Fin n) (Fin n) R) := by
  rw [isTOrthogonalProjection_iff]
  refine ⟨Matrix.isTSymmetric_zero, ?_⟩
  rw [isTProjection_iff]
  ext k i j
  simp [Matrix.tMul_entry]

theorem isTOrthogonalProjection_tIdentity {n n₃ : ℕ} [NeZero n₃] {R : Type*} [Semiring R] :
    IsTOrthogonalProjection (Matrix.tIdentity (Fin n) n₃ R) := by
  simp [isTOrthogonalProjection_iff]

/-- The orthogonal complement `I - P` of a T-orthogonal projection `P` is a T-orthogonal
projection. -/
theorem IsTOrthogonalProjection.tIdentity_sub {n n₃ : ℕ} [NeZero n₃] {R : Type*} [Ring R]
    {P : Fin n₃ → Matrix (Fin n) (Fin n) R} (hP : IsTOrthogonalProjection P) :
    IsTOrthogonalProjection (Matrix.tIdentity (Fin n) n₃ R - P) := by
  rw [isTOrthogonalProjection_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.isTSymmetric_iff, Matrix.tTranspose_sub, Matrix.tTranspose_tIdentity,
      Matrix.isTSymmetric_iff.mp hP.1]
  · rw [isTProjection_iff, Matrix.sub_tMul, Matrix.tMul_sub, Matrix.tMul_sub,
      Matrix.tIdentity_tMul, Matrix.tIdentity_tMul, Matrix.tMul_tIdentity,
      isTProjection_iff.mp hP.2, sub_self, sub_zero]

/-- Orthogonal conjugation `Uᵀ * P * U` of a T-orthogonal projection `P` by a T-orthogonal
tensor `U` is a T-orthogonal projection. -/
theorem IsTOrthogonalProjection.conj_isTOrthogonal {n n₃ : ℕ} [NeZero n₃]
    {R : Type*} [CommSemiring R] {P U : Fin n₃ → Matrix (Fin n) (Fin n) R}
    (hP : IsTOrthogonalProjection P) (hU : Matrix.IsTOrthogonal U) :
    IsTOrthogonalProjection (Matrix.tMul (Matrix.tMul (Matrix.tTranspose U) P) U) := by
  rw [isTOrthogonalProjection_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.isTSymmetric_iff, Matrix.tTranspose_tMul, Matrix.tTranspose_tMul,
      Matrix.tTranspose_tTranspose, Matrix.isTSymmetric_iff.mp hP.1, Matrix.tMul_assoc]
  · rw [isTProjection_iff]
    calc
      Matrix.tMul (Matrix.tMul (Matrix.tMul (Matrix.tTranspose U) P) U)
          (Matrix.tMul (Matrix.tMul (Matrix.tTranspose U) P) U) =
        Matrix.tMul (Matrix.tTranspose U)
          (Matrix.tMul P (Matrix.tMul (Matrix.tMul U (Matrix.tTranspose U))
            (Matrix.tMul P U))) := by
        simp only [Matrix.tMul_assoc]
      _ = Matrix.tMul (Matrix.tTranspose U) (Matrix.tMul (Matrix.tMul P P) U) := by
        rw [(Matrix.isTOrthogonal_iff.mp hU).2, Matrix.tIdentity_tMul, Matrix.tMul_assoc]
      _ = Matrix.tMul (Matrix.tMul (Matrix.tTranspose U) P) U := by
        rw [isTProjection_iff.mp hP.2, Matrix.tMul_assoc]

/-- For any tensor `Q` with orthonormal lateral slices (`Qᵀ * Q = I`), `Q * Qᵀ` is a
T-orthogonal projection. -/
theorem isTOrthogonalProjection_tMul_tTranspose {n r n₃ : ℕ} [NeZero n₃]
    {R : Type*} [CommSemiring R] {Q : Fin n₃ → Matrix (Fin n) (Fin r) R}
    (hQ : Matrix.IsTOrthonormalCols Q) :
    IsTOrthogonalProjection (Matrix.tMul Q (Matrix.tTranspose Q)) := by
  rw [isTOrthogonalProjection_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.isTSymmetric_iff, Matrix.tTranspose_tMul, Matrix.tTranspose_tTranspose]
  · rw [isTProjection_iff, Matrix.tMul_assoc, ← Matrix.tMul_assoc (Matrix.tTranspose Q),
      Matrix.isTOrthonormalCols_iff.mp hQ, Matrix.tIdentity_tMul]

theorem IsTOrthogonalProjection.tSpectralNorm_le_one {n n₃ : ℕ}
    {P : Fin n₃ → Matrix (Fin n) (Fin n) ℝ} (hP : IsTOrthogonalProjection P) :
    tSpectralNorm P ≤ 1 := by
  have hsq : tSpectralNorm P ^ 2 = tSpectralNorm P := by
    rw [tSpectralNorm_sq_eq_tTranspose_tMul_self, Matrix.isTSymmetric_iff.mp hP.1,
      isTProjection_iff.mp hP.2]
  nlinarith [tSpectralNorm_nonneg P]

theorem IsTOrthogonalProjection.tSpectralNorm_eq_one_of_ne_zero {n n₃ : ℕ}
    {P : Fin n₃ → Matrix (Fin n) (Fin n) ℝ} (hP : IsTOrthogonalProjection P) (hne : P ≠ 0) :
    tSpectralNorm P = 1 := by
  have hsq : tSpectralNorm P ^ 2 = tSpectralNorm P := by
    rw [tSpectralNorm_sq_eq_tTranspose_tMul_self, Matrix.isTSymmetric_iff.mp hP.1,
      isTProjection_iff.mp hP.2]
  have hpos : 0 < tSpectralNorm P :=
    lt_of_le_of_ne (tSpectralNorm_nonneg P) (Ne.symm (mt tSpectralNorm_eq_zero_iff.mp hne))
  nlinarith

private lemma jensen_subprob_pow {N : Type*} [Fintype N] (w d : N → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i ≤ 1) (hd : ∀ i, 0 ≤ d i) (k : ℕ) (hk : 1 ≤ k) :
    (∑ i, w i * d i) ^ k ≤ ∑ i, w i * d i ^ k := by
  set S : ℝ := ∑ i, w i
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ hw i
  rcases eq_or_lt_of_le hS_nonneg with hS0 | hSpos
  · have hwi : ∀ i, w i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hw j).mp hS0.symm i (Finset.mem_univ i)
    simp [hwi, zero_pow (by omega : k ≠ 0)]
  · have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ k) := convexOn_pow k
    have hjen := hconv.map_sum_le (t := Finset.univ) (w := fun i ↦ w i / S) (p := d)
      (fun i _ ↦ div_nonneg (hw i) hS_nonneg)
      (by rw [← Finset.sum_div, div_self hSpos.ne'])
      (fun i _ ↦ hd i)
    simp only [smul_eq_mul] at hjen
    have hmul1 : (∑ i, (w i / S) * d i) ^ k = (∑ i, w i * d i) ^ k / S ^ k := by
      rw [← div_pow]; congr 1; rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    have hmul2 : ∑ i, (w i / S) * d i ^ k = (∑ i, w i * d i ^ k) / S := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    rw [hmul1, hmul2, div_le_div_iff₀ (pow_pos hSpos k) hSpos] at hjen
    have hSpow : S ^ k = S ^ (k - 1) * S := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    rw [hSpow, ← mul_assoc] at hjen
    have h1 : (∑ i, w i * d i) ^ k ≤ (∑ i, w i * d i ^ k) * S ^ (k - 1) :=
      le_of_mul_le_mul_right hjen hSpos
    have hS_pow_le : S ^ (k - 1) ≤ 1 := pow_le_one₀ hS_nonneg hsum
    have hrhs_nonneg : 0 ≤ ∑ i, w i * d i ^ k :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (pow_nonneg (hd i) k)
    exact h1.trans (mul_le_of_le_one_right hrhs_nonneg hS_pow_le)

private lemma l2OpNorm_proj_gram_pow_le {N M : Type*} [Fintype N] [DecidableEq N]
    [Fintype M] [DecidableEq M]
    (P : Matrix N N ℝ) (hP_symm : Pᵀ = P) (hP_idem : P * P = P)
    (B : Matrix N M ℝ) (s : ℕ) :
    Matrix.l2OpNorm (P * B) ^ (2 * (2 * s + 1)) ≤
      Matrix.l2OpNorm (P * (B * Bᵀ) ^ (2 * s + 1) * P) := by
  set A : Matrix N N ℝ := B * Bᵀ
  have hA_herm : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [A, Matrix.transpose_mul]
  let U : Matrix N N ℝ := (hA_herm.eigenvectorUnitary : Matrix N N ℝ)
  let d : N → ℝ := hA_herm.eigenvalues
  have hU_mul_self : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hA_herm.eigenvectorUnitary
  have hU_self_mul : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hA_herm.eigenvectorUnitary
  have hspec : A = U * Matrix.diagonal d * Uᵀ := by
    simpa [U, d, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hA_herm.spectral_theorem
  have hd_nonneg : ∀ i : N, 0 ≤ d i := fun i ↦ by
    have heig : A *ᵥ (fun r ↦ U r i) = d i • (fun r ↦ U r i) := by
      simpa [U, d] using hA_herm.mulVec_eigenvectorBasis i
    have hnorm : (fun r ↦ U r i) ⬝ᵥ (fun r ↦ U r i) = 1 := by
      simpa [Matrix.mul_apply, dotProduct] using congrFun₂ hU_mul_self i i
    have hquad : (fun r ↦ U r i) ⬝ᵥ (A *ᵥ (fun r ↦ U r i)) =
        (Bᵀ *ᵥ (fun r ↦ U r i)) ⬝ᵥ (Bᵀ *ᵥ (fun r ↦ U r i)) := by
      simp only [A, ← Matrix.mulVec_mulVec, dotProduct_mulVec_eq]
    rw [heig, dotProduct_smul, hnorm, smul_eq_mul, mul_one] at hquad
    rw [hquad]
    exact Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _
  have hApow (m : ℕ) : A ^ m = U * Matrix.diagonal (fun i ↦ d i ^ m) * Uᵀ := by
    induction m with
    | zero => simp [hU_self_mul]
    | succ m ih =>
      calc
        A ^ (m + 1) = (A ^ m) * A := pow_succ A m
        _ = U * (Matrix.diagonal (fun i ↦ d i ^ m) * (Uᵀ * U) * Matrix.diagonal d) * Uᵀ := by
          rw [ih, hspec]; simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i ↦ d i ^ (m + 1)) * Uᵀ := by
          rw [hU_mul_self, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          simp [pow_succ]
  set H₁ : Matrix N N ℝ := P * A * P
  set H₂ : Matrix N N ℝ := P * A ^ (2 * s + 1) * P
  have hH₁_eq : H₁ = (P * B) * (P * B)ᵀ := by
    simp [H₁, A, Matrix.transpose_mul, hP_symm, Matrix.mul_assoc]
  have hquad_bound (x : EuclideanSpace ℝ N) (hx : ‖x‖ ≤ 1) :
      (x.ofLp ⬝ᵥ (H₁ *ᵥ x.ofLp)) ^ (2 * s + 1) ≤ Matrix.l2OpNorm H₂ := by
    let y : N → ℝ := P *ᵥ x.ofLp
    let z : N → ℝ := Uᵀ *ᵥ y
    let w : N → ℝ := fun i ↦ z i ^ 2
    have hy_norm : y ⬝ᵥ y ≤ 1 := by
      have hy_idem : y ⬝ᵥ y = x.ofLp ⬝ᵥ y := by
        calc
          (P *ᵥ x.ofLp) ⬝ᵥ (P *ᵥ x.ofLp) = (Pᵀ *ᵥ (P *ᵥ x.ofLp)) ⬝ᵥ x.ofLp :=
            dotProduct_mulVec_eq P _ x.ofLp
          _ = ((P * P) *ᵥ x.ofLp) ⬝ᵥ x.ofLp := by rw [hP_symm, ← Matrix.mulVec_mulVec]
          _ = x.ofLp ⬝ᵥ y := by rw [hP_idem]; exact dotProduct_comm _ _
      have hdiff : 0 ≤ ∑ i : N, (x.ofLp i - y i) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
      have hexp : (∑ i : N, (x.ofLp i - y i) ^ 2) =
          (x.ofLp ⬝ᵥ x.ofLp) - 2 * (x.ofLp ⬝ᵥ y) + (y ⬝ᵥ y) := by
        simp only [dotProduct, Finset.mul_sum, sq]
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
      have hx_sq : x.ofLp ⬝ᵥ x.ofLp = ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
      rw [hexp, ← hy_idem, hx_sq] at hdiff
      nlinarith [norm_nonneg x]
    have hw_sum : ∑ i : N, w i ≤ 1 := by
      have hz_dot : ∑ i : N, w i = z ⬝ᵥ z := by simp [w, dotProduct, sq]
      rw [hz_dot]
      have hz_eq : z ⬝ᵥ z = y ⬝ᵥ y := by
        calc
          (Uᵀ *ᵥ y) ⬝ᵥ (Uᵀ *ᵥ y) = ((Uᵀ)ᵀ *ᵥ (Uᵀ *ᵥ y)) ⬝ᵥ y := dotProduct_mulVec_eq Uᵀ _ y
          _ = ((U * Uᵀ) *ᵥ y) ⬝ᵥ y := by rw [Matrix.transpose_transpose, ← Matrix.mulVec_mulVec]
          _ = y ⬝ᵥ y := by rw [hU_self_mul, Matrix.one_mulVec]
      rwa [hz_eq]
    have hform (m : ℕ) :
        x.ofLp ⬝ᵥ ((P * A ^ m * P) *ᵥ x.ofLp) = ∑ i : N, w i * d i ^ m := by
      have h1 : x.ofLp ⬝ᵥ ((P * A ^ m * P) *ᵥ x.ofLp) = y ⬝ᵥ (A ^ m *ᵥ y) := by
        calc
          x.ofLp ⬝ᵥ ((P * A ^ m * P) *ᵥ x.ofLp) =
              x.ofLp ⬝ᵥ (P *ᵥ (A ^ m *ᵥ (P *ᵥ x.ofLp))) := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
          _ = (Pᵀ *ᵥ x.ofLp) ⬝ᵥ (A ^ m *ᵥ y) := dotProduct_mulVec_eq P x.ofLp _
          _ = y ⬝ᵥ (A ^ m *ᵥ y) := by rw [hP_symm]
      rw [h1, hApow m]
      have h2 : y ⬝ᵥ ((U * Matrix.diagonal (fun i ↦ d i ^ m) * Uᵀ) *ᵥ y) =
          z ⬝ᵥ (Matrix.diagonal (fun i ↦ d i ^ m) *ᵥ z) := by
        have hstep :
            (U * Matrix.diagonal (fun i ↦ d i ^ m) * Uᵀ) *ᵥ y =
              U *ᵥ (Matrix.diagonal (fun i ↦ d i ^ m) *ᵥ z) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        rw [hstep, dotProduct_mulVec_eq U y _]
      rw [h2, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [w, Matrix.mulVec_diagonal]; ring
    have hH₁_form : x.ofLp ⬝ᵥ (H₁ *ᵥ x.ofLp) = ∑ i : N, w i * d i := by simpa [H₁] using hform 1
    have hH₂_form : x.ofLp ⬝ᵥ (H₂ *ᵥ x.ofLp) = ∑ i : N, w i * d i ^ (2 * s + 1) :=
      hform (2 * s + 1)
    have hjen := jensen_subprob_pow w d (fun i ↦ sq_nonneg (z i)) hw_sum hd_nonneg
      (2 * s + 1) (by omega)
    rw [← hH₁_form, ← hH₂_form] at hjen
    have hH₂_le : x.ofLp ⬝ᵥ (H₂ *ᵥ x.ofLp) ≤ Matrix.l2OpNorm H₂ := by
      set C := Matrix.l2OpNorm H₂
      have hC_nonneg : 0 ≤ C := Matrix.l2OpNorm_nonneg H₂
      have hH₂x : ‖Matrix.toEuclideanRectCLM H₂ x‖ ≤ C := by
        simpa [C, Matrix.l2OpNorm_def] using
          ((Matrix.toEuclideanRectCLM H₂).le_opNorm x).trans
            (mul_le_of_le_one_right (norm_nonneg _) hx)
      rcases eq_or_lt_of_le hC_nonneg with hC0 | hCpos
      · have hzero : Matrix.toEuclideanRectCLM H₂ x = 0 := norm_le_zero_iff.mp (hC0 ▸ hH₂x)
        have hvec0 : H₂ *ᵥ x.ofLp = 0 := congrArg WithLp.ofLp hzero
        simp [hvec0, ← hC0]
      · have hdiff : 0 ≤ ∑ i : N, (C * x.ofLp i - (H₂ *ᵥ x.ofLp) i) ^ 2 :=
          Finset.sum_nonneg fun i _ ↦ sq_nonneg _
        have hx_sq : (∑ i : N, x.ofLp i ^ 2) = ‖x‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [sq]
        have hH₂x_sq : (∑ i : N, (H₂ *ᵥ x.ofLp) i ^ 2) = ‖Matrix.toEuclideanRectCLM H₂ x‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [sq]
        have hexp :
            (∑ i : N, (C * x.ofLp i - (H₂ *ᵥ x.ofLp) i) ^ 2) =
              C ^ 2 * ‖x‖ ^ 2 - 2 * (C * (x.ofLp ⬝ᵥ (H₂ *ᵥ x.ofLp))) +
                ‖Matrix.toEuclideanRectCLM H₂ x‖ ^ 2 := by
          rw [← hx_sq, ← hH₂x_sq]
          simp only [dotProduct, Finset.mul_sum, sq]
          rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
        rw [hexp] at hdiff
        have hH₂x_sq_le : ‖Matrix.toEuclideanRectCLM H₂ x‖ ^ 2 ≤ C ^ 2 :=
          (sq_le_sq₀ (norm_nonneg _) hCpos.le).mpr hH₂x
        have hx_sq_le : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
        have hCx : C ^ 2 * ‖x‖ ^ 2 ≤ C ^ 2 := mul_le_of_le_one_right (sq_nonneg C) hx_sq_le
        by_contra! hgt
        have hC_lt : C ^ 2 < C * (x.ofLp ⬝ᵥ (H₂ *ᵥ x.ofLp)) := by nlinarith
        linarith
    exact hjen.trans hH₂_le
  set K : ℝ := Real.sqrt ((Matrix.l2OpNorm H₂) ^ ((1 : ℝ) / (2 * s + 1)))
  have hK_nonneg : 0 ≤ K := Real.sqrt_nonneg _
  have h2s1_pos : (0 : ℝ) < 2 * s + 1 := by positivity
  have hPB_tr_le : Matrix.l2OpNorm (P * B)ᵀ ≤ K := by
    rw [Matrix.l2OpNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ hK_nonneg fun x ↦ ?_
    rcases eq_or_ne ‖x‖ 0 with hx0 | hxne
    · have hxzero : x = 0 := norm_eq_zero.mp hx0; simp [hxzero]
    · have hxpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hxne)
      let u : EuclideanSpace ℝ N := (‖x‖⁻¹) • x
      have hu : ‖u‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
          inv_mul_cancel₀ hxne]
      have hquad_u' : u.ofLp ⬝ᵥ (H₁ *ᵥ u.ofLp) = ‖Matrix.toEuclideanRectCLM (P * B)ᵀ u‖ ^ 2 := by
        rw [hH₁_eq, ← Matrix.mulVec_mulVec, dotProduct_mulVec_eq, EuclideanSpace.norm_sq_eq]
        simp [dotProduct, sq]
      have h1 := hquad_bound u hu
      rw [hquad_u'] at h1
      have hpow_le : (‖Matrix.toEuclideanRectCLM (P * B)ᵀ u‖ ^ 2) ≤
          (Matrix.l2OpNorm H₂) ^ ((1 : ℝ) / (2 * s + 1)) := by
        have h1' : (‖Matrix.toEuclideanRectCLM (P * B)ᵀ u‖ ^ 2) ^ ((2 * s + 1 : ℕ) : ℝ) ≤
            Matrix.l2OpNorm H₂ := by rw [Real.rpow_natCast]; exact h1
        have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (sq_nonneg _) _) h1'
          (inv_nonneg.mpr h2s1_pos.le)
        rw [← Real.rpow_mul (sq_nonneg _), Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
          Nat.cast_one, mul_inv_cancel₀ h2s1_pos.ne', Real.rpow_one, ← one_div] at h2
        exact h2
      have hu_norm_le : ‖Matrix.toEuclideanRectCLM (P * B)ᵀ u‖ ≤ K := by
        refine (sq_le_sq₀ (norm_nonneg _) hK_nonneg).mp ?_
        rwa [Real.sq_sqrt (Real.rpow_nonneg (Matrix.l2OpNorm_nonneg H₂) _)]
      have hscale : ‖Matrix.toEuclideanRectCLM (P * B)ᵀ u‖ =
          ‖x‖⁻¹ * ‖Matrix.toEuclideanRectCLM (P * B)ᵀ x‖ := by
        simp only [u, map_smul, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr hxpos.le)]
      rw [hscale, inv_mul_le_iff₀ hxpos, mul_comm] at hu_norm_le
      exact hu_norm_le
  have hPB_le : Matrix.l2OpNorm (P * B) ≤ K := by rwa [← Matrix.l2OpNorm_transpose]
  have hPB_sq : Matrix.l2OpNorm (P * B) ^ 2 ≤ (Matrix.l2OpNorm H₂) ^ ((1 : ℝ) / (2 * s + 1)) := by
    have hsq := (sq_le_sq₀ (Matrix.l2OpNorm_nonneg _) hK_nonneg).mpr hPB_le
    rwa [Real.sq_sqrt (Real.rpow_nonneg (Matrix.l2OpNorm_nonneg H₂) _)] at hsq
  have hfinal := pow_le_pow_left₀ (sq_nonneg _) hPB_sq (2 * s + 1)
  rw [← pow_mul] at hfinal
  have hrhs : ((Matrix.l2OpNorm H₂) ^ ((1 : ℝ) / (2 * s + 1))) ^ (2 * s + 1) =
      Matrix.l2OpNorm H₂ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Matrix.l2OpNorm_nonneg H₂), Nat.cast_add,
      Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, one_div,
      inv_mul_cancel₀ h2s1_pos.ne', Real.rpow_one]
  rwa [hrhs] at hfinal

/-- **Lemma 9**: Power-iteration spectral norm inequality for a
T-orthogonal projection `P`: `‖P * M‖₂ ≤ ‖P * (M * Mᵀ)^s * M‖₂^{1/(2s+1)}`. -/
theorem tSpectralNorm_tMul_le_pow {n n₂ n₃ : ℕ} [NeZero n₃]
    {P : Fin n₃ → Matrix (Fin n) (Fin n) ℝ} (hP : IsTOrthogonalProjection P)
    (M : Fin n₃ → Matrix (Fin n) (Fin n₂) ℝ) (s : ℕ) :
    tSpectralNorm (Matrix.tMul P M) ≤
      (tSpectralNorm (Matrix.tMul (Matrix.tMul P
        (tPow (Matrix.tMul M (Matrix.tTranspose M)) s)) M)) ^ ((1 : ℝ) / (2 * s + 1)) := by
  generalize hZ : Matrix.tMul (Matrix.tMul P (tPow (Matrix.tMul M (Matrix.tTranspose M)) s)) M = Z
  have hZ_nonneg : 0 ≤ tSpectralNorm Z := tSpectralNorm_nonneg Z
  have h2s1_pos : (0 : ℝ) < 2 * s + 1 := by positivity
  have hP_symm : (Matrix.tCirc P)ᵀ = Matrix.tCirc P := by
    rw [← Matrix.tCirc_tTranspose, Matrix.isTSymmetric_iff.mp hP.1]
  have hA_symm : (Matrix.tCirc M * (Matrix.tCirc M)ᵀ)ᵀ = Matrix.tCirc M * (Matrix.tCirc M)ᵀ := by
    simp [Matrix.transpose_mul]
  have hH₂ :
      Matrix.tCirc P * (Matrix.tCirc M * (Matrix.tCirc M)ᵀ) ^ (2 * s + 1) * Matrix.tCirc P =
        Matrix.tCirc Z * (Matrix.tCirc Z)ᵀ := by
    have hpow_split :
        (Matrix.tCirc M * (Matrix.tCirc M)ᵀ) ^ (2 * s + 1) =
          (Matrix.tCirc M * (Matrix.tCirc M)ᵀ) ^ s * (Matrix.tCirc M * (Matrix.tCirc M)ᵀ) *
            ((Matrix.tCirc M * (Matrix.tCirc M)ᵀ) ^ s)ᵀ := by
      rw [Matrix.transpose_pow, hA_symm,
        show 2 * s + 1 = s + 1 + s by omega, pow_add, pow_add, pow_one]
    have hbZ : Matrix.tCirc Z =
        Matrix.tCirc P * (Matrix.tCirc M * (Matrix.tCirc M)ᵀ) ^ s * Matrix.tCirc M := by
      rw [← hZ]
      simp [Matrix.tCirc_tMul, tCirc_tPow, Matrix.tCirc_tTranspose, Matrix.mul_assoc]
    rw [hbZ, hpow_split, Matrix.transpose_mul, Matrix.transpose_mul, hP_symm]
    simp only [Matrix.mul_assoc]
  have hnorm_H₂ :
      Matrix.l2OpNorm (Matrix.tCirc P * (Matrix.tCirc M * (Matrix.tCirc M)ᵀ) ^ (2 * s + 1) *
          Matrix.tCirc P) =
        tSpectralNorm Z ^ 2 := by
    rw [hH₂]
    have h := tSpectralNorm_sq_eq_tMul_tTranspose_self Z
    rw [tSpectralNorm_def, tSpectralNorm_def, Matrix.tCirc_tMul, Matrix.tCirc_tTranspose] at h
    rw [tSpectralNorm_def]
    exact h.symm
  have hmain := l2OpNorm_proj_gram_pow_le (Matrix.tCirc P) hP_symm hP.tCirc_mul_self
    (Matrix.tCirc M) s
  rw [← Matrix.tCirc_tMul, ← tSpectralNorm_def, hnorm_H₂] at hmain
  let m : ℕ := 2 * (2 * s + 1)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have h1 : (tSpectralNorm (Matrix.tMul P M)) ^ (m : ℝ) ≤ (tSpectralNorm Z) ^ ((2 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast, Real.rpow_natCast]
    exact hmain
  have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (tSpectralNorm_nonneg _) _) h1
    (inv_nonneg.mpr hm_pos.le)
  rw [← Real.rpow_mul (tSpectralNorm_nonneg _), ← Real.rpow_mul hZ_nonneg,
    mul_inv_cancel₀ hm_pos.ne', Real.rpow_one] at h2
  have hexpR : ((2 : ℕ) : ℝ) * (m : ℝ)⁻¹ = (1 : ℝ) / (2 * s + 1) := by
    simp only [m, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    field_simp [h2s1_pos.ne']
  rwa [hexpR] at h2

end Papers.arxiv_2504_04989
