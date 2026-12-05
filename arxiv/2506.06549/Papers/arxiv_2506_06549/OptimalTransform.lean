module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atefeh Gilani, Naima Tasnim, Lalitha
   Sankar, Oliver Kosut, "GeoClip: Geometry-Aware Clipping for Differentially Private SGD",
   arXiv:2506.06549 (v1), https://arxiv.org/abs/2506.06549. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Whitening.Procedures
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Optimal Geometry-Aware Clipping Transformation

Closed-form derivation, global optimality, uniqueness, and soft-whitening analysis for the
geometry-aware gradient transformation in GeoClip. Given a positive-definite covariance matrix
$\Sigma = U \Lambda U^\top \in \mathbb{R}^{d \times d}$ with eigenvalues $\lambda_1, \dots,
\lambda_d > 0$ and a trace-covariance clipping budget $\gamma > 0$, minimizing the noise-injection
trace $\mathrm{Tr}((M^\top M)^{-1})$ over invertible $M \in \mathbb{R}^{d \times d}$ subject to
$\mathrm{Tr}(M^\top M \Sigma) \leq \gamma$ yields
$$M^* = \left(\frac{\gamma}{\sum_{i=1}^d \sqrt{\lambda_i}}\right)^{1/2} \Lambda^{-1/4} U^\top$$
with active constraint $\mathrm{Tr}(M^{*\top} M^* \Sigma) = \gamma$ and optimal objective value
$(\sum_{i=1}^d \sqrt{\lambda_i})^2 / \gamma$.

## Main declarations

- `Papers.arxiv_2506_06549.optimalTransform` and
  `Papers.arxiv_2506_06549.optimalTransformInv`: the optimal transformation $M^*$ and its
  explicit inverse $(M^*)^{-1}$.
- `Papers.arxiv_2506_06549.inv_sqrt_sqrt_eq_rpow`: identity $(\sqrt{\sqrt{x}})^{-1} = x^{-1/4}$
  for $x > 0$.
- `Papers.arxiv_2506_06549.optimalTransform_transpose_mul_self`,
  `Papers.arxiv_2506_06549.optimalTransform_constraint_eq`, and
  `Papers.arxiv_2506_06549.optimalTransform_objective_eq`: Gram-matrix, active-constraint, and
  objective-value identities for $M^*$.
- `Papers.arxiv_2506_06549.optimalTransform_isGlobalMin`,
  `Papers.arxiv_2506_06549.thm_optimal_solution_gen`,
  `Papers.arxiv_2506_06549.exists_optimalTransform_of_posDef`, and
  `Papers.arxiv_2506_06549.optimalTransform_of_isSortedEigenDecomp`: global optimality of $M^*$
  over all invertible $d \times d$ matrices via the Frobenius inner-product Cauchy--Schwarz
  inequality, together with sorted-eigendecomposition existence and bundled optimality.
- `Papers.arxiv_2506_06549.optimalTransform_eq_iff_gram` and
  `Papers.arxiv_2506_06549.optimalTransform_eq_iff_exists_orthogonal`: uniqueness of the optimal
  Gram matrix $M^\top M$ and characterization of all optimal transformations as $Q M^*$ with
  $Q \in O(d)$.
- `Papers.arxiv_2506_06549.softWhitening_cov`,
  `Papers.arxiv_2506_06549.whiteningTransform`,
  `Papers.arxiv_2506_06549.softWhitening_le_whitening`, and
  `Papers.arxiv_2506_06549.softWhitening_eq_whitening_iff`: soft-whitening covariance formula and
  strict improvement over traditional whitening whenever eigenvalues are not all equal.

## Source correspondence

- `neurips_2025.tex`:
  - Section 2: optimization problem Eq. (10),
    Theorem 2 (`\label{thm:optimal-solution-gen}`, Eq. (11) `\label{eq:opt_sol}`), and Remark 2
    (Eqs. (12)–(13)).
  - Section 3 (`\label{alg:geoclip}`, lines 14–15): forward and inverse transformation formulas.
  - Appendix B: Gram-matrix reformulation and optimality proof.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.Frobenius InnerProductSpace

namespace Papers.arxiv_2506_06549

/-! ### 1. Matrix and diagonal conjugation helpers -/

private lemma orth_conj_diagonal_mul {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) (a b : Fin d → ℝ) :
    (U * Matrix.diagonal a * Uᵀ) * (U * Matrix.diagonal b * Uᵀ) =
      U * Matrix.diagonal (fun i ↦ a i * b i) * Uᵀ := by
  have hUtU : Uᵀ * U = 1 := by rwa [Matrix.mem_orthogonalGroup_iff'] at hU
  have hd : Matrix.diagonal a * Matrix.diagonal b = Matrix.diagonal (fun i ↦ a i * b i) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  calc (U * Matrix.diagonal a * Uᵀ) * (U * Matrix.diagonal b * Uᵀ)
    _ = U * (Matrix.diagonal a * (Uᵀ * U) * Matrix.diagonal b) * Uᵀ := by
      simp [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun i ↦ a i * b i) * Uᵀ := by rw [hUtU, mul_one, hd]

private lemma orth_conj_diagonal_one {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    U * Matrix.diagonal (fun _ : Fin d ↦ (1 : ℝ)) * Uᵀ = 1 := by
  have hUUt : U * Uᵀ = 1 := by rwa [Matrix.mem_orthogonalGroup_iff] at hU
  have hd : Matrix.diagonal (fun _ : Fin d ↦ (1 : ℝ)) = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [hd, mul_one, hUUt]

private lemma trace_orth_conj_diagonal {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) (a : Fin d → ℝ) :
    (U * Matrix.diagonal a * Uᵀ).trace = ∑ i : Fin d, a i := by
  have hUtU : Uᵀ * U = 1 := by rwa [Matrix.mem_orthogonalGroup_iff'] at hU
  calc (U * Matrix.diagonal a * Uᵀ).trace
    _ = (Uᵀ * U * Matrix.diagonal a).trace := Matrix.trace_mul_cycle U (Matrix.diagonal a) Uᵀ
    _ = (Matrix.diagonal a).trace := by rw [hUtU, one_mul]
    _ = ∑ i : Fin d, a i := Matrix.trace_diagonal a

private lemma diagonal_transpose_mul_orth_diagonal {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) (a b : Fin d → ℝ) :
    (Matrix.diagonal a * Uᵀ) * (U * Matrix.diagonal b) =
      Matrix.diagonal (fun i ↦ a i * b i) := by
  have hUtU : Uᵀ * U = 1 := by rwa [Matrix.mem_orthogonalGroup_iff'] at hU
  have hd : Matrix.diagonal a * Matrix.diagonal b = Matrix.diagonal (fun i ↦ a i * b i) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  calc (Matrix.diagonal a * Uᵀ) * (U * Matrix.diagonal b)
    _ = Matrix.diagonal a * (Uᵀ * U) * Matrix.diagonal b := by simp [Matrix.mul_assoc]
    _ = Matrix.diagonal (fun i ↦ a i * b i) := by rw [hUtU, mul_one, hd]

private lemma orth_diagonal_mul_diagonal_transpose {d : ℕ} (U : Matrix (Fin d) (Fin d) ℝ)
    (a b : Fin d → ℝ) :
    (U * Matrix.diagonal a) * (Matrix.diagonal b * Uᵀ) =
      U * Matrix.diagonal (fun i ↦ a i * b i) * Uᵀ := by
  have hd : Matrix.diagonal a * Matrix.diagonal b = Matrix.diagonal (fun i ↦ a i * b i) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  calc (U * Matrix.diagonal a) * (Matrix.diagonal b * Uᵀ)
    _ = U * ((Matrix.diagonal a * Matrix.diagonal b) * Uᵀ) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal a)]
    _ = U * Matrix.diagonal (fun i ↦ a i * b i) * Uᵀ := by rw [hd, ← Matrix.mul_assoc]

private lemma inv_transpose_mul_self_of_mut_inv {d : ℕ}
    {A B : Matrix (Fin d) (Fin d) ℝ} (hAB : A * B = 1) (hBA : B * A = 1) :
    (Aᵀ * A)⁻¹ = B * Bᵀ := by
  apply Matrix.inv_eq_right_inv
  calc (Aᵀ * A) * (B * Bᵀ)
    _ = Aᵀ * (A * B) * Bᵀ := by simp [Matrix.mul_assoc]
    _ = (B * A)ᵀ := by rw [hAB, mul_one, Matrix.transpose_mul]
    _ = 1 := by rw [hBA, Matrix.transpose_one]

private lemma inv_transpose_mul_self_of_isUnit {d : ℕ}
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : IsUnit M) :
    (Mᵀ * M)⁻¹ = (Mᵀ)⁻¹ᵀ * (Mᵀ)⁻¹ := by
  have hMdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have hMtdet : IsUnit Mᵀ.det := by simpa [Matrix.det_transpose] using hMdet
  have hinvT : (Mᵀ)⁻¹ᵀ = M⁻¹ := by
    have h := congrArg Matrix.transpose (Matrix.transpose_nonsing_inv M)
    simpa [Matrix.transpose_transpose] using h.symm
  rw [hinvT]
  apply Matrix.inv_eq_right_inv
  calc (Mᵀ * M) * (M⁻¹ * (Mᵀ)⁻¹)
    _ = Mᵀ * (M * M⁻¹) * (Mᵀ)⁻¹ := by simp [Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.mul_nonsing_inv M hMdet, mul_one, Matrix.mul_nonsing_inv Mᵀ hMtdet]

/-! ### 2. Optimal transformation definition and algebraic identities -/

/-- The optimal geometry-aware clipping transformation matrix
`M* = (γ / ∑ i, √(lam i))^{1/2} * diag((√√(lam i))⁻¹) * Uᵀ`. -/
noncomputable def optimalTransform {d : ℕ} (γ : ℝ) (lam : Fin d → ℝ)
    (U : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Real.sqrt (γ / ∑ i : Fin d, Real.sqrt (lam i)) •
    (Matrix.diagonal (fun i ↦ (Real.sqrt (Real.sqrt (lam i)))⁻¹) * Uᵀ)

theorem optimalTransform_def {d : ℕ} (γ : ℝ) (lam : Fin d → ℝ)
    (U : Matrix (Fin d) (Fin d) ℝ) :
    optimalTransform γ lam U =
      Real.sqrt (γ / ∑ i : Fin d, Real.sqrt (lam i)) •
        (Matrix.diagonal (fun i ↦ (Real.sqrt (Real.sqrt (lam i)))⁻¹) * Uᵀ) :=
  rfl

@[simp, grind =]
theorem optimalTransform_apply {d : ℕ} (γ : ℝ) (lam : Fin d → ℝ)
    (U : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    optimalTransform γ lam U i j =
      Real.sqrt (γ / ∑ k : Fin d, Real.sqrt (lam k)) *
        ((Real.sqrt (Real.sqrt (lam i)))⁻¹ * U j i) := by
  simp [optimalTransform]

/-- For positive real `x`, `(√√x)⁻¹` equals `x ^ (-(1 / 4 : ℝ))`. -/
theorem inv_sqrt_sqrt_eq_rpow {x : ℝ} (hx : 0 < x) :
    (Real.sqrt (Real.sqrt x))⁻¹ = x ^ (-(1 / 4 : ℝ)) := by
  rw [Real.sqrt_eq_rpow (Real.sqrt x), Real.sqrt_eq_rpow x, ← Real.rpow_mul hx.le,
    ← Real.rpow_neg hx.le]
  norm_num

/-- Diagonal matrix identity `diag((√√(lam i))⁻¹) = diag(lam i ^ (-(1 / 4 : ℝ)))` for positive
eigenvalues. -/
theorem diagonal_inv_sqrt_sqrt_eq_rpow {d : ℕ} {lam : Fin d → ℝ}
    (hlam : ∀ i : Fin d, 0 < lam i) :
    Matrix.diagonal (fun i ↦ (Real.sqrt (Real.sqrt (lam i)))⁻¹) =
      Matrix.diagonal (fun i ↦ lam i ^ (-(1 / 4 : ℝ))) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [inv_sqrt_sqrt_eq_rpow (hlam i)]
  · simp [hij]

/-- The explicit inverse `(M*)⁻¹ = (γ / ∑ i, √(lam i))^{-1/2} * U * diag(√√(lam i))` of the
optimal geometry-aware clipping transformation. -/
noncomputable def optimalTransformInv {d : ℕ} (γ : ℝ) (lam : Fin d → ℝ)
    (U : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (Real.sqrt (γ / ∑ i : Fin d, Real.sqrt (lam i)))⁻¹ •
    (U * Matrix.diagonal (fun i ↦ Real.sqrt (Real.sqrt (lam i))))

theorem optimalTransformInv_def {d : ℕ} (γ : ℝ) (lam : Fin d → ℝ)
    (U : Matrix (Fin d) (Fin d) ℝ) :
    optimalTransformInv γ lam U =
      (Real.sqrt (γ / ∑ i : Fin d, Real.sqrt (lam i)))⁻¹ •
        (U * Matrix.diagonal (fun i ↦ Real.sqrt (Real.sqrt (lam i)))) :=
  rfl

@[simp, grind =]
theorem optimalTransformInv_apply {d : ℕ} (γ : ℝ) (lam : Fin d → ℝ)
    (U : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    optimalTransformInv γ lam U i j =
      (Real.sqrt (γ / ∑ k : Fin d, Real.sqrt (lam k)))⁻¹ *
        (U i j * Real.sqrt (Real.sqrt (lam j))) := by
  simp [optimalTransformInv]

/-- Every eigenvalue in an orthogonal eigendecomposition `Σ = U * diag(lam) * Uᵀ` of a
positive-definite matrix `Σ` is strictly positive. -/
theorem eigenvalues_pos_of_decomp {d : ℕ} {S U : Matrix (Fin d) (Fin d) ℝ}
    {lam : Fin d → ℝ} (hS : S.PosDef) (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hdecomp : S = U * Matrix.diagonal lam * Uᵀ) :
    ∀ i : Fin d, 0 < lam i := by
  have hUtU : Uᵀ * U = 1 := by rwa [Matrix.mem_orthogonalGroup_iff'] at hU
  have hu : IsUnit U := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : U.det * U.det = 1 := by
      simpa [Matrix.det_mul, Matrix.det_transpose] using congrArg Matrix.det hUtU
    exact IsUnit.of_mul_eq_one U.det hdet
  have hdiag_eq : Uᵀ * S * U = Matrix.diagonal lam := by
    rw [hdecomp]
    calc Uᵀ * (U * Matrix.diagonal lam * Uᵀ) * U
      _ = (Uᵀ * U) * Matrix.diagonal lam * (Uᵀ * U) := by simp [Matrix.mul_assoc]
      _ = Matrix.diagonal lam := by rw [hUtU, one_mul, mul_one]
  have hpd : (Matrix.diagonal lam).PosDef := by
    rw [← hdiag_eq]
    have hform : Uᵀ * S * U = star U * S * U := by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [hform]
    exact (Matrix.IsUnit.posDef_star_left_conjugate_iff hu (x := S)).mpr hS
  intro i
  simpa using hpd.diag_pos (i := i)

/-- In positive dimension `d ≥ 1`, the sum of square roots of positive eigenvalues is strictly
positive. -/
theorem sum_sqrt_eigenvalues_pos {d : ℕ} [NeZero d] {lam : Fin d → ℝ}
    (hlam : ∀ i : Fin d, 0 < lam i) :
    0 < ∑ i : Fin d, Real.sqrt (lam i) := by
  have : Nonempty (Fin d) := ⟨⟨0, NeZero.pos d⟩⟩
  exact Finset.sum_pos (fun i _ ↦ Real.sqrt_pos.mpr (hlam i)) Finset.univ_nonempty

/-- Spectral formula `covSqrt Σ = U * diag(√lam) * Uᵀ` for an orthogonal eigendecomposition of a
positive-definite matrix `Σ`. -/
theorem covSqrt_eq_of_decomp {d : ℕ} {S U : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ}
    (hS : S.PosDef) (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hdecomp : S = U * Matrix.diagonal lam * Uᵀ) :
    Matrix.covSqrt S = U * Matrix.diagonal (fun i ↦ Real.sqrt (lam i)) * Uᵀ := by
  have hpos : ∀ i, 0 < lam i := eigenvalues_pos_of_decomp hS hU hdecomp
  let B := U * Matrix.diagonal (fun i ↦ Real.sqrt (lam i)) * Uᵀ
  have hBpsd : B.PosSemidef := by
    have hd : (Matrix.diagonal fun i ↦ Real.sqrt (lam i)).PosSemidef :=
      Matrix.PosSemidef.diagonal fun _ ↦ Real.sqrt_nonneg _
    simpa [B, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hd.mul_mul_conjTranspose_same U
  have hBsq : B * B = S := by
    have hd : (fun i ↦ Real.sqrt (lam i) * Real.sqrt (lam i)) = lam := by
      ext i
      exact Real.mul_self_sqrt (hpos i).le
    rw [orth_conj_diagonal_mul hU, hd, ← hdecomp]
  exact ((hS.posSemidef.eq_covSqrt_iff hBpsd).mpr hBsq).symm

/-- Trace identity `(covSqrt Σ).trace = ∑ i, √(lam i)` for an orthogonal eigendecomposition of a
positive-definite matrix `Σ`. -/
theorem trace_covSqrt_eq_sum_sqrt {d : ℕ} {S U : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ}
    (hS : S.PosDef) (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hdecomp : S = U * Matrix.diagonal lam * Uᵀ) :
    (Matrix.covSqrt S).trace = ∑ i : Fin d, Real.sqrt (lam i) := by
  rw [covSqrt_eq_of_decomp hS hU hdecomp, trace_orth_conj_diagonal hU]

/-- Spectral formula `posDefInvSqrt Σ = U * diag((√lam)⁻¹) * Uᵀ` for an orthogonal
eigendecomposition of a positive-definite matrix `Σ`. -/
theorem posDefInvSqrt_eq_of_decomp {d : ℕ} {S U : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ}
    (hS : S.PosDef) (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hdecomp : S = U * Matrix.diagonal lam * Uᵀ) :
    Matrix.posDefInvSqrt S = U * Matrix.diagonal (fun i ↦ (Real.sqrt (lam i))⁻¹) * Uᵀ := by
  have hpos : ∀ i, 0 < lam i := eigenvalues_pos_of_decomp hS hU hdecomp
  let B := U * Matrix.diagonal (fun i ↦ (Real.sqrt (lam i))⁻¹) * Uᵀ
  have hBpsd : B.PosSemidef := by
    have hd : (Matrix.diagonal fun i ↦ (Real.sqrt (lam i))⁻¹).PosSemidef :=
      Matrix.PosSemidef.diagonal fun _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _)
    simpa [B, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hd.mul_mul_conjTranspose_same U
  have hBsq : B * B = S⁻¹ := by
    have hmul : S * (B * B) = 1 := by
      rw [orth_conj_diagonal_mul hU, hdecomp, orth_conj_diagonal_mul hU]
      have h1 : (fun i ↦ lam i * ((Real.sqrt (lam i))⁻¹ * (Real.sqrt (lam i))⁻¹)) =
          fun _ ↦ 1 := by
        ext i
        have hsq : Real.sqrt (lam i) * Real.sqrt (lam i) = lam i := Real.mul_self_sqrt (hpos i).le
        have hne : Real.sqrt (lam i) ≠ 0 := (Real.sqrt_pos.mpr (hpos i)).ne'
        calc lam i * ((Real.sqrt (lam i))⁻¹ * (Real.sqrt (lam i))⁻¹)
          _ = (Real.sqrt (lam i) * Real.sqrt (lam i)) *
                ((Real.sqrt (lam i))⁻¹ * (Real.sqrt (lam i))⁻¹) := by rw [hsq]
          _ = (Real.sqrt (lam i) * (Real.sqrt (lam i))⁻¹) *
                (Real.sqrt (lam i) * (Real.sqrt (lam i))⁻¹) := by ring
          _ = 1 := by simp [hne]
      rw [h1, orth_conj_diagonal_one hU]
    exact (Matrix.inv_eq_right_inv hmul).symm
  exact ((hS.eq_posDefInvSqrt_iff hBpsd).mpr hBsq).symm

/-- Right-inverse identity `optimalTransform γ lam U * optimalTransformInv γ lam U = 1`. -/
theorem optimalTransform_mul_inv {d : ℕ} [NeZero d] {lam : Fin d → ℝ}
    {U : Matrix (Fin d) (Fin d) ℝ} {γ : ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) (hlam : ∀ i : Fin d, 0 < lam i) (hγ : 0 < γ) :
    optimalTransform γ lam U * optimalTransformInv γ lam U = 1 := by
  have hs : 0 < ∑ i : Fin d, Real.sqrt (lam i) := sum_sqrt_eigenvalues_pos hlam
  have hc : Real.sqrt (γ / ∑ i : Fin d, Real.sqrt (lam i)) ≠ 0 :=
    (Real.sqrt_pos.mpr (div_pos hγ hs)).ne'
  rw [optimalTransform, optimalTransformInv, smul_mul_smul_comm, mul_inv_cancel₀ hc, one_smul,
    diagonal_transpose_mul_orth_diagonal hU]
  ext i j
  by_cases hij : i = j
  · subst hij
    have hq : Real.sqrt (Real.sqrt (lam i)) ≠ 0 :=
      (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (hlam i))).ne'
    simp [inv_mul_cancel₀ hq]
  · simp [hij]

/-- Left-inverse identity `optimalTransformInv γ lam U * optimalTransform γ lam U = 1`. -/
theorem optimalTransformInv_mul {d : ℕ} [NeZero d] {lam : Fin d → ℝ}
    {U : Matrix (Fin d) (Fin d) ℝ} {γ : ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) (hlam : ∀ i : Fin d, 0 < lam i) (hγ : 0 < γ) :
    optimalTransformInv γ lam U * optimalTransform γ lam U = 1 := by
  have hs : 0 < ∑ i : Fin d, Real.sqrt (lam i) := sum_sqrt_eigenvalues_pos hlam
  have hc : Real.sqrt (γ / ∑ i : Fin d, Real.sqrt (lam i)) ≠ 0 :=
    (Real.sqrt_pos.mpr (div_pos hγ hs)).ne'
  rw [optimalTransformInv, optimalTransform, smul_mul_smul_comm, inv_mul_cancel₀ hc, one_smul,
    orth_diagonal_mul_diagonal_transpose U]
  have h1 : (fun i ↦ Real.sqrt (Real.sqrt (lam i)) * (Real.sqrt (Real.sqrt (lam i)))⁻¹) =
      fun _ ↦ 1 := by
    ext i
    have hq : Real.sqrt (Real.sqrt (lam i)) ≠ 0 :=
      (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (hlam i))).ne'
    exact mul_inv_cancel₀ hq
  rw [h1, orth_conj_diagonal_one hU]

/-- The optimal geometry-aware clipping transformation `optimalTransform γ lam U` is invertible. -/
theorem isUnit_optimalTransform {d : ℕ} [NeZero d] {lam : Fin d → ℝ}
    {U : Matrix (Fin d) (Fin d) ℝ} {γ : ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) (hlam : ∀ i : Fin d, 0 < lam i) (hγ : 0 < γ) :
    IsUnit (optimalTransform γ lam U) :=
  (⟨optimalTransform γ lam U, optimalTransformInv γ lam U,
    optimalTransform_mul_inv hU hlam hγ, optimalTransformInv_mul hU hlam hγ⟩ :
      Units (Matrix (Fin d) (Fin d) ℝ)).isUnit

/-- Gram-matrix identity `(M*)ᵀ * M* = (γ / ∑ i, √(lam i)) • (U * diag((√lam)⁻¹) * Uᵀ)`. -/
theorem optimalTransform_transpose_mul_self {d : ℕ} {lam : Fin d → ℝ}
    (U : Matrix (Fin d) (Fin d) ℝ) {γ : ℝ} (hγ : 0 < γ) :
    (optimalTransform γ lam U)ᵀ * optimalTransform γ lam U =
      (γ / ∑ i : Fin d, Real.sqrt (lam i)) •
        (U * Matrix.diagonal (fun i ↦ (Real.sqrt (lam i))⁻¹) * Uᵀ) := by
  have hs : 0 ≤ ∑ i : Fin d, Real.sqrt (lam i) :=
    Finset.sum_nonneg fun i _ ↦ Real.sqrt_nonneg (lam i)
  have hcsq : Real.sqrt (γ / ∑ i : Fin d, Real.sqrt (lam i)) *
      Real.sqrt (γ / ∑ i : Fin d, Real.sqrt (lam i)) =
      γ / ∑ i : Fin d, Real.sqrt (lam i) :=
    Real.mul_self_sqrt (div_nonneg hγ.le hs)
  have hd : (fun i ↦ (Real.sqrt (Real.sqrt (lam i)))⁻¹ * (Real.sqrt (Real.sqrt (lam i)))⁻¹) =
      fun i ↦ (Real.sqrt (lam i))⁻¹ := by
    ext i
    rw [← mul_inv, Real.mul_self_sqrt (Real.sqrt_nonneg (lam i))]
  rw [optimalTransform, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose, smul_mul_smul_comm, hcsq, orth_diagonal_mul_diagonal_transpose U, hd]

/-- Gram-matrix identity `(M*)ᵀ * M* = (γ / ∑ i, √(lam i)) • posDefInvSqrt Σ`. -/
theorem optimalTransform_transpose_mul_self_eq_posDefInvSqrt {d : ℕ}
    {S U : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ} {γ : ℝ}
    (hS : S.PosDef) (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hdecomp : S = U * Matrix.diagonal lam * Uᵀ) (hγ : 0 < γ) :
    (optimalTransform γ lam U)ᵀ * optimalTransform γ lam U =
      (γ / ∑ i : Fin d, Real.sqrt (lam i)) • Matrix.posDefInvSqrt S := by
  rw [optimalTransform_transpose_mul_self U hγ, posDefInvSqrt_eq_of_decomp hS hU hdecomp]

/-- Gram-matrix identity `(M*)ᵀ * M* = (γ / Tr(Σ^{1/2})) • Σ^{-1/2}`. -/
theorem optimalTransform_transpose_mul_self_eq_trace_covSqrt {d : ℕ}
    {S U : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ} {γ : ℝ}
    (hS : S.PosDef) (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hdecomp : S = U * Matrix.diagonal lam * Uᵀ) (hγ : 0 < γ) :
    (optimalTransform γ lam U)ᵀ * optimalTransform γ lam U =
      (γ / (Matrix.covSqrt S).trace) • Matrix.posDefInvSqrt S := by
  rw [optimalTransform_transpose_mul_self_eq_posDefInvSqrt hS hU hdecomp hγ,
    trace_covSqrt_eq_sum_sqrt hS hU hdecomp]

/-- The Gram matrix `(M*)ᵀ * M*` of the optimal transformation is positive definite. -/
theorem posDef_optimalTransform_transpose_mul_self {d : ℕ} [NeZero d] {lam : Fin d → ℝ}
    {U : Matrix (Fin d) (Fin d) ℝ} {γ : ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) (hlam : ∀ i : Fin d, 0 < lam i) (hγ : 0 < γ) :
    ((optimalTransform γ lam U)ᵀ * optimalTransform γ lam U).PosDef := by
  have hu := isUnit_optimalTransform hU hlam hγ
  have h1 : (1 : Matrix (Fin d) (Fin d) ℝ).PosDef := Matrix.PosDef.one
  have hconj := (Matrix.IsUnit.posDef_star_left_conjugate_iff hu (x := (1 : Matrix _ _ ℝ))).mpr h1
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hconj

/-- The optimal transformation `optimalTransform γ lam U` saturates the trace-covariance clipping
constraint with equality: `Tr((M*)ᵀ * M* * Σ) = γ`. -/
theorem optimalTransform_constraint_eq {d : ℕ} [NeZero d]
    {S U : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ} {γ : ℝ}
    (hS : S.PosDef) (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hdecomp : S = U * Matrix.diagonal lam * Uᵀ) (hγ : 0 < γ) :
    ((optimalTransform γ lam U)ᵀ * optimalTransform γ lam U * S).trace = γ := by
  have hlam : ∀ i, 0 < lam i := eigenvalues_pos_of_decomp hS hU hdecomp
  have hs : 0 < ∑ i : Fin d, Real.sqrt (lam i) := sum_sqrt_eigenvalues_pos hlam
  rw [optimalTransform_transpose_mul_self U hγ, smul_mul_assoc, hdecomp,
    orth_conj_diagonal_mul hU, Matrix.trace_smul, trace_orth_conj_diagonal hU, smul_eq_mul]
  have hdiag : ∑ i : Fin d, (Real.sqrt (lam i))⁻¹ * lam i = ∑ i : Fin d, Real.sqrt (lam i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsq : Real.sqrt (lam i) * Real.sqrt (lam i) = lam i := Real.mul_self_sqrt (hlam i).le
    have hne : Real.sqrt (lam i) ≠ 0 := (Real.sqrt_pos.mpr (hlam i)).ne'
    calc (Real.sqrt (lam i))⁻¹ * lam i
      _ = (Real.sqrt (lam i))⁻¹ * (Real.sqrt (lam i) * Real.sqrt (lam i)) := by rw [hsq]
      _ = ((Real.sqrt (lam i))⁻¹ * Real.sqrt (lam i)) * Real.sqrt (lam i) := by rw [mul_assoc]
      _ = Real.sqrt (lam i) := by rw [inv_mul_cancel₀ hne, one_mul]
  rw [hdiag, div_mul_cancel₀ γ hs.ne']

/-- Feasibility corollary: `Tr((M*)ᵀ * M* * Σ) ≤ γ`. -/
theorem optimalTransform_constraint_le {d : ℕ} [NeZero d]
    {S U : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ} {γ : ℝ}
    (hS : S.PosDef) (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hdecomp : S = U * Matrix.diagonal lam * Uᵀ) (hγ : 0 < γ) :
    ((optimalTransform γ lam U)ᵀ * optimalTransform γ lam U * S).trace ≤ γ :=
  (optimalTransform_constraint_eq hS hU hdecomp hγ).le

/-- Objective value of the optimal transformation:
`Tr(((M*)ᵀ * M*)⁻¹) = (∑ i, √(lam i)) ^ 2 / γ`. -/
theorem optimalTransform_objective_eq {d : ℕ} [NeZero d] {lam : Fin d → ℝ}
    {U : Matrix (Fin d) (Fin d) ℝ} {γ : ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) (hlam : ∀ i : Fin d, 0 < lam i) (hγ : 0 < γ) :
    (((optimalTransform γ lam U)ᵀ * optimalTransform γ lam U)⁻¹).trace =
      (∑ i : Fin d, Real.sqrt (lam i)) ^ 2 / γ := by
  have hs : 0 < ∑ i : Fin d, Real.sqrt (lam i) := sum_sqrt_eigenvalues_pos hlam
  have hinv : ((optimalTransform γ lam U)ᵀ * optimalTransform γ lam U)⁻¹ =
      optimalTransformInv γ lam U * (optimalTransformInv γ lam U)ᵀ :=
    inv_transpose_mul_self_of_mut_inv
      (optimalTransform_mul_inv hU hlam hγ) (optimalTransformInv_mul hU hlam hγ)
  have hcsq : (Real.sqrt (γ / ∑ i : Fin d, Real.sqrt (lam i)))⁻¹ *
      (Real.sqrt (γ / ∑ i : Fin d, Real.sqrt (lam i)))⁻¹ =
      (∑ i : Fin d, Real.sqrt (lam i)) / γ := by
    rw [← mul_inv, Real.mul_self_sqrt (div_nonneg hγ.le hs.le), inv_div]
  rw [hinv, optimalTransformInv, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.diagonal_transpose, smul_mul_smul_comm, hcsq, orth_diagonal_mul_diagonal_transpose U]
  have hd : (fun i ↦ Real.sqrt (Real.sqrt (lam i)) * Real.sqrt (Real.sqrt (lam i))) =
      fun i ↦ Real.sqrt (lam i) := by
    ext i
    exact Real.mul_self_sqrt (Real.sqrt_nonneg (lam i))
  rw [hd, Matrix.trace_smul, trace_orth_conj_diagonal hU, smul_eq_mul]
  ring

/-! ### 3. Global optimality and uniqueness -/

/-- Global optimality of `optimalTransform γ lam U`: for any invertible
`M : Matrix (Fin d) (Fin d) ℝ` satisfying `Tr(Mᵀ * M * Σ) ≤ γ`, we have
`(∑ i, √(lam i)) ^ 2 / γ ≤ Tr((Mᵀ * M)⁻¹)`. -/
theorem optimalTransform_isGlobalMin {d : ℕ} {S U : Matrix (Fin d) (Fin d) ℝ}
    {lam : Fin d → ℝ} {γ : ℝ}
    (hS : S.PosDef) (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hdecomp : S = U * Matrix.diagonal lam * Uᵀ) (hγ : 0 < γ)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : IsUnit M) (hfeas : (Mᵀ * M * S).trace ≤ γ) :
    (∑ i : Fin d, Real.sqrt (lam i)) ^ 2 / γ ≤ ((Mᵀ * M)⁻¹).trace := by
  have hlam : ∀ i, 0 < lam i := eigenvalues_pos_of_decomp hS hU hdecomp
  have hMdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have hMtdet : IsUnit Mᵀ.det := by simpa [Matrix.det_transpose] using hMdet
  let R : Matrix (Fin d) (Fin d) ℝ := U * Matrix.diagonal (fun i ↦ Real.sqrt (lam i)) * Uᵀ
  have hR_symm : Rᵀ = R := by
    simp [R, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hR_sq : R * R = S := by
    have hd : (fun i ↦ Real.sqrt (lam i) * Real.sqrt (lam i)) = lam := by
      ext i
      exact Real.mul_self_sqrt (hlam i).le
    rw [orth_conj_diagonal_mul hU, hd, ← hdecomp]
  have hR_trace : R.trace = ∑ i : Fin d, Real.sqrt (lam i) := trace_orth_conj_diagonal hU _
  let X : Matrix (Fin d) (Fin d) ℝ := M * R
  let Y : Matrix (Fin d) (Fin d) ℝ := (Mᵀ)⁻¹
  have hXY : ⟪X, Y⟫_ℝ = ∑ i : Fin d, Real.sqrt (lam i) := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    have hmul : Xᵀ * Y = R := by
      calc (M * R)ᵀ * (Mᵀ)⁻¹
        _ = Rᵀ * (Mᵀ * (Mᵀ)⁻¹) := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = R := by rw [hR_symm, Matrix.mul_nonsing_inv Mᵀ hMtdet, mul_one]
    rw [hmul, hR_trace]
  have hX_norm : ‖X‖ ^ 2 = (Mᵀ * M * S).trace := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    have hmul : Xᵀ * X = R * (Mᵀ * M) * R := by
      simp [X, Matrix.transpose_mul, hR_symm, Matrix.mul_assoc]
    rw [hmul, Matrix.trace_mul_cycle R (Mᵀ * M) R, Matrix.trace_mul_comm (R * R) (Mᵀ * M), hR_sq]
  have hY_norm : ‖Y‖ ^ 2 = ((Mᵀ * M)⁻¹).trace := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, inv_transpose_mul_self_of_isUnit hM]
  have hs_nn : 0 ≤ ∑ i : Fin d, Real.sqrt (lam i) :=
    Finset.sum_nonneg fun i _ ↦ Real.sqrt_nonneg (lam i)
  have hcs : (∑ i : Fin d, Real.sqrt (lam i)) ^ 2 ≤ ‖X‖ ^ 2 * ‖Y‖ ^ 2 := by
    rw [← hXY, ← mul_pow]
    exact pow_le_pow_left₀ (hXY ▸ hs_nn) (real_inner_le_norm X Y) 2
  have hprod : ‖X‖ ^ 2 * ‖Y‖ ^ 2 ≤ γ * ((Mᵀ * M)⁻¹).trace := by
    rw [← hY_norm]
    exact mul_le_mul_of_nonneg_right (hX_norm ▸ hfeas) (sq_nonneg ‖Y‖)
  exact (div_le_iff₀ hγ).mpr ((hcs.trans hprod).trans_eq (mul_comm γ _))

/-- Complete optimality characterization for `optimalTransform γ lam U` given an orthogonal
eigendecomposition `Σ = U * diag(lam) * Uᵀ` of a positive-definite matrix `Σ`. -/
theorem thm_optimal_solution_gen {d : ℕ} [NeZero d] {S U : Matrix (Fin d) (Fin d) ℝ}
    {lam : Fin d → ℝ} {γ : ℝ}
    (hS : S.PosDef) (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hdecomp : S = U * Matrix.diagonal lam * Uᵀ) (hγ : 0 < γ) :
    IsUnit (optimalTransform γ lam U) ∧
    ((optimalTransform γ lam U)ᵀ * optimalTransform γ lam U * S).trace = γ ∧
    (((optimalTransform γ lam U)ᵀ * optimalTransform γ lam U)⁻¹).trace =
      (∑ i : Fin d, Real.sqrt (lam i)) ^ 2 / γ ∧
    ∀ M : Matrix (Fin d) (Fin d) ℝ, IsUnit M → (Mᵀ * M * S).trace ≤ γ →
      (((optimalTransform γ lam U)ᵀ * optimalTransform γ lam U)⁻¹).trace ≤
        ((Mᵀ * M)⁻¹).trace := by
  have hlam : ∀ i, 0 < lam i := eigenvalues_pos_of_decomp hS hU hdecomp
  have hobj := optimalTransform_objective_eq hU hlam hγ
  refine ⟨isUnit_optimalTransform hU hlam hγ,
    optimalTransform_constraint_eq hS hU hdecomp hγ, hobj, ?_⟩
  intro M hM hfeas
  rw [hobj]
  exact optimalTransform_isGlobalMin hS hU hdecomp hγ hM hfeas

/-- Existence of a sorted orthogonal eigendecomposition and globally optimal clipping
transformation `M*` for any positive-definite covariance matrix `Σ` and budget `γ > 0`. -/
theorem exists_optimalTransform_of_posDef {d : ℕ} [NeZero d]
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) {γ : ℝ} (hγ : 0 < γ) :
    ∃ (lam : Fin d → ℝ) (U M_star : Matrix (Fin d) (Fin d) ℝ),
      Matrix.IsSortedEigenDecomp S lam U ∧
      IsUnit M_star ∧
      (M_starᵀ * M_star * S).trace = γ ∧
      ((M_starᵀ * M_star)⁻¹).trace = (∑ i : Fin d, Real.sqrt (lam i)) ^ 2 / γ ∧
      ∀ M : Matrix (Fin d) (Fin d) ℝ, IsUnit M → (Mᵀ * M * S).trace ≤ γ →
        ((M_starᵀ * M_star)⁻¹).trace ≤ ((Mᵀ * M)⁻¹).trace := by
  obtain ⟨lam, U, heig⟩ := hS.exists_isSortedEigenDecomp
  obtain ⟨hu, hcon, hobj, hmin⟩ := thm_optimal_solution_gen hS heig.1 heig.2.2 hγ
  exact ⟨lam, U, optimalTransform γ lam U, heig, hu, hcon, hobj, hmin⟩

/-- Gram-matrix uniqueness: among invertible `M` satisfying `Tr(Mᵀ * M * Σ) ≤ γ`, `M` achieves the
optimal objective `(∑ i, √(lam i)) ^ 2 / γ` if and only if `Mᵀ * M = (M*)ᵀ * M*`. -/
theorem optimalTransform_eq_iff_gram {d : ℕ} [NeZero d] {S U : Matrix (Fin d) (Fin d) ℝ}
    {lam : Fin d → ℝ} {γ : ℝ}
    (hS : S.PosDef) (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hdecomp : S = U * Matrix.diagonal lam * Uᵀ) (hγ : 0 < γ)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : IsUnit M) (hfeas : (Mᵀ * M * S).trace ≤ γ) :
    ((Mᵀ * M)⁻¹).trace = (∑ i : Fin d, Real.sqrt (lam i)) ^ 2 / γ ↔
      Mᵀ * M = (optimalTransform γ lam U)ᵀ * optimalTransform γ lam U := by
  have hlam : ∀ i, 0 < lam i := eigenvalues_pos_of_decomp hS hU hdecomp
  constructor
  · intro hobj
    have hs : 0 < ∑ i : Fin d, Real.sqrt (lam i) := sum_sqrt_eigenvalues_pos hlam
    have hMdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
    have hMtdet : IsUnit Mᵀ.det := by simpa [Matrix.det_transpose] using hMdet
    let s : ℝ := ∑ i : Fin d, Real.sqrt (lam i)
    let R : Matrix (Fin d) (Fin d) ℝ := U * Matrix.diagonal (fun i ↦ Real.sqrt (lam i)) * Uᵀ
    have hR_symm : Rᵀ = R := by
      simp [R, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
    have hR_sq : R * R = S := by
      have hd : (fun i ↦ Real.sqrt (lam i) * Real.sqrt (lam i)) = lam := by
        ext i
        exact Real.mul_self_sqrt (hlam i).le
      rw [orth_conj_diagonal_mul hU, hd, ← hdecomp]
    have hR_trace : R.trace = s := trace_orth_conj_diagonal hU _
    let X : Matrix (Fin d) (Fin d) ℝ := M * R
    let Y : Matrix (Fin d) (Fin d) ℝ := (Mᵀ)⁻¹
    have hXY : ⟪X, Y⟫_ℝ = s := by
      rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        Matrix.conjTranspose_eq_transpose_of_trivial]
      have hmul : Xᵀ * Y = R := by
        calc (M * R)ᵀ * (Mᵀ)⁻¹
          _ = Rᵀ * (Mᵀ * (Mᵀ)⁻¹) := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = R := by rw [hR_symm, Matrix.mul_nonsing_inv Mᵀ hMtdet, mul_one]
      rw [hmul, hR_trace]
    have hX_norm : ‖X‖ ^ 2 = (Mᵀ * M * S).trace := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        Matrix.conjTranspose_eq_transpose_of_trivial]
      have hmul : Xᵀ * X = R * (Mᵀ * M) * R := by
        simp [X, Matrix.transpose_mul, hR_symm, Matrix.mul_assoc]
      rw [hmul, Matrix.trace_mul_cycle R (Mᵀ * M) R, Matrix.trace_mul_comm (R * R) (Mᵀ * M), hR_sq]
    have hY_norm : ‖Y‖ ^ 2 = s ^ 2 / γ := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        Matrix.conjTranspose_eq_transpose_of_trivial]
      change ((Mᵀ)⁻¹ᵀ * (Mᵀ)⁻¹).trace = s ^ 2 / γ
      rw [← inv_transpose_mul_self_of_isUnit hM, hobj]
    have hY_pos : 0 < ‖Y‖ ^ 2 := by
      rw [hY_norm]
      exact div_pos (sq_pos_of_pos hs) hγ
    have hcs : s ^ 2 ≤ ‖X‖ ^ 2 * ‖Y‖ ^ 2 := by
      rw [← hXY, ← mul_pow]
      exact pow_le_pow_left₀ (hXY ▸ hs.le) (real_inner_le_norm X Y) 2
    have hprod_le : ‖X‖ ^ 2 * ‖Y‖ ^ 2 ≤ γ * ‖Y‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (hX_norm ▸ hfeas) hY_pos.le
    have hprod_eq : γ * ‖Y‖ ^ 2 = s ^ 2 := by
      rw [hY_norm]
      field_simp [hγ.ne']
    have hX_eq : ‖X‖ ^ 2 = γ :=
      mul_right_cancel₀ hY_pos.ne' (le_antisymm hprod_le (hprod_eq ▸ hcs))
    have hsmul_l : ∀ (r : ℝ) (A B : Matrix (Fin d) (Fin d) ℝ), ⟪r • A, B⟫_ℝ = r * ⟪A, B⟫_ℝ := by
      intro r A B
      simpa using Matrix.frobenius_inner_smul_left r A B
    have hsmul_r : ∀ (r : ℝ) (A B : Matrix (Fin d) (Fin d) ℝ), ⟪A, r • B⟫_ℝ = r * ⟪A, B⟫_ℝ := by
      intro r A B
      rw [real_inner_comm, hsmul_l, real_inner_comm]
    have hdiff_sq : ‖X - (γ / s) • Y‖ ^ 2 = 0 := by
      simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
        hsmul_l, hsmul_r, real_inner_comm X Y]
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hX_eq, hXY, hY_norm]
      have hs' : s ≠ 0 := hs.ne'
      field_simp [hs', hγ.ne']
      ring
    have hXY_eq : X = (γ / s) • Y := by
      have h0 : ‖X - (γ / s) • Y‖ = 0 := by
        simpa [sq_eq_zero_iff] using hdiff_sq
      exact sub_eq_zero.mp (norm_eq_zero.mp h0)
    let R_inv : Matrix (Fin d) (Fin d) ℝ :=
      U * Matrix.diagonal (fun i ↦ (Real.sqrt (lam i))⁻¹) * Uᵀ
    have hRRinv : R * R_inv = 1 := by
      rw [orth_conj_diagonal_mul hU]
      have h1 : (fun i ↦ Real.sqrt (lam i) * (Real.sqrt (lam i))⁻¹) = fun _ ↦ 1 := by
        ext i
        exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hlam i)).ne'
      rw [h1, orth_conj_diagonal_one hU]
    have hMtMR : (Mᵀ * M) * R = (γ / s) • 1 := by
      calc (Mᵀ * M) * R
        _ = Mᵀ * X := by simp [X, Matrix.mul_assoc]
        _ = Mᵀ * ((γ / s) • Y) := by rw [hXY_eq]
        _ = (γ / s) • (Mᵀ * (Mᵀ)⁻¹) := by simp [Y]
        _ = (γ / s) • 1 := by rw [Matrix.mul_nonsing_inv Mᵀ hMtdet]
    rw [optimalTransform_transpose_mul_self U hγ]
    calc Mᵀ * M
      _ = ((Mᵀ * M) * R) * R_inv := by rw [Matrix.mul_assoc, hRRinv, mul_one]
      _ = ((γ / s) • 1) * R_inv := by rw [hMtMR]
      _ = (γ / s) • R_inv := by rw [smul_mul_assoc, one_mul]
  · intro hgram
    rw [hgram, optimalTransform_objective_eq hU hlam hγ]

/-- Orthogonal-factor uniqueness: among invertible `M` satisfying `Tr(Mᵀ * M * Σ) ≤ γ`, `M`
achieves the optimal objective `(∑ i, √(lam i)) ^ 2 / γ` if and only if `M = Q * M*` for some
orthogonal matrix `Q ∈ orthogonalGroup (Fin d) ℝ`. -/
theorem optimalTransform_eq_iff_exists_orthogonal {d : ℕ} [NeZero d]
    {S U : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ} {γ : ℝ}
    (hS : S.PosDef) (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hdecomp : S = U * Matrix.diagonal lam * Uᵀ) (hγ : 0 < γ)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : IsUnit M) (hfeas : (Mᵀ * M * S).trace ≤ γ) :
    ((Mᵀ * M)⁻¹).trace = (∑ i : Fin d, Real.sqrt (lam i)) ^ 2 / γ ↔
      ∃ Q ∈ Matrix.orthogonalGroup (Fin d) ℝ, M = Q * optimalTransform γ lam U := by
  rw [optimalTransform_eq_iff_gram hS hU hdecomp hγ hM hfeas]
  have hlam : ∀ i, 0 < lam i := eigenvalues_pos_of_decomp hS hU hdecomp
  have h1 := optimalTransform_mul_inv hU hlam hγ
  have h2 := optimalTransformInv_mul hU hlam hγ
  constructor
  · intro hgram
    refine ⟨M * optimalTransformInv γ lam U, ?_, ?_⟩
    · rw [Matrix.mem_orthogonalGroup_iff']
      calc (M * optimalTransformInv γ lam U)ᵀ * (M * optimalTransformInv γ lam U)
        _ = (optimalTransformInv γ lam U)ᵀ * (Mᵀ * M) * optimalTransformInv γ lam U := by
          simp [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = (optimalTransformInv γ lam U)ᵀ *
              ((optimalTransform γ lam U)ᵀ * optimalTransform γ lam U) *
              optimalTransformInv γ lam U := by rw [hgram]
        _ = (optimalTransform γ lam U * optimalTransformInv γ lam U)ᵀ *
              (optimalTransform γ lam U * optimalTransformInv γ lam U) := by
          simp [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [h1, Matrix.transpose_one, one_mul]
    · calc M = M * 1 := (mul_one M).symm
        _ = M * (optimalTransformInv γ lam U * optimalTransform γ lam U) := by rw [h2]
        _ = (M * optimalTransformInv γ lam U) * optimalTransform γ lam U := by
          simp [Matrix.mul_assoc]
  · rintro ⟨Q, hQ, rfl⟩
    have hQtQ : Qᵀ * Q = 1 := by rwa [Matrix.mem_orthogonalGroup_iff'] at hQ
    calc (Q * optimalTransform γ lam U)ᵀ * (Q * optimalTransform γ lam U)
      _ = (optimalTransform γ lam U)ᵀ * (Qᵀ * Q) * optimalTransform γ lam U := by
        simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (optimalTransform γ lam U)ᵀ * optimalTransform γ lam U := by rw [hQtQ, mul_one]

/-- Gram-matrix reformulation of global optimality: for any positive-definite `A` satisfying
`Tr(A * Σ) ≤ γ`, we have `(∑ i, √(lam i)) ^ 2 / γ ≤ Tr(A⁻¹)`. -/
theorem optimalTransform_gram_isGlobalMin {d : ℕ} {S U : Matrix (Fin d) (Fin d) ℝ}
    {lam : Fin d → ℝ} {γ : ℝ}
    (hS : S.PosDef) (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hdecomp : S = U * Matrix.diagonal lam * Uᵀ) (hγ : 0 < γ)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) (hfeas : (A * S).trace ≤ γ) :
    (∑ i : Fin d, Real.sqrt (lam i)) ^ 2 / γ ≤ A⁻¹.trace := by
  let B := Matrix.covSqrt A
  have hB_unit : IsUnit B := hA.posDef_covSqrt.isUnit
  have hBtB : Bᵀ * B = A := by
    rw [(Matrix.isSymm_covSqrt A).eq]
    exact hA.posSemidef.covSqrt_mul_self
  simpa [hBtB] using
    optimalTransform_isGlobalMin hS hU hdecomp hγ hB_unit (hBtB.symm ▸ hfeas)

/-- Gram-matrix reformulation of uniqueness: for positive-definite `A` with `Tr(A * Σ) ≤ γ`,
`Tr(A⁻¹) = (∑ i, √(lam i)) ^ 2 / γ` if and only if `A = (M*)ᵀ * M*`. -/
theorem optimalTransform_gram_eq_iff {d : ℕ} [NeZero d] {S U : Matrix (Fin d) (Fin d) ℝ}
    {lam : Fin d → ℝ} {γ : ℝ}
    (hS : S.PosDef) (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hdecomp : S = U * Matrix.diagonal lam * Uᵀ) (hγ : 0 < γ)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) (hfeas : (A * S).trace ≤ γ) :
    A⁻¹.trace = (∑ i : Fin d, Real.sqrt (lam i)) ^ 2 / γ ↔
      A = (optimalTransform γ lam U)ᵀ * optimalTransform γ lam U := by
  let B := Matrix.covSqrt A
  have hB_unit : IsUnit B := hA.posDef_covSqrt.isUnit
  have hBtB : Bᵀ * B = A := by
    rw [(Matrix.isSymm_covSqrt A).eq]
    exact hA.posSemidef.covSqrt_mul_self
  simpa [hBtB] using
    optimalTransform_eq_iff_gram hS hU hdecomp hγ hB_unit (hBtB.symm ▸ hfeas)

/-! ### 4. Soft-whitening covariance and comparison with traditional whitening -/

/-- Covariance of the optimally transformed gradient:
`M* * Σ * (M*)ᵀ = γ • diag(√(lam i) / ∑ j, √(lam j))`. -/
theorem softWhitening_cov {d : ℕ} {S U : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ} {γ : ℝ}
    (hS : S.PosDef) (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hdecomp : S = U * Matrix.diagonal lam * Uᵀ) (hγ : 0 < γ) :
    optimalTransform γ lam U * S * (optimalTransform γ lam U)ᵀ =
      γ • Matrix.diagonal (fun i ↦ Real.sqrt (lam i) / ∑ j : Fin d, Real.sqrt (lam j)) := by
  have hlam : ∀ i, 0 < lam i := eigenvalues_pos_of_decomp hS hU hdecomp
  have hs : 0 ≤ ∑ j : Fin d, Real.sqrt (lam j) :=
    Finset.sum_nonneg fun j _ ↦ Real.sqrt_nonneg (lam j)
  have hcsq : Real.sqrt (γ / ∑ j : Fin d, Real.sqrt (lam j)) *
      Real.sqrt (γ / ∑ j : Fin d, Real.sqrt (lam j)) =
      γ / ∑ j : Fin d, Real.sqrt (lam j) :=
    Real.mul_self_sqrt (div_nonneg hγ.le hs)
  have hUtU : Uᵀ * U = 1 := by rwa [Matrix.mem_orthogonalGroup_iff'] at hU
  let D4 := Matrix.diagonal (fun i ↦ (Real.sqrt (Real.sqrt (lam i)))⁻¹)
  rw [optimalTransform, hdecomp, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.diagonal_transpose]
  have hmat : (D4 * Uᵀ) * (U * Matrix.diagonal lam * Uᵀ) * (U * D4) =
      Matrix.diagonal (fun i ↦ Real.sqrt (lam i)) := by
    have hd : D4 * Matrix.diagonal lam * D4 = Matrix.diagonal (fun i ↦ Real.sqrt (lam i)) := by
      simp only [D4, Matrix.diagonal_mul_diagonal]
      congr 1
      ext i
      have hr : 0 < Real.sqrt (lam i) := Real.sqrt_pos.mpr (hlam i)
      have hq : 0 < Real.sqrt (Real.sqrt (lam i)) := Real.sqrt_pos.mpr hr
      have h1 : Real.sqrt (Real.sqrt (lam i)) * Real.sqrt (Real.sqrt (lam i)) =
          Real.sqrt (lam i) := Real.mul_self_sqrt hr.le
      have h2 : Real.sqrt (lam i) * Real.sqrt (lam i) = lam i :=
        Real.mul_self_sqrt (hlam i).le
      calc (Real.sqrt (Real.sqrt (lam i)))⁻¹ * lam i * (Real.sqrt (Real.sqrt (lam i)))⁻¹
        _ = (Real.sqrt (Real.sqrt (lam i)))⁻¹ *
              ((Real.sqrt (Real.sqrt (lam i)) * Real.sqrt (Real.sqrt (lam i))) *
                Real.sqrt (lam i)) *
              (Real.sqrt (Real.sqrt (lam i)))⁻¹ := by rw [h1, h2]
        _ = ((Real.sqrt (Real.sqrt (lam i)))⁻¹ * Real.sqrt (Real.sqrt (lam i))) *
              ((Real.sqrt (Real.sqrt (lam i)))⁻¹ * Real.sqrt (Real.sqrt (lam i))) *
              Real.sqrt (lam i) := by ring
        _ = Real.sqrt (lam i) := by simp [hq.ne']
    calc (D4 * Uᵀ) * (U * Matrix.diagonal lam * Uᵀ) * (U * D4)
      _ = D4 * (Uᵀ * U) * Matrix.diagonal lam * (Uᵀ * U) * D4 := by simp [Matrix.mul_assoc]
      _ = D4 * Matrix.diagonal lam * D4 := by rw [hUtU, mul_one, mul_one]
      _ = Matrix.diagonal (fun i ↦ Real.sqrt (lam i)) := hd
  calc (Real.sqrt (γ / ∑ j : Fin d, Real.sqrt (lam j)) • (D4 * Uᵀ)) *
        (U * Matrix.diagonal lam * Uᵀ) *
        (Real.sqrt (γ / ∑ j : Fin d, Real.sqrt (lam j)) • (U * D4))
    _ = (Real.sqrt (γ / ∑ j : Fin d, Real.sqrt (lam j)) *
          Real.sqrt (γ / ∑ j : Fin d, Real.sqrt (lam j))) •
          ((D4 * Uᵀ) * (U * Matrix.diagonal lam * Uᵀ) * (U * D4)) := by
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    _ = (γ / ∑ j : Fin d, Real.sqrt (lam j)) • Matrix.diagonal (fun i ↦ Real.sqrt (lam i)) := by
      rw [hcsq, hmat]
    _ = γ • Matrix.diagonal (fun i ↦ Real.sqrt (lam i) / ∑ j : Fin d, Real.sqrt (lam j)) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp; ring
      · simp [hij]

/-- The total variance of the soft-whitened gradient equals the clipping budget `γ`. -/
theorem softWhitening_cov_trace {d : ℕ} [NeZero d] {S U : Matrix (Fin d) (Fin d) ℝ}
    {lam : Fin d → ℝ} {γ : ℝ}
    (hS : S.PosDef) (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hdecomp : S = U * Matrix.diagonal lam * Uᵀ) (hγ : 0 < γ) :
    (optimalTransform γ lam U * S * (optimalTransform γ lam U)ᵀ).trace = γ := by
  have hlam : ∀ i, 0 < lam i := eigenvalues_pos_of_decomp hS hU hdecomp
  have hs : 0 < ∑ j : Fin d, Real.sqrt (lam j) := sum_sqrt_eigenvalues_pos hlam
  rw [softWhitening_cov hS hU hdecomp hγ, Matrix.trace_smul, Matrix.trace_diagonal, smul_eq_mul,
    ← Finset.sum_div, div_self hs.ne', mul_one]

/-- Soft whitening preserves the relative ordering of eigenvalue variances across
eigendirections. -/
theorem softWhitening_cov_diag_mono {d : ℕ} {lam : Fin d → ℝ} {γ : ℝ}
    (hγ : 0 < γ) {i j : Fin d} (hij : lam i ≤ lam j) :
    γ * (Real.sqrt (lam i) / ∑ k : Fin d, Real.sqrt (lam k)) ≤
      γ * (Real.sqrt (lam j) / ∑ k : Fin d, Real.sqrt (lam k)) := by
  have hs : 0 ≤ ∑ k : Fin d, Real.sqrt (lam k) :=
    Finset.sum_nonneg fun k _ ↦ Real.sqrt_nonneg (lam k)
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hij) hs) hγ.le

/-- Traditional whitening transformation scaled to satisfy the clipping budget:
`W = √(γ / d) * diag((√(lam i))⁻¹) * Uᵀ`. -/
noncomputable def whiteningTransform {d : ℕ} (γ : ℝ) (lam : Fin d → ℝ)
    (U : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Real.sqrt (γ / (d : ℝ)) • (Matrix.diagonal (fun i ↦ (Real.sqrt (lam i))⁻¹) * Uᵀ)

theorem whiteningTransform_def {d : ℕ} (γ : ℝ) (lam : Fin d → ℝ)
    (U : Matrix (Fin d) (Fin d) ℝ) :
    whiteningTransform γ lam U =
      Real.sqrt (γ / (d : ℝ)) • (Matrix.diagonal (fun i ↦ (Real.sqrt (lam i))⁻¹) * Uᵀ) :=
  rfl

@[simp, grind =]
theorem whiteningTransform_apply {d : ℕ} (γ : ℝ) (lam : Fin d → ℝ)
    (U : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    whiteningTransform γ lam U i j =
      Real.sqrt (γ / (d : ℝ)) * ((Real.sqrt (lam i))⁻¹ * U j i) := by
  simp [whiteningTransform]

/-- Relation `whiteningTransform γ lam U = √(γ / d) • Matrix.pcaWhiten lam U` to canonical PCA
whitening. -/
theorem whiteningTransform_eq_smul_pcaWhiten {d : ℕ} (γ : ℝ) (lam : Fin d → ℝ)
    (U : Matrix (Fin d) (Fin d) ℝ) :
    whiteningTransform γ lam U = Real.sqrt (γ / (d : ℝ)) • Matrix.pcaWhiten lam U :=
  rfl

/-- Explicit inverse `W⁻¹ = (√(γ / d))⁻¹ * U * diag(√(lam i))` of `whiteningTransform`. -/
noncomputable def whiteningTransformInv {d : ℕ} (γ : ℝ) (lam : Fin d → ℝ)
    (U : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (Real.sqrt (γ / (d : ℝ)))⁻¹ • (U * Matrix.diagonal (fun i ↦ Real.sqrt (lam i)))

theorem whiteningTransformInv_def {d : ℕ} (γ : ℝ) (lam : Fin d → ℝ)
    (U : Matrix (Fin d) (Fin d) ℝ) :
    whiteningTransformInv γ lam U =
      (Real.sqrt (γ / (d : ℝ)))⁻¹ • (U * Matrix.diagonal (fun i ↦ Real.sqrt (lam i))) :=
  rfl

@[simp, grind =]
theorem whiteningTransformInv_apply {d : ℕ} (γ : ℝ) (lam : Fin d → ℝ)
    (U : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    whiteningTransformInv γ lam U i j =
      (Real.sqrt (γ / (d : ℝ)))⁻¹ * (U i j * Real.sqrt (lam j)) := by
  simp [whiteningTransformInv]

/-- Right-inverse identity `whiteningTransform γ lam U * whiteningTransformInv γ lam U = 1`. -/
theorem whiteningTransform_mul_inv {d : ℕ} [NeZero d] {lam : Fin d → ℝ}
    {U : Matrix (Fin d) (Fin d) ℝ} {γ : ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) (hlam : ∀ i : Fin d, 0 < lam i) (hγ : 0 < γ) :
    whiteningTransform γ lam U * whiteningTransformInv γ lam U = 1 := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hc : Real.sqrt (γ / (d : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (div_pos hγ hd)).ne'
  rw [whiteningTransform, whiteningTransformInv, smul_mul_smul_comm, mul_inv_cancel₀ hc, one_smul,
    diagonal_transpose_mul_orth_diagonal hU]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [inv_mul_cancel₀ (Real.sqrt_pos.mpr (hlam i)).ne']
  · simp [hij]

/-- Left-inverse identity `whiteningTransformInv γ lam U * whiteningTransform γ lam U = 1`. -/
theorem whiteningTransformInv_mul {d : ℕ} [NeZero d] {lam : Fin d → ℝ}
    {U : Matrix (Fin d) (Fin d) ℝ} {γ : ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) (hlam : ∀ i : Fin d, 0 < lam i) (hγ : 0 < γ) :
    whiteningTransformInv γ lam U * whiteningTransform γ lam U = 1 := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hc : Real.sqrt (γ / (d : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (div_pos hγ hd)).ne'
  rw [whiteningTransformInv, whiteningTransform, smul_mul_smul_comm, inv_mul_cancel₀ hc, one_smul,
    orth_diagonal_mul_diagonal_transpose U]
  have h1 : (fun i ↦ Real.sqrt (lam i) * (Real.sqrt (lam i))⁻¹) = fun _ ↦ 1 := by
    ext i
    exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hlam i)).ne'
  rw [h1, orth_conj_diagonal_one hU]

/-- The scaled whitening transformation `whiteningTransform γ lam U` is invertible. -/
theorem isUnit_whiteningTransform {d : ℕ} [NeZero d] {lam : Fin d → ℝ}
    {U : Matrix (Fin d) (Fin d) ℝ} {γ : ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) (hlam : ∀ i : Fin d, 0 < lam i) (hγ : 0 < γ) :
    IsUnit (whiteningTransform γ lam U) :=
  (⟨whiteningTransform γ lam U, whiteningTransformInv γ lam U,
    whiteningTransform_mul_inv hU hlam hγ, whiteningTransformInv_mul hU hlam hγ⟩ :
      Units (Matrix (Fin d) (Fin d) ℝ)).isUnit

/-- Traditional whitening eliminates all directional variance structure, producing an isotropic
covariance `(γ / d) • 1`. -/
theorem whiteningTransform_cov {d : ℕ} {S U : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ} {γ : ℝ}
    (hS : S.PosDef) (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hdecomp : S = U * Matrix.diagonal lam * Uᵀ) (hγ : 0 < γ) :
    whiteningTransform γ lam U * S * (whiteningTransform γ lam U)ᵀ =
      (γ / (d : ℝ)) • 1 := by
  have hlam : ∀ i, 0 < lam i := eigenvalues_pos_of_decomp hS hU hdecomp
  have hcsq : Real.sqrt (γ / (d : ℝ)) * Real.sqrt (γ / (d : ℝ)) = γ / (d : ℝ) :=
    Real.mul_self_sqrt (div_nonneg hγ.le (Nat.cast_nonneg d))
  have hUtU : Uᵀ * U = 1 := by rwa [Matrix.mem_orthogonalGroup_iff'] at hU
  let D2 := Matrix.diagonal (fun i ↦ (Real.sqrt (lam i))⁻¹)
  rw [whiteningTransform, hdecomp, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.diagonal_transpose]
  have hmat : (D2 * Uᵀ) * (U * Matrix.diagonal lam * Uᵀ) * (U * D2) = 1 := by
    have hd : D2 * Matrix.diagonal lam * D2 = 1 := by
      simp only [D2, Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
        have hr : 0 < Real.sqrt (lam i) := Real.sqrt_pos.mpr (hlam i)
        have hlam_eq : Real.sqrt (lam i) * Real.sqrt (lam i) = lam i :=
          Real.mul_self_sqrt (hlam i).le
        calc (Real.sqrt (lam i))⁻¹ * lam i * (Real.sqrt (lam i))⁻¹
          _ = (Real.sqrt (lam i))⁻¹ * (Real.sqrt (lam i) * Real.sqrt (lam i)) *
                (Real.sqrt (lam i))⁻¹ := by rw [hlam_eq]
          _ = ((Real.sqrt (lam i))⁻¹ * Real.sqrt (lam i)) *
                ((Real.sqrt (lam i))⁻¹ * Real.sqrt (lam i)) := by ring
          _ = 1 := by simp [hr.ne']
      · simp [hij]
    calc (D2 * Uᵀ) * (U * Matrix.diagonal lam * Uᵀ) * (U * D2)
      _ = D2 * (Uᵀ * U) * Matrix.diagonal lam * (Uᵀ * U) * D2 := by simp [Matrix.mul_assoc]
      _ = D2 * Matrix.diagonal lam * D2 := by rw [hUtU, mul_one, mul_one]
      _ = 1 := hd
  calc (Real.sqrt (γ / (d : ℝ)) • (D2 * Uᵀ)) *
        (U * Matrix.diagonal lam * Uᵀ) *
        (Real.sqrt (γ / (d : ℝ)) • (U * D2))
    _ = (Real.sqrt (γ / (d : ℝ)) * Real.sqrt (γ / (d : ℝ))) •
          ((D2 * Uᵀ) * (U * Matrix.diagonal lam * Uᵀ) * (U * D2)) := by
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    _ = (γ / (d : ℝ)) • 1 := by rw [hcsq, hmat]

/-- The scaled whitening transformation saturates the trace-covariance clipping constraint:
`Tr(Wᵀ * W * Σ) = γ`. -/
theorem whiteningTransform_constraint_eq {d : ℕ} [NeZero d]
    {S U : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ} {γ : ℝ}
    (hS : S.PosDef) (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hdecomp : S = U * Matrix.diagonal lam * Uᵀ) (hγ : 0 < γ) :
    ((whiteningTransform γ lam U)ᵀ * whiteningTransform γ lam U * S).trace = γ := by
  have hlam : ∀ i, 0 < lam i := eigenvalues_pos_of_decomp hS hU hdecomp
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hcsq : Real.sqrt (γ / (d : ℝ)) * Real.sqrt (γ / (d : ℝ)) = γ / (d : ℝ) :=
    Real.mul_self_sqrt (div_nonneg hγ.le (Nat.cast_nonneg d))
  have hWtW : (whiteningTransform γ lam U)ᵀ * whiteningTransform γ lam U =
      (γ / (d : ℝ)) • (U * Matrix.diagonal (fun i ↦ (lam i)⁻¹) * Uᵀ) := by
    have hdiag : (fun i ↦ (Real.sqrt (lam i))⁻¹ * (Real.sqrt (lam i))⁻¹) =
        fun i ↦ (lam i)⁻¹ := by
      ext i
      rw [← mul_inv, Real.mul_self_sqrt (hlam i).le]
    rw [whiteningTransform, Matrix.transpose_smul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.diagonal_transpose, smul_mul_smul_comm, hcsq,
      orth_diagonal_mul_diagonal_transpose U, hdiag]
  rw [hWtW, smul_mul_assoc, hdecomp, orth_conj_diagonal_mul hU]
  have h1 : (fun i ↦ (lam i)⁻¹ * lam i) = fun _ ↦ 1 := by
    ext i
    exact inv_mul_cancel₀ (hlam i).ne'
  rw [h1, orth_conj_diagonal_one hU, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    smul_eq_mul, div_mul_cancel₀ γ hd]

/-- Noise-injection objective value of traditional whitening:
`Tr((Wᵀ * W)⁻¹) = (d / γ) * ∑ i, lam i`. -/
theorem whiteningTransform_objective_eq {d : ℕ} [NeZero d] {lam : Fin d → ℝ}
    {U : Matrix (Fin d) (Fin d) ℝ} {γ : ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) (hlam : ∀ i : Fin d, 0 < lam i) (hγ : 0 < γ) :
    (((whiteningTransform γ lam U)ᵀ * whiteningTransform γ lam U)⁻¹).trace =
      ((d : ℝ) / γ) * ∑ i : Fin d, lam i := by
  have hinv : ((whiteningTransform γ lam U)ᵀ * whiteningTransform γ lam U)⁻¹ =
      whiteningTransformInv γ lam U * (whiteningTransformInv γ lam U)ᵀ :=
    inv_transpose_mul_self_of_mut_inv
      (whiteningTransform_mul_inv hU hlam hγ) (whiteningTransformInv_mul hU hlam hγ)
  have hcsq : (Real.sqrt (γ / (d : ℝ)))⁻¹ * (Real.sqrt (γ / (d : ℝ)))⁻¹ = (d : ℝ) / γ := by
    rw [← mul_inv, Real.mul_self_sqrt (div_nonneg hγ.le (Nat.cast_nonneg d)), inv_div]
  rw [hinv, whiteningTransformInv, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.diagonal_transpose, smul_mul_smul_comm, hcsq, orth_diagonal_mul_diagonal_transpose U]
  have hd : (fun i ↦ Real.sqrt (lam i) * Real.sqrt (lam i)) = lam := by
    ext i
    exact Real.mul_self_sqrt (hlam i).le
  rw [hd, Matrix.trace_smul, trace_orth_conj_diagonal hU, smul_eq_mul]

/-- Soft whitening achieves a noise-injection objective at most that of traditional whitening:
`(∑ i, √(lam i)) ^ 2 / γ ≤ (d / γ) * ∑ i, lam i`. -/
theorem softWhitening_le_whitening {d : ℕ} {lam : Fin d → ℝ} {γ : ℝ}
    (hlam : ∀ i : Fin d, 0 ≤ lam i) (hγ : 0 < γ) :
    (∑ i : Fin d, Real.sqrt (lam i)) ^ 2 / γ ≤ ((d : ℝ) / γ) * ∑ i : Fin d, lam i := by
  have hcs : (∑ i : Fin d, Real.sqrt (lam i)) ^ 2 ≤ (d : ℝ) * ∑ i : Fin d, lam i := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
      (fun _ ↦ (1 : ℝ)) (fun i ↦ Real.sqrt (lam i))
    have hsq : ∑ i : Fin d, Real.sqrt (lam i) ^ 2 = ∑ i : Fin d, lam i :=
      Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (hlam i)
    simpa [hsq] using h
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hcs hγ.le

/-- Equality between the soft-whitening and traditional-whitening objectives holds if and only if
all eigenvalues are equal (isotropic covariance). -/
theorem softWhitening_eq_whitening_iff {d : ℕ} [NeZero d] {lam : Fin d → ℝ} {γ : ℝ}
    (hlam : ∀ i : Fin d, 0 < lam i) (hγ : 0 < γ) :
    (∑ i : Fin d, Real.sqrt (lam i)) ^ 2 / γ = ((d : ℝ) / γ) * ∑ i : Fin d, lam i ↔
      ∀ i j : Fin d, lam i = lam j := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  let f : Fin d → ℝ := fun i ↦ Real.sqrt (lam i)
  let μ : ℝ := (∑ i : Fin d, f i) / (d : ℝ)
  have hvar : ∑ i : Fin d, (f i - μ) ^ 2 =
      ∑ i : Fin d, lam i - (∑ i : Fin d, f i) ^ 2 / (d : ℝ) := by
    have h1 : ∑ i : Fin d, (f i - μ) ^ 2 =
        ∑ i : Fin d, f i ^ 2 - 2 * μ * ∑ i : Fin d, f i + (d : ℝ) * μ ^ 2 := by
      have hmid : ∑ i : Fin d, 2 * f i * μ = 2 * μ * ∑ i : Fin d, f i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [hmid, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsq : ∑ i : Fin d, f i ^ 2 = ∑ i : Fin d, lam i :=
      Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (hlam i).le
    rw [h1, hsq]
    dsimp only [μ]
    field_simp [hd_pos.ne']
    ring
  have h_iff_mean : (∑ i : Fin d, f i) ^ 2 / γ = ((d : ℝ) / γ) * ∑ i : Fin d, lam i ↔
      ∀ i : Fin d, f i = μ := by
    have hscale : (∑ i : Fin d, f i) ^ 2 / γ = ((d : ℝ) / γ) * ∑ i : Fin d, lam i ↔
        ∑ i : Fin d, lam i - (∑ i : Fin d, f i) ^ 2 / (d : ℝ) = 0 := by
      constructor
      · intro h
        have h' : (∑ i : Fin d, f i) ^ 2 = (d : ℝ) * ∑ i : Fin d, lam i := by
          have := congrArg (· * γ) h
          field_simp [hγ.ne'] at this
          linarith
        rw [h']
        field_simp [hd_pos.ne']
        ring
      · intro h
        have h' : (∑ i : Fin d, f i) ^ 2 = (d : ℝ) * ∑ i : Fin d, lam i := by
          have := congrArg (· * (d : ℝ)) h
          field_simp [hd_pos.ne'] at this
          linarith
        rw [h', div_mul_eq_mul_div]
    rw [hscale, ← hvar, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
    simp [sub_eq_zero]
  rw [h_iff_mean]
  constructor
  · intro h i j
    have hij : Real.sqrt (lam i) = Real.sqrt (lam j) := (h i).trans (h j).symm
    exact (Real.sqrt_inj (hlam i).le (hlam j).le).mp hij
  · intro hall i
    let i₀ : Fin d := ⟨0, NeZero.pos d⟩
    have hconst : ∀ j : Fin d, f j = f i₀ := fun j ↦ by simp [f, hall j i₀]
    dsimp only [μ]
    rw [Finset.sum_congr rfl (fun j _ ↦ hconst j), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_div_cancel_left₀ _ hd_pos.ne']
    exact hconst i

/-- Whenever the covariance eigenvalues are not all equal, `optimalTransform` achieves a strictly
smaller noise-injection objective than traditional whitening. -/
theorem softWhitening_lt_whitening_of_ne {d : ℕ} [NeZero d] {lam : Fin d → ℝ} {γ : ℝ}
    (hlam : ∀ i : Fin d, 0 < lam i) (hγ : 0 < γ) (hne : ∃ i j : Fin d, lam i ≠ lam j) :
    (∑ i : Fin d, Real.sqrt (lam i)) ^ 2 / γ < ((d : ℝ) / γ) * ∑ i : Fin d, lam i := by
  refine lt_of_le_of_ne (softWhitening_le_whitening (fun i ↦ (hlam i).le) hγ) ?_
  intro heq
  have hall := (softWhitening_eq_whitening_iff hlam hγ).mp heq
  rcases hne with ⟨i, j, hij⟩
  exact hij (hall i j)

/-- Bundled optimality and soft-whitening covariance characterization for `optimalTransform γ lam U`
given a sorted orthogonal eigendecomposition `Matrix.IsSortedEigenDecomp S lam U`. -/
theorem optimalTransform_of_isSortedEigenDecomp {d : ℕ} [NeZero d]
    {S U : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ} {γ : ℝ}
    (hS : S.PosDef) (heig : Matrix.IsSortedEigenDecomp S lam U) (hγ : 0 < γ) :
    IsUnit (optimalTransform γ lam U) ∧
    ((optimalTransform γ lam U)ᵀ * optimalTransform γ lam U * S).trace = γ ∧
    (((optimalTransform γ lam U)ᵀ * optimalTransform γ lam U)⁻¹).trace =
      (∑ i : Fin d, Real.sqrt (lam i)) ^ 2 / γ ∧
    (∀ M : Matrix (Fin d) (Fin d) ℝ, IsUnit M → (Mᵀ * M * S).trace ≤ γ →
      (((optimalTransform γ lam U)ᵀ * optimalTransform γ lam U)⁻¹).trace ≤
        ((Mᵀ * M)⁻¹).trace) ∧
    optimalTransform γ lam U * S * (optimalTransform γ lam U)ᵀ =
      γ • Matrix.diagonal (fun i ↦ Real.sqrt (lam i) / ∑ j : Fin d, Real.sqrt (lam j)) := by
  obtain ⟨hu, hcon, hobj, hmin⟩ := thm_optimal_solution_gen hS heig.1 heig.2.2 hγ
  exact ⟨hu, hcon, hobj, hmin, softWhitening_cov hS heig.1 heig.2.2 hγ⟩

end Papers.arxiv_2506_06549
