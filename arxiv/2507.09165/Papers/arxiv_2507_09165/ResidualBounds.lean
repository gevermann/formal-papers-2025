module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shucheng Kang, Haoyu Han, Antoine Groudiev, and Heng Yang, "Factorization-free Orthogonal
Projection onto the Positive Semidefinite Cone with Composite Polynomial Filtering",
arXiv:2507.09165 (2025), https://arxiv.org/abs/2507.09165. Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2507_09165.StageTwoFilters

import PaperLib.Analysis.Matrix.RayleighBound
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Residual Norm Bounds, Ritz Norm Estimator, and Run-Time PSD Projection

Formalization of Parlett's Residual Norm Theorem, the tighter spectral norm outer bound
(Theorem `\label{thm:comp:upper-bound}`), Rayleigh-Ritz optimality, Algorithm 2
(`\label{alg:comp:run-time}`), and absolute/relative Frobenius error bounds (`arXiv:2507.09165`):
1. **Residual Norm Theorem & spectral upper bound**: `abs_sub_le_norm_sub_smul_of_closest`,
   `exists_abs_eigenvalues₀_sub_le_norm_sub_smul`, `l2OpNorm_le_sqrt_add_norm_sq_sub_smul`, and
   spectrum form `l2OpNorm_le_sqrt_add_norm_sq_sub_smul_of_spectrum`.
2. **Rayleigh-Ritz shift & Algorithm 2**: `rayleighShift`, `rayleighShift_argmin`,
   `ritzNormBound`, `compositeFilterProj`, `relFrobError`, and end-to-end guarantee
   `relFrobError_algorithmTwo_le`.
3. **Witnesses**: `ritzNormBound_fin_two_indefinite_witness` and
   `ritzNormBound_closest_eigenvalue_counterexample`.

## Main declarations

`Papers.arxiv_2507_09165.abs_sub_le_norm_sub_smul_of_closest`,
`Papers.arxiv_2507_09165.exists_abs_eigenvalues₀_sub_le_norm_sub_smul`,
`Papers.arxiv_2507_09165.l2OpNorm_le_sqrt_add_norm_sq_sub_smul`,
`Papers.arxiv_2507_09165.l2OpNorm_le_sqrt_add_norm_sq_sub_smul_of_spectrum`,
`Papers.arxiv_2507_09165.rayleighShift`,
`Papers.arxiv_2507_09165.norm_toEuclideanLin_sub_rayleighShift_le`,
`Papers.arxiv_2507_09165.ritzNormBound`, `Papers.arxiv_2507_09165.compositeFilterProj`,
`Papers.arxiv_2507_09165.relFrobError`, `Papers.arxiv_2507_09165.relFrobError_algorithmTwo_le`,
`Papers.arxiv_2507_09165.ritzNormBound_fin_two_indefinite_witness`,
`Papers.arxiv_2507_09165.ritzNormBound_closest_eigenvalue_counterexample`.

## Source correspondence

Compiled TeX in `arXiv:2507.09165`:
- `sections/method_new.tex`: Theorem `\label{thm:comp:upper-bound}` (`\label{eq:comp:upper-bound}`,
  `\label{eq:comp:residual-norm-theorem}`), Lanczos Ritz pairs `(σ, q)`, and Algorithm 2
  `\label{alg:comp:run-time}`.
- `sections/evaluation.tex`: relative Frobenius projection error metric (lines 32–40).
-/

public section

open scoped Polynomial Real Matrix

namespace Papers.arxiv_2507_09165

/-! ### 1. Parlett's Residual Norm Theorem and Tighter Spectral Norm Upper Bound -/

section ResidualNormAndUpperBound

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Residual Norm Theorem (closest-value form)**: for symmetric `B`, shift `σ : ℝ`, scalar `μ₀`
satisfying `|σ - μ₀| ≤ |σ - λ_k(B)|` for every sorted eigenvalue `λ_k(B) = hB.eigenvalues₀ k`, and
unit vector `q` (`‖q‖ = 1`), `|μ₀ - σ| ≤ ‖B.toEuclideanLin q - σ • q‖`. -/
theorem abs_sub_le_norm_sub_smul_of_closest {B : Matrix n n ℝ} (hB : B.IsHermitian)
    {σ μ₀ : ℝ} (hclosest : ∀ k : Fin (Fintype.card n), |σ - μ₀| ≤ |σ - hB.eigenvalues₀ k|)
    {q : EuclideanSpace ℝ n} (hq : ‖q‖ = 1) : |μ₀ - σ| ≤ ‖B.toEuclideanLin q - σ • q‖ := by
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hB
  set b := hT.eigenvectorBasis finrank_euclideanSpace
  let S : EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n := B.toEuclideanLin - σ • LinearMap.id
  have hw : ∀ k : Fin (Fintype.card n), S (b k) = (hB.eigenvalues₀ k - σ) • b k := fun k ↦ by
    simp only [S, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_smul]
    rw [hT.apply_eigenvectorBasis finrank_euclideanSpace k]; rfl
  have hparseval : ∑ k : Fin (Fintype.card n), ‖b.repr q k‖ ^ 2 = 1 := by
    simpa only [b.repr_apply_apply, hq, one_pow] using b.sum_sq_norm_inner_right q
  have hres : ‖B.toEuclideanLin q - σ • q‖ ^ 2 =
      ∑ k : Fin (Fintype.card n), |hB.eigenvalues₀ k - σ| ^ 2 * ‖b.repr q k‖ ^ 2 := by
    simpa only [S, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      Real.norm_eq_abs] using LinearMap.sq_norm_apply_eq_sum_of_eigenbasis S b hw q
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  calc |μ₀ - σ| ^ 2
      = |μ₀ - σ| ^ 2 * ∑ k : Fin (Fintype.card n), ‖b.repr q k‖ ^ 2 := by rw [hparseval, mul_one]
    _ = ∑ k : Fin (Fintype.card n), |μ₀ - σ| ^ 2 * ‖b.repr q k‖ ^ 2 := Finset.mul_sum _ _ _
    _ ≤ ∑ k : Fin (Fintype.card n), |hB.eigenvalues₀ k - σ| ^ 2 * ‖b.repr q k‖ ^ 2 := by
        refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact pow_le_pow_left₀ (abs_nonneg _) (by simpa only [abs_sub_comm σ] using hclosest k) 2
    _ = ‖B.toEuclideanLin q - σ • q‖ ^ 2 := hres.symm

/-- **Parlett's Residual Norm Theorem**: for symmetric `B` on a nonempty finite index type, shift
`σ : ℝ`, and unit vector `q` (`‖q‖ = 1`), `B` has an eigenvalue within
`‖B.toEuclideanLin q - σ • q‖` of `σ`. -/
theorem exists_abs_eigenvalues₀_sub_le_norm_sub_smul [Nonempty n] {B : Matrix n n ℝ}
    (hB : B.IsHermitian) (σ : ℝ) {q : EuclideanSpace ℝ n} (hq : ‖q‖ = 1) :
    ∃ k : Fin (Fintype.card n), |hB.eigenvalues₀ k - σ| ≤ ‖B.toEuclideanLin q - σ • q‖ := by
  have hne : (Finset.univ : Finset (Fin (Fintype.card n))).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, Fintype.card_pos⟩⟩
  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_min_image Finset.univ (fun k ↦ |σ - hB.eigenvalues₀ k|) hne
  exact ⟨k₀, abs_sub_le_norm_sub_smul_of_closest hB (fun k ↦ hk₀ k (Finset.mem_univ k)) hq⟩

/-- For any real symmetric matrix `A`, `A ^ 2` is positive semidefinite. -/
theorem posSemidef_sq_of_isHermitian {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    (A ^ 2).PosSemidef := by
  have hsq : Aᴴ * A = A ^ 2 := by rw [hA.eq, sq]
  rw [← hsq]; exact Matrix.posSemidef_conjTranspose_mul_self A

/-- For any real symmetric matrix `A`, `A ^ 2` is symmetric (`IsHermitian`). -/
theorem isHermitian_sq_of_isHermitian {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    (A ^ 2).IsHermitian := (posSemidef_sq_of_isHermitian hA).isHermitian

/-- For any real symmetric matrix `A`, `l2OpNorm (A ^ 2) = l2OpNorm A ^ 2`. -/
theorem l2OpNorm_sq_eq_of_isHermitian {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    l2OpNorm (A ^ 2) = l2OpNorm A ^ 2 := by
  open scoped Matrix.Norms.L2Operator in
  have hsq : Aᴴ * A = A ^ 2 := by rw [hA.eq, sq]
  rw [l2OpNorm_def, l2OpNorm_def, ← hsq, Matrix.l2_opNorm_conjTranspose_mul_self, sq]

/-- On a nonempty finite index type, `λ_1(A^2)` for symmetric `A` equals `l2OpNorm A ^ 2`. -/
theorem eigenvalues₀_zero_sq_eq_l2OpNorm_sq [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    (isHermitian_sq_of_isHermitian hA).eigenvalues₀ ⟨0, Fintype.card_pos⟩ = l2OpNorm A ^ 2 := by
  open scoped Matrix.Norms.L2Operator in
  rw [← l2OpNorm_sq_eq_of_isHermitian hA, l2OpNorm_def]
  exact (posSemidef_sq_of_isHermitian hA).l2_opNorm_eq_eigenvalues₀_zero.symm

/-- Whenever `λ_1(A^2)` is closest to `σ` among eigenvalues of `A ^ 2` and `‖q‖ = 1`,
`l2OpNorm A ^ 2 ≤ σ + ‖(A ^ 2).toEuclideanLin q - σ • q‖`. -/
theorem l2OpNorm_sq_le_add_norm_sq_sub_smul [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsHermitian)
    {σ : ℝ} (hclosest : ∀ k : Fin (Fintype.card n),
      |σ - (isHermitian_sq_of_isHermitian hA).eigenvalues₀ ⟨0, Fintype.card_pos⟩| ≤
        |σ - (isHermitian_sq_of_isHermitian hA).eigenvalues₀ k|)
    {q : EuclideanSpace ℝ n} (hq : ‖q‖ = 1) :
    l2OpNorm A ^ 2 ≤ σ + ‖(A ^ 2).toEuclideanLin q - σ • q‖ := by
  have hres := abs_sub_le_norm_sub_smul_of_closest (isHermitian_sq_of_isHermitian hA) hclosest hq
  rw [eigenvalues₀_zero_sq_eq_l2OpNorm_sq hA] at hres
  linarith [le_abs_self (l2OpNorm A ^ 2 - σ)]

/-- Nonnegativity of the radicand `σ + ‖(A ^ 2).toEuclideanLin q - σ • q‖` when `λ_1(A^2)` is
closest to `σ` and `‖q‖ = 1`. -/
theorem nonneg_add_norm_sq_sub_smul [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsHermitian) {σ : ℝ}
    (hclosest : ∀ k : Fin (Fintype.card n),
      |σ - (isHermitian_sq_of_isHermitian hA).eigenvalues₀ ⟨0, Fintype.card_pos⟩| ≤
        |σ - (isHermitian_sq_of_isHermitian hA).eigenvalues₀ k|)
    {q : EuclideanSpace ℝ n} (hq : ‖q‖ = 1) :
    0 ≤ σ + ‖(A ^ 2).toEuclideanLin q - σ • q‖ :=
  (sq_nonneg (l2OpNorm A)).trans (l2OpNorm_sq_le_add_norm_sq_sub_smul hA hclosest hq)

/-- **Tighter spectral norm upper bound (Theorem 2)**: for symmetric `A` on a nonempty finite index
type, if `λ_1(A^2)` is closest to `σ ∈ ℝ` among all eigenvalues of `A ^ 2`, then
`l2OpNorm A ≤ √(σ + ‖(A ^ 2).toEuclideanLin q - σ • q‖)` for every unit vector `q`. -/
theorem l2OpNorm_le_sqrt_add_norm_sq_sub_smul [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsHermitian)
    {σ : ℝ} (hclosest : ∀ k : Fin (Fintype.card n),
      |σ - (isHermitian_sq_of_isHermitian hA).eigenvalues₀ ⟨0, Fintype.card_pos⟩| ≤
        |σ - (isHermitian_sq_of_isHermitian hA).eigenvalues₀ k|)
    {q : EuclideanSpace ℝ n} (hq : ‖q‖ = 1) :
    l2OpNorm A ≤ √(σ + ‖(A ^ 2).toEuclideanLin q - σ • q‖) := by
  rw [← Real.sqrt_sq (l2OpNorm_nonneg A)]
  exact Real.sqrt_le_sqrt (l2OpNorm_sq_le_add_norm_sq_sub_smul hA hclosest hq)

/-- Spectrum-formulated tighter spectral norm upper bound: if `l2OpNorm (A ^ 2)` minimizes
`|σ - μ|` over `μ ∈ spectrum ℝ (A ^ 2)` and `‖q‖ = 1`, then
`l2OpNorm A ≤ √(σ + ‖(A ^ 2).toEuclideanLin q - σ • q‖)`. -/
theorem l2OpNorm_le_sqrt_add_norm_sq_sub_smul_of_spectrum {A : Matrix n n ℝ} (hA : A.IsHermitian)
    {σ : ℝ} (hclosest : ∀ μ ∈ spectrum ℝ (A ^ 2), |σ - l2OpNorm (A ^ 2)| ≤ |σ - μ|)
    {q : EuclideanSpace ℝ n} (hq : ‖q‖ = 1) :
    l2OpNorm A ≤ √(σ + ‖(A ^ 2).toEuclideanLin q - σ • q‖) := by
  have _ : Nonempty n := by
    by_contra hemp; have _ : IsEmpty n := not_nonempty_iff.mp hemp
    rw [Subsingleton.elim q 0, norm_zero] at hq; norm_num at hq
  refine l2OpNorm_le_sqrt_add_norm_sq_sub_smul hA (fun k ↦ ?_) hq
  rw [eigenvalues₀_zero_sq_eq_l2OpNorm_sq hA, ← l2OpNorm_sq_eq_of_isHermitian hA]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  rw [← (isHermitian_sq_of_isHermitian hA).eigenvalues_apply_equivOfCardEq k]
  exact hclosest _ ((isHermitian_sq_of_isHermitian hA).eigenvalues_mem_spectrum_real (e k))

end ResidualNormAndUpperBound

/-! ### 2. Rayleigh-Ritz Shift, Run-Time Projection Algorithm, and Relative Frobenius Error -/

section RunTimeAlgorithmAndRelativeError

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Rayleigh quotient (Ritz value) $\sigma(B, q) = \langle q, B q \rangle$ for unit `q`. -/
noncomputable def rayleighShift (B : Matrix n n ℝ) (q : EuclideanSpace ℝ n) : ℝ :=
  inner ℝ q (B.toEuclideanLin q)

/-- Definitional unfolding of `rayleighShift`. -/
theorem rayleighShift_def (B : Matrix n n ℝ) (q : EuclideanSpace ℝ n) :
    rayleighShift B q = inner ℝ q (B.toEuclideanLin q) := by rfl

/-- For symmetric `B` and unit vector `q`, `λ_min(B) ≤ rayleighShift B q ≤ λ_max(B)`. -/
theorem rayleighShift_mem_Icc_eigenvalues₀ [Nonempty n] {B : Matrix n n ℝ} (hB : B.IsHermitian)
    {q : EuclideanSpace ℝ n} (hq : ‖q‖ = 1) :
    hB.eigenvalues₀ ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤
        rayleighShift B q ∧
      rayleighShift B q ≤ hB.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  have hlo := hB.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin q
  have hhi := hB.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq q
  rw [hq, one_pow, mul_one] at hlo hhi
  exact ⟨hlo, hhi⟩

/-- Orthogonal decomposition of the shifted residual norm at `rayleighShift B q`: for any `σ : ℝ`
and unit vector `q`,
`‖B.toEuclideanLin q - σ • q‖ ^ 2 = ‖B.toEuclideanLin q - rayleighShift B q • q‖ ^ 2 +
  (rayleighShift B q - σ) ^ 2`. -/
theorem norm_toEuclideanLin_sub_smul_sq_eq (B : Matrix n n ℝ) (σ : ℝ) {q : EuclideanSpace ℝ n}
    (hq : ‖q‖ = 1) :
    ‖B.toEuclideanLin q - σ • q‖ ^ 2 =
      ‖B.toEuclideanLin q - rayleighShift B q • q‖ ^ 2 + (rayleighShift B q - σ) ^ 2 := by
  set μ := rayleighShift B q
  have hsplit : B.toEuclideanLin q - σ • q = (B.toEuclideanLin q - μ • q) + (μ - σ) • q := by
    rw [sub_smul]; abel
  have horth : inner ℝ (B.toEuclideanLin q - μ • q) ((μ - σ) • q) = 0 := by
    rw [inner_smul_right, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, hq, one_pow, mul_one, real_inner_comm, ← rayleighShift_def B q]
    simp [μ]
  rw [hsplit, norm_add_sq_real, horth, mul_zero, add_zero, norm_smul, Real.norm_eq_abs, hq,
    mul_one, sq_abs]

/-- **Rayleigh-Ritz residual optimality**: among all real shifts `σ`, `rayleighShift B q` minimizes
`‖B.toEuclideanLin q - σ • q‖` when `‖q‖ = 1`. -/
theorem norm_toEuclideanLin_sub_rayleighShift_le (B : Matrix n n ℝ) (σ : ℝ)
    {q : EuclideanSpace ℝ n} (hq : ‖q‖ = 1) :
    ‖B.toEuclideanLin q - rayleighShift B q • q‖ ≤ ‖B.toEuclideanLin q - σ • q‖ :=
  le_of_sq_le_sq
    (by linarith [norm_toEuclideanLin_sub_smul_sq_eq B σ hq, sq_nonneg (rayleighShift B q - σ)])
    (norm_nonneg _)

/-- Ritz-pair spectral norm upper-bound estimator
$\tilde{\lambda} = \sqrt{\sigma + \lVert X^2 q - \sigma q \rVert_2}$. -/
noncomputable def ritzNormBound (X : Matrix n n ℝ) (σ : ℝ) (q : EuclideanSpace ℝ n) : ℝ :=
  √(σ + ‖(X ^ 2).toEuclideanLin q - σ • q‖)

/-- Definitional unfolding of `ritzNormBound`. -/
theorem ritzNormBound_def (X : Matrix n n ℝ) (σ : ℝ) (q : EuclideanSpace ℝ n) :
    ritzNormBound X σ q = √(σ + ‖(X ^ 2).toEuclideanLin q - σ • q‖) := by rfl

/-- `ritzNormBound` is nonnegative. -/
theorem ritzNormBound_nonneg (X : Matrix n n ℝ) (σ : ℝ) (q : EuclideanSpace ℝ n) :
    0 ≤ ritzNormBound X σ q := Real.sqrt_nonneg _

/-- Under the closest-eigenvalue condition on `X ^ 2` and `‖q‖ = 1`,
`l2OpNorm X ≤ ritzNormBound X σ q`. -/
theorem l2OpNorm_le_ritzNormBound [Nonempty n] {X : Matrix n n ℝ} (hX : X.IsHermitian) {σ : ℝ}
    (hclosest : ∀ k : Fin (Fintype.card n),
      |σ - (isHermitian_sq_of_isHermitian hX).eigenvalues₀ ⟨0, Fintype.card_pos⟩| ≤
        |σ - (isHermitian_sq_of_isHermitian hX).eigenvalues₀ k|)
    {q : EuclideanSpace ℝ n} (hq : ‖q‖ = 1) :
    l2OpNorm X ≤ ritzNormBound X σ q :=
  l2OpNorm_le_sqrt_add_norm_sq_sub_smul hX hclosest hq

/-- For nonzero symmetric `X`, `0 < ritzNormBound X σ q` whenever `λ_1(X^2)` is closest to `σ`
and `‖q‖ = 1`. -/
theorem ritzNormBound_pos_of_ne_zero [Nonempty n] {X : Matrix n n ℝ} (hX : X.IsHermitian)
    (hX_ne : X ≠ 0) {σ : ℝ} (hclosest : ∀ k : Fin (Fintype.card n),
      |σ - (isHermitian_sq_of_isHermitian hX).eigenvalues₀ ⟨0, Fintype.card_pos⟩| ≤
        |σ - (isHermitian_sq_of_isHermitian hX).eigenvalues₀ k|)
    {q : EuclideanSpace ℝ n} (hq : ‖q‖ = 1) :
    0 < ritzNormBound X σ q :=
  ((l2OpNorm_nonneg X).lt_of_ne' (l2OpNorm_eq_zero.not.mpr hX_ne)).trans_le
    (l2OpNorm_le_ritzNormBound hX hclosest hq)

/-- Run-time rescaled composite polynomial PSD projection operator
`M • aeval (M⁻¹ • X) (signToReluFilter (compPolyList fs))`. -/
noncomputable def compositeFilterProj (fs : List ℝ[X]) (M : ℝ) (X : Matrix n n ℝ) :
    Matrix n n ℝ :=
  M • Polynomial.aeval (M⁻¹ • X) (signToReluFilter (compPolyList fs))

/-- Definitional unfolding of `compositeFilterProj`. -/
theorem compositeFilterProj_def (fs : List ℝ[X]) (M : ℝ) (X : Matrix n n ℝ) :
    compositeFilterProj fs M X =
      M • Polynomial.aeval (M⁻¹ • X) (signToReluFilter (compPolyList fs)) := by rfl

/-- Iterated matrix loop representation of `compositeFilterProj`: rescales `X₀ = M⁻¹ • X`, iterates
`X_t = aeval X_{t-1} f_t`, and returns `M • ((1 / 2) • (X₀ * (1 + X_T)))`. -/
theorem compositeFilterProj_eq_iterated (fs : List ℝ[X]) (M : ℝ) (X : Matrix n n ℝ) :
    compositeFilterProj fs M X = M • ((1 / 2 : ℝ) • ((M⁻¹ • X) *
      (1 + fs.foldl (fun Y f ↦ Polynomial.aeval Y f) (M⁻¹ • X)))) := by
  rw [compositeFilterProj_def, aeval_signToReluFilter_compPolyList]

/-- When `M ≠ 0`, `M` and `M⁻¹` cancel on `X₀`, yielding `(1 / 2 : ℝ) • (X * (1 + X_T))`. -/
theorem compositeFilterProj_eq_half_mul_one_add (fs : List ℝ[X]) {M : ℝ} (hM : M ≠ 0)
    (X : Matrix n n ℝ) : compositeFilterProj fs M X =
      (1 / 2 : ℝ) • (X * (1 + fs.foldl (fun Y f ↦ Polynomial.aeval Y f) (M⁻¹ • X))) := by
  rw [compositeFilterProj_eq_iterated, smul_comm M (1 / 2 : ℝ), smul_mul_assoc, smul_inv_smul₀ hM]

/-- For `oddDegFiveList cs`, `compositeFilterProj` agrees with `M • evalCompositeOddDegFive`
(`3T + 1` GEMMs). -/
theorem compositeFilterProj_oddDegFiveList_eq_gemm (cs : List (ℝ × ℝ × ℝ)) (M : ℝ)
    (X : Matrix n n ℝ) :
    compositeFilterProj (oddDegFiveList cs) M X = M • evalCompositeOddDegFive cs (M⁻¹ • X) := by
  rw [compositeFilterProj_def, evalCompositeOddDegFive_eq_aeval]

/-- `compositeFilterProj fs M 0 = 0`. -/
@[simp] theorem compositeFilterProj_zero (fs : List ℝ[X]) (M : ℝ) :
    compositeFilterProj fs M (0 : Matrix n n ℝ) = 0 := by
  rw [compositeFilterProj_eq_iterated, smul_zero, Matrix.zero_mul, smul_zero, smul_zero]

/-- `compositeFilterProj` preserves symmetry (`IsHermitian`). -/
theorem isHermitian_compositeFilterProj {X : Matrix n n ℝ} (hX : X.IsHermitian) (fs : List ℝ[X])
    (M : ℝ) : (compositeFilterProj fs M X).IsHermitian := by
  have hmX : (M⁻¹ • X).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hX.eq]
  have haeval := isHermitian_aeval_of_isHermitian hmX (signToReluFilter (compPolyList fs))
  rw [compositeFilterProj_def, Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
    haeval.eq]

/-- Operator-norm error bound for `compositeFilterProj` in terms of `compReluLoss fs`. -/
theorem l2OpNorm_compositeFilterProj_sub_psdConeProj_le {X : Matrix n n ℝ} (hX : X.IsHermitian)
    {M : ℝ} (hM : 0 < M) (hXM : l2OpNorm X ≤ M) (fs : List ℝ[X]) :
    l2OpNorm (compositeFilterProj fs M X - psdConeProj X) ≤ M * compReluLoss fs :=
  l2OpNorm_rescaled_aeval_sub_psdConeProj_le hX hM hXM _
    fun _ hx ↦ abs_eval_signToReluFilter_compPolyList_sub_frelu_le fs hx

/-- Operator-norm error bound for `compositeFilterProj` from any uniform bound `δ` on
`[-1, 1]`. -/
theorem l2OpNorm_compositeFilterProj_sub_psdConeProj_le_of_le {X : Matrix n n ℝ}
    (hX : X.IsHermitian) {M : ℝ} (hM : 0 < M) (hXM : l2OpNorm X ≤ M) (fs : List ℝ[X]) {δ : ℝ}
    (hδ : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |(signToReluFilter (compPolyList fs)).eval x - frelu x| ≤ δ) :
    l2OpNorm (compositeFilterProj fs M X - psdConeProj X) ≤ M * δ :=
  l2OpNorm_rescaled_aeval_sub_psdConeProj_le hX hM hXM _ hδ

/-- Frobenius-norm error bound for `compositeFilterProj` in terms of `compReluLoss fs`. -/
theorem frobNorm_compositeFilterProj_sub_psdConeProj_le {X : Matrix n n ℝ} (hX : X.IsHermitian)
    {M : ℝ} (hM : 0 < M) (hXM : l2OpNorm X ≤ M) (fs : List ℝ[X]) :
    frobNorm (compositeFilterProj fs M X - psdConeProj X) ≤
      √(Fintype.card n : ℝ) * (M * compReluLoss fs) :=
  frobNorm_rescaled_aeval_sub_psdConeProj_le hX hM hXM _
    fun _ hx ↦ abs_eval_signToReluFilter_compPolyList_sub_frelu_le fs hx

/-- Frobenius-norm error bound for `compositeFilterProj` from any uniform bound `δ` on
`[-1, 1]`. -/
theorem frobNorm_compositeFilterProj_sub_psdConeProj_le_of_le {X : Matrix n n ℝ}
    (hX : X.IsHermitian) {M : ℝ} (hM : 0 < M) (hXM : l2OpNorm X ≤ M) (fs : List ℝ[X]) {δ : ℝ}
    (hδ : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |(signToReluFilter (compPolyList fs)).eval x - frelu x| ≤ δ) :
    frobNorm (compositeFilterProj fs M X - psdConeProj X) ≤ √(Fintype.card n : ℝ) * (M * δ) :=
  frobNorm_rescaled_aeval_sub_psdConeProj_le hX hM hXM _ hδ

/-- Closed-form action of `psdConeProj` on a diagonal matrix. -/
theorem psdConeProj_diagonal (d : n → ℝ) :
    psdConeProj (Matrix.diagonal d) = Matrix.diagonal (fun i ↦ frelu (d i)) := by
  simpa using psdConeProj_eq_orthogonal_conj_diagonal
    (Q := (1 : Matrix n n ℝ)) (d := d) (by simp) (by simp)

/-- On a nonempty finite index type, `l2OpNorm (psdConeProj X) = frelu (λ_max(X))` for symmetric
`X`. -/
theorem l2OpNorm_psdConeProj_eq [Nonempty n] {X : Matrix n n ℝ} (hX : X.IsHermitian) :
    l2OpNorm (psdConeProj X) = frelu (hX.eigenvalues₀ ⟨0, Fintype.card_pos⟩) := by
  open scoped Matrix.Norms.L2Operator in
  have hcfc : psdConeProj X = (hX.eigenvectorUnitary : Matrix n n ℝ) *
      Matrix.diagonal (frelu ∘ hX.eigenvalues) * star (hX.eigenvectorUnitary : Matrix n n ℝ) := by
    rw [psdConeProj_eq_cfc_frelu hX, hX.cfc_eq frelu, Matrix.IsHermitian.cfc,
      Unitary.conjStarAlgAut_apply]
    rfl
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  rw [hcfc, l2OpNorm_def, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg (frelu_nonneg _)).mpr fun i ↦ ?_
    rw [Function.comp_apply, Real.norm_of_nonneg (frelu_nonneg _)]
    have hi : hX.eigenvalues i ≤ hX.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
      rw [← e.apply_symm_apply i, hX.eigenvalues_apply_equivOfCardEq]
      exact hX.eigenvalues₀_antitone (Fin.zero_le _)
    rw [frelu_apply, frelu_apply]; exact max_le_max_right 0 hi
  · have hval : (frelu ∘ hX.eigenvalues) (e ⟨0, Fintype.card_pos⟩) =
        frelu (hX.eigenvalues₀ ⟨0, Fintype.card_pos⟩) := by
      rw [Function.comp_apply, hX.eigenvalues_apply_equivOfCardEq]
    simpa only [hval, Real.norm_of_nonneg (frelu_nonneg _)] using
      norm_le_pi_norm (frelu ∘ hX.eigenvalues) (e ⟨0, Fintype.card_pos⟩)

/-- Spectral characterization of positive PSD-projection Frobenius norm: for symmetric `X` on a
nonempty finite index type, `0 < frobNorm (psdConeProj X) ↔ 0 < λ_max(X)`. -/
theorem frobNorm_psdConeProj_pos_iff [Nonempty n] {X : Matrix n n ℝ} (hX : X.IsHermitian) :
    0 < frobNorm (psdConeProj X) ↔ 0 < hX.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  rw [(frobNorm_nonneg _).lt_iff_ne', Ne, frobNorm_eq_zero, ← l2OpNorm_eq_zero,
    l2OpNorm_psdConeProj_eq hX, frelu_apply]
  refine ⟨fun hne ↦ ?_, fun hpos ↦ ?_⟩
  · by_contra hle; push Not at hle; exact hne (max_eq_right hle)
  · rw [max_eq_left hpos.le]; exact hpos.ne'

/-- Relative Frobenius projection error
$\lVert A_+ - \Pi_{\mathbb{S}^n_+}(A) \rVert_{\mathrm{F}} /
\lVert \Pi_{\mathbb{S}^n_+}(A) \rVert_{\mathrm{F}}$. -/
noncomputable def relFrobError (A_plus A : Matrix n n ℝ) : ℝ :=
  frobNorm (A_plus - psdConeProj A) / frobNorm (psdConeProj A)

/-- Definitional unfolding of `relFrobError`. -/
theorem relFrobError_def (A_plus A : Matrix n n ℝ) :
    relFrobError A_plus A = frobNorm (A_plus - psdConeProj A) / frobNorm (psdConeProj A) := by rfl

/-- `relFrobError` is nonnegative. -/
theorem relFrobError_nonneg (A_plus A : Matrix n n ℝ) : 0 ≤ relFrobError A_plus A :=
  div_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _)

/-- Relative Frobenius error of `psdConeProj A` against `A` vanishes. -/
@[simp] theorem relFrobError_psdConeProj_self (A : Matrix n n ℝ) :
    relFrobError (psdConeProj A) A = 0 := by simp [relFrobError_def]

/-- When `0 < frobNorm (psdConeProj A)`, `relFrobError A_plus A = 0 ↔ A_plus = psdConeProj A`. -/
theorem relFrobError_eq_zero_iff {A_plus A : Matrix n n ℝ} (hpos : 0 < frobNorm (psdConeProj A)) :
    relFrobError A_plus A = 0 ↔ A_plus = psdConeProj A := by
  rw [relFrobError_def, div_eq_zero_iff, or_iff_left hpos.ne', frobNorm_eq_zero, sub_eq_zero]

/-- Relative Frobenius error bound for `compositeFilterProj` guarded by
`0 < frobNorm (psdConeProj X)`. -/
theorem relFrobError_compositeFilterProj_le {X : Matrix n n ℝ} (hX : X.IsHermitian)
    (hpos : 0 < frobNorm (psdConeProj X)) {M : ℝ} (hM : 0 < M) (hXM : l2OpNorm X ≤ M)
    (fs : List ℝ[X]) {δ : ℝ} (hδ : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |(signToReluFilter (compPolyList fs)).eval x - frelu x| ≤ δ) :
    relFrobError (compositeFilterProj fs M X) X ≤
      √(Fintype.card n : ℝ) * (M * δ) / frobNorm (psdConeProj X) := by
  rw [relFrobError_def]
  exact div_le_div_of_nonneg_right
    (frobNorm_compositeFilterProj_sub_psdConeProj_le_of_le hX hM hXM fs hδ) hpos.le

/-- End-to-end run-time projection guarantee (Algorithm 2) combining Ritz rescaling
`M = ritzNormBound X σ q` with `compositeFilterProj` on any symmetric matrix `X` with
`0 < λ_max(X)`: positivity of `frobNorm (psdConeProj X)` and `ritzNormBound X σ q` hold
automatically, together with absolute `ℓ²` and relative Frobenius error bounds. -/
theorem relFrobError_algorithmTwo_le [Nonempty n] {X : Matrix n n ℝ} (hX : X.IsHermitian)
    (hlammax : 0 < hX.eigenvalues₀ ⟨0, Fintype.card_pos⟩) {σ : ℝ}
    (hclosest : ∀ k : Fin (Fintype.card n),
      |σ - (isHermitian_sq_of_isHermitian hX).eigenvalues₀ ⟨0, Fintype.card_pos⟩| ≤
        |σ - (isHermitian_sq_of_isHermitian hX).eigenvalues₀ k|)
    {q : EuclideanSpace ℝ n} (hq : ‖q‖ = 1) (fs : List ℝ[X]) :
    0 < frobNorm (psdConeProj X) ∧ 0 < ritzNormBound X σ q ∧
      l2OpNorm (compositeFilterProj fs (ritzNormBound X σ q) X - psdConeProj X) ≤
        ritzNormBound X σ q * compReluLoss fs ∧
      relFrobError (compositeFilterProj fs (ritzNormBound X σ q) X) X ≤
        √(Fintype.card n : ℝ) * (ritzNormBound X σ q * compReluLoss fs) /
          frobNorm (psdConeProj X) ∧
      relFrobError (compositeFilterProj fs (ritzNormBound X σ q) X) X ≤
        √(Fintype.card n : ℝ) * (ritzNormBound X σ q * compReluLoss fs) /
          hX.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  have hpos_frob : 0 < frobNorm (psdConeProj X) := (frobNorm_psdConeProj_pos_iff hX).mpr hlammax
  have hX_ne : X ≠ 0 := fun h0 ↦ by
    rw [h0, psdConeProj_zero, frobNorm_zero] at hpos_frob; exact lt_irrefl 0 hpos_frob
  have hM_pos : 0 < ritzNormBound X σ q := ritzNormBound_pos_of_ne_zero hX hX_ne hclosest hq
  have hXM : l2OpNorm X ≤ ritzNormBound X σ q := l2OpNorm_le_ritzNormBound hX hclosest hq
  have hl2 := l2OpNorm_compositeFilterProj_sub_psdConeProj_le hX hM_pos hXM fs
  have hrel := relFrobError_compositeFilterProj_le hX hpos_frob hM_pos hXM fs
    fun _ hx ↦ abs_eval_signToReluFilter_compPolyList_sub_frelu_le fs hx
  have hlam_le_frob : hX.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ frobNorm (psdConeProj X) := by
    calc hX.eigenvalues₀ ⟨0, Fintype.card_pos⟩
        = frelu (hX.eigenvalues₀ ⟨0, Fintype.card_pos⟩) := (frelu_of_nonneg hlammax.le).symm
      _ = l2OpNorm (psdConeProj X) := (l2OpNorm_psdConeProj_eq hX).symm
      _ ≤ frobNorm (psdConeProj X) := l2OpNorm_le_frobNorm _
  have hnum_nonneg : 0 ≤ √(Fintype.card n : ℝ) * (ritzNormBound X σ q * compReluLoss fs) :=
    mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hM_pos.le (compReluLoss_nonneg fs))
  exact ⟨hpos_frob, hM_pos, hl2, hrel,
    hrel.trans (div_le_div_of_nonneg_left hnum_nonneg hlammax hlam_le_frob)⟩

end RunTimeAlgorithmAndRelativeError

/-! ### 3. Intended-Domain Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

private lemma eigenvalues₀_diagonal_fin_two_desc {a b : ℝ} (hab : b ≤ a) :
    (Matrix.isHermitian_diagonal ![a, b]).eigenvalues₀ ⟨0, Fintype.card_pos⟩ = a ∧
      (Matrix.isHermitian_diagonal ![a, b]).eigenvalues₀
        ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ = b := by
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![a, b]
  have hD : D.IsHermitian := Matrix.isHermitian_diagonal ![a, b]
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  have hDe₀ : D.toEuclideanLin e₀ = a • e₀ := by
    ext j; fin_cases j <;> simp [D, e₀, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hDe₁ : D.toEuclideanLin e₁ = b • e₁ := by
    ext j; fin_cases j <;> simp [D, e₁, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have h0_le : hD.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ a :=
    Matrix.eigenvalues₀_zero_diagonal_le fun i ↦ by fin_cases i <;> simp [hab]
  have ha_le : a ≤ hD.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
    have hup := hD.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq e₀
    rw [hDe₀, real_inner_smul_right, real_inner_self_eq_norm_sq, he₀] at hup; linarith
  have hb_le : b ≤ hD.eigenvalues₀
      ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
    Matrix.le_eigenvalues₀_last_diagonal fun i ↦ by fin_cases i <;> simp [hab]
  have h1_le : hD.eigenvalues₀
      ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤ b := by
    have hlo := hD.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin e₁
    rw [hDe₁, real_inner_smul_right, real_inner_self_eq_norm_sq, he₁] at hlo; linarith
  exact ⟨le_antisymm h0_le ha_le, le_antisymm h1_le hb_le⟩

/-- **Non-vacuity witness on `Fin 2`**: on the genuinely indefinite symmetric matrix
`B = Matrix.diagonal ![2, -1]` with non-eigenvalue Ritz shift `σ = 3` and unit vector `e₀`, every
hypothesis of `relFrobError_algorithmTwo_le` holds (`0 < λ_max(B) = 2` and `λ_1(B^2) = 4` is
closest to `σ = 3`), `ritzNormBound B 3 e₀ = 2 = l2OpNorm B < √5 = frobNorm B`, and
`frobNorm (psdConeProj B) = 2`. -/
theorem ritzNormBound_fin_two_indefinite_witness :
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(2 : ℝ), -1]
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    ∃ hB : B.IsHermitian, ¬ B.PosSemidef ∧ ¬ (-B).PosSemidef ∧
      hB.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = 2 ∧
      (∀ k : Fin (Fintype.card (Fin 2)),
        |(3 : ℝ) - (isHermitian_sq_of_isHermitian hB).eigenvalues₀ ⟨0, Fintype.card_pos⟩| ≤
          |(3 : ℝ) - (isHermitian_sq_of_isHermitian hB).eigenvalues₀ k|) ∧
      ‖e₀‖ = 1 ∧ ritzNormBound B 3 e₀ = 2 ∧ l2OpNorm B = 2 ∧
      ritzNormBound B 3 e₀ < frobNorm B ∧ frobNorm (psdConeProj B) = 2 := by
  dsimp only
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(2 : ℝ), -1]
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hB : B.IsHermitian := Matrix.isHermitian_diagonal ![(2 : ℝ), -1]
  have hnot_psd : ¬ B.PosSemidef := fun hpsd ↦ by
    have h : 0 ≤ B 1 1 := hpsd.diag_nonneg; simp [B] at h; linarith
  have hnot_neg_psd : ¬ (-B).PosSemidef := fun hpsd ↦ by
    have h : 0 ≤ (-B) 0 0 := hpsd.diag_nonneg; simp [B] at h; linarith
  obtain ⟨hB0, -⟩ := eigenvalues₀_diagonal_fin_two_desc (show (-1 : ℝ) ≤ 2 by norm_num)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hB2 : B ^ 2 = Matrix.diagonal ![(4 : ℝ), 1] := by
    rw [sq, Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp; norm_num
  obtain ⟨hB2_0, hB2_1⟩ := eigenvalues₀_diagonal_fin_two_desc (show (1 : ℝ) ≤ 4 by norm_num)
  have hcongr : ∀ k, (isHermitian_sq_of_isHermitian hB).eigenvalues₀ k =
      (Matrix.isHermitian_diagonal ![(4 : ℝ), 1]).eigenvalues₀ k := fun _ ↦ by congr 1
  have hsq0 : (isHermitian_sq_of_isHermitian hB).eigenvalues₀ ⟨0, Fintype.card_pos⟩ = 4 :=
    (hcongr _).trans hB2_0
  have hsq1 : (isHermitian_sq_of_isHermitian hB).eigenvalues₀
      ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ = 1 :=
    (hcongr _).trans hB2_1
  have hclosest : ∀ k : Fin (Fintype.card (Fin 2)),
      |(3 : ℝ) - (isHermitian_sq_of_isHermitian hB).eigenvalues₀ ⟨0, Fintype.card_pos⟩| ≤
        |(3 : ℝ) - (isHermitian_sq_of_isHermitian hB).eigenvalues₀ k| := fun ⟨val, hlt⟩ ↦ by
    have hlt2 : val < 2 := by simpa using hlt
    interval_cases val
    · exact le_rfl
    · rw [hsq0]
      have hk1 : (⟨1, hlt⟩ : Fin (Fintype.card (Fin 2))) =
          ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := rfl
      rw [hk1, hsq1]; norm_num
  have hB2e₀ : (B ^ 2).toEuclideanLin e₀ - (3 : ℝ) • e₀ = e₀ := by
    ext j; fin_cases j <;> simp [hB2, e₀, Matrix.toEuclideanLin, Matrix.toLpLin_apply]; norm_num
  have hsqrt4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hritz : ritzNormBound B 3 e₀ = 2 := by
    rw [ritzNormBound_def, hB2e₀, he₀, show (3 : ℝ) + 1 = 4 by norm_num, hsqrt4]
  have hl2 : l2OpNorm B = 2 := by
    have hsq : l2OpNorm B ^ 2 = 4 := by rw [← eigenvalues₀_zero_sq_eq_l2OpNorm_sq hB, hsq0]
    nlinarith [l2OpNorm_nonneg B]
  have hfrobB : frobNorm B = √5 := by
    have hsq : frobNorm B ^ 2 = 5 := by
      rw [frobNorm_sq_eq_sum_sq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [B]; norm_num
    rw [← Real.sqrt_sq (frobNorm_nonneg B), hsq]
  have hlt_frob : ritzNormBound B 3 e₀ < frobNorm B := by
    rw [hritz, hfrobB, ← hsqrt4]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hfrob_proj : frobNorm (psdConeProj B) = 2 := by
    have hproj : psdConeProj B = Matrix.diagonal ![(2 : ℝ), 0] := by
      rw [psdConeProj_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp [frelu_apply]
    have hsq : frobNorm (psdConeProj B) ^ 2 = 4 := by
      rw [hproj, frobNorm_sq_eq_sum_sq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp; norm_num
    nlinarith [frobNorm_nonneg (psdConeProj B)]
  exact ⟨hB, hnot_psd, hnot_neg_psd, hB0, hclosest, he₀, hritz, hl2, hlt_frob, hfrob_proj⟩

/-- **Hypothesis-sharpness counterexample on `Fin 2`**: on `A = Matrix.diagonal ![2, 1]`, choosing
`σ = 1` (closest to `λ_2(A^2) = 1` rather than `λ_1(A^2) = 4`) and `q = e₁` yields
`ritzNormBound A 1 e₁ = 1 < 2 = l2OpNorm A`, showing that the closest-eigenvalue condition in
`l2OpNorm_le_sqrt_add_norm_sq_sub_smul` cannot be dropped. -/
theorem ritzNormBound_closest_eigenvalue_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(2 : ℝ), 1]
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    A.IsHermitian ∧ ‖e₁‖ = 1 ∧ ritzNormBound A 1 e₁ = 1 ∧ l2OpNorm A = 2 ∧
      ritzNormBound A 1 e₁ < l2OpNorm A := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(2 : ℝ), 1]
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hA : A.IsHermitian := Matrix.isHermitian_diagonal ![(2 : ℝ), 1]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  have hA2 : A ^ 2 = Matrix.diagonal ![(4 : ℝ), 1] := by
    rw [sq, Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp; norm_num
  have hA2e₁ : (A ^ 2).toEuclideanLin e₁ - (1 : ℝ) • e₁ = 0 := by
    ext j; fin_cases j <;> simp [hA2, e₁, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hritz : ritzNormBound A 1 e₁ = 1 := by rw [ritzNormBound_def, hA2e₁, norm_zero]; norm_num
  obtain ⟨hA2_0, -⟩ := eigenvalues₀_diagonal_fin_two_desc (show (1 : ℝ) ≤ 4 by norm_num)
  have hl2 : l2OpNorm A = 2 := by
    have hcongr : (isHermitian_sq_of_isHermitian hA).eigenvalues₀ ⟨0, Fintype.card_pos⟩ =
        (Matrix.isHermitian_diagonal ![(4 : ℝ), 1]).eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
      congr 1
    have hsq : l2OpNorm A ^ 2 = 4 := by
      rw [← eigenvalues₀_zero_sq_eq_l2OpNorm_sq hA, hcongr, hA2_0]
    nlinarith [l2OpNorm_nonneg A]
  exact ⟨hA, he₁, hritz, hl2, by linarith⟩

end Witnesses

end Papers.arxiv_2507_09165
