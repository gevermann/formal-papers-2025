module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mitchell Scott, Tianshi Xu, Ziyuan Tang,
   Alexandra Pichette-Emmons, Qiang Ye, Yousef Saad, Yuanzhe Xi, "Design Criteria for SGD
   Preconditioners: Local Conditioning, Noise Floors, and Basin Stability", arXiv:2511.19716,
   https://arxiv.org/abs/2511.19716. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_19716.WeightedMetric

/-!
# Low-Rank Spectral Deflation Preconditioners and Closed-Form Regimes

Formalizes low-rank spectral deflation preconditioners and the three closed-form spectral deflation
regimes for `Papers.«arxiv-2511.19716»` (`\label{sec:diagnostic-quadratic}`, `\label{fig:bound}`):

1. **Spectral deflation preconditioners (`spectralDeflation`, `deflatedEigenvalue`)**:
   `M = 1 + ∑ i ∈ S, (τ i - 1) • u_i u_iᵀ` in the canonical orthonormal eigenbasis of a real
   Hermitian matrix `H`, action on eigenvectors, multiplicative semigroup law, positive
   definiteness, closed-form inverse `M⁻¹`, symmetric inverse-square-root factor
   `P = 1 + ∑ i ∈ S, (τ i ^ (-1/2) - 1) • u_i u_iᵀ`, preconditioned spectrum `λ_i / τ_i`
   (`i ∈ S`) vs. `λ_i` (`i ∉ S`), and exact trace and extremal eigenvalue formulas.
2. **Three closed-form spectral deflation regimes**:
   - Top-eigenvalue unit deflation (`τ_i = λ_i > 1` on `S`): strictly decreases `tr(M⁻¹ * H)`
     and `λ_max` while preserving `λ_min`.
   - Target-`v` deflation (`τ_i = λ_i / v` for `v` bracketed by the undeflated spectrum):
     preserves both `λ_min` and `λ_max` while varying `tr(M⁻¹ * H)` affinely in `v`.
   - Bottom-eigenvalue unit deflation (`τ_i = λ_i < 1` on `S`): strictly increases both
     `λ_min` and `tr(M⁻¹ * H)`.
3. **Concrete `Fin 3` witness**: `diagnostic_quadratic_deflation_witness_fin_three` jointly
   realizes all three regimes on `diag(1 / 2, 2, 8)`.

All declarations are proved in Lean with standard Lean axioms.

## Main declarations

- `spectralDeflation`, `toEuclideanLin_spectralDeflation_eigenvectorBasis`,
  `spectralDeflation_mul_spectralDeflation`, `posDef_spectralDeflation`,
  `inv_spectralDeflation`, `spectralDeflation_sqrt_factor`.
- `deflatedEigenvalue`, `precond_spectralDeflation_eq_inv_mul`,
  `trace_inv_spectralDeflation_mul`, `maxEigenvalue_precond_spectralDeflation`,
  `minEigenvalue_precond_spectralDeflation`.
- `trace_inv_top_unit_deflation_lt`, `maxEigenvalue_top_unit_deflation_lt`,
  `minEigenvalue_top_unit_deflation_eq`, `target_deflation_regime`,
  `trace_inv_target_deflation_lt_of_lt`, `trace_lt_inv_bottom_unit_deflation`,
  `minEigenvalue_lt_bottom_unit_deflation`, `diagnostic_quadratic_deflation_witness_fin_three`.

## Source correspondence

Read against `main.tex` (`arXiv:2511.19716`):
- `\label{sec:diagnostic-quadratic}`, `\label{fig:bound}` (lines 701–703, 721–736):
  `spectralDeflation`, `deflatedEigenvalue`, closed-form trace and extremal eigenvalue formulas,
  all three spectral deflation regimes, and `diagnostic_quadratic_deflation_witness_fin_three`.

-/

public section

namespace Papers.arxiv_2511_19716

open InnerProductSpace
open scoped Matrix MatrixOrder RealInnerProductSpace

/-! ### 1. Spectral Deflation Preconditioner and Closed-Form Spectrum -/

section SpectralDeflation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma inner_toEuclideanLin_symm {H : Matrix ι ι ℝ} (hH : H.IsSymm)
    (x y : EuclideanSpace ℝ ι) : ⟪x, H.toEuclideanLin y⟫_ℝ = ⟪H.toEuclideanLin x, y⟫_ℝ :=
  (Matrix.inner_toEuclideanLin_comm_of_isSymm hH x y).trans (real_inner_comm _ _)

private lemma norm_sq_eq_sum_repr_sq {α : Type*} [Fintype α]
    (b : OrthonormalBasis α ℝ (EuclideanSpace ℝ α)) (x : EuclideanSpace ℝ α) :
    ‖x‖ ^ 2 = ∑ i : α, (b.repr x i) ^ 2 := by
  rw [← b.repr.norm_map x, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]

/-- Low-rank spectral deflation preconditioner
`M = 1 + ∑ i ∈ S, (τ i - 1) • u_i u_iᵀ` constructed from a subset `S` of the canonical
orthonormal eigenbasis `hH.eigenvectorBasis` of `H` and target weights `τ`. -/
noncomputable def spectralDeflation {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (S : Finset ι)
    (τ : ι → ℝ) : Matrix ι ι ℝ :=
  1 + ∑ i ∈ S, (τ i - 1) •
    Matrix.vecMulVec (hH.eigenvectorBasis i).ofLp (hH.eigenvectorBasis i).ofLp

/-- Definitional expansion of `spectralDeflation`. -/
theorem spectralDeflation_def {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (S : Finset ι)
    (τ : ι → ℝ) :
    spectralDeflation hH S τ = 1 + ∑ i ∈ S, (τ i - 1) •
      Matrix.vecMulVec (hH.eigenvectorBasis i).ofLp (hH.eigenvectorBasis i).ofLp := by rfl

/-- Deflating on the empty index set `∅` yields the identity matrix `1`. -/
@[simp, grind =]
theorem spectralDeflation_empty {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (τ : ι → ℝ) :
    spectralDeflation hH ∅ τ = 1 := by simp [spectralDeflation_def]

/-- Spectral deflation with constant unit weights `τ = 1` equals the identity matrix `1`. -/
@[simp, grind =]
theorem spectralDeflation_const_one {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (S : Finset ι) :
    spectralDeflation hH S (fun _ ↦ 1) = 1 := by simp [spectralDeflation_def]

/-- Congruence of `spectralDeflation` when target weights agree on `S`. -/
theorem spectralDeflation_congr {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (S : Finset ι)
    {τ₁ τ₂ : ι → ℝ} (h : ∀ i ∈ S, τ₁ i = τ₂ i) :
    spectralDeflation hH S τ₁ = spectralDeflation hH S τ₂ := by
  rw [spectralDeflation_def, spectralDeflation_def]
  exact congrArg (1 + ·) (Finset.sum_congr rfl fun i hi ↦ by rw [h i hi])

private lemma toEuclideanLin_vecMulVec_self (v x : EuclideanSpace ℝ ι) :
    (Matrix.vecMulVec v.ofLp v.ofLp).toEuclideanLin x = ⟪v, x⟫_ℝ • v := by
  apply WithLp.ofLp_injective 2; ext k
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial]
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma toEuclideanLin_one_apply (x : EuclideanSpace ℝ ι) :
    (1 : Matrix ι ι ℝ).toEuclideanLin x = x := by
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]

/-- Action of `spectralDeflation hH S τ` on the `i`-th eigenvector of `hH`: eigenvectors in `S`
are scaled by `τ i` while eigenvectors outside `S` are fixed (`1`). -/
theorem toEuclideanLin_spectralDeflation_eigenvectorBasis {H : Matrix ι ι ℝ}
    (hH : H.IsHermitian) (S : Finset ι) (τ : ι → ℝ) (i : ι) :
    (spectralDeflation hH S τ).toEuclideanLin (hH.eigenvectorBasis i) =
      (if i ∈ S then τ i else 1) • hH.eigenvectorBasis i := by
  set u := hH.eigenvectorBasis
  have horth : ∀ j : ι, ⟪u j, u i⟫_ℝ = if j = i then 1 else 0 :=
    fun j ↦ orthonormal_iff_ite.mp u.orthonormal j i
  rw [spectralDeflation_def, map_add, map_sum, LinearMap.add_apply, toEuclideanLin_one_apply,
    LinearMap.sum_apply]
  have hsum : (∑ j ∈ S, ((τ j - 1) •
      Matrix.vecMulVec (u j).ofLp (u j).ofLp).toEuclideanLin (u i)) =
        ∑ j ∈ S, if j = i then (τ j - 1) • u j else 0 :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [map_smul, LinearMap.smul_apply, toEuclideanLin_vecMulVec_self, horth j]
      split_ifs <;> simp
  rw [hsum, Finset.sum_ite_eq' S i]
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte]; module
  · simp [hi]

/-- Symmetry of `spectralDeflation hH S τ`. -/
theorem isSymm_spectralDeflation {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (S : Finset ι)
    (τ : ι → ℝ) : (spectralDeflation hH S τ).IsSymm := by
  change (spectralDeflation hH S τ)ᵀ = spectralDeflation hH S τ
  rw [spectralDeflation_def, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_sum]
  refine congrArg (1 + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [Matrix.transpose_smul]; congr 1; ext r c; simp [Matrix.vecMulVec_apply, mul_comm]

/-- Hermitianness of `spectralDeflation hH S τ`. -/
theorem isHermitian_spectralDeflation {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (S : Finset ι)
    (τ : ι → ℝ) : (spectralDeflation hH S τ).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_spectralDeflation hH S τ)

private lemma eq_of_toEuclideanLin_eigenvectorBasis {H A B : Matrix ι ι ℝ} (hH : H.IsHermitian)
    (h : ∀ i : ι, A.toEuclideanLin (hH.eigenvectorBasis i) =
      B.toEuclideanLin (hH.eigenvectorBasis i)) : A = B :=
  Matrix.toEuclideanLin.injective (hH.eigenvectorBasis.toBasis.ext h)

/-- Multiplicative semigroup law for spectral deflation preconditioners sharing the same eigenbasis
and index subset `S`: weights multiply coordinatewise on `S`. -/
theorem spectralDeflation_mul_spectralDeflation {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    (S : Finset ι) (τ₁ τ₂ : ι → ℝ) :
    spectralDeflation hH S τ₁ * spectralDeflation hH S τ₂ =
      spectralDeflation hH S (fun i ↦ τ₁ i * τ₂ i) := by
  refine eq_of_toEuclideanLin_eigenvectorBasis hH fun i ↦ ?_
  rw [Matrix.mul_toEuclideanLin_apply, toEuclideanLin_spectralDeflation_eigenvectorBasis,
    map_smul, toEuclideanLin_spectralDeflation_eigenvectorBasis,
    toEuclideanLin_spectralDeflation_eigenvectorBasis, smul_smul]
  by_cases hi : i ∈ S <;> simp [hi, mul_comm]

/-- When all target weights on `S` are strictly positive, `spectralDeflation hH S τ` is positive
definite. -/
theorem posDef_spectralDeflation {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (S : Finset ι)
    {τ : ι → ℝ} (hτ : ∀ i ∈ S, 0 < τ i) : (spectralDeflation hH S τ).PosDef := by
  let q : ι → ℝ := fun i ↦ Real.sqrt (τ i)
  let q_inv : ι → ℝ := fun i ↦ (Real.sqrt (τ i))⁻¹
  have hgram : (spectralDeflation hH S q)ᵀ * spectralDeflation hH S q =
      spectralDeflation hH S τ := by
    rw [(isSymm_spectralDeflation hH S q).eq, spectralDeflation_mul_spectralDeflation]
    exact spectralDeflation_congr hH S fun i hi ↦ Real.mul_self_sqrt (hτ i hi).le
  have hmul_r : spectralDeflation hH S q * spectralDeflation hH S q_inv = 1 := by
    rw [spectralDeflation_mul_spectralDeflation, spectralDeflation_congr hH S (τ₂ := fun _ ↦ 1)
      fun i hi ↦ mul_inv_cancel₀ (Real.sqrt_pos.mpr (hτ i hi)).ne', spectralDeflation_const_one]
  have hmul_l : spectralDeflation hH S q_inv * spectralDeflation hH S q = 1 := by
    rw [spectralDeflation_mul_spectralDeflation, spectralDeflation_congr hH S (τ₂ := fun _ ↦ 1)
      fun i hi ↦ inv_mul_cancel₀ (Real.sqrt_pos.mpr (hτ i hi)).ne', spectralDeflation_const_one]
  exact (Matrix.isUnit_iff_posDef_of_transpose_mul_self hgram).mp
    ⟨⟨spectralDeflation hH S q, spectralDeflation hH S q_inv, hmul_r, hmul_l⟩, rfl⟩

/-- Closed-form matrix inverse `(spectralDeflation hH S τ)⁻¹ = spectralDeflation hH S (τ⁻¹)` when
`∀ i ∈ S, 0 < τ i`. -/
theorem inv_spectralDeflation {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (S : Finset ι)
    {τ : ι → ℝ} (hτ : ∀ i ∈ S, 0 < τ i) :
    (spectralDeflation hH S τ)⁻¹ = spectralDeflation hH S (fun i ↦ (τ i)⁻¹) :=
  Matrix.inv_eq_right_inv <| by
    rw [spectralDeflation_mul_spectralDeflation, spectralDeflation_congr hH S (τ₂ := fun _ ↦ 1)
      fun i hi ↦ mul_inv_cancel₀ (hτ i hi).ne', spectralDeflation_const_one]

/-- Symmetric inverse-square-root factorization `(spectralDeflation hH S τ)⁻¹ = P * Pᵀ` with
`P = spectralDeflation hH S (fun i ↦ 1 / √(τ i))` and `Pᵀ = P` when `∀ i ∈ S, 0 < τ i`. -/
theorem spectralDeflation_sqrt_factor {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (S : Finset ι)
    {τ : ι → ℝ} (hτ : ∀ i ∈ S, 0 < τ i) :
    let P := spectralDeflation hH S (fun i ↦ 1 / Real.sqrt (τ i))
    (spectralDeflation hH S τ)⁻¹ = P * Pᵀ ∧ Pᵀ = P := by
  dsimp only; set P := spectralDeflation hH S (fun i ↦ 1 / Real.sqrt (τ i))
  have hPsymm : Pᵀ = P := (isSymm_spectralDeflation hH S _).eq
  refine ⟨?_, hPsymm⟩
  rw [hPsymm, inv_spectralDeflation hH S hτ, spectralDeflation_mul_spectralDeflation]
  exact spectralDeflation_congr hH S fun i hi ↦ by
    rw [one_div_mul_one_div, Real.mul_self_sqrt (hτ i hi).le, one_div]

/-- The `i`-th preconditioned eigenvalue of `H` under `spectralDeflation hH S τ`, equal to
`hH.eigenvalues i / τ i` for deflated indices `i ∈ S` and `hH.eigenvalues i` for `i ∉ S`. -/
noncomputable def deflatedEigenvalue {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (S : Finset ι)
    (τ : ι → ℝ) (i : ι) : ℝ :=
  if i ∈ S then hH.eigenvalues i / τ i else hH.eigenvalues i

/-- Definitional expansion of `deflatedEigenvalue`. -/
theorem deflatedEigenvalue_def {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (S : Finset ι)
    (τ : ι → ℝ) (i : ι) :
    deflatedEigenvalue hH S τ i =
      if i ∈ S then hH.eigenvalues i / τ i else hH.eigenvalues i := by rfl

/-- Evaluation of `deflatedEigenvalue` at a deflated index `i ∈ S`. -/
@[simp, grind =]
theorem deflatedEigenvalue_of_mem {H : Matrix ι ι ℝ} (hH : H.IsHermitian) {S : Finset ι}
    (τ : ι → ℝ) {i : ι} (hi : i ∈ S) :
    deflatedEigenvalue hH S τ i = hH.eigenvalues i / τ i := by simp [deflatedEigenvalue_def, hi]

/-- Evaluation of `deflatedEigenvalue` at an undeflated index `i ∉ S`. -/
@[simp, grind =]
theorem deflatedEigenvalue_of_notMem {H : Matrix ι ι ℝ} (hH : H.IsHermitian) {S : Finset ι}
    (τ : ι → ℝ) {i : ι} (hi : i ∉ S) :
    deflatedEigenvalue hH S τ i = hH.eigenvalues i := by simp [deflatedEigenvalue_def, hi]

/-- On the empty deflation set `∅`, `deflatedEigenvalue` returns `hH.eigenvalues i`. -/
@[grind =]
theorem deflatedEigenvalue_empty {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (τ : ι → ℝ) (i : ι) :
    deflatedEigenvalue hH ∅ τ i = hH.eigenvalues i := by simp

/-- Hermitianness of the symmetrically preconditioned curvature matrix `Pᵀ * H * P` associated with
`P = spectralDeflation hH S (fun i ↦ 1 / √(τ i))`. -/
theorem isHermitian_precond_spectralDeflation {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    (S : Finset ι) (τ : ι → ℝ) :
    ((spectralDeflation hH S (fun i ↦ 1 / Real.sqrt (τ i)))ᵀ * H *
      spectralDeflation hH S (fun i ↦ 1 / Real.sqrt (τ i))).IsHermitian := by
  set P := spectralDeflation hH S (fun i ↦ 1 / Real.sqrt (τ i))
  rw [Matrix.isHermitian_iff_isSymm]; change (Pᵀ * H * P)ᵀ = Pᵀ * H * P
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    (Matrix.isHermitian_iff_isSymm.mp hH).eq, Matrix.mul_assoc]

private lemma toEuclideanLin_eigenvectorBasis_self {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (i : ι) :
    A.toEuclideanLin (hA.eigenvectorBasis i) = hA.eigenvalues i • hA.eigenvectorBasis i :=
  WithLp.ofLp_injective 2 <| by
    simpa only [Matrix.toLpLin_apply, WithLp.ofLp_smul] using hA.mulVec_eigenvectorBasis i

/-- Diagonal action of `Pᵀ * H * P` (`P = spectralDeflation hH S (fun j ↦ 1 / √(τ j))`) on the
canonical eigenbasis `hH.eigenvectorBasis` with eigenvalues `deflatedEigenvalue hH S τ i`. -/
theorem toEuclideanLin_precond_spectralDeflation_eigenvectorBasis {H : Matrix ι ι ℝ}
    (hH : H.IsHermitian) (S : Finset ι) {τ : ι → ℝ} (hτ : ∀ i ∈ S, 0 < τ i) (i : ι) :
    ((spectralDeflation hH S (fun j ↦ 1 / Real.sqrt (τ j)))ᵀ * H *
      spectralDeflation hH S (fun j ↦ 1 / Real.sqrt (τ j))).toEuclideanLin
        (hH.eigenvectorBasis i) =
      deflatedEigenvalue hH S τ i • hH.eigenvectorBasis i := by
  set P := spectralDeflation hH S (fun j ↦ 1 / Real.sqrt (τ j))
  rw [(isSymm_spectralDeflation hH S _).eq, Matrix.mul_toEuclideanLin_apply,
    Matrix.mul_toEuclideanLin_apply, toEuclideanLin_spectralDeflation_eigenvectorBasis, map_smul,
    toEuclideanLin_eigenvectorBasis_self hH, smul_smul, map_smul,
    toEuclideanLin_spectralDeflation_eigenvectorBasis, smul_smul, deflatedEigenvalue_def]
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte]; congr 1
    calc (1 / Real.sqrt (τ i) * hH.eigenvalues i) * (1 / Real.sqrt (τ i))
        = hH.eigenvalues i / (Real.sqrt (τ i) * Real.sqrt (τ i)) := by ring
      _ = hH.eigenvalues i / τ i := by rw [Real.mul_self_sqrt (hτ i hi).le]
  · simp [hi]

/-- Commutativity collapse `Pᵀ * H * P = (spectralDeflation hH S τ)⁻¹ * H` when
`P = spectralDeflation hH S (fun j ↦ 1 / √(τ j))` and `∀ i ∈ S, 0 < τ i`. -/
theorem precond_spectralDeflation_eq_inv_mul {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    (S : Finset ι) {τ : ι → ℝ} (hτ : ∀ i ∈ S, 0 < τ i) :
    (spectralDeflation hH S (fun j ↦ 1 / Real.sqrt (τ j)))ᵀ * H *
      spectralDeflation hH S (fun j ↦ 1 / Real.sqrt (τ j)) =
        (spectralDeflation hH S τ)⁻¹ * H := by
  refine eq_of_toEuclideanLin_eigenvectorBasis hH fun i ↦ ?_
  rw [toEuclideanLin_precond_spectralDeflation_eigenvectorBasis hH S hτ i,
    inv_spectralDeflation hH S hτ, Matrix.mul_toEuclideanLin_apply,
    toEuclideanLin_eigenvectorBasis_self hH, map_smul,
    toEuclideanLin_spectralDeflation_eigenvectorBasis, smul_smul, deflatedEigenvalue_def]
  by_cases hi : i ∈ S <;> simp [hi, div_eq_mul_inv]

private lemma inner_eq_sum_eigenvectorBasis_sq {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (d : ι → ℝ)
    (hd : ∀ i : ι, A.toEuclideanLin (b i) = d i • b i) (x : EuclideanSpace ℝ ι) :
    ⟪x, A.toEuclideanLin x⟫_ℝ = ∑ i : ι, d i * (b.repr x i) ^ 2 := by
  have hrepr : ∀ i : ι, b.repr (A.toEuclideanLin x) i = d i * b.repr x i := fun i ↦ by
    rw [b.repr_apply_apply, inner_toEuclideanLin_symm hA, hd i, real_inner_smul_left,
      b.repr_apply_apply]
  rw [← b.repr.inner_map_map x (A.toEuclideanLin x), PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [RCLike.inner_apply, conj_trivial, hrepr i]; ring

private lemma trace_eq_sum_of_eigenvectors {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (d : ι → ℝ)
    (hd : ∀ i : ι, A.toEuclideanLin (b i) = d i • b i) : A.trace = ∑ i : ι, d i := by
  have hdiag : ∀ k : ι, A k k =
      ⟪EuclideanSpace.single k (1 : ℝ), A.toEuclideanLin (EuclideanSpace.single k 1)⟫_ℝ :=
    fun k ↦ by simp [EuclideanSpace.single, PiLp.inner_apply, Matrix.toLpLin_apply]
  have hcoord : ∀ (i k : ι), b.repr (EuclideanSpace.single k 1) i = (b i).ofLp k := fun i k ↦ by
    rw [b.repr_apply_apply]; simp [EuclideanSpace.single, PiLp.inner_apply]
  have hsum_sq : ∀ i : ι, ∑ k : ι, (b.repr (EuclideanSpace.single k 1) i) ^ 2 = 1 := fun i ↦ by
    simp_rw [hcoord i]
    have hn : ‖b i‖ ^ 2 = 1 := by rw [b.norm_eq_one i, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hn
    exact (Finset.sum_congr rfl fun k _ ↦ by rw [Real.norm_eq_abs, sq_abs]).symm.trans hn
  rw [Matrix.trace]
  simp_rw [Matrix.diag_apply, hdiag, inner_eq_sum_eigenvectorBasis_sq hA b d hd]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.mul_sum, hsum_sq i, mul_one]

/-- Exact preconditioned noise-trace formula
`((spectralDeflation hH S τ)⁻¹ * H).trace = ∑ i : ι, deflatedEigenvalue hH S τ i` when
`∀ i ∈ S, 0 < τ i`. -/
theorem trace_inv_spectralDeflation_mul {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (S : Finset ι)
    {τ : ι → ℝ} (hτ : ∀ i ∈ S, 0 < τ i) :
    ((spectralDeflation hH S τ)⁻¹ * H).trace = ∑ i : ι, deflatedEigenvalue hH S τ i := by
  rw [← precond_spectralDeflation_eq_inv_mul hH S hτ]
  exact trace_eq_sum_of_eigenvectors
    (Matrix.isHermitian_iff_isSymm.mp (isHermitian_precond_spectralDeflation hH S τ))
    hH.eigenvectorBasis (deflatedEigenvalue hH S τ)
    (toEuclideanLin_precond_spectralDeflation_eigenvectorBasis hH S hτ)

/-- Partitioned preconditioned noise-trace identity separating deflated indices `S` from their
complement `Sᶜ`. -/
theorem trace_inv_spectralDeflation_mul_eq_add_compl {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    (S : Finset ι) {τ : ι → ℝ} (hτ : ∀ i ∈ S, 0 < τ i) :
    ((spectralDeflation hH S τ)⁻¹ * H).trace =
      (∑ i ∈ S, hH.eigenvalues i / τ i) + ∑ i ∈ Sᶜ, hH.eigenvalues i := by
  rw [trace_inv_spectralDeflation_mul hH S hτ, ← Finset.sum_add_sum_compl S]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i hi ↦ deflatedEigenvalue_of_mem hH τ hi)
    (Finset.sum_congr rfl fun i hi ↦ deflatedEigenvalue_of_notMem hH τ (Finset.mem_compl.mp hi))

section NonemptyDeflation

variable [Nonempty ι]

/-- Closed-form largest eigenvalue of `Pᵀ * H * P` under `spectralDeflation hH S τ` (`0 < τ` on
`S`) as the finite supremum of `deflatedEigenvalue hH S τ`. -/
theorem maxEigenvalue_precond_spectralDeflation {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    (S : Finset ι) {τ : ι → ℝ} (hτ : ∀ i ∈ S, 0 < τ i) :
    (isHermitian_precond_spectralDeflation hH S τ).maxEigenvalue =
      Finset.univ.sup' Finset.univ_nonempty (deflatedEigenvalue hH S τ) := by
  set A := (spectralDeflation hH S (fun i ↦ 1 / Real.sqrt (τ i)))ᵀ * H *
    spectralDeflation hH S (fun i ↦ 1 / Real.sqrt (τ i))
  set hA := isHermitian_precond_spectralDeflation hH S τ
  set d := deflatedEigenvalue hH S τ
  set u := hH.eigenvectorBasis
  have hd : ∀ i : ι, A.toEuclideanLin (u i) = d i • u i :=
    toEuclideanLin_precond_spectralDeflation_eigenvectorBasis hH S hτ
  refine le_antisymm ?_ (Finset.sup'_le Finset.univ_nonempty d fun i _ ↦ ?_)
  · obtain ⟨k, hk⟩ := hA.isGreatest_range_eigenvalues_maxEigenvalue.1
    set v := hA.eigenvectorBasis k
    have hv_norm : ‖v‖ = 1 := hA.eigenvectorBasis.norm_eq_one k
    have hv_quad : ⟪v, A.toEuclideanLin v⟫_ℝ = hA.maxEigenvalue := by
      rw [toEuclideanLin_eigenvectorBasis_self hA k, inner_smul_right, real_inner_self_eq_norm_sq,
        hv_norm, one_pow, mul_one, hk]
    have hquad_le : ⟪v, A.toEuclideanLin v⟫_ℝ ≤
        Finset.univ.sup' Finset.univ_nonempty d * ‖v‖ ^ 2 := by
      rw [inner_eq_sum_eigenvectorBasis_sq (Matrix.isHermitian_iff_isSymm.mp hA) u d hd v,
        norm_sq_eq_sum_repr_sq u v, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (Finset.le_sup' d (Finset.mem_univ i)) (sq_nonneg _)
    rwa [hv_quad, hv_norm, one_pow, mul_one] at hquad_le
  · have hupp := hA.re_inner_le_maxEigenvalue_mul_norm_sq (u i)
    rw [RCLike.re_to_real] at hupp
    change ⟪u i, A.toEuclideanLin (u i)⟫_ℝ ≤ hA.maxEigenvalue * ‖u i‖ ^ 2 at hupp
    rwa [hd i, inner_smul_right, real_inner_self_eq_norm_sq, u.norm_eq_one i, one_pow, mul_one,
      mul_one] at hupp

/-- Closed-form smallest eigenvalue of `Pᵀ * H * P` under `spectralDeflation hH S τ` (`0 < τ` on
`S`) as the finite infimum of `deflatedEigenvalue hH S τ`. -/
theorem minEigenvalue_precond_spectralDeflation {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    (S : Finset ι) {τ : ι → ℝ} (hτ : ∀ i ∈ S, 0 < τ i) :
    (isHermitian_precond_spectralDeflation hH S τ).minEigenvalue =
      Finset.univ.inf' Finset.univ_nonempty (deflatedEigenvalue hH S τ) := by
  set A := (spectralDeflation hH S (fun i ↦ 1 / Real.sqrt (τ i)))ᵀ * H *
    spectralDeflation hH S (fun i ↦ 1 / Real.sqrt (τ i))
  set hA := isHermitian_precond_spectralDeflation hH S τ
  set d := deflatedEigenvalue hH S τ
  set u := hH.eigenvectorBasis
  have hd : ∀ i : ι, A.toEuclideanLin (u i) = d i • u i :=
    toEuclideanLin_precond_spectralDeflation_eigenvectorBasis hH S hτ
  refine le_antisymm (Finset.le_inf' Finset.univ_nonempty d fun i _ ↦ ?_) ?_
  · have hlow := hA.minEigenvalue_mul_norm_sq_le_re_inner (u i)
    rw [RCLike.re_to_real] at hlow
    change hA.minEigenvalue * ‖u i‖ ^ 2 ≤ ⟪u i, A.toEuclideanLin (u i)⟫_ℝ at hlow
    rwa [hd i, inner_smul_right, real_inner_self_eq_norm_sq, u.norm_eq_one i, one_pow, mul_one,
      mul_one] at hlow
  · obtain ⟨k, hk⟩ := hA.isLeast_range_eigenvalues_minEigenvalue.1
    set v := hA.eigenvectorBasis k
    have hv_norm : ‖v‖ = 1 := hA.eigenvectorBasis.norm_eq_one k
    have hv_quad : ⟪v, A.toEuclideanLin v⟫_ℝ = hA.minEigenvalue := by
      rw [toEuclideanLin_eigenvectorBasis_self hA k, inner_smul_right, real_inner_self_eq_norm_sq,
        hv_norm, one_pow, mul_one, hk]
    have hquad_ge : Finset.univ.inf' Finset.univ_nonempty d * ‖v‖ ^ 2 ≤
        ⟪v, A.toEuclideanLin v⟫_ℝ := by
      rw [inner_eq_sum_eigenvectorBasis_sq (Matrix.isHermitian_iff_isSymm.mp hA) u d hd v,
        norm_sq_eq_sum_repr_sq u v, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (Finset.inf'_le d (Finset.mem_univ i)) (sq_nonneg _)
    rwa [hv_quad, hv_norm, one_pow, mul_one] at hquad_ge

end NonemptyDeflation

/-! ### 2. Closed-Form Spectral Deflation Regimes -/

private lemma deflatedEigenvalue_unit_of_mem {H : Matrix ι ι ℝ} (hH_pd : H.PosDef)
    {S : Finset ι} {i : ι} (hi : i ∈ S) :
    deflatedEigenvalue hH_pd.isHermitian S hH_pd.isHermitian.eigenvalues i = 1 := by
  rw [deflatedEigenvalue_of_mem _ _ hi, div_self (hH_pd.eigenvalues_pos i).ne']

/-- Trace of a real Hermitian matrix `H` equals the sum of its canonical eigenvalues
`∑ i, hH.eigenvalues i`. -/
theorem trace_eq_sum_eigenvalues_real {H : Matrix ι ι ℝ} (hH : H.IsHermitian) :
    H.trace = ∑ i : ι, hH.eigenvalues i :=
  trace_eq_sum_of_eigenvectors (Matrix.isHermitian_iff_isSymm.mp hH) hH.eigenvectorBasis
    hH.eigenvalues (toEuclideanLin_eigenvectorBasis_self hH)

/-- **Regime 1 (top-eigenvalue unit deflation, noise trace)**: deflating a nonempty subset `S` of
eigenvalues strictly above `1` to `1` (`τ = hH.eigenvalues`) strictly reduces
`tr(M⁻¹ * H) < tr(H)`. -/
theorem trace_inv_top_unit_deflation_lt {H : Matrix ι ι ℝ} (hH_pd : H.PosDef) {S : Finset ι}
    (hS : S.Nonempty) (hgt : ∀ i ∈ S, 1 < hH_pd.isHermitian.eigenvalues i) :
    ((spectralDeflation hH_pd.isHermitian S hH_pd.isHermitian.eigenvalues)⁻¹ * H).trace <
      H.trace := by
  rw [trace_inv_spectralDeflation_mul hH_pd.isHermitian S (fun i _ ↦ hH_pd.eigenvalues_pos i),
    trace_eq_sum_eigenvalues_real hH_pd.isHermitian]
  obtain ⟨i₀, hi₀⟩ := hS
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · by_cases hi : i ∈ S
    · rw [deflatedEigenvalue_unit_of_mem hH_pd hi]; exact (hgt i hi).le
    · rw [deflatedEigenvalue_of_notMem _ _ hi]
  · rw [deflatedEigenvalue_unit_of_mem hH_pd hi₀]; exact hgt i₀ hi₀

/-- **Regime 2 (target-`v` deflation, noise trace)**: deflating `S` to a common positive target
value `v > 0` via `τ i = λ_i / v` gives the affine noise-trace formula
`tr(M⁻¹ * H) = |S| * v + ∑_{j ∈ Sᶜ} λ_j`. -/
theorem trace_inv_target_deflation_eq {H : Matrix ι ι ℝ} (hH_pd : H.PosDef) (S : Finset ι)
    {v : ℝ} (hv : 0 < v) :
    ((spectralDeflation hH_pd.isHermitian S
        (fun i ↦ hH_pd.isHermitian.eigenvalues i / v))⁻¹ * H).trace =
      (S.card : ℝ) * v + ∑ j ∈ Sᶜ, hH_pd.isHermitian.eigenvalues j := by
  rw [trace_inv_spectralDeflation_mul_eq_add_compl hH_pd.isHermitian S
    (fun i _ ↦ div_pos (hH_pd.eigenvalues_pos i) hv)]
  congr 1
  rw [Finset.sum_congr rfl fun i _ ↦ div_div_cancel₀ (hH_pd.eigenvalues_pos i).ne',
    Finset.sum_const, nsmul_eq_mul]

/-- **Regime 2 (target-`v` deflation, strict noise monotonicity)**: when `S` is nonempty, the
preconditioned noise trace `tr(M⁻¹ * H)` under `τ i = λ_i / v` is strictly increasing in
`v > 0`. -/
theorem trace_inv_target_deflation_lt_of_lt {H : Matrix ι ι ℝ} (hH_pd : H.PosDef) {S : Finset ι}
    (hS : S.Nonempty) {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hlt : v₁ < v₂) :
    ((spectralDeflation hH_pd.isHermitian S
        (fun i ↦ hH_pd.isHermitian.eigenvalues i / v₁))⁻¹ * H).trace <
      ((spectralDeflation hH_pd.isHermitian S
        (fun i ↦ hH_pd.isHermitian.eigenvalues i / v₂))⁻¹ * H).trace := by
  rw [trace_inv_target_deflation_eq hH_pd S hv₁,
    trace_inv_target_deflation_eq hH_pd S (hv₁.trans hlt)]
  linarith [mul_lt_mul_of_pos_left hlt (Nat.cast_pos.mpr hS.card_pos : (0 : ℝ) < S.card)]

/-- **Regime 3 (bottom-eigenvalue unit deflation, noise trace)**: deflating a nonempty subset `S`
of eigenvalues strictly below `1` up to `1` (`τ = hH.eigenvalues`) strictly enlarges the noise
trace `tr(H) < tr(M⁻¹ * H)`. -/
theorem trace_lt_inv_bottom_unit_deflation {H : Matrix ι ι ℝ} (hH_pd : H.PosDef) {S : Finset ι}
    (hS : S.Nonempty) (hlt : ∀ i ∈ S, hH_pd.isHermitian.eigenvalues i < 1) :
    H.trace <
      ((spectralDeflation hH_pd.isHermitian S hH_pd.isHermitian.eigenvalues)⁻¹ * H).trace := by
  rw [trace_inv_spectralDeflation_mul hH_pd.isHermitian S (fun i _ ↦ hH_pd.eigenvalues_pos i),
    trace_eq_sum_eigenvalues_real hH_pd.isHermitian]
  obtain ⟨i₀, hi₀⟩ := hS
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · by_cases hi : i ∈ S
    · rw [deflatedEigenvalue_unit_of_mem hH_pd hi]; exact (hlt i hi).le
    · rw [deflatedEigenvalue_of_notMem _ _ hi]
  · rw [deflatedEigenvalue_unit_of_mem hH_pd hi₀]; exact hlt i₀ hi₀

section NonemptyRegimes

variable [Nonempty ι]

/-- **Regime 1 (top-eigenvalue unit deflation, smoothness upper bound)**: deflating eigenvalues
above `1` to `1` never increases the largest eigenvalue `λ_max`. -/
theorem maxEigenvalue_top_unit_deflation_le {H : Matrix ι ι ℝ} (hH_pd : H.PosDef) {S : Finset ι}
    (hgt : ∀ i ∈ S, 1 < hH_pd.isHermitian.eigenvalues i) :
    (isHermitian_precond_spectralDeflation hH_pd.isHermitian S
        hH_pd.isHermitian.eigenvalues).maxEigenvalue ≤
      hH_pd.isHermitian.maxEigenvalue := by
  rw [maxEigenvalue_precond_spectralDeflation hH_pd.isHermitian S
    (fun i _ ↦ hH_pd.eigenvalues_pos i)]
  refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
  by_cases hi : i ∈ S
  · rw [deflatedEigenvalue_unit_of_mem hH_pd hi]
    exact (hgt i hi).le.trans (hH_pd.isHermitian.eigenvalues_le_maxEigenvalue i)
  · rw [deflatedEigenvalue_of_notMem _ _ hi]
    exact hH_pd.isHermitian.eigenvalues_le_maxEigenvalue i

/-- **Regime 1 (top-eigenvalue unit deflation, strict smoothness reduction)**: when `S` contains
all indices attaining `λ_max(H)` and every `i ∈ S` satisfies `1 < λ_i`, unit deflation strictly
reduces `λ_max`. -/
theorem maxEigenvalue_top_unit_deflation_lt {H : Matrix ι ι ℝ} (hH_pd : H.PosDef) {S : Finset ι}
    (hgt : ∀ i ∈ S, 1 < hH_pd.isHermitian.eigenvalues i)
    (htop : {i : ι | hH_pd.isHermitian.eigenvalues i = hH_pd.isHermitian.maxEigenvalue} ⊆
      (S : Set ι)) :
    (isHermitian_precond_spectralDeflation hH_pd.isHermitian S
        hH_pd.isHermitian.eigenvalues).maxEigenvalue <
      hH_pd.isHermitian.maxEigenvalue := by
  set hH := hH_pd.isHermitian
  obtain ⟨i_max, hi_max⟩ := hH.isGreatest_range_eigenvalues_maxEigenvalue.1
  have hmax_gt_one : 1 < hH.maxEigenvalue := hi_max ▸ hgt i_max (htop hi_max)
  rw [maxEigenvalue_precond_spectralDeflation hH S (fun i _ ↦ hH_pd.eigenvalues_pos i),
    Finset.sup'_lt_iff]
  intro i _
  by_cases hi : i ∈ S
  · rwa [deflatedEigenvalue_unit_of_mem hH_pd hi]
  · rw [deflatedEigenvalue_of_notMem _ _ hi]
    exact lt_of_le_of_ne (hH.eigenvalues_le_maxEigenvalue i) fun heq ↦ hi (htop heq)

/-- **Regime 1 (top-eigenvalue unit deflation, `λ_min` invariance)**: if every `i ∈ S` satisfies
`1 < λ_i` and at least one undeflated eigenvalue lies in `(0, 1]`, then `λ_min` is unchanged by
unit deflation on `S`. -/
theorem minEigenvalue_top_unit_deflation_eq {H : Matrix ι ι ℝ} (hH_pd : H.PosDef) {S : Finset ι}
    (hgt : ∀ i ∈ S, 1 < hH_pd.isHermitian.eigenvalues i)
    (hle : ∃ j ∉ S, hH_pd.isHermitian.eigenvalues j ≤ 1) :
    (isHermitian_precond_spectralDeflation hH_pd.isHermitian S
        hH_pd.isHermitian.eigenvalues).minEigenvalue =
      hH_pd.isHermitian.minEigenvalue := by
  set hH := hH_pd.isHermitian
  obtain ⟨j₀, _, hj₀_le⟩ := hle
  have hmin_le_one : hH.minEigenvalue ≤ 1 := (hH.minEigenvalue_le_eigenvalues j₀).trans hj₀_le
  rw [minEigenvalue_precond_spectralDeflation hH S (fun i _ ↦ hH_pd.eigenvalues_pos i)]
  refine le_antisymm ?_ (Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_)
  · obtain ⟨i_min, hi_min⟩ := hH.isLeast_range_eigenvalues_minEigenvalue.1
    have hi_notMem : i_min ∉ S := fun hiS ↦ by linarith [hgt i_min hiS, hi_min, hmin_le_one]
    exact (Finset.inf'_le _ (Finset.mem_univ i_min)).trans_eq
      ((deflatedEigenvalue_of_notMem hH _ hi_notMem).trans hi_min)
  · by_cases hi : i ∈ S
    · rwa [deflatedEigenvalue_unit_of_mem hH_pd hi]
    · rw [deflatedEigenvalue_of_notMem _ _ hi]; exact hH.minEigenvalue_le_eigenvalues i

/-- **Regime 2 (target-`v` deflation, `λ_max` invariance)**: when `Sᶜ` is nonempty and
`0 < v ≤ sup_{j ∈ Sᶜ} λ_j`, deflating `S` to `v` via `τ i = λ_i / v` yields
`λ_max = sup_{j ∈ Sᶜ} λ_j`, independent of `v`. -/
theorem maxEigenvalue_target_deflation_eq {H : Matrix ι ι ℝ} (hH_pd : H.PosDef) {S : Finset ι}
    (hSc : Sᶜ.Nonempty) {v : ℝ} (hv : 0 < v)
    (hv_le : v ≤ Sᶜ.sup' hSc hH_pd.isHermitian.eigenvalues) :
    (isHermitian_precond_spectralDeflation hH_pd.isHermitian S
        (fun i ↦ hH_pd.isHermitian.eigenvalues i / v)).maxEigenvalue =
      Sᶜ.sup' hSc hH_pd.isHermitian.eigenvalues := by
  set hH := hH_pd.isHermitian
  rw [maxEigenvalue_precond_spectralDeflation hH S
    (fun i _ ↦ div_pos (hH_pd.eigenvalues_pos i) hv)]
  refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_)
    (Finset.sup'_le hSc _ fun j hj ↦ ?_)
  · by_cases hi : i ∈ S
    · rwa [deflatedEigenvalue_of_mem hH _ hi, div_div_cancel₀ (hH_pd.eigenvalues_pos i).ne']
    · rw [deflatedEigenvalue_of_notMem hH _ hi]
      exact Finset.le_sup' hH.eigenvalues (Finset.mem_compl.mpr hi)
  · exact (deflatedEigenvalue_of_notMem hH _ (Finset.mem_compl.mp hj)).symm.trans_le
      (Finset.le_sup' _ (Finset.mem_univ j))

/-- **Regime 2 (target-`v` deflation, `λ_min` invariance)**: when `Sᶜ` is nonempty and
`0 < v` satisfies `inf_{j ∈ Sᶜ} λ_j ≤ v`, deflating `S` to `v` via `τ i = λ_i / v` yields
`λ_min = inf_{j ∈ Sᶜ} λ_j`, independent of `v`. -/
theorem minEigenvalue_target_deflation_eq {H : Matrix ι ι ℝ} (hH_pd : H.PosDef) {S : Finset ι}
    (hSc : Sᶜ.Nonempty) {v : ℝ} (hv : 0 < v)
    (hv_ge : Sᶜ.inf' hSc hH_pd.isHermitian.eigenvalues ≤ v) :
    (isHermitian_precond_spectralDeflation hH_pd.isHermitian S
        (fun i ↦ hH_pd.isHermitian.eigenvalues i / v)).minEigenvalue =
      Sᶜ.inf' hSc hH_pd.isHermitian.eigenvalues := by
  set hH := hH_pd.isHermitian
  rw [minEigenvalue_precond_spectralDeflation hH S
    (fun i _ ↦ div_pos (hH_pd.eigenvalues_pos i) hv)]
  refine le_antisymm (Finset.le_inf' hSc _ fun j hj ↦ ?_)
    (Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_)
  · exact (Finset.inf'_le _ (Finset.mem_univ j)).trans_eq
      (deflatedEigenvalue_of_notMem hH _ (Finset.mem_compl.mp hj))
  · by_cases hi : i ∈ S
    · rwa [deflatedEigenvalue_of_mem hH _ hi, div_div_cancel₀ (hH_pd.eigenvalues_pos i).ne']
    · rw [deflatedEigenvalue_of_notMem hH _ hi]
      exact Finset.inf'_le hH.eigenvalues (Finset.mem_compl.mpr hi)

/-- **Regime 2 (target-`v` deflation, joint characterization)**: for `v > 0` bracketed between
`inf_{j ∈ Sᶜ} λ_j` and `sup_{j ∈ Sᶜ} λ_j`, target-`v` deflation simultaneously fixes both extremal
preconditioned eigenvalues at the undeflated extrema while setting
`tr(M⁻¹ * H) = |S| * v + ∑_{j ∈ Sᶜ} λ_j`. -/
theorem target_deflation_regime {H : Matrix ι ι ℝ} (hH_pd : H.PosDef) {S : Finset ι}
    (hSc : Sᶜ.Nonempty) {v : ℝ} (hv : 0 < v)
    (hv_ge : Sᶜ.inf' hSc hH_pd.isHermitian.eigenvalues ≤ v)
    (hv_le : v ≤ Sᶜ.sup' hSc hH_pd.isHermitian.eigenvalues) :
    (isHermitian_precond_spectralDeflation hH_pd.isHermitian S
        (fun i ↦ hH_pd.isHermitian.eigenvalues i / v)).maxEigenvalue =
        Sᶜ.sup' hSc hH_pd.isHermitian.eigenvalues ∧
      (isHermitian_precond_spectralDeflation hH_pd.isHermitian S
        (fun i ↦ hH_pd.isHermitian.eigenvalues i / v)).minEigenvalue =
        Sᶜ.inf' hSc hH_pd.isHermitian.eigenvalues ∧
      ((spectralDeflation hH_pd.isHermitian S
        (fun i ↦ hH_pd.isHermitian.eigenvalues i / v))⁻¹ * H).trace =
        (S.card : ℝ) * v + ∑ j ∈ Sᶜ, hH_pd.isHermitian.eigenvalues j :=
  ⟨maxEigenvalue_target_deflation_eq hH_pd hSc hv hv_le,
    minEigenvalue_target_deflation_eq hH_pd hSc hv hv_ge,
    trace_inv_target_deflation_eq hH_pd S hv⟩

/-- **Regime 3 (bottom-eigenvalue unit deflation, `λ_min` monotonicity)**: deflating eigenvalues
below `1` up to `1` never decreases `λ_min`. -/
theorem minEigenvalue_le_bottom_unit_deflation {H : Matrix ι ι ℝ} (hH_pd : H.PosDef)
    {S : Finset ι} (hlt : ∀ i ∈ S, hH_pd.isHermitian.eigenvalues i < 1) :
    hH_pd.isHermitian.minEigenvalue ≤
      (isHermitian_precond_spectralDeflation hH_pd.isHermitian S
        hH_pd.isHermitian.eigenvalues).minEigenvalue := by
  set hH := hH_pd.isHermitian
  rw [minEigenvalue_precond_spectralDeflation hH S (fun i _ ↦ hH_pd.eigenvalues_pos i)]
  refine Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_
  by_cases hi : i ∈ S
  · rw [deflatedEigenvalue_unit_of_mem hH_pd hi]
    exact (hH.minEigenvalue_le_eigenvalues i).trans (hlt i hi).le
  · rw [deflatedEigenvalue_of_notMem _ _ hi]; exact hH.minEigenvalue_le_eigenvalues i

/-- **Regime 3 (bottom-eigenvalue unit deflation, strict `λ_min` increase)**: when `S` contains all
indices attaining `λ_min(H)` and every `i ∈ S` satisfies `λ_i < 1`, unit deflation strictly
increases `λ_min`. -/
theorem minEigenvalue_lt_bottom_unit_deflation {H : Matrix ι ι ℝ} (hH_pd : H.PosDef)
    {S : Finset ι} (hlt : ∀ i ∈ S, hH_pd.isHermitian.eigenvalues i < 1)
    (hbot : {i : ι | hH_pd.isHermitian.eigenvalues i = hH_pd.isHermitian.minEigenvalue} ⊆
      (S : Set ι)) :
    hH_pd.isHermitian.minEigenvalue <
      (isHermitian_precond_spectralDeflation hH_pd.isHermitian S
        hH_pd.isHermitian.eigenvalues).minEigenvalue := by
  set hH := hH_pd.isHermitian
  obtain ⟨i_min, hi_min⟩ := hH.isLeast_range_eigenvalues_minEigenvalue.1
  have hmin_lt_one : hH.minEigenvalue < 1 := hi_min ▸ hlt i_min (hbot hi_min)
  rw [minEigenvalue_precond_spectralDeflation hH S (fun i _ ↦ hH_pd.eigenvalues_pos i),
    Finset.lt_inf'_iff]
  intro i _
  by_cases hi : i ∈ S
  · rwa [deflatedEigenvalue_unit_of_mem hH_pd hi]
  · rw [deflatedEigenvalue_of_notMem _ _ hi]
    exact lt_of_le_of_ne (hH.minEigenvalue_le_eigenvalues i) fun heq ↦ hi (hbot heq.symm)

end NonemptyRegimes

end SpectralDeflation

/-! ### 3. Non-Vacuity Witness on `Fin 3` -/

section Witness

private lemma mem_range_eigenvalues_of_diagonal {n : ℕ} {d : Fin n → ℝ}
    {H : Matrix (Fin n) (Fin n) ℝ} (hH_eq : H = Matrix.diagonal d) (hH : H.IsHermitian)
    (k : Fin n) : d k ∈ Set.range hH.eigenvalues := by
  by_contra hnot
  set e_k : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single k 1
  have he_ne : e_k ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v k) h0; simp [e_k] at h1
  have hHe : H.toEuclideanLin e_k = d k • e_k := WithLp.ofLp_injective 2 <| by
    ext j; simp [e_k, hH_eq, EuclideanSpace.single, Matrix.toLpLin_apply, mul_ite]
  set u := hH.eigenvectorBasis
  have hzero_coord : ∀ i : Fin n, u.repr e_k i = 0 := fun i ↦ by
    have hsym := inner_toEuclideanLin_symm (Matrix.isHermitian_iff_isSymm.mp hH) (u i) e_k
    rw [toEuclideanLin_eigenvectorBasis_self hH i, hHe, real_inner_smul_left,
      inner_smul_right] at hsym
    change d k * ⟪u i, e_k⟫_ℝ = hH.eigenvalues i * ⟪u i, e_k⟫_ℝ at hsym
    rw [← u.repr_apply_apply e_k i] at hsym
    exact (mul_eq_zero.mp
      (by linarith : (hH.eigenvalues i - d k) * u.repr e_k i = 0)).resolve_left
        (sub_ne_zero.mpr fun heq ↦ hnot ⟨i, heq⟩)
  exact he_ne (u.repr.injective (by ext i; simp [hzero_coord i]))

/-- Joint non-vacuity witness on `EuclideanSpace ℝ (Fin 3)` with positive-definite curvature
`H = diag(1 / 2, 2, 8)`: there exist nonempty top and bottom spectral subsets `S_top` and `S_bot`
simultaneously realizing all three deflation regimes (strictly reducing `λ_max` and `tr(M⁻¹ H)`
while preserving `λ_min = 1 / 2` under top unit deflation; fixing `(λ_min, λ_max) = (1 / 2, 2)`
while strictly increasing `tr(M⁻¹ H)` across target values `v₁ = 1 < 3 / 2 = v₂`; and strictly
increasing both `λ_min` and `tr(M⁻¹ H)` under bottom unit deflation). -/
theorem diagnostic_quadratic_deflation_witness_fin_three :
    let H : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1 / 2, 2, 8]
    ∃ (hH_pd : H.PosDef) (S_top S_bot : Finset (Fin 3)),
      S_top.Nonempty ∧ S_topᶜ.Nonempty ∧ S_bot.Nonempty ∧
      ((spectralDeflation hH_pd.isHermitian S_top hH_pd.isHermitian.eigenvalues)⁻¹ * H).trace <
        H.trace ∧
      (isHermitian_precond_spectralDeflation hH_pd.isHermitian S_top
        hH_pd.isHermitian.eigenvalues).maxEigenvalue < hH_pd.isHermitian.maxEigenvalue ∧
      (isHermitian_precond_spectralDeflation hH_pd.isHermitian S_top
        hH_pd.isHermitian.eigenvalues).minEigenvalue = hH_pd.isHermitian.minEigenvalue ∧
      (isHermitian_precond_spectralDeflation hH_pd.isHermitian S_top
        (fun i ↦ hH_pd.isHermitian.eigenvalues i / 1)).maxEigenvalue =
        (isHermitian_precond_spectralDeflation hH_pd.isHermitian S_top
          (fun i ↦ hH_pd.isHermitian.eigenvalues i / (3 / 2))).maxEigenvalue ∧
      (isHermitian_precond_spectralDeflation hH_pd.isHermitian S_top
        (fun i ↦ hH_pd.isHermitian.eigenvalues i / 1)).minEigenvalue =
        (isHermitian_precond_spectralDeflation hH_pd.isHermitian S_top
          (fun i ↦ hH_pd.isHermitian.eigenvalues i / (3 / 2))).minEigenvalue ∧
      ((spectralDeflation hH_pd.isHermitian S_top
          (fun i ↦ hH_pd.isHermitian.eigenvalues i / 1))⁻¹ * H).trace <
        ((spectralDeflation hH_pd.isHermitian S_top
          (fun i ↦ hH_pd.isHermitian.eigenvalues i / (3 / 2)))⁻¹ * H).trace ∧
      H.trace <
        ((spectralDeflation hH_pd.isHermitian S_bot hH_pd.isHermitian.eigenvalues)⁻¹ * H).trace ∧
      hH_pd.isHermitian.minEigenvalue <
        (isHermitian_precond_spectralDeflation hH_pd.isHermitian S_bot
          hH_pd.isHermitian.eigenvalues).minEigenvalue := by
  dsimp only; set d : Fin 3 → ℝ := ![1 / 2, 2, 8]
  set H : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal d
  have hH_pd : H.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num [d]
  set hH := hH_pd.isHermitian
  have himg_sub : ({1 / 2, 2, 8} : Finset ℝ) ⊆ Finset.univ.image hH.eigenvalues := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rw [Finset.mem_image]
    rcases hx with rfl | rfl | rfl
    · obtain ⟨i, hi⟩ := mem_range_eigenvalues_of_diagonal (d := d) rfl hH 0
      exact ⟨i, Finset.mem_univ i, hi⟩
    · obtain ⟨i, hi⟩ := mem_range_eigenvalues_of_diagonal (d := d) rfl hH 1
      exact ⟨i, Finset.mem_univ i, hi⟩
    · obtain ⟨i, hi⟩ := mem_range_eigenvalues_of_diagonal (d := d) rfl hH 2
      exact ⟨i, Finset.mem_univ i, hi⟩
  have hcard3 : ({1 / 2, 2, 8} : Finset ℝ).card = 3 := by norm_num
  have himg_eq : Finset.univ.image hH.eigenvalues = {1 / 2, 2, 8} :=
    (Finset.eq_of_subset_of_card_le himg_sub
      (Finset.card_image_le.trans_eq (by rw [Finset.card_fin, hcard3]))).symm
  have hinj : Function.Injective hH.eigenvalues := Set.injOn_univ.mp <| by
    rw [← Finset.coe_univ, ← Finset.card_image_iff, himg_eq, hcard3, Finset.card_fin]
  have hmem_vals : ∀ i : Fin 3,
      hH.eigenvalues i = 1 / 2 ∨ hH.eigenvalues i = 2 ∨ hH.eigenvalues i = 8 := fun i ↦ by
    have hm : hH.eigenvalues i ∈ ({1 / 2, 2, 8} : Finset ℝ) :=
      himg_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  obtain ⟨i_min, _, hi_min_eq⟩ :=
    Finset.mem_image.mp (by rw [himg_eq]; simp : (1 / 2 : ℝ) ∈ _)
  obtain ⟨i_mid, _, hi_mid_eq⟩ := Finset.mem_image.mp (by rw [himg_eq]; simp : (2 : ℝ) ∈ _)
  obtain ⟨i_max, _, hi_max_eq⟩ := Finset.mem_image.mp (by rw [himg_eq]; simp : (8 : ℝ) ∈ _)
  have hmax_eq : hH.maxEigenvalue = 8 := by
    refine le_antisymm ?_ (hi_max_eq ▸ hH.eigenvalues_le_maxEigenvalue i_max)
    obtain ⟨k, hk⟩ := hH.isGreatest_range_eigenvalues_maxEigenvalue.1
    rcases hmem_vals k with h1 | h2 | h3 <;> linarith
  have hmin_eq : hH.minEigenvalue = 1 / 2 := by
    refine le_antisymm (hi_min_eq ▸ hH.minEigenvalue_le_eigenvalues i_min) ?_
    obtain ⟨k, hk⟩ := hH.isLeast_range_eigenvalues_minEigenvalue.1
    rcases hmem_vals k with h1 | h2 | h3 <;> linarith
  set S_top : Finset (Fin 3) := {i_max}
  set S_bot : Finset (Fin 3) := {i_min}
  have hmin_ne_max : i_min ≠ i_max := fun h ↦ by linarith [congrArg hH.eigenvalues h]
  have hmid_ne_max : i_mid ≠ i_max := fun h ↦ by linarith [congrArg hH.eigenvalues h]
  have hmin_mem_Sc : i_min ∈ S_topᶜ := Finset.mem_compl.mpr (by simp [S_top, hmin_ne_max])
  have hmid_mem_Sc : i_mid ∈ S_topᶜ := Finset.mem_compl.mpr (by simp [S_top, hmid_ne_max])
  have hStop_Sc : S_topᶜ.Nonempty := ⟨i_min, hmin_mem_Sc⟩
  have hStop_gt : ∀ i ∈ S_top, 1 < hH.eigenvalues i := fun i hi ↦ by
    rw [Finset.mem_singleton.mp hi, hi_max_eq]; norm_num
  have hStop_top :
      {i : Fin 3 | hH.eigenvalues i = hH.maxEigenvalue} ⊆ (S_top : Set (Fin 3)) :=
    fun i hi ↦ Finset.mem_singleton.mpr (hinj (by rw [hi, hmax_eq, hi_max_eq]))
  have hStop_le : ∃ j ∉ S_top, hH.eigenvalues j ≤ 1 :=
    ⟨i_min, by simp [S_top, hmin_ne_max], by linarith⟩
  have hSc_inf : S_topᶜ.inf' hStop_Sc hH.eigenvalues ≤ 1 :=
    (Finset.inf'_le hH.eigenvalues hmin_mem_Sc).trans (by linarith)
  have hSc_sup : (3 / 2 : ℝ) ≤ S_topᶜ.sup' hStop_Sc hH.eigenvalues :=
    (by norm_num : (3 / 2 : ℝ) ≤ 2).trans (hi_mid_eq ▸ Finset.le_sup' hH.eigenvalues hmid_mem_Sc)
  have hSbot_lt : ∀ i ∈ S_bot, hH.eigenvalues i < 1 := fun i hi ↦ by
    rw [Finset.mem_singleton.mp hi, hi_min_eq]; norm_num
  have hSbot_bot :
      {i : Fin 3 | hH.eigenvalues i = hH.minEigenvalue} ⊆ (S_bot : Set (Fin 3)) :=
    fun i hi ↦ Finset.mem_singleton.mpr (hinj (by rw [hi, hmin_eq, hi_min_eq]))
  refine ⟨hH_pd, S_top, S_bot, Finset.singleton_nonempty i_max, hStop_Sc,
    Finset.singleton_nonempty i_min,
    trace_inv_top_unit_deflation_lt hH_pd (Finset.singleton_nonempty i_max) hStop_gt,
    maxEigenvalue_top_unit_deflation_lt hH_pd hStop_gt hStop_top,
    minEigenvalue_top_unit_deflation_eq hH_pd hStop_gt hStop_le, ?_, ?_,
    trace_inv_target_deflation_lt_of_lt hH_pd (Finset.singleton_nonempty i_max)
      (by norm_num) (by norm_num),
    trace_lt_inv_bottom_unit_deflation hH_pd (Finset.singleton_nonempty i_min) hSbot_lt,
    minEigenvalue_lt_bottom_unit_deflation hH_pd hSbot_lt hSbot_bot⟩
  · rw [maxEigenvalue_target_deflation_eq hH_pd hStop_Sc (by norm_num)
        ((by norm_num : (1 : ℝ) ≤ 3 / 2).trans hSc_sup),
      maxEigenvalue_target_deflation_eq hH_pd hStop_Sc (by norm_num) hSc_sup]
  · rw [minEigenvalue_target_deflation_eq hH_pd hStop_Sc (by norm_num) hSc_inf,
      minEigenvalue_target_deflation_eq hH_pd hStop_Sc (by norm_num)
        (hSc_inf.trans (by norm_num))]

end Witness

end Papers.arxiv_2511_19716
