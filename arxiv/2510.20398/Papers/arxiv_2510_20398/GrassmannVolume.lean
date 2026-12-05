module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Delporte, Giacomo La Scala, Naoki
   Sasakura, Reiko Toriumi, "Real eigenvalue/vector distributions of random real antisymmetric
   tensors", arXiv:2510.20398 (v1), https://arxiv.org/abs/2510.20398v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Geometry.Euclidean.Volume.OrthogonalGroup
public import TauCeti.MeasureTheory.Measure.Lebesgue.Matrix

import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Special Orthogonal Group Volume and Bruhat-Chart Oriented-Grassmannian Integrals

This module establishes the closed-form volume formula for $\mathrm{SO}(p)$, the positive
definiteness and Sylvester determinant identity for $I + X X^{\mathsf{T}}$ and
$I + X^{\mathsf{T}} X$, the block-matrix algebra and Fréchet calculus of the skew-off-diagonal
Bruhat-chart frame $B(X) = \begin{pmatrix} I_p & -X \\ X^{\mathsf{T}} & I_m \end{pmatrix}$, the
Euclidean Cauchy power integral on $\mathbb{R}^m$, the exact matrix Cauchy–Binet / Bruhat-chart
volume integral $\int_{\mathbb{R}^{p \times m}} \det(I_p + X X^{\mathsf{T}})^{-s}\,dX$, and the
resulting identity equating twice the $(p, N - p)$ Bruhat-chart volume to the
Stiefel-to-$\mathrm{SO}(p)$ ratio $\big(\prod_{i=1}^p S_{N-i}\big) / |\mathrm{SO}(p)|$.

## Main declarations

- `Papers.arxiv_2510_20398.specialOrthogonalGroupVolume_pos`,
  `Papers.arxiv_2510_20398.specialOrthogonalGroupVolume_eq_formula`: positivity and closed-form
  expression `vol(SO(p)) = 2 ^ (p - 1) * π ^ (p * (p + 1) / 4) / ∏ k ∈ Icc 1 p, Γ(k / 2)`.
- `Papers.arxiv_2510_20398.posDef_one_add_mul_transpose`,
  `Papers.arxiv_2510_20398.posDef_one_add_transpose_mul`,
  `Papers.arxiv_2510_20398.det_one_add_mul_transpose_eq`: positive-definiteness and Sylvester
  determinant identity for `1 + X * Xᵀ` and `1 + Xᵀ * X`.
- `Papers.arxiv_2510_20398.chartBlock`: the Bruhat-chart block matrix
  `Matrix.fromBlocks 1 (-X) Xᵀ 1`, together with block-Gram, determinant, invertibility, explicit
  inverse (`chartBlock_inv_eq`), and Fréchet derivative (`hasFDerivAt_chartBlock`) API.
- `Papers.arxiv_2510_20398.integrable_one_add_norm_sq_rpow`,
  `Papers.arxiv_2510_20398.integral_one_add_norm_sq_rpow`: integrability and exact Gamma-ratio
  evaluation of `∫ x : EuclideanSpace ℝ (Fin m), (1 + ‖x‖ ^ 2) ^ (-s)` for `m / 2 < s`.
- `Papers.arxiv_2510_20398.integrable_det_one_add_mul_transpose_rpow`,
  `Papers.arxiv_2510_20398.integral_det_one_add_mul_transpose_rpow`: integrability and exact
  product-of-Gamma value of `∫ X : Matrix (Fin p) (Fin m) ℝ, ((1 + X * Xᵀ).det) ^ (-(p + m) / 2)`.
- `Papers.arxiv_2510_20398.two_mul_grassmannChartVolume_eq`: exact identity
  `2 * ∫ X : Matrix (Fin p) (Fin (N - p)) ℝ, ((1 + X * Xᵀ).det) ^ (-N / 2) =`
  `(∏ i ∈ Icc 1 p, S_{N-i}) / |SO(p)|` for `1 ≤ p` and `p ≤ N`.

## Source correspondence

- `main.tex` (`arXiv:2510.20398v1`):
  - `\label{eq:convention-sop-volume}`: `specialOrthogonalGroupVolume_eq_formula`.
  - `\label{eq:hypersphere-area}`, and
    `\label{sec:nft}`: `chartBlock`,
    `integral_det_one_add_mul_transpose_rpow`, and `two_mul_grassmannChartVolume_eq`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_20398

open MeasureTheory Matrix
open scoped ENNReal ContDiff

/-! ### Volume of `SO(p)` -/

/-- The Haar volume `TauCeti.specialOrthogonalGroupVolume p` of `SO(p)` is strictly positive for
every `p : ℕ`. -/
theorem specialOrthogonalGroupVolume_pos (p : ℕ) :
    0 < TauCeti.specialOrthogonalGroupVolume p := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · rw [TauCeti.specialOrthogonalGroupVolume_eq_prod]; simp
  · linarith [TauCeti.orthogonalGroupVolume_eq_two_mul_specialOrthogonalGroupVolume hp,
      TauCeti.orthogonalGroupVolume_pos p]

/-- Closed-form expression for the volume of `SO(p)` (`1 ≤ p`):
`vol(SO(p)) = 2 ^ (p - 1) * π ^ (p * (p + 1) / 4) / ∏ k ∈ Icc 1 p, Γ(k / 2)`. -/
theorem specialOrthogonalGroupVolume_eq_formula {p : ℕ} (hp : 1 ≤ p) :
    TauCeti.specialOrthogonalGroupVolume p =
      2 ^ (p - 1) * Real.pi ^ ((p : ℝ) * ((p : ℝ) + 1) / 4) /
        ∏ k ∈ Finset.Icc 1 p, Real.Gamma ((k : ℝ) / 2) := by
  have hprod_pos : 0 < ∏ k ∈ Finset.Icc 1 p, Real.Gamma ((k : ℝ) / 2) :=
    Finset.prod_pos fun k hk ↦ Real.Gamma_pos_of_pos <| by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      linarith
  have hSO_ne := (specialOrthogonalGroupVolume_pos p).ne'
  have hpi_pos : 0 < Real.pi ^ ((p : ℝ) * ((p : ℝ) + 1) / 4) :=
    Real.rpow_pos_of_pos Real.pi_pos _
  have hpow : (2 : ℝ) ^ (p + 1) = 4 * 2 ^ (p - 1) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hp
    rw [Nat.add_sub_cancel, pow_succ, pow_succ]; ring
  have hmass := TauCeti.two_mul_pi_rpow_mul_prod_Gamma_eq_two_pow_div_orthogonalGroupVolume p
  rw [TauCeti.orthogonalGroupVolume_eq_two_mul_specialOrthogonalGroupVolume hp,
    Real.rpow_neg Real.pi_pos.le, hpow, eq_div_iff (mul_ne_zero two_ne_zero hSO_ne)] at hmass
  rw [eq_div_iff hprod_pos.ne']
  have hmul : (2 * (Real.pi ^ ((p : ℝ) * ((p : ℝ) + 1) / 4))⁻¹ *
      (∏ k ∈ Finset.Icc 1 p, Real.Gamma ((k : ℝ) / 2)) *
      (2 * TauCeti.specialOrthogonalGroupVolume p)) *
      Real.pi ^ ((p : ℝ) * ((p : ℝ) + 1) / 4) =
      (4 * 2 ^ (p - 1)) * Real.pi ^ ((p : ℝ) * ((p : ℝ) + 1) / 4) :=
    congrArg (· * Real.pi ^ ((p : ℝ) * ((p : ℝ) + 1) / 4)) hmass
  have hsimp : 2 * (Real.pi ^ ((p : ℝ) * ((p : ℝ) + 1) / 4))⁻¹ *
      (∏ k ∈ Finset.Icc 1 p, Real.Gamma ((k : ℝ) / 2)) *
      (2 * TauCeti.specialOrthogonalGroupVolume p) *
      Real.pi ^ ((p : ℝ) * ((p : ℝ) + 1) / 4) =
      4 * (TauCeti.specialOrthogonalGroupVolume p *
        ∏ k ∈ Finset.Icc 1 p, Real.Gamma ((k : ℝ) / 2)) := by
    field_simp [hpi_pos.ne']
    ring
  linarith [hmul, hsimp]

/-! ### Positive-Definiteness and Sylvester Identity for `1 + X * Xᵀ` -/

private lemma posDef_one_add_gram {k l : ℕ} (A : Matrix (Fin k) (Fin l) ℝ) :
    (1 + Aᵀ * A).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
  · exact Matrix.isHermitian_one.add (by simpa using Matrix.isHermitian_conjTranspose_mul_self A)
  · simp only [star_trivial, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add,
      ← Matrix.mulVec_mulVec]
    have hquad : v ⬝ᵥ (Aᵀ *ᵥ (A *ᵥ v)) = (A *ᵥ v) ⬝ᵥ (A *ᵥ v) := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    have hv_pos : 0 < v ⬝ᵥ v := Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (v j))
      ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
    have hAv_nn : 0 ≤ (A *ᵥ v) ⬝ᵥ (A *ᵥ v) :=
      Finset.sum_nonneg fun j _ ↦ mul_self_nonneg ((A *ᵥ v) j)
    linarith

/-- For any real `p × m` matrix `X`, `1 + Xᵀ * X` is positive definite. -/
theorem posDef_one_add_transpose_mul {p m : ℕ} (X : Matrix (Fin p) (Fin m) ℝ) :
    (1 + Xᵀ * X).PosDef :=
  posDef_one_add_gram X

/-- For any real `p × m` matrix `X`, `1 + X * Xᵀ` is positive definite. -/
theorem posDef_one_add_mul_transpose {p m : ℕ} (X : Matrix (Fin p) (Fin m) ℝ) :
    (1 + X * Xᵀ).PosDef := by
  simpa using posDef_one_add_gram Xᵀ

/-- For any real `p × m` matrix `X`, `(1 + X * Xᵀ).det` is strictly positive. -/
theorem det_one_add_mul_transpose_pos {p m : ℕ} (X : Matrix (Fin p) (Fin m) ℝ) :
    0 < (1 + X * Xᵀ).det :=
  (posDef_one_add_mul_transpose X).det_pos

/-- For any real `p × m` matrix `X`, `(1 + Xᵀ * X).det` is strictly positive. -/
theorem det_one_add_transpose_mul_pos {p m : ℕ} (X : Matrix (Fin p) (Fin m) ℝ) :
    0 < (1 + Xᵀ * X).det :=
  (posDef_one_add_transpose_mul X).det_pos

/-- Sylvester's determinant identity for `X : Matrix (Fin p) (Fin m) ℝ`:
`(1 + X * Xᵀ).det = (1 + Xᵀ * X).det`. -/
theorem det_one_add_mul_transpose_eq {p m : ℕ} (X : Matrix (Fin p) (Fin m) ℝ) :
    (1 + X * Xᵀ).det = (1 + Xᵀ * X).det :=
  Matrix.det_one_add_mul_comm X Xᵀ

/-! ### Bruhat-Chart Frame Matrix `chartBlock X` -/

/-- The skew-off-diagonal `(p + m) × (p + m)` Bruhat-chart block matrix
`B(X) = [[I_p, -X], [Xᵀ, I_m]]` associated with `X : Matrix (Fin p) (Fin m) ℝ`. -/
def chartBlock {p m : ℕ} (X : Matrix (Fin p) (Fin m) ℝ) :
    Matrix (Fin p ⊕ Fin m) (Fin p ⊕ Fin m) ℝ :=
  Matrix.fromBlocks 1 (-X) Xᵀ 1

theorem chartBlock_def {p m : ℕ} (X : Matrix (Fin p) (Fin m) ℝ) :
    chartBlock X = Matrix.fromBlocks 1 (-X) Xᵀ 1 := by rfl

@[simp]
theorem chartBlock_apply_inl_inl {p m : ℕ} (X : Matrix (Fin p) (Fin m) ℝ) (i j : Fin p) :
    chartBlock X (Sum.inl i) (Sum.inl j) = (1 : Matrix (Fin p) (Fin p) ℝ) i j := by rfl

@[simp]
theorem chartBlock_apply_inl_inr {p m : ℕ} (X : Matrix (Fin p) (Fin m) ℝ) (i : Fin p)
    (a : Fin m) : chartBlock X (Sum.inl i) (Sum.inr a) = -X i a := by rfl

@[simp]
theorem chartBlock_apply_inr_inl {p m : ℕ} (X : Matrix (Fin p) (Fin m) ℝ) (a : Fin m)
    (i : Fin p) : chartBlock X (Sum.inr a) (Sum.inl i) = X i a := by rfl

@[simp]
theorem chartBlock_apply_inr_inr {p m : ℕ} (X : Matrix (Fin p) (Fin m) ℝ) (a b : Fin m) :
    chartBlock X (Sum.inr a) (Sum.inr b) = (1 : Matrix (Fin m) (Fin m) ℝ) a b := by rfl

/-- At the origin `X = 0`, `chartBlock 0` is the identity matrix. -/
@[simp]
theorem chartBlock_zero {p m : ℕ} : chartBlock (0 : Matrix (Fin p) (Fin m) ℝ) = 1 := by
  simp [chartBlock]

/-- Transposing `chartBlock X` negates the chart parameter `X`. -/
theorem chartBlock_transpose {p m : ℕ} (X : Matrix (Fin p) (Fin m) ℝ) :
    (chartBlock X)ᵀ = chartBlock (-X) := by
  simp [chartBlock, Matrix.fromBlocks_transpose]

/-- Block-diagonal Gram matrix of the columns of `chartBlock X`:
`(chartBlock X)ᵀ * chartBlock X = fromBlocks (1 + X * Xᵀ) 0 0 (1 + Xᵀ * X)`. -/
theorem chartBlock_transpose_mul_self {p m : ℕ} (X : Matrix (Fin p) (Fin m) ℝ) :
    (chartBlock X)ᵀ * chartBlock X =
      Matrix.fromBlocks (1 + X * Xᵀ) 0 0 (1 + Xᵀ * X) := by
  simp [chartBlock, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, add_comm]

/-- Block-diagonal Gram matrix of the rows of `chartBlock X`:
`chartBlock X * (chartBlock X)ᵀ = fromBlocks (1 + X * Xᵀ) 0 0 (1 + Xᵀ * X)`. -/
theorem chartBlock_mul_transpose_self {p m : ℕ} (X : Matrix (Fin p) (Fin m) ℝ) :
    chartBlock X * (chartBlock X)ᵀ =
      Matrix.fromBlocks (1 + X * Xᵀ) 0 0 (1 + Xᵀ * X) := by
  simp [chartBlock, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, add_comm]

/-- The determinant of `chartBlock X` equals `(1 + X * Xᵀ).det`. -/
theorem det_chartBlock {p m : ℕ} (X : Matrix (Fin p) (Fin m) ℝ) :
    (chartBlock X).det = (1 + X * Xᵀ).det := by
  simp [chartBlock, sub_neg_eq_add]

/-- For every `X`, `(chartBlock X).det` is a unit in `ℝ`. -/
theorem isUnit_det_chartBlock {p m : ℕ} (X : Matrix (Fin p) (Fin m) ℝ) :
    IsUnit (chartBlock X).det := by
  rw [det_chartBlock]
  exact isUnit_iff_ne_zero.mpr (det_one_add_mul_transpose_pos X).ne'

/-- For every `X`, `chartBlock X` is an invertible matrix. -/
theorem isUnit_chartBlock {p m : ℕ} (X : Matrix (Fin p) (Fin m) ℝ) :
    IsUnit (chartBlock X) :=
  (Matrix.isUnit_iff_isUnit_det (chartBlock X)).mpr (isUnit_det_chartBlock X)

/-- Explicit block formula for the inverse of `chartBlock X`. -/
theorem chartBlock_inv_eq {p m : ℕ} (X : Matrix (Fin p) (Fin m) ℝ) :
    (chartBlock X)⁻¹ =
      Matrix.fromBlocks (1 + X * Xᵀ)⁻¹ (X * (1 + Xᵀ * X)⁻¹)
        (-(Xᵀ * (1 + X * Xᵀ)⁻¹)) (1 + Xᵀ * X)⁻¹ := by
  have h₁ : IsUnit (1 + X * Xᵀ).det :=
    isUnit_iff_ne_zero.mpr (det_one_add_mul_transpose_pos X).ne'
  have h₂ : IsUnit (1 + Xᵀ * X).det :=
    isUnit_iff_ne_zero.mpr (det_one_add_transpose_mul_pos X).ne'
  let M : Matrix (Fin p ⊕ Fin m) (Fin p ⊕ Fin m) ℝ :=
    Matrix.fromBlocks (1 + X * Xᵀ)⁻¹ (X * (1 + Xᵀ * X)⁻¹)
      (-(Xᵀ * (1 + X * Xᵀ)⁻¹)) (1 + Xᵀ * X)⁻¹
  have hfac : M = (chartBlock X)ᵀ *
      Matrix.fromBlocks (1 + X * Xᵀ)⁻¹ 0 0 (1 + Xᵀ * X)⁻¹ := by
    simp [M, chartBlock, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
  refine Matrix.inv_eq_right_inv ?_
  change chartBlock X * M = 1
  rw [hfac, ← mul_assoc, chartBlock_mul_transpose_self, Matrix.fromBlocks_multiply]
  simp [Matrix.mul_nonsing_inv _ h₁, Matrix.mul_nonsing_inv _ h₂]

private def chartBlockLinear {p m : ℕ} :
    Matrix (Fin p) (Fin m) ℝ →ₗ[ℝ] Matrix (Fin p ⊕ Fin m) (Fin p ⊕ Fin m) ℝ where
  toFun H := Matrix.fromBlocks 0 (-H) Hᵀ 0
  map_add' H₁ H₂ := by ext (i | a) (j | b) <;> simp [add_comm]
  map_smul' c H := by ext (i | a) (j | b) <;> simp

section FrobeniusNorm

open scoped Matrix.Norms.Frobenius

/-- The constant Fréchet derivative `H ↦ fromBlocks 0 (-H) Hᵀ 0` of `chartBlock` with respect to
the Frobenius norm on matrices. -/
def chartBlockDeriv {p m : ℕ} :
    Matrix (Fin p) (Fin m) ℝ →L[ℝ] Matrix (Fin p ⊕ Fin m) (Fin p ⊕ Fin m) ℝ :=
  (chartBlockLinear (p := p) (m := m)).toContinuousLinearMap

@[simp]
theorem chartBlockDeriv_apply {p m : ℕ} (H : Matrix (Fin p) (Fin m) ℝ) :
    chartBlockDeriv H = Matrix.fromBlocks 0 (-H) Hᵀ 0 := by rfl

theorem chartBlockDeriv_def {p m : ℕ} (H : Matrix (Fin p) (Fin m) ℝ) :
    chartBlockDeriv H = Matrix.fromBlocks 0 (-H) Hᵀ 0 := by rfl

/-- Since `chartBlock` is affine in `X`, its Fréchet derivative at every `X` equals
`chartBlockDeriv`. -/
theorem hasFDerivAt_chartBlock {p m : ℕ} (X : Matrix (Fin p) (Fin m) ℝ) :
    HasFDerivAt chartBlock chartBlockDeriv X := by
  have hfun : (chartBlock (p := p) (m := m)) =
      fun Y ↦ (1 : Matrix (Fin p ⊕ Fin m) (Fin p ⊕ Fin m) ℝ) + chartBlockDeriv Y := by
    ext Y (i | a) (j | b) <;> simp [chartBlock, chartBlockDeriv, chartBlockLinear, Matrix.one_apply]
  rw [hfun]
  exact ((chartBlockDeriv (p := p) (m := m)).hasFDerivAt (x := X)).const_add
    (1 : Matrix (Fin p ⊕ Fin m) (Fin p ⊕ Fin m) ℝ)

/-- `chartBlock` is smooth (`C^r` for every `r`) with respect to the Frobenius norm. -/
theorem contDiff_chartBlock {p m : ℕ} {r : ℕ∞ω} :
    ContDiff ℝ r (chartBlock (p := p) (m := m)) := by
  have hfun : (chartBlock (p := p) (m := m)) =
      fun Y ↦ (1 : Matrix (Fin p ⊕ Fin m) (Fin p ⊕ Fin m) ℝ) + chartBlockDeriv Y := by
    ext Y (i | a) (j | b) <;> simp [chartBlock, chartBlockDeriv, chartBlockLinear, Matrix.one_apply]
  rw [hfun]
  exact contDiff_const.add (chartBlockDeriv (p := p) (m := m)).contDiff

end FrobeniusNorm

/-! ### Euclidean Cauchy Power Integral (`p = 1` Base Case) -/

private lemma lintegral_exp_neg_mul_norm_sq (m : ℕ) {t : ℝ} (ht : 0 < t) :
    ∫⁻ x : EuclideanSpace ℝ (Fin m), ENNReal.ofReal (Real.exp (-(t * ‖x‖ ^ 2))) =
      ENNReal.ofReal ((Real.pi / t) ^ ((m : ℝ) / 2)) := by
  rw [← (PiLp.volume_preserving_toLp (Fin m)).lintegral_comp (by fun_prop)]
  have hprod : ∀ y : Fin m → ℝ,
      ENNReal.ofReal (Real.exp (-(t * ‖WithLp.toLp 2 y‖ ^ 2))) =
        ENNReal.ofReal (∏ i : Fin m, Real.exp (-t * y i ^ 2)) := fun y ↦ by
    congr 1
    rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
    exact Finset.prod_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  have hint_prod : Integrable (fun y : Fin m → ℝ ↦ ∏ i : Fin m, Real.exp (-t * y i ^ 2)) := by
    rw [MeasureTheory.volume_pi]
    exact Integrable.fintype_prod (f := fun _ : Fin m ↦ fun u : ℝ ↦ Real.exp (-t * u ^ 2))
      fun _ ↦ integrable_exp_neg_mul_sq ht
  have hnn : 0 ≤ᵐ[volume] fun y : Fin m → ℝ ↦ ∏ i : Fin m, Real.exp (-t * y i ^ 2) :=
    Filter.Eventually.of_forall fun _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le
  simp_rw [hprod]
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_prod hnn,
    MeasureTheory.integral_fintype_prod_volume_eq_pow (fun u : ℝ ↦ Real.exp (-t * u ^ 2)),
    Fintype.card_fin, integral_gaussian t]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (div_pos Real.pi_pos ht).le]
  ring_nf

private lemma lintegral_one_add_norm_sq_rpow (m : ℕ) {s : ℝ} (hs : (m : ℝ) / 2 < s) :
    ∫⁻ x : EuclideanSpace ℝ (Fin m), ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ (-s)) =
      ENNReal.ofReal (Real.pi ^ ((m : ℝ) / 2) * Real.Gamma (s - (m : ℝ) / 2) / Real.Gamma s) := by
  have hs_pos : 0 < s := lt_of_le_of_lt (by positivity) hs
  have hsm_pos : 0 < s - (m : ℝ) / 2 := sub_pos.mpr hs
  have hGs_pos : 0 < Real.Gamma s := Real.Gamma_pos_of_pos hs_pos
  let μt : Measure ℝ := volume.restrict (Set.Ioi 0)
  let F : ℝ → EuclideanSpace ℝ (Fin m) → ℝ≥0∞ := fun t x ↦
    ENNReal.ofReal (t ^ (s - 1) * Real.exp (-((1 + ‖x‖ ^ 2) * t)))
  have hF_meas : Measurable (Function.uncurry F) := by unfold Function.uncurry F; fun_prop
  have h_left : ∀ x : EuclideanSpace ℝ (Fin m), ∫⁻ t, F t x ∂μt =
      ENNReal.ofReal (Real.Gamma s) * ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ (-s)) := fun x ↦ by
    have hr : 0 < 1 + ‖x‖ ^ 2 := by positivity
    have hnn : 0 ≤ᵐ[μt] fun t : ℝ ↦ t ^ (s - 1) * Real.exp (-((1 + ‖x‖ ^ 2) * t)) :=
      (ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦
        mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hs_pos hr) hnn,
      Real.integral_rpow_mul_exp_neg_mul_Ioi hs_pos hr, one_div, Real.inv_rpow hr.le,
      ← Real.rpow_neg hr.le, mul_comm, ENNReal.ofReal_mul hGs_pos.le]
  have h_right : ∫⁻ t, (∫⁻ x, F t x) ∂μt =
      ENNReal.ofReal (Real.pi ^ ((m : ℝ) / 2) * Real.Gamma (s - (m : ℝ) / 2)) := by
    have h_inner : ∀ t ∈ Set.Ioi (0 : ℝ), ∫⁻ x, F t x =
        ENNReal.ofReal (Real.pi ^ ((m : ℝ) / 2) *
          (Real.exp (-t) * t ^ (s - (m : ℝ) / 2 - 1))) := fun t (ht : 0 < t) ↦ by
      have h1 : 0 ≤ t ^ (s - 1) * Real.exp (-t) :=
        mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le
      have hsplit : ∀ x : EuclideanSpace ℝ (Fin m), F t x =
          ENNReal.ofReal (t ^ (s - 1) * Real.exp (-t)) *
            ENNReal.ofReal (Real.exp (-(t * ‖x‖ ^ 2))) := fun x ↦ by
        change ENNReal.ofReal (t ^ (s - 1) * Real.exp (-((1 + ‖x‖ ^ 2) * t))) = _
        have hexp : -((1 + ‖x‖ ^ 2) * t) = -t + -(t * ‖x‖ ^ 2) := by ring
        rw [← ENNReal.ofReal_mul h1, hexp, Real.exp_add, ← mul_assoc]
      simp_rw [hsplit]
      rw [lintegral_const_mul _ (by fun_prop), lintegral_exp_neg_mul_norm_sq m ht,
        ← ENNReal.ofReal_mul h1]
      congr 1
      rw [Real.div_rpow Real.pi_pos.le ht.le, div_eq_mul_inv, ← Real.rpow_neg ht.le]
      have hpow : t ^ (s - 1) * t ^ (-((m : ℝ) / 2)) = t ^ (s - (m : ℝ) / 2 - 1) := by
        rw [← Real.rpow_add ht]; congr 1; ring
      linear_combination Real.pi ^ ((m : ℝ) / 2) * Real.exp (-t) * hpow
    rw [setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ h_inner t ht]
    have hintG := (Real.GammaIntegral_convergent hsm_pos).const_mul (Real.pi ^ ((m : ℝ) / 2))
    have hnnG : 0 ≤ᵐ[μt] fun t : ℝ ↦
        Real.pi ^ ((m : ℝ) / 2) * (Real.exp (-t) * t ^ (s - (m : ℝ) / 2 - 1)) :=
      (ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦
        mul_nonneg (Real.rpow_nonneg Real.pi_pos.le _)
          (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht.le _))
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hintG hnnG,
      integral_const_mul, ← Real.Gamma_eq_integral hsm_pos]
  have hswap := lintegral_lintegral_swap (μ := μt)
    (ν := (volume : Measure (EuclideanSpace ℝ (Fin m)))) hF_meas.aemeasurable
  simp_rw [h_left] at hswap
  rw [lintegral_const_mul _ (by fun_prop), h_right] at hswap
  have hGs_ne0 : ENNReal.ofReal (Real.Gamma s) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hGs_pos
  refine (ENNReal.mul_right_inj hGs_ne0 ENNReal.ofReal_ne_top).mp ?_
  rw [← hswap, ← ENNReal.ofReal_mul hGs_pos.le, mul_div_cancel₀ _ hGs_pos.ne']

/-- For `m / 2 < s`, `(1 + ‖x‖ ^ 2) ^ (-s)` is Lebesgue integrable on `EuclideanSpace ℝ (Fin m)`. -/
theorem integrable_one_add_norm_sq_rpow (m : ℕ) {s : ℝ} (hs : (m : ℝ) / 2 < s) :
    Integrable (fun x : EuclideanSpace ℝ (Fin m) ↦ (1 + ‖x‖ ^ 2) ^ (-s)) := by
  refine ⟨(by fun_prop : Measurable _).aestronglyMeasurable, ?_⟩
  have heq : (fun x : EuclideanSpace ℝ (Fin m) ↦ ‖(1 + ‖x‖ ^ 2) ^ (-s)‖ₑ) =
      fun x ↦ ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ (-s)) :=
    funext fun _ ↦ Real.eNorm_eq_ofReal (Real.rpow_nonneg (by positivity) _)
  rw [HasFiniteIntegral, heq, lintegral_one_add_norm_sq_rpow m hs]
  exact ENNReal.ofReal_lt_top

/-- Exact Euclidean Cauchy / Student-`t` integral on `ℝ^m`: for `m / 2 < s`,
`∫ x : EuclideanSpace ℝ (Fin m), (1 + ‖x‖ ^ 2) ^ (-s) = π ^ (m / 2) * Γ(s - m / 2) / Γ(s)`. -/
theorem integral_one_add_norm_sq_rpow (m : ℕ) {s : ℝ} (hs : (m : ℝ) / 2 < s) :
    ∫ x : EuclideanSpace ℝ (Fin m), (1 + ‖x‖ ^ 2) ^ (-s) =
      Real.pi ^ ((m : ℝ) / 2) * Real.Gamma (s - (m : ℝ) / 2) / Real.Gamma s := by
  have hnn : 0 ≤ᵐ[volume] fun x : EuclideanSpace ℝ (Fin m) ↦ (1 + ‖x‖ ^ 2) ^ (-s) :=
    Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (by positivity) _
  rw [integral_eq_lintegral_of_nonneg_ae hnn (by fun_prop : Measurable _).aestronglyMeasurable,
    lintegral_one_add_norm_sq_rpow m hs, ENNReal.toReal_ofReal]
  exact div_nonneg
    (mul_nonneg (Real.rpow_nonneg Real.pi_pos.le _) (Real.Gamma_pos_of_pos (sub_pos.mpr hs)).le)
    (Real.Gamma_pos_of_pos (lt_of_le_of_lt (by positivity) hs)).le

/-! ### Oriented-Grassmannian Bruhat-Chart Matrix Volume Integral -/

private lemma lintegral_one_add_posDef_quad_rpow {m : ℕ} {P : Matrix (Fin m) (Fin m) ℝ}
    (hP : P.PosDef) (s : ℝ) :
    ∫⁻ x : Fin m → ℝ, ENNReal.ofReal ((1 + x ⬝ᵥ (P *ᵥ x)) ^ (-s)) =
      ENNReal.ofReal (P.det ^ (-(1 / 2 : ℝ))) *
        ∫⁻ y : EuclideanSpace ℝ (Fin m), ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ (-s)) := by
  have hH : P.IsHermitian := hP.isHermitian
  let d : Fin m → ℝ := fun i ↦ (Real.sqrt (hH.eigenvalues i))⁻¹
  let U : Matrix (Fin m) (Fin m) ℝ := (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)
  let M : Matrix (Fin m) (Fin m) ℝ := U * Matrix.diagonal d
  have hd_pos : ∀ i : Fin m, 0 < d i := fun i ↦
    inv_pos.mpr (Real.sqrt_pos.mpr (hP.eigenvalues_pos i))
  have hU_orth : Uᵀ * U = 1 := by
    have hmem := hH.eigenvectorUnitary.2
    rw [Matrix.mem_unitaryGroup_iff'] at hmem
    simpa [U, star_eq_conjTranspose] using hmem
  have hU_det_abs : |U.det| = 1 := by
    have hsq : U.det * U.det = 1 := by
      calc
        U.det * U.det = Uᵀ.det * U.det := by rw [Matrix.det_transpose]
        _ = (Uᵀ * U).det := (Matrix.det_mul Uᵀ U).symm
        _ = 1 := by rw [hU_orth, Matrix.det_one]
    rcases sq_eq_one_iff.mp (by linear_combination hsq) with h | h <;> simp [h]
  have hdiag_P : Uᵀ * P * U = Matrix.diagonal hH.eigenvalues := by
    simpa [Unitary.conjStarAlgAut_star_apply, U, star_eq_conjTranspose, Function.comp_def,
      Matrix.mul_assoc] using hH.conjStarAlgAut_star_eigenvectorUnitary
  have hquad : ∀ y : Fin m → ℝ, (M *ᵥ y) ⬝ᵥ (P *ᵥ (M *ᵥ y)) = ‖WithLp.toLp 2 y‖ ^ 2 := fun y ↦ by
    have hmid : Mᵀ * P * M = 1 := by
      have hM_tr : Mᵀ * P * M = (Matrix.diagonal d)ᵀ * (Uᵀ * P * U) * Matrix.diagonal d := by
        simp [M, Matrix.mul_assoc]
      rw [hM_tr, hdiag_P, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, d]
        have hpos := (hP.eigenvalues_pos i).le
        have hne := (Real.sqrt_pos.mpr (hP.eigenvalues_pos i)).ne'
        calc
          (Real.sqrt (hH.eigenvalues i))⁻¹ * hH.eigenvalues i * (Real.sqrt (hH.eigenvalues i))⁻¹
            = ((Real.sqrt (hH.eigenvalues i))⁻¹ * Real.sqrt (hH.eigenvalues i)) *
                ((Real.sqrt (hH.eigenvalues i))⁻¹ * Real.sqrt (hH.eigenvalues i)) := by
              nth_rw 2 [← Real.mul_self_sqrt hpos]; ring
          _ = 1 := by simp [hne]
      · simp [hij]
    have hMy : M *ᵥ y = y ᵥ* Mᵀ := (Matrix.vecMul_transpose M y).symm
    calc
      (M *ᵥ y) ⬝ᵥ (P *ᵥ (M *ᵥ y))
        = (y ᵥ* Mᵀ) ⬝ᵥ (P *ᵥ (M *ᵥ y)) := by rw [hMy]
      _ = y ⬝ᵥ (Mᵀ *ᵥ (P *ᵥ (M *ᵥ y))) := (Matrix.dotProduct_mulVec y Mᵀ _).symm
      _ = y ⬝ᵥ ((Mᵀ * P * M) *ᵥ y) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = y ⬝ᵥ y := by rw [hmid, Matrix.one_mulVec]
      _ = ‖WithLp.toLp 2 y‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
  have hP_det : P.det = ∏ i : Fin m, hH.eigenvalues i := by simpa using hH.det_eq_prod_eigenvalues
  have hM_det_abs : |M.det| = P.det ^ (-(1 / 2 : ℝ)) := by
    rw [Matrix.det_mul, abs_mul, hU_det_abs, one_mul, Matrix.det_diagonal,
      abs_of_pos (Finset.prod_pos fun i _ ↦ hd_pos i)]
    simp only [d, Finset.prod_inv_distrib]
    rw [← Real.sqrt_prod _ fun i _ ↦ (hP.eigenvalues_pos i).le, ← hP_det,
      Real.sqrt_eq_rpow, ← Real.rpow_neg hP.det_pos.le]
  have hM_det_ne : M.det ≠ 0 := fun h0 ↦ by
    have : |(0 : ℝ)| = P.det ^ (-(1 / 2 : ℝ)) := h0 ▸ hM_det_abs
    exact (Real.rpow_pos_of_pos hP.det_pos _).ne' (by simpa using this.symm)
  let g : (Fin m → ℝ) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal ((1 + x ⬝ᵥ (P *ᵥ x)) ^ (-s))
  have hg_meas : Measurable g := by unfold g; fun_prop
  have hlin : ∫⁻ x, g x ∂(Measure.map (Matrix.toLin' M) volume) =
      ENNReal.ofReal (P.det ^ (1 / 2 : ℝ)) * ∫⁻ x, g x := by
    rw [Real.map_matrix_volume_pi_eq_smul_volume_pi hM_det_ne, lintegral_smul_measure,
      smul_eq_mul, abs_inv, hM_det_abs, ← Real.rpow_neg hP.det_pos.le, neg_neg]
  have hlin2 : ∫⁻ x, g x ∂(Measure.map (Matrix.toLin' M) volume) =
      ∫⁻ y : EuclideanSpace ℝ (Fin m), ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ (-s)) := by
    rw [lintegral_map hg_meas (LinearMap.continuous_on_pi _).measurable,
      ← (PiLp.volume_preserving_toLp (Fin m)).lintegral_comp (by fun_prop)]
    exact lintegral_congr fun y ↦ by simp only [g, Matrix.toLin'_apply, hquad]
  rw [hlin2] at hlin
  have hpos_half : 0 < P.det ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hP.det_pos _
  have hne0 : ENNReal.ofReal (P.det ^ (1 / 2 : ℝ)) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hpos_half
  have hprod1 :
      ENNReal.ofReal (P.det ^ (1 / 2 : ℝ)) * ENNReal.ofReal (P.det ^ (-(1 / 2 : ℝ))) = 1 := by
    rw [← ENNReal.ofReal_mul hpos_half.le, ← Real.rpow_add hP.det_pos, add_neg_cancel,
      Real.rpow_zero, ENNReal.ofReal_one]
  rw [← ENNReal.mul_right_inj hne0 ENNReal.ofReal_ne_top, ← hlin, ← mul_assoc, hprod1, one_mul]

private def matrixRowConsEquiv (p m : ℕ) :
    ((Fin m → ℝ) × Matrix (Fin p) (Fin m) ℝ) ≃ᵐ Matrix (Fin (p + 1)) (Fin m) ℝ :=
  ((MeasurableEquiv.refl (Fin m → ℝ)).prodCongr
      (Matrix.ofMeasurableEquiv (Fin p) (Fin m) ℝ).symm).trans <|
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (p + 1) ↦ Fin m → ℝ) 0).symm.trans
      (Matrix.ofMeasurableEquiv (Fin (p + 1)) (Fin m) ℝ)

private lemma matrixRowConsEquiv_apply {p m : ℕ} (x : Fin m → ℝ) (Y : Matrix (Fin p) (Fin m) ℝ) :
    matrixRowConsEquiv p m (x, Y) = Matrix.of (Fin.cons x fun i ↦ Y i) := by
  change (Matrix.ofMeasurableEquiv (Fin (p + 1)) (Fin m) ℝ)
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (p + 1) ↦ Fin m → ℝ) 0).symm
      (x, fun i ↦ Y i)) = _
  rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons, Matrix.ofMeasurableEquiv_apply]

private lemma volume_preserving_matrixRowConsEquiv (p m : ℕ) :
    MeasurePreserving (matrixRowConsEquiv p m) volume volume :=
  (Matrix.volume_preserving_ofMeasurableEquiv (Fin (p + 1)) (Fin m) ℝ).comp <|
    ((MeasureTheory.volume_preserving_piFinSuccAbove
      (fun _ : Fin (p + 1) ↦ Fin m → ℝ) 0).symm _).comp <|
      (MeasurePreserving.id volume).prod
        ((Matrix.volume_preserving_ofMeasurableEquiv (Fin p) (Fin m) ℝ).symm _)

private lemma det_one_add_rowCons_mul_transpose {p m : ℕ} (x : Fin m → ℝ)
    (Y : Matrix (Fin p) (Fin m) ℝ) :
    (1 + Matrix.of (Fin.cons x fun i ↦ Y i) * (Matrix.of (Fin.cons x fun i ↦ Y i))ᵀ).det =
      (1 + Y * Yᵀ).det * (1 + x ⬝ᵥ ((1 + Yᵀ * Y)⁻¹ *ᵥ x)) := by
  let X : Matrix (Fin (p + 1)) (Fin m) ℝ := Matrix.of (Fin.cons x fun i ↦ Y i)
  let A : Matrix (Fin m) (Fin m) ℝ := 1 + Yᵀ * Y
  have hdecomp : 1 + Xᵀ * X = A + Matrix.replicateCol Unit x * Matrix.replicateRow Unit x := by
    ext a b
    simp only [A, X, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.replicateCol_apply, Matrix.replicateRow_apply, Fintype.sum_unique, Matrix.of_apply]
    rw [Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]; ring
  have hA : IsUnit A.det := isUnit_iff_ne_zero.mpr (det_one_add_transpose_mul_pos Y).ne'
  rw [det_one_add_mul_transpose_eq X, hdecomp,
    Matrix.det_add_replicateCol_mul_replicateRow hA x x,
    ← det_one_add_mul_transpose_eq Y]
  congr 1
  rw [Matrix.det_unique]
  simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, Matrix.replicateRow_apply,
    Matrix.replicateCol_apply]
  congr 1
  exact (Matrix.dotProduct_mulVec x A⁻¹ x).symm

private lemma lintegral_det_one_add_mul_transpose_rpow_of_lt (p m : ℕ) :
    ∀ {s : ℝ}, (∀ k < p, ((m + k : ℕ) : ℝ) / 2 < s) →
      ∫⁻ X : Matrix (Fin p) (Fin m) ℝ, ENNReal.ofReal (((1 + X * Xᵀ).det) ^ (-s)) =
        ENNReal.ofReal (∏ k ∈ Finset.range p,
          Real.pi ^ ((m : ℝ) / 2) * Real.Gamma (s - ((m + k : ℕ) : ℝ) / 2) /
            Real.Gamma (s - (k : ℝ) / 2)) := by
  induction p with
  | zero =>
    intro s _
    have huniv : (volume : Measure (Matrix (Fin 0) (Fin m) ℝ)) Set.univ = 1 := by
      rw [← (Matrix.volume_preserving_ofMeasurableEquiv (Fin 0) (Fin m) ℝ).map_eq,
        Measure.map_apply (Matrix.ofMeasurableEquiv (Fin 0) (Fin m) ℝ).measurable
          MeasurableSet.univ,
        Set.preimage_univ, MeasureTheory.volume_pi, Measure.pi_univ]
      simp
    simp [huniv]
  | succ p ih =>
    intro s hs
    have hs0 : (m : ℝ) / 2 < s := by simpa using hs 0 (Nat.zero_lt_succ p)
    have hs' : ∀ k < p, ((m + k : ℕ) : ℝ) / 2 < s - 1 / 2 := fun k hk ↦ by
      have hk1 := hs (k + 1) (Nat.succ_lt_succ hk); push_cast at hk1 ⊢; linarith
    have hmeas : Measurable fun X : Matrix (Fin (p + 1)) (Fin m) ℝ ↦
        ENNReal.ofReal (((1 + X * Xᵀ).det) ^ (-s)) := by fun_prop
    rw [← (volume_preserving_matrixRowConsEquiv p m).lintegral_comp hmeas]
    have hmeas_prod : Measurable fun z : (Fin m → ℝ) × Matrix (Fin p) (Fin m) ℝ ↦
        ENNReal.ofReal
          (((1 + matrixRowConsEquiv p m z * (matrixRowConsEquiv p m z)ᵀ).det) ^ (-s)) :=
      hmeas.comp (matrixRowConsEquiv p m).measurable
    change (∫⁻ z : (Fin m → ℝ) × Matrix (Fin p) (Fin m) ℝ,
        ENNReal.ofReal (((1 + matrixRowConsEquiv p m z *
          (matrixRowConsEquiv p m z)ᵀ).det) ^ (-s)) ∂(volume.prod volume)) = _
    rw [lintegral_prod_symm _ hmeas_prod.aemeasurable]
    have hinner : ∀ Y : Matrix (Fin p) (Fin m) ℝ,
        (∫⁻ x : Fin m → ℝ, ENNReal.ofReal
            (((1 + matrixRowConsEquiv p m (x, Y) *
              (matrixRowConsEquiv p m (x, Y))ᵀ).det) ^ (-s))) =
          ENNReal.ofReal (Real.pi ^ ((m : ℝ) / 2) * Real.Gamma (s - (m : ℝ) / 2) / Real.Gamma s) *
            ENNReal.ofReal (((1 + Y * Yᵀ).det) ^ (-(s - 1 / 2))) := fun Y ↦ by
      have hP : (1 + Yᵀ * Y)⁻¹.PosDef := (posDef_one_add_transpose_mul Y).inv
      have hYpos : 0 < (1 + Y * Yᵀ).det := det_one_add_mul_transpose_pos Y
      have hfactor : ∀ x : Fin m → ℝ,
          ENNReal.ofReal (((1 + matrixRowConsEquiv p m (x, Y) *
              (matrixRowConsEquiv p m (x, Y))ᵀ).det) ^ (-s)) =
            ENNReal.ofReal (((1 + Y * Yᵀ).det) ^ (-s)) *
              ENNReal.ofReal ((1 + x ⬝ᵥ ((1 + Yᵀ * Y)⁻¹ *ᵥ x)) ^ (-s)) := fun x ↦ by
        rw [matrixRowConsEquiv_apply, det_one_add_rowCons_mul_transpose]
        have hq : 0 ≤ x ⬝ᵥ ((1 + Yᵀ * Y)⁻¹ *ᵥ x) := by
          simpa using hP.posSemidef.dotProduct_mulVec_nonneg x
        rw [Real.mul_rpow hYpos.le (by linarith), ENNReal.ofReal_mul (Real.rpow_nonneg hYpos.le _)]
      simp_rw [hfactor]
      rw [lintegral_const_mul _ (by fun_prop), lintegral_one_add_posDef_quad_rpow hP s,
        lintegral_one_add_norm_sq_rpow m hs0]
      have hdetP : (1 + Yᵀ * Y)⁻¹.det ^ (-(1 / 2 : ℝ)) = (1 + Y * Yᵀ).det ^ (1 / 2 : ℝ) := by
        rw [Matrix.det_nonsing_inv, ← det_one_add_mul_transpose_eq Y,
          Ring.inverse_eq_inv', Real.inv_rpow hYpos.le, ← Real.rpow_neg hYpos.le, neg_neg]
      have hcombine : ENNReal.ofReal (((1 + Y * Yᵀ).det) ^ (-s)) *
          ENNReal.ofReal ((1 + Y * Yᵀ).det ^ (1 / 2 : ℝ)) =
          ENNReal.ofReal (((1 + Y * Yᵀ).det) ^ (-(s - 1 / 2))) := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hYpos.le _), ← Real.rpow_add hYpos]
        congr 2; ring
      rw [hdetP, ← mul_assoc, hcombine, mul_comm]
    simp_rw [hinner]
    rw [lintegral_const_mul _ (by fun_prop), ih hs']
    have hc_nonneg : 0 ≤ Real.pi ^ ((m : ℝ) / 2) * Real.Gamma (s - (m : ℝ) / 2) / Real.Gamma s :=
      div_nonneg (mul_nonneg (Real.rpow_nonneg Real.pi_pos.le _)
        (Real.Gamma_pos_of_pos (sub_pos.mpr hs0)).le)
        (Real.Gamma_pos_of_pos (lt_of_le_of_lt (by positivity) hs0)).le
    rw [← ENNReal.ofReal_mul hc_nonneg, Finset.prod_range_succ']
    congr 1
    simp only [Nat.add_zero, Nat.cast_zero, zero_div, sub_zero]
    rw [mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have he1 : s - 1 / 2 - ((m + k : ℕ) : ℝ) / 2 = s - ((m + (k + 1) : ℕ) : ℝ) / 2 := by
      push_cast; ring
    have he2 : s - 1 / 2 - (k : ℝ) / 2 = s - ((k + 1 : ℕ) : ℝ) / 2 := by push_cast; ring
    rw [he1, he2]

/-- For any `p m : ℕ` and `s : ℝ` satisfying `(m + k) / 2 < s` for all `k < p`,
`X ↦ ((1 + X * Xᵀ).det) ^ (-s)` is Lebesgue integrable on `Matrix (Fin p) (Fin m) ℝ`. -/
theorem integrable_det_one_add_mul_transpose_rpow_of_lt (p m : ℕ) {s : ℝ}
    (hs : ∀ k < p, ((m + k : ℕ) : ℝ) / 2 < s) :
    Integrable (fun X : Matrix (Fin p) (Fin m) ℝ ↦ ((1 + X * Xᵀ).det) ^ (-s)) := by
  refine ⟨(by fun_prop : Measurable _).aestronglyMeasurable, ?_⟩
  have heq : (fun X : Matrix (Fin p) (Fin m) ℝ ↦ ‖((1 + X * Xᵀ).det) ^ (-s)‖ₑ) =
      fun X ↦ ENNReal.ofReal (((1 + X * Xᵀ).det) ^ (-s)) :=
    funext fun X ↦ Real.eNorm_eq_ofReal (Real.rpow_nonneg (det_one_add_mul_transpose_pos X).le _)
  rw [HasFiniteIntegral, heq, lintegral_det_one_add_mul_transpose_rpow_of_lt p m hs]
  exact ENNReal.ofReal_lt_top

/-- General matrix Cauchy–Binet / Bruhat-chart power integral: for `(m + k) / 2 < s` (`k < p`),
`∫ X : Matrix (Fin p) (Fin m) ℝ, ((1 + X * Xᵀ).det) ^ (-s)` evaluates to the product of
one-dimensional Gamma ratios across `k ∈ range p`. -/
theorem integral_det_one_add_mul_transpose_rpow_of_lt (p m : ℕ) {s : ℝ}
    (hs : ∀ k < p, ((m + k : ℕ) : ℝ) / 2 < s) :
    ∫ X : Matrix (Fin p) (Fin m) ℝ, ((1 + X * Xᵀ).det) ^ (-s) =
      ∏ k ∈ Finset.range p,
        Real.pi ^ ((m : ℝ) / 2) * Real.Gamma (s - ((m + k : ℕ) : ℝ) / 2) /
          Real.Gamma (s - (k : ℝ) / 2) := by
  have hnn : 0 ≤ᵐ[volume] fun X : Matrix (Fin p) (Fin m) ℝ ↦ ((1 + X * Xᵀ).det) ^ (-s) :=
    Filter.Eventually.of_forall fun X ↦
      Real.rpow_nonneg (det_one_add_mul_transpose_pos X).le _
  rw [integral_eq_lintegral_of_nonneg_ae hnn (by fun_prop : Measurable _).aestronglyMeasurable,
    lintegral_det_one_add_mul_transpose_rpow_of_lt p m hs, ENNReal.toReal_ofReal]
  refine Finset.prod_nonneg fun k hk ↦ ?_
  have hmk := hs k (Finset.mem_range.mp hk)
  have hle : (k : ℝ) ≤ ((m + k : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left k m
  exact div_nonneg
    (mul_nonneg (Real.rpow_nonneg Real.pi_pos.le _) (Real.Gamma_pos_of_pos (sub_pos.mpr hmk)).le)
    (Real.Gamma_pos_of_pos (by linarith)).le

/-- The oriented-Grassmannian Bruhat-chart Jacobian density `((1 + X * Xᵀ).det) ^ (-(p + m) / 2)`
is Lebesgue integrable on `Matrix (Fin p) (Fin m) ℝ` for all `p m : ℕ`. -/
theorem integrable_det_one_add_mul_transpose_rpow (p m : ℕ) :
    Integrable (fun X : Matrix (Fin p) (Fin m) ℝ ↦
      ((1 + X * Xᵀ).det) ^ (-(((p + m : ℕ) : ℝ) / 2))) :=
  integrable_det_one_add_mul_transpose_rpow_of_lt p m fun k hk ↦ by
    have : ((m + k : ℕ) : ℝ) < ((p + m : ℕ) : ℝ) := by exact_mod_cast (by omega : m + k < p + m)
    linarith

/-- Exact oriented-Grassmannian Bruhat-chart volume integral:
`∫ X : Matrix (Fin p) (Fin m) ℝ, ((1 + X * Xᵀ).det) ^ (-(p + m) / 2)` equals
`∏ k ∈ range p, π ^ (m / 2) * Γ((p - k) / 2) / Γ((p + m - k) / 2)`. -/
theorem integral_det_one_add_mul_transpose_rpow (p m : ℕ) :
    ∫ X : Matrix (Fin p) (Fin m) ℝ, ((1 + X * Xᵀ).det) ^ (-(((p + m : ℕ) : ℝ) / 2)) =
      ∏ k ∈ Finset.range p,
        Real.pi ^ ((m : ℝ) / 2) * Real.Gamma (((p - k : ℕ) : ℝ) / 2) /
          Real.Gamma (((p + m - k : ℕ) : ℝ) / 2) := by
  have hs : ∀ k < p, ((m + k : ℕ) : ℝ) / 2 < ((p + m : ℕ) : ℝ) / 2 := fun k hk ↦ by
    have : ((m + k : ℕ) : ℝ) < ((p + m : ℕ) : ℝ) := by exact_mod_cast (by omega : m + k < p + m)
    linarith
  rw [integral_det_one_add_mul_transpose_rpow_of_lt p m hs]
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ p := (Finset.mem_range.mp hk).le
  have hk_le' : k ≤ p + m := by omega
  have he1 : ((p + m : ℕ) : ℝ) / 2 - ((m + k : ℕ) : ℝ) / 2 = ((p - k : ℕ) : ℝ) / 2 := by
    rw [Nat.cast_sub hk_le]; push_cast; ring
  have he2 : ((p + m : ℕ) : ℝ) / 2 - (k : ℝ) / 2 = ((p + m - k : ℕ) : ℝ) / 2 := by
    rw [Nat.cast_sub hk_le']; push_cast; ring
  rw [he1, he2]

/-! ### Exact Stiefel Sphere-Product / `SO(p)` Volume Ratio -/

/-- Twice the `(p, N - p)` Bruhat-chart volume integral equals the ratio of the Stiefel sphere
volume product `∏ i ∈ Icc 1 p, vol(S^{N - i})` to `vol(SO(p))` for `1 ≤ p` and `p ≤ N`. -/
theorem two_mul_grassmannChartVolume_eq {N p : ℕ} (hp : 1 ≤ p) (hpN : p ≤ N) :
    2 * ∫ X : Matrix (Fin p) (Fin (N - p)) ℝ,
        ((1 + X * Xᵀ).det) ^ (-((N : ℝ) / 2)) =
      (∏ i ∈ Finset.Icc 1 p, TauCeti.roundSphereVolume (N - i)) /
        TauCeti.specialOrthogonalGroupVolume p := by
  have hpN_add : p + (N - p) = N := Nat.add_sub_of_le hpN
  rw [eq_div_iff (specialOrthogonalGroupVolume_pos p).ne']
  have hint := integral_det_one_add_mul_transpose_rpow p (N - p)
  rw [hpN_add] at hint
  rw [hint]
  have hO : 2 * TauCeti.specialOrthogonalGroupVolume p = TauCeti.orthogonalGroupVolume p :=
    (TauCeti.orthogonalGroupVolume_eq_two_mul_specialOrthogonalGroupVolume hp).symm
  have hO_range : TauCeti.orthogonalGroupVolume p =
      ∏ k ∈ Finset.range p,
        2 * Real.pi ^ (((p - k : ℕ) : ℝ) / 2) / Real.Gamma (((p - k : ℕ) : ℝ) / 2) := by
    rw [TauCeti.orthogonalGroupVolume_eq_prod]
    change (∏ j ∈ Finset.Ico 1 (p + 1), _) = _
    rw [Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel, ← Finset.prod_range_reflect]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have : 1 + (p - 1 - k) = p - k := by have := Finset.mem_range.mp hk; omega
    rw [this]
  have hsphere_range : (∏ i ∈ Finset.Icc 1 p, TauCeti.roundSphereVolume (N - i)) =
      ∏ k ∈ Finset.range p,
        2 * Real.pi ^ (((N - k : ℕ) : ℝ) / 2) / Real.Gamma (((N - k : ℕ) : ℝ) / 2) := by
    change (∏ i ∈ Finset.Ico 1 (p + 1), _) = _
    rw [Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma]
    have hlt := Finset.mem_range.mp hk
    have hcast : ((N - (1 + k) : ℕ) : ℝ) + 1 = ((N - k : ℕ) : ℝ) := by
      exact_mod_cast (by omega : N - (1 + k) + 1 = N - k)
    rw [hcast]
  calc
    (2 * ∏ k ∈ Finset.range p,
        Real.pi ^ (((N - p : ℕ) : ℝ) / 2) * Real.Gamma (((p - k : ℕ) : ℝ) / 2) /
          Real.Gamma (((N - k : ℕ) : ℝ) / 2)) * TauCeti.specialOrthogonalGroupVolume p
      = TauCeti.orthogonalGroupVolume p * ∏ k ∈ Finset.range p,
          Real.pi ^ (((N - p : ℕ) : ℝ) / 2) * Real.Gamma (((p - k : ℕ) : ℝ) / 2) /
            Real.Gamma (((N - k : ℕ) : ℝ) / 2) := by rw [← hO]; ring
    _ = ∏ k ∈ Finset.range p,
          (2 * Real.pi ^ (((p - k : ℕ) : ℝ) / 2) / Real.Gamma (((p - k : ℕ) : ℝ) / 2)) *
            (Real.pi ^ (((N - p : ℕ) : ℝ) / 2) * Real.Gamma (((p - k : ℕ) : ℝ) / 2) /
              Real.Gamma (((N - k : ℕ) : ℝ) / 2)) := by
        rw [hO_range, ← Finset.prod_mul_distrib]
    _ = ∏ k ∈ Finset.range p,
          2 * Real.pi ^ (((N - k : ℕ) : ℝ) / 2) / Real.Gamma (((N - k : ℕ) : ℝ) / 2) := by
        refine Finset.prod_congr rfl fun k hk ↦ ?_
        have hk_lt : k < p := Finset.mem_range.mp hk
        have hpk1 : (1 : ℝ) ≤ ((p - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ p - k)
        have hGne := (Real.Gamma_pos_of_pos (by linarith : 0 < ((p - k : ℕ) : ℝ) / 2)).ne'
        have hpi_mul : Real.pi ^ (((p - k : ℕ) : ℝ) / 2) *
            Real.pi ^ (((N - p : ℕ) : ℝ) / 2) = Real.pi ^ (((N - k : ℕ) : ℝ) / 2) := by
          rw [← Real.rpow_add Real.pi_pos]; congr 1
          have hcast : ((p - k : ℕ) : ℝ) + ((N - p : ℕ) : ℝ) = ((N - k : ℕ) : ℝ) := by
            exact_mod_cast (by omega : (p - k) + (N - p) = N - k)
          linarith
        have hcancel :
            (2 * Real.pi ^ (((p - k : ℕ) : ℝ) / 2) / Real.Gamma (((p - k : ℕ) : ℝ) / 2)) *
              (Real.pi ^ (((N - p : ℕ) : ℝ) / 2) * Real.Gamma (((p - k : ℕ) : ℝ) / 2) /
                Real.Gamma (((N - k : ℕ) : ℝ) / 2)) =
            2 * (Real.pi ^ (((p - k : ℕ) : ℝ) / 2) * Real.pi ^ (((N - p : ℕ) : ℝ) / 2)) /
              Real.Gamma (((N - k : ℕ) : ℝ) / 2) := by field_simp [hGne]
        rw [hcancel, hpi_mul]
    _ = ∏ i ∈ Finset.Icc 1 p, TauCeti.roundSphereVolume (N - i) := hsphere_range.symm

end Papers.arxiv_2510_20398
