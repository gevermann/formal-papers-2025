module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beatriz Dias, Robert Koenig, "On the
   sampling complexity of coherent superpositions", arXiv:2501.17071,
   https://arxiv.org/abs/2501.17071. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17071.Defs
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Pure Bosonic Gaussian States in `L²(ℝ^N)`

This module formalizes `N`-mode bosonic pure Gaussian states in `L²(ℝ^N)` (`main.tex:166-179,
362-372`), proving unconditionally under standard Lean axioms that:

1. Every pure Gaussian covariance matrix `Γ > 0` with `Γ J Γ = J` admits the block form
   `Γ = [[A⁻¹, -A⁻¹ B], [-B A⁻¹, A + B A⁻¹ B]]` with `A = Γ₁₁⁻¹ > 0` and symmetric `B = -A Γ₁₂`.
2. Multidimensional complex Gaussian integrals on `ℝ^N` evaluate explicitly via simultaneous
   congruence diagonalization.
3. Every canonically phased pure Gaussian state `|ψ_{Γ, d}⟩ ∈ L²(ℝ^N)` (`⟨vac, ψ_{Γ, d}⟩ > 0`) has
   unit `L²`-norm, and its squared coherent-state overlap `(2π)^{-N} |⟨m, ψ_{Γ, d}⟩|^2` equals
   `TauCeti.Probability.multivariateGaussianPDFReal d ((Γ.mat + 1) / 2) m`.

## Main definitions

* `Papers.arxiv_2501_17071.BosonicSpace`: the `N`-mode bosonic Hilbert space `L²(ℝ^N, ℂ)`.
* `Papers.arxiv_2501_17071.PhaseSpace`: `2N`-dimensional phase space `ℝ^{2N}` in `(q, p)` blocks.
* `Papers.arxiv_2501_17071.PureGaussianCovariance`: `2N × 2N` real covariance matrix `Γ > 0`
  satisfying the symplectic purity condition `Γ J Γ = J`.
* `Papers.arxiv_2501_17071.gaussianPureState`: canonically phased pure Gaussian state
  `|ψ_{Γ, d}⟩ ∈ L²(ℝ^N)` with `‖ψ_{Γ, d}‖ = 1` and `⟨vac, ψ_{Γ, d}⟩ > 0`.

## Main results

* `Papers.arxiv_2501_17071.complex_gaussian_integral_props`: multidimensional complex Gaussian
  integral formula and non-vanishing on `ℝ^N`.
* `Papers.arxiv_2501_17071.norm_gaussianPureState`: `‖gaussianPureState Γ d‖ = 1`.
* `Papers.arxiv_2501_17071.inner_vacuum_gaussianPureState_pos`:
  `0 < (⟪vacuumState N, gaussianPureState Γ d⟫_ℂ).re ∧`
  `(⟪vacuumState N, gaussianPureState Γ d⟫_ℂ).im = 0`.
* `Papers.arxiv_2501_17071.overlap_coherent_unphasedGaussian`: exact squared coherent-state
  overlap equals `multivariateGaussianPDFReal d ((Γ.mat + 1) / 2) m`.
-/

public section

namespace Papers.arxiv_2501_17071

open MeasureTheory ProbabilityTheory Matrix
open scoped InnerProductSpace ENNReal FourierTransform MatrixOrder

private lemma continuous_sum {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] {ι : Type*} (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

section PhaseSpaceAndCovariance

/-- The `N`-mode bosonic Hilbert space `L²(ℝ^N, ℂ)`. -/
abbrev BosonicSpace (N : ℕ) : Type :=
  Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin N)))

/-- The `2N`-dimensional real phase space `ℝ^{2N}` in `(q, p)` block ordering (`Sum.inl` = `q`,
`Sum.inr` = `p`). -/
abbrev PhaseSpace (N : ℕ) : Type :=
  EuclideanSpace ℝ (Fin N ⊕ Fin N)

/-- Canonical linear isometry equivalence identifying `WithLp 2 (ℝ^N × ℝ^N)` with `PhaseSpace N`. -/
noncomputable def phaseSpaceLinearIsometryEquiv (N : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) ≃ₗᵢ[ℝ] PhaseSpace N where
  toFun z := WithLp.toLp 2 (Sum.elim z.ofLp.1.ofLp z.ofLp.2.ofLp)
  invFun m := WithLp.toLp 2
    (WithLp.toLp 2 (fun i ↦ m.ofLp (Sum.inl i)), WithLp.toLp 2 (fun i ↦ m.ofLp (Sum.inr i)))
  map_add' x y := by
    ext j; cases j <;> rfl
  map_smul' r x := by
    ext j; cases j <;> rfl
  left_inv z := by
    apply (WithLp.equiv 2 _).injective
    exact Prod.ext (PiLp.ext fun _ ↦ rfl) (PiLp.ext fun _ ↦ rfl)
  right_inv m := by
    ext j; cases j <;> rfl
  norm_map' z := by
    change ‖WithLp.toLp 2 (Sum.elim z.ofLp.1.ofLp z.ofLp.2.ofLp)‖ = ‖z‖
    have hsq : ‖WithLp.toLp 2 (Sum.elim z.ofLp.1.ofLp z.ofLp.2.ofLp)‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, WithLp.prod_norm_sq_eq_of_L2,
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      rfl
    nlinarith [norm_nonneg (WithLp.toLp 2 (Sum.elim z.ofLp.1.ofLp z.ofLp.2.ofLp)), norm_nonneg z]

/-- Canonical measure-preserving map `(q, p) ↦ (q, p) ∈ PhaseSpace N` from `ℝ^N × ℝ^N`. -/
noncomputable def phaseSpacePairMap (N : ℕ) :
    EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → PhaseSpace N :=
  fun qp ↦ WithLp.toLp 2 (Sum.elim qp.1.ofLp qp.2.ofLp)

/-- `phaseSpacePairMap N` preserves Lebesgue measure (`volume.prod volume` to `volume`). -/
lemma measurePreserving_phaseSpacePairMap (N : ℕ) :
    MeasurePreserving (phaseSpacePairMap N)
      ((volume : Measure (EuclideanSpace ℝ (Fin N))).prod volume)
      (volume : Measure (PhaseSpace N)) := by
  have h1 : MeasurePreserving
      (MeasurableEquiv.toLp 2 (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)))
      ((volume : Measure (EuclideanSpace ℝ (Fin N))).prod volume) volume :=
    (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod
      (U := EuclideanSpace ℝ (Fin N)) (V := EuclideanSpace ℝ (Fin N))).symm
  have h2 : MeasurePreserving (phaseSpaceLinearIsometryEquiv N) volume volume :=
    (phaseSpaceLinearIsometryEquiv N).measurePreserving
  exact h2.comp h1

/-- Standard symplectic form `J = [[0, I], [-I, 0]]` on `Fin N ⊕ Fin N`. -/
def symplecticForm (N : ℕ) : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  Matrix.fromBlocks 0 1 (-1) 0

/-- Covariance matrix `Γ` of a pure `N`-mode Gaussian state (`main.tex:166, 364-365`):
symmetric positive definite `Γ > 0` satisfying the symplectic purity condition `Γ J Γ = J`. -/
@[ext]
structure PureGaussianCovariance (N : ℕ) where
  /-- The `2N × 2N` real covariance matrix `Γ`. -/
  mat : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ
  /-- `Γ` is symmetric positive definite. -/
  posDef : mat.PosDef
  /-- Purity condition `Γ J Γ = J` (equivalently `Γ = S Sᵀ` for symplectic `S`). -/
  symplectic_pure : mat * symplecticForm N * mat = symplecticForm N

/-- Vacuum covariance matrix `Γ = I_{2N}` (`main.tex:372`). -/
def PureGaussianCovariance.vacuum (N : ℕ) : PureGaussianCovariance N where
  mat := 1
  posDef := Matrix.PosDef.one
  symplectic_pure := by simp

lemma PureGaussianCovariance.vacuum_mat (N : ℕ) :
    (PureGaussianCovariance.vacuum N).mat = 1 := by rfl

/-- Squeezed diagonal covariance matrix `S(z) S(z)ᵀ = diag(z_1^2, …, z_N^2, z_1^{-2}, …, z_N^{-2})`
for `z_i > 0` (`main.tex:365, 372`). -/
noncomputable def PureGaussianCovariance.squeezed {N : ℕ} (z : Fin N → ℝ) (hz : ∀ i, 0 < z i) :
    PureGaussianCovariance N where
  mat := Matrix.fromBlocks (Matrix.diagonal fun i ↦ z i ^ 2) 0 0
    (Matrix.diagonal fun i ↦ (z i ^ 2)⁻¹)
  posDef := by
    have hdiag : Matrix.fromBlocks (Matrix.diagonal fun i ↦ z i ^ 2) 0 0
        (Matrix.diagonal fun i ↦ (z i ^ 2)⁻¹) =
        Matrix.diagonal (Sum.elim (fun i ↦ z i ^ 2) (fun i ↦ (z i ^ 2)⁻¹)) := by
      ext (i | i) (j | j) <;> simp [Matrix.fromBlocks, Matrix.diagonal]
    rw [hdiag, Matrix.posDef_diagonal_iff]
    rintro (i | i)
    · exact sq_pos_of_pos (hz i)
    · exact inv_pos.mpr (sq_pos_of_pos (hz i))
  symplectic_pure := by
    have hmul : (Matrix.diagonal fun i ↦ z i ^ 2) * (Matrix.diagonal fun i ↦ (z i ^ 2)⁻¹) = 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [mul_inv_cancel₀ (sq_pos_of_pos (hz i)).ne']
      · simp [hij]
    have hmul' : (Matrix.diagonal fun i ↦ (z i ^ 2)⁻¹) * (Matrix.diagonal fun i ↦ z i ^ 2) = 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [inv_mul_cancel₀ (sq_pos_of_pos (hz i)).ne']
      · simp [hij]
    rw [symplecticForm, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one,
      Matrix.mul_neg, Matrix.neg_mul, neg_zero, hmul, hmul']

namespace PureGaussianCovariance

variable {N : ℕ} (Γ : PureGaussianCovariance N)

/-- The `q`-quadrature covariance block `Γ₁₁`. -/
def qBlock : Matrix (Fin N) (Fin N) ℝ :=
  Γ.mat.toBlocks₁₁

/-- The inverse `q`-block `A = Γ₁₁⁻¹`, which is symmetric positive definite. -/
noncomputable def A : Matrix (Fin N) (Fin N) ℝ :=
  Γ.qBlock⁻¹

/-- The phase-chirp matrix `B = -Γ₁₁⁻¹ Γ₁₂`, which is real symmetric by `Γ J Γ = J`. -/
noncomputable def B : Matrix (Fin N) (Fin N) ℝ :=
  -Γ.A * Γ.mat.toBlocks₁₂

lemma mat_transpose : Γ.matᵀ = Γ.mat := by
  ext i j
  simpa [Matrix.IsHermitian, Matrix.conjTranspose] using
    congrFun (congrFun Γ.posDef.isHermitian i) j

lemma qBlock_posDef : Γ.qBlock.PosDef := by
  have hsub : Γ.qBlock = Γ.mat.submatrix Sum.inl Sum.inl := rfl
  rw [hsub]
  exact Γ.posDef.submatrix Sum.inl_injective

lemma qBlock_isUnit_det : IsUnit Γ.qBlock.det :=
  isUnit_iff_ne_zero.mpr Γ.qBlock_posDef.det_pos.ne'

lemma A_posDef : Γ.A.PosDef :=
  Γ.qBlock_posDef.inv

lemma A_transpose : Γ.Aᵀ = Γ.A := by
  ext i j
  simpa [Matrix.IsHermitian, Matrix.conjTranspose] using
    congrFun (congrFun Γ.A_posDef.isHermitian i) j

lemma A_mul_qBlock : Γ.A * Γ.qBlock = 1 :=
  Matrix.nonsing_inv_mul _ Γ.qBlock_isUnit_det

lemma qBlock_mul_A : Γ.qBlock * Γ.A = 1 :=
  Matrix.mul_nonsing_inv _ Γ.qBlock_isUnit_det

lemma toBlocks₂₁_eq_transpose : Γ.mat.toBlocks₂₁ = Γ.mat.toBlocks₁₂ᵀ := by
  ext i j
  have h := congrFun (congrFun Γ.mat_transpose (Sum.inr i)) (Sum.inl j)
  simpa [Matrix.toBlocks₂₁, Matrix.toBlocks₁₂] using h.symm

lemma B_transpose : Γ.Bᵀ = Γ.B := by
  have hJ := Γ.symplectic_pure
  rw [← Matrix.fromBlocks_toBlocks Γ.mat] at hJ
  simp only [symplecticForm, Matrix.fromBlocks_multiply, Matrix.mul_zero,
    Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul, zero_add, add_zero] at hJ
  have h11 : -Γ.mat.toBlocks₁₂ * Γ.mat.toBlocks₁₁ + Γ.mat.toBlocks₁₁ * Γ.mat.toBlocks₂₁ = 0 := by
    ext i j
    have h := congrFun (congrFun hJ (Sum.inl i)) (Sum.inl j)
    simpa [Matrix.fromBlocks, Matrix.neg_mul] using h
  have hcomm : Γ.mat.toBlocks₁₁ * Γ.mat.toBlocks₁₂ᵀ = Γ.mat.toBlocks₁₂ * Γ.mat.toBlocks₁₁ := by
    rw [← Γ.toBlocks₂₁_eq_transpose]
    exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, add_comm] using h11)
  have hmul : Γ.mat.toBlocks₁₂ᵀ * Γ.A = Γ.A * Γ.mat.toBlocks₁₂ := by
    calc Γ.mat.toBlocks₁₂ᵀ * Γ.A
        = (Γ.A * Γ.qBlock) * Γ.mat.toBlocks₁₂ᵀ * Γ.A := by rw [Γ.A_mul_qBlock, Matrix.one_mul]
      _ = Γ.A * (Γ.mat.toBlocks₁₁ * Γ.mat.toBlocks₁₂ᵀ) * Γ.A := by simp [qBlock, Matrix.mul_assoc]
      _ = Γ.A * (Γ.mat.toBlocks₁₂ * Γ.mat.toBlocks₁₁) * Γ.A := by rw [hcomm]
      _ = Γ.A * Γ.mat.toBlocks₁₂ * (Γ.qBlock * Γ.A) := by simp [qBlock, Matrix.mul_assoc]
      _ = Γ.A * Γ.mat.toBlocks₁₂ := by rw [Γ.qBlock_mul_A, Matrix.mul_one]
  simp only [B, Matrix.neg_mul, Matrix.transpose_neg, Matrix.transpose_mul, Γ.A_transpose, hmul]

lemma B_isHermitian : Γ.B.IsHermitian := by
  ext i j
  simpa [Matrix.IsHermitian, Matrix.conjTranspose] using congrFun (congrFun Γ.B_transpose i) j

/-- Block representation `Γ = [[A⁻¹, -A⁻¹ B], [-B A⁻¹, A + B A⁻¹ B]]`. -/
lemma mat_eq_fromBlocks_AB :
    Γ.mat = Matrix.fromBlocks Γ.A⁻¹ (-Γ.A⁻¹ * Γ.B) (-Γ.B * Γ.A⁻¹)
      (Γ.A + Γ.B * Γ.A⁻¹ * Γ.B) := by
  have hAinv : Γ.A⁻¹ = Γ.qBlock := Matrix.nonsing_inv_nonsing_inv _ Γ.qBlock_isUnit_det
  have h12 : -Γ.A⁻¹ * Γ.B = Γ.mat.toBlocks₁₂ := by
    rw [hAinv, B, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg, ← Matrix.mul_assoc,
      Γ.qBlock_mul_A, Matrix.one_mul]
  have h21 : -Γ.B * Γ.A⁻¹ = Γ.mat.toBlocks₂₁ := by
    rw [Γ.toBlocks₂₁_eq_transpose, ← h12]
    have hAinvT : (Γ.A⁻¹)ᵀ = Γ.A⁻¹ := by
      rw [hAinv]
      ext i j
      simpa [Matrix.IsHermitian, Matrix.conjTranspose] using
        congrFun (congrFun Γ.qBlock_posDef.isHermitian i) j
    simp [Matrix.transpose_mul, Γ.B_transpose, hAinvT]
  have hJ := Γ.symplectic_pure
  rw [← Matrix.fromBlocks_toBlocks Γ.mat] at hJ
  simp only [symplecticForm, Matrix.fromBlocks_multiply, Matrix.mul_zero,
    Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul, zero_add, add_zero] at hJ
  have h12_eq : -(Γ.mat.toBlocks₁₂ * Γ.mat.toBlocks₁₂) +
      Γ.mat.toBlocks₁₁ * Γ.mat.toBlocks₂₂ = 1 := by
    ext i j
    have h := congrFun (congrFun hJ (Sum.inl i)) (Sum.inr j)
    simpa [Matrix.fromBlocks] using h
  have h22 : Γ.mat.toBlocks₂₂ = Γ.A + Γ.B * Γ.A⁻¹ * Γ.B := by
    have hprod : Γ.qBlock * Γ.mat.toBlocks₂₂ = 1 + Γ.mat.toBlocks₁₂ * Γ.mat.toBlocks₁₂ := by
      change Γ.mat.toBlocks₁₁ * Γ.mat.toBlocks₂₂ = _
      exact sub_eq_iff_eq_add.mp (by rw [sub_eq_add_neg, add_comm]; exact h12_eq)
    calc Γ.mat.toBlocks₂₂
        = (Γ.A * Γ.qBlock) * Γ.mat.toBlocks₂₂ := by rw [Γ.A_mul_qBlock, Matrix.one_mul]
      _ = Γ.A * (Γ.qBlock * Γ.mat.toBlocks₂₂) := by rw [Matrix.mul_assoc]
      _ = Γ.A * (1 + Γ.mat.toBlocks₁₂ * Γ.mat.toBlocks₁₂) := by rw [hprod]
      _ = Γ.A + (Γ.A * Γ.mat.toBlocks₁₂) * Γ.mat.toBlocks₁₂ := by
            rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc]
      _ = Γ.A + (-Γ.B) * (-Γ.A⁻¹ * Γ.B) := by
            rw [show Γ.A * Γ.mat.toBlocks₁₂ = -Γ.B by simp [B], ← h12]
      _ = Γ.A + Γ.B * Γ.A⁻¹ * Γ.B := by
            simp [Matrix.mul_assoc]
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks Γ.mat]
  rw [show Γ.mat.toBlocks₁₁ = Γ.A⁻¹ from hAinv.symm, ← h12, ← h21, h22]

lemma mat_add_one_posDef : (Γ.mat + 1).PosDef :=
  Γ.posDef.add Matrix.PosDef.one

lemma half_mat_add_one_posDef : (((1 / 2 : ℝ) • (Γ.mat + 1))).PosDef :=
  Γ.mat_add_one_posDef.smul (by norm_num)

lemma vacuum_A : (PureGaussianCovariance.vacuum N).A = 1 := by
  have h1 : (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ).toBlocks₁₁ = 1 := by
    ext i j; simp [Matrix.toBlocks₁₁, Matrix.one_apply]
  simp [vacuum, A, qBlock, h1]

lemma vacuum_B : (PureGaussianCovariance.vacuum N).B = 0 := by
  have h12 : (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ).toBlocks₁₂ = 0 := by
    ext i j; simp [Matrix.toBlocks₁₂]
  simp [vacuum, B, h12]

/-- Key block factorization `[[A, 0], [B, I]] (Γ + I) = [[I + A, -B], [B, I + A]]`. -/
lemma block_factor_mat_add_one :
    Matrix.fromBlocks Γ.A 0 Γ.B 1 * (Γ.mat + 1) =
      Matrix.fromBlocks (1 + Γ.A) (-Γ.B) Γ.B (1 + Γ.A) := by
  have hA_Ainv : Γ.A * Γ.A⁻¹ = 1 := by
    rw [show Γ.A⁻¹ = Γ.qBlock from Matrix.nonsing_inv_nonsing_inv _ Γ.qBlock_isUnit_det]
    exact Γ.A_mul_qBlock
  have h1 : (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) = Matrix.fromBlocks 1 0 0 1 := by
    simp
  rw [Γ.mat_eq_fromBlocks_AB, h1, Matrix.fromBlocks_add, Matrix.fromBlocks_multiply]
  congr 1
  · simp [Matrix.mul_add, hA_Ainv, add_comm]
  · simp [← Matrix.mul_assoc, hA_Ainv]
  · simp [Matrix.mul_add]
  · simp only [Matrix.mul_assoc, Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul, add_zero]
    abel

/-- Determinant identity `det(A) * det(Γ + I) = ‖det((I + A) + i B)‖^2`. -/
lemma det_A_mul_det_mat_add_one :
    Γ.A.det * (Γ.mat + 1).det =
      ‖(((1 + Γ.A).map Complex.ofReal + Complex.I • Γ.B.map Complex.ofReal).det)‖ ^ 2 := by
  have hfac := congrArg Matrix.det Γ.block_factor_mat_add_one
  rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one] at hfac
  -- Compute `det [[R, -B], [B, R]] = ‖det(R + i B)‖^2` via block triangularization over `ℂ`.
  set R : Matrix (Fin N) (Fin N) ℝ := 1 + Γ.A
  set Rc : Matrix (Fin N) (Fin N) ℂ := R.map Complex.ofReal
  set Bc : Matrix (Fin N) (Fin N) ℂ := Γ.B.map Complex.ofReal
  have htri :
      Matrix.fromBlocks (1 : Matrix (Fin N) (Fin N) ℂ) (-Complex.I • 1) 0 1 *
        Matrix.fromBlocks Rc (-Bc) Bc Rc *
        Matrix.fromBlocks (1 : Matrix (Fin N) (Fin N) ℂ) (Complex.I • 1) 0 1 =
      Matrix.fromBlocks (Rc - Complex.I • Bc) 0 Bc (Rc + Complex.I • Bc) := by
    simp only [Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
      Matrix.mul_zero, zero_add, add_zero, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul]
    ext (i | i) (j | j)
    · simp [Matrix.fromBlocks, sub_eq_add_neg]
    · simp [Matrix.fromBlocks]; ring_nf; simp [Complex.I_sq]
    · simp [Matrix.fromBlocks]
    · simp [Matrix.fromBlocks, add_comm]
  have hdet_c : (Matrix.fromBlocks R (-Γ.B) Γ.B R).det = ‖(Rc + Complex.I • Bc).det‖ ^ 2 := by
    have hmap : (Matrix.fromBlocks R (-Γ.B) Γ.B R).map Complex.ofReal =
        Matrix.fromBlocks Rc (-Bc) Bc Rc := by
      ext (i | i) (j | j) <;> simp [Rc, Bc, Matrix.fromBlocks]
    have hdet_tri := congrArg Matrix.det htri
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul,
      one_mul, mul_one] at hdet_tri
    have hconj_mat : (Rc + Complex.I • Bc).map (starRingEnd ℂ) = Rc - Complex.I • Bc := by
      ext i j
      simp [Rc, Bc, sub_eq_add_neg]
    have hconj_det : (Rc - Complex.I • Bc).det = starRingEnd ℂ (Rc + Complex.I • Bc).det := by
      rw [← hconj_mat]
      exact (RingHom.map_det (starRingEnd ℂ) (Rc + Complex.I • Bc)).symm
    have hEqC : ((Matrix.fromBlocks R (-Γ.B) Γ.B R).det : ℂ) =
        ((‖(Rc + Complex.I • Bc).det‖ ^ 2 : ℝ) : ℂ) := by
      calc ((Matrix.fromBlocks R (-Γ.B) Γ.B R).det : ℂ)
          = ((Matrix.fromBlocks R (-Γ.B) Γ.B R).map Complex.ofReal).det :=
              RingHom.map_det Complex.ofRealHom _
        _ = (Matrix.fromBlocks Rc (-Bc) Bc Rc).det := by rw [hmap]
        _ = (Rc - Complex.I • Bc).det * (Rc + Complex.I • Bc).det := hdet_tri
        _ = starRingEnd ℂ (Rc + Complex.I • Bc).det * (Rc + Complex.I • Bc).det := by
              rw [hconj_det]
        _ = ((‖(Rc + Complex.I • Bc).det‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.conj_mul', ← Complex.ofReal_pow]
    exact Complex.ofReal_injective hEqC
  rw [hfac, hdet_c]

/-- Exact block formula for `(Γ + I)⁻¹` in terms of `((1 + A) + i B)⁻¹ = X + i Y`. -/
lemma inv_mat_add_one_eq_fromBlocks {X Y : Matrix (Fin N) (Fin N) ℝ}
    (hX_sym : Xᵀ = X) (hY_sym : Yᵀ = Y)
    (hRe : (1 + Γ.A) * X - Γ.B * Y = 1)
    (hIm : Γ.B * X + (1 + Γ.A) * Y = 0) :
    (Γ.mat + 1)⁻¹ = Matrix.fromBlocks (1 - X) (-Y) (-Y) X := by
  have hAinv_eq : Γ.A⁻¹ = Γ.qBlock := Matrix.nonsing_inv_nonsing_inv _ Γ.qBlock_isUnit_det
  have hA_Ainv : Γ.A * Γ.A⁻¹ = 1 := by rw [hAinv_eq]; exact Γ.A_mul_qBlock
  have hAinv_A : Γ.A⁻¹ * Γ.A = 1 := by rw [hAinv_eq]; exact Γ.qBlock_mul_A
  have hAT : (1 + Γ.A)ᵀ = 1 + Γ.A := by simp [Γ.A_transpose]
  have hReT : X * (1 + Γ.A) - Y * Γ.B = 1 := by
    have := congrArg Matrix.transpose hRe
    simpa [Matrix.transpose_sub, Matrix.transpose_mul, hX_sym, hY_sym, Γ.B_transpose,
      hAT] using this
  have hImT : X * Γ.B + Y * (1 + Γ.A) = 0 := by
    have := congrArg Matrix.transpose hIm
    simpa [Matrix.transpose_add, Matrix.transpose_mul, hX_sym, hY_sym, Γ.B_transpose,
      hAT] using this
  have hXB : X * Γ.B = -Y - Y * Γ.A := by
    have h := eq_neg_of_add_eq_zero_left hImT
    rw [Matrix.mul_add, Matrix.mul_one, neg_add] at h
    exact h
  have hYB : Y * Γ.B = X + X * Γ.A - 1 := by
    have h := eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp hReT).symm
    rw [Matrix.mul_add, Matrix.mul_one] at h
    exact h
  have hXBAinv : X * Γ.B * Γ.A⁻¹ = -Y * Γ.A⁻¹ - Y := by
    rw [hXB, Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_assoc, hA_Ainv, Matrix.mul_one]
  have hYBAinv : Y * Γ.B * Γ.A⁻¹ = X * Γ.A⁻¹ + X - Γ.A⁻¹ := by
    rw [hYB, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc, hA_Ainv, Matrix.mul_one,
      Matrix.one_mul]
  have hmul : Matrix.fromBlocks (1 - X) (-Y) (-Y) X * (Γ.mat + 1) = 1 := by
    have h1 : (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) = Matrix.fromBlocks 1 0 0 1 := by simp
    rw [Γ.mat_eq_fromBlocks_AB, h1, Matrix.fromBlocks_add, Matrix.fromBlocks_multiply]
    congr 1
    · -- `(1 - X)(A⁻¹ + 1) + Y B A⁻¹ = 1`
      calc (1 - X) * (Γ.A⁻¹ + 1) + -Y * (-Γ.B * Γ.A⁻¹ + 0)
          = Γ.A⁻¹ + 1 - X * Γ.A⁻¹ - X + Y * Γ.B * Γ.A⁻¹ := by
              simp only [sub_eq_add_neg, add_zero, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
                Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
              abel
        _ = 1 := by rw [hYBAinv]; abel
    · -- `(1 - X)(-A⁻¹ B) - Y (A + B A⁻¹ B + 1) = 0`
      have hY_term : -Y * (Γ.A + Γ.B * Γ.A⁻¹ * Γ.B + 1) =
          X * Γ.B - (X * Γ.A⁻¹ + X - Γ.A⁻¹) * Γ.B := by
        have hY1A : -Y * (Γ.A + 1) = X * Γ.B := by
          rw [hXB, Matrix.neg_mul, Matrix.mul_add, Matrix.mul_one, neg_add]; abel
        calc -Y * (Γ.A + Γ.B * Γ.A⁻¹ * Γ.B + 1)
            = -Y * (Γ.A + 1) - (Y * Γ.B * Γ.A⁻¹) * Γ.B := by
                simp only [Matrix.neg_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc,
                  sub_eq_add_neg]
                abel
          _ = X * Γ.B - (X * Γ.A⁻¹ + X - Γ.A⁻¹) * Γ.B := by rw [hY1A, hYBAinv]
      calc (1 - X) * (-Γ.A⁻¹ * Γ.B + 0) + -Y * (Γ.A + Γ.B * Γ.A⁻¹ * Γ.B + 1)
          = -Γ.A⁻¹ * Γ.B + X * Γ.A⁻¹ * Γ.B + (X * Γ.B - (X * Γ.A⁻¹ + X - Γ.A⁻¹) * Γ.B) := by
              rw [add_zero, hY_term]
              simp only [sub_eq_add_neg, Matrix.add_mul, Matrix.one_mul, Matrix.mul_neg,
                Matrix.neg_mul, Matrix.mul_assoc, neg_add, neg_neg]
        _ = 0 := by
              simp only [sub_eq_add_neg, Matrix.add_mul, Matrix.neg_mul, neg_add, neg_neg]
              abel
    · -- `-Y (A⁻¹ + 1) - X B A⁻¹ = 0`
      calc -Y * (Γ.A⁻¹ + 1) + X * (-Γ.B * Γ.A⁻¹ + 0)
          = -Y * Γ.A⁻¹ - Y - X * Γ.B * Γ.A⁻¹ := by
              simp only [add_zero, Matrix.mul_add, Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg,
                Matrix.mul_assoc, sub_eq_add_neg]
        _ = 0 := by rw [hXBAinv]; abel
    · -- `Y A⁻¹ B + X (A + B A⁻¹ B + 1) = 1`
      have hX1A : X * (Γ.A + 1) = 1 + Y * Γ.B := by
        rw [hYB, Matrix.mul_add, Matrix.mul_one]; abel
      calc -Y * (-Γ.A⁻¹ * Γ.B + 0) + X * (Γ.A + Γ.B * Γ.A⁻¹ * Γ.B + 1)
          = Y * Γ.A⁻¹ * Γ.B + X * (Γ.A + 1) + (X * Γ.B * Γ.A⁻¹) * Γ.B := by
              simp only [add_zero, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_add,
                Matrix.mul_one, Matrix.mul_assoc]
              abel
        _ = Y * Γ.A⁻¹ * Γ.B + (1 + Y * Γ.B) + (-Y * Γ.A⁻¹ - Y) * Γ.B := by
              rw [hX1A, hXBAinv]
        _ = 1 := by
              simp only [sub_eq_add_neg, Matrix.add_mul, Matrix.neg_mul]
              abel
  exact Matrix.inv_eq_left_inv hmul

end PureGaussianCovariance

end PhaseSpaceAndCovariance

section ComplexGaussianIntegral

/-- Helper: change of variables for an invertible real matrix `P` on `EuclideanSpace ℝ (Fin N)`. -/
private lemma integral_comp_matrix_mulVec {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : Matrix (Fin N) (Fin N) ℝ} (hP : P.det ≠ 0)
    (g : EuclideanSpace ℝ (Fin N) → E) :
    ∫ y : Fin N → ℝ, g (WithLp.toLp 2 (P *ᵥ y)) =
      |P.det⁻¹| • ∫ x : EuclideanSpace ℝ (Fin N), g x := by
  have hlin_det : LinearMap.det (Matrix.toLin' P) ≠ 0 := by
    simpa [LinearMap.det_toLin'] using hP
  have hmap_pi : Measure.map (Matrix.toLin' P) (volume : Measure (Fin N → ℝ)) =
      ENNReal.ofReal |P.det⁻¹| • volume := by
    simpa [LinearMap.det_toLin'] using
      Measure.map_linearMap_addHaar_pi_eq_smul_addHaar hlin_det (volume : Measure (Fin N → ℝ))
  have hmp_lp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin N → ℝ))
      (volume : Measure (Fin N → ℝ)) (volume : Measure (EuclideanSpace ℝ (Fin N))) :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin N)).symm
  have hmap : Measure.map (fun y : Fin N → ℝ ↦ WithLp.toLp 2 (P *ᵥ y))
      (volume : Measure (Fin N → ℝ)) =
      ENNReal.ofReal |P.det⁻¹| • (volume : Measure (EuclideanSpace ℝ (Fin N))) := by
    have hcomp : (fun y : Fin N → ℝ ↦ WithLp.toLp 2 (P *ᵥ y)) =
        (MeasurableEquiv.toLp 2 (Fin N → ℝ)) ∘ (Matrix.toLin' P) := rfl
    rw [hcomp, ← Measure.map_map (MeasurableEquiv.toLp 2 (Fin N → ℝ)).measurable
      (Matrix.toLin' P).continuous_of_finiteDimensional.measurable, hmap_pi,
      Measure.map_smul _ (MeasurableEquiv.toLp 2 (Fin N → ℝ)).measurable.aemeasurable,
      hmp_lp.map_eq]
  have hmeas_map : AEMeasurable (fun y : Fin N → ℝ ↦ WithLp.toLp 2 (P *ᵥ y))
      (volume : Measure (Fin N → ℝ)) :=
    ((MeasurableEquiv.toLp 2 (Fin N → ℝ)).measurable.comp
      (Matrix.toLin' P).continuous_of_finiteDimensional.measurable).aemeasurable
  by_cases hg : AEStronglyMeasurable g (volume : Measure (EuclideanSpace ℝ (Fin N)))
  · have hg' : AEStronglyMeasurable g
        (Measure.map (fun y : Fin N → ℝ ↦ WithLp.toLp 2 (P *ᵥ y)) volume) := by
      rw [hmap]
      exact hg.mono_ac (Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by simp [hs])
    rw [← integral_map hmeas_map hg', hmap, integral_smul_measure,
      ENNReal.toReal_ofReal (abs_nonneg _)]
  · -- If `g` is not a.e. strongly measurable, both sides are `0`!
    have hg_not_comp : ¬ AEStronglyMeasurable (fun y : Fin N → ℝ ↦ g (WithLp.toLp 2 (P *ᵥ y)))
        volume := by
      intro hcomp_m
      apply hg
      -- Compose with the inverse linear map `P⁻¹`.
      have hinv_meas : Measurable (fun x : EuclideanSpace ℝ (Fin N) ↦ P⁻¹ *ᵥ x.ofLp) :=
        (Matrix.toLin' P⁻¹).continuous_of_finiteDimensional.measurable.comp
          (MeasurableEquiv.toLp 2 (Fin N → ℝ)).symm.measurable
      have hqmp : QuasiMeasurePreserving (fun x : EuclideanSpace ℝ (Fin N) ↦ P⁻¹ *ᵥ x.ofLp)
          volume volume := by
        refine ⟨hinv_meas.aemeasurable, ?_⟩
        have hlin_inv : LinearMap.det (Matrix.toLin' P⁻¹) ≠ 0 := by
          rw [LinearMap.det_toLin', Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
          exact inv_ne_zero hP
        have hmap_inv : Measure.map (fun x : EuclideanSpace ℝ (Fin N) ↦ P⁻¹ *ᵥ x.ofLp)
            (volume : Measure (EuclideanSpace ℝ (Fin N))) =
            ENNReal.ofReal |(P⁻¹).det⁻¹| • (volume : Measure (Fin N → ℝ)) := by
          have hc : (fun x : EuclideanSpace ℝ (Fin N) ↦ P⁻¹ *ᵥ x.ofLp) =
              (Matrix.toLin' P⁻¹) ∘ (MeasurableEquiv.toLp 2 (Fin N → ℝ)).symm := rfl
          rw [hc, ← Measure.map_map (Matrix.toLin' P⁻¹).continuous_of_finiteDimensional.measurable
            (MeasurableEquiv.toLp 2 (Fin N → ℝ)).symm.measurable,
            (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin N)).map_eq,
            Measure.map_linearMap_addHaar_pi_eq_smul_addHaar hlin_inv, LinearMap.det_toLin']
        rw [hmap_inv]
        exact Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by simp [hs]
      have hcomp2 := hcomp_m.comp_quasiMeasurePreserving hqmp
      have heq : (fun x : EuclideanSpace ℝ (Fin N) ↦
          g (WithLp.toLp 2 (P *ᵥ (P⁻¹ *ᵥ x.ofLp)))) = g := by
        ext x
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hP),
          Matrix.one_mulVec]
      change AEStronglyMeasurable
        (fun x : EuclideanSpace ℝ (Fin N) ↦ g (WithLp.toLp 2 (P *ᵥ (P⁻¹ *ᵥ x.ofLp)))) volume
        at hcomp2
      rwa [heq] at hcomp2
    rw [integral_undef (fun h ↦ hg_not_comp h.aestronglyMeasurable),
      integral_undef (fun h ↦ hg h.aestronglyMeasurable), smul_zero]

private lemma integrable_comp_matrix_mulVec_iff {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    {P : Matrix (Fin N) (Fin N) ℝ} (hP : P.det ≠ 0) {g : EuclideanSpace ℝ (Fin N) → E}
    (hg : AEStronglyMeasurable g volume) :
    Integrable (fun y : Fin N → ℝ ↦ g (WithLp.toLp 2 (P *ᵥ y))) volume ↔
      Integrable g volume := by
  have hlin_det : LinearMap.det (Matrix.toLin' P) ≠ 0 := by
    simpa [LinearMap.det_toLin'] using hP
  have hmp_lp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin N → ℝ))
      (volume : Measure (Fin N → ℝ)) (volume : Measure (EuclideanSpace ℝ (Fin N))) :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin N)).symm
  have hmap : Measure.map (fun y : Fin N → ℝ ↦ WithLp.toLp 2 (P *ᵥ y))
      (volume : Measure (Fin N → ℝ)) =
      ENNReal.ofReal |P.det⁻¹| • (volume : Measure (EuclideanSpace ℝ (Fin N))) := by
    have hcomp : (fun y : Fin N → ℝ ↦ WithLp.toLp 2 (P *ᵥ y)) =
        (MeasurableEquiv.toLp 2 (Fin N → ℝ)) ∘ (Matrix.toLin' P) := rfl
    rw [hcomp, ← Measure.map_map (MeasurableEquiv.toLp 2 (Fin N → ℝ)).measurable
      (Matrix.toLin' P).continuous_of_finiteDimensional.measurable,
      Measure.map_linearMap_addHaar_pi_eq_smul_addHaar hlin_det, LinearMap.det_toLin',
      Measure.map_smul _ (MeasurableEquiv.toLp 2 (Fin N → ℝ)).measurable.aemeasurable,
      hmp_lp.map_eq]
  have hmeas_map : AEMeasurable (fun y : Fin N → ℝ ↦ WithLp.toLp 2 (P *ᵥ y))
      (volume : Measure (Fin N → ℝ)) :=
    ((MeasurableEquiv.toLp 2 (Fin N → ℝ)).measurable.comp
      (Matrix.toLin' P).continuous_of_finiteDimensional.measurable).aemeasurable
  have hg' : AEStronglyMeasurable g
      (Measure.map (fun y : Fin N → ℝ ↦ WithLp.toLp 2 (P *ᵥ y)) volume) := by
    rw [hmap]
    exact hg.mono_ac (Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by simp [hs])
  change Integrable (g ∘ fun y : Fin N → ℝ ↦ WithLp.toLp 2 (P *ᵥ y)) volume ↔ Integrable g volume
  rw [← integrable_map_measure hg' hmeas_map, hmap,
    integrable_smul_measure (ENNReal.ofReal_pos.mpr (abs_pos.mpr (inv_ne_zero hP))).ne'
      ENNReal.ofReal_ne_top]

/-- Simultaneous congruence diagonalization for a pair `(R, B)` of real symmetric matrices with
`R > 0`: there exists an invertible `P` and real eigenvalues `λ` such that `Pᵀ R P = 1` and
`Pᵀ B P = diagonal λ`. -/
private lemma exists_simultaneous_congruence {N : ℕ} {R B : Matrix (Fin N) (Fin N) ℝ}
    (hR : R.PosDef) (hB : B.IsHermitian) :
    ∃ (P : Matrix (Fin N) (Fin N) ℝ) (lam : Fin N → ℝ),
      P.det ≠ 0 ∧ |P.det| ^ 2 = R.det⁻¹ ∧
      Pᵀ * R * P = 1 ∧ Pᵀ * B * P = Matrix.diagonal lam := by
  have hS_unit : IsUnit (CFC.sqrt R).det := hR.isUnit_det_sqrt
  have hS_mul : CFC.sqrt R * (CFC.sqrt R)ᵀ = R := hR.posSemidef.sqrt_mul_transpose_sqrt
  have hS_sym : (CFC.sqrt R)ᵀ = CFC.sqrt R := by
    have hsa : IsSelfAdjoint (CFC.sqrt R) := (CFC.sqrt_nonneg (a := R)).isSelfAdjoint
    ext i j
    simpa [IsSelfAdjoint, Matrix.star_eq_conjTranspose, Matrix.conjTranspose] using
      congrFun (congrFun hsa i) j
  set S : Matrix (Fin N) (Fin N) ℝ := (CFC.sqrt R)⁻¹
  have hS_T : Sᵀ = S := by
    rw [Matrix.transpose_nonsing_inv, hS_sym]
  have hSRS : S * R * S = 1 := by
    have hmul : CFC.sqrt R * CFC.sqrt R = R := by simpa [hS_sym] using hS_mul
    calc S * R * S = S * (CFC.sqrt R * CFC.sqrt R) * S := by rw [hmul]
      _ = (S * CFC.sqrt R) * (CFC.sqrt R * S) := by simp [Matrix.mul_assoc]
      _ = 1 * 1 := by
            rw [Matrix.nonsing_inv_mul _ hS_unit, Matrix.mul_nonsing_inv _ hS_unit]
      _ = 1 := Matrix.one_mul 1
  set K : Matrix (Fin N) (Fin N) ℝ := S * B * S
  have hK : K.IsHermitian := by
    have hBT : Bᵀ = B := by
      ext i j
      simpa [Matrix.IsHermitian, Matrix.conjTranspose] using congrFun (congrFun hB i) j
    have hKT : Kᵀ = K := by
      simp [K, Matrix.transpose_mul, hS_T, hBT, Matrix.mul_assoc]
    ext i j
    simpa [Matrix.IsHermitian, Matrix.conjTranspose] using congrFun (congrFun hKT i) j
  set U : Matrix (Fin N) (Fin N) ℝ := hK.eigenvectorUnitary.1
  have hU_mem : U ∈ Matrix.unitaryGroup (Fin N) ℝ := hK.eigenvectorUnitary.2
  have hU_UT : Uᵀ * U = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hU_mem
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hU_diag : Uᵀ * K * U = Matrix.diagonal hK.eigenvalues := by
    have hspec := hK.conjStarAlgAut_star_eigenvectorUnitary
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using hspec
  refine ⟨S * U, hK.eigenvalues, ?_, ?_, ?_, ?_⟩
  · have hdetU_sq : U.det ^ 2 = 1 := by
      have := congrArg Matrix.det hU_UT
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at this
      exact this
    have hdetU : U.det ≠ 0 := by
      intro h0; rw [h0, zero_pow two_ne_zero] at hdetU_sq; norm_num at hdetU_sq
    rw [Matrix.det_mul]
    exact mul_ne_zero (by
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      exact inv_ne_zero hS_unit.ne_zero) hdetU
  · have hdetU_sq : U.det ^ 2 = 1 := by
      have := congrArg Matrix.det hU_UT
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at this
      exact this
    have hdetS_sq : (CFC.sqrt R).det ^ 2 = R.det := by
      have := congrArg Matrix.det hS_mul
      rw [Matrix.det_mul, Matrix.det_transpose, ← sq] at this
      exact this
    rw [sq_abs, Matrix.det_mul, mul_pow, hdetU_sq, mul_one, Matrix.det_nonsing_inv,
      Ring.inverse_eq_inv', inv_pow, hdetS_sq]
  · calc (S * U)ᵀ * R * (S * U)
        = Uᵀ * (Sᵀ * R * S) * U := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Uᵀ * 1 * U := by rw [hS_T, hSRS]
      _ = 1 := by rw [Matrix.mul_one, hU_UT]
  · calc (S * U)ᵀ * B * (S * U)
        = Uᵀ * (S * B * S) * U := by simp [Matrix.transpose_mul, hS_T, Matrix.mul_assoc]
      _ = Matrix.diagonal hK.eigenvalues := hU_diag

/-- Multidimensional complex Gaussian integral on `EuclideanSpace ℝ (Fin N)`:
for `R > 0` symmetric, `B` real symmetric, `M = R + i B`, and `v ∈ ℂ^N`:
1. `M` is invertible (`IsUnit M.det`),
2. `x ↦ exp(-(1/2) xᵀ M x + vᵀ x)` is integrable,
3. its integral is nonzero, and
4. `‖∫ exp(-(1/2) xᵀ M x + vᵀ x) dx‖^2 = ((2π)^N / ‖det M‖) * exp(Re(vᵀ M⁻¹ v))`. -/
lemma complex_gaussian_integral_props {N : ℕ} {R B : Matrix (Fin N) (Fin N) ℝ}
    (hR : R.PosDef) (hB : B.IsHermitian) (v : Fin N → ℂ) :
    let M : Matrix (Fin N) (Fin N) ℂ := R.map Complex.ofReal + Complex.I • B.map Complex.ofReal
    let g : EuclideanSpace ℝ (Fin N) → ℂ := fun x ↦
      Complex.exp (-(1 / 2 : ℂ) *
        ((fun i ↦ (x.ofLp i : ℂ)) ⬝ᵥ (M *ᵥ fun i ↦ (x.ofLp i : ℂ))) +
        v ⬝ᵥ fun i ↦ (x.ofLp i : ℂ))
    IsUnit M.det ∧
    Integrable g volume ∧
    (∫ x : EuclideanSpace ℝ (Fin N), g x) ≠ 0 ∧
    ‖∫ x : EuclideanSpace ℝ (Fin N), g x‖ ^ 2 =
      ((2 * Real.pi) ^ N / ‖M.det‖) * Real.exp ((v ⬝ᵥ (M⁻¹ *ᵥ v)).re) := by
  intro M g
  obtain ⟨P, lam, hP_det, hP_sq, hPRP, hPBP⟩ := exists_simultaneous_congruence hR hB
  set Pc : Matrix (Fin N) (Fin N) ℂ := P.map Complex.ofReal
  set b : Fin N → ℂ := fun i ↦ (1 + Complex.I * (lam i : ℂ)) / 2
  set c : Fin N → ℂ := Pcᵀ *ᵥ v
  have hb_re : ∀ i, 0 < (b i).re := fun i ↦ by
    simp [b]
  have hb_ne : ∀ i, b i ≠ 0 := fun i h0 ↦ by
    have := hb_re i; rw [h0] at this; simp at this
  have hPMP : Pcᵀ * M * Pc = Matrix.diagonal fun i ↦ 1 + Complex.I * (lam i : ℂ) := by
    have h1 : Pcᵀ * R.map Complex.ofReal * Pc = 1 := by
      ext i j
      have h := congrArg Complex.ofReal (congrFun (congrFun hPRP i) j)
      simpa [Pc, Matrix.mul_apply, Matrix.one_apply, apply_ite] using h
    have h2 : Pcᵀ * B.map Complex.ofReal * Pc = Matrix.diagonal (fun i ↦ (lam i : ℂ)) := by
      ext i j
      have h := congrArg Complex.ofReal (congrFun (congrFun hPBP i) j)
      simpa [Pc, Matrix.mul_apply, Matrix.diagonal_apply, apply_ite] using h
    calc Pcᵀ * M * Pc
        = Pcᵀ * R.map Complex.ofReal * Pc + Complex.I • (Pcᵀ * B.map Complex.ofReal * Pc) := by
            simp [M, Matrix.mul_add, Matrix.add_mul]
      _ = 1 + Complex.I • Matrix.diagonal (fun i ↦ (lam i : ℂ)) := by rw [h1, h2]
      _ = Matrix.diagonal fun i ↦ 1 + Complex.I * (lam i : ℂ) := by
            ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
  have hM_unit : IsUnit M.det := by
    have hdet := congrArg Matrix.det hPMP
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal] at hdet
    have hprod_ne : (∏ i : Fin N, (1 + Complex.I * (lam i : ℂ))) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun i _ h0 ↦ ?_
      have := congrArg Complex.re h0
      simp at this
    rw [isUnit_iff_ne_zero]
    intro hM0
    rw [hM0, mul_zero, zero_mul] at hdet
    exact hprod_ne hdet.symm
  -- Evaluate `g (toLp 2 (P *ᵥ y))` explicitly in diagonalized coordinates.
  have hg_comp : (fun y : Fin N → ℝ ↦ g (WithLp.toLp 2 (P *ᵥ y))) =
      fun y : Fin N → ℝ ↦
        Complex.exp (-∑ i : Fin N, b i * (y i : ℂ) ^ 2 + ∑ i : Fin N, c i * (y i : ℂ)) := by
    ext y
    simp only [g]
    congr 1
    have hPy : (fun i ↦ ((P *ᵥ y) i : ℂ)) = Pc *ᵥ fun i ↦ (y i : ℂ) := by
      ext i; simp [Pc, Matrix.mulVec, dotProduct]
    have hquad :
        -(1 / 2 : ℂ) * ((Pc *ᵥ fun i ↦ (y i : ℂ)) ⬝ᵥ (M *ᵥ (Pc *ᵥ fun i ↦ (y i : ℂ)))) =
          -∑ i : Fin N, b i * (y i : ℂ) ^ 2 := by
      have hdot : (Pc *ᵥ fun i ↦ (y i : ℂ)) ⬝ᵥ (M *ᵥ (Pc *ᵥ fun i ↦ (y i : ℂ))) =
          (fun i ↦ (y i : ℂ)) ⬝ᵥ ((Pcᵀ * M * Pc) *ᵥ fun i ↦ (y i : ℂ)) := by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.dotProduct_mulVec,
          Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [hdot, hPMP]
      simp only [dotProduct, Matrix.mulVec_diagonal, b, Finset.mul_sum, neg_mul]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hlin : v ⬝ᵥ (Pc *ᵥ fun i ↦ (y i : ℂ)) = ∑ i : Fin N, c i * (y i : ℂ) := by
      rw [Matrix.dotProduct_mulVec]
      simp [c, dotProduct, Matrix.mulVec_transpose]
    rw [hPy, hquad, hlin]
  have hg_cont : Continuous g := by
    unfold g
    refine Complex.continuous_exp.comp (Continuous.add ?_ ?_)
    · refine continuous_const.mul ?_
      simp only [dotProduct, Matrix.mulVec]
      refine continuous_sum _ fun i _ ↦ Continuous.mul ?_ ?_
      · exact Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ i))
      · refine continuous_sum _ fun j _ ↦
          continuous_const.mul (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ j))
    · simp only [dotProduct]
      refine continuous_sum _ fun i _ ↦
        continuous_const.mul (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ i))
  have hint_y : Integrable (fun y : Fin N → ℝ ↦ g (WithLp.toLp 2 (P *ᵥ y))) volume := by
    rw [hg_comp]
    exact GaussianFourier.integrable_cexp_neg_sum_mul_add hb_re c
  have hint_g : Integrable g volume :=
    (integrable_comp_matrix_mulVec_iff hP_det hg_cont.aestronglyMeasurable).mp hint_y
  -- Compute exact integral value via `GaussianFourier.integral_cexp_neg_sum_mul_add`.
  have hI_val : ∫ x : EuclideanSpace ℝ (Fin N), g x =
      ((|P.det| : ℝ) : ℂ) * ∏ i : Fin N, (Real.pi / b i) ^ (1 / 2 : ℂ) *
        Complex.exp (c i ^ 2 / (4 * b i)) := by
    have hcov := integral_comp_matrix_mulVec hP_det g
    rw [hg_comp, GaussianFourier.integral_cexp_neg_sum_mul_add hb_re c, Complex.real_smul] at hcov
    have habs_ne : ((|P.det| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr hP_det)
    have hmul := congrArg (fun z : ℂ ↦ ((|P.det| : ℝ) : ℂ) * z) hcov
    simp only [abs_inv, Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀ habs_ne] at hmul
    simpa only [one_mul] using hmul.symm
  have hI_ne : ∫ x : EuclideanSpace ℝ (Fin N), g x ≠ 0 := by
    rw [hI_val]
    refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr hP_det)) ?_
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ mul_ne_zero ?_ (Complex.exp_ne_zero _)
    have hdiv_ne : (Real.pi : ℂ) / b i ≠ 0 :=
      div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (hb_ne i)
    rw [Complex.cpow_def_of_ne_zero hdiv_ne]
    exact Complex.exp_ne_zero _
  -- Now compute `‖∫ g‖^2` cleanly!
  have hnorm_sq : ‖∫ x : EuclideanSpace ℝ (Fin N), g x‖ ^ 2 =
      ((2 * Real.pi) ^ N / ‖M.det‖) * Real.exp ((v ⬝ᵥ (M⁻¹ *ᵥ v)).re) := by
    rw [hI_val, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_abs, norm_prod, mul_pow,
      ← Finset.prod_pow]
    have hfactor : ∀ i : Fin N,
        ‖(Real.pi / b i) ^ (1 / 2 : ℂ) * Complex.exp (c i ^ 2 / (4 * b i))‖ ^ 2 =
          (2 * Real.pi / ‖1 + Complex.I * (lam i : ℂ)‖) *
            Real.exp (2 * (c i ^ 2 / (4 * b i)).re) := by
      intro i
      rw [norm_mul, mul_pow, Complex.norm_exp, ← Real.exp_nat_mul]
      congr 1
      have hz_re : 0 < ((Real.pi : ℂ) / b i).re := by
        rw [Complex.div_re]
        have hbn : 0 < Complex.normSq (b i) := Complex.normSq_pos.mpr (hb_ne i)
        simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_div, add_zero]
        exact div_pos (mul_pos Real.pi_pos (hb_re i)) hbn
      have harg_ne : ((Real.pi : ℂ) / b i).arg ≠ Real.pi := by
        have hlt : |((Real.pi : ℂ) / b i).arg| < Real.pi / 2 :=
          Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz_re)
        linarith [abs_lt.mp hlt, Real.pi_pos]
      have hcpow_norm : ‖((Real.pi : ℂ) / b i) ^ (1 / 2 : ℂ)‖ =
          ‖(Real.pi : ℂ) / b i‖ ^ ((1 / 2 : ℝ)) := by
        have hne : (Real.pi : ℂ) / b i ≠ 0 :=
          div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (hb_ne i)
        rw [Complex.cpow_def_of_ne_zero hne, Complex.norm_exp]
        have hre_log : (Complex.log ((Real.pi : ℂ) / b i) * (1 / 2 : ℂ)).re =
            (1 / 2 : ℝ) * Real.log ‖(Real.pi : ℂ) / b i‖ := by
          simp [Complex.log_re, mul_comm]
        rw [hre_log, Real.rpow_def_of_pos (norm_pos_iff.mpr hne), mul_comm]
      rw [hcpow_norm, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
      norm_num
      simp only [b, norm_div, Complex.norm_ofNat]
      field_simp
    simp_rw [hfactor, Finset.prod_mul_distrib, ← Real.exp_sum]
    have hdetM : ‖M.det‖ = R.det * ∏ i : Fin N, ‖1 + Complex.I * (lam i : ℂ)‖ := by
      have hdet := congrArg (fun A ↦ ‖A.det‖) hPMP
      have hPc_det : Pc.det = (P.det : ℂ) := (RingHom.map_det Complex.ofRealHom P).symm
      simp only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal, norm_mul, norm_prod,
        hPc_det, Complex.norm_real, Real.norm_eq_abs] at hdet
      have hR_pos : 0 < R.det := hR.det_pos
      have hPsq' : |P.det| * |P.det| = R.det⁻¹ := by simpa [sq] using hP_sq
      calc ‖M.det‖ = R.det * (R.det⁻¹ * ‖M.det‖) := by field_simp [hR_pos.ne']
        _ = R.det * (|P.det| * ‖M.det‖ * |P.det|) := by rw [← hPsq']; ring
        _ = R.det * ∏ i : Fin N, ‖1 + Complex.I * (lam i : ℂ)‖ := by rw [hdet]
    have hpref : |P.det| ^ 2 * ∏ i : Fin N, (2 * Real.pi / ‖1 + Complex.I * (lam i : ℂ)‖) =
        (2 * Real.pi) ^ N / ‖M.det‖ := by
      rw [hP_sq, hdetM, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      ring
    have hexp_eq : ∑ i : Fin N, 2 * (c i ^ 2 / (4 * b i)).re = (v ⬝ᵥ (M⁻¹ *ᵥ v)).re := by
      have hPinv : IsUnit Pc.det := by
        rw [show Pc.det = (P.det : ℂ) from (RingHom.map_det Complex.ofRealHom P).symm,
          isUnit_iff_ne_zero]
        exact Complex.ofReal_ne_zero.mpr hP_det
      have hPcT_unit : IsUnit Pcᵀ.det := by rwa [Matrix.det_transpose]
      have hMinv : M⁻¹ = Pc * Matrix.diagonal (fun i ↦ (1 + Complex.I * (lam i : ℂ))⁻¹) * Pcᵀ := by
        have hdiag_mul :
            Matrix.diagonal (fun i ↦ 1 + Complex.I * (lam i : ℂ)) *
              Matrix.diagonal (fun i ↦ (1 + Complex.I * (lam i : ℂ))⁻¹) = 1 := by
          rw [Matrix.diagonal_mul_diagonal]
          ext i j
          by_cases hij : i = j
          · subst hij
            have hne : (1 : ℂ) + Complex.I * (lam i : ℂ) ≠ 0 := by
              intro h0; have := congrArg Complex.re h0; simp at this
            simp [mul_inv_cancel₀ hne]
          · simp [hij]
        have hprod : M * (Pc * Matrix.diagonal (fun i ↦ (1 + Complex.I * (lam i : ℂ))⁻¹) * Pcᵀ) =
            1 := by
          have hmul1 : Pcᵀ * M * Pc *
              Matrix.diagonal (fun i ↦ (1 + Complex.I * (lam i : ℂ))⁻¹) = 1 := by
            rw [hPMP, hdiag_mul]
          calc M * (Pc * Matrix.diagonal (fun i ↦ (1 + Complex.I * (lam i : ℂ))⁻¹) * Pcᵀ)
              = (Pcᵀ)⁻¹ * (Pcᵀ * M * Pc *
                  Matrix.diagonal (fun i ↦ (1 + Complex.I * (lam i : ℂ))⁻¹)) * Pcᵀ := by
                  simp only [← Matrix.mul_assoc]
                  rw [Matrix.nonsing_inv_mul _ hPcT_unit, Matrix.one_mul]
            _ = (Pcᵀ)⁻¹ * 1 * Pcᵀ := by rw [hmul1]
            _ = 1 := by rw [Matrix.mul_one, Matrix.nonsing_inv_mul _ hPcT_unit]
        exact Matrix.inv_eq_right_inv hprod
      have hdot : v ⬝ᵥ (M⁻¹ *ᵥ v) = ∑ i : Fin N, c i ^ 2 / (1 + Complex.I * (lam i : ℂ)) := by
        rw [hMinv, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          ← Matrix.mulVec_transpose]
        simp only [c, dotProduct, Matrix.mulVec_diagonal, div_eq_mul_inv]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [hdot, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hne : (1 : ℂ) + Complex.I * (lam i : ℂ) ≠ 0 := by
        intro h0; have := congrArg Complex.re h0; simp at this
      have h4b : 4 * b i = 2 * (1 + Complex.I * (lam i : ℂ)) := by simp [b]; ring
      rw [h4b]
      have hdiv2 : c i ^ 2 / (2 * (1 + Complex.I * (lam i : ℂ))) =
          ((1 / 2 : ℝ) : ℂ) * (c i ^ 2 / (1 + Complex.I * (lam i : ℂ))) := by
        push_cast; field_simp [hne]
      rw [hdiv2, Complex.re_ofReal_mul]
      ring
    rw [← mul_assoc, hpref, hexp_eq]
  exact ⟨hM_unit, hint_g, hI_ne, hnorm_sq⟩

/-- Pure real Gaussian integral `∫ exp(-xᵀ R x) dx = √(π^N / det R)` for symmetric `R > 0`. -/
lemma integral_rexp_neg_quad {N : ℕ} {R : Matrix (Fin N) (Fin N) ℝ} (hR : R.PosDef) :
    Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦ Real.exp (-(x.ofLp ⬝ᵥ (R *ᵥ x.ofLp)))) volume ∧
    ∫ x : EuclideanSpace ℝ (Fin N), Real.exp (-(x.ofLp ⬝ᵥ (R *ᵥ x.ofLp))) =
      Real.sqrt (Real.pi ^ N / R.det) := by
  have h2R : ((2 : ℝ) • R).PosDef := hR.smul two_pos
  have h0B : (0 : Matrix (Fin N) (Fin N) ℝ).IsHermitian := by simp [Matrix.IsHermitian]
  obtain ⟨_, hintC, _, hnorm_sq⟩ := complex_gaussian_integral_props h2R h0B 0
  have hmat : ((2 : ℝ) • R).map Complex.ofReal +
      Complex.I • (0 : Matrix (Fin N) (Fin N) ℝ).map Complex.ofReal =
      (2 : ℂ) • R.map Complex.ofReal := by
    ext i j; simp
  have heq : (fun x : EuclideanSpace ℝ (Fin N) ↦
        Complex.exp (-(1 / 2 : ℂ) *
          ((fun i ↦ (x.ofLp i : ℂ)) ⬝ᵥ
            ((((2 : ℝ) • R).map Complex.ofReal +
              Complex.I • (0 : Matrix (Fin N) (Fin N) ℝ).map Complex.ofReal) *ᵥ
              fun i ↦ (x.ofLp i : ℂ))) +
          (0 : Fin N → ℂ) ⬝ᵥ fun i ↦ (x.ofLp i : ℂ))) =
      fun x : EuclideanSpace ℝ (Fin N) ↦ (Real.exp (-(x.ofLp ⬝ᵥ (R *ᵥ x.ofLp))) : ℂ) := by
    ext x
    rw [Complex.ofReal_exp]
    congr 1
    have hdot : ((fun i ↦ (x.ofLp i : ℂ)) ⬝ᵥ (R.map Complex.ofReal *ᵥ fun i ↦ (x.ofLp i : ℂ))) =
        ((x.ofLp ⬝ᵥ (R *ᵥ x.ofLp) : ℝ) : ℂ) := by
      simp [dotProduct, Matrix.mulVec]
    rw [hmat, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, zero_dotProduct, add_zero, hdot]
    push_cast
    ring
  rw [heq] at hintC hnorm_sq
  have hintR : Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦
      Real.exp (-(x.ofLp ⬝ᵥ (R *ᵥ x.ofLp)))) volume :=
    (Complex.reCLM.integrable_comp hintC).congr (ae_of_all _ fun _ ↦ Complex.ofReal_re _)
  refine ⟨hintR, ?_⟩
  have hre : (∫ x : EuclideanSpace ℝ (Fin N),
      (Real.exp (-(x.ofLp ⬝ᵥ (R *ᵥ x.ofLp))) : ℂ)) =
      ((∫ x : EuclideanSpace ℝ (Fin N), Real.exp (-(x.ofLp ⬝ᵥ (R *ᵥ x.ofLp))) : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm hintR
  rw [hre, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hnorm_sq
  have hdet2R : ‖(((2 : ℝ) • R).map Complex.ofReal +
      Complex.I • (0 : Matrix (Fin N) (Fin N) ℝ).map Complex.ofReal).det‖ = 2 ^ N * R.det := by
    rw [hmat, Matrix.det_smul, Fintype.card_fin,
      show (R.map Complex.ofReal).det = (R.det : ℂ) from (RingHom.map_det Complex.ofRealHom R).symm,
      norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hR.det_pos]
  rw [hdet2R] at hnorm_sq
  simp only [zero_dotProduct, Complex.zero_re, Real.exp_zero, mul_one, mul_pow] at hnorm_sq
  have hsimp : 2 ^ N * Real.pi ^ N / (2 ^ N * R.det) = Real.pi ^ N / R.det := by
    field_simp [(pow_pos (two_pos : (0 : ℝ) < 2) N).ne']
  rw [hsimp] at hnorm_sq
  have hnn : 0 ≤ ∫ x : EuclideanSpace ℝ (Fin N), Real.exp (-(x.ofLp ⬝ᵥ (R *ᵥ x.ofLp))) :=
    integral_nonneg fun _ ↦ (Real.exp_pos _).le
  rw [← Real.sqrt_sq hnn, hnorm_sq]

end ComplexGaussianIntegral

section PureGaussianStates

variable {N : ℕ}

/-- Unphased wavefunction of the pure Gaussian state `(Γ, d)` in `L²(ℝ^N)`:
`ψ⁰_{Γ,d}(x) = (det A / π^N)^{1/4} exp(-½ (x - q₀)ᵀ (A + i B)(x - q₀) + i p₀ᵀ (x - q₀))`. -/
noncomputable def gaussianWavefunctionUnphased (Γ : PureGaussianCovariance N)
    (d : PhaseSpace N) (x : EuclideanSpace ℝ (Fin N)) : ℂ :=
  let y : Fin N → ℂ := fun i ↦ ((x.ofLp i - d.ofLp (Sum.inl i) : ℝ) : ℂ)
  let p₀ : Fin N → ℂ := fun i ↦ (d.ofLp (Sum.inr i) : ℂ)
  let M : Matrix (Fin N) (Fin N) ℂ :=
    Γ.A.map Complex.ofReal + Complex.I • Γ.B.map Complex.ofReal
  (((Γ.A.det / Real.pi ^ N) ^ ((1 : ℝ) / 4) : ℝ) : ℂ) *
    Complex.exp (-(1 / 2 : ℂ) * (y ⬝ᵥ (M *ᵥ y)) + Complex.I * (p₀ ⬝ᵥ y))

lemma norm_sq_gaussianWavefunctionUnphased (Γ : PureGaussianCovariance N)
    (d : PhaseSpace N) (x : EuclideanSpace ℝ (Fin N)) :
    ‖gaussianWavefunctionUnphased Γ d x‖ ^ 2 =
      Real.sqrt (Γ.A.det / Real.pi ^ N) *
        Real.exp (-((fun i ↦ x.ofLp i - d.ofLp (Sum.inl i)) ⬝ᵥ
          (Γ.A *ᵥ fun i ↦ x.ofLp i - d.ofLp (Sum.inl i)))) := by
  set u : Fin N → ℝ := fun i ↦ x.ofLp i - d.ofLp (Sum.inl i)
  set p₀ : Fin N → ℝ := fun i ↦ d.ofLp (Sum.inr i)
  have hpos : 0 < Γ.A.det / Real.pi ^ N := div_pos Γ.A_posDef.det_pos (pow_pos Real.pi_pos N)
  simp only [gaussianWavefunctionUnphased, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _), Complex.norm_exp, mul_pow]
  have hpow : ((Γ.A.det / Real.pi ^ N) ^ ((1 : ℝ) / 4)) ^ 2 =
      Real.sqrt (Γ.A.det / Real.pi ^ N) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le, Real.sqrt_eq_rpow]
    norm_num
  rw [hpow, ← Real.exp_nat_mul]
  congr 2
  have hdotA : ((fun i ↦ (u i : ℂ)) ⬝ᵥ (Γ.A.map Complex.ofReal *ᵥ fun i ↦ (u i : ℂ))) =
      ((u ⬝ᵥ (Γ.A *ᵥ u) : ℝ) : ℂ) := by simp [dotProduct, Matrix.mulVec]
  have hdotB : ((fun i ↦ (u i : ℂ)) ⬝ᵥ (Γ.B.map Complex.ofReal *ᵥ fun i ↦ (u i : ℂ))) =
      ((u ⬝ᵥ (Γ.B *ᵥ u) : ℝ) : ℂ) := by simp [dotProduct, Matrix.mulVec]
  have hdotp : ((fun i ↦ (p₀ i : ℂ)) ⬝ᵥ fun i ↦ (u i : ℂ)) = ((p₀ ⬝ᵥ u : ℝ) : ℂ) := by
    simp [dotProduct]
  have hsplit :
      ((fun i ↦ (u i : ℂ)) ⬝ᵥ
        ((Γ.A.map Complex.ofReal + Complex.I • Γ.B.map Complex.ofReal) *ᵥ fun i ↦ (u i : ℂ))) =
      ((u ⬝ᵥ (Γ.A *ᵥ u) : ℝ) : ℂ) + Complex.I * ((u ⬝ᵥ (Γ.B *ᵥ u) : ℝ) : ℂ) := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
      hdotA, hdotB]
  rw [hsplit, hdotp, show -(1 / 2 : ℂ) = (((-(1 / 2 : ℝ)) : ℝ) : ℂ) by push_cast; ring]
  simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma continuous_gaussianWavefunctionUnphased (Γ : PureGaussianCovariance N) (d : PhaseSpace N) :
    Continuous (gaussianWavefunctionUnphased Γ d) := by
  unfold gaussianWavefunctionUnphased
  refine continuous_const.mul (Complex.continuous_exp.comp (Continuous.add ?_ ?_))
  · refine continuous_const.mul ?_
    simp only [dotProduct, Matrix.mulVec]
    refine continuous_sum _ fun i _ ↦ Continuous.mul ?_ ?_
    · exact Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ i).sub continuous_const)
    · refine continuous_sum _ fun j _ ↦ continuous_const.mul
        (Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ j).sub continuous_const))
  · refine continuous_const.mul ?_
    simp only [dotProduct]
    refine continuous_sum _ fun i _ ↦ continuous_const.mul
      (Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ i).sub continuous_const))

lemma memLp_gaussianWavefunctionUnphased (Γ : PureGaussianCovariance N) (d : PhaseSpace N) :
    MemLp (gaussianWavefunctionUnphased Γ d) 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm
    (continuous_gaussianWavefunctionUnphased Γ d).aestronglyMeasurable]
  simp_rw [norm_sq_gaussianWavefunctionUnphased]
  set q₀ : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun i ↦ d.ofLp (Sum.inl i)
  have hshift := (integral_rexp_neg_quad Γ.A_posDef).1.comp_sub_right q₀
  refine hshift.const_mul (Real.sqrt (Γ.A.det / Real.pi ^ N))

/-- Unphased pure Gaussian state in `BosonicSpace N = L²(ℝ^N)`. -/
noncomputable def unphasedGaussianPureState (Γ : PureGaussianCovariance N) (d : PhaseSpace N) :
    BosonicSpace N :=
  (memLp_gaussianWavefunctionUnphased Γ d).toLp (gaussianWavefunctionUnphased Γ d)

lemma norm_unphasedGaussianPureState (Γ : PureGaussianCovariance N) (d : PhaseSpace N) :
    ‖unphasedGaussianPureState Γ d‖ = 1 := by
  have hsq : ‖unphasedGaussianPureState Γ d‖ ^ 2 = 1 := by
    have hinner : ⟪unphasedGaussianPureState Γ d, unphasedGaussianPureState Γ d⟫_ℂ =
        ((‖unphasedGaussianPureState Γ d‖ ^ 2 : ℝ) : ℂ) := by
      simp
    have hre_sq : ‖unphasedGaussianPureState Γ d‖ ^ 2 =
        (⟪unphasedGaussianPureState Γ d, unphasedGaussianPureState Γ d⟫_ℂ).re := by
      rw [hinner, Complex.ofReal_re]
    rw [hre_sq, unphasedGaussianPureState, L2.inner_def]
    have hae : (fun x ↦ ⟪(memLp_gaussianWavefunctionUnphased Γ d).toLp
          (gaussianWavefunctionUnphased Γ d) x,
          (memLp_gaussianWavefunctionUnphased Γ d).toLp
          (gaussianWavefunctionUnphased Γ d) x⟫_ℂ) =ᵐ[volume]
        fun x ↦ ((‖gaussianWavefunctionUnphased Γ d x‖ ^ 2 : ℝ) : ℂ) :=
      (memLp_gaussianWavefunctionUnphased Γ d).coeFn_toLp.mono fun x hx ↦ by
        dsimp only; rw [hx]; simp
    rw [integral_congr_ae hae]
    have hint : Integrable (fun x ↦ ‖gaussianWavefunctionUnphased Γ d x‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm
        (continuous_gaussianWavefunctionUnphased Γ d).aestronglyMeasurable).mp
        (memLp_gaussianWavefunctionUnphased Γ d)
    change (∫ a, Complex.ofRealCLM (‖gaussianWavefunctionUnphased Γ d a‖ ^ 2)).re = 1
    rw [Complex.ofRealCLM.integral_comp_comm hint, Complex.ofRealCLM_apply, Complex.ofReal_re]
    simp_rw [norm_sq_gaussianWavefunctionUnphased]
    rw [integral_const_mul]
    set q₀ : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun i ↦ d.ofLp (Sum.inl i)
    have htr : ∫ x : EuclideanSpace ℝ (Fin N),
        Real.exp (-((fun i ↦ x.ofLp i - d.ofLp (Sum.inl i)) ⬝ᵥ
          (Γ.A *ᵥ fun i ↦ x.ofLp i - d.ofLp (Sum.inl i)))) =
        ∫ x : EuclideanSpace ℝ (Fin N), Real.exp (-(x.ofLp ⬝ᵥ (Γ.A *ᵥ x.ofLp))) :=
      MeasureTheory.integral_sub_right_eq_self
        (fun x : EuclideanSpace ℝ (Fin N) ↦ Real.exp (-(x.ofLp ⬝ᵥ (Γ.A *ᵥ x.ofLp)))) q₀
    rw [htr, (integral_rexp_neg_quad Γ.A_posDef).2,
      ← Real.sqrt_mul (div_nonneg Γ.A_posDef.det_pos.le
      (pow_nonneg Real.pi_pos.le N))]
    have h1 : Γ.A.det / Real.pi ^ N * (Real.pi ^ N / Γ.A.det) = 1 := by
      field_simp [Γ.A_posDef.det_pos.ne', (pow_pos Real.pi_pos N).ne']
    rw [h1, Real.sqrt_one]
  nlinarith [norm_nonneg (unphasedGaussianPureState Γ d)]

/-- The `N`-mode vacuum state `|vac⟩ = |0⟩ ∈ L²(ℝ^N)` (`Γ = I, d = 0`). -/
noncomputable def vacuumState (N : ℕ) : BosonicSpace N :=
  unphasedGaussianPureState (PureGaussianCovariance.vacuum N) 0

/-- Coherent state `|q, p⟩ ∈ L²(ℝ^N)` centered at `m = (q, p) ∈ PhaseSpace N` (`Γ = I`). -/
noncomputable def coherentState (N : ℕ) (m : PhaseSpace N) : BosonicSpace N :=
  unphasedGaussianPureState (PureGaussianCovariance.vacuum N) m

lemma norm_vacuumState (N : ℕ) : ‖vacuumState N‖ = 1 :=
  norm_unphasedGaussianPureState _ _

lemma norm_coherentState (N : ℕ) (m : PhaseSpace N) : ‖coherentState N m‖ = 1 :=
  norm_unphasedGaussianPureState _ _

/-- Exact squared overlap `|⟨coherentState N m, unphasedGaussianPureState Γ d⟩|^2 / (2π)^N`
equals the multivariate Gaussian PDF `𝒩(d, (Γ + I) / 2)` evaluated at `m`, and the overlap is
always strictly nonzero! -/
lemma overlap_coherent_unphasedGaussian (Γ : PureGaussianCovariance N) (d m : PhaseSpace N) :
    ⟪coherentState N m, unphasedGaussianPureState Γ d⟫_ℂ ≠ 0 ∧
    (2 * Real.pi)⁻¹ ^ N * ‖⟪coherentState N m, unphasedGaussianPureState Γ d⟫_ℂ‖ ^ 2 =
      TauCeti.Probability.multivariateGaussianPDFReal d ((1 / 2 : ℝ) • (Γ.mat + 1)) m := by
  -- Express the `L²` inner product as an integral over `ℝ^N`.
  have hinner : ⟪coherentState N m, unphasedGaussianPureState Γ d⟫_ℂ =
      ∫ x : EuclideanSpace ℝ (Fin N),
        starRingEnd ℂ (gaussianWavefunctionUnphased (PureGaussianCovariance.vacuum N) m x) *
          gaussianWavefunctionUnphased Γ d x := by
    rw [coherentState, unphasedGaussianPureState, unphasedGaussianPureState, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards
      [(memLp_gaussianWavefunctionUnphased (PureGaussianCovariance.vacuum N) m).coeFn_toLp,
        (memLp_gaussianWavefunctionUnphased Γ d).coeFn_toLp] with x hx1 hx2
    rw [hx1, hx2, RCLike.inner_apply']
  -- Shift `x ↦ x + q₀` where `q₀ = d_q`.
  set q₀ : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun i ↦ d.ofLp (Sum.inl i)
  set δq : Fin N → ℝ := fun i ↦ m.ofLp (Sum.inl i) - d.ofLp (Sum.inl i)
  set δp : Fin N → ℝ := fun i ↦ m.ofLp (Sum.inr i) - d.ofLp (Sum.inr i)
  set R : Matrix (Fin N) (Fin N) ℝ := 1 + Γ.A
  have hR_pos : R.PosDef := Matrix.PosDef.one.add Γ.A_posDef
  set M : Matrix (Fin N) (Fin N) ℂ := R.map Complex.ofReal + Complex.I • Γ.B.map Complex.ofReal
  set v : Fin N → ℂ := fun i ↦ (δq i : ℂ) - Complex.I * (δp i : ℂ)
  set pre : ℂ :=
    (((1 / Real.pi ^ N) ^ ((1 : ℝ) / 4) : ℝ) : ℂ) *
      (((Γ.A.det / Real.pi ^ N) ^ ((1 : ℝ) / 4) : ℝ) : ℂ) *
      Complex.exp (-(1 / 2 : ℂ) * ((δq ⬝ᵥ δq : ℝ) : ℂ) +
        Complex.I * ((fun i ↦ m.ofLp (Sum.inr i)) ⬝ᵥ δq : ℝ))
  have hshift :
      ∫ x : EuclideanSpace ℝ (Fin N),
        starRingEnd ℂ (gaussianWavefunctionUnphased (PureGaussianCovariance.vacuum N) m x) *
          gaussianWavefunctionUnphased Γ d x =
      pre * ∫ y : EuclideanSpace ℝ (Fin N),
        Complex.exp (-(1 / 2 : ℂ) *
          ((fun i ↦ (y.ofLp i : ℂ)) ⬝ᵥ (M *ᵥ fun i ↦ (y.ofLp i : ℂ))) +
          v ⬝ᵥ fun i ↦ (y.ofLp i : ℂ)) := by
    rw [← MeasureTheory.integral_add_right_eq_self _ q₀, ← integral_const_mul]
    congr 1
    ext y
    simp only [gaussianWavefunctionUnphased, PureGaussianCovariance.vacuum_A,
      PureGaussianCovariance.vacuum_B, Matrix.det_one, map_mul, Complex.conj_ofReal,
      ← Complex.exp_conj, pre]
    have hreord : ∀ a b e1 e2 e3 e4 : ℂ,
        e1 + e2 = e3 + e4 →
        (a * Complex.exp e1) * (b * Complex.exp e2) =
          (a * b * Complex.exp e3) * Complex.exp e4 := by
      intro a b e1 e2 e3 e4 he
      calc (a * Complex.exp e1) * (b * Complex.exp e2)
          = a * b * (Complex.exp e1 * Complex.exp e2) := by ring
        _ = a * b * Complex.exp (e1 + e2) := by rw [← Complex.exp_add]
        _ = a * b * Complex.exp (e3 + e4) := by rw [he]
        _ = (a * b * Complex.exp e3) * Complex.exp e4 := by rw [Complex.exp_add]; ring
    apply hreord
    · -- Match the exponent cleanly via `M = 1 + (A + i B)`!
      have h10 : (1 : Matrix (Fin N) (Fin N) ℝ).map Complex.ofReal +
          Complex.I • (0 : Matrix (Fin N) (Fin N) ℝ).map Complex.ofReal = 1 := by
        ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
      have hM_split : M = 1 + (Γ.A.map Complex.ofReal + Complex.I • Γ.B.map Complex.ofReal) := by
        ext i j; by_cases hij : i = j <;> simp [M, R, hij, add_assoc]
      have hy_sub : ∀ i : Fin N, (y + q₀).ofLp i - d.ofLp (Sum.inl i) = y.ofLp i := fun i ↦ by
        simp [q₀]
      have hy_m : ∀ i : Fin N, (y + q₀).ofLp i - m.ofLp (Sum.inl i) = y.ofLp i - δq i := fun i ↦ by
        simp [q₀, δq]; ring
      rw [h10, Matrix.one_mulVec]
      simp_rw [hy_sub, hy_m]
      conv_rhs => rw [hM_split, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, mul_add]
      set Q : ℂ := -(1 / 2 : ℂ) * ((fun i ↦ (y.ofLp i : ℂ)) ⬝ᵥ
        ((Γ.A.map Complex.ofReal + Complex.I • Γ.B.map Complex.ofReal) *ᵥ fun i ↦ (y.ofLp i : ℂ)))
      have hsingle :
          starRingEnd ℂ (-(1 / 2 : ℂ) * ((fun i ↦ ((y.ofLp i - δq i : ℝ) : ℂ)) ⬝ᵥ
              fun i ↦ ((y.ofLp i - δq i : ℝ) : ℂ)) +
            Complex.I * ((fun i ↦ (m.ofLp (Sum.inr i) : ℂ)) ⬝ᵥ
              fun i ↦ ((y.ofLp i - δq i : ℝ) : ℂ))) +
          Complex.I * ((fun i ↦ (d.ofLp (Sum.inr i) : ℂ)) ⬝ᵥ fun i ↦ (y.ofLp i : ℂ)) =
          (-(1 / 2 : ℂ) * ((δq ⬝ᵥ δq : ℝ) : ℂ) +
            Complex.I * (((fun i ↦ m.ofLp (Sum.inr i)) ⬝ᵥ δq : ℝ) : ℂ)) +
          (-(1 / 2 : ℂ) * ((fun i ↦ (y.ofLp i : ℂ)) ⬝ᵥ fun i ↦ (y.ofLp i : ℂ)) +
            v ⬝ᵥ fun i ↦ (y.ofLp i : ℂ)) := by
        simp only [map_add, map_sub, map_mul, map_neg, map_div₀, map_one, map_ofNat, Complex.conj_I,
          dotProduct, map_sum, Complex.conj_ofReal, Complex.ofReal_sum, Complex.ofReal_mul,
          Complex.ofReal_sub, v, δq, δp, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      linear_combination hsingle
  obtain ⟨hM_unit, _, hI_ne, hI_norm_sq⟩ := complex_gaussian_integral_props hR_pos Γ.B_isHermitian v
  have hpre_ne : pre ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ ?_) (Complex.exp_ne_zero _)
    · exact Complex.ofReal_ne_zero.mpr
        (Real.rpow_pos_of_pos (div_pos one_pos (pow_pos Real.pi_pos N)) _).ne'
    · exact Complex.ofReal_ne_zero.mpr
        (Real.rpow_pos_of_pos (div_pos Γ.A_posDef.det_pos (pow_pos Real.pi_pos N)) _).ne'
  rw [hinner, hshift]
  refine ⟨mul_ne_zero hpre_ne hI_ne, ?_⟩
  -- Compute `(2π)⁻¹ ^ N * ‖pre‖^2 * ‖∫ ...‖^2` and match `multivariateGaussianPDFReal`!
  rw [norm_mul, mul_pow, hI_norm_sq]
  have hnorm_pre_sq : ‖pre‖ ^ 2 =
      Real.sqrt Γ.A.det / Real.pi ^ N * Real.exp (-(δq ⬝ᵥ δq)) := by
    have h1 : 0 < (1 : ℝ) / Real.pi ^ N := div_pos one_pos (pow_pos Real.pi_pos N)
    have h2 : 0 < Γ.A.det / Real.pi ^ N := div_pos Γ.A_posDef.det_pos (pow_pos Real.pi_pos N)
    simp only [pre, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg h1.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg h2.le _), Complex.norm_exp, mul_pow]
    have hp1 : ((1 / Real.pi ^ N) ^ ((1 : ℝ) / 4)) ^ 2 *
        ((Γ.A.det / Real.pi ^ N) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt Γ.A.det / Real.pi ^ N := by
      have ha : ((1 / Real.pi ^ N) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt (1 / Real.pi ^ N) := by
        rw [← Real.rpow_two, ← Real.rpow_mul h1.le, Real.sqrt_eq_rpow]; norm_num
      have hb : ((Γ.A.det / Real.pi ^ N) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt (Γ.A.det / Real.pi ^ N) :=
        by rw [← Real.rpow_two, ← Real.rpow_mul h2.le, Real.sqrt_eq_rpow]; norm_num
      rw [ha, hb, ← Real.sqrt_mul h1.le,
        show (1 / Real.pi ^ N) * (Γ.A.det / Real.pi ^ N) = Γ.A.det / (Real.pi ^ N) ^ 2 by ring,
        Real.sqrt_div Γ.A_posDef.det_pos.le, Real.sqrt_sq (pow_pos Real.pi_pos N).le]
    have hp2 : Real.exp (-(1 / 2 : ℂ) * ((δq ⬝ᵥ δq : ℝ) : ℂ) +
        Complex.I * ((fun i ↦ m.ofLp (Sum.inr i)) ⬝ᵥ δq : ℝ)).re ^ 2 =
        Real.exp (-(δq ⬝ᵥ δq)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      rw [show -(1 / 2 : ℂ) = (((-(1 / 2 : ℝ)) : ℝ) : ℂ) by push_cast; ring, Complex.add_re,
        Complex.re_ofReal_mul, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hp1, hp2]
  rw [hnorm_pre_sq]
  -- Match the real and imaginary parts of `M⁻¹ = X + i Y` to `(Γ + 1)⁻¹`!
  set X : Matrix (Fin N) (Fin N) ℝ := M⁻¹.map Complex.re
  set Y : Matrix (Fin N) (Fin N) ℝ := M⁻¹.map Complex.im
  have hMinv_split : M⁻¹ = X.map Complex.ofReal + Complex.I • Y.map Complex.ofReal := by
    ext i j
    simp only [X, Y, Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
      mul_comm Complex.I, Complex.re_add_im]
  have hMT : Mᵀ = M := by
    have hAT : (1 + Γ.A)ᵀ = 1 + Γ.A := by simp [Γ.A_transpose]
    simp only [M, R, Matrix.transpose_add, Matrix.transpose_smul, ← Matrix.transpose_map, hAT,
      Γ.B_transpose]
  have hMinvT : M⁻¹ᵀ = M⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hMT]
  have hX_sym : Xᵀ = X := by
    ext i j; exact congrArg Complex.re (congrFun (congrFun hMinvT i) j)
  have hY_sym : Yᵀ = Y := by
    ext i j; exact congrArg Complex.im (congrFun (congrFun hMinvT i) j)
  have hM_mul : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hM_unit
  have hRe_eq : (1 + Γ.A) * X - Γ.B * Y = 1 := by
    ext i j
    have h := congrArg Complex.re (congrFun (congrFun hM_mul i) j)
    rw [hMinv_split] at h
    simp only [M, R, Matrix.mul_apply, Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply,
      smul_eq_mul, Complex.re_sum, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul,
      one_mul, add_zero, zero_add, sub_zero, Finset.sum_sub_distrib] at h
    have h1 : ((1 : Matrix (Fin N) (Fin N) ℂ) i j).re = (1 : Matrix (Fin N) (Fin N) ℝ) i j := by
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    rw [h1] at h
    simpa only [Matrix.sub_apply, Matrix.mul_apply, Matrix.add_apply] using h
  have hIm_eq : Γ.B * X + (1 + Γ.A) * Y = 0 := by
    ext i j
    have h := congrArg Complex.im (congrFun (congrFun hM_mul i) j)
    rw [hMinv_split] at h
    simp only [M, R, Matrix.mul_apply, Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply,
      smul_eq_mul, Complex.im_sum, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul,
      one_mul, add_zero, zero_add, sub_zero, Finset.sum_add_distrib] at h
    have h0 : ((1 : Matrix (Fin N) (Fin N) ℂ) i j).im = 0 := by
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    rw [h0] at h
    simpa only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply, add_comm] using h
  have hΓ_inv : (Γ.mat + 1)⁻¹ = Matrix.fromBlocks (1 - X) (-Y) (-Y) X :=
    Γ.inv_mat_add_one_eq_fromBlocks hX_sym hY_sym hRe_eq hIm_eq
  -- Show the quadratic form exponent matches `-⟪m - d, ((1/2)•(Γ + 1))⁻¹ (m - d)⟫ / 2`!
  have hexp_match :
      -(δq ⬝ᵥ δq) + (v ⬝ᵥ (M⁻¹ *ᵥ v)).re =
        -⟪m - d, ((1 / 2 : ℝ) • (Γ.mat + 1))⁻¹.toEuclideanLin (m - d)⟫_ℝ / 2 := by
    have hinv_half : ((1 / 2 : ℝ) • (Γ.mat + 1))⁻¹ = (2 : ℝ) • (Γ.mat + 1)⁻¹ := by
      refine Matrix.inv_eq_left_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      norm_num
      exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr Γ.mat_add_one_posDef.det_pos.ne')
    rw [hinv_half, hΓ_inv]
    have hinner_rhs : ⟪m - d, ((2 : ℝ) • Matrix.fromBlocks (1 - X) (-Y) (-Y) X).toEuclideanLin (m -
      d)⟫_ℝ =
        2 * (δq ⬝ᵥ ((1 - X) *ᵥ δq) - δq ⬝ᵥ (Y *ᵥ δp) - δp ⬝ᵥ (Y *ᵥ δq) + δp ⬝ᵥ (X *ᵥ δp)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.smul_mulVec,
        smul_dotProduct, smul_eq_mul]
      congr 1
      have hmd : (m - d).ofLp = Sum.elim δq δp := by
        ext (i | i) <;> simp [δq, δp]
      have hdot_elim : ∀ a b c d : Fin N → ℝ,
          Sum.elim a b ⬝ᵥ Sum.elim c d = a ⬝ᵥ c + b ⬝ᵥ d := fun _ _ _ _ ↦ by
        simp [dotProduct, Fintype.sum_sum_type]
      rw [hmd, Matrix.fromBlocks_mulVec, dotProduct_comm, hdot_elim]
      simp [dotProduct_add, Matrix.neg_mulVec, dotProduct_neg, sub_eq_add_neg]
      ring
    rw [hinner_rhs]
    have hY_sym_dot : δp ⬝ᵥ (Y *ᵥ δq) = δq ⬝ᵥ (Y *ᵥ δp) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hY_sym, dotProduct_comm]
    have hv_re : (v ⬝ᵥ (M⁻¹ *ᵥ v)).re =
        δq ⬝ᵥ (X *ᵥ δq) - δp ⬝ᵥ (X *ᵥ δp) + 2 * (δq ⬝ᵥ (Y *ᵥ δp)) := by
      rw [hMinv_split]
      have h1 : (v ⬝ᵥ ((X.map Complex.ofReal + Complex.I • Y.map Complex.ofReal) *ᵥ v)).re =
          δq ⬝ᵥ (X *ᵥ δq) - δp ⬝ᵥ (X *ᵥ δp) + δq ⬝ᵥ (Y *ᵥ δp) + δp ⬝ᵥ (Y *ᵥ δq) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply,
          smul_eq_mul, v, Complex.re_sum, Finset.mul_sum]
        have hterm : ∀ i j : Fin N,
            (((δq i : ℂ) - Complex.I * (δp i : ℂ)) *
              (((X i j : ℂ) + Complex.I * (Y i j : ℂ)) *
                ((δq j : ℂ) - Complex.I * (δp j : ℂ)))).re =
              δq i * (X i j * δq j) - δp i * (X i j * δp j) +
                δq i * (Y i j * δp j) + δp i * (Y i j * δq j) := by
          intro i j
          simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
            Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
            Complex.ofReal_im]
          ring
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [h1, hY_sym_dot]
      ring
    rw [hv_re, hY_sym_dot]
    have h1X : δq ⬝ᵥ ((1 - X) *ᵥ δq) = δq ⬝ᵥ δq - δq ⬝ᵥ (X *ᵥ δq) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
    rw [h1X]
    ring
  -- Match the prefactor with `TauCeti.Probability.multivariateGaussianPDFReal`!
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  have hcard : (Fintype.card (Fin N ⊕ Fin N) : ℝ) = 2 * (N : ℝ) := by
    simp [two_mul]
  have hdet_half : ((1 / 2 : ℝ) • (Γ.mat + 1)).det = ((2 : ℝ) ^ (2 * N))⁻¹ * (Γ.mat + 1).det := by
    rw [Matrix.det_smul, Fintype.card_sum, Fintype.card_fin]
    simp only [one_div, inv_pow, two_mul]
  have hΓ1_pos : 0 < (Γ.mat + 1).det := Γ.mat_add_one_posDef.det_pos
  have hM_norm_eq : ‖M.det‖ = Real.sqrt (Γ.A.det * (Γ.mat + 1).det) := by
    rw [← Real.sqrt_sq (norm_nonneg M.det), ← Γ.det_A_mul_det_mat_add_one]
  have hpref_match :
      (2 * Real.pi)⁻¹ ^ N * (Real.sqrt Γ.A.det / Real.pi ^ N) * ((2 * Real.pi) ^ N / ‖M.det‖) =
        (2 * Real.pi) ^ (-(Fintype.card (Fin N ⊕ Fin N) : ℝ) / 2) *
          ((1 / 2 : ℝ) • (Γ.mat + 1)).det ^ (-(1 : ℝ) / 2) := by
    rw [hcard, hdet_half, hM_norm_eq, Real.sqrt_mul Γ.A_posDef.det_pos.le]
    have h2pi_pos : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
    have h2pow_pos : 0 < ((2 : ℝ) ^ (2 * N))⁻¹ :=
      inv_pos.mpr (pow_pos (two_pos : (0 : ℝ) < 2) (2 * N))
    have hp1 : (2 * Real.pi) ^ (-(2 * (N : ℝ)) / 2) = (2 * Real.pi)⁻¹ ^ N := by
      rw [show -(2 * (N : ℝ)) / 2 = -(N : ℝ) by ring, Real.rpow_neg h2pi_pos.le,
        Real.rpow_natCast, inv_pow]
    have hp2 : (((2 : ℝ) ^ (2 * N))⁻¹ * (Γ.mat + 1).det) ^ (-(1 : ℝ) / 2) =
        2 ^ N / Real.sqrt (Γ.mat + 1).det := by
      rw [Real.mul_rpow h2pow_pos.le hΓ1_pos.le,
        show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring,
        Real.rpow_neg h2pow_pos.le, Real.rpow_neg hΓ1_pos.le, ← Real.sqrt_eq_rpow,
        ← Real.sqrt_eq_rpow, Real.sqrt_inv, inv_inv, mul_comm 2 N, pow_mul,
        Real.sqrt_sq (pow_pos (two_pos : (0 : ℝ) < 2) N).le]
      ring
    rw [hp1, hp2]
    have hsqA_ne : Real.sqrt Γ.A.det ≠ 0 := (Real.sqrt_pos.mpr Γ.A_posDef.det_pos).ne'
    have hsqG_ne : Real.sqrt (Γ.mat + 1).det ≠ 0 := (Real.sqrt_pos.mpr hΓ1_pos).ne'
    have hpi_ne : Real.pi ^ N ≠ 0 := (pow_pos Real.pi_pos N).ne'
    have h2pi_ne : (2 * Real.pi) ^ N ≠ 0 := (pow_pos h2pi_pos N).ne'
    rw [inv_pow, mul_pow]
    field_simp [hsqA_ne, hsqG_ne, hpi_ne, h2pi_ne, (pow_pos (two_pos : (0 : ℝ) < 2) N).ne']
  calc (2 * Real.pi)⁻¹ ^ N *
        (Real.sqrt Γ.A.det / Real.pi ^ N * Real.exp (-(δq ⬝ᵥ δq)) *
          ((2 * Real.pi) ^ N / ‖M.det‖ * Real.exp (v ⬝ᵥ (M⁻¹ *ᵥ v)).re))
      = ((2 * Real.pi)⁻¹ ^ N * (Real.sqrt Γ.A.det / Real.pi ^ N) *
          ((2 * Real.pi) ^ N / ‖M.det‖)) *
          (Real.exp (-(δq ⬝ᵥ δq)) * Real.exp (v ⬝ᵥ (M⁻¹ *ᵥ v)).re) := by ring
    _ = (2 * Real.pi) ^ (-(Fintype.card (Fin N ⊕ Fin N) : ℝ) / 2) *
          ((1 / 2 : ℝ) • (Γ.mat + 1)).det ^ (-(1 : ℝ) / 2) *
          Real.exp (-⟪m - d, ((1 / 2 : ℝ) • (Γ.mat + 1))⁻¹.toEuclideanLin (m - d)⟫_ℝ / 2) := by
          rw [hpref_match, ← Real.exp_add, hexp_match]

/-- The canonically phased pure Gaussian state `|ψ_{Γ, d}⟩ ∈ L²(ℝ^N)` satisfying
`⟨vac, ψ_{Γ, d}⟩ > 0` (`main.tex:166, 478-479`). -/
noncomputable def gaussianPureState (Γ : PureGaussianCovariance N) (d : PhaseSpace N) :
    BosonicSpace N :=
  let z : ℂ := ⟪vacuumState N, unphasedGaussianPureState Γ d⟫_ℂ
  (starRingEnd ℂ z / (‖z‖ : ℂ)) • unphasedGaussianPureState Γ d

lemma norm_gaussianPureState (Γ : PureGaussianCovariance N) (d : PhaseSpace N) :
    ‖gaussianPureState Γ d‖ = 1 := by
  have hz : ⟪vacuumState N, unphasedGaussianPureState Γ d⟫_ℂ ≠ 0 :=
    (overlap_coherent_unphasedGaussian Γ d 0).1
  simp only [gaussianPureState, norm_smul, norm_div, RCLike.norm_conj, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hz), one_mul,
    norm_unphasedGaussianPureState]

lemma inner_vacuum_gaussianPureState_pos (Γ : PureGaussianCovariance N) (d : PhaseSpace N) :
    0 < (⟪vacuumState N, gaussianPureState Γ d⟫_ℂ).re ∧
      (⟪vacuumState N, gaussianPureState Γ d⟫_ℂ).im = 0 := by
  set z : ℂ := ⟪vacuumState N, unphasedGaussianPureState Γ d⟫_ℂ
  have hz : z ≠ 0 := (overlap_coherent_unphasedGaussian Γ d 0).1
  have hval : ⟪vacuumState N, gaussianPureState Γ d⟫_ℂ = (‖z‖ : ℂ) := by
    simp only [gaussianPureState, inner_smul_right]
    change starRingEnd ℂ z / (‖z‖ : ℂ) * z = (‖z‖ : ℂ)
    rw [div_mul_eq_mul_div, Complex.conj_mul', ← Complex.ofReal_pow, sq, Complex.ofReal_mul,
      mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))]
  rw [hval]
  exact ⟨norm_pos_iff.mpr hz, Complex.ofReal_im _⟩

lemma gaussianPureState_vacuum (N : ℕ) :
    gaussianPureState (PureGaussianCovariance.vacuum N) 0 = vacuumState N := by
  have h1 : ⟪vacuumState N, vacuumState N⟫_ℂ = 1 := by
    simp [inner_self_eq_norm_sq_to_K, norm_vacuumState]
  change (starRingEnd ℂ ⟪vacuumState N, vacuumState N⟫_ℂ /
      (‖⟪vacuumState N, vacuumState N⟫_ℂ‖ : ℂ)) • vacuumState N = vacuumState N
  rw [h1]
  simp

lemma phaseSpacePairMap_apply (N : ℕ) (q p : EuclideanSpace ℝ (Fin N)) :
    phaseSpacePairMap N (q, p) = WithLp.toLp 2 (Sum.elim q.ofLp p.ofLp) := by rfl

lemma coherentState_eq_toLp (N : ℕ) (m : PhaseSpace N) :
    coherentState N m =
      (memLp_gaussianWavefunctionUnphased (PureGaussianCovariance.vacuum N) m).toLp
        (gaussianWavefunctionUnphased (PureGaussianCovariance.vacuum N) m) := by rfl

lemma gaussianWavefunctionUnphased_vacuum (N : ℕ) (m : PhaseSpace N)
    (x : EuclideanSpace ℝ (Fin N)) :
    gaussianWavefunctionUnphased (PureGaussianCovariance.vacuum N) m x =
      (((1 / Real.pi ^ N) ^ ((1 : ℝ) / 4) : ℝ) : ℂ) *
        Complex.exp (-(1 / 2 : ℂ) *
          ((fun i ↦ ((x.ofLp i - m.ofLp (Sum.inl i) : ℝ) : ℂ)) ⬝ᵥ
            fun i ↦ ((x.ofLp i - m.ofLp (Sum.inl i) : ℝ) : ℂ)) +
          Complex.I *
            ((fun i ↦ (m.ofLp (Sum.inr i) : ℂ)) ⬝ᵥ
              fun i ↦ ((x.ofLp i - m.ofLp (Sum.inl i) : ℝ) : ℂ))) := by
  have h10 : (1 : Matrix (Fin N) (Fin N) ℝ).map Complex.ofReal +
      Complex.I • (0 : Matrix (Fin N) (Fin N) ℝ).map Complex.ofReal = 1 := by
    ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  simp only [gaussianWavefunctionUnphased, PureGaussianCovariance.vacuum_A,
    PureGaussianCovariance.vacuum_B, Matrix.det_one, h10, Matrix.one_mulVec]

lemma norm_inner_coherentState_gaussianPureState (Γ : PureGaussianCovariance N)
    (d m : PhaseSpace N) :
    ‖⟪coherentState N m, gaussianPureState Γ d⟫_ℂ‖ =
      ‖⟪coherentState N m, unphasedGaussianPureState Γ d⟫_ℂ‖ := by
  have hz : ⟪vacuumState N, unphasedGaussianPureState Γ d⟫_ℂ ≠ 0 :=
    (overlap_coherent_unphasedGaussian Γ d 0).1
  simp only [gaussianPureState, inner_smul_right, norm_mul, norm_div, RCLike.norm_conj,
    Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr hz), one_mul]

/-- Every canonically phased coherent state has nonzero inner product with every pure Gaussian
state (`main.tex:166`). -/
lemma inner_gaussianPureState_vacuum_ne_zero (d₀ : PhaseSpace N)
    (Γ : PureGaussianCovariance N) (d : PhaseSpace N) :
    ⟪gaussianPureState (PureGaussianCovariance.vacuum N) d₀, gaussianPureState Γ d⟫_ℂ ≠ 0 := by
  have h0 : ⟪vacuumState N, unphasedGaussianPureState (PureGaussianCovariance.vacuum N) d₀⟫_ℂ ≠ 0 :=
    (overlap_coherent_unphasedGaussian (PureGaussianCovariance.vacuum N) d₀ 0).1
  have h1 : ⟪vacuumState N, unphasedGaussianPureState Γ d⟫_ℂ ≠ 0 :=
    (overlap_coherent_unphasedGaussian Γ d 0).1
  have hov : ⟪unphasedGaussianPureState (PureGaussianCovariance.vacuum N) d₀,
      unphasedGaussianPureState Γ d⟫_ℂ ≠ 0 :=
    (overlap_coherent_unphasedGaussian Γ d d₀).1
  have hc0 : starRingEnd ℂ (starRingEnd ℂ
      ⟪vacuumState N, unphasedGaussianPureState (PureGaussianCovariance.vacuum N) d₀⟫_ℂ /
      (‖⟪vacuumState N, unphasedGaussianPureState (PureGaussianCovariance.vacuum N) d₀⟫_ℂ‖ : ℂ)) ≠
      0 :=
    (map_ne_zero_iff _ (RingHom.injective _)).mpr
      (div_ne_zero ((map_ne_zero_iff _ (RingHom.injective _)).mpr h0)
        (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)))
  have hc1 : starRingEnd ℂ ⟪vacuumState N, unphasedGaussianPureState Γ d⟫_ℂ /
      (‖⟪vacuumState N, unphasedGaussianPureState Γ d⟫_ℂ‖ : ℂ) ≠ 0 :=
    div_ne_zero ((map_ne_zero_iff _ (RingHom.injective _)).mpr h1)
      (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h1))
  dsimp only [gaussianPureState]
  rw [inner_smul_left, inner_smul_right]
  exact mul_ne_zero hc0 (mul_ne_zero hc1 hov)

end PureGaussianStates

end Papers.arxiv_2501_17071
