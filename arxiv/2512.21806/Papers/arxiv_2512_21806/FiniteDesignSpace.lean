module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas P. Wiens, "Minimum Variance Designs
   With Constrained Maximum Bias", arXiv:2512.21806 (v6), https://arxiv.org/abs/2512.21806.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2512_21806.BoundedLossDesigns
public import Papers.arxiv_2512_21806.MinimaxDesign

/-!
# Finite Design Spaces, Spectral Formulas, and Implementable Designs

This module formalizes the finite-design-space framework of Section 4 (`\label{section: examples}`)
of Douglas P. Wiens, *Minimum Variance Designs With Constrained Maximum Bias*
(`arXiv:2512.21806v6`).

## Main declarations

* `Papers.«arxiv-2512.21806».IsSimplexWeights`,
  `Papers.«arxiv-2512.21806».discreteSimplexMeasure`: Probability weights on a finite design
  space $\mathcal{X} = \{\boldsymbol{x}_1, \dots, \boldsymbol{x}_N\}$ and the associated
  probability measure.
* `Papers.«arxiv-2512.21806».rMat`, `Papers.«arxiv-2512.21806».sMat`,
  `Papers.«arxiv-2512.21806».uMat`: The orthonormal-basis matrices
  $\boldsymbol{R}(\xi) = \boldsymbol{Q}'\boldsymbol{D}(\xi)\boldsymbol{Q}$,
  $\boldsymbol{S}(\xi) = \boldsymbol{Q}'\boldsymbol{D}^2(\xi)\boldsymbol{Q}$, and
  $\boldsymbol{U}(\xi) = \boldsymbol{R}^{-1}(\xi)\boldsymbol{S}(\xi)\boldsymbol{R}^{-1}(\xi)$.
* `Papers.«arxiv-2512.21806».finite_varLoss_eq_trace_rMat_inv`:
  Proof that $\mathrm{VAR}(\xi) = \mathrm{tr}(\boldsymbol{R}(\xi)^{-1})$.
* `Papers.«arxiv-2512.21806».maxEigenvalue`,
  `Papers.«arxiv-2512.21806».finite_maxBiasLoss_eq_maxEigenvalue_uMat`:
  Proof that $\mathrm{MAXBIAS}(\xi) = \mathrm{ch}_{\max}(\boldsymbol{U}(\xi))$.
* `Papers.«arxiv-2512.21806».cmb`: Coefficient of maximum bias
  $\mathrm{CMB}(\nu) = \sqrt{b^2(\nu) / s^2(\nu)}$.
* `Papers.«arxiv-2512.21806».ExactDesign`, `Papers.«arxiv-2512.21806».ceilExcess`,
  `Papers.«arxiv-2512.21806».ceilExcess_add_eq`, `Papers.«arxiv-2512.21806».IsSampleSizeMonotone`,
  `Papers.«arxiv-2512.21806».no_exact_uniform_of_not_dvd`: Exact integer-allocation designs,
  ceiling-round-up excess, and Pukelsheim–Rieder sample-size monotonicity.

## Source correspondence

From `boundedloss.tex` (`arXiv:2512.21806v6`):

* `\label{section: examples}` (lines 419–443): `IsSimplexWeights`, `discreteSimplexMeasure`,
  `rMat`, `sMat`, `uMat`, `finite_varLoss_eq_trace_rMat_inv`, `maxEigenvalue`,
  `finite_maxBiasLoss_eq_maxEigenvalue_uMat`.
* `\label{section: examples}` (lines 456–460): `cmb`.
* `\label{section: examples}` (lines 515–540): `ExactDesign`, `ceilExcess`,
  `ceilExcess_add_eq`, `IsSampleSizeMonotone`, `isSampleSizeMonotone_le`,
  `existsUnique_step_of_isSampleSizeMonotone`, `no_exact_uniform_of_not_dvd`.
-/

public section

open scoped BigOperators Matrix
open MeasureTheory

namespace Papers.arxiv_2512_21806

private lemma mulVec_mul_eq {m n k : Type*} [Fintype n] [Fintype k]
    (A : Matrix m n ℝ) (B : Matrix n k ℝ) (v : k → ℝ) :
    (A * B) *ᵥ v = A *ᵥ (B *ᵥ v) := by
  ext i
  simp only [Matrix.mulVec, Matrix.mul_apply, dotProduct]
  calc
    ∑ j, (∑ l, A i l * B l j) * v j = ∑ j, ∑ l, A i l * (B l j * v j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    _ = ∑ l, ∑ j, A i l * (B l j * v j) := Finset.sum_comm
    _ = ∑ l, A i l * ∑ j, B l j * v j :=
      Finset.sum_congr rfl fun l _ ↦ (Finset.mul_sum _ _ _).symm

private lemma dotProduct_mulVec_transpose {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (v : m → ℝ) (w : n → ℝ) :
    (Aᵀ *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (A *ᵥ w) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply]
  calc
    ∑ j, (∑ i, A i j * v i) * w j = ∑ j, ∑ i, v i * (A i j * w j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ i, ∑ j, v i * (A i j * w j) := Finset.sum_comm
    _ = ∑ i, v i * ∑ j, A i j * w j :=
      Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm

private lemma dotProduct_cauchy_schwarz {m : Type*} (u v : m → ℝ) [Fintype m] :
    (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  simpa only [dotProduct, sq] using h

section FiniteSpaceMatrices

variable {N p : ℕ}

/-- Probability weights $\xi = (\xi_1, \dots, \xi_N)$ on the simplex
$\mathcal{S} = \{\xi_i \ge 0,\; \sum_{i=1}^N \xi_i = 1\}$. -/
@[expose] def IsSimplexWeights (ξ : Fin N → ℝ) : Prop :=
  (∀ i : Fin N, 0 ≤ ξ i) ∧ ∑ i : Fin N, ξ i = 1

theorem isSimplexWeights_def (ξ : Fin N → ℝ) :
    IsSimplexWeights ξ ↔ (∀ i : Fin N, 0 ≤ ξ i) ∧ ∑ i : Fin N, ξ i = 1 := Iff.rfl

/-- The discrete measure $\sum_{i=1}^N \xi_i \delta_i$ on `Fin N` associated to weights `ξ`. -/
@[expose] noncomputable def discreteSimplexMeasure (ξ : Fin N → ℝ) : Measure (Fin N) :=
  ∑ i : Fin N, ENNReal.ofReal (ξ i) • Measure.dirac i

theorem discreteSimplexMeasure_def (ξ : Fin N → ℝ) :
    discreteSimplexMeasure ξ = ∑ i : Fin N, ENNReal.ofReal (ξ i) • Measure.dirac i := rfl

lemma integral_discreteSimplexMeasure {ξ : Fin N → ℝ} (hξ : ∀ i, 0 ≤ ξ i) (g : Fin N → ℝ) :
    ∫ i, g i ∂discreteSimplexMeasure ξ = ∑ i : Fin N, ξ i * g i := by
  rw [discreteSimplexMeasure, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hξ i), smul_eq_mul]
  · intro i _
    exact (integrable_dirac (by simp : ‖g i‖ₑ < ⊤)).smul_measure ENNReal.ofReal_ne_top

lemma integral_count_fin (g : Fin N → ℝ) :
    ∫ i, g i ∂(Measure.count : Measure (Fin N)) = ∑ i : Fin N, g i := by
  rw [integral_fintype Integrable.of_finite]
  simp

/-- The matrix $\boldsymbol{R}(\xi) = \boldsymbol{Q}'\boldsymbol{D}(\xi)\boldsymbol{Q}$ where
$\boldsymbol{D}(\xi) = \mathrm{diag}(\xi_1, \dots, \xi_N)$. -/
@[expose] noncomputable def rMat (Q : Matrix (Fin N) (Fin p) ℝ) (ξ : Fin N → ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  Qᵀ * Matrix.diagonal ξ * Q

theorem rMat_def (Q : Matrix (Fin N) (Fin p) ℝ) (ξ : Fin N → ℝ) :
    rMat Q ξ = Qᵀ * Matrix.diagonal ξ * Q := rfl

/-- The matrix $\boldsymbol{S}(\xi) = \boldsymbol{Q}'\boldsymbol{D}^2(\xi)\boldsymbol{Q}$. -/
@[expose] noncomputable def sMat (Q : Matrix (Fin N) (Fin p) ℝ) (ξ : Fin N → ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  Qᵀ * (Matrix.diagonal ξ * Matrix.diagonal ξ) * Q

theorem sMat_def (Q : Matrix (Fin N) (Fin p) ℝ) (ξ : Fin N → ℝ) :
    sMat Q ξ = Qᵀ * (Matrix.diagonal ξ * Matrix.diagonal ξ) * Q := rfl

/-- The matrix
$\boldsymbol{U}(\xi) = \boldsymbol{R}^{-1}(\xi)\boldsymbol{S}(\xi)\boldsymbol{R}^{-1}(\xi)$. -/
@[expose] noncomputable def uMat (Q : Matrix (Fin N) (Fin p) ℝ) (ξ : Fin N → ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  (rMat Q ξ)⁻¹ * sMat Q ξ * (rMat Q ξ)⁻¹

theorem uMat_def (Q : Matrix (Fin N) (Fin p) ℝ) (ξ : Fin N → ℝ) :
    uMat Q ξ = (rMat Q ξ)⁻¹ * sMat Q ξ * (rMat Q ξ)⁻¹ := rfl

theorem rMat_transpose (Q : Matrix (Fin N) (Fin p) ℝ) (ξ : Fin N → ℝ) :
    (rMat Q ξ)ᵀ = rMat Q ξ := by
  simp [rMat, Matrix.mul_assoc]

theorem sMat_transpose (Q : Matrix (Fin N) (Fin p) ℝ) (ξ : Fin N → ℝ) :
    (sMat Q ξ)ᵀ = sMat Q ξ := by
  simp [sMat, Matrix.mul_assoc]

theorem uMat_transpose (Q : Matrix (Fin N) (Fin p) ℝ) (ξ : Fin N → ℝ) :
    (uMat Q ξ)ᵀ = uMat Q ξ := by
  simp only [uMat, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, rMat_transpose,
    sMat_transpose, Matrix.mul_assoc]

theorem uMat_isHermitian (Q : Matrix (Fin N) (Fin p) ℝ) (ξ : Fin N → ℝ) :
    (uMat Q ξ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact uMat_transpose Q ξ

lemma bgInfoMatrix_count_eq (f : Fin N → Fin p → ℝ)
    (Q : Matrix (Fin N) (Fin p) ℝ) (C : Matrix (Fin p) (Fin p) ℝ)
    (hQ : Qᵀ * Q = 1) (hF : ∀ i j, f i j = (Q * C) i j) :
    bgInfoMatrix Measure.count f = Cᵀ * C := by
  have hFeq : Matrix.of f = Q * C := by ext i j; exact hF i j
  have h1 : bgInfoMatrix Measure.count f = (Matrix.of f)ᵀ * Matrix.of f := by
    ext j k
    rw [bgInfoMatrix_apply, integral_count_fin]
    simp [Matrix.mul_apply]
  rw [h1, hFeq, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ Q C, hQ,
    Matrix.one_mul]

lemma designInfoMatrix_simplex_eq (f : Fin N → Fin p → ℝ)
    (Q : Matrix (Fin N) (Fin p) ℝ) (C : Matrix (Fin p) (Fin p) ℝ)
    (hF : ∀ i j, f i j = (Q * C) i j) {ξ : Fin N → ℝ} (hξ : ∀ i, 0 ≤ ξ i) :
    designInfoMatrix (discreteSimplexMeasure ξ) f = Cᵀ * rMat Q ξ * C := by
  have hFeq : Matrix.of f = Q * C := by ext i j; exact hF i j
  have h1 : designInfoMatrix (discreteSimplexMeasure ξ) f =
      (Matrix.of f)ᵀ * Matrix.diagonal ξ * Matrix.of f := by
    ext j k
    rw [designInfoMatrix_apply, integral_discreteSimplexMeasure hξ]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.diagonal_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp; ring
    · intro l _ hli; simp [hli]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [h1, hFeq, Matrix.transpose_mul, rMat]
  simp [Matrix.mul_assoc]

/-- **Variance formula on a finite design space (`\label{section: examples}`, line 438)**:
when $\boldsymbol{Q}'\boldsymbol{Q} = \boldsymbol{I}_p$ and
$\boldsymbol{F} = \boldsymbol{Q}\boldsymbol{C}$ with $\boldsymbol{C}$ and $\boldsymbol{R}(\xi)$
invertible, $\mathrm{VAR}(\xi) = \mathrm{tr}(\boldsymbol{R}(\xi)^{-1})$. -/
theorem finite_varLoss_eq_trace_rMat_inv (f : Fin N → Fin p → ℝ)
    (Q : Matrix (Fin N) (Fin p) ℝ) (C : Matrix (Fin p) (Fin p) ℝ)
    (hQ : Qᵀ * Q = 1) (hF : ∀ i j, f i j = (Q * C) i j) (hC : IsUnit C.det)
    {ξ : Fin N → ℝ} (hξ : ∀ i, 0 ≤ ξ i) (hR : IsUnit (rMat Q ξ).det) :
    varLoss Measure.count (discreteSimplexMeasure ξ) f = Matrix.trace (rMat Q ξ)⁻¹ := by
  rw [varLoss_def]
  rw [bgInfoMatrix_count_eq f Q C hQ hF, designInfoMatrix_simplex_eq f Q C hF hξ]
  have hCu : IsUnit C := (Matrix.isUnit_iff_isUnit_det C).mpr hC
  have hCtu : IsUnit Cᵀ := (Matrix.isUnit_iff_isUnit_det Cᵀ).mpr (by simpa using hC)
  have hRu : IsUnit (rMat Q ξ) := (Matrix.isUnit_iff_isUnit_det _).mpr hR
  have hinv : (Cᵀ * rMat Q ξ * C)⁻¹ = C⁻¹ * (rMat Q ξ)⁻¹ * Cᵀ⁻¹ := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc]
  rw [hinv]
  have hprod : (Cᵀ * C) * (C⁻¹ * (rMat Q ξ)⁻¹ * Cᵀ⁻¹) = Cᵀ * ((rMat Q ξ)⁻¹ * Cᵀ⁻¹) := by
    calc
      (Cᵀ * C) * (C⁻¹ * (rMat Q ξ)⁻¹ * Cᵀ⁻¹) =
          Cᵀ * (C * C⁻¹) * ((rMat Q ξ)⁻¹ * Cᵀ⁻¹) := by simp [Matrix.mul_assoc]
      _ = Cᵀ * ((rMat Q ξ)⁻¹ * Cᵀ⁻¹) := by
          rw [Matrix.mul_nonsing_inv C hC, Matrix.mul_one]
  rw [hprod, Matrix.trace_mul_comm Cᵀ ((rMat Q ξ)⁻¹ * Cᵀ⁻¹), Matrix.mul_assoc,
    Matrix.nonsing_inv_mul Cᵀ (by simpa using hC), Matrix.mul_one]

/-- The maximum eigenvalue $\mathrm{ch}_{\max}(\boldsymbol{U})$ of a real symmetric
$p \times p$ matrix ($p \ge 1$). -/
@[expose] noncomputable def maxEigenvalue [NeZero p] {U : Matrix (Fin p) (Fin p) ℝ}
    (hU : U.IsHermitian) : ℝ :=
  Finset.sup' Finset.univ Finset.univ_nonempty hU.eigenvalues

theorem maxEigenvalue_def [NeZero p] {U : Matrix (Fin p) (Fin p) ℝ} (hU : U.IsHermitian) :
    maxEigenvalue hU = Finset.sup' Finset.univ Finset.univ_nonempty hU.eigenvalues := rfl

private lemma dotProduct_mulVec_le_maxEigenvalue [NeZero p] {U : Matrix (Fin p) (Fin p) ℝ}
    (hU : U.IsHermitian) (w : Fin p → ℝ) :
    w ⬝ᵥ (U *ᵥ w) ≤ maxEigenvalue hU * (w ⬝ᵥ w) := by
  let b := hU.eigenvectorBasis
  let x : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 w
  have hx_norm : ∑ i : Fin p, b.repr x i ^ 2 = w ⬝ᵥ w := by
    have h1 : ‖b.repr x‖ ^ 2 = ‖x‖ ^ 2 := by rw [b.repr.norm_map x]
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2] at h1
    simpa [x, dotProduct, sq, Real.norm_eq_abs] using h1
  have hquad : w ⬝ᵥ (U *ᵥ w) = ∑ i : Fin p, hU.eigenvalues i * b.repr x i ^ 2 := by
    have hx_sum : x = ∑ i : Fin p, b.repr x i • b i := (b.sum_repr x).symm
    have hmul : U *ᵥ w = ∑ i : Fin p, (b.repr x i * hU.eigenvalues i) • (b i : Fin p → ℝ) := by
      have hmul_x : U *ᵥ x.ofLp = ∑ i : Fin p, b.repr x i • (U *ᵥ (b i : Fin p → ℝ)) := by
        calc
          U *ᵥ x.ofLp = U *ᵥ (∑ i : Fin p, b.repr x i • (b i : Fin p → ℝ)) := by
            congr 1
            simpa using congrArg WithLp.ofLp hx_sum
          _ = ∑ i : Fin p, b.repr x i • (U *ᵥ (b i : Fin p → ℝ)) := by
            simp [Matrix.mulVec_sum, Matrix.mulVec_smul]
      have heig : ∀ i : Fin p, U *ᵥ (b i : Fin p → ℝ) =
          hU.eigenvalues i • (b i : Fin p → ℝ) := by
        intro i
        simpa using hU.mulVec_eigenvectorBasis i
      rw [hmul_x]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [heig i, smul_smul, mul_comm]
    calc
      w ⬝ᵥ (U *ᵥ w) = (∑ i : Fin p, b.repr x i • (b i : Fin p → ℝ)) ⬝ᵥ
          (∑ j : Fin p, (b.repr x j * hU.eigenvalues j) • (b j : Fin p → ℝ)) := by
        rw [hmul]
        congr 1
        simpa using congrArg WithLp.ofLp hx_sum
      _ = ∑ i : Fin p, ∑ j : Fin p,
            (b.repr x i * (b.repr x j * hU.eigenvalues j)) *
              ((b i : Fin p → ℝ) ⬝ᵥ (b j : Fin p → ℝ)) := by
        simp only [sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [dotProduct_comm]
        ring
      _ = ∑ i : Fin p, hU.eigenvalues i * b.repr x i ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single i]
        · have horth : (b i : Fin p → ℝ) ⬝ᵥ (b i : Fin p → ℝ) = 1 := by
            have h1 := congrArg (· ^ 2) (b.orthonormal.1 i)
            rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct] at h1
            simpa using h1
          rw [horth]; ring
        · intro j _ hji
          have horth : (b i : Fin p → ℝ) ⬝ᵥ (b j : Fin p → ℝ) = 0 := by
            have := b.orthonormal.2 hji
            simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using this
          rw [horth, mul_zero]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [hquad, ← hx_norm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact mul_le_mul_of_nonneg_right
    (Finset.le_sup' hU.eigenvalues (Finset.mem_univ i)) (sq_nonneg _)

private lemma exists_unit_dotProduct_mulVec_eq_maxEigenvalue [NeZero p]
    {U : Matrix (Fin p) (Fin p) ℝ} (hU : U.IsHermitian) :
    ∃ w : Fin p → ℝ, w ⬝ᵥ w = 1 ∧ w ⬝ᵥ (U *ᵥ w) = maxEigenvalue hU := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty hU.eigenvalues
  let w : Fin p → ℝ := hU.eigenvectorBasis i₀
  refine ⟨w, ?_, ?_⟩
  · have h1 := congrArg (· ^ 2) (hU.eigenvectorBasis.orthonormal.1 i₀)
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct] at h1
    simpa [w] using h1
  · unfold maxEigenvalue
    rw [hi₀, hU.eigenvalues_eq i₀]
    simp [w]

/-- **Maximum bias formula on a finite design space (`\label{section: examples}`, line 439)**:
when $\boldsymbol{Q}'\boldsymbol{Q} = \boldsymbol{I}_p$,
$\boldsymbol{F} = \boldsymbol{Q}\boldsymbol{C}$ with $\boldsymbol{C}$ and $\boldsymbol{R}(\xi)$
invertible, $p \ge 1$, and the normalized misspecification class $\Psi_0$ is nonempty,
$\mathrm{MAXBIAS}(\xi) = \mathrm{ch}_{\max}(\boldsymbol{U}(\xi))$. -/
theorem finite_maxBiasLoss_eq_maxEigenvalue_uMat [NeZero p] (f : Fin N → Fin p → ℝ)
    (Q : Matrix (Fin N) (Fin p) ℝ) (C : Matrix (Fin p) (Fin p) ℝ)
    (hQ : Qᵀ * Q = 1) (hF : ∀ i j, f i j = (Q * C) i j) (hC : IsUnit C.det)
    {ξ : Fin N → ℝ} (hξ : ∀ i, 0 ≤ ξ i) (hR : IsUnit (rMat Q ξ).det)
    (hne : ∃ ψ₀, IsUnitMisspec Measure.count f ψ₀) :
    maxBiasLoss Measure.count (discreteSimplexMeasure ξ) f =
      maxEigenvalue (uMat_isHermitian Q ξ) := by
  let B : Matrix (Fin p) (Fin N) ℝ := (rMat Q ξ)⁻¹ * Qᵀ * Matrix.diagonal ξ
  have hBBt : B * Bᵀ = uMat Q ξ := by
    have hRinvT : (rMat Q ξ)⁻¹ᵀ = (rMat Q ξ)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, rMat_transpose]
    dsimp [B, uMat, sMat]
    simp only [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.transpose_transpose,
      hRinvT, Matrix.mul_assoc]
  have hBQ : B * Q = 1 := by
    dsimp [B]
    have hassoc : (rMat Q ξ)⁻¹ * Qᵀ * Matrix.diagonal ξ * Q = (rMat Q ξ)⁻¹ * rMat Q ξ := by
      dsimp [rMat]; simp [Matrix.mul_assoc]
    rw [hassoc, Matrix.nonsing_inv_mul _ hR]
  have hCu : IsUnit C := (Matrix.isUnit_iff_isUnit_det C).mpr hC
  have hCtu : IsUnit Cᵀ := (Matrix.isUnit_iff_isUnit_det Cᵀ).mpr (by simpa using hC)
  have hunit_iff : ∀ ψ₀ : Fin N → ℝ,
      IsUnitMisspec Measure.count f ψ₀ ↔ Qᵀ *ᵥ ψ₀ = 0 ∧ ψ₀ ⬝ᵥ ψ₀ = 1 := by
    intro ψ₀
    rw [isUnitMisspec_def]
    have horth_iff : (∀ j, ∫ x, f x j * ψ₀ x ∂Measure.count = 0) ↔ Qᵀ *ᵥ ψ₀ = 0 := by
      have hFmul : (fun j ↦ ∫ x, f x j * ψ₀ x ∂Measure.count) = Cᵀ *ᵥ (Qᵀ *ᵥ ψ₀) := by
        ext j
        rw [integral_count_fin]
        simp only [Matrix.mulVec, dotProduct, hF, Matrix.mul_apply, Matrix.transpose_apply]
        calc
          ∑ x, (∑ k, Q x k * C k j) * ψ₀ x = ∑ x, ∑ k, C k j * (Q x k * ψ₀ x) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
          _ = ∑ k, ∑ x, C k j * (Q x k * ψ₀ x) := Finset.sum_comm
          _ = ∑ k, C k j * ∑ x, Q x k * ψ₀ x :=
            Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
      rw [show (∀ j, ∫ x, f x j * ψ₀ x ∂Measure.count = 0) ↔
          (fun j ↦ ∫ x, f x j * ψ₀ x ∂Measure.count) = 0 from
          ⟨fun h ↦ funext h, fun h j ↦ congrFun h j⟩, hFmul]
      refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Matrix.mulVec_zero]⟩
      calc
        Qᵀ *ᵥ ψ₀ = (Cᵀ⁻¹ * Cᵀ) *ᵥ (Qᵀ *ᵥ ψ₀) := by
          rw [Matrix.nonsing_inv_mul Cᵀ (by simpa using hC), Matrix.one_mulVec]
        _ = Cᵀ⁻¹ *ᵥ (Cᵀ *ᵥ (Qᵀ *ᵥ ψ₀)) := mulVec_mul_eq _ _ _
        _ = 0 := by rw [h, Matrix.mulVec_zero]
    have hnorm_iff : (∫ x, ψ₀ x ^ 2 ∂Measure.count = 1) ↔ ψ₀ ⬝ᵥ ψ₀ = 1 := by
      rw [integral_count_fin]
      simp [dotProduct, sq]
    exact and_congr horth_iff hnorm_iff
  have hcond_eq : ∀ ψ₀ : Fin N → ℝ,
      condBias Measure.count (discreteSimplexMeasure ξ) f ψ₀ =
        (B *ᵥ ψ₀) ⬝ᵥ (B *ᵥ ψ₀) + 1 := by
    intro ψ₀
    rw [condBias_def]
    congr 1
    rw [bgInfoMatrix_count_eq f Q C hQ hF, designInfoMatrix_simplex_eq f Q C hF hξ]
    have hinv : (Cᵀ * rMat Q ξ * C)⁻¹ = C⁻¹ * (rMat Q ξ)⁻¹ * Cᵀ⁻¹ := by
      rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc]
    have hbias : designBiasVec (discreteSimplexMeasure ξ) f ψ₀ =
        Cᵀ *ᵥ (Qᵀ *ᵥ (Matrix.diagonal ξ *ᵥ ψ₀)) := by
      ext j
      rw [designBiasVec_apply, integral_discreteSimplexMeasure hξ]
      simp only [Matrix.mulVec, dotProduct, hF, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.diagonal_apply]
      calc
        ∑ x, ξ x * ((∑ k, Q x k * C k j) * ψ₀ x) =
            ∑ x, ∑ k, C k j * (Q x k * (ξ x * ψ₀ x)) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
        _ = ∑ k, ∑ x, C k j * (Q x k * (ξ x * ψ₀ x)) := Finset.sum_comm
        _ = ∑ k, C k j * ∑ x, Q x k * ∑ i, (if x = i then ξ x else 0) * ψ₀ i := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun x _ ↦ by simp
    have hstep1 : (Cᵀ * rMat Q ξ * C)⁻¹ *ᵥ designBiasVec (discreteSimplexMeasure ξ) f ψ₀ =
        C⁻¹ *ᵥ (B *ᵥ ψ₀) := by
      rw [hinv, hbias]
      calc
        (C⁻¹ * (rMat Q ξ)⁻¹ * Cᵀ⁻¹) *ᵥ (Cᵀ *ᵥ (Qᵀ *ᵥ (Matrix.diagonal ξ *ᵥ ψ₀))) =
            ((C⁻¹ * (rMat Q ξ)⁻¹ * Cᵀ⁻¹) * Cᵀ) *ᵥ (Qᵀ *ᵥ (Matrix.diagonal ξ *ᵥ ψ₀)) :=
          (mulVec_mul_eq _ _ _).symm
        _ = (C⁻¹ * (rMat Q ξ)⁻¹) *ᵥ (Qᵀ *ᵥ (Matrix.diagonal ξ *ᵥ ψ₀)) := by
          rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul Cᵀ (by simpa using hC), Matrix.mul_one]
        _ = C⁻¹ *ᵥ (B *ᵥ ψ₀) := by
          dsimp [B]
          rw [mulVec_mul_eq, mulVec_mul_eq, mulVec_mul_eq]
    rw [hstep1]
    have hstep2 : (Cᵀ * C) *ᵥ (C⁻¹ *ᵥ (B *ᵥ ψ₀)) = Cᵀ *ᵥ (B *ᵥ ψ₀) := by
      rw [← mulVec_mul_eq, Matrix.mul_assoc Cᵀ C C⁻¹,
        Matrix.mul_nonsing_inv C hC, Matrix.mul_one]
    rw [hstep2]
    have hstep3 : (Cᵀ * rMat Q ξ * C)⁻¹ *ᵥ (Cᵀ *ᵥ (B *ᵥ ψ₀)) =
        C⁻¹ *ᵥ ((rMat Q ξ)⁻¹ *ᵥ (B *ᵥ ψ₀)) := by
      rw [hinv]
      calc
        (C⁻¹ * (rMat Q ξ)⁻¹ * Cᵀ⁻¹) *ᵥ (Cᵀ *ᵥ (B *ᵥ ψ₀)) =
            ((C⁻¹ * (rMat Q ξ)⁻¹ * Cᵀ⁻¹) * Cᵀ) *ᵥ (B *ᵥ ψ₀) :=
          (mulVec_mul_eq _ _ _).symm
        _ = (C⁻¹ * (rMat Q ξ)⁻¹) *ᵥ (B *ᵥ ψ₀) := by
          rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul Cᵀ (by simpa using hC), Matrix.mul_one]
        _ = C⁻¹ *ᵥ ((rMat Q ξ)⁻¹ *ᵥ (B *ᵥ ψ₀)) :=
          mulVec_mul_eq _ _ _
    rw [hbias, hstep3]
    have hRinvT : (rMat Q ξ)⁻¹ᵀ = (rMat Q ξ)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, rMat_transpose]
    have hlast : (Cᵀ *ᵥ (Qᵀ *ᵥ (Matrix.diagonal ξ *ᵥ ψ₀))) ⬝ᵥ
        (C⁻¹ *ᵥ ((rMat Q ξ)⁻¹ *ᵥ (B *ᵥ ψ₀))) =
        (B *ᵥ ψ₀) ⬝ᵥ (B *ᵥ ψ₀) := by
      rw [dotProduct_mulVec_transpose, ← mulVec_mul_eq C C⁻¹,
        Matrix.mul_nonsing_inv C hC, Matrix.one_mulVec]
      have hBt : (Qᵀ *ᵥ (Matrix.diagonal ξ *ᵥ ψ₀)) ⬝ᵥ ((rMat Q ξ)⁻¹ *ᵥ (B *ᵥ ψ₀)) =
          ((rMat Q ξ)⁻¹ᵀ *ᵥ (Qᵀ *ᵥ (Matrix.diagonal ξ *ᵥ ψ₀))) ⬝ᵥ (B *ᵥ ψ₀) :=
        (dotProduct_mulVec_transpose (rMat Q ξ)⁻¹
          (Qᵀ *ᵥ (Matrix.diagonal ξ *ᵥ ψ₀)) (B *ᵥ ψ₀)).symm
      rw [hBt, hRinvT]
      dsimp [B]
      rw [mulVec_mul_eq, mulVec_mul_eq]
    exact hlast
  have hdecomp : ∀ w : Fin p → ℝ, w ⬝ᵥ w = 1 →
      let z := Bᵀ *ᵥ w
      let r := z - Q *ᵥ w
      Qᵀ *ᵥ r = 0 ∧ w ⬝ᵥ (uMat Q ξ *ᵥ w) = 1 + r ⬝ᵥ r ∧ w ⬝ᵥ (B *ᵥ r) = r ⬝ᵥ r := by
    intro w hw
    dsimp only
    have hQtz : Qᵀ *ᵥ (Bᵀ *ᵥ w) = w := by
      rw [← mulVec_mul_eq, ← Matrix.transpose_mul, hBQ, Matrix.transpose_one,
        Matrix.one_mulVec]
    have hQtr : Qᵀ *ᵥ (Bᵀ *ᵥ w - Q *ᵥ w) = 0 := by
      rw [Matrix.mulVec_sub, hQtz, ← mulVec_mul_eq, hQ, Matrix.one_mulVec, sub_self]
    have hQr_orth : (Q *ᵥ w) ⬝ᵥ (Bᵀ *ᵥ w - Q *ᵥ w) = 0 := by
      rw [← Matrix.transpose_transpose Q, dotProduct_mulVec_transpose,
        Matrix.transpose_transpose, hQtr, dotProduct_zero]
    have hzz : (Bᵀ *ᵥ w) ⬝ᵥ (Bᵀ *ᵥ w) = 1 + (Bᵀ *ᵥ w - Q *ᵥ w) ⬝ᵥ (Bᵀ *ᵥ w - Q *ᵥ w) := by
      have hz_split : Bᵀ *ᵥ w = Q *ᵥ w + (Bᵀ *ᵥ w - Q *ᵥ w) := by abel
      have hQw_norm : (Q *ᵥ w) ⬝ᵥ (Q *ᵥ w) = 1 := by
        rw [← Matrix.transpose_transpose Q, dotProduct_mulVec_transpose,
          Matrix.transpose_transpose, ← mulVec_mul_eq Qᵀ Q, hQ, Matrix.one_mulVec, hw]
      calc
        (Bᵀ *ᵥ w) ⬝ᵥ (Bᵀ *ᵥ w) =
            (Q *ᵥ w + (Bᵀ *ᵥ w - Q *ᵥ w)) ⬝ᵥ (Q *ᵥ w + (Bᵀ *ᵥ w - Q *ᵥ w)) := by
          nth_rw 1 [hz_split]; nth_rw 2 [hz_split]
        _ = (Q *ᵥ w) ⬝ᵥ (Q *ᵥ w) + 2 * ((Q *ᵥ w) ⬝ᵥ (Bᵀ *ᵥ w - Q *ᵥ w)) +
              (Bᵀ *ᵥ w - Q *ᵥ w) ⬝ᵥ (Bᵀ *ᵥ w - Q *ᵥ w) := by
          simp only [dotProduct_add, dotProduct_comm]; ring
        _ = 1 + (Bᵀ *ᵥ w - Q *ᵥ w) ⬝ᵥ (Bᵀ *ᵥ w - Q *ᵥ w) := by rw [hQw_norm, hQr_orth]; ring
    have hu_eq : w ⬝ᵥ (uMat Q ξ *ᵥ w) = (Bᵀ *ᵥ w) ⬝ᵥ (Bᵀ *ᵥ w) := by
      rw [← hBBt, mulVec_mul_eq, ← dotProduct_mulVec_transpose]
    have hwBr : w ⬝ᵥ (B *ᵥ (Bᵀ *ᵥ w - Q *ᵥ w)) =
        (Bᵀ *ᵥ w - Q *ᵥ w) ⬝ᵥ (Bᵀ *ᵥ w - Q *ᵥ w) := by
      rw [← dotProduct_mulVec_transpose]
      have hz_split : Bᵀ *ᵥ w = Q *ᵥ w + (Bᵀ *ᵥ w - Q *ᵥ w) := by abel
      calc
        (Bᵀ *ᵥ w) ⬝ᵥ (Bᵀ *ᵥ w - Q *ᵥ w) =
            (Q *ᵥ w + (Bᵀ *ᵥ w - Q *ᵥ w)) ⬝ᵥ (Bᵀ *ᵥ w - Q *ᵥ w) := by nth_rw 1 [hz_split]
        _ = (Q *ᵥ w) ⬝ᵥ (Bᵀ *ᵥ w - Q *ᵥ w) +
              (Bᵀ *ᵥ w - Q *ᵥ w) ⬝ᵥ (Bᵀ *ᵥ w - Q *ᵥ w) := add_dotProduct _ _ _
        _ = (Bᵀ *ᵥ w - Q *ᵥ w) ⬝ᵥ (Bᵀ *ᵥ w - Q *ᵥ w) := by rw [hQr_orth, zero_add]
    exact ⟨hQtr, hu_eq.trans hzz, hwBr⟩
  obtain ⟨w_max, hw_max_unit, hw_max_eq⟩ :=
    exists_unit_dotProduct_mulVec_eq_maxEigenvalue (uMat_isHermitian Q ξ)
  obtain ⟨ψ_base, hψ_base⟩ := hne
  have hrange_ne : (Set.range fun ψ₀ : {ψ₀ : Fin N → ℝ // IsUnitMisspec Measure.count f ψ₀} ↦
      condBias Measure.count (discreteSimplexMeasure ξ) f ψ₀.1).Nonempty :=
    ⟨_, ⟨⟨ψ_base, hψ_base⟩, rfl⟩⟩
  have hub : ∀ y ∈ Set.range fun ψ₀ : {ψ₀ : Fin N → ℝ // IsUnitMisspec Measure.count f ψ₀} ↦
      condBias Measure.count (discreteSimplexMeasure ξ) f ψ₀.1,
      y ≤ maxEigenvalue (uMat_isHermitian Q ξ) := by
    rintro _ ⟨⟨ψ₀, hψ₀⟩, rfl⟩
    dsimp only
    rw [hcond_eq ψ₀]
    obtain ⟨hQψ, hψ_norm⟩ := (hunit_iff ψ₀).mp hψ₀
    set v : Fin p → ℝ := B *ᵥ ψ₀
    by_cases hv : v = 0
    · simp only [hv, dotProduct_zero, zero_add]
      obtain ⟨_, hu_eq, _⟩ := hdecomp w_max hw_max_unit
      have hr_nn : 0 ≤ (Bᵀ *ᵥ w_max - Q *ᵥ w_max) ⬝ᵥ (Bᵀ *ᵥ w_max - Q *ᵥ w_max) :=
        Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
      linarith
    · have hv_pos : 0 < v ⬝ᵥ v := by
        by_contra hle0
        push Not at hle0
        have hv0 : ∀ i, v i = 0 := fun i ↦ by
          have hsq0 : v i * v i ≤ 0 := le_trans
            (Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (v j)) (Finset.mem_univ i)) hle0
          nlinarith
        exact hv (funext hv0)
      let α : ℝ := (Real.sqrt (v ⬝ᵥ v))⁻¹
      let w : Fin p → ℝ := α • v
      have hw_unit : w ⬝ᵥ w = 1 := by
        simp only [w, smul_dotProduct, dotProduct_smul, smul_eq_mul, α]
        rw [← mul_assoc, ← mul_inv_rev, Real.mul_self_sqrt hv_pos.le, inv_mul_cancel₀ hv_pos.ne']
      obtain ⟨_, hu_eq, _⟩ := hdecomp w hw_unit
      set r := Bᵀ *ᵥ w - Q *ᵥ w
      have hwv : w ⬝ᵥ v = Real.sqrt (v ⬝ᵥ v) := by
        calc
          w ⬝ᵥ v = α * (v ⬝ᵥ v) := by simp [w, smul_dotProduct]
          _ = α * (Real.sqrt (v ⬝ᵥ v) * Real.sqrt (v ⬝ᵥ v)) := by
            rw [Real.mul_self_sqrt hv_pos.le]
          _ = Real.sqrt (v ⬝ᵥ v) := by
            dsimp [α]
            rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr hv_pos).ne', one_mul]
      have hvw_eq_rψ : w ⬝ᵥ v = r ⬝ᵥ ψ₀ := by
        calc
          w ⬝ᵥ (B *ᵥ ψ₀) = (Bᵀ *ᵥ w) ⬝ᵥ ψ₀ := by rw [← dotProduct_mulVec_transpose]
          _ = (Q *ᵥ w + r) ⬝ᵥ ψ₀ := by simp [r]
          _ = (Q *ᵥ w) ⬝ᵥ ψ₀ + r ⬝ᵥ ψ₀ := add_dotProduct _ _ _
          _ = r ⬝ᵥ ψ₀ := by
            rw [← Matrix.transpose_transpose Q, dotProduct_mulVec_transpose, hQψ,
              dotProduct_zero, zero_add]
      have hcs : (r ⬝ᵥ ψ₀) ^ 2 ≤ (r ⬝ᵥ r) * (ψ₀ ⬝ᵥ ψ₀) :=
        dotProduct_cauchy_schwarz r ψ₀
      rw [hψ_norm, mul_one, ← hvw_eq_rψ, hwv, Real.sq_sqrt hv_pos.le] at hcs
      have hmax := dotProduct_mulVec_le_maxEigenvalue (uMat_isHermitian Q ξ) w
      rw [hw_unit, mul_one, hu_eq] at hmax
      linarith
  have hbdd : BddAbove (Set.range fun ψ₀ : {ψ₀ : Fin N → ℝ // IsUnitMisspec Measure.count f ψ₀} ↦
      condBias Measure.count (discreteSimplexMeasure ξ) f ψ₀.1) :=
    ⟨maxEigenvalue (uMat_isHermitian Q ξ), fun y hy ↦ hub y hy⟩
  have hle : maxBiasLoss Measure.count (discreteSimplexMeasure ξ) f ≤
      maxEigenvalue (uMat_isHermitian Q ξ) :=
    csSup_le hrange_ne hub
  have hge : maxEigenvalue (uMat_isHermitian Q ξ) ≤
      maxBiasLoss Measure.count (discreteSimplexMeasure ξ) f := by
    obtain ⟨hQtr, hu_eq, hwBr⟩ := hdecomp w_max hw_max_unit
    set r := Bᵀ *ᵥ w_max - Q *ᵥ w_max
    by_cases hr : r = 0
    · rw [← hw_max_eq, hu_eq, hr, dotProduct_zero, add_zero]
      have h1 : 1 ≤ condBias Measure.count (discreteSimplexMeasure ξ) f ψ_base := by
        rw [hcond_eq ψ_base]
        have hnn : 0 ≤ (B *ᵥ ψ_base) ⬝ᵥ (B *ᵥ ψ_base) :=
          Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
        linarith
      exact h1.trans (le_csSup hbdd ⟨⟨ψ_base, hψ_base⟩, rfl⟩)
    · have hr_pos : 0 < r ⬝ᵥ r := by
        by_contra hle0
        push Not at hle0
        have hr0 : ∀ i, r i = 0 := fun i ↦ by
          have hsq0 : r i * r i ≤ 0 := le_trans
            (Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (r j)) (Finset.mem_univ i)) hle0
          nlinarith
        exact hr (funext hr0)
      let β : ℝ := (Real.sqrt (r ⬝ᵥ r))⁻¹
      let ψ₀ : Fin N → ℝ := β • r
      have hψ₀_unit : IsUnitMisspec Measure.count f ψ₀ := by
        rw [hunit_iff]
        refine ⟨?_, ?_⟩
        · rw [Matrix.mulVec_smul, hQtr, smul_zero]
        · simp only [ψ₀, smul_dotProduct, dotProduct_smul, smul_eq_mul, β]
          rw [← mul_assoc, ← mul_inv_rev, Real.mul_self_sqrt hr_pos.le, inv_mul_cancel₀ hr_pos.ne']
      have hcs : (w_max ⬝ᵥ (B *ᵥ r)) ^ 2 ≤ (w_max ⬝ᵥ w_max) * ((B *ᵥ r) ⬝ᵥ (B *ᵥ r)) :=
        dotProduct_cauchy_schwarz w_max (B *ᵥ r)
      rw [hw_max_unit, one_mul, hwBr] at hcs
      have hBψ_eq : (B *ᵥ ψ₀) ⬝ᵥ (B *ᵥ ψ₀) = (r ⬝ᵥ r)⁻¹ * ((B *ᵥ r) ⬝ᵥ (B *ᵥ r)) := by
        simp only [ψ₀, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, β]
        rw [← mul_assoc, ← mul_inv_rev, Real.mul_self_sqrt hr_pos.le]
      have hBψ_ge : r ⬝ᵥ r ≤ (B *ᵥ ψ₀) ⬝ᵥ (B *ᵥ ψ₀) := by
        rw [hBψ_eq]
        have hmul := mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hr_pos.le)
        have hcancel : (r ⬝ᵥ r)⁻¹ * (r ⬝ᵥ r) ^ 2 = r ⬝ᵥ r := by
          rw [sq, ← mul_assoc, inv_mul_cancel₀ hr_pos.ne', one_mul]
        rwa [hcancel] at hmul
      have hle_sup : condBias Measure.count (discreteSimplexMeasure ξ) f ψ₀ ≤
          maxBiasLoss Measure.count (discreteSimplexMeasure ξ) f :=
        le_csSup hbdd ⟨⟨ψ₀, hψ₀_unit⟩, rfl⟩
      rw [← hw_max_eq, hu_eq, hcond_eq ψ₀] at *
      linarith
  exact le_antisymm hle hge

end FiniteSpaceMatrices

section CoefficientAndImplementable

/-- The dimensionless *coefficient of maximum bias* (`\label{section: examples}`, line 459)
$\mathrm{CMB}(\nu) = \sqrt{b^2(\nu) / s^2(\nu)}$. -/
@[expose] noncomputable def cmb (bSq sSq : ℝ) : ℝ :=
  Real.sqrt (bSq / sSq)

theorem cmb_def (bSq sSq : ℝ) : cmb bSq sSq = Real.sqrt (bSq / sSq) := rfl

theorem cmb_nonneg (bSq sSq : ℝ) : 0 ≤ cmb bSq sSq :=
  Real.sqrt_nonneg _

theorem cmb_sq {bSq sSq : ℝ} (hb : 0 ≤ bSq) (hs : 0 ≤ sSq) :
    cmb bSq sSq ^ 2 = bSq / sSq :=
  Real.sq_sqrt (div_nonneg hb hs)

/-- An exact (implementable) $n$-point design on a finite design space of size $N$, specified
by integer allocations $m_1, \dots, m_N \in \mathbb{N}$ summing to $n \ge 1$. -/
@[ext]
structure ExactDesign (N n : ℕ) where
  /-- Integer replication counts at each candidate design point. -/
  alloc : Fin N → ℕ
  /-- Total sample size equals $n$. -/
  sum_alloc : ∑ i : Fin N, alloc i = n

namespace ExactDesign

/-- The normalized probability weight vector $\xi_i = m_i / n$ of an exact $n$-point design. -/
@[expose] noncomputable def toSimplex {N n : ℕ} (d : ExactDesign N n) : Fin N → ℝ :=
  fun i ↦ (d.alloc i : ℝ) / (n : ℝ)

theorem toSimplex_def {N n : ℕ} (d : ExactDesign N n) :
    d.toSimplex = fun i ↦ (d.alloc i : ℝ) / (n : ℝ) := rfl

@[simp]
theorem toSimplex_apply {N n : ℕ} (d : ExactDesign N n) (i : Fin N) :
    d.toSimplex i = (d.alloc i : ℝ) / (n : ℝ) := rfl

theorem isSimplexWeights_toSimplex {N n : ℕ} (hn : 0 < n) (d : ExactDesign N n) :
    IsSimplexWeights d.toSimplex := by
  refine ⟨fun i ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  simp only [toSimplex_apply, ← Finset.sum_div]
  have hsum : (∑ i : Fin N, (d.alloc i : ℝ)) = (n : ℝ) := by
    exact_mod_cast d.sum_alloc
  rw [hsum, div_self (Nat.cast_ne_zero.mpr hn.ne')]

end ExactDesign

/-- The initial integer excess $\sum_{i=1}^N \lceil n \xi_i \rceil - n$ produced when rounding
continuous simplex weights $\xi$ upward to $\lceil n \xi_i \rceil$ (`\label{section: examples}`,
lines 517–518). -/
@[expose] noncomputable def ceilExcess {N : ℕ} (n : ℕ) (ξ : Fin N → ℝ) : ℕ :=
  (∑ i : Fin N, ⌈(n : ℝ) * ξ i⌉₊) - n

theorem ceilExcess_def {N : ℕ} (n : ℕ) (ξ : Fin N → ℝ) :
    ceilExcess n ξ = (∑ i : Fin N, ⌈(n : ℝ) * ξ i⌉₊) - n := rfl

/-- Rounding up $n \xi_i$ to $\lceil n \xi_i \rceil$ always yields total count at least $n$,
so `ceilExcess n ξ` is the exact number of unit removals needed to reach an exact $n$-point
design. -/
theorem ceilExcess_add_eq {N : ℕ} (n : ℕ) {ξ : Fin N → ℝ} (hξ : IsSimplexWeights ξ) :
    n + ceilExcess n ξ = ∑ i : Fin N, ⌈(n : ℝ) * ξ i⌉₊ := by
  unfold ceilExcess
  have hle : n ≤ ∑ i : Fin N, ⌈(n : ℝ) * ξ i⌉₊ := by
    have hreal : (n : ℝ) ≤ ((∑ i : Fin N, ⌈(n : ℝ) * ξ i⌉₊ : ℕ) : ℝ) := by
      push_cast
      calc
        (n : ℝ) = (n : ℝ) * ∑ i : Fin N, ξ i := by rw [hξ.2, mul_one]
        _ = ∑ i : Fin N, (n : ℝ) * ξ i := Finset.mul_sum _ _ _
        _ ≤ ∑ i : Fin N, (⌈(n : ℝ) * ξ i⌉₊ : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ Nat.le_ceil _
    exact Nat.cast_le.mp hreal
  exact Nat.add_sub_of_le hle

/-- **Sample-size monotonicity (`\label{section: examples}`, lines 534–536)**:
a rounding family $n \mapsto m(n) \in \mathbb{N}^N$ is sample-size monotone (as in the
Pukelsheim–Rieder efficient design apportionment method) if adding a design point never
reduces any existing allocation. -/
@[expose] def IsSampleSizeMonotone {N : ℕ} (alloc : ℕ → Fin N → ℕ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ i : Fin N, alloc n i ≤ alloc (n + 1) i

theorem isSampleSizeMonotone_def {N : ℕ} (alloc : ℕ → Fin N → ℕ) :
    IsSampleSizeMonotone alloc ↔ ∀ n : ℕ, 1 ≤ n → ∀ i : Fin N, alloc n i ≤ alloc (n + 1) i :=
  Iff.rfl

/-- Sample-size monotonicity implies order preservation across all sample sizes $1 \le m \le n$. -/
theorem isSampleSizeMonotone_le {N : ℕ} {alloc : ℕ → Fin N → ℕ}
    (hmono : IsSampleSizeMonotone alloc) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (i : Fin N) :
    alloc m i ≤ alloc n i := by
  induction hmn with
  | refl => exact le_rfl
  | @step k hk ih => exact ih.trans (hmono k (hm.trans hk) i)

/-- **Characterization of sample-size monotone exact design families**: if `alloc` is
sample-size monotone and every `alloc n` ($n \ge 1$) sums to $n$, then advancing from $n$ to
$n + 1$ increments a unique support point by $1$ and leaves all other allocations unchanged. -/
theorem existsUnique_step_of_isSampleSizeMonotone {N : ℕ} {alloc : ℕ → Fin N → ℕ}
    (hmono : IsSampleSizeMonotone alloc)
    (hsum : ∀ n : ℕ, 1 ≤ n → ∑ i : Fin N, alloc n i = n)
    {n : ℕ} (hn : 1 ≤ n) :
    ∃! i₀ : Fin N, alloc (n + 1) i₀ = alloc n i₀ + 1 ∧
      ∀ i : Fin N, i ≠ i₀ → alloc (n + 1) i = alloc n i := by
  let diff : Fin N → ℕ := fun i ↦ alloc (n + 1) i - alloc n i
  have hdiff_sum : ∑ i : Fin N, diff i = 1 := by
    have hsub : ∑ i : Fin N, (alloc (n + 1) i - alloc n i) + ∑ i : Fin N, alloc n i =
        ∑ i : Fin N, alloc (n + 1) i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hmono n hn i)
    rw [hsum n hn, hsum (n + 1) (by omega)] at hsub
    dsimp [diff]
    omega
  have hex : ∃ i₀ : Fin N, diff i₀ ≠ 0 := by
    by_contra h0
    push Not at h0
    have hsum0 : ∑ i : Fin N, diff i = 0 := Finset.sum_eq_zero fun i _ ↦ h0 i
    omega
  obtain ⟨i₀, hi₀_ne⟩ := hex
  have hi₀_le : diff i₀ ≤ 1 := by
    rw [← hdiff_sum]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
  have hi₀_eq : diff i₀ = 1 := by omega
  have hother : ∀ i : Fin N, i ≠ i₀ → diff i = 0 := by
    intro i hi_ne
    have hpair : diff i + diff i₀ ≤ ∑ j : Fin N, diff j := by
      have hsub : ({i, i₀} : Finset (Fin N)) ⊆ Finset.univ := Finset.subset_univ _
      have hle : ∑ j ∈ ({i, i₀} : Finset (Fin N)), diff j ≤ ∑ j : Fin N, diff j :=
        Finset.sum_le_sum_of_subset hsub
      rwa [Finset.sum_pair hi_ne] at hle
    omega
  refine ⟨i₀, ⟨?_, ?_⟩, ?_⟩
  · have := hmono n hn i₀
    dsimp [diff] at hi₀_eq
    omega
  · intro i hi_ne
    have := hmono n hn i
    have h0 := hother i hi_ne
    dsimp [diff] at h0
    omega
  · rintro j ⟨hj1, _⟩
    by_contra hj_ne
    have h0 := hother j hj_ne
    dsimp [diff] at h0
    omega

/-- If $N$ does not divide the sample size $n$, no exact $n$-point design can realize the
continuous uniform weights $\xi_i = 1 / N$. -/
theorem no_exact_uniform_of_not_dvd {N n : ℕ} (hN : 0 < N) (hn : 0 < n) (hdvd : ¬ N ∣ n)
    (d : ExactDesign N n) :
    ∃ i : Fin N, d.toSimplex i ≠ (N : ℝ)⁻¹ := by
  by_contra hall
  push Not at hall
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hconst : ∀ i : Fin N, d.alloc i * N = n := by
    intro i
    have hi := hall i
    rw [ExactDesign.toSimplex_apply, div_eq_iff hn0] at hi
    have hi' : (d.alloc i : ℝ) * (N : ℝ) = (n : ℝ) := by
      calc
        (d.alloc i : ℝ) * (N : ℝ) = ((N : ℝ)⁻¹ * (n : ℝ)) * (N : ℝ) := by rw [hi]
        _ = (N : ℝ)⁻¹ * (N : ℝ) * (n : ℝ) := by ring
        _ = (n : ℝ) := by rw [inv_mul_cancel₀ hN0, one_mul]
    exact Nat.cast_injective (show ((d.alloc i * N : ℕ) : ℝ) = (n : ℝ) by
      rw [Nat.cast_mul]; exact hi')
  obtain ⟨i₀⟩ := Fin.pos_iff_nonempty.mp hN
  exact hdvd ⟨d.alloc i₀, by linarith [hconst i₀]⟩

end CoefficientAndImplementable

end Papers.arxiv_2512_21806
