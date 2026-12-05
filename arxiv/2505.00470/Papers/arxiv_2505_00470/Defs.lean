module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoming Wang, "On incomplete Gamma and Beta
   integrals", arXiv:2505.00470 (v1), https://arxiv.org/abs/2505.00470. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.Analysis.SpecialFunctions.MultivariateGamma.Basic
public import TauCeti.MeasureTheory.Measure.Lebesgue.Matrix
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.MatrixNormal.PDF

/-!
# Definitions for Matrix Normal Populations and Quadratic Form Distributions

Foundational definitions for the formalization of Haoming Wang, *"On incomplete Gamma and Beta
integrals"* (`arXiv:2505.00470`), covering:

* the exponential trace `etr` and multivariate Beta function `multivariateBeta` (Section 2);
* the four precision-matrix classes `IsTypeT1`, `IsTypeT1Half`, `IsTypeT2`, and `IsTypeT3`, the
  rank-one precision decomposition `IsRankOnePrecision`, and the row-vectorized matrix normal
  law `rowVecMatrixNormalMeasure` with density `rowVecMatrixNormalPDFReal` (Section 3);
* the quadratic-form parameter matrices `quadFormRateMatrix` ($U$), `quadFormStatsMatrix` ($T$),
  `nonCentralShiftMatrix` ($\varOmega$), and `nonCentralityMatrix` ($\varDelta$) (Section 4).

## Main declarations

* `Papers.arxiv_2505_00470.etr` — exponential trace
  $\mathrm{etr}(A) = \exp(\mathrm{tr}(A))$.
* `Papers.arxiv_2505_00470.multivariateBeta` — multivariate Beta function $B_n(a, b)$.
* `Papers.arxiv_2505_00470.blockPrecision` — $(k, l)$-th $p \times p$ block $\varTheta_{kl}$ of
  an $np \times np$ precision matrix.
* `Papers.arxiv_2505_00470.IsTypeT1` — partially diagonalizable precision class $T_1$.
* `Papers.arxiv_2505_00470.IsTypeT1Half` — block-simultaneously diagonalizable class
  $T_{1\frac{1}{2}}$.
* `Papers.arxiv_2505_00470.IsTypeT2` — Kronecker-eigenvector precision class $T_2$.
* `Papers.arxiv_2505_00470.IsTypeT3` — separable precision class $T_3$
  ($\varTheta = \varPhi^{-1} \otimes \varPsi^{-1}$).
* `Papers.arxiv_2505_00470.IsRankOnePrecision` — rank-one precision decomposition $(**)$.
* `Papers.arxiv_2505_00470.rowVecMatrixNormalMeasure` — matrix normal law with
  $\mathrm{vec}(X^\top) \sim N_{np}(0, \varTheta^{-1})$.
* `Papers.arxiv_2505_00470.rowVecMatrixNormalPDFReal` — Lebesgue density of
  `rowVecMatrixNormalMeasure`.

## Source correspondence

* Section 2, Eqs. (2.1)–(2.3): `etr`, `multivariateBeta`.
* Section 3, Eqs. `(T₁)`, `(T_{1½})`, `(T₂)`, `(T₃)` and `(∗∗)`: `blockPrecision`, `IsTypeT1`,
  `IsTypeT1Half`, `IsTypeT2`, `IsTypeT3`, `IsRankOnePrecision`, `rowVecMatrixNormalMeasure`,
  `rowVecMatrixNormalPDFReal`.
* Section 4, Theorem 4.1: `quadFormRateMatrix`, `quadFormStatsMatrix`,
  `nonCentralShiftMatrix`, `nonCentralityMatrix`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped Kronecker Matrix ENNReal

namespace Papers.arxiv_2505_00470

section SpecialFunctions

/-- Exponential trace $\mathrm{etr}(A) = \exp(\mathrm{tr}(A))$ of a square real
matrix. -/
def etr {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) : ℝ :=
  Real.exp A.trace

theorem etr_def {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    etr A = Real.exp A.trace := by rfl

@[simp]
theorem etr_zero {ι : Type*} [Fintype ι] :
    etr (0 : Matrix ι ι ℝ) = 1 := by
  simp [etr]

@[simp]
theorem etr_add {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) :
    etr (A + B) = etr A * etr B := by
  simp [etr, Matrix.trace_add, Real.exp_add]

@[simp]
theorem etr_pos {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    0 < etr A :=
  Real.exp_pos _

@[simp]
theorem etr_transpose {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    etr Aᵀ = etr A := by
  simp [etr]

/-- Multivariate Beta function $B_n(a, b) = \frac{\varGamma_n(a)\varGamma_n(b)}{\varGamma_n(a+b)}$
for dimension `n : ℕ` and real parameters `a, b : ℝ`. -/
def multivariateBeta (n : ℕ) (a b : ℝ) : ℝ :=
  TauCeti.multivariateGamma n a * TauCeti.multivariateGamma n b /
    TauCeti.multivariateGamma n (a + b)

theorem multivariateBeta_def (n : ℕ) (a b : ℝ) :
    multivariateBeta n a b =
      TauCeti.multivariateGamma n a * TauCeti.multivariateGamma n b /
        TauCeti.multivariateGamma n (a + b) := by rfl

theorem multivariateBeta_comm (n : ℕ) (a b : ℝ) :
    multivariateBeta n a b = multivariateBeta n b a := by
  simp [multivariateBeta, mul_comm, add_comm]

@[simp]
theorem multivariateBeta_zero (a b : ℝ) :
    multivariateBeta 0 a b = 1 := by
  simp [multivariateBeta, TauCeti.multivariateGamma_zero]

theorem multivariateBeta_one (a b : ℝ) :
    multivariateBeta 1 a b = Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) := by
  simp [multivariateBeta, TauCeti.multivariateGamma_one]

theorem multivariateBeta_pos {n : ℕ} {a b : ℝ}
    (ha : ((n : ℝ) - 1) / 2 < a) (hb : ((n : ℝ) - 1) / 2 < b) :
    0 < multivariateBeta n a b := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hab : ((n : ℝ) - 1) / 2 < a + b := by linarith
    exact div_pos
      (mul_pos (TauCeti.multivariateGamma_pos ha) (TauCeti.multivariateGamma_pos hb))
      (TauCeti.multivariateGamma_pos hab)

end SpecialFunctions

section MatrixNormalStructures

variable {n p : ℕ}

/-- The $(k, l)$-th $p \times p$ block $\varTheta_{kl}$ of an $np \times np$ matrix $\varTheta$. -/
def blockPrecision (Θ : Matrix (Fin n × Fin p) (Fin n × Fin p) ℝ) (k l : Fin n) :
    Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun j j' => Θ (k, j) (l, j')

@[simp]
theorem blockPrecision_apply (Θ : Matrix (Fin n × Fin p) (Fin n × Fin p) ℝ)
    (k l : Fin n) (j j' : Fin p) :
    blockPrecision Θ k l j j' = Θ (k, j) (l, j') := by rfl

/-- Rank-one symmetric matrix $v v^\top$ formed from a column vector $v \in \mathbb{R}^m$. -/
def rankOneMat {m : ℕ} (v : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => v i * v j

@[simp]
theorem rankOneMat_apply {m : ℕ} (v : Fin m → ℝ) (i j : Fin m) :
    rankOneMat v i j = v i * v j := by rfl

@[simp]
theorem rankOneMat_transpose {m : ℕ} (v : Fin m → ℝ) :
    (rankOneMat v)ᵀ = rankOneMat v := by
  ext i j
  simp [mul_comm]

theorem trace_rankOneMat {m : ℕ} (v : Fin m → ℝ) :
    (rankOneMat v).trace = v ⬝ᵥ v := by
  simp [Matrix.trace, dotProduct]

/-- Rank-one cross matrix $u v^\top$ formed from vectors $u, v \in \mathbb{R}^m$. -/
def outerMat {m : ℕ} (u v : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => u i * v j

@[simp]
theorem outerMat_apply {m : ℕ} (u v : Fin m → ℝ) (i j : Fin m) :
    outerMat u v i j = u i * v j := by rfl

@[simp]
theorem outerMat_self {m : ℕ} (v : Fin m → ℝ) :
    outerMat v v = rankOneMat v := by rfl

@[simp]
theorem outerMat_transpose {m : ℕ} (u v : Fin m → ℝ) :
    (outerMat u v)ᵀ = outerMat v u := by
  ext i j
  simp [mul_comm]

/-- Kronecker product of two vectors $a \in \mathbb{R}^n$ and $b \in \mathbb{R}^p$ indexed by
`Fin n × Fin p`. -/
def kroneckerVec (a : Fin n → ℝ) (b : Fin p → ℝ) : Fin n × Fin p → ℝ :=
  fun ij => a ij.1 * b ij.2

@[simp]
theorem kroneckerVec_apply (a : Fin n → ℝ) (b : Fin p → ℝ) (i : Fin n) (j : Fin p) :
    kroneckerVec a b (i, j) = a i * b j := by rfl

/-- Orthonormality of a family of vectors `{v_i}` in $\mathbb{R}^m$. -/
@[expose] def IsOrthonormalFamily {m : ℕ} (v : Fin m → Fin m → ℝ) : Prop :=
  ∀ i j : Fin m, v i ⬝ᵥ v j = if i = j then 1 else 0

/-- Orthogonal matrix $B = (b_1, \dots, b_p)$ whose $j$-th column is $b_j$. -/
def colsMatrix {m : ℕ} (b : Fin m → Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun r j => b j r

@[simp]
theorem colsMatrix_apply {m : ℕ} (b : Fin m → Fin m → ℝ) (r j : Fin m) :
    colsMatrix b r j = b j r := by rfl

theorem isOrthonormalFamily_iff_transpose_mul_self {m : ℕ} (b : Fin m → Fin m → ℝ) :
    IsOrthonormalFamily b ↔ (colsMatrix b)ᵀ * colsMatrix b = 1 := by
  constructor
  · intro hb
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, colsMatrix_apply, Matrix.one_apply]
    simpa [dotProduct] using hb i j
  · intro h i j
    have hij := congrFun (congrFun h i) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, colsMatrix_apply, Matrix.one_apply] at hij
    simpa [dotProduct] using hij

theorem colsMatrix_mul_transpose_eq_one {m : ℕ} {b : Fin m → Fin m → ℝ}
    (hb : IsOrthonormalFamily b) :
    colsMatrix b * (colsMatrix b)ᵀ = 1 := by
  have h1 : (colsMatrix b)ᵀ * colsMatrix b = 1 :=
    (isOrthonormalFamily_iff_transpose_mul_self b).mp hb
  exact mul_eq_one_comm.mp h1

theorem sum_rankOneMat_eq_one {m : ℕ} {b : Fin m → Fin m → ℝ}
    (hb : IsOrthonormalFamily b) :
    ∑ j : Fin m, rankOneMat (b j) = 1 := by
  have h := colsMatrix_mul_transpose_eq_one hb
  ext r s
  have hrs := congrFun (congrFun h r) s
  simpa [Matrix.mul_apply, Matrix.sum_apply] using hrs

/-- Precision matrix $\varTheta$ is of type $T_1$ (Section 3, eq. `(T₁)`): there exist orthonormal
vectors $\{b_j\}_{j=1}^p$ in $\mathbb{R}^p$ such that
$\varTheta = \sum_{j, j'=1}^p A_{jj'} \otimes (b_j b_{j'}^\top)$ with
$A_{jj'}(k, l) = b_j^\top \varTheta_{kl} b_{j'}$ and $A_{jj'}(k, k) = 0$ for $j \neq j'$. -/
@[expose] def IsTypeT1 (Θ : Matrix (Fin n × Fin p) (Fin n × Fin p) ℝ) : Prop :=
  Θ.PosDef ∧
    ∃ (b : Fin p → Fin p → ℝ) (A : Fin p → Fin p → Matrix (Fin n) (Fin n) ℝ),
      IsOrthonormalFamily b ∧
      (∀ j j' k l, A j j' k l = b j ⬝ᵥ (blockPrecision Θ k l).mulVec (b j')) ∧
      (∀ j j' k, j ≠ j' → A j j' k k = 0) ∧
      Θ = ∑ j : Fin p, ∑ j' : Fin p, A j j' ⊗ₖ outerMat (b j) (b j')

/-- Precision matrix $\varTheta$ is of type $T_{1\frac{1}{2}}$ (Section 3, eq. `(T_{1½})`):
there exist orthonormal vectors $\{b_j\}_{j=1}^p$ in $\mathbb{R}^p$ such that
$\varTheta = \sum_{j=1}^p A_{jj} \otimes (b_j b_j^\top)$ with
$A_{jj}(k, l) = b_j^\top \varTheta_{kl} b_j$. -/
@[expose] def IsTypeT1Half (Θ : Matrix (Fin n × Fin p) (Fin n × Fin p) ℝ) : Prop :=
  Θ.PosDef ∧
    ∃ (b : Fin p → Fin p → ℝ) (A : Fin p → Matrix (Fin n) (Fin n) ℝ),
      IsOrthonormalFamily b ∧
      (∀ j k l, A j k l = b j ⬝ᵥ (blockPrecision Θ k l).mulVec (b j)) ∧
      Θ = ∑ j : Fin p, A j ⊗ₖ rankOneMat (b j)

/-- Precision matrix $\varTheta$ is of type $T_2$ (Section 3, eq. `(T₂)`): there exist orthonormal
bases $\{a_i\}_{i=1}^n$ of $\mathbb{R}^n$ and $\{b_j\}_{j=1}^p$ of $\mathbb{R}^p$ and scalars
$\gamma_{ij}$ such that
$\varTheta = \sum_{i=1}^n \sum_{j=1}^p \gamma_{ij} (a_i a_i^\top) \otimes (b_j b_j^\top)$. -/
@[expose] def IsTypeT2 (Θ : Matrix (Fin n × Fin p) (Fin n × Fin p) ℝ) : Prop :=
  Θ.PosDef ∧
    ∃ (a : Fin n → Fin n → ℝ) (b : Fin p → Fin p → ℝ) (γ : Fin n → Fin p → ℝ),
      IsOrthonormalFamily a ∧ IsOrthonormalFamily b ∧
      Θ = ∑ i : Fin n, ∑ j : Fin p, γ i j • (rankOneMat (a i) ⊗ₖ rankOneMat (b j))

/-- Precision matrix $\varTheta$ is of type $T_3$ (Section 3, eq. `(T₃)`):
$\varTheta = \varPhi^{-1} \otimes \varPsi^{-1}$ for positive definite matrices
$\varPhi$ ($n \times n$) and $\varPsi$ ($p \times p$). -/
@[expose] def IsTypeT3 (Θ : Matrix (Fin n × Fin p) (Fin n × Fin p) ℝ) : Prop :=
  ∃ (Φ : Matrix (Fin n) (Fin n) ℝ) (Ψ : Matrix (Fin p) (Fin p) ℝ),
    Φ.PosDef ∧ Ψ.PosDef ∧ Θ = Φ⁻¹ ⊗ₖ Ψ⁻¹

/-- Rank-one Kronecker precision decomposition `(∗∗)` (Proposition 3.2 item 5 / Table 1 row 5):
$\varTheta = A \otimes B$ with $A = \mathbb{E}[x x^\top]$ and $B = \mathbb{E}[y y^\top]$. -/
@[expose] def IsRankOnePrecision (Θ : Matrix (Fin n × Fin p) (Fin n × Fin p) ℝ) : Prop :=
  ∃ (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin p) (Fin p) ℝ),
    A.PosDef ∧ B.PosDef ∧ Θ = A ⊗ₖ B

private theorem dotProduct_rankOneMat_mulVec {m : ℕ} (u v w : Fin m → ℝ) :
    u ⬝ᵥ (rankOneMat w).mulVec v = (u ⬝ᵥ w) * (w ⬝ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, rankOneMat_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Every $T_{1\frac{1}{2}}$ precision matrix is of type $T_1$. -/
theorem IsTypeT1Half.isTypeT1 {Θ : Matrix (Fin n × Fin p) (Fin n × Fin p) ℝ}
    (h : IsTypeT1Half Θ) : IsTypeT1 Θ := by
  obtain ⟨hΘ, b, A, hb, hA, hdecomp⟩ := h
  refine ⟨hΘ, b, fun j j' => if j = j' then A j else 0, hb, ?_, ?_, ?_⟩
  · intro j j' k l
    by_cases hjj' : j = j'
    · subst hjj'
      simp [hA]
    · simp only [hjj', ↓reduceIte, Matrix.zero_apply]
      have hblk : blockPrecision Θ k l =
          ∑ r : Fin p, A r k l • rankOneMat (b r) := by
        ext u v
        have hΘentry := congrFun (congrFun hdecomp (k, u)) (l, v)
        simp only [blockPrecision_apply, Matrix.sum_apply, Matrix.kronecker_apply,
          rankOneMat_apply, Matrix.smul_apply, smul_eq_mul] at hΘentry ⊢
        exact hΘentry
      rw [hblk, Matrix.sum_mulVec, dotProduct_sum]
      symm
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [Matrix.smul_mulVec, dotProduct_smul, dotProduct_rankOneMat_mulVec,
        hb j r, hb r j', smul_eq_mul]
      split_ifs with h1 h2
      · exact absurd (h1.trans h2) hjj'
      · ring
      · ring
      · ring
  · intro j j' k hjj'
    simp [hjj']
  · rw [hdecomp]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hjj'
      simp [Ne.symm hjj']
    · intro hj
      exact absurd (Finset.mem_univ j) hj

/-- Every $T_2$ precision matrix is of type $T_{1\frac{1}{2}}$. -/
theorem IsTypeT2.isTypeT1Half {Θ : Matrix (Fin n × Fin p) (Fin n × Fin p) ℝ}
    (h : IsTypeT2 Θ) : IsTypeT1Half Θ := by
  obtain ⟨hΘ, a, b, γ, ha, hb, hdecomp⟩ := h
  let A : Fin p → Matrix (Fin n) (Fin n) ℝ :=
    fun j => ∑ i : Fin n, γ i j • rankOneMat (a i)
  have hdecomp' : Θ = ∑ j : Fin p, A j ⊗ₖ rankOneMat (b j) := by
    rw [hdecomp, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    ext ⟨r, u⟩ ⟨s, v⟩
    simp only [A, Matrix.sum_apply, Matrix.smul_apply, Matrix.kronecker_apply,
      rankOneMat_apply, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  refine ⟨hΘ, b, A, hb, ?_, hdecomp'⟩
  intro j k l
  have hblk : blockPrecision Θ k l =
      ∑ r : Fin p, A r k l • rankOneMat (b r) := by
    ext u v
    have hΘentry := congrFun (congrFun hdecomp' (k, u)) (l, v)
    simp only [blockPrecision_apply, Matrix.sum_apply, Matrix.kronecker_apply,
      rankOneMat_apply, Matrix.smul_apply, smul_eq_mul] at hΘentry ⊢
    exact hΘentry
  rw [hblk, Matrix.sum_mulVec, dotProduct_sum]
  symm
  rw [Finset.sum_eq_single j]
  · rw [Matrix.smul_mulVec, dotProduct_smul, dotProduct_rankOneMat_mulVec,
      hb j j, smul_eq_mul]
    simp
  · intro r _ hrj
    rw [Matrix.smul_mulVec, dotProduct_smul, dotProduct_rankOneMat_mulVec,
      hb j r, ite_eq_right (Ne.symm hrj), smul_eq_mul]
    ring
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- Every rank-one Kronecker precision matrix `(∗∗)` is of type $T_3$. -/
theorem IsRankOnePrecision.isTypeT3 {Θ : Matrix (Fin n × Fin p) (Fin n × Fin p) ℝ}
    (h : IsRankOnePrecision Θ) : IsTypeT3 Θ := by
  obtain ⟨A, B, hA, hB, rfl⟩ := h
  refine ⟨A⁻¹, B⁻¹, hA.inv, hB.inv, ?_⟩
  rw [Matrix.nonsing_inv_nonsing_inv A (IsUnit.mk0 _ hA.det_pos.ne'),
    Matrix.nonsing_inv_nonsing_inv B (IsUnit.mk0 _ hB.det_pos.ne')]

/-- Matrix transposition as a measurable equivalence. -/
def transposeMeasurableEquiv (n p : ℕ) :
    Matrix (Fin n) (Fin p) ℝ ≃ᵐ Matrix (Fin p) (Fin n) ℝ :=
  Homeomorph.toMeasurableEquiv
    { toFun := Matrix.transpose
      invFun := Matrix.transpose
      left_inv := Matrix.transpose_transpose
      right_inv := Matrix.transpose_transpose
      continuous_toFun := continuous_matrix fun _ _ => continuous_apply_apply _ _
      continuous_invFun := continuous_matrix fun _ _ => continuous_apply_apply _ _ }

@[simp]
theorem transposeMeasurableEquiv_apply (X : Matrix (Fin n) (Fin p) ℝ) :
    transposeMeasurableEquiv n p X = Xᵀ := by rfl

/-- Measurable equivalence mapping an $n \times p$ matrix $X$ to the row-wise vectorization
$\mathrm{vec}(X^\top) \in \mathbb{R}^{n \times p}$ indexed by `Fin n × Fin p`. -/
def rowVecMeasurableEquiv (n p : ℕ) :
    Matrix (Fin n) (Fin p) ℝ ≃ᵐ EuclideanSpace ℝ (Fin n × Fin p) :=
  (transposeMeasurableEquiv n p).trans (TauCeti.matrixVecMeasurableEquiv 2)

@[simp]
theorem rowVecMeasurableEquiv_apply (X : Matrix (Fin n) (Fin p) ℝ) (i : Fin n) (j : Fin p) :
    (rowVecMeasurableEquiv n p X).ofLp (i, j) = X i j := by
  simp [rowVecMeasurableEquiv, TauCeti.matrixVecMeasurableEquiv_apply]

/-- The matrix normal law on `Matrix (Fin n) (Fin p) ℝ` defined by
$\mathrm{vec}(X^\top) \sim N_{np}(0, \varTheta^{-1})$ (Section 3). -/
def rowVecMatrixNormalMeasure (Θ : Matrix (Fin n × Fin p) (Fin n × Fin p) ℝ) :
    Measure (Matrix (Fin n) (Fin p) ℝ) :=
  (ProbabilityTheory.multivariateGaussian 0 Θ⁻¹).map (rowVecMeasurableEquiv n p).symm

theorem rowVecMatrixNormalMeasure_def (Θ : Matrix (Fin n × Fin p) (Fin n × Fin p) ℝ) :
    rowVecMatrixNormalMeasure Θ =
      (ProbabilityTheory.multivariateGaussian 0 Θ⁻¹).map (rowVecMeasurableEquiv n p).symm := by
  rfl

/-- The real-valued probability density function $p(X)$ of `rowVecMatrixNormalMeasure Θ`
with respect to Lebesgue measure on $n \times p$ matrices. -/
def rowVecMatrixNormalPDFReal (Θ : Matrix (Fin n × Fin p) (Fin n × Fin p) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal 0 Θ⁻¹ (rowVecMeasurableEquiv n p X)

theorem rowVecMatrixNormalPDFReal_def (Θ : Matrix (Fin n × Fin p) (Fin n × Fin p) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) :
    rowVecMatrixNormalPDFReal Θ X =
      TauCeti.Probability.multivariateGaussianPDFReal 0 Θ⁻¹ (rowVecMeasurableEquiv n p X) := by
  rfl

end MatrixNormalStructures

section QuadraticFormParameters

variable {n p : ℕ}

/-- The $p \times p$ rate matrix $U = (u_{ij})$ with $u_{ij} = \mathrm{tr}(A_{ij})$
in Theorem 4.1. -/
def quadFormRateMatrix (A : Fin p → Fin p → Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j => (A i j).trace

@[simp]
theorem quadFormRateMatrix_apply (A : Fin p → Fin p → Matrix (Fin n) (Fin n) ℝ) (i j : Fin p) :
    quadFormRateMatrix A i j = (A i j).trace := by rfl

/-- The $p \times p$ transformed statistic matrix $T = (t_{ij})$ with
$t_{ij} = \mathrm{tr}(B_{ij} S)$ in Theorem 4.1. -/
def quadFormStatsMatrix (B : Fin p → Fin p → Matrix (Fin p) (Fin p) ℝ)
    (S : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j => (B i j * S).trace

@[simp]
theorem quadFormStatsMatrix_apply (B : Fin p → Fin p → Matrix (Fin p) (Fin p) ℝ)
    (S : Matrix (Fin p) (Fin p) ℝ) (i j : Fin p) :
    quadFormStatsMatrix B S i j = (B i j * S).trace := by rfl

/-- When $B_{ij} = b_i b_j^\top$ and $S$ is symmetric,
$t_{ij} = \mathrm{tr}(B_{ij} S) = (B^\top S B)_{ij}$. -/
theorem quadFormStatsMatrix_outerMat_eq (b : Fin p → Fin p → ℝ)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.IsSymm) :
    quadFormStatsMatrix (fun i j => outerMat (b i) (b j)) S =
      (colsMatrix b)ᵀ * S * colsMatrix b := by
  ext i j
  simp only [quadFormStatsMatrix_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    outerMat_apply, Matrix.transpose_apply, colsMatrix_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hrs : S r s = S s r := by
    simpa [Matrix.IsSymm] using congrFun (congrFun hS s) r
  rw [hrs]
  ring

/-- The $p \times p$ non-centrality shift matrix
$\varOmega = \sum_{i, j = 1}^p B_{ij} M^\top A_{ij} M$ in Theorem 4.1. -/
def nonCentralShiftMatrix (A : Fin p → Fin p → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin p → Fin p → Matrix (Fin p) (Fin p) ℝ) (M : Matrix (Fin n) (Fin p) ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  ∑ i : Fin p, ∑ j : Fin p, B i j * Mᵀ * A i j * M

@[simp]
theorem nonCentralShiftMatrix_zero (A : Fin p → Fin p → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin p → Fin p → Matrix (Fin p) (Fin p) ℝ) :
    nonCentralShiftMatrix A B (0 : Matrix (Fin n) (Fin p) ℝ) = 0 := by
  simp [nonCentralShiftMatrix]

/-- The $p \times p$ non-centrality parameter matrix
$\varDelta = \sum_{i, j, k, l = 1}^p B_{ij}^\top M^\top A_{ij}^\top A_{kl} M B_{kl}$
in Theorem 4.1. -/
def nonCentralityMatrix (A : Fin p → Fin p → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin p → Fin p → Matrix (Fin p) (Fin p) ℝ) (M : Matrix (Fin n) (Fin p) ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  ∑ i : Fin p, ∑ j : Fin p, ∑ k : Fin p, ∑ l : Fin p,
    (B i j)ᵀ * Mᵀ * (A i j)ᵀ * A k l * M * B k l

@[simp]
theorem nonCentralityMatrix_zero (A : Fin p → Fin p → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin p → Fin p → Matrix (Fin p) (Fin p) ℝ) :
    nonCentralityMatrix A B (0 : Matrix (Fin n) (Fin p) ℝ) = 0 := by
  simp [nonCentralityMatrix]

end QuadraticFormParameters

end Papers.arxiv_2505_00470
