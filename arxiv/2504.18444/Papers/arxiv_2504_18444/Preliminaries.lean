module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinay Kanakeri, Aritra Mitra,
   "Boosting-Enabled Robust System Identification of Partially Observed LTI Systems Under
   Heavy-Tailed Noise", arXiv:2504.18444 (v1), https://arxiv.org/abs/2504.18444. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.OperatorNormFrobenius
public import PaperLib.Probability.Concentration.HansonWright.ComplexHutchinson
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2504_18444.Defs

/-!
# Appendix A: Preliminary Results — Matrix Variance Statistic, Norm Bridges, and Geometric Median

This module formalizes Appendix A of `arXiv:2504.18444v1`,
together with the Frobenius/spectral norm inequalities, rank-1 outer-product Frobenius norm
identities, and random-matrix Markov inequalities used throughout Section 4 and Appendix B.

## Main declarations

- `Papers.arxiv_2504_18444.matrixVar`, `Papers.arxiv_2504_18444.matrixExpectation_finset_sum`:
  Frobenius matrix variance statistic
  $\mathrm{var}(X) \triangleq \mathbb{E}[\|X - \mathbb{E}[X]\|_F^2]$ built on canonical
  `Matrix.matrixExpectation`, and finite-sum linearity of `Matrix.matrixExpectation`.
- `Papers.arxiv_2504_18444.matrixVar_eq_sum_variance`:
  $\mathrm{var}(X) = \sum_{r, c} \mathrm{Var}(X_{r, c})$.
- `Papers.arxiv_2504_18444.matrixVar_eq_expectation_norm_sq_sub`:
  first identity of Lemma 5,
  $\mathrm{var}(X) = \mathbb{E}[\|X\|_F^2] - \|\mathbb{E}[X]\|_F^2$.
- `Papers.arxiv_2504_18444.matrixVar_sum`,
  `Papers.arxiv_2504_18444.expectation_frobenius_norm_sq_sum_eq`:
  additivity of the matrix variance statistic under independence (Lemma 5) and the zero-mean
  second-moment specialization
  $\mathbb{E}[\|\sum_{i \in s} X_i\|_F^2] = \sum_{i \in s} \mathbb{E}[\|X_i\|_F^2]$.
- `Papers.arxiv_2504_18444.frobenius_norm_le_sqrt_card_rows_mul_spectralNorm`:
  Footnote 2 (L350) row-dimension bridge $\|A\|_F \le \sqrt{p} \|A\|_2$ for
  $A \in \mathbb{R}^{p \times q}$.
- `Papers.arxiv_2504_18444.vecMulVec_self_transpose`,
  `Papers.arxiv_2504_18444.posSemidef_vecMulVec_self`,
  `Papers.arxiv_2504_18444.frobenius_norm_sq_vecMulVec`,
  `Papers.arxiv_2504_18444.expectation_frobenius_norm_sq_vecMulVec_indep`:
  symmetry, positive semidefiniteness, Frobenius squared norm
  $\|x y^\top\|_F^2 = \|x\|_2^2 \|y\|_2^2$, and expected squared Frobenius norm under independence
  for canonical rank-1 outer products `Matrix.vecMulVec x y` (Appendix B, L438, L455–459, L474).
- `Papers.arxiv_2504_18444.measureReal_frobenius_norm_sq_ge_le`,
  `Papers.arxiv_2504_18444.measureReal_frobenius_norm_ge_le`:
  Markov's inequality for the squared Frobenius norm of a random matrix
  (Appendix B).
- `Papers.arxiv_2504_18444.lemma_geometric_median`:
  Lemma 6, Minsker's breakdown property of the Frobenius
  geometric median.

## Source correspondence

- `arXiv_V1.tex` (`arXiv:2504.18444v1`):
  - Footnote 2 (L350): `frobenius_norm_le_sqrt_card_rows_mul_spectralNorm`.
  - Appendix A, Lemma 5 (`\label{lemma:var_statistic}`, L388–391):
    `matrixVar`, `matrixVar_eq_sum_variance`, `matrixVar_eq_expectation_norm_sq_sub`,
    `matrixVar_sum`, `expectation_frobenius_norm_sq_sum_eq`.
  - Appendix A, Lemma 6 (`\label{lemma:geometric_median}`, L403–407):
    `lemma_geometric_median`.
  - Appendix B (L433–438, L453–459, L472–475):
    `vecMulVec_self_transpose`, `posSemidef_vecMulVec_self`, `frobenius_norm_sq_vecMulVec`,
    `expectation_frobenius_norm_sq_vecMulVec_indep`,
    `measureReal_frobenius_norm_sq_ge_le`, `measureReal_frobenius_norm_ge_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Real Set
open scoped Matrix BigOperators RealInnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2504_18444

/-! ### 1. Frobenius Norm Formulas, Spectral Norm Bridges, and Rank-1 Outer Products -/

section MatrixNormBridges

/-- The squared Frobenius norm of a real matrix equals the sum of squares of its entries. -/
theorem frobenius_norm_sq_eq_sum_sq {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I J ℝ) :
    ‖A‖ ^ 2 = ∑ r : I, ∑ c : J, (A r c) ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℝ), frobenius_real_inner_eq_sum_mul]
  simp [sq]

/-- Footnote 2 (Section 4, L350): for any $A \in \mathbb{R}^{I \times J}$,
$\|A\|_F \le \sqrt{|I|} \|A\|_2$. -/
theorem frobenius_norm_le_sqrt_card_rows_mul_spectralNorm
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (A : Matrix I J ℝ) :
    ‖A‖ ≤ Real.sqrt (Fintype.card I : ℝ) * spectralNorm A := by
  classical
  have hcol :
      ‖Aᵀ‖ ≤
        Real.sqrt (Fintype.card I : ℝ) *
          @Norm.norm (Matrix J I ℝ) instL2OpNormedAddCommGroup.toNorm Aᵀ :=
    Matrix.frobenius_norm_le_sqrt_card_mul_l2_opNorm (𝕜 := ℝ) Aᵀ
  have hspec :
      @Norm.norm (Matrix J I ℝ) instL2OpNormedAddCommGroup.toNorm Aᵀ = spectralNorm Aᵀ := rfl
  rw [Matrix.frobenius_norm_transpose, hspec, Matrix.spectralNorm_transpose] at hcol
  exact hcol

/-- Symmetry of the self outer product $x x^\top$: $(x x^\top)^\top = x x^\top$. -/
theorem vecMulVec_self_transpose {I : Type*} (x : I → ℝ) :
    (Matrix.vecMulVec x x)ᵀ = Matrix.vecMulVec x x := by
  ext r c
  simp [Matrix.vecMulVec_apply, mul_comm]

/-- A self outer product $x x^\top$ is positive semidefinite (Appendix B.1, L425). -/
theorem posSemidef_vecMulVec_self {I : Type*} [Finite I] (x : I → ℝ) :
    (Matrix.vecMulVec x x).PosSemidef := by
  cases nonempty_fintype I
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨vecMulVec_self_transpose x, fun v ↦ ?_⟩
  have hdot : star v ⬝ᵥ (Matrix.vecMulVec x x) *ᵥ v = (∑ i : I, v i * x i) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq, Finset.sum_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hdot]
  exact sq_nonneg _

/-- Exact Frobenius squared norm of a rank-1 outer product (Appendix B, L438, L459, L474):
$\|x y^\top\|_F^2 = (\sum_{r \in I} x_r^2) (\sum_{c \in J} y_c^2)$. -/
theorem frobenius_norm_sq_vecMulVec {I J : Type*} [Fintype I] [Fintype J]
    (x : I → ℝ) (y : J → ℝ) :
    ‖Matrix.vecMulVec x y‖ ^ 2 = (∑ r : I, (x r) ^ 2) * (∑ c : J, (y c) ^ 2) := by
  rw [frobenius_norm_sq_eq_sum_sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp [Matrix.vecMulVec_apply, mul_pow]

end MatrixNormBridges

/-! ### 2. Matrix Variance Statistic (Appendix A, Lemma 5) -/

section MatrixVarianceStatistic

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma integrable_finset_sum_set {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq :
        (fun ω ↦ ∑ i ∈ insert a s, f i ω) =
          fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω
      exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_set {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) P) :
    (∫ ω, (∑ i ∈ s, f i ω) ∂P) = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq :
        (fun ω ↦ ∑ i ∈ insert a s, f i ω) =
          fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω
      exact Finset.sum_insert ha
    have hint_s : ∀ i ∈ s, Integrable (f i) P :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [heq, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_set s hint_s), Finset.sum_insert ha, ih hint_s]

/-- Linearity of `Matrix.matrixExpectation` over a finite sum of integrable random matrices. -/
theorem matrixExpectation_finset_sum {I J ι : Type*} (P : Measure Ω) (s : Finset ι)
    (X : ι → Ω → Matrix I J ℝ)
    (hInt : ∀ i ∈ s, ∀ r c, Integrable (fun ω ↦ X i ω r c) P) :
    Matrix.matrixExpectation P (fun ω ↦ ∑ i ∈ s, X i ω) =
      ∑ i ∈ s, Matrix.matrixExpectation P (X i) := by
  ext r c
  simp only [Matrix.matrixExpectation_apply, Matrix.sum_apply]
  exact integral_finset_sum_set s fun i hi ↦ hInt i hi r c

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Matrix variance statistic $\mathrm{var}(X) \triangleq \mathbb{E}[\|X - \mathbb{E}[X]\|_F^2]$
from Appendix A, Lemma 5 (`\label{lemma:var_statistic}`, L388–390). -/
def matrixVar (P : Measure Ω) (X : Ω → Matrix I J ℝ) : ℝ :=
  ∫ ω, ‖X ω - Matrix.matrixExpectation P X‖ ^ 2 ∂P

/-- Unfolding lemma for `matrixVar`. -/
theorem matrixVar_def (P : Measure Ω) (X : Ω → Matrix I J ℝ) :
    matrixVar P X = ∫ ω, ‖X ω - Matrix.matrixExpectation P X‖ ^ 2 ∂P := by rfl

/-- When $\mathbb{E}[X] = 0$, $\mathrm{var}(X) = \mathbb{E}[\|X\|_F^2]$. -/
theorem matrixVar_of_matrixExpectation_eq_zero (P : Measure Ω) (X : Ω → Matrix I J ℝ)
    (h0 : Matrix.matrixExpectation P X = 0) :
    matrixVar P X = ∫ ω, ‖X ω‖ ^ 2 ∂P := by
  rw [matrixVar_def, h0]
  simp

/-- For a square-integrable random matrix $X$, its Frobenius squared norm $\|X\|_F^2$ is
integrable. -/
theorem integrable_frobenius_norm_sq (P : Measure Ω) {X : Ω → Matrix I J ℝ}
    (hX : ∀ r c, MemLp (fun ω ↦ X ω r c) 2 P) :
    Integrable (fun ω ↦ ‖X ω‖ ^ 2) P := by
  have heq : (fun ω ↦ ‖X ω‖ ^ 2) = fun ω ↦ ∑ r : I, ∑ c : J, (X ω r c) ^ 2 := by
    ext ω
    exact frobenius_norm_sq_eq_sum_sq (X ω)
  rw [heq]
  refine integrable_finset_sum_set Finset.univ fun r _ ↦ ?_
  refine integrable_finset_sum_set Finset.univ fun c _ ↦ ?_
  exact (hX r c).integrable_sq

/-- Entrywise variance decomposition of `matrixVar`:
$\mathrm{var}(X) = \sum_{r \in I} \sum_{c \in J} \mathrm{Var}(X_{r, c})$. -/
theorem matrixVar_eq_sum_variance [IsFiniteMeasure P] {X : Ω → Matrix I J ℝ}
    (hX : ∀ r c, MemLp (fun ω ↦ X ω r c) 2 P) :
    matrixVar P X = ∑ r : I, ∑ c : J, variance (fun ω ↦ X ω r c) P := by
  rw [matrixVar_def]
  have heq :
      (fun ω ↦ ‖X ω - Matrix.matrixExpectation P X‖ ^ 2) =
        fun ω ↦ ∑ r : I, ∑ c : J, (X ω r c - ∫ ω', X ω' r c ∂P) ^ 2 := by
    ext ω
    rw [frobenius_norm_sq_eq_sum_sq]
    simp only [Matrix.sub_apply, Matrix.matrixExpectation_apply]
  rw [heq, integral_finset_sum_set Finset.univ]
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [integral_finset_sum_set Finset.univ]
    · refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [variance_eq_integral (hX r c).aemeasurable]
    · intro c _
      exact ((hX r c).sub (memLp_const _)).integrable_sq
  · intro r _
    refine integrable_finset_sum_set Finset.univ fun c _ ↦ ?_
    exact ((hX r c).sub (memLp_const _)).integrable_sq

/-- First identity of Lemma 5 (`\label{lemma:var_statistic}`, L389):
$\mathrm{var}(X) = \mathbb{E}[\|X - \mathbb{E}[X]\|_F^2] =
\mathbb{E}[\|X\|_F^2] - \|\mathbb{E}[X]\|_F^2$. -/
theorem matrixVar_eq_expectation_norm_sq_sub [IsProbabilityMeasure P] {X : Ω → Matrix I J ℝ}
    (hX : ∀ r c, MemLp (fun ω ↦ X ω r c) 2 P) :
    matrixVar P X = (∫ ω, ‖X ω‖ ^ 2 ∂P) - ‖Matrix.matrixExpectation P X‖ ^ 2 := by
  rw [matrixVar_eq_sum_variance hX]
  have hL :
      (∫ ω, ‖X ω‖ ^ 2 ∂P) = ∑ r : I, ∑ c : J, ∫ ω, (X ω r c) ^ 2 ∂P := by
    have heq : (fun ω ↦ ‖X ω‖ ^ 2) = fun ω ↦ ∑ r : I, ∑ c : J, (X ω r c) ^ 2 := by
      ext ω
      exact frobenius_norm_sq_eq_sum_sq (X ω)
    rw [heq, integral_finset_sum_set Finset.univ]
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [integral_finset_sum_set Finset.univ]
      intro c _
      exact (hX r c).integrable_sq
    · intro r _
      exact integrable_finset_sum_set Finset.univ fun c _ ↦ (hX r c).integrable_sq
  have hR :
      ‖Matrix.matrixExpectation P X‖ ^ 2 =
        ∑ r : I, ∑ c : J, (∫ ω, X ω r c ∂P) ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_sq]
    simp only [Matrix.matrixExpectation_apply]
  rw [hL, hR, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  exact variance_eq_sub (hX r c)

/-- Second identity of Lemma 5 (`\label{lemma:var_statistic}`, L389–390):
for a collection $\{X_i\}_{i \in s}$ of entrywise pairwise independent random matrices with finite
second moment,
$\mathrm{var}(\sum_{i \in s} X_i) = \sum_{i \in s} \mathrm{var}(X_i)$. -/
theorem matrixVar_sum [IsFiniteMeasure P] {ι : Type*} (s : Finset ι)
    (X : ι → Ω → Matrix I J ℝ)
    (hX : ∀ i ∈ s, ∀ r c, MemLp (fun ω ↦ X i ω r c) 2 P)
    (hIndep : ∀ r c,
      Set.Pairwise (s : Set ι) fun i j ↦
        IndepFun (fun ω ↦ X i ω r c) (fun ω ↦ X j ω r c) P) :
    matrixVar P (fun ω ↦ ∑ i ∈ s, X i ω) = ∑ i ∈ s, matrixVar P (X i) := by
  have hsum_memLp : ∀ r c, MemLp (fun ω ↦ (∑ i ∈ s, X i ω) r c) 2 P := by
    intro r c
    have heq : (fun ω ↦ (∑ i ∈ s, X i ω) r c) = ∑ i ∈ s, fun ω ↦ X i ω r c := by
      ext ω
      simp [Matrix.sum_apply]
    rw [heq]
    exact memLp_finsetSum' s fun i hi ↦ hX i hi r c
  rw [matrixVar_eq_sum_variance hsum_memLp]
  have hvar_rc : ∀ r c,
      variance (fun ω ↦ (∑ i ∈ s, X i ω) r c) P =
        ∑ i ∈ s, variance (fun ω ↦ X i ω r c) P := by
    intro r c
    have heq : (fun ω ↦ (∑ i ∈ s, X i ω) r c) = ∑ i ∈ s, fun ω ↦ X i ω r c := by
      ext ω
      simp [Matrix.sum_apply]
    rw [heq]
    exact IndepFun.variance_sum (fun i hi ↦ hX i hi r c) (hIndep r c)
  simp_rw [hvar_rc]
  have hcomm1 :
      (∑ r : I, ∑ c : J, ∑ i ∈ s, variance (fun ω ↦ X i ω r c) P) =
        ∑ r : I, ∑ i ∈ s, ∑ c : J, variance (fun ω ↦ X i ω r c) P := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    exact Finset.sum_comm
  have hcomm2 :
      (∑ r : I, ∑ i ∈ s, ∑ c : J, variance (fun ω ↦ X i ω r c) P) =
        ∑ i ∈ s, ∑ r : I, ∑ c : J, variance (fun ω ↦ X i ω r c) P :=
    Finset.sum_comm
  rw [hcomm1, hcomm2]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  exact (matrixVar_eq_sum_variance (hX i hi)).symm

/-- Zero-mean specialization of Lemma 5, used in
Appendix B (L435, L454, L473): if $\{X_i\}_{i \in s}$ are entrywise pairwise independent
zero-mean random matrices with finite second moment, then
$\mathbb{E}[\|\sum_{i \in s} X_i\|_F^2] = \sum_{i \in s} \mathbb{E}[\|X_i\|_F^2]$. -/
theorem expectation_frobenius_norm_sq_sum_eq [IsProbabilityMeasure P] {ι : Type*} (s : Finset ι)
    (X : ι → Ω → Matrix I J ℝ)
    (hX : ∀ i ∈ s, ∀ r c, MemLp (fun ω ↦ X i ω r c) 2 P)
    (hIndep : ∀ r c,
      Set.Pairwise (s : Set ι) fun i j ↦
        IndepFun (fun ω ↦ X i ω r c) (fun ω ↦ X j ω r c) P)
    (hZero : ∀ i ∈ s, Matrix.matrixExpectation P (X i) = 0) :
    (∫ ω, ‖∑ i ∈ s, X i ω‖ ^ 2 ∂P) = ∑ i ∈ s, ∫ ω, ‖X i ω‖ ^ 2 ∂P := by
  have hsum_zero : Matrix.matrixExpectation P (fun ω ↦ ∑ i ∈ s, X i ω) = 0 := by
    rw [matrixExpectation_finset_sum P s X fun i hi r c ↦ (hX i hi r c).integrable one_le_two]
    exact Finset.sum_eq_zero hZero
  rw [← matrixVar_of_matrixExpectation_eq_zero P _ hsum_zero,
    matrixVar_sum s X hX hIndep]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  exact matrixVar_of_matrixExpectation_eq_zero P (X i) (hZero i hi)

/-- Expected squared Frobenius norm of a rank-1 outer product of two independent random vectors
(Appendix B.1.1 L455 and Appendix B.1.2 L474):
$\mathbb{E}[\|x y^\top\|_F^2] = \mathbb{E}[\|x\|_2^2] \, \mathbb{E}[\|y\|_2^2]$. -/
theorem expectation_frobenius_norm_sq_vecMulVec_indep {x : Ω → I → ℝ} {y : Ω → J → ℝ}
    (hx : ∀ r, MemLp (fun ω ↦ x ω r) 2 P)
    (hy : ∀ c, MemLp (fun ω ↦ y ω c) 2 P)
    (hxy : IndepFun (fun ω ↦ ∑ r : I, (x ω r) ^ 2) (fun ω ↦ ∑ c : J, (y ω c) ^ 2) P) :
    (∫ ω, ‖Matrix.vecMulVec (x ω) (y ω)‖ ^ 2 ∂P) =
      (∫ ω, (∑ r : I, (x ω r) ^ 2) ∂P) * (∫ ω, (∑ c : J, (y ω c) ^ 2) ∂P) := by
  have heq :
      (fun ω ↦ ‖Matrix.vecMulVec (x ω) (y ω)‖ ^ 2) =
        ((fun ω ↦ ∑ r : I, (x ω r) ^ 2) * (fun ω ↦ ∑ c : J, (y ω c) ^ 2)) := by
    ext ω
    exact frobenius_norm_sq_vecMulVec (x ω) (y ω)
  have hx_int : Integrable (fun ω ↦ ∑ r : I, (x ω r) ^ 2) P :=
    integrable_finset_sum_set Finset.univ fun r _ ↦ (hx r).integrable_sq
  have hy_int : Integrable (fun ω ↦ ∑ c : J, (y ω c) ^ 2) P :=
    integrable_finset_sum_set Finset.univ fun c _ ↦ (hy c).integrable_sq
  rw [heq]
  exact IndepFun.integral_mul_eq_mul_integral hxy
    hx_int.aestronglyMeasurable hy_int.aestronglyMeasurable

end MatrixVarianceStatistic

/-! ### 3. Random-Matrix Markov Inequality and Geometric Median Breakdown (Lemma 6) -/

section MarkovAndGeometricMedian

variable {Ω I J : Type*} [MeasurableSpace Ω] [Fintype I] [Fintype J]

/-- Markov's inequality for the squared Frobenius norm of a random matrix
(Appendix B):
for any $\gamma > 0$, $\mathbb{P}(\|X\|_F^2 \ge \gamma^2) \le \mathbb{E}[\|X\|_F^2] / \gamma^2$. -/
theorem measureReal_frobenius_norm_sq_ge_le (P : Measure Ω) {X : Ω → Matrix I J ℝ}
    (hInt : Integrable (fun ω ↦ ‖X ω‖ ^ 2) P) {γ : ℝ} (hγ : 0 < γ) :
    P.real {ω | γ ^ 2 ≤ ‖X ω‖ ^ 2} ≤ (∫ ω, ‖X ω‖ ^ 2 ∂P) / γ ^ 2 := by
  have hγ2 : 0 < γ ^ 2 := sq_pos_of_pos hγ
  have hmarkov :
      γ ^ 2 * P.real {ω | γ ^ 2 ≤ ‖X ω‖ ^ 2} ≤ ∫ ω, ‖X ω‖ ^ 2 ∂P :=
    mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun ω ↦ sq_nonneg ‖X ω‖) hInt (γ ^ 2)
  rwa [le_div_iff₀' hγ2]

/-- Markov's inequality for the Frobenius norm of a random matrix:
for any $\gamma > 0$, $\mathbb{P}(\|X\|_F \ge \gamma) \le \mathbb{E}[\|X\|_F^2] / \gamma^2$. -/
theorem measureReal_frobenius_norm_ge_le (P : Measure Ω) {X : Ω → Matrix I J ℝ}
    (hInt : Integrable (fun ω ↦ ‖X ω‖ ^ 2) P) {γ : ℝ} (hγ : 0 < γ) :
    P.real {ω | γ ≤ ‖X ω‖} ≤ (∫ ω, ‖X ω‖ ^ 2 ∂P) / γ ^ 2 := by
  have hset : {ω | γ ≤ ‖X ω‖} = {ω | γ ^ 2 ≤ ‖X ω‖ ^ 2} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    exact (sq_le_sq₀ hγ.le (norm_nonneg (X ω))).symm
  rw [hset]
  exact measureReal_frobenius_norm_sq_ge_le P hInt hγ

/-- Appendix A, Lemma 6 (`\label{lemma:geometric_median}`, L403–406; Minsker 2015, Lemma 2.1):
let $A_1, \ldots, A_K \in \mathbb{R}^{I \times J}$ and let $A_*$ be a geometric median with respect
to the Frobenius norm (`A_star ∈ empiricalFrechetMedianSet A`). For any $\alpha \in (0, 1/2)$,
$r > 0$, and $A_0 \in \mathbb{R}^{I \times J}$, if $\|A_* - A_0\|_F > C_\alpha r$ where
$C_\alpha = (1 - \alpha)\sqrt{1 / (1 - 2\alpha)} = \mathrm{minskerConst}\, \alpha$, then there
exists a subset $J_{\mathrm{bad}} \subseteq \mathrm{Fin}\, K$ of cardinality
$|J_{\mathrm{bad}}| > \alpha K$ such that $\|A_j - A_0\|_F > r$ for all
$j \in J_{\mathrm{bad}}$. -/
theorem lemma_geometric_median {K : ℕ} [NeZero K]
    (A : Fin K → Matrix I J ℝ) {A_star A_0 : Matrix I J ℝ}
    (hA_star : A_star ∈ empiricalFrechetMedianSet A)
    {α r : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1 / 2) (hr : 0 < r)
    (hdist : minskerConst α * r < ‖A_star - A_0‖) :
    ∃ J_bad : Finset (Fin K),
      α * (K : ℝ) < (J_bad.card : ℝ) ∧ ∀ j ∈ J_bad, r < ‖A j - A_0‖ := by
  let _ : InnerProductSpace ℝ (Matrix I J ℝ) := Matrix.frobeniusInnerProductSpace
  refine ⟨Finset.univ.filter fun j : Fin K ↦ r < ‖A j - A_0‖, ?_, ?_⟩
  · have h :=
      lt_card_of_lt_norm_sub_mem_empiricalFrechetMedianSet
        (x := A) (y_star := A_star) (μ := A_0) hA_star hα₀ hα₁ hr hdist
    simpa using h
  · intro j hj
    exact (Finset.mem_filter.mp hj).2

end MarkovAndGeometricMedian

end Papers.arxiv_2504_18444
