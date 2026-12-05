module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianyi Wang, Guanghui Wang, Zhaojun Wang,
   Changliang Zou, "Power Enhancement of Permutation-Augmented Partial-Correlation Tests via
   Fixed-Row Permutations", arXiv:2506.02906 (v1), https://arxiv.org/abs/2506.02906. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.Rank
public import PaperLib.Statistics.Resampling.PermutationTest
public import TauCeti.Probability.Quantile

import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Fixed-Row Permutation Partial-Correlation Tests

Foundational definitions for fixed-row permutation subgroups, row-permutation actions on Euclidean
vectors and design matrices, orthogonal projection residuals, paired F-statistics, the
transferability condition, conformal p-values, residual quantiles, and rank criteria.

## Main declarations

- `Papers.«arxiv-2506.02906».fixedRowSubgroup`: Subgroup $\mathcal{S}_{n \mid \mathcal{R}}$ of
  permutations fixing every index in $\mathcal{R} \subseteq \mathrm{Fin}\, n$.
- `Papers.«arxiv-2506.02906».fixedRowFiber`: Fiber
  $\mathcal{S}_{n \mid \mathcal{R}, k \to j} =
  \{\pi \in \mathcal{S}_{n \mid \mathcal{R}} \mid \pi(j) = k\}$.
- `Papers.«arxiv-2506.02906».permVec`, `Papers.«arxiv-2506.02906».permRows`: Left row-permutation
  actions $(P_\pi v)_i = v_{\pi(i)}$ and $(P_\pi M)_{ij} = M_{\pi(i), j}$.
- `Papers.«arxiv-2506.02906».colSpace`, `Papers.«arxiv-2506.02906».augSpace`,
  `Papers.«arxiv-2506.02906».residProj`, `Papers.«arxiv-2506.02906».residNormSq`: Column spaces
  and squared orthogonal residual norms $\|(I - H_K) y\|_2^2$.
- `Papers.«arxiv-2506.02906».pairedFStatLeft`, `Papers.«arxiv-2506.02906».pairedFStatRight`:
  Paired F-statistics $(T_{i,0}, T_{0,i})$.
- `Papers.«arxiv-2506.02906».SatisfiesTransferability`: Transferability condition on paired test
  statistics.
- `Papers.«arxiv-2506.02906».conformalPValue`: Conformal p-value with half-tie adjustment.
- `Papers.«arxiv-2506.02906».collinearityResidSq`,
  `Papers.«arxiv-2506.02906».collinearityResidQuantile`,
  `Papers.«arxiv-2506.02906».collinearityProb`, `Papers.«arxiv-2506.02906».rankCriterion`:
  Squared collinearity residual $D_{\mathcal{R}}(\pi)$, quantile $F_{D_{\mathcal{R}}}^{-1}(\alpha)$,
  collinearity probability, and rank criterion $\mu_{\mathcal{R}}(Z)$.

## Source correspondence

- Section 2.1 (`sec:restrict`), `fixedRowSubgroup`, `permRows`.
- Section 1.1 (`eq:F`, `eq:pval`), `pairedFStatLeft`, `pairedFStatRight`, `conformalPValue`.
- Section 2.2 (`condition:transfer`), `SatisfiesTransferability`.
- Section 2.3 (`prop:angle`, `prop:rank`), `collinearityResidSq`, `collinearityResidQuantile`,
  `collinearityProb`, `rankCriterion`.

## Formalization notes

None.
-/

namespace Papers.arxiv_2506_02906

open MeasureTheory ProbabilityTheory
open scoped ENNReal

public section

/-! ### Fixed-Row Permutation Subgroup and Fiber Decomposition -/

/-- The subgroup $\mathcal{S}_{n \mid \mathcal{R}} \le \mathcal{S}_n$ of permutations fixing
every row index in $\mathcal{R}$. -/
def fixedRowSubgroup {n : ℕ} (R : Finset (Fin n)) : Subgroup (Equiv.Perm (Fin n)) :=
  fixingSubgroup (Equiv.Perm (Fin n)) (R : Set (Fin n))

theorem fixedRowSubgroup_def {n : ℕ} (R : Finset (Fin n)) :
    fixedRowSubgroup R = fixingSubgroup (Equiv.Perm (Fin n)) (R : Set (Fin n)) := by
  simp only [fixedRowSubgroup]

@[simp]
theorem mem_fixedRowSubgroup_iff {n : ℕ} {R : Finset (Fin n)} {π : Equiv.Perm (Fin n)} :
    π ∈ fixedRowSubgroup R ↔ ∀ i ∈ R, π i = i := by
  simp [fixedRowSubgroup, mem_fixingSubgroup_iff]

/-- The subset
$\mathcal{S}_{n \mid \mathcal{R}, k \to j} \subseteq \mathcal{S}_{n \mid \mathcal{R}}$
of restricted permutations mapping index $j$ to index $k$ (so row $k$ moves to row $j$ under
$P_\pi$). -/
def fixedRowFiber {n : ℕ} (R : Finset (Fin n)) (k j : Fin n) : Set (Equiv.Perm (Fin n)) :=
  {π | π ∈ fixedRowSubgroup R ∧ π j = k}

theorem fixedRowFiber_def {n : ℕ} (R : Finset (Fin n)) (k j : Fin n) :
    fixedRowFiber R k j = {π | π ∈ fixedRowSubgroup R ∧ π j = k} := by
  simp only [fixedRowFiber]

@[simp]
theorem mem_fixedRowFiber_iff {n : ℕ} {R : Finset (Fin n)} {k j : Fin n}
    {π : Equiv.Perm (Fin n)} :
    π ∈ fixedRowFiber R k j ↔ π ∈ fixedRowSubgroup R ∧ π j = k := by
  simp only [fixedRowFiber, Set.mem_ofPred_eq]

theorem fixedRowFiber_self_eq {n : ℕ} (R : Finset (Fin n)) (k : Fin n) :
    fixedRowFiber R k k = (fixedRowSubgroup (insert k R) : Set (Equiv.Perm (Fin n))) := by
  ext π
  simp only [mem_fixedRowFiber_iff, SetLike.mem_coe, mem_fixedRowSubgroup_iff, Finset.mem_insert,
    forall_eq_or_imp]
  tauto

theorem fixedRowFiber_disjoint {n : ℕ} (R : Finset (Fin n)) {k₁ k₂ j : Fin n} (h : k₁ ≠ k₂) :
    Disjoint (fixedRowFiber R k₁ j) (fixedRowFiber R k₂ j) := by
  rw [Set.disjoint_left]
  intro π h₁ h₂
  exact h ((mem_fixedRowFiber_iff.mp h₁).2.symm.trans (mem_fixedRowFiber_iff.mp h₂).2)

theorem fixedRowFiber_disjoint_target {n : ℕ} (R : Finset (Fin n)) {k j₁ j₂ : Fin n}
    (h : j₁ ≠ j₂) :
    Disjoint (fixedRowFiber R k j₁) (fixedRowFiber R k j₂) := by
  rw [Set.disjoint_left]
  intro π h₁ h₂
  exact h (π.injective ((mem_fixedRowFiber_iff.mp h₁).2.trans (mem_fixedRowFiber_iff.mp h₂).2.symm))

theorem iUnion_fixedRowFiber_eq {n : ℕ} (R : Finset (Fin n)) {k : Fin n} (hk : k ∉ R) :
    (⋃ j ∈ (Finset.univ \ R), fixedRowFiber R k j) =
      (fixedRowSubgroup R : Set (Equiv.Perm (Fin n))) := by
  ext π
  simp only [Set.mem_iUnion, mem_fixedRowFiber_iff, Finset.mem_sdiff, Finset.mem_univ, true_and,
    SetLike.mem_coe]
  refine ⟨fun ⟨_, _, hπ, _⟩ ↦ hπ, fun hπ ↦ ?_⟩
  refine ⟨π.symm k, ?_, hπ, Equiv.apply_symm_apply π k⟩
  intro hmem
  have hfix : π (π.symm k) = π.symm k := (mem_fixedRowSubgroup_iff.mp hπ) _ hmem
  rw [Equiv.apply_symm_apply] at hfix
  exact hk (hfix ▸ hmem)

theorem mul_swap_mem_fixedRowSubgroup_insert {n : ℕ} {R : Finset (Fin n)} {k j : Fin n}
    (hk : k ∉ R) (hj : j ∉ R) {π : Equiv.Perm (Fin n)} (hπ : π ∈ fixedRowFiber R k j) :
    π * Equiv.swap k j ∈ fixedRowSubgroup (insert k R) := by
  rw [mem_fixedRowFiber_iff, mem_fixedRowSubgroup_iff] at hπ
  rw [mem_fixedRowSubgroup_iff]
  intro i hi
  rcases Finset.mem_insert.mp hi with rfl | hiR
  · simp [Equiv.Perm.mul_apply, hπ.2]
  · have hik : i ≠ k := fun h ↦ hk (h ▸ hiR)
    have hij : i ≠ j := fun h ↦ hj (h ▸ hiR)
    simp [Equiv.Perm.mul_apply, hπ.1 i hiR, Equiv.swap_apply_of_ne_of_ne hik hij]

theorem mul_swap_mem_fixedRowFiber {n : ℕ} {R : Finset (Fin n)} {k j : Fin n}
    (hk : k ∉ R) (hj : j ∉ R) {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ fixedRowSubgroup (insert k R)) :
    σ * Equiv.swap k j ∈ fixedRowFiber R k j := by
  rw [mem_fixedRowSubgroup_iff] at hσ
  rw [mem_fixedRowFiber_iff]
  refine ⟨?_, ?_⟩
  · rw [mem_fixedRowSubgroup_iff]
    intro i hiR
    have hik : i ≠ k := fun h ↦ hk (h ▸ hiR)
    have hij : i ≠ j := fun h ↦ hj (h ▸ hiR)
    simp [Equiv.Perm.mul_apply, hσ i (Finset.mem_insert_of_mem hiR),
      Equiv.swap_apply_of_ne_of_ne hik hij]
  · simp [Equiv.Perm.mul_apply, hσ k (Finset.mem_insert_self k R)]

/-- Bijection
$\mathcal{S}_{n \mid \mathcal{R}, k \to j} \simeq \mathcal{S}_{n \mid \mathcal{R} \cup \{k\}}$
given by right multiplication with the transposition $\tau_{k,j}$ (corresponding to left matrix
multiplication by $P_{k \leftrightarrow j}$). -/
noncomputable def fixedRowFiberEquiv {n : ℕ} {R : Finset (Fin n)} {k j : Fin n}
    (hk : k ∉ R) (hj : j ∉ R) :
    fixedRowFiber R k j ≃ fixedRowSubgroup (insert k R) where
  toFun π := ⟨π.1 * Equiv.swap k j, mul_swap_mem_fixedRowSubgroup_insert hk hj π.2⟩
  invFun σ := ⟨σ.1 * Equiv.swap k j, mul_swap_mem_fixedRowFiber hk hj σ.2⟩
  left_inv π := by
    ext
    simp [mul_assoc]
  right_inv σ := by
    ext
    simp [mul_assoc]

/-! ### Row-Permutation Actions and Column Spaces -/

/-- Left row-permutation action $(P_\pi v)_i = v_{\pi(i)}$ on $\mathbb{R}^n$. -/
noncomputable def permVec {n : ℕ} (π : Equiv.Perm (Fin n)) (v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ v (π i))

theorem permVec_def {n : ℕ} (π : Equiv.Perm (Fin n)) (v : EuclideanSpace ℝ (Fin n)) :
    permVec π v = WithLp.toLp 2 (fun i ↦ v (π i)) := by
  simp only [permVec]

@[simp]
theorem permVec_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    permVec π v i = v (π i) := by
  simp only [permVec]

@[simp]
theorem permVec_one {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    permVec 1 v = v := by
  ext i
  simp

@[simp]
theorem permVec_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (v : EuclideanSpace ℝ (Fin n)) :
    permVec (σ * τ) v = permVec τ (permVec σ v) := by
  ext i
  simp [Equiv.Perm.mul_apply]

@[simp]
theorem permVec_add {n : ℕ} (π : Equiv.Perm (Fin n)) (u v : EuclideanSpace ℝ (Fin n)) :
    permVec π (u + v) = permVec π u + permVec π v := by
  ext i
  simp

@[simp]
theorem permVec_sub {n : ℕ} (π : Equiv.Perm (Fin n)) (u v : EuclideanSpace ℝ (Fin n)) :
    permVec π (u - v) = permVec π u - permVec π v := by
  ext i
  simp

@[simp]
theorem permVec_smul {n : ℕ} (π : Equiv.Perm (Fin n)) (c : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    permVec π (c • v) = c • permVec π v := by
  ext i
  simp

theorem permVec_inner {n : ℕ} (π : Equiv.Perm (Fin n)) (u v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (permVec π u) (permVec π v) = inner ℝ u v := by
  simp only [PiLp.inner_apply, permVec_apply, RCLike.inner_apply, conj_trivial]
  exact Equiv.sum_comp π (fun i ↦ v i * u i)

@[simp]
theorem permVec_norm {n : ℕ} (π : Equiv.Perm (Fin n)) (v : EuclideanSpace ℝ (Fin n)) :
    ‖permVec π v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, permVec_inner]

/-- Left row-permutation action $(P_\pi M)_{ij} = M_{\pi(i), j}$ on $n \times p$ matrices. -/
def permRows {n p : ℕ} (π : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin p) ℝ) :
    Matrix (Fin n) (Fin p) ℝ :=
  Matrix.of fun i j ↦ M (π i) j

theorem permRows_def {n p : ℕ} (π : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin p) ℝ) :
    permRows π M = Matrix.of fun i j ↦ M (π i) j := by
  simp only [permRows]

@[simp]
theorem permRows_apply {n p : ℕ} (π : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin p) ℝ)
    (i : Fin n) (j : Fin p) :
    permRows π M i j = M (π i) j := by
  simp only [permRows, Matrix.of_apply]

@[simp]
theorem permRows_one {n p : ℕ} (M : Matrix (Fin n) (Fin p) ℝ) :
    permRows 1 M = M := by
  ext i j
  simp

@[simp]
theorem permRows_mul {n p : ℕ} (σ τ : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin p) ℝ) :
    permRows (σ * τ) M = permRows τ (permRows σ M) := by
  ext i j
  simp [Equiv.Perm.mul_apply]

theorem permRows_eq_permMatrix_mul {n p : ℕ} (π : Equiv.Perm (Fin n))
    (M : Matrix (Fin n) (Fin p) ℝ) :
    permRows π M = π.permMatrix ℝ * M := by
  ext i j
  simp [permRows_apply, Equiv.Perm.permMatrix, Matrix.mul_apply]

/-- Column $j$ of an $n \times p$ matrix as an element of $\mathbb{R}^n$. -/
noncomputable def matrixCol {n p : ℕ} (M : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ M i j)

@[simp]
theorem matrixCol_apply {n p : ℕ} (M : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) (i : Fin n) :
    matrixCol M j i = M i j := by
  simp only [matrixCol]

@[simp]
theorem permVec_matrixCol {n p : ℕ} (π : Equiv.Perm (Fin n))
    (M : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) :
    permVec π (matrixCol M j) = matrixCol (permRows π M) j := by
  ext i
  simp

/-- Column space $\mathcal{C}(M) \subseteq \mathbb{R}^n$ of a matrix $M$. -/
noncomputable def colSpace {n p : ℕ} (M : Matrix (Fin n) (Fin p) ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℝ (Set.range (matrixCol M))

theorem colSpace_def {n p : ℕ} (M : Matrix (Fin n) (Fin p) ℝ) :
    colSpace M = Submodule.span ℝ (Set.range (matrixCol M)) := by
  simp only [colSpace]

/-- Augmented column space $\mathcal{C}(X, Z, Z') \subseteq \mathbb{R}^n$. -/
noncomputable def augSpace {n p : ℕ} (X : EuclideanSpace ℝ (Fin n))
    (Z Z' : Matrix (Fin n) (Fin p) ℝ) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  (ℝ ∙ X) ⊔ colSpace Z ⊔ colSpace Z'

theorem augSpace_def {n p : ℕ} (X : EuclideanSpace ℝ (Fin n))
    (Z Z' : Matrix (Fin n) (Fin p) ℝ) :
    augSpace X Z Z' = (ℝ ∙ X) ⊔ colSpace Z ⊔ colSpace Z' := by
  simp only [augSpace]

/-- Orthogonal residual projection $(I - H_K) y$ onto $K^\perp$. -/
noncomputable def residProj {n : ℕ} (K : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  Kᗮ.starProjection y

theorem residProj_def {n : ℕ} (K : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n)) :
    residProj K y = Kᗮ.starProjection y := by
  simp only [residProj]

/-- Squared Euclidean norm $\|(I - H_K) y\|_2^2$ of the orthogonal residual. -/
noncomputable def residNormSq {n : ℕ} (K : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖residProj K y‖ ^ 2

theorem residNormSq_def {n : ℕ} (K : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n)) :
    residNormSq K y = ‖residProj K y‖ ^ 2 := by
  simp only [residNormSq]

@[simp]
theorem residNormSq_nonneg {n : ℕ} (K : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ residNormSq K y :=
  sq_nonneg _

theorem residNormSq_eq_zero_of_mem {n : ℕ} {K : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ K) :
    residNormSq K y = 0 := by
  have hproj : K.starProjection y = y := Submodule.starProjection_eq_self_iff.mpr hy
  simp [residNormSq_def, residProj_def, Submodule.starProjection_orthogonal, hproj]

theorem residNormSq_anti {n : ℕ} {K₁ K₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hK : K₁ ≤ K₂) (y : EuclideanSpace ℝ (Fin n)) :
    residNormSq K₂ y ≤ residNormSq K₁ y := by
  have hdiff_mem : K₂.starProjection y - K₁.starProjection y ∈ K₂ :=
    Submodule.sub_mem K₂ (Submodule.starProjection_apply_mem K₂ y)
      (hK (Submodule.starProjection_apply_mem K₁ y))
  have horth : inner ℝ (y - K₂.starProjection y) (K₂.starProjection y - K₁.starProjection y) = 0 :=
    Submodule.starProjection_inner_eq_zero y _ hdiff_mem
  have hsplit : y - K₁.starProjection y =
      (y - K₂.starProjection y) + (K₂.starProjection y - K₁.starProjection y) := by
    abel
  have hpyth : ‖y - K₁.starProjection y‖ ^ 2 =
      ‖y - K₂.starProjection y‖ ^ 2 + ‖K₂.starProjection y - K₁.starProjection y‖ ^ 2 := by
    rw [hsplit, norm_add_sq_real, horth]
    ring
  rw [residNormSq_def, residNormSq_def, residProj_def, residProj_def,
    Submodule.starProjection_orthogonal, Submodule.starProjection_orthogonal,
    sub_apply, sub_apply, ContinuousLinearMap.id_apply, hpyth]
  linarith [sq_nonneg ‖K₂.starProjection y - K₁.starProjection y‖]

/-! ### Paired F-Statistics, Transferability, and Conformal P-Value -/

/-- General bivariate paired test statistic $T(P_{\pi_1}, P_{\pi_2}; X, Z, \epsilon)$ for the
paired F-statistic family (Section 1.1, Eq. 1). -/
noncomputable def pairedFStatKernel {n p : ℕ} (π₁ π₂ : Equiv.Perm (Fin n))
    (X : EuclideanSpace ℝ (Fin n)) (Z : Matrix (Fin n) (Fin p) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  residNormSq (augSpace (permVec π₂ X) (permRows π₂ Z) (permRows π₁ Z)) y

theorem pairedFStatKernel_def {n p : ℕ} (π₁ π₂ : Equiv.Perm (Fin n))
    (X : EuclideanSpace ℝ (Fin n)) (Z : Matrix (Fin n) (Fin p) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    pairedFStatKernel π₁ π₂ X Z y =
      residNormSq (augSpace (permVec π₂ X) (permRows π₂ Z) (permRows π₁ Z)) y := by
  simp only [pairedFStatKernel]

/-- Left paired F-statistic $T_{i,0} = \|(I - H_{X, Z, P_{\pi_i} Z}) Y\|_2^2$. -/
noncomputable def pairedFStatLeft {n p : ℕ} (π : Equiv.Perm (Fin n))
    (X : EuclideanSpace ℝ (Fin n)) (Z : Matrix (Fin n) (Fin p) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  pairedFStatKernel π 1 X Z y

theorem pairedFStatLeft_def {n p : ℕ} (π : Equiv.Perm (Fin n))
    (X : EuclideanSpace ℝ (Fin n)) (Z : Matrix (Fin n) (Fin p) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    pairedFStatLeft π X Z y = residNormSq (augSpace X Z (permRows π Z)) y := by
  simp [pairedFStatLeft, pairedFStatKernel]

/-- Right paired F-statistic $T_{0,i} = \|(I - H_{P_{\pi_i} X, Z, P_{\pi_i} Z}) Y\|_2^2$. -/
noncomputable def pairedFStatRight {n p : ℕ} (π : Equiv.Perm (Fin n))
    (X : EuclideanSpace ℝ (Fin n)) (Z : Matrix (Fin n) (Fin p) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  pairedFStatKernel 1 π X Z y

theorem pairedFStatRight_def {n p : ℕ} (π : Equiv.Perm (Fin n))
    (X : EuclideanSpace ℝ (Fin n)) (Z : Matrix (Fin n) (Fin p) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    pairedFStatRight π X Z y = residNormSq (augSpace (permVec π X) Z (permRows π Z)) y := by
  simp only [pairedFStatRight, pairedFStatKernel, permRows_one, augSpace_def]
  congr 1
  ac_rfl

/-- Transferability condition (Condition 1): for all permutations
$\pi_i, \pi_j, \sigma \in \mathcal{S}_n$,
$T(P_{\pi_i}, P_{\pi_j}; X, Z, P_\sigma \epsilon) =
T(P_\sigma^{-1} P_{\pi_i}, P_\sigma^{-1} P_{\pi_j}; X, Z, \epsilon)$.
Under $(P_\pi v)_i = v_{\pi(i)}$, $P_\sigma P_\pi = P_{\pi \sigma}$, so
$P_\sigma^{-1} P_\pi = P_{\pi \sigma^{-1}}$. -/
def SatisfiesTransferability {n p : ℕ}
    (T : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) →
      EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p) ℝ → EuclideanSpace ℝ (Fin n) → ℝ) :
    Prop :=
  ∀ (π₁ π₂ σ : Equiv.Perm (Fin n)) (X : EuclideanSpace ℝ (Fin n))
    (Z : Matrix (Fin n) (Fin p) ℝ) (ε : EuclideanSpace ℝ (Fin n)),
    T π₁ π₂ X Z (permVec σ ε) = T (π₁ * σ⁻¹) (π₂ * σ⁻¹) X Z ε

theorem satisfiesTransferability_def {n p : ℕ}
    (T : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) →
      EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p) ℝ → EuclideanSpace ℝ (Fin n) → ℝ) :
    SatisfiesTransferability T =
      ∀ (π₁ π₂ σ : Equiv.Perm (Fin n)) (X : EuclideanSpace ℝ (Fin n))
        (Z : Matrix (Fin n) (Fin p) ℝ) (ε : EuclideanSpace ℝ (Fin n)),
        T π₁ π₂ X Z (permVec σ ε) = T (π₁ * σ⁻¹) (π₂ * σ⁻¹) X Z ε := by
  simp only [SatisfiesTransferability]

theorem satisfiesTransferability_iff {n p : ℕ}
    {T : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) →
      EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p) ℝ → EuclideanSpace ℝ (Fin n) → ℝ} :
    SatisfiesTransferability T ↔
      ∀ (π₁ π₂ σ : Equiv.Perm (Fin n)) (X : EuclideanSpace ℝ (Fin n))
        (Z : Matrix (Fin n) (Fin p) ℝ) (ε : EuclideanSpace ℝ (Fin n)),
        T π₁ π₂ X Z (permVec σ ε) = T (π₁ * σ⁻¹) (π₂ * σ⁻¹) X Z ε := by
  simp only [SatisfiesTransferability]

/-- Conformal p-value (Eq. 2) computed from $B$ paired statistics $(T_{i,0}, T_{0,i})$:
$p_{\mathrm{val}} = \frac{1}{B+1}\left[1 + \sum_{i=1}^B \mathbb{I}(T_{i,0} > T_{0,i}) +
\frac{1}{2}\mathbb{I}(T_{i,0} = T_{0,i})\right]$. -/
noncomputable def conformalPValue {B : ℕ} (T_left T_right : Fin B → ℝ) : ℝ :=
  by
    classical
    exact (1 + ∑ i : Fin B,
      ((if T_right i < T_left i then (1 : ℝ) else 0) +
        (if T_left i = T_right i then (1 / 2 : ℝ) else 0))) / ((B : ℝ) + 1)

theorem conformalPValue_def {B : ℕ} (T_left T_right : Fin B → ℝ) :
    conformalPValue T_left T_right =
      by
        classical
        exact (1 + ∑ i : Fin B,
          ((if T_right i < T_left i then (1 : ℝ) else 0) +
            (if T_left i = T_right i then (1 / 2 : ℝ) else 0))) / ((B : ℝ) + 1) := by
  simp only [conformalPValue]

theorem conformalPValue_pos {B : ℕ} (T_left T_right : Fin B → ℝ) :
    0 < conformalPValue T_left T_right := by
  classical
  rw [conformalPValue_def]
  apply div_pos _ (by positivity)
  have hsum : 0 ≤ ∑ i : Fin B,
      ((if T_right i < T_left i then (1 : ℝ) else 0) +
        (if T_left i = T_right i then (1 / 2 : ℝ) else 0)) := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    split_ifs <;> positivity
  linarith

/-! ### Collinearity Residual Quantile, Safety Probability, and Rank Criterion -/

/-- Finiteness of the fixed-row permutation subgroup $\mathcal{S}_{n \mid \mathcal{R}}$. -/
noncomputable instance instFintypeFixedRowSubgroup {n : ℕ} (R : Finset (Fin n)) :
    Fintype (fixedRowSubgroup R) :=
  @Subtype.fintype _ _ (Classical.decPred _) _

/-- Discrete measurable space on the finite subgroup $\mathcal{S}_{n \mid \mathcal{R}}$. -/
instance instMeasurableSpaceFixedRowSubgroup {n : ℕ} (R : Finset (Fin n)) :
    MeasurableSpace (fixedRowSubgroup R) := ⊤

/-- Discrete measurable singleton class on $\mathcal{S}_{n \mid \mathcal{R}}$. -/
instance instMeasurableSingletonClassFixedRowSubgroup {n : ℕ} (R : Finset (Fin n)) :
    MeasurableSingletonClass (fixedRowSubgroup R) := ⟨fun _ ↦ trivial⟩

/-- Uniform probability measure on the finite subgroup $\mathcal{S}_{n \mid \mathcal{R}}$. -/
noncomputable def uniformFixedRowLaw {n : ℕ} (R : Finset (Fin n)) :
    Measure (fixedRowSubgroup R) :=
  ((Fintype.card (fixedRowSubgroup R) : ℝ≥0∞)⁻¹) • Measure.count

theorem uniformFixedRowLaw_def {n : ℕ} (R : Finset (Fin n)) :
    uniformFixedRowLaw R = ((Fintype.card (fixedRowSubgroup R) : ℝ≥0∞)⁻¹) • Measure.count := by
  simp only [uniformFixedRowLaw]

instance instIsProbabilityMeasureUniformFixedRowLaw {n : ℕ} (R : Finset (Fin n)) :
    IsProbabilityMeasure (uniformFixedRowLaw R) where
  measure_univ := by
    simp only [uniformFixedRowLaw, smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      smul_eq_mul]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _)

/-- Squared residual norm $D_{\mathcal{R}}(\pi) = \|(I - H_{P_\pi X, Z, P_\pi Z}) X\|_2^2$
of projecting $X$ onto $\mathcal{C}(P_\pi X, Z, P_\pi Z)$. -/
noncomputable def collinearityResidSq {n p : ℕ} (X : EuclideanSpace ℝ (Fin n))
    (Z : Matrix (Fin n) (Fin p) ℝ) (π : Equiv.Perm (Fin n)) : ℝ :=
  residNormSq (augSpace (permVec π X) Z (permRows π Z)) X

theorem collinearityResidSq_def {n p : ℕ} (X : EuclideanSpace ℝ (Fin n))
    (Z : Matrix (Fin n) (Fin p) ℝ) (π : Equiv.Perm (Fin n)) :
    collinearityResidSq X Z π = residNormSq (augSpace (permVec π X) Z (permRows π Z)) X := by
  simp only [collinearityResidSq]

@[simp]
theorem collinearityResidSq_nonneg {n p : ℕ} (X : EuclideanSpace ℝ (Fin n))
    (Z : Matrix (Fin n) (Fin p) ℝ) (π : Equiv.Perm (Fin n)) :
    0 ≤ collinearityResidSq X Z π :=
  residNormSq_nonneg _ _

/-- Distribution of $D_{\mathcal{R}}(\pi)$ under
$\pi \sim \mathrm{Unif}(\mathcal{S}_{n \mid \mathcal{R}})$. -/
noncomputable def collinearityResidLaw {n p : ℕ} (R : Finset (Fin n))
    (X : EuclideanSpace ℝ (Fin n)) (Z : Matrix (Fin n) (Fin p) ℝ) : Measure ℝ :=
  (uniformFixedRowLaw R).map (fun π ↦ collinearityResidSq X Z π.1)

theorem collinearityResidLaw_def {n p : ℕ} (R : Finset (Fin n))
    (X : EuclideanSpace ℝ (Fin n)) (Z : Matrix (Fin n) (Fin p) ℝ) :
    collinearityResidLaw R X Z =
      (uniformFixedRowLaw R).map (fun π ↦ collinearityResidSq X Z π.1) := by
  simp only [collinearityResidLaw]

/-- Lower $\alpha$-quantile $F_{D_{\mathcal{R}}}^{-1}(\alpha; X, Z)$ of $D_{\mathcal{R}}$ under
$\pi \sim \mathrm{Unif}(\mathcal{S}_{n \mid \mathcal{R}})$. -/
noncomputable def collinearityResidQuantile {n p : ℕ} (R : Finset (Fin n))
    (X : EuclideanSpace ℝ (Fin n)) (Z : Matrix (Fin n) (Fin p) ℝ) (α : ℝ) : ℝ :=
  (collinearityResidLaw R X Z).quantile α

theorem collinearityResidQuantile_def {n p : ℕ} (R : Finset (Fin n))
    (X : EuclideanSpace ℝ (Fin n)) (Z : Matrix (Fin n) (Fin p) ℝ) (α : ℝ) :
    collinearityResidQuantile R X Z α = (collinearityResidLaw R X Z).quantile α := by
  simp only [collinearityResidQuantile]

/-- Safety/collinearity probability
$\Pr_{\pi \sim \mathrm{Unif}(\mathcal{S}_{n \mid \mathcal{R}})}(X \in \mathcal{C}(Z, P_\pi Z))$. -/
noncomputable def collinearityProb {n p : ℕ} (R : Finset (Fin n))
    (X : EuclideanSpace ℝ (Fin n)) (Z : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  (uniformFixedRowLaw R).real {π : fixedRowSubgroup R | X ∈ colSpace Z ⊔ colSpace (permRows π.1 Z)}

theorem collinearityProb_def {n p : ℕ} (R : Finset (Fin n))
    (X : EuclideanSpace ℝ (Fin n)) (Z : Matrix (Fin n) (Fin p) ℝ) :
    collinearityProb R X Z =
      (uniformFixedRowLaw R).real
        {π : fixedRowSubgroup R | X ∈ colSpace Z ⊔ colSpace (permRows π.1 Z)} := by
  simp only [collinearityProb]

/-- Rank criterion
$\mu_{\mathcal{R}}(Z) = \mathbb{E}_{\pi \sim \mathrm{Unif}(\mathcal{S}_{n \mid \mathcal{R}})}
[\mathrm{rank}(Z - P_\pi Z)]$ used in Stage I of Algorithm 1. -/
noncomputable def rankCriterion {n p : ℕ} (R : Finset (Fin n))
    (Z : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  ∫ π : fixedRowSubgroup R, ((Z - permRows π.1 Z).rank : ℝ) ∂(uniformFixedRowLaw R)

theorem rankCriterion_def {n p : ℕ} (R : Finset (Fin n))
    (Z : Matrix (Fin n) (Fin p) ℝ) :
    rankCriterion R Z =
      ∫ π : fixedRowSubgroup R, ((Z - permRows π.1 Z).rank : ℝ) ∂(uniformFixedRowLaw R) := by
  simp only [rankCriterion]

end

end Papers.arxiv_2506_02906
