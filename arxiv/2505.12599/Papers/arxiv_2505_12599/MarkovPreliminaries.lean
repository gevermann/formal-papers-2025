module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bohan Zhou, Shu Liu, Xinzhe Zuo, Wuchen Li,
   "Accelerated Markov Chain Monte Carlo Algorithms on Discrete States", arXiv:2505.12599v3,
   https://arxiv.org/abs/2505.12599. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovProcess.CycleFlux
public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Primitive
import TauCeti.LinearAlgebra.Matrix.Signature
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Finite-State Reversible Markov Chains, Metropolis–Hastings Rate Matrices, and Spectral Theory

This module formalizes under standard Lean axioms the finite-state probability simplex,
tangent-space geometry, continuous-time Markov transition-rate matrices, Metropolis–Hastings
acceptance and rate matrices, Sylvester's law of inertia, and the spectral theory of reversible
irreducible $Q$-matrices and their forward-Euler discretizations.

Vectors on a finite state space $V$ follow the row-vector convention: a probability distribution
$p : V \to \mathbb{R}$ evolves under a transition-rate matrix $Q \in \mathbb{R}^{V \times V}$ via
the row-vector matrix product $p \mathbin{{}_v*} Q$.

## Main declarations

* **Simplex, tangent space, and projections**: `IsPosProbDist`, `uniformDist`,
  `isPosProbDist_uniformDist`, `simplexTangent`, `tangentProj`, `tangentProjMatrix`,
  `disjoint_span_one_simplexTangent`, `finrank_simplexTangent`, `rowZeroProj`,
  `rowZeroProj_eq_self_iff`.
* **Edge weights, master equation, and Euler discretization**:
  `edgeWeight`, `vecMul_eq_zero_of_isReversibleMeasure`,
  `dotProduct_mulVec_edgeWeight`, `IsForwardMasterSol`, `vecMul_apply_eq_sum_flux`,
  `IsForwardMasterSol.sum_eq_on_convex`, `eulerTransition`,
  `isStochasticMatrix_eulerTransition_iff`.
* **Metropolis–Hastings continuous-time rate matrix**: `mhAcceptMatrix`, `mhRateMatrix`,
  `mhRateMatrix_offDiag_eq_min`, `isMarkovGenerator_mhRateMatrix`,
  `isReversibleMeasure_mhRateMatrix`, `mhAcceptMatrix_smul_pos`, `mhRateMatrix_smul_pos`,
  `isIrreducibleGenerator_mhRateMatrix`.
* **Sylvester's law of inertia, spectral theory of $\omega$ and $Q$, and Perron–Frobenius**:
  `posEigCount`, `negEigCount`, `zeroEigCount`, `sylvester_law_of_inertia`,
  `posSemidef_neg_edgeWeight`, `setOf_vecMul_edgeWeight_eq_zero`,
  `setOf_mulVec_edgeWeight_eq_zero`, `dotProduct_mulVec_edgeWeight_neg_of_mem_simplexTangent`,
  `negEigCount_edgeWeight`, `zeroEigCount_edgeWeight`, `posEigCount_edgeWeight`,
  `symmetrizedMarkov_eq_inv_sqrt_mul_edgeWeight`, `eq_inv_sqrt_mul_symmetrizedMarkov_mul_sqrt`,
  `im_eq_zero_and_re_nonpos_of_mem_spectrum_complex`, `nonpos_of_mem_spectrum_real`,
  `rootMultiplicity_zero_charpoly_eq_one`, `splits_charpoly_of_isReversibleMeasure`,
  `card_neg_roots_charpoly_eq`, `finite_and_nonempty_neg_eigenvalues`,
  `isPrimitive_eulerTransition`, `perron_frobenius_transition`.

## Source correspondence

`main.tex` (`arXiv:2505.12599v3`):
* Notations (lines 145–164): simplex $\mathbb{P}(V)$, strictly positive target distribution $\pi$,
  tangent space $T_p\mathbb{P}(V) = \mathbbm{1}_n^\perp$, row-sum-zero projection $\bar{A}^r$,
  directed weighted graph $G = (V, E, \omega)$ with $\omega_{ij} = \pi_i Q_{ij}$, and reversibility.
* Section 2.1 (lines 167–212): forward master equation (Eq. (3), lines 170–172),
  forward-Euler jump discretization (Eq. (4), line 176), Metropolis–Hastings acceptance matrix and
  rate matrix $Q^{\mathrm{MH}}$ (Eq. (5), line 204), detailed balance, normalizing-constant
  invariance, and ergodicity.
* Appendix B (lines 1340–1371): Sylvester's law of inertia (Lemma 12), negative
  semidefiniteness and kernel of $\omega = \mathrm{diag}(\pi) Q$, negative definiteness on
  $\mathbbm{1}_n^\perp$, congruence/similarity factorization of $Q$ via
  $\mathrm{diag}(\sqrt{\pi})^{-1}\omega\,\mathrm{diag}(\sqrt{\pi})^{-1}$ (Lemma 13), spectrum and
  algebraic multiplicities of $Q$, primitivity of $P = I_n + Q\Delta t$, and the Perron–Frobenius
  lemma (Lemma 14).

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix Polynomial

namespace Papers.arxiv_2505_12599

/-! ### 1. Simplex, strictly positive distributions, tangent space, and row-zero projection -/

section SimplexAndTangent
variable {V : Type*}

/-- A vector $p : V \to \mathbb{R}$ on a finite state space $V$ is a strictly positive probability
distribution if its coordinates sum to $1$ and satisfy $0 < p_i$ for every $i \in V$. -/
@[expose, nolint defsWithUnderscore]
def IsPosProbDist [Fintype V] (p : V → ℝ) : Prop :=
  ProbabilityTheory.IsProbDist p ∧ ∀ i, 0 < p i
/-- Definitional expansion of `IsPosProbDist`. -/
lemma isPosProbDist_def [Fintype V] (p : V → ℝ) :
    IsPosProbDist p = (ProbabilityTheory.IsProbDist p ∧ ∀ i, 0 < p i) := by rfl
/-- Characterization of `IsPosProbDist` via `ProbabilityTheory.IsProbDist` and positivity. -/
@[simp, grind =] lemma isPosProbDist_iff [Fintype V] {p : V → ℝ} :
    IsPosProbDist p ↔ ProbabilityTheory.IsProbDist p ∧ ∀ i, 0 < p i := by rfl
/-- Every strictly positive probability distribution is a probability distribution. -/
lemma IsPosProbDist.isProbDist [Fintype V] {p : V → ℝ} (hp : IsPosProbDist p) :
    ProbabilityTheory.IsProbDist p := hp.1
/-- Every coordinate of a strictly positive probability distribution is strictly positive. -/
lemma IsPosProbDist.pos [Fintype V] {p : V → ℝ} (hp : IsPosProbDist p) (i : V) : 0 < p i := hp.2 i
/-- Every coordinate of a strictly positive probability distribution is nonnegative. -/
lemma IsPosProbDist.nonneg [Fintype V] {p : V → ℝ} (hp : IsPosProbDist p) (i : V) : 0 ≤ p i :=
  (hp.pos i).le
/-- The coordinates of a strictly positive probability distribution sum to $1$. -/
lemma IsPosProbDist.sum_eq_one [Fintype V] {p : V → ℝ} (hp : IsPosProbDist p) : ∑ i, p i = 1 :=
  hp.isProbDist.sum_eq_one
/-- Any finite state space admitting a strictly positive probability distribution is nonempty. -/
lemma IsPosProbDist.nonempty [Fintype V] {p : V → ℝ} (hp : IsPosProbDist p) : Nonempty V :=
  hp.isProbDist.nonempty
/-- Constructor for `IsPosProbDist` from coordinatewise strict positivity and unit sum. -/
lemma isPosProbDist_of_pos_of_sum_eq_one [Fintype V] {p : V → ℝ} (hpos : ∀ i, 0 < p i)
    (hsum : ∑ i, p i = 1) : IsPosProbDist p :=
  ⟨⟨fun i ↦ (hpos i).le, hsum⟩, hpos⟩

/-- The uniform distribution $u_i = |V|^{-1}$ on a finite state space $V$. -/
@[nolint defsWithUnderscore]
noncomputable def uniformDist (V : Type*) [Fintype V] : V → ℝ := fun _ ↦ (Fintype.card V : ℝ)⁻¹
/-- Definitional expansion of `uniformDist`. -/
lemma uniformDist_def (V : Type*) [Fintype V] :
    uniformDist V = fun _ ↦ (Fintype.card V : ℝ)⁻¹ := by rfl
/-- Pointwise evaluation of `uniformDist`. -/
@[simp, grind =] lemma uniformDist_apply [Fintype V] (i : V) :
    uniformDist V i = (Fintype.card V : ℝ)⁻¹ := by rfl
/-- On any nonempty finite state space $V$, `uniformDist V` is a strictly positive probability
distribution. -/
theorem isPosProbDist_uniformDist [Fintype V] [Nonempty V] : IsPosProbDist (uniformDist V) := by
  have hpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  exact isPosProbDist_of_pos_of_sum_eq_one (fun _ ↦ inv_pos.mpr hpos) (by simp [uniformDist_apply])

/-- Tangent subspace $T_p\mathbb{P}(V) = \mathbbm{1}^\perp = \{v : V \to \mathbb{R} \mid
\sum_{i \in V} v_i = 0\}$ of zero-sum vectors on $V$. -/
@[nolint defsWithUnderscore]
def simplexTangent (V : Type*) [Fintype V] : Submodule ℝ (V → ℝ) where
  carrier := {v | ∑ i, v i = 0}
  add_mem' {u w} hu hw := by change ∑ i, (u i + w i) = 0; rw [Finset.sum_add_distrib, hu, hw]; simp
  zero_mem' := by change ∑ _ : V, (0 : ℝ) = 0; simp
  smul_mem' c {u} hu := by change ∑ i, c * u i = 0; rw [← Finset.mul_sum, hu, mul_zero]
/-- Membership in `simplexTangent V` means that the coordinates sum to $0$. -/
@[simp, grind =] lemma mem_simplexTangent_iff [Fintype V] {v : V → ℝ} :
    v ∈ simplexTangent V ↔ ∑ i, v i = 0 := by rfl
/-- The difference of any two probability distributions on $V$ lies in `simplexTangent V`. -/
theorem sub_mem_simplexTangent [Fintype V] {p q : V → ℝ} (hp : ProbabilityTheory.IsProbDist p)
    (hq : ProbabilityTheory.IsProbDist q) : p - q ∈ simplexTangent V := by
  rw [mem_simplexTangent_iff]; simp [Finset.sum_sub_distrib, hp.sum_eq_one, hq.sum_eq_one]

/-- On a nonempty finite state space $V$, the span of the all-ones vector $\mathbbm{1}$ and
`simplexTangent V` intersect trivially. -/
theorem disjoint_span_one_simplexTangent [Fintype V] [Nonempty V] :
    Submodule.span ℝ {(1 : V → ℝ)} ⊓ simplexTangent V = ⊥ := by
  rw [eq_bot_iff]; rintro v ⟨hv1, hv2⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv1
  have hvsum : ∑ i : V, (c • (1 : V → ℝ)) i = 0 := mem_simplexTangent_iff.mp hv2
  simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_eq_zero] at hvsum
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rcases hvsum with hcard0 | rfl
  · exact absurd hcard0 hcard
  · simp

/-- Euclidean orthogonal projection onto `simplexTangent V`, subtracting the arithmetic mean
$|V|^{-1}\sum_j v_j$ from each coordinate. -/
@[nolint defsWithUnderscore]
noncomputable def tangentProj [Fintype V] (v : V → ℝ) : V → ℝ :=
  fun i ↦ v i - (∑ j, v j) / (Fintype.card V : ℝ)
/-- Definitional expansion of `tangentProj`. -/
lemma tangentProj_def [Fintype V] (v : V → ℝ) :
    tangentProj v = fun i ↦ v i - (∑ j, v j) / (Fintype.card V : ℝ) := by rfl
/-- Pointwise evaluation of `tangentProj`. -/
@[simp, grind =] lemma tangentProj_apply [Fintype V] (v : V → ℝ) (i : V) :
    tangentProj v i = v i - (∑ j, v j) / (Fintype.card V : ℝ) := by rfl

/-- Matrix representation $I - |V|^{-1}\mathbbm{1}_{V \times V}$ of the orthogonal projection onto
`simplexTangent V`. -/
@[nolint defsWithUnderscore]
noncomputable def tangentProjMatrix [Fintype V] [DecidableEq V] : Matrix V V ℝ :=
  1 - (Fintype.card V : ℝ)⁻¹ • Matrix.of fun _ _ ↦ 1
/-- Definitional expansion of `tangentProjMatrix`. -/
lemma tangentProjMatrix_def [Fintype V] [DecidableEq V] :
    (tangentProjMatrix : Matrix V V ℝ) = 1 - (Fintype.card V : ℝ)⁻¹ • Matrix.of fun _ _ ↦ 1 := by
  rfl
/-- `tangentProjMatrix` is a symmetric matrix. -/
theorem isSymm_tangentProjMatrix [Fintype V] [DecidableEq V] :
    (tangentProjMatrix : Matrix V V ℝ).IsSymm := by
  ext i j; simp [tangentProjMatrix_def, Matrix.one_apply, eq_comm]

/-- `tangentProjMatrix` is idempotent. -/
theorem tangentProjMatrix_mul_self [Fintype V] [DecidableEq V] :
    (tangentProjMatrix : Matrix V V ℝ) * tangentProjMatrix = tangentProjMatrix := by
  cases isEmpty_or_nonempty V
  · ext i; exact isEmptyElim i
  · ext i j
    simp [tangentProjMatrix_def, Matrix.mul_apply, Matrix.one_apply, sub_mul, mul_sub,
      Finset.sum_sub_distrib]

/-- Row-vector multiplication by `tangentProjMatrix` computes `tangentProj`. -/
theorem vecMul_tangentProjMatrix [Fintype V] [DecidableEq V] (v : V → ℝ) :
    v ᵥ* tangentProjMatrix = tangentProj v := by
  ext i
  rw [tangentProjMatrix_def, Matrix.vecMul_sub, Matrix.vecMul_one, Matrix.vecMul_smul]
  simp [tangentProj_apply, Matrix.vecMul, dotProduct, div_eq_inv_mul]

/-- On a nonempty finite state space $V$, `tangentProj v` belongs to `simplexTangent V`. -/
theorem tangentProj_mem_simplexTangent [Fintype V] [Nonempty V] (v : V → ℝ) :
    tangentProj v ∈ simplexTangent V := by
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [mem_simplexTangent_iff]
  simp [tangentProj_apply, Finset.sum_sub_distrib, mul_div_cancel₀ _ hcard]

/-- `tangentProj v = v` if and only if $v \in \mathrm{simplexTangent}\,V$. -/
theorem tangentProj_eq_self_iff [Fintype V] {v : V → ℝ} :
    tangentProj v = v ↔ v ∈ simplexTangent V := by
  refine ⟨fun h ↦ ?_, fun hv ↦ ?_⟩
  · cases isEmpty_or_nonempty V
    · rw [mem_simplexTangent_iff]; simp
    · obtain ⟨i₀⟩ := ‹Nonempty V›
      have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hi := congrFun h i₀
      simp only [tangentProj_apply, sub_eq_self, div_eq_zero_iff, hcard, or_false] at hi
      exact hi
  · rw [mem_simplexTangent_iff] at hv; ext i; simp [tangentProj_apply, hv]

/-- On a nonempty finite state space $V$, the span of $\mathbbm{1}$ and `simplexTangent V` are
complementary submodules of $V \to \mathbb{R}$. -/
theorem isCompl_span_one_simplexTangent [Fintype V] [Nonempty V] :
    IsCompl (Submodule.span ℝ {(1 : V → ℝ)}) (simplexTangent V) := by
  refine IsCompl.of_eq disjoint_span_one_simplexTangent (eq_top_iff.mpr fun v _ ↦ ?_)
  rw [Submodule.mem_sup]
  refine ⟨((∑ j, v j) / (Fintype.card V : ℝ)) • (1 : V → ℝ),
    Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _),
    tangentProj v, tangentProj_mem_simplexTangent v, ?_⟩
  ext i; simp [tangentProj_apply]

/-- On a nonempty finite state space $V$, `simplexTangent V` has dimension $|V| - 1$. -/
theorem finrank_simplexTangent [Fintype V] [Nonempty V] :
    Module.finrank ℝ (simplexTangent V) = Fintype.card V - 1 := by
  have hone : (1 : V → ℝ) ≠ 0 := by
    obtain ⟨i₀⟩ := ‹Nonempty V›; exact fun h ↦ one_ne_zero (congrFun h i₀)
  have hsum := Submodule.finrank_add_eq_of_isCompl (isCompl_span_one_simplexTangent (V := V))
  rw [finrank_span_singleton hone, Module.finrank_pi] at hsum; omega

/-- Row-sum-zero projection $\bar{A}^r$ of a matrix $A \in \mathbb{R}^{V \times V}$, preserving
off-diagonal entries and setting $\bar{A}^r_{ii} = -\sum_{j \ne i} A_{ij}$. -/
@[nolint defsWithUnderscore]
noncomputable def rowZeroProj [Fintype V] (A : Matrix V V ℝ) : Matrix V V ℝ :=
  ProbabilityTheory.jumpRateMatrix A
/-- Definitional expansion of `rowZeroProj`. -/
lemma rowZeroProj_def [Fintype V] (A : Matrix V V ℝ) :
    rowZeroProj A = ProbabilityTheory.jumpRateMatrix A := by rfl
/-- Off-diagonal entries of `rowZeroProj A` coincide with those of $A$. -/
lemma rowZeroProj_of_ne [Fintype V] (A : Matrix V V ℝ) {i j : V} (hij : i ≠ j) :
    rowZeroProj A i j = A i j := ProbabilityTheory.jumpRateMatrix_of_ne A hij
/-- Diagonal entries of `rowZeroProj A` equal $-\sum_{j \ne i} A_{ij}$. -/
lemma rowZeroProj_diag [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) (i : V) :
    rowZeroProj A i i = -∑ j ∈ Finset.univ.erase i, A i j :=
  ProbabilityTheory.jumpRateMatrix_diag A i
/-- Every row of `rowZeroProj A` sums to $0$. -/
lemma rowZeroProj_row_sum [Fintype V] (A : Matrix V V ℝ) (i : V) : ∑ j, rowZeroProj A i j = 0 :=
  ProbabilityTheory.sum_jumpRateMatrix_row A i
/-- `rowZeroProj A = A` if and only if every row of $A$ sums to $0$. -/
theorem rowZeroProj_eq_self_iff [Fintype V] {A : Matrix V V ℝ} :
    rowZeroProj A = A ↔ ∀ i, ∑ j, A i j = 0 :=
  ⟨fun h i ↦ h ▸ rowZeroProj_row_sum A i, Matrix.jumpRateMatrix_eq_self_of_row_sum⟩
/-- Every Markov generator $Q$ satisfies $\bar{Q}^r = Q$. -/
lemma rowZeroProj_of_isMarkovGenerator [Fintype V] {Q : Matrix V V ℝ} (hQ : Q.IsMarkovGenerator) :
    rowZeroProj Q = Q := hQ.jumpRateMatrix_eq

end SimplexAndTangent

/-! ### 2. Transition-rate matrices, irreducibility, reversibility, edge weights, and master ODE -/

section GeneratorsAndMasterEquation
variable {V : Type*}

/-- Edge-weight matrix $\omega_{ij} = \pi_i Q_{ij}$ associated to $\pi$ and $Q$. -/
@[expose, nolint defsWithUnderscore]
def edgeWeight (π : V → ℝ) (Q : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ π i * Q i j
/-- Definitional expansion of `edgeWeight`. -/
lemma edgeWeight_def (π : V → ℝ) (Q : Matrix V V ℝ) :
    edgeWeight π Q = Matrix.of fun i j ↦ π i * Q i j := by rfl
/-- Entrywise evaluation of `edgeWeight`. -/
@[simp, grind =] lemma edgeWeight_apply (π : V → ℝ) (Q : Matrix V V ℝ) (i j : V) :
    edgeWeight π Q i j = π i * Q i j := by rfl
/-- Matrix factorization $\omega = \mathrm{diag}(\pi)\,Q$. -/
lemma edgeWeight_eq_diagonal_mul [Fintype V] [DecidableEq V] (π : V → ℝ) (Q : Matrix V V ℝ) :
    edgeWeight π Q = Matrix.diagonal π * Q := by ext i j; simp [Matrix.diagonal_mul]
/-- Every row of $\omega = \mathrm{diag}(\pi)\,Q$ sums to $0$ when $Q$ is a Markov generator. -/
lemma edgeWeight_row_sum [Fintype V] (π : V → ℝ) {Q : Matrix V V ℝ} (hQ : Q.IsMarkovGenerator)
    (i : V) : ∑ j, edgeWeight π Q i j = 0 := by
  simp only [edgeWeight_apply, ← Finset.mul_sum, hQ.row_sum i, mul_zero]
/-- Under detailed balance, the edge-weight matrix $\omega$ is symmetric. -/
lemma isSymm_edgeWeight {π : V → ℝ} {Q : Matrix V V ℝ}
    (hRev : ProbabilityTheory.IsReversibleMeasure Q π) :
    (edgeWeight π Q).IsSymm := by ext i j; simp [edgeWeight_apply, hRev j i]

/-- Any weight vector $\pi$ satisfying detailed balance with a Markov generator $Q$ is stationary
in row-vector form: $\pi \mathbin{{}_v*} Q = 0$. -/
theorem vecMul_eq_zero_of_isReversibleMeasure [Fintype V] {π : V → ℝ} {Q : Matrix V V ℝ}
    (hQ : Q.IsMarkovGenerator) (hRev : ProbabilityTheory.IsReversibleMeasure Q π) :
    π ᵥ* Q = 0 := by
  ext j; simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
  calc ∑ i, π i * Q i j = ∑ i, π j * Q j i := Finset.sum_congr rfl fun i _ ↦ hRev i j
    _ = π j * ∑ i, Q j i := (Finset.mul_sum ..).symm
    _ = 0 := by rw [hQ.row_sum j, mul_zero]

/-- Dirichlet quadratic-form identity for the symmetric zero-row-sum edge-weight matrix $\omega$:
$x \cdot (\omega x) = -\frac{1}{2}\sum_i \sum_{j \ne i} \omega_{ij}(x_i - x_j)^2$. -/
theorem dotProduct_mulVec_edgeWeight [Fintype V] [DecidableEq V] {π : V → ℝ} {Q : Matrix V V ℝ}
    (hQ : Q.IsMarkovGenerator) (hRev : ProbabilityTheory.IsReversibleMeasure Q π) (x : V → ℝ) :
    x ⬝ᵥ (edgeWeight π Q *ᵥ x) =
      -(1 / 2 : ℝ) * ∑ i, ∑ j ∈ Finset.univ.erase i, edgeWeight π Q i j * (x i - x j) ^ 2 := by
  have herase (i : V) : ∑ j ∈ Finset.univ.erase i, edgeWeight π Q i j * (x i - x j) ^ 2 =
      ∑ j, edgeWeight π Q i j * (x i - x j) ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; simp
  simp_rw [herase]
  have h1 : ∑ i, ∑ j, edgeWeight π Q i j * x i ^ 2 = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [← Finset.sum_mul, edgeWeight_row_sum π hQ i, zero_mul]
  have h2 : ∑ i, ∑ j, edgeWeight π Q i j * x j ^ 2 = 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    calc ∑ i, edgeWeight π Q i j * x j ^ 2 = ∑ i, edgeWeight π Q j i * x j ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by simp [edgeWeight_apply, hRev i j]
      _ = (∑ i, edgeWeight π Q j i) * x j ^ 2 := (Finset.sum_mul ..).symm
      _ = 0 := by rw [edgeWeight_row_sum π hQ j, zero_mul]
  have hexpand : ∑ i, ∑ j, edgeWeight π Q i j * (x i - x j) ^ 2 =
      (∑ i, ∑ j, edgeWeight π Q i j * x i ^ 2) - 2 * (x ⬝ᵥ (edgeWeight π Q *ᵥ x)) +
        ∑ i, ∑ j, edgeWeight π Q i j * x j ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexpand, h1, h2]; ring

/-- Predicate asserting that a time-indexed family $p : \mathbb{R} \to V \to \mathbb{R}$ solves the
forward Kolmogorov master equation $\frac{\mathrm{d}}{\mathrm{d}t} p(t) = p(t) Q$ on $s \subseteq
\mathbb{R}$. -/
@[nolint defsWithUnderscore]
def IsForwardMasterSol [Fintype V] (Q : Matrix V V ℝ) (p : ℝ → V → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, ∀ i, HasDerivAt (fun τ ↦ p τ i) ((p t ᵥ* Q) i) t
/-- Definitional expansion of `IsForwardMasterSol`. -/
lemma isForwardMasterSol_def [Fintype V] (Q : Matrix V V ℝ) (p : ℝ → V → ℝ) (s : Set ℝ) :
    IsForwardMasterSol Q p s = ∀ t ∈ s, ∀ i, HasDerivAt (fun τ ↦ p τ i) ((p t ᵥ* Q) i) t := by rfl
/-- Unfolding equivalence for `IsForwardMasterSol`. -/
@[simp, grind =] lemma isForwardMasterSol_iff [Fintype V] {Q : Matrix V V ℝ} {p : ℝ → V → ℝ}
    {s : Set ℝ} :
    IsForwardMasterSol Q p s ↔ ∀ t ∈ s, ∀ i, HasDerivAt (fun τ ↦ p τ i) ((p t ᵥ* Q) i) t := by rfl

/-- Flux form of the forward master operator: for a Markov generator $Q$,
$(p \mathbin{{}_v*} Q)_i = \sum_{j \ne i} (p_j Q_{ji} - p_i Q_{ij})$. -/
theorem vecMul_apply_eq_sum_flux [Fintype V] [DecidableEq V] {Q : Matrix V V ℝ}
    (hQ : Q.IsMarkovGenerator) (p : V → ℝ) (i : V) :
    (p ᵥ* Q) i = ∑ j ∈ Finset.univ.erase i, (p j * Q j i - p i * Q i j) := by
  have hdiag : Q i i = -∑ j ∈ Finset.univ.erase i, Q i j := by
    have hsum := hQ.row_sum i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hsum; linarith
  calc (p ᵥ* Q) i = p i * Q i i + ∑ j ∈ Finset.univ.erase i, p j * Q j i := by
        simp only [Matrix.vecMul, dotProduct]
        exact (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
    _ = ∑ j ∈ Finset.univ.erase i, (p j * Q j i - p i * Q i j) := by
        rw [hdiag, mul_neg, Finset.mul_sum, Finset.sum_sub_distrib]; ring

/-- Every row-vector product $p \mathbin{{}_v*} Q$ with a Markov generator $Q$ has zero total mass
(belongs to `simplexTangent V`). -/
theorem sum_vecMul_eq_zero_of_isMarkovGenerator [Fintype V] {Q : Matrix V V ℝ}
    (hQ : Q.IsMarkovGenerator) (p : V → ℝ) : ∑ i, (p ᵥ* Q) i = 0 := by
  simp only [Matrix.vecMul, dotProduct]; rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [← Finset.mul_sum, hQ.row_sum j, mul_zero]

/-- Conservation of total mass $\sum_{i \in V} p_i(t)$ along solutions of the forward master
equation on any convex time domain $s \subseteq \mathbb{R}$. -/
theorem IsForwardMasterSol.sum_eq_on_convex [Fintype V] {Q : Matrix V V ℝ}
    (hQ : Q.IsMarkovGenerator) {p : ℝ → V → ℝ} {s : Set ℝ} (hSol : IsForwardMasterSol Q p s)
    (hs : Convex ℝ s) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    ∑ i, p t₁ i = ∑ i, p t₂ i := by
  have hderiv : ∀ τ ∈ s, HasDerivWithinAt (fun u ↦ ∑ i, p u i) 0 s τ := fun τ hτ ↦ by
    have h := HasDerivAt.fun_sum (u := (Finset.univ : Finset V)) fun i _ ↦ hSol τ hτ i
    rw [sum_vecMul_eq_zero_of_isMarkovGenerator hQ (p τ)] at h
    exact h.hasDerivWithinAt
  have hnorm := hs.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv
    (C := 0) (fun _ _ ↦ by simp) ht₂ ht₁
  rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm

/-- Forward-Euler jump transition matrix $P = I + \Delta t \cdot Q$ associated to a rate matrix $Q$
and step size $\Delta t$. -/
@[nolint defsWithUnderscore]
def eulerTransition [DecidableEq V] (Q : Matrix V V ℝ) (dt : ℝ) : Matrix V V ℝ := 1 + dt • Q
/-- Definitional expansion of `eulerTransition`. -/
lemma eulerTransition_def [DecidableEq V] (Q : Matrix V V ℝ) (dt : ℝ) :
    eulerTransition Q dt = 1 + dt • Q := by rfl
/-- Entrywise evaluation of `eulerTransition`. -/
@[simp, grind =] lemma eulerTransition_apply [DecidableEq V] (Q : Matrix V V ℝ) (dt : ℝ) (i j : V) :
    eulerTransition Q dt i j = (if i = j then 1 else 0) + dt * Q i j := by
  simp [eulerTransition_def, Matrix.one_apply]
/-- Diagonal entry $1 + \Delta t\,Q_{ii}$ of `eulerTransition Q dt`. -/
lemma eulerTransition_diag [DecidableEq V] (Q : Matrix V V ℝ) (dt : ℝ) (i : V) :
    eulerTransition Q dt i i = 1 + dt * Q i i := by simp [eulerTransition_apply]
/-- Off-diagonal entry $\Delta t\,Q_{ij}$ ($i \ne j$) of `eulerTransition Q dt`. -/
lemma eulerTransition_of_ne [DecidableEq V] (Q : Matrix V V ℝ) (dt : ℝ) {i j : V} (hij : i ≠ j) :
    eulerTransition Q dt i j = dt * Q i j := by simp [eulerTransition_apply, hij]
/-- Every row of `eulerTransition Q dt` sums to $1$ when $Q$ is a Markov generator. -/
lemma eulerTransition_row_sum [Fintype V] [DecidableEq V] {Q : Matrix V V ℝ}
    (hQ : Q.IsMarkovGenerator) (dt : ℝ) (i : V) : ∑ j, eulerTransition Q dt i j = 1 := by
  simp [eulerTransition_apply, Finset.sum_add_distrib, ← Finset.mul_sum, hQ.row_sum i]

/-- For a Markov generator $Q$ and nonnegative step size $\Delta t \ge 0$, `eulerTransition Q dt`
is row-stochastic if and only if $0 \le 1 + \Delta t\,Q_{ii}$ for all $i \in V$. -/
theorem isStochasticMatrix_eulerTransition_iff_of_nonneg [Fintype V] [DecidableEq V]
    {Q : Matrix V V ℝ} (hQ : Q.IsMarkovGenerator) {dt : ℝ} (hdt : 0 ≤ dt) :
    ProbabilityTheory.IsStochasticMatrix (eulerTransition Q dt) ↔ ∀ i, 0 ≤ 1 + dt * Q i i := by
  rw [ProbabilityTheory.isStochasticMatrix_iff]
  refine ⟨fun ⟨hnn, _⟩ i ↦ by simpa [eulerTransition_diag] using hnn i i,
    fun hdiag ↦ ⟨fun i j ↦ ?_, eulerTransition_row_sum hQ dt⟩⟩
  by_cases hij : i = j
  · subst hij; simpa [eulerTransition_diag] using hdiag i
  · rw [eulerTransition_of_ne Q dt hij]; exact mul_nonneg hdt (hQ.offDiag hij)

/-- For a nonzero Markov generator $Q$, `eulerTransition Q dt` is row-stochastic if and only if
$0 \le \Delta t$ and $0 \le 1 + \Delta t\,Q_{ii}$ for every state $i \in V$. -/
theorem isStochasticMatrix_eulerTransition_iff [Fintype V] [DecidableEq V] {Q : Matrix V V ℝ}
    (hQ : Q.IsMarkovGenerator) (hQ0 : Q ≠ 0) {dt : ℝ} :
    ProbabilityTheory.IsStochasticMatrix (eulerTransition Q dt) ↔
      0 ≤ dt ∧ ∀ i, 0 ≤ 1 + dt * Q i i := by
  refine ⟨fun hS ↦ ?_, fun ⟨hdt, hdiag⟩ ↦
    (isStochasticMatrix_eulerTransition_iff_of_nonneg hQ hdt).mpr hdiag⟩
  have hex : ∃ i j : V, i ≠ j ∧ 0 < Q i j := by
    by_contra! hall; apply hQ0; ext i j; change Q i j = 0
    by_cases hij : i = j
    · subst hij
      have hrow := hQ.row_sum i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hrow
      have hrest : ∑ k ∈ Finset.univ.erase i, Q i k = 0 :=
        Finset.sum_eq_zero fun k hk ↦
          le_antisymm (hall i k (Finset.ne_of_mem_erase hk).symm)
            (hQ.offDiag (Finset.ne_of_mem_erase hk).symm)
      linarith
    · exact le_antisymm (hall i j hij) (hQ.offDiag hij)
  obtain ⟨i, j, hij, hpos⟩ := hex
  have hnn := hS.nonneg i j; rw [eulerTransition_of_ne Q dt hij] at hnn
  have hdt : 0 ≤ dt := nonneg_of_mul_nonneg_left hnn hpos
  exact ⟨hdt, (isStochasticMatrix_eulerTransition_iff_of_nonneg hQ hdt).mp hS⟩

end GeneratorsAndMasterEquation

/-! ### 3. Metropolis–Hastings acceptance and transition-rate matrices -/

section MetropolisHastings
variable {V : Type*}

/-- Metropolis–Hastings acceptance-rejection matrix $A_{ij} = \min(\frac{\pi_j q_{ji}}{\pi_i
q_{ij}}, 1)$ when $\pi_i q_{ij} > 0$, and $A_{ij} = 1$ otherwise. -/
@[nolint defsWithUnderscore]
noncomputable def mhAcceptMatrix (π : V → ℝ) (q : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ if 0 < π i * q i j then min ((π j * q j i) / (π i * q i j)) 1 else 1
/-- Definitional expansion of `mhAcceptMatrix`. -/
lemma mhAcceptMatrix_def (π : V → ℝ) (q : Matrix V V ℝ) :
    mhAcceptMatrix π q =
      Matrix.of fun i j ↦ if 0 < π i * q i j then min ((π j * q j i) / (π i * q i j)) 1 else 1 := by
  rfl
/-- Entrywise evaluation of `mhAcceptMatrix`. -/
@[simp, grind =] lemma mhAcceptMatrix_apply (π : V → ℝ) (q : Matrix V V ℝ) (i j : V) :
    mhAcceptMatrix π q i j =
      if 0 < π i * q i j then min ((π j * q j i) / (π i * q i j)) 1 else 1 := by rfl
/-- Every entry of `mhAcceptMatrix π q` is at most $1$. -/
lemma mhAcceptMatrix_le_one (π : V → ℝ) (q : Matrix V V ℝ) (i j : V) :
    mhAcceptMatrix π q i j ≤ 1 := by
  rw [mhAcceptMatrix_apply]; split_ifs <;> [exact min_le_right _ _; exact le_rfl]
/-- Entrywise nonnegativity of `mhAcceptMatrix π q` when $\pi_j q_{ji} \ge 0$. -/
lemma mhAcceptMatrix_nonneg {π : V → ℝ} {q : Matrix V V ℝ} {i j : V} (h : 0 ≤ π j * q j i) :
    0 ≤ mhAcceptMatrix π q i j := by
  rw [mhAcceptMatrix_apply]
  split_ifs with hpos <;> [exact le_min (div_nonneg h hpos.le) zero_le_one; exact zero_le_one]

/-- Metropolis–Hastings continuous-time transition-rate matrix $Q^{\mathrm{MH}}$, obtained by
projecting $(q_{ij} A_{ij})$ to zero row sums. -/
@[nolint defsWithUnderscore]
noncomputable def mhRateMatrix [Fintype V] (π : V → ℝ) (q : Matrix V V ℝ) : Matrix V V ℝ :=
  rowZeroProj (Matrix.of fun i j ↦ q i j * mhAcceptMatrix π q i j)
/-- Definitional expansion of `mhRateMatrix`. -/
lemma mhRateMatrix_def [Fintype V] (π : V → ℝ) (q : Matrix V V ℝ) :
    mhRateMatrix π q = rowZeroProj (Matrix.of fun i j ↦ q i j * mhAcceptMatrix π q i j) := by rfl
/-- Off-diagonal entry $q_{ij} A_{ij}$ ($i \ne j$) of `mhRateMatrix π q`. -/
lemma mhRateMatrix_of_ne [Fintype V] (π : V → ℝ) (q : Matrix V V ℝ) {i j : V} (hij : i ≠ j) :
    mhRateMatrix π q i j = q i j * mhAcceptMatrix π q i j := rowZeroProj_of_ne _ hij
/-- Diagonal entry $-\sum_{j \ne i} q_{ij} A_{ij}$ of `mhRateMatrix π q`. -/
lemma mhRateMatrix_diag [Fintype V] [DecidableEq V] (π : V → ℝ) (q : Matrix V V ℝ) (i : V) :
    mhRateMatrix π q i i = -∑ j ∈ Finset.univ.erase i, q i j * mhAcceptMatrix π q i j :=
  rowZeroProj_diag _ i

/-- Off-diagonal minimum formula $Q^{\mathrm{MH}}_{ij} = \min(\frac{\pi_j}{\pi_i} q_{ji}, q_{ij})$
for $i \ne j$ when $\pi_i > 0$, $q_{ij} \ge 0$, and $\pi_j q_{ji} \ge 0$. -/
theorem mhRateMatrix_offDiag_eq_min [Fintype V] {π : V → ℝ} {q : Matrix V V ℝ} {i j : V}
    (hij : i ≠ j) (hπi : 0 < π i) (hqij : 0 ≤ q i j) (hπjqji : 0 ≤ π j * q j i) :
    mhRateMatrix π q i j = min ((π j / π i) * q j i) (q i j) := by
  rw [mhRateMatrix_of_ne π q hij, mhAcceptMatrix_apply]
  rcases hqij.eq_or_lt with hq0 | hqpos
  · rw [← hq0, zero_mul]
    have hnn : 0 ≤ (π j / π i) * q j i := by
      rw [div_mul_eq_mul_div, mul_comm (π j), mul_comm (q j i)]; exact div_nonneg hπjqji hπi.le
    exact (min_eq_right hnn).symm
  · have hprod : 0 < π i * q i j := mul_pos hπi hqpos
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hprod h, mul_min_of_nonneg _ _ hqij, mul_one]
    congr 1
    have hπne : π i ≠ 0 := hπi.ne'; have hqne : q i j ≠ 0 := hqpos.ne'
    field_simp [hπne, hqne]

/-- `mhRateMatrix π q` is a Markov generator whenever $\pi \ge 0$ and $q$ has nonnegative
off-diagonal entries. -/
theorem isMarkovGenerator_mhRateMatrix [Fintype V] {π : V → ℝ} {q : Matrix V V ℝ}
    (hq : ∀ i j, i ≠ j → 0 ≤ q i j) (hπ : ∀ i, 0 ≤ π i) :
    (mhRateMatrix π q).IsMarkovGenerator := by
  let M : V → V → ℝ := fun i j ↦ q i j * mhAcceptMatrix π q i j
  change (ProbabilityTheory.jumpRateMatrix M).IsMarkovGenerator
  rw [Matrix.isMarkovGenerator_jumpRateMatrix_iff, ProbabilityTheory.hasNonnegOffDiag_iff]
  exact fun i j hij ↦
    mul_nonneg (hq i j hij) (mhAcceptMatrix_nonneg (mul_nonneg (hπ j) (hq j i hij.symm)))

/-- `mhRateMatrix π q` satisfies detailed balance with respect to $\pi$ whenever $\pi > 0$ and $q$
has nonnegative off-diagonal entries. -/
theorem isReversibleMeasure_mhRateMatrix [Fintype V] {π : V → ℝ} {q : Matrix V V ℝ}
    (hπ : ∀ i, 0 < π i) (hq : ∀ i j, i ≠ j → 0 ≤ q i j) :
    ProbabilityTheory.IsReversibleMeasure (mhRateMatrix π q) π := by
  intro i j; by_cases hij : i = j
  · subst hij; rfl
  · have hji : j ≠ i := Ne.symm hij
    have h1 := mhRateMatrix_offDiag_eq_min hij (hπ i) (hq i j hij)
      (mul_nonneg (hπ j).le (hq j i hji))
    have h2 := mhRateMatrix_offDiag_eq_min hji (hπ j) (hq j i hji)
      (mul_nonneg (hπ i).le (hq i j hij))
    rw [h1, h2, mul_min_of_nonneg _ _ (hπ i).le, mul_min_of_nonneg _ _ (hπ j).le]
    have hleft : π i * (π j / π i * q j i) = π j * q j i := by
      have hne : π i ≠ 0 := (hπ i).ne'; field_simp [hne]
    have hright : π j * (π i / π j * q i j) = π i * q i j := by
      have hne : π j ≠ 0 := (hπ j).ne'; field_simp [hne]
    rw [hleft, hright, min_comm]

/-- Stationarity $\pi \mathbin{{}_v*} Q^{\mathrm{MH}} = 0$ of the target distribution $\pi$ under
the Metropolis–Hastings rate matrix. -/
theorem vecMul_mhRateMatrix_eq_zero [Fintype V] {π : V → ℝ} {q : Matrix V V ℝ}
    (hπ : ∀ i, 0 < π i) (hq : ∀ i j, i ≠ j → 0 ≤ q i j) :
    π ᵥ* mhRateMatrix π q = 0 :=
  vecMul_eq_zero_of_isReversibleMeasure
    (isMarkovGenerator_mhRateMatrix hq fun i ↦ (hπ i).le)
    (isReversibleMeasure_mhRateMatrix hπ hq)

/-- Normalizing-constant invariance of `mhAcceptMatrix`: scaling $\pi$ by any $Z > 0$ leaves the
acceptance-rejection probabilities unchanged. -/
theorem mhAcceptMatrix_smul_pos {Z : ℝ} (hZ : 0 < Z) (π : V → ℝ) (q : Matrix V V ℝ) :
    mhAcceptMatrix (Z • π) q = mhAcceptMatrix π q := by
  ext i j; simp only [mhAcceptMatrix_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
  have hiff : (0 < Z * (π i * q i j)) ↔ 0 < π i * q i j := mul_pos_iff_of_pos_left hZ
  by_cases hpos : 0 < π i * q i j
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hiff.mpr hpos) h,
      ite_eq_left_iff.mpr fun h ↦ absurd hpos h, mul_div_mul_left _ _ hZ.ne']
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mp h) hpos,
      ite_eq_right_iff.mpr fun h ↦ absurd h hpos]

/-- Normalizing-constant invariance of `mhRateMatrix`: scaling $\pi$ by any $Z > 0$ leaves
$Q^{\mathrm{MH}}$ unchanged. -/
theorem mhRateMatrix_smul_pos [Fintype V] {Z : ℝ} (hZ : 0 < Z) (π : V → ℝ) (q : Matrix V V ℝ) :
    mhRateMatrix (Z • π) q = mhRateMatrix π q := by
  rw [mhRateMatrix_def, mhAcceptMatrix_smul_pos hZ, mhRateMatrix_def]

private lemma transGen_map {r₁ r₂ : V → V → Prop}
    (hstep : ∀ a b, r₁ a b → r₂ a b) {i j : V} (ht : Relation.TransGen r₁ i j) :
    Relation.TransGen r₂ i j := by
  induction ht with
  | single h => exact Relation.TransGen.single (hstep _ _ h)
  | tail _ h ih => exact Relation.TransGen.tail ih (hstep _ _ h)

/-- When $\pi > 0$, $q$ has nonnegative off-diagonal entries, and distinct states communicate via
bidirectionally positive proposal transitions ($q_{ab} > 0$ and $q_{ba} > 0$), `mhRateMatrix π q`
is an irreducible Markov generator. -/
theorem isIrreducibleGenerator_mhRateMatrix [Fintype V] {π : V → ℝ} {q : Matrix V V ℝ}
    (hπ : ∀ i, 0 < π i) (hq : ∀ i j, i ≠ j → 0 ≤ q i j)
    (hconn : ∀ i j : V, i ≠ j → Relation.TransGen (fun a b ↦ a ≠ b ∧ 0 < q a b ∧ 0 < q b a) i j) :
    (mhRateMatrix π q).IsIrreducibleGenerator := by
  refine ⟨isMarkovGenerator_mhRateMatrix hq fun i ↦ (hπ i).le, fun i j ↦ ?_⟩
  by_cases hij : i = j
  · subst hij; exact Relation.ReflTransGen.refl
  · refine (transGen_map (fun a b ⟨hab, hqab, hqba⟩ ↦ ⟨hab, ?_⟩) (hconn i j hij)).to_reflTransGen
    rw [mhRateMatrix_offDiag_eq_min hab (hπ a) hqab.le (mul_pos (hπ b) hqba).le]
    exact lt_min (mul_pos (div_pos (hπ b) (hπ a)) hqba) hqab

end MetropolisHastings

/-! ### 4. Sylvester's law of inertia, spectral theory of $\omega$ and $Q$, and Perron–Frobenius -/

section InertiaAndSpectrum

section SylvesterHelpers
private noncomputable def eigSign {V : Type*} (d : V → ℝ) (i : V) : ℝ :=
  if 0 < d i then 1 else if d i < 0 then -1 else 0
private noncomputable def eigScale {V : Type*} (d : V → ℝ) (i : V) : ℝ :=
  if d i = 0 then 1 else √(|d i|)

private noncomputable def trichotomyEquiv {V : Type*} (d : V → ℝ) :
    V ≃ {i : V // 0 < d i} ⊕ ({i : V // d i < 0} ⊕ {i : V // d i = 0}) where
  toFun i :=
    if hpos : 0 < d i then .inl ⟨i, hpos⟩
    else if hneg : d i < 0 then .inr (.inl ⟨i, hneg⟩)
    else .inr (.inr ⟨i, le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)⟩)
  invFun
    | .inl i => i.1
    | .inr (.inl i) => i.1
    | .inr (.inr i) => i.1
  left_inv i := by dsimp; split_ifs <;> rfl
  right_inv x := by
    rcases x with ⟨i, hi⟩ | (⟨i, hi⟩ | ⟨i, hi⟩) <;>
      (dsimp; split_ifs <;> first | rfl | exfalso; linarith)

private lemma eigSign_trichotomyEquiv_symm {V : Type*} (d : V → ℝ)
    (x : {i : V // 0 < d i} ⊕ ({i : V // d i < 0} ⊕ {i : V // d i = 0})) :
    eigSign d ((trichotomyEquiv d).symm x) =
      match x with
      | .inl _ => 1
      | .inr (.inl _) => -1
      | .inr (.inr _) => 0 := by
  rcases x with ⟨i, hi⟩ | (⟨i, hi⟩ | ⟨i, hi⟩) <;>
    (change eigSign d i = _; dsimp [eigSign]; split_ifs <;> linarith)
end SylvesterHelpers

section SylvesterInertia
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Number of strictly positive eigenvalues (counted with multiplicity) of a real symmetric matrix
$A \in \mathbb{R}^{V \times V}$. -/
@[nolint defsWithUnderscore]
noncomputable def posEigCount {A : Matrix V V ℝ} (hA : A.IsSymm) : ℕ :=
  Fintype.card {i : V // 0 < (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i}
/-- Definitional expansion of `posEigCount`. -/
lemma posEigCount_def {A : Matrix V V ℝ} (hA : A.IsSymm) :
    posEigCount hA =
      Fintype.card {i : V // 0 < (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i} := by rfl

/-- Number of strictly negative eigenvalues (counted with multiplicity) of a real symmetric matrix
$A \in \mathbb{R}^{V \times V}$. -/
@[nolint defsWithUnderscore]
noncomputable def negEigCount {A : Matrix V V ℝ} (hA : A.IsSymm) : ℕ :=
  Fintype.card {i : V // (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i < 0}
/-- Definitional expansion of `negEigCount`. -/
lemma negEigCount_def {A : Matrix V V ℝ} (hA : A.IsSymm) :
    negEigCount hA =
      Fintype.card {i : V // (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i < 0} := by rfl

/-- Number of zero eigenvalues (counted with multiplicity) of a real symmetric matrix
$A \in \mathbb{R}^{V \times V}$. -/
@[nolint defsWithUnderscore]
noncomputable def zeroEigCount {A : Matrix V V ℝ} (hA : A.IsSymm) : ℕ :=
  Fintype.card {i : V // (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i = 0}
/-- Definitional expansion of `zeroEigCount`. -/
lemma zeroEigCount_def {A : Matrix V V ℝ} (hA : A.IsSymm) :
    zeroEigCount hA =
      Fintype.card {i : V // (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i = 0} := by rfl

/-- For any real symmetric matrix $A \in \mathbb{R}^{V \times V}$, the positive, negative, and zero
eigenvalue counts sum to $|V|$. -/
theorem posEigCount_add_negEigCount_add_zeroEigCount {A : Matrix V V ℝ} (hA : A.IsSymm) :
    posEigCount hA + negEigCount hA + zeroEigCount hA = Fintype.card V := by
  set eig := (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues
  simp only [posEigCount_def, negEigCount_def, zeroEigCount_def, Fintype.card_subtype]
  have hdisj₁ : Disjoint (Finset.univ.filter fun i : V ↦ 0 < eig i)
      (Finset.univ.filter fun i : V ↦ eig i < 0) :=
    Finset.disjoint_filter.mpr fun _ _ hpos hneg ↦ (lt_asymm hpos hneg).elim
  have hdisj₂ : Disjoint
      ((Finset.univ.filter fun i : V ↦ 0 < eig i) ∪ (Finset.univ.filter fun i : V ↦ eig i < 0))
      (Finset.univ.filter fun i : V ↦ eig i = 0) := by
    rw [Finset.disjoint_union_left]
    exact ⟨Finset.disjoint_filter.mpr fun _ _ hpos hzero ↦ hpos.ne' hzero,
      Finset.disjoint_filter.mpr fun _ _ hneg hzero ↦ hneg.ne hzero⟩
  rw [← Finset.card_union_of_disjoint hdisj₁, ← Finset.card_union_of_disjoint hdisj₂]
  congr 1; ext i
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  rcases lt_trichotomy (eig i) 0 with hneg | hzero | hpos
  · exact Or.inl (Or.inr hneg)
  · exact Or.inr hzero
  · exact Or.inl (Or.inl hpos)

private lemma spectral_congr_diagonal {A : Matrix V V ℝ} (hA : A.IsSymm) :
    ∃ U : Matrix V V ℝ, U * Uᵀ = 1 ∧ IsUnit U.det ∧
      A = U * Matrix.diagonal (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues * Uᵀ := by
  let hAH := Matrix.isHermitian_iff_isSymm.mpr hA
  let U : Matrix V V ℝ := (hAH.eigenvectorUnitary : Matrix V V ℝ)
  have hUU : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hAH.eigenvectorUnitary
  have hdet : IsUnit U.det := isUnit_iff_exists_inv.mpr ⟨Uᵀ.det, by
    rw [← Matrix.det_mul, hUU, Matrix.det_one]⟩
  have hRCLike : (RCLike.ofReal : ℝ → ℝ) ∘ hAH.eigenvalues = hAH.eigenvalues := by rfl
  exact ⟨U, hUU, hdet, by
    simpa [U, Unitary.conjStarAlgAut_apply, hRCLike, Matrix.star_eq_conjTranspose] using
      hAH.spectral_theorem⟩

private lemma toQuadraticForm_equiv_eigenvalues {A : Matrix V V ℝ} (hA : A.IsSymm) :
    A.toQuadraticForm'.Equivalent
      (QuadraticMap.weightedSumSquares ℝ (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues) := by
  set eig := (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues
  obtain ⟨U, -, hUdet, hAU⟩ := spectral_congr_diagonal hA
  have hq : A.toQuadraticForm' = (U * Matrix.diagonal eig * Uᵀ).toQuadraticForm' :=
    congrArg Matrix.toQuadraticForm' hAU
  rw [hq, ← Matrix.toQuadraticForm'_diagonal]
  exact ⟨Matrix.isometryEquivCongr hUdet _⟩

private lemma posEigCount_eq_sigPos {A : Matrix V V ℝ} (hA : A.IsSymm) :
    posEigCount hA = sigPos A.toQuadraticForm' := by
  classical
  rw [QuadraticForm.sigPos_of_equiv_weightedSumSquares (toQuadraticForm_equiv_eigenvalues hA),
    posEigCount_def, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, Finset.card_filter,
    Fintype.card_subtype, Finset.card_filter]

private lemma negEigCount_eq_sigNeg {A : Matrix V V ℝ} (hA : A.IsSymm) :
    negEigCount hA = sigNeg A.toQuadraticForm' := by
  classical
  rw [QuadraticForm.sigNeg_of_equiv_weightedSumSquares (toQuadraticForm_equiv_eigenvalues hA),
    negEigCount_def, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, Finset.card_filter,
    Fintype.card_subtype, Finset.card_filter]

private lemma congr_diagonal_eigSign {A : Matrix V V ℝ} (hA : A.IsSymm) :
    ∃ M : Matrix V V ℝ, IsUnit M.det ∧
      A = M * Matrix.diagonal (eigSign (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues) *
        Mᵀ := by
  set eig := (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues
  obtain ⟨U, -, hUdet, hAU⟩ := spectral_congr_diagonal hA
  set S : Matrix V V ℝ := Matrix.diagonal (eigScale eig)
  have hSpos : ∀ i, 0 < eigScale eig i := fun i ↦ by
    dsimp [eigScale]
    split_ifs with h0
    · exact one_pos
    · exact Real.sqrt_pos.mpr (abs_pos.mpr h0)
  have hSdet : IsUnit S.det := by
    rw [Matrix.det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hSpos i).ne'
  have hdiag : S * Matrix.diagonal (eigSign eig) * Sᵀ = Matrix.diagonal eig := by
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; dsimp [eigScale, eigSign]
    rcases lt_trichotomy (eig i) 0 with hneg | hzero | hpos
    · have hne : eig i ≠ 0 := hneg.ne; have hnpos : ¬ 0 < eig i := not_lt_of_gt hneg
      simp only [hne, hnpos, hneg, ↓reduceIte, abs_of_neg hneg]
      calc √(-eig i) * -1 * √(-eig i) = -(√(-eig i) * √(-eig i)) := by ring
        _ = eig i := by rw [Real.mul_self_sqrt (neg_nonneg.mpr hneg.le), neg_neg]
    · simp [hzero]
    · simp only [hpos.ne', hpos, ↓reduceIte, abs_of_pos hpos, mul_one]
      exact Real.mul_self_sqrt hpos.le
  exact ⟨U * S, by rw [Matrix.det_mul]; exact hUdet.mul hSdet, by
    rw [Matrix.transpose_mul, hAU, ← hdiag]; simp only [Matrix.mul_assoc]⟩

/-- **Sylvester's law of inertia**: two real symmetric matrices $A, B \in \mathbb{R}^{V \times V}$
have the same numbers of positive, negative, and zero eigenvalues if and only if they are congruent
($B = P A P^\top$ for some nonsingular matrix $P$). -/
theorem sylvester_law_of_inertia {A B : Matrix V V ℝ} (hA : A.IsSymm) (hB : B.IsSymm) :
    (posEigCount hA = posEigCount hB ∧
      negEigCount hA = negEigCount hB ∧
      zeroEigCount hA = zeroEigCount hB) ↔
      ∃ P : Matrix V V ℝ, IsUnit P.det ∧ B = P * A * Pᵀ := by
  refine ⟨fun ⟨hpos, hneg, hzero⟩ ↦ ?_, fun ⟨P, hP, hBcongr⟩ ↦ ?_⟩
  · set eigA := (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues
    set eigB := (Matrix.isHermitian_iff_isSymm.mpr hB).eigenvalues
    obtain ⟨MA, hMAdet, hAeq⟩ := congr_diagonal_eigSign hA
    obtain ⟨MB, hMBdet, hBeq⟩ := congr_diagonal_eigSign hB
    let ePos : {i : V // 0 < eigB i} ≃ {i : V // 0 < eigA i} := Fintype.equivOfCardEq hpos.symm
    let eNeg : {i : V // eigB i < 0} ≃ {i : V // eigA i < 0} := Fintype.equivOfCardEq hneg.symm
    let eZero : {i : V // eigB i = 0} ≃ {i : V // eigA i = 0} := Fintype.equivOfCardEq hzero.symm
    let σ : V ≃ V := (trichotomyEquiv eigB).trans <|
      (Equiv.sumCongr ePos (Equiv.sumCongr eNeg eZero)).trans (trichotomyEquiv eigA).symm
    have hσ (i : V) : eigSign eigB i = eigSign eigA (σ i) := by
      obtain ⟨x, rfl⟩ := (trichotomyEquiv eigB).symm.surjective i
      rw [eigSign_trichotomyEquiv_symm]; dsimp [σ]
      rw [Equiv.apply_symm_apply, eigSign_trichotomyEquiv_symm]
      rcases x with _ | (_ | _) <;> rfl
    set Rσ : Matrix V V ℝ := (1 : Matrix V V ℝ).submatrix σ id
    have hRσ_diag (d : V → ℝ) : Rσ * Matrix.diagonal d * Rσᵀ = Matrix.diagonal (d ∘ σ) := by
      ext i k
      simp only [Rσ, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
        Matrix.diagonal_apply, Matrix.one_apply, mul_ite, mul_zero]
      rw [Finset.sum_eq_single (σ k)]
      · rw [Finset.sum_eq_single (σ i)]
        · by_cases hik : i = k
          · subst hik; simp
          · simp [hik, σ.injective.ne hik]
        · intro l _ hl; simp [Ne.symm hl]
        · simp
      · intro j _ hj; simp [Ne.symm hj]
      · simp
    have hRσ_one : Rσ * Rσᵀ = 1 := by
      simpa [Function.comp_def, Matrix.diagonal_one] using hRσ_diag (fun _ ↦ (1 : ℝ))
    have hRσdet : IsUnit Rσ.det := isUnit_iff_exists_inv.mpr ⟨Rσᵀ.det, by
      rw [← Matrix.det_mul, hRσ_one, Matrix.det_one]⟩
    have hMAinv_det : IsUnit (MA⁻¹).det := isUnit_iff_exists_inv.mpr ⟨MA.det, by
      rw [← Matrix.det_mul, Matrix.nonsing_inv_mul _ hMAdet, Matrix.det_one]⟩
    have hDA : Matrix.diagonal (eigSign eigA) = MA⁻¹ * A * (MA⁻¹)ᵀ := by
      have h1 : MA⁻¹ * MA = 1 := Matrix.nonsing_inv_mul _ hMAdet
      have h2 : MAᵀ * (MA⁻¹)ᵀ = 1 := by rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
      calc
        Matrix.diagonal (eigSign eigA)
            = (MA⁻¹ * MA) * Matrix.diagonal (eigSign eigA) * (MAᵀ * (MA⁻¹)ᵀ) := by
          rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
        _ = MA⁻¹ * (MA * Matrix.diagonal (eigSign eigA) * MAᵀ) * (MA⁻¹)ᵀ := by
          simp only [Matrix.mul_assoc]
        _ = MA⁻¹ * A * (MA⁻¹)ᵀ := by rw [← hAeq]
    have hDB : Matrix.diagonal (eigSign eigB) = Rσ * Matrix.diagonal (eigSign eigA) * Rσᵀ := by
      rw [hRσ_diag]; congr 1; exact funext hσ
    refine ⟨MB * Rσ * MA⁻¹, ?_, ?_⟩
    · rw [Matrix.det_mul, Matrix.det_mul]
      exact (hMBdet.mul hRσdet).mul hMAinv_det
    · rw [hBeq, hDB, hDA]
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  · have hequiv : B.toQuadraticForm'.Equivalent A.toQuadraticForm' := by
      rw [hBcongr]; exact ⟨Matrix.isometryEquivCongr hP A⟩
    have hp : posEigCount hA = posEigCount hB := by
      rw [posEigCount_eq_sigPos, posEigCount_eq_sigPos, hequiv.sigPos_eq]
    have hn : negEigCount hA = negEigCount hB := by
      rw [negEigCount_eq_sigNeg, negEigCount_eq_sigNeg, hequiv.sigNeg_eq]
    have hsumA := posEigCount_add_negEigCount_add_zeroEigCount hA
    have hsumB := posEigCount_add_negEigCount_add_zeroEigCount hB
    exact ⟨hp, hn, by omega⟩

end SylvesterInertia

section SpectralOmegaAndQ
variable {V : Type*} [Fintype V]

/-- Negation $-\omega = -\mathrm{diag}(\pi)\,Q$ is positive semidefinite whenever $\pi \ge 0$ and
$Q$ is a reversible Markov generator. -/
theorem posSemidef_neg_edgeWeight {π : V → ℝ} {Q : Matrix V V ℝ} (hπ : ∀ i, 0 ≤ π i)
    (hQ : Q.IsMarkovGenerator) (hRev : ProbabilityTheory.IsReversibleMeasure Q π) :
    (-edgeWeight π Q).PosSemidef := by
  classical
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_edgeWeight hRev).neg) fun x ↦ ?_
  simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg, dotProduct_mulVec_edgeWeight hQ hRev]
  rw [show -(-(1 / 2 : ℝ) * ∑ i, ∑ j ∈ Finset.univ.erase i, edgeWeight π Q i j * (x i - x j) ^ 2) =
    (1 / 2 : ℝ) * ∑ i, ∑ j ∈ Finset.univ.erase i, (π i * Q i j) * (x i - x j) ^ 2 by
      simp [edgeWeight_apply]]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j hj ↦
    mul_nonneg (mul_nonneg (hπ i) (hQ.offDiag (Finset.ne_of_mem_erase hj).symm)) (sq_nonneg _))

omit [Fintype V] in
private lemma eq_of_reflTransGen_step {x : V → ℝ} {Q : Matrix V V ℝ}
    (hstep : ∀ {a b : V}, a ≠ b → 0 < Q a b → x a = x b) {i j : V}
    (ht : Relation.ReflTransGen (fun a b ↦ a ≠ b ∧ 0 < Q a b) i j) : x i = x j := by
  induction ht with
  | refl => rfl
  | tail _ hbc ih => exact ih.trans (hstep hbc.1 hbc.2)

private lemma quad_edgeWeight_eq_zero_imp_const {π : V → ℝ} {Q : Matrix V V ℝ} (hπ : ∀ i, 0 < π i)
    (hIrr : Q.IsIrreducibleGenerator) (hRev : ProbabilityTheory.IsReversibleMeasure Q π)
    {x : V → ℝ} (hquad : x ⬝ᵥ (edgeWeight π Q *ᵥ x) = 0) :
    x ∈ Submodule.span ℝ {(1 : V → ℝ)} := by
  classical
  rw [dotProduct_mulVec_edgeWeight hIrr.isMarkovGenerator hRev x, mul_eq_zero,
    or_iff_right (by norm_num : -(1 / 2 : ℝ) ≠ 0)] at hquad
  have hterm : ∀ i, ∀ j ∈ Finset.univ.erase i, edgeWeight π Q i j * (x i - x j) ^ 2 = 0 := by
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Finset.sum_nonneg fun j hj ↦
      mul_nonneg (mul_nonneg (hπ i).le
        (hIrr.isMarkovGenerator.offDiag (Finset.ne_of_mem_erase hj).symm))
        (sq_nonneg _)).mp hquad
    exact fun i j hj ↦ (Finset.sum_eq_zero_iff_of_nonneg fun k hk ↦ mul_nonneg (mul_nonneg (hπ i).le
      (hIrr.isMarkovGenerator.offDiag (Finset.ne_of_mem_erase hk).symm)) (sq_nonneg _)).mp
        (hrow i (Finset.mem_univ i)) j hj
  have hstep : ∀ {a b : V}, a ≠ b → 0 < Q a b → x a = x b := fun {a b} hab hQab ↦ by
    have h0 := hterm a b (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)
    rw [edgeWeight_apply, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero] at h0
    exact h0.resolve_left (mul_pos (hπ a) hQab).ne'
  have hconst : ∀ i j : V, x i = x j := fun i j ↦ eq_of_reflTransGen_step hstep (hIrr.reachable i j)
  rw [Submodule.mem_span_singleton]
  cases isEmpty_or_nonempty V
  · exact ⟨0, funext fun i ↦ isEmptyElim i⟩
  · obtain ⟨i₀⟩ := ‹Nonempty V›; exact ⟨x i₀, funext fun i ↦ by simp [hconst i₀ i]⟩

/-- For a strictly positive weight vector $\pi$ and an irreducible reversible Markov generator $Q$,
the column-vector kernel $\{x \mid \omega x = 0\}$ of $\omega = \mathrm{diag}(\pi)\,Q$ equals the
span of $\mathbbm{1}$. -/
theorem setOf_mulVec_edgeWeight_eq_zero {π : V → ℝ} {Q : Matrix V V ℝ} (hπ : ∀ i, 0 < π i)
    (hIrr : Q.IsIrreducibleGenerator) (hRev : ProbabilityTheory.IsReversibleMeasure Q π) :
    {x : V → ℝ | edgeWeight π Q *ᵥ x = 0} = (Submodule.span ℝ {(1 : V → ℝ)} : Set (V → ℝ)) := by
  ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hmul : edgeWeight π Q *ᵥ x = 0 := hx
    exact quad_edgeWeight_eq_zero_imp_const hπ hIrr hRev (by rw [hmul, dotProduct_zero])
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    change edgeWeight π Q *ᵥ (c • (1 : V → ℝ)) = 0
    rw [Matrix.mulVec_smul]
    have h10 : edgeWeight π Q *ᵥ (1 : V → ℝ) = 0 := by
      ext i; simpa [Matrix.mulVec, dotProduct] using edgeWeight_row_sum π hIrr.isMarkovGenerator i
    rw [h10, smul_zero]

/-- For a strictly positive weight vector $\pi$ and an irreducible reversible Markov generator $Q$,
the row-vector kernel $\{x \mid x \mathbin{{}_v*} \omega = 0\}$ equals the span of $\mathbbm{1}$. -/
theorem setOf_vecMul_edgeWeight_eq_zero {π : V → ℝ} {Q : Matrix V V ℝ} (hπ : ∀ i, 0 < π i)
    (hIrr : Q.IsIrreducibleGenerator) (hRev : ProbabilityTheory.IsReversibleMeasure Q π) :
    {x : V → ℝ | x ᵥ* edgeWeight π Q = 0} = (Submodule.span ℝ {(1 : V → ℝ)} : Set (V → ℝ)) := by
  have hvec (x : V → ℝ) : x ᵥ* edgeWeight π Q = edgeWeight π Q *ᵥ x := by
    rw [← Matrix.mulVec_transpose, (isSymm_edgeWeight hRev).eq]
  simp_rw [hvec]; exact setOf_mulVec_edgeWeight_eq_zero hπ hIrr hRev

/-- On a nonempty finite state space $V$, $\omega = \mathrm{diag}(\pi)\,Q$ is strictly negative
definite on `simplexTangent V` ($\mathbbm{1}^\perp$) whenever $\pi > 0$ and $Q$ is an irreducible
reversible Markov generator. -/
theorem dotProduct_mulVec_edgeWeight_neg_of_mem_simplexTangent [Nonempty V] {π : V → ℝ}
    {Q : Matrix V V ℝ} (hπ : ∀ i, 0 < π i) (hIrr : Q.IsIrreducibleGenerator)
    (hRev : ProbabilityTheory.IsReversibleMeasure Q π) {x : V → ℝ} (hx : x ∈ simplexTangent V)
    (hx0 : x ≠ 0) :
    x ⬝ᵥ (edgeWeight π Q *ᵥ x) < 0 := by
  have hpsd := posSemidef_neg_edgeWeight (fun i ↦ (hπ i).le) hIrr.isMarkovGenerator hRev
  have hnonpos : x ⬝ᵥ (edgeWeight π Q *ᵥ x) ≤ 0 := by
    simpa [Matrix.neg_mulVec, dotProduct_neg] using hpsd.dotProduct_mulVec_nonneg x
  refine lt_of_le_of_ne hnonpos fun heq ↦ hx0 ?_
  have hmem : x ∈ Submodule.span ℝ {(1 : V → ℝ)} ⊓ simplexTangent V :=
    ⟨quad_edgeWeight_eq_zero_imp_const hπ hIrr hRev heq, hx⟩
  rw [disjoint_span_one_simplexTangent (V := V)] at hmem
  exact (Submodule.mem_bot ℝ).mp hmem

/-- On a finite state space with $\pi \ge 0$ and reversible Markov generator $Q$, the edge-weight
matrix $\omega$ has zero positive eigenvalues. -/
theorem posEigCount_edgeWeight [DecidableEq V] {π : V → ℝ} {Q : Matrix V V ℝ} (hπ : ∀ i, 0 ≤ π i)
    (hQ : Q.IsMarkovGenerator) (hRev : ProbabilityTheory.IsReversibleMeasure Q π) :
    posEigCount (isSymm_edgeWeight hRev) = 0 := by
  rw [posEigCount_eq_sigPos]
  refine (QuadraticForm.forall_nonpos_iff_sigPos_eq_zero _).mp fun x ↦ ?_
  rw [Matrix.toQuadraticForm'_apply]
  simpa [Matrix.neg_mulVec, dotProduct_neg] using
    (posSemidef_neg_edgeWeight hπ hQ hRev).dotProduct_mulVec_nonneg x

/-- On a nonempty finite state space with $\pi > 0$ and irreducible reversible Markov generator $Q$,
$\omega = \mathrm{diag}(\pi)\,Q$ has $|V| - 1$ strictly negative eigenvalues. -/
theorem negEigCount_edgeWeight [DecidableEq V] [Nonempty V] {π : V → ℝ} {Q : Matrix V V ℝ}
    (hπ : ∀ i, 0 < π i) (hIrr : Q.IsIrreducibleGenerator)
    (hRev : ProbabilityTheory.IsReversibleMeasure Q π) :
    negEigCount (isSymm_edgeWeight hRev) = Fintype.card V - 1 := by
  have hpos := posEigCount_edgeWeight (fun i ↦ (hπ i).le) hIrr.isMarkovGenerator hRev
  have hsum := posEigCount_add_negEigCount_add_zeroEigCount (isSymm_edgeWeight hRev)
  have hge : Fintype.card V - 1 ≤ negEigCount (isSymm_edgeWeight hRev) := by
    rw [negEigCount_eq_sigNeg, ← finrank_simplexTangent (V := V)]
    refine le_sigNeg_of_negDef (R := ℝ) (Q := (edgeWeight π Q).toQuadraticForm') ?_
    rintro ⟨x, hx⟩ hx0
    rw [QuadraticMap.restrict_apply, neg_apply, Matrix.toQuadraticForm'_apply, neg_pos]
    exact dotProduct_mulVec_edgeWeight_neg_of_mem_simplexTangent hπ hIrr hRev hx
      (Subtype.coe_ne_coe.mpr hx0)
  have hzpos : 1 ≤ zeroEigCount (isSymm_edgeWeight hRev) := by
    by_contra! hz0
    have hzero : zeroEigCount (isSymm_edgeWeight hRev) = 0 := Nat.lt_one_iff.mp hz0
    let hHerm := Matrix.isHermitian_iff_isSymm.mpr (isSymm_edgeWeight hRev)
    have hne0 : ∀ i : V, hHerm.eigenvalues i ≠ 0 := fun i hi ↦ by
      have hcard : 0 < zeroEigCount (isSymm_edgeWeight hRev) := Fintype.card_pos_iff.mpr ⟨⟨i, hi⟩⟩
      omega
    have hdet : IsUnit (edgeWeight π Q).det := by
      rw [hHerm.det_eq_prod_eigenvalues, isUnit_iff_ne_zero]
      exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hne0 i
    have h10 : edgeWeight π Q *ᵥ (1 : V → ℝ) = 0 := by
      ext i; simpa [Matrix.mulVec, dotProduct] using edgeWeight_row_sum π hIrr.isMarkovGenerator i
    have h1eq0 : (1 : V → ℝ) = 0 := by
      calc (1 : V → ℝ) = ((edgeWeight π Q)⁻¹ * edgeWeight π Q) *ᵥ (1 : V → ℝ) := by
            rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
        _ = (edgeWeight π Q)⁻¹ *ᵥ (edgeWeight π Q *ᵥ (1 : V → ℝ)) := (Matrix.mulVec_mulVec ..).symm
        _ = 0 := by rw [h10, Matrix.mulVec_zero]
    obtain ⟨i₀⟩ := ‹Nonempty V›; exact one_ne_zero (congrFun h1eq0 i₀)
  have hcard : 1 ≤ Fintype.card V := Fintype.card_pos
  omega

/-- On a nonempty finite state space with $\pi > 0$ and irreducible reversible Markov generator $Q$,
$\omega = \mathrm{diag}(\pi)\,Q$ has eigenvalue $0$ with multiplicity $1$. -/
theorem zeroEigCount_edgeWeight [DecidableEq V] [Nonempty V] {π : V → ℝ} {Q : Matrix V V ℝ}
    (hπ : ∀ i, 0 < π i) (hIrr : Q.IsIrreducibleGenerator)
    (hRev : ProbabilityTheory.IsReversibleMeasure Q π) :
    zeroEigCount (isSymm_edgeWeight hRev) = 1 := by
  have hpos := posEigCount_edgeWeight (fun i ↦ (hπ i).le) hIrr.isMarkovGenerator hRev
  have hneg := negEigCount_edgeWeight hπ hIrr hRev
  have hsum := posEigCount_add_negEigCount_add_zeroEigCount (isSymm_edgeWeight hRev)
  have hcard : 1 ≤ Fintype.card V := Fintype.card_pos
  omega

/-- Congruence factorization `Matrix.symmetrizedMarkov Q π =
diag(√π)⁻¹ * ω * diag(√π)⁻¹` when $\pi > 0$. -/
theorem symmetrizedMarkov_eq_inv_sqrt_mul_edgeWeight [DecidableEq V] {π : V → ℝ}
    {Q : Matrix V V ℝ} (hπ : ∀ i, 0 < π i) :
    Matrix.symmetrizedMarkov Q π =
      Matrix.diagonal (fun i ↦ (√(π i))⁻¹) * edgeWeight π Q *
        Matrix.diagonal (fun i ↦ (√(π i))⁻¹) := by
  ext i j
  simp only [Matrix.symmetrizedMarkov_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    edgeWeight_apply]
  have hne : √(π i) ≠ 0 := (Real.sqrt_pos.mpr (hπ i)).ne'
  calc √(π i) * Q i j / √(π j) = (√(π i))⁻¹ * ((√(π i) * √(π i)) * Q i j) * (√(π j))⁻¹ := by
        rw [div_eq_mul_inv, ← mul_assoc (√(π i))⁻¹, ← mul_assoc (√(π i))⁻¹,
          inv_mul_cancel₀ hne, one_mul, mul_assoc]
    _ = (√(π i))⁻¹ * (π i * Q i j) * (√(π j))⁻¹ := by rw [Real.mul_self_sqrt (hπ i).le]

/-- Similarity factorization $Q = \mathrm{diag}(\sqrt{\pi})^{-1}\,
(\mathrm{symmetrizedMarkov}\,Q\,\pi)\,\mathrm{diag}(\sqrt{\pi})$ when $\pi > 0$. -/
theorem eq_inv_sqrt_mul_symmetrizedMarkov_mul_sqrt [DecidableEq V] {π : V → ℝ}
    {Q : Matrix V V ℝ} (hπ : ∀ i, 0 < π i) :
    Q = Matrix.diagonal (fun i ↦ (√(π i))⁻¹) * Matrix.symmetrizedMarkov Q π *
      Matrix.diagonal (fun i ↦ √(π i)) := by
  ext i j; simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.symmetrizedMarkov_apply]
  have hsi : √(π i) ≠ 0 := (Real.sqrt_pos.mpr (hπ i)).ne'
  have hsj : √(π j) ≠ 0 := (Real.sqrt_pos.mpr (hπ j)).ne'
  field_simp [hsi, hsj]

private lemma inertia_symmetrizedMarkov_eq_edgeWeight [DecidableEq V] {π : V → ℝ}
    {Q : Matrix V V ℝ} (hπ : ∀ i, 0 < π i) (hRev : ProbabilityTheory.IsReversibleMeasure Q π) :
    posEigCount (isSymm_edgeWeight hRev) =
        posEigCount (Matrix.isSymm_symmetrizedMarkov hRev hπ) ∧
      negEigCount (isSymm_edgeWeight hRev) =
        negEigCount (Matrix.isSymm_symmetrizedMarkov hRev hπ) ∧
      zeroEigCount (isSymm_edgeWeight hRev) =
        zeroEigCount (Matrix.isSymm_symmetrizedMarkov hRev hπ) :=
  (sylvester_law_of_inertia (isSymm_edgeWeight hRev)
    (Matrix.isSymm_symmetrizedMarkov hRev hπ)).mpr
    ⟨Matrix.diagonal (fun i ↦ (√(π i))⁻¹), by
      rw [Matrix.det_diagonal, isUnit_iff_ne_zero]
      exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ inv_ne_zero (Real.sqrt_pos.mpr (hπ i)).ne',
      by rw [Matrix.diagonal_transpose, symmetrizedMarkov_eq_inv_sqrt_mul_edgeWeight hπ]⟩

/-- Every complex eigenvalue $\mu \in \sigma_{\mathbb{C}}(Q)$ of a reversible Markov generator $Q$
with $\pi > 0$ has zero imaginary part and nonpositive real part. -/
theorem im_eq_zero_and_re_nonpos_of_mem_spectrum_complex [DecidableEq V] {π : V → ℝ}
    {Q : Matrix V V ℝ} (hπ : ∀ i, 0 < π i) (hQ : Q.IsMarkovGenerator)
    (hRev : ProbabilityTheory.IsReversibleMeasure Q π) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (Q.map Complex.ofReal)) :
    μ.im = 0 ∧ μ.re ≤ 0 := by
  obtain ⟨i, rfl⟩ := Matrix.exists_eigenvalue_eq_of_mem_spectrum_complex hRev hπ hμ
  simp only [Complex.ofReal_im, Complex.ofReal_re, true_and]
  have hpos0 : posEigCount (Matrix.isSymm_symmetrizedMarkov hRev hπ) = 0 := by
    rw [← (inertia_symmetrizedMarkov_eq_edgeWeight hπ hRev).1]
    exact posEigCount_edgeWeight (fun j ↦ (hπ j).le) hQ hRev
  by_contra! hgt
  have hcard : 0 < posEigCount (Matrix.isSymm_symmetrizedMarkov hRev hπ) :=
    Fintype.card_pos_iff.mpr ⟨⟨i, hgt⟩⟩
  omega

/-- Every real eigenvalue $\alpha \in \sigma_{\mathbb{R}}(Q)$ of a reversible Markov generator $Q$
with $\pi > 0$ satisfies $\alpha \le 0$. -/
theorem nonpos_of_mem_spectrum_real [DecidableEq V] {π : V → ℝ} {Q : Matrix V V ℝ}
    (hπ : ∀ i, 0 < π i) (hQ : Q.IsMarkovGenerator)
    (hRev : ProbabilityTheory.IsReversibleMeasure Q π) {α : ℝ}
    (hα : α ∈ spectrum ℝ Q) : α ≤ 0 := by
  rw [← Matrix.spectrum_symmetrizedMarkov_real hπ,
    (Matrix.isHermitian_iff_isSymm.mpr
      (Matrix.isSymm_symmetrizedMarkov hRev hπ)).spectrum_real_eq_range_eigenvalues] at hα
  obtain ⟨i, rfl⟩ := hα
  have hpos0 : posEigCount (Matrix.isSymm_symmetrizedMarkov hRev hπ) = 0 := by
    rw [← (inertia_symmetrizedMarkov_eq_edgeWeight hπ hRev).1]
    exact posEigCount_edgeWeight (fun j ↦ (hπ j).le) hQ hRev
  by_contra! hgt
  have hcard : 0 < posEigCount (Matrix.isSymm_symmetrizedMarkov hRev hπ) :=
    Fintype.card_pos_iff.mpr ⟨⟨i, hgt⟩⟩
  omega

/-- For any reversible matrix $Q$ with respect to $\pi > 0$, the characteristic polynomial of $Q$
splits into linear factors over $\mathbb{R}$. -/
theorem splits_charpoly_of_isReversibleMeasure [DecidableEq V] {π : V → ℝ} {Q : Matrix V V ℝ}
    (hπ : ∀ i, 0 < π i) (hRev : ProbabilityTheory.IsReversibleMeasure Q π) : Q.charpoly.Splits := by
  rw [← Matrix.charpoly_symmetrizedMarkov hπ]
  exact (Matrix.isHermitian_iff_isSymm.mpr
    (Matrix.isSymm_symmetrizedMarkov hRev hπ)).splits_charpoly

/-- On a nonempty finite state space with $\pi > 0$ and irreducible reversible Markov generator $Q$,
$0$ is a root of $Q$'s characteristic polynomial of algebraic multiplicity $1$. -/
theorem rootMultiplicity_zero_charpoly_eq_one [DecidableEq V] [Nonempty V] {π : V → ℝ}
    {Q : Matrix V V ℝ} (hπ : ∀ i, 0 < π i) (hIrr : Q.IsIrreducibleGenerator)
    (hRev : ProbabilityTheory.IsReversibleMeasure Q π) : Q.charpoly.rootMultiplicity 0 = 1 := by
  let hSHerm := Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_symmetrizedMarkov hRev hπ)
  rw [← Polynomial.count_roots Q.charpoly, ← Matrix.charpoly_symmetrizedMarkov hπ,
    hSHerm.roots_charpoly_eq_eigenvalues]
  have hcount : Multiset.count (0 : ℝ) (Multiset.map hSHerm.eigenvalues Finset.univ.val) =
      zeroEigCount (Matrix.isSymm_symmetrizedMarkov hRev hπ) := by
    rw [Multiset.count_map, zeroEigCount_def, Fintype.card_subtype, Finset.card_def,
      Finset.filter_val]
    congr 2; ext i; exact eq_comm
  have hRCLike : (RCLike.ofReal : ℝ → ℝ) ∘ hSHerm.eigenvalues = hSHerm.eigenvalues := rfl
  rw [hRCLike, hcount, ← (inertia_symmetrizedMarkov_eq_edgeWeight hπ hRev).2.2,
    zeroEigCount_edgeWeight hπ hIrr hRev]

/-- On a finite state space with $\pi > 0$ and irreducible reversible Markov generator $Q$, the
characteristic polynomial of $Q$ has $|V| - 1$ strictly negative real roots counted with
multiplicity. -/
theorem card_neg_roots_charpoly_eq [DecidableEq V] {π : V → ℝ} {Q : Matrix V V ℝ}
    (hπ : ∀ i, 0 < π i) (hIrr : Q.IsIrreducibleGenerator)
    (hRev : ProbabilityTheory.IsReversibleMeasure Q π) :
    Multiset.card (Q.charpoly.roots.filter (· < 0)) = Fintype.card V - 1 := by
  have hSSymm : (Matrix.symmetrizedMarkov Q π).IsSymm := Matrix.isSymm_symmetrizedMarkov hRev hπ
  let hSHerm := Matrix.isHermitian_iff_isSymm.mpr hSSymm
  have hRCLike : (RCLike.ofReal : ℝ → ℝ) ∘ hSHerm.eigenvalues = hSHerm.eigenvalues := rfl
  rw [← Matrix.charpoly_symmetrizedMarkov hπ, hSHerm.roots_charpoly_eq_eigenvalues,
    hRCLike, Multiset.filter_map, Multiset.card_map]
  change Multiset.card (Finset.univ.val.filter fun i : V ↦ hSHerm.eigenvalues i < 0) =
    Fintype.card V - 1
  rw [← Finset.filter_val, ← Finset.card_def, ← Fintype.card_subtype, ← negEigCount_def hSSymm,
    ← (inertia_symmetrizedMarkov_eq_edgeWeight hπ hRev).2.1]
  cases isEmpty_or_nonempty V
  · simp [negEigCount_def]
  · exact negEigCount_edgeWeight hπ hIrr hRev

/-- On a nontrivial finite state space with $\pi > 0$ and irreducible reversible Markov generator
$Q$, the set of strictly negative real eigenvalues of $Q$ is finite and nonempty. -/
theorem finite_and_nonempty_neg_eigenvalues [DecidableEq V] [Nontrivial V] {π : V → ℝ}
    {Q : Matrix V V ℝ} (hπ : ∀ i, 0 < π i) (hIrr : Q.IsIrreducibleGenerator)
    (hRev : ProbabilityTheory.IsReversibleMeasure Q π) :
    {α : ℝ | α < 0 ∧ ¬ Function.Injective (Q - α • 1).mulVec}.Finite ∧
      {α : ℝ | α < 0 ∧ ¬ Function.Injective (Q - α • 1).mulVec}.Nonempty := by
  refine ⟨Q.finite_real_spectrum.subset fun α ⟨_, hni⟩ ↦ ?_, ?_⟩
  · rw [spectrum.mem_iff]; intro ⟨u, hu⟩; apply hni; intro x y hxy
    have hsub : (Q - α • (1 : Matrix V V ℝ)) *ᵥ (x - y) = 0 := by
      rw [Matrix.mulVec_sub, sub_eq_zero]; exact hxy
    have halg : (algebraMap ℝ (Matrix V V ℝ) α - Q) *ᵥ (x - y) = 0 := by
      rw [Algebra.algebraMap_eq_smul_one, ← neg_sub, Matrix.neg_mulVec, hsub, neg_zero]
    have hzero : x - y = 0 := by
      calc x - y = (↑u⁻¹ * ↑u) *ᵥ (x - y) := by rw [Units.inv_mul, Matrix.one_mulVec]
        _ = ↑u⁻¹ *ᵥ ((algebraMap ℝ (Matrix V V ℝ) α - Q) *ᵥ (x - y)) := by
          rw [hu, Matrix.mulVec_mulVec]
        _ = 0 := by rw [halg, Matrix.mulVec_zero]
    exact sub_eq_zero.mp hzero
  · let hSHerm := Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_symmetrizedMarkov hRev hπ)
    have hcard2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
    have hneg : 0 < negEigCount (Matrix.isSymm_symmetrizedMarkov hRev hπ) := by
      rw [← (inertia_symmetrizedMarkov_eq_edgeWeight hπ hRev).2.1,
        negEigCount_edgeWeight hπ hIrr hRev]; omega
    obtain ⟨⟨i, hi⟩⟩ := Fintype.card_pos_iff.mp hneg
    set α := hSHerm.eigenvalues i
    set w : V → ℝ := ⇑(hSHerm.eigenvectorBasis i)
    have hw0 : w ≠ 0 :=
      (WithLp.ofLp_eq_zero 2).ne.mpr (hSHerm.eigenvectorBasis.orthonormal.ne_zero i)
    set v : V → ℝ := fun x ↦ w x / √(π x)
    have hv0 : v ≠ 0 := by
      obtain ⟨x, hx⟩ := Function.ne_iff.mp hw0
      exact Function.ne_iff.mpr ⟨x, div_ne_zero hx (Real.sqrt_pos.mpr (hπ x)).ne'⟩
    have hQv : Q *ᵥ v = α • v := by
      rw [Matrix.mulVec_eq_smul_iff_symmetrizedMarkov hπ]
      have hvw : (fun x ↦ √(π x) * v x) = w := funext fun x ↦
        mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hπ x)).ne'
      rw [hvw]; exact hSHerm.mulVec_eigenvectorBasis i
    refine ⟨α, hi, fun hinj ↦ hv0 (hinj ?_)⟩
    rw [Matrix.mulVec_zero, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hQv, sub_self]

end SpectralOmegaAndQ

section EulerAndPerronFrobenius
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private lemma path_of_reflTransGen_offDiag {Q A : Matrix V V ℝ}
    (hQA : ∀ a b, a ≠ b → 0 < Q a b → 0 < A a b) {i j : V} (hij : i ≠ j)
    (ht : Relation.ReflTransGen (fun a b ↦ a ≠ b ∧ 0 < Q a b) i j) :
    let _ : Quiver V := A.toQuiver
    Nonempty {p : Quiver.Path i j // 0 < p.length} := by
  let _ : Quiver V := A.toQuiver
  induction ht with
  | refl => exact absurd rfl hij
  | @tail b c _ hbc ih =>
    by_cases hib : i = b
    · subst hib; exact ⟨⟨Quiver.Hom.toPath (PLift.up (hQA _ _ hbc.1 hbc.2)), by simp⟩⟩
    · obtain ⟨⟨p, _⟩⟩ := ih hib
      exact ⟨⟨p.cons (PLift.up (hQA _ _ hbc.1 hbc.2)), by simp⟩⟩

/-- For an irreducible Markov generator $Q$ and step size $\Delta t > 0$ satisfying
$1 + \Delta t\,Q_{ii} > 0$ for every state $i$, the forward-Euler transition matrix
$P = I + \Delta t \cdot Q$ is row-stochastic, irreducible, aperiodic, and primitive. -/
theorem isPrimitive_eulerTransition {Q : Matrix V V ℝ} (hIrr : Q.IsIrreducibleGenerator)
    {dt : ℝ} (hdt : 0 < dt) (hdiag : ∀ i, 0 < 1 + dt * Q i i) :
    ProbabilityTheory.IsStochasticMatrix (eulerTransition Q dt) ∧
      (eulerTransition Q dt).IsIrreducible ∧
      (eulerTransition Q dt).IsAperiodic ∧
      (eulerTransition Q dt).IsPrimitive := by
  have hStoch : ProbabilityTheory.IsStochasticMatrix (eulerTransition Q dt) :=
    (isStochasticMatrix_eulerTransition_iff_of_nonneg hIrr.isMarkovGenerator hdt.le).mpr
      fun i ↦ (hdiag i).le
  have hPdiag (i : V) : 0 < eulerTransition Q dt i i := by
    simpa [eulerTransition_diag] using hdiag i
  have hPIrr : (eulerTransition Q dt).IsIrreducible := by
    refine ⟨hStoch.nonneg, fun i j ↦ ?_⟩
    let _ : Quiver V := (eulerTransition Q dt).toQuiver
    by_cases hij : i = j
    · subst hij; exact ⟨Quiver.Hom.toPath (PLift.up (hPdiag i)), by simp⟩
    · obtain ⟨⟨p, hp⟩⟩ := path_of_reflTransGen_offDiag (A := eulerTransition Q dt)
        (fun a b hab hpos ↦ by
          rw [eulerTransition_of_ne Q dt hab]; exact mul_pos hdt hpos) hij (hIrr.reachable i j)
      exact ⟨p, hp⟩
  have hpow_diag : ∀ (k : ℕ) (x : V), 0 < ((eulerTransition Q dt) ^ k) x x := by
    intro k; induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x; rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_pos'
        (fun y _ ↦ mul_nonneg (Matrix.pow_apply_nonneg hStoch.nonneg k x y) (hStoch.nonneg y x))
        ⟨x, Finset.mem_univ x, mul_pos (ih x) (hPdiag x)⟩
  have hPAp : (eulerTransition Q dt).IsAperiodic := fun x ↦ ⟨0, fun k _ ↦ hpow_diag k x⟩
  exact ⟨hStoch, hPIrr, hPAp,
    (Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic _).mpr ⟨hPIrr, hPAp⟩⟩

/-- **Perron–Frobenius lemma for ergodic transition matrices**: on a nonempty finite state space,
any irreducible and aperiodic row-stochastic matrix $P \in \mathbb{R}^{V \times V}$ has Perron–
Frobenius eigenvalue $1$ of algebraic multiplicity $1$, and every other complex eigenvalue
$\mu \in \sigma_{\mathbb{C}}(P)$ satisfies $\|\mu\| < 1$. -/
theorem perron_frobenius_transition [Nonempty V] {P : Matrix V V ℝ}
    (hStoch : ProbabilityTheory.IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hAp : P.IsAperiodic) :
    P.charpoly.rootMultiplicity 1 = 1 ∧
      ∀ μ ∈ spectrum ℂ (P.map Complex.ofReal), μ ≠ 1 → ‖μ‖ < 1 := by
  have hv : ∀ i : V, 0 < (1 : V → ℝ) i := fun _ ↦ one_pos
  have hPv : P *ᵥ (1 : V → ℝ) = (1 : ℝ) • (1 : V → ℝ) := by
    ext i; simp [Matrix.mulVec, dotProduct, hStoch.row_sum i]
  have hPrim : P.IsPrimitive :=
    (Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic P).mpr ⟨hIrr, hAp⟩
  refine ⟨hIrr.rootMultiplicity_charpoly_eq_one hv hPv, fun μ hμ hμ1 ↦ ?_⟩
  exact hPrim.norm_lt_of_mem_spectrum hv hPv hμ (by simpa using hμ1)

end EulerAndPerronFrobenius
end InertiaAndSpectrum

/-! ### 5. Non-degenerate benchmark witness on a two-state space -/

section BenchmarkWitness

/-- Non-uniform strictly positive target distribution $\pi = (\frac{1}{3}, \frac{2}{3})$ on
$\mathrm{Fin}\,2$. -/
@[nolint defsWithUnderscore]
noncomputable def benchmarkTargetFinTwo : Fin 2 → ℝ := ![1 / 3, 2 / 3]
/-- Definitional expansion of `benchmarkTargetFinTwo`. -/
lemma benchmarkTargetFinTwo_def : benchmarkTargetFinTwo = ![(1 / 3 : ℝ), 2 / 3] := by rfl
/-- `benchmarkTargetFinTwo` is a strictly positive probability distribution on $\mathrm{Fin}\,2$. -/
theorem isPosProbDist_benchmarkTargetFinTwo : IsPosProbDist benchmarkTargetFinTwo := by
  refine isPosProbDist_of_pos_of_sum_eq_one (fun i ↦ ?_) ?_
  · fin_cases i <;> norm_num [benchmarkTargetFinTwo_def]
  · norm_num [benchmarkTargetFinTwo_def, Fin.sum_univ_two]

/-- Joint non-vacuity witness: the Metropolis–Hastings rate matrix on $\mathrm{Fin}\,2$ for
`benchmarkTargetFinTwo` and symmetric swap proposal `ProbabilityTheory.swapMatrixFinTwo` is an
irreducible reversible Markov generator whose Euler discretization at $\Delta t = \frac{1}{2}$ is
primitive. -/
theorem mhRateMatrix_benchmarkTargetFinTwo_ergodic :
    (mhRateMatrix benchmarkTargetFinTwo ProbabilityTheory.swapMatrixFinTwo).IsIrreducibleGenerator ∧
      ProbabilityTheory.IsReversibleMeasure
        (mhRateMatrix benchmarkTargetFinTwo ProbabilityTheory.swapMatrixFinTwo)
        benchmarkTargetFinTwo ∧
      (eulerTransition
        (mhRateMatrix benchmarkTargetFinTwo ProbabilityTheory.swapMatrixFinTwo)
        (1 / 2)).IsPrimitive := by
  have hπ := isPosProbDist_benchmarkTargetFinTwo.pos
  have hq : ∀ i j : Fin 2, i ≠ j → 0 ≤ ProbabilityTheory.swapMatrixFinTwo i j := fun i j _ ↦
    ProbabilityTheory.isStochasticMatrix_swapMatrixFinTwo.nonneg i j
  have hIrr :
      (mhRateMatrix benchmarkTargetFinTwo
        ProbabilityTheory.swapMatrixFinTwo).IsIrreducibleGenerator := by
    refine isIrreducibleGenerator_mhRateMatrix hπ hq fun i j hij ↦
      Relation.TransGen.single ⟨hij, ?_, ?_⟩
    · simp [ProbabilityTheory.swapMatrixFinTwo_apply, hij]
    · simp [ProbabilityTheory.swapMatrixFinTwo_apply, hij.symm]
  have hRev : ProbabilityTheory.IsReversibleMeasure
      (mhRateMatrix benchmarkTargetFinTwo ProbabilityTheory.swapMatrixFinTwo)
      benchmarkTargetFinTwo :=
    isReversibleMeasure_mhRateMatrix hπ hq
  refine ⟨hIrr, hRev, (isPrimitive_eulerTransition hIrr (by norm_num) fun i ↦ ?_).2.2.2⟩
  fin_cases i <;>
    norm_num [mhRateMatrix_diag, mhAcceptMatrix_apply, benchmarkTargetFinTwo_def,
      ProbabilityTheory.swapMatrixFinTwo_apply, Fin.univ_succ]

end BenchmarkWitness
end Papers.arxiv_2505_12599
