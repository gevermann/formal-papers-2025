module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Sonnentag, Fabian Michel, Markus
   Siegle, "The Arnoldi Aggregation for Approximate Transient Distributions of Markov Chains",
   arXiv:2508.02078 (v1), https://arxiv.org/abs/2508.02078v1 (DOI: 10.1007/978-3-032-23901-3_7).
   Original paper copyright (c) 2025 Patrick Sonnentag, Fabian Michel, Markus Siegle, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Arnoldi
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.IncompleteOrthogonalization
public import PaperLib.Probability.Decision.MarkovDecisionProcess.AverageCost
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import TauCeti.Analysis.Convex.StdSimplex

/-!
# Core Definitions for Arnoldi Aggregations of Markov Chains (`arXiv:2508.02078v1`)

Core definitions, structures, and unfolding identities for Sonnentag, Michel, and Siegle,
*The Arnoldi Aggregation for Approximate Transient Distributions of Markov Chains*
(`arXiv:2508.02078v1`).
-/

@[expose] public section
noncomputable section
open scoped BigOperators Matrix
open ProbabilityTheory

namespace Papers.arxiv_2508_02078

/-! ### 1. Basis Vectors and DTMC Transient Distributions -/

/-- The $j$-th (final, $1$-based) standard basis vector $e_j \in \mathbb{R}^j$. -/
def lastBasisVec (j : ℕ) : Fin j → ℝ := fun i ↦ if (i : ℕ) + 1 = j then 1 else 0
theorem lastBasisVec_def (j : ℕ) :
    lastBasisVec j = fun (i : Fin j) ↦ if (i : ℕ) + 1 = j then 1 else 0 := rfl
@[simp, grind =] theorem lastBasisVec_apply (j : ℕ) (i : Fin j) :
    lastBasisVec j i = if (i : ℕ) + 1 = j then 1 else 0 := rfl

/-- The scaled initial coordinate vector $(c, 0, \dots, 0)^\top \in \mathbb{R}^j$. -/
def initCoordVec (j : ℕ) (c : ℝ) : Fin j → ℝ := fun i ↦ if (i : ℕ) = 0 then c else 0
theorem initCoordVec_def (j : ℕ) (c : ℝ) :
    initCoordVec j c = fun (i : Fin j) ↦ if (i : ℕ) = 0 then c else 0 := rfl
@[simp, grind =] theorem initCoordVec_apply (j : ℕ) (c : ℝ) (i : Fin j) :
    initCoordVec j c i = if (i : ℕ) = 0 then c else 0 := rfl

/-- The $k$-step transient distribution $p_k^\top = p_0^\top P^k$ on `Fin n`. -/
def transientDist {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (p₀ : Fin n → ℝ) (k : ℕ) :
    Fin n → ℝ := p₀ ᵥ* (P ^ k)
theorem transientDist_def {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (p₀ : Fin n → ℝ) (k : ℕ) :
    transientDist P p₀ k = p₀ ᵥ* (P ^ k) := rfl

/-! ### 2. General State-Space Aggregations -/

/-- A state-space aggregation $(\Pi, A, \pi_0)$ of dimension `m` for an `n`-state DTMC. -/
@[ext]
structure MarkovAggregation (n m : ℕ) where
  /-- The aggregated step matrix $\Pi \in \mathbb{R}^{m \times m}$. -/
  stepMatrix : Matrix (Fin m) (Fin m) ℝ
  /-- The disaggregation matrix $A \in \mathbb{R}^{m \times n}$. -/
  disaggMatrix : Matrix (Fin m) (Fin n) ℝ
  /-- The initial aggregated vector $\pi_0 \in \mathbb{R}^m$. -/
  initVec : Fin m → ℝ

namespace MarkovAggregation
variable {n m : ℕ}

/-- The $k$-step transient aggregated vector $\pi_k^\top = \pi_0^\top \Pi^k \in \mathbb{R}^m$. -/
def aggTransientVec (aggr : MarkovAggregation n m) (k : ℕ) : Fin m → ℝ :=
  aggr.initVec ᵥ* (aggr.stepMatrix ^ k)
theorem aggTransientVec_def (aggr : MarkovAggregation n m) (k : ℕ) :
    aggr.aggTransientVec k = aggr.initVec ᵥ* (aggr.stepMatrix ^ k) := rfl

/-- The $k$-step approximated transient distribution $\tilde{p}_k^\top = \pi_k^\top A$. -/
def approxTransientDist (aggr : MarkovAggregation n m) (k : ℕ) : Fin n → ℝ :=
  aggr.aggTransientVec k ᵥ* aggr.disaggMatrix
theorem approxTransientDist_def (aggr : MarkovAggregation n m) (k : ℕ) :
    aggr.approxTransientDist k = aggr.aggTransientVec k ᵥ* aggr.disaggMatrix := rfl

/-- Dynamic-exactness of $(\Pi, A, \pi_0)$ for $P$: $\Pi A = A P$. -/
def IsDynamicExact (aggr : MarkovAggregation n m) (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  aggr.stepMatrix * aggr.disaggMatrix = aggr.disaggMatrix * P
theorem isDynamicExact_def (aggr : MarkovAggregation n m) (P : Matrix (Fin n) (Fin n) ℝ) :
    aggr.IsDynamicExact P = (aggr.stepMatrix * aggr.disaggMatrix = aggr.disaggMatrix * P) := rfl
@[simp, grind =] theorem isDynamicExact_iff {aggr : MarkovAggregation n m}
    {P : Matrix (Fin n) (Fin n) ℝ} :
    aggr.IsDynamicExact P ↔ aggr.stepMatrix * aggr.disaggMatrix = aggr.disaggMatrix * P := Iff.rfl

/-- Exactness of $(\Pi, A, \pi_0)$ for $(P, p_0)$: $\Pi A = A P$ and $p_0 = \tilde{p}_0$. -/
def IsExact (aggr : MarkovAggregation n m) (P : Matrix (Fin n) (Fin n) ℝ)
    (p₀ : Fin n → ℝ) : Prop :=
  aggr.IsDynamicExact P ∧ p₀ = aggr.approxTransientDist 0
theorem isExact_def (aggr : MarkovAggregation n m) (P : Matrix (Fin n) (Fin n) ℝ)
    (p₀ : Fin n → ℝ) :
    aggr.IsExact P p₀ = (aggr.IsDynamicExact P ∧ p₀ = aggr.approxTransientDist 0) := rfl
@[grind =] theorem isExact_iff {aggr : MarkovAggregation n m} {P : Matrix (Fin n) (Fin n) ℝ}
    {p₀ : Fin n → ℝ} :
    aggr.IsExact P p₀ ↔ aggr.IsDynamicExact P ∧ p₀ = aggr.approxTransientDist 0 := Iff.rfl

/-- The $k$-th transient error vector $\mathrm{err}_k = \tilde{p}_k - p_k \in \mathbb{R}^n$. -/
def transientErrorVec (aggr : MarkovAggregation n m) (P : Matrix (Fin n) (Fin n) ℝ)
    (p₀ : Fin n → ℝ) (k : ℕ) : Fin n → ℝ :=
  aggr.approxTransientDist k - transientDist P p₀ k
theorem transientErrorVec_def (aggr : MarkovAggregation n m) (P : Matrix (Fin n) (Fin n) ℝ)
    (p₀ : Fin n → ℝ) (k : ℕ) :
    aggr.transientErrorVec P p₀ k = aggr.approxTransientDist k - transientDist P p₀ k := rfl
@[simp, grind =] theorem transientErrorVec_apply (aggr : MarkovAggregation n m)
    (P : Matrix (Fin n) (Fin n) ℝ) (p₀ : Fin n → ℝ) (k : ℕ) (i : Fin n) :
    aggr.transientErrorVec P p₀ k i = aggr.approxTransientDist k i - transientDist P p₀ k i := rfl

/-- The $k$-step transient error $\|\mathrm{err}_k\|_1 = \|\tilde{p}_k - p_k\|_1$. -/
def transientError (aggr : MarkovAggregation n m) (P : Matrix (Fin n) (Fin n) ℝ)
    (p₀ : Fin n → ℝ) (k : ℕ) : ℝ :=
  ‖WithLp.toLp 1 (aggr.transientErrorVec P p₀ k)‖
theorem transientError_def (aggr : MarkovAggregation n m) (P : Matrix (Fin n) (Fin n) ℝ)
    (p₀ : Fin n → ℝ) (k : ℕ) :
    aggr.transientError P p₀ k = ‖WithLp.toLp 1 (aggr.transientErrorVec P p₀ k)‖ := rfl

/-- $s$-initial exactness ($(j - 1)$-exactness when $s = j - 1$). -/
def IsInitiallyExact (aggr : MarkovAggregation n m) (P : Matrix (Fin n) (Fin n) ℝ)
    (p₀ : Fin n → ℝ) (s : ℕ) : Prop :=
  ∀ k ≤ s, aggr.transientError P p₀ k = 0
theorem isInitiallyExact_def (aggr : MarkovAggregation n m) (P : Matrix (Fin n) (Fin n) ℝ)
    (p₀ : Fin n → ℝ) (s : ℕ) :
    aggr.IsInitiallyExact P p₀ s = (∀ k ≤ s, aggr.transientError P p₀ k = 0) := rfl
@[grind =] theorem isInitiallyExact_iff {aggr : MarkovAggregation n m}
    {P : Matrix (Fin n) (Fin n) ℝ} {p₀ : Fin n → ℝ} {s : ℕ} :
    aggr.IsInitiallyExact P p₀ s ↔ ∀ k ≤ s, aggr.transientError P p₀ k = 0 := Iff.rfl

/-- The row space $\mathrm{rowsp}(A) \subseteq \mathbb{R}^n$ of the disaggregation matrix $A$. -/
def disaggRowSpan (aggr : MarkovAggregation n m) : Submodule ℝ (Fin n → ℝ) :=
  Submodule.span ℝ (Set.range aggr.disaggMatrix)
theorem disaggRowSpan_def (aggr : MarkovAggregation n m) :
    aggr.disaggRowSpan = Submodule.span ℝ (Set.range aggr.disaggMatrix) := rfl

end MarkovAggregation

/-! ### 3. Row Krylov Subspaces, Row Arnoldi Iteration, and Arnoldi Aggregations -/

/-- The order-$j$ row Krylov subspace
$\mathcal{K}^j(v, M) = \mathrm{span}_{\mathbb{R}} \{v^\top M^r \mid r < j\}$. -/
def rowKrylovSubspace {n : ℕ} (v : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (j : ℕ) :
    Submodule ℝ (Fin n → ℝ) :=
  Submodule.span ℝ ((fun r : ℕ ↦ v ᵥ* (M ^ r)) '' Set.Iio j)
theorem rowKrylovSubspace_def {n : ℕ} (v : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (j : ℕ) :
    rowKrylovSubspace v M j = Submodule.span ℝ ((fun r : ℕ ↦ v ᵥ* (M ^ r)) '' Set.Iio j) := rfl

/-- Right-multiplication invariance $w^\top M \in W$ for all $w \in W$. -/
def IsRowInvariant {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (W : Submodule ℝ (Fin n → ℝ)) : Prop :=
  ∀ w ∈ W, w ᵥ* M ∈ W
theorem isRowInvariant_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (W : Submodule ℝ (Fin n → ℝ)) :
    IsRowInvariant M W = (∀ w ∈ W, w ᵥ* M ∈ W) := rfl
@[simp, grind =] theorem isRowInvariant_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    {W : Submodule ℝ (Fin n → ℝ)} : IsRowInvariant M W ↔ ∀ w ∈ W, w ᵥ* M ∈ W := Iff.rfl

/-- The $r$-th ($0$-indexed) row-action Arnoldi vector $q_{r+1} \in \mathbb{R}^n$. -/
def rowArnoldiVec {n : ℕ} (v : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) :
    Fin n → ℝ := (Matrix.arnoldiVec Mᵀ (WithLp.toLp 2 v) r).ofLp
theorem rowArnoldiVec_def {n : ℕ} (v : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) :
    rowArnoldiVec v M r = (Matrix.arnoldiVec Mᵀ (WithLp.toLp 2 v) r).ofLp := rfl

/-- Modified Gram–Schmidt projection coefficients $(h_{r+1, 1}, \dots, h_{r+1, r+1})$. -/
def rowArnoldiCoeff {n : ℕ} (v : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) :
    Fin (r + 1) → ℝ := Matrix.arnoldiColCoeff Mᵀ (WithLp.toLp 2 v) r
theorem rowArnoldiCoeff_def {n : ℕ} (v : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) :
    rowArnoldiCoeff v M r = Matrix.arnoldiColCoeff Mᵀ (WithLp.toLp 2 v) r := rfl

/-- Post-sweep unnormalized residual vector $r_{r+2} \in \mathbb{R}^n$ at outer step $r + 1$. -/
def rowArnoldiRes {n : ℕ} (v : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) :
    Fin n → ℝ := (Matrix.arnoldiRes Mᵀ (WithLp.toLp 2 v) r).ofLp
theorem rowArnoldiRes_def {n : ℕ} (v : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) :
    rowArnoldiRes v M r = (Matrix.arnoldiRes Mᵀ (WithLp.toLp 2 v) r).ofLp := rfl

/-- Superdiagonal Euclidean norm $h_{r+1, r+2} = \|r_{r+2}\|_2 \in \mathbb{R}$. -/
def rowArnoldiSubdiag {n : ℕ} (v : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) : ℝ :=
  Matrix.arnoldiSubdiag Mᵀ (WithLp.toLp 2 v) r
theorem rowArnoldiSubdiag_def {n : ℕ} (v : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) :
    rowArnoldiSubdiag v M r = Matrix.arnoldiSubdiag Mᵀ (WithLp.toLp 2 v) r := rfl

/-- Row basis matrix $Q_j \in \mathbb{R}^{j \times n}$ whose $r$-th row is `rowArnoldiVec v M r`. -/
def rowArnoldiQ {n : ℕ} (v : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (j : ℕ) :
    Matrix (Fin j) (Fin n) ℝ := (Matrix.arnoldiQ Mᵀ (WithLp.toLp 2 v) j)ᵀ
theorem rowArnoldiQ_def {n : ℕ} (v : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (j : ℕ) :
    rowArnoldiQ v M j = (Matrix.arnoldiQ Mᵀ (WithLp.toLp 2 v) j)ᵀ := rfl

/-- Lower-Hessenberg compression matrix $H_j \in \mathbb{R}^{j \times j}$ of row Arnoldi. -/
def rowArnoldiH {n : ℕ} (v : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (j : ℕ) :
    Matrix (Fin j) (Fin j) ℝ := (Matrix.arnoldiH Mᵀ (WithLp.toLp 2 v) j)ᵀ
theorem rowArnoldiH_def {n : ℕ} (v : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (j : ℕ) :
    rowArnoldiH v M j = (Matrix.arnoldiH Mᵀ (WithLp.toLp 2 v) j)ᵀ := rfl

/-- Inner-loop Modified Gram–Schmidt residuals $r_1, \dots, r_{r+2} \in \mathbb{R}^n$. -/
def rowArnoldiInnerRes {n : ℕ} (v : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) :
    Fin (r + 2) → (Fin n → ℝ) :=
  Fin.induction (rowArnoldiVec v M r ᵥ* M)
    fun i res ↦ res - (res ⬝ᵥ rowArnoldiVec v M i) • rowArnoldiVec v M i
theorem rowArnoldiInnerRes_def {n : ℕ} (v : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) :
    rowArnoldiInnerRes v M r = Fin.induction (rowArnoldiVec v M r ᵥ* M)
      fun i res ↦ res - (res ⬝ᵥ rowArnoldiVec v M i) • rowArnoldiVec v M i := rfl
@[simp, grind =] theorem rowArnoldiInnerRes_zero {n : ℕ} (v : Fin n → ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) :
    rowArnoldiInnerRes v M r 0 = rowArnoldiVec v M r ᵥ* M := Fin.induction_zero _ _
@[simp, grind =] theorem rowArnoldiInnerRes_succ {n : ℕ} (v : Fin n → ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) (i : Fin (r + 1)) :
    rowArnoldiInnerRes v M r i.succ = rowArnoldiInnerRes v M r i.castSucc -
      (rowArnoldiInnerRes v M r i.castSucc ⬝ᵥ rowArnoldiVec v M i) • rowArnoldiVec v M i :=
  Fin.induction_succ _ _ i

/-- The Arnoldi aggregation of size $j$ for $(P, p_0)$: $\Pi = H_j$, $A = Q_j$, and
$\pi_0 = (\|p_0\|_2, 0, \dots, 0)^\top \in \mathbb{R}^j$. -/
def arnoldiAggregation {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (p₀ : Fin n → ℝ) (j : ℕ) :
    MarkovAggregation n j :=
  ⟨rowArnoldiH p₀ P j, rowArnoldiQ p₀ P j, initCoordVec j ‖WithLp.toLp 2 p₀‖⟩
theorem arnoldiAggregation_def {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (p₀ : Fin n → ℝ)
    (j : ℕ) :
    arnoldiAggregation P p₀ j =
      ⟨rowArnoldiH p₀ P j, rowArnoldiQ p₀ P j, initCoordVec j ‖WithLp.toLp 2 p₀‖⟩ := rfl
@[simp, grind =] theorem arnoldiAggregation_stepMatrix {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (p₀ : Fin n → ℝ) (j : ℕ) :
    (arnoldiAggregation P p₀ j).stepMatrix = rowArnoldiH p₀ P j := rfl
@[simp, grind =] theorem arnoldiAggregation_disaggMatrix {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (p₀ : Fin n → ℝ) (j : ℕ) :
    (arnoldiAggregation P p₀ j).disaggMatrix = rowArnoldiQ p₀ P j := rfl
@[simp, grind =] theorem arnoldiAggregation_initVec {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (p₀ : Fin n → ℝ) (j : ℕ) :
    (arnoldiAggregation P p₀ j).initVec = initCoordVec j ‖WithLp.toLp 2 p₀‖ := rfl

/-- The Arnoldi convergence stopping functional
$\langle |\pi|, |H_j Q_j - Q_j P| \mathbf{1}_n \rangle$ evaluated at $\pi \in \mathbb{R}^j$. -/
def arnoldiStopFunctional {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (p₀ : Fin n → ℝ) (j : ℕ) (π : Fin j → ℝ) : ℝ :=
  |π| ⬝ᵥ ((rowArnoldiH p₀ P j * rowArnoldiQ p₀ P j - rowArnoldiQ p₀ P j * P).map abs *ᵥ 1)
theorem arnoldiStopFunctional_def {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (p₀ : Fin n → ℝ) (j : ℕ) (π : Fin j → ℝ) :
    arnoldiStopFunctional P p₀ j π =
      |π| ⬝ᵥ ((rowArnoldiH p₀ P j * rowArnoldiQ p₀ P j - rowArnoldiQ p₀ P j * P).map abs *ᵥ 1) :=
  rfl

end Papers.arxiv_2508_02078
end
end
