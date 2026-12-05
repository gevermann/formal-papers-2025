module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Loaie Solyman, Aamir Ahmad, Ayman
   El-Badawy, "A Lyapunov-based MPC for Distributed Multi Agent Systems with Time Delays and
   Packet Dropouts using Hidden Markov Models", arXiv:2512.03708 (arXiv:2512.03708v1),
   https://arxiv.org/abs/2512.03708. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.ConsensusProjection
public import Papers.arxiv_2512_03708.ConsensusGraph

/-!
# Augmented Multi-Agent Dynamics, Neighbor Extraction, and Compact Consensus Error Operators

This module formalizes (inside `namespace Papers.«arxiv-2512.03708»`) the augmented multi-agent
state-space representation, neighbor-extraction compact matrices, compact consensus error
operators, disagreement-subspace invertibility, and block-diagonal quadratic MPC costs from Section
III.B and Section V.B of `arXiv:2512.03708` (`arXiv:2512.03708v1`):

1. **Global augmented multi-agent dynamics**: stacked vector representation `stackStates` and
   linear equivalence `stackStatesLinearEquiv` on `V × n → ℝ`, block-diagonal global matrices
   `globalStateMatrix` ($A_m$) and `globalInputMatrix` ($B_m$), and exact one-step and multi-step
   trajectory equivalence with decoupled agent dynamics.
2. **Neighbor-extraction selector and compact matrices $A_c, B_c$**: local stacked state view
   `agentLocalStack` ($X_i$), Hadamard–Kronecker neighbor selector `neighborSelectorMatrix` (via
   Mathlib's `Matrix.hadamard` `⊙`), compact matrices `compactStateMatrix` ($A_c$) and
   `compactInputMatrix` ($B_c$), exact verification of all three rows of Table I on
   `tableOneGraph`, and comparison between centralized (`exampleOneStarGraph`) and genuinely
   distributed (`exampleTwoDistributedGraph`) topologies.
3. **Analysis of the literal compact error expression**: formalization of the literal expression
   `literalCompactErrorMatrix` ($A_e = (-(A_p 1_{1\times N})^{\circ(-1)} A_q) \otimes I_n$), its
   rank-one outer-product factorization `literalScalarErrorMatrix_eq_vecMulVec`, universal
   singularity `det_literalScalarErrorMatrix_eq_zero` and `not_isUnit_literalCompactErrorMatrix`,
   and concrete mismatch with `localConsensusError` on `tableOneGraph`.
4. **Normalized Laplacian repair, disagreement-subspace invertibility, and compact MPC cost**:
   repaired normalized Laplacian operator `normalizedLaplacianMatrix` and
   `compactConsensusErrorMatrix` recovering `localConsensusError` exactly via a `Matrix.hadamard`
   off-diagonal adjacency term (while remaining singular on the full consensus-plus-disagreement
   space via `not_isUnit_compactConsensusErrorMatrix`), similarity error dynamics for invertible
   transformations, invertibility of the reduced operator `Rᵀ * normalizedLaplacianMatrix G * R`
   on the $(|V| - 1)$-dimensional disagreement subspace of any connected graph
   (`isUnit_reducedNormalizedLaplacian`, `isUnit_reducedCompactErrorMatrix`), and compact horizon
   cost `compactHorizonCost` (dominating `agentHorizonCost` via
   `agentHorizonCost_le_compactHorizonCost`) with linear state feedback `compactFeedbackLaw`.

## Main declarations

* `stackStates`, `stackStatesLinearEquiv`, `globalStateMatrix`, `globalInputMatrix`,
  `controlTrajectory_globalStateMatrix_eq_stackStates`.
* `agentLocalStack`, `neighborRowBroadcast`, `neighborSelectorMatrix`, `compactStateMatrix`,
  `compactInputMatrix`, `compactStateMatrix_eq_blockDiagonal`,
  `compactInputMatrix_eq_blockDiagonal`,
  `compactStateMatrix_eq_globalStateMatrix_iff_closedNeighborhood_eq_univ`.
* `literalCardBroadcast`, `literalDiagShift`, `literalScalarErrorMatrix`,
  `literalCompactErrorMatrix`, `literalScalarErrorMatrix_eq_vecMulVec`,
  `det_literalScalarErrorMatrix_eq_zero`, `det_literalCompactErrorMatrix_eq_zero`,
  `not_isUnit_literalCompactErrorMatrix`,
  `exists_literalCompactErrorMatrix_mulVec_ne_localConsensusError_tableOneGraph`.
* `normalizedLaplacianMatrix`, `compactConsensusErrorMatrix`,
  `normalizedLaplacianMatrix_eq_neg_hadamard`,
  `diagonal_card_mul_normalizedLaplacianMatrix`,
  `compactConsensusErrorMatrix_mulVec_agentLocalStack_self`,
  `compactConsensusErrorMatrix_mulVec_eq_zero_iff`, `not_isUnit_compactConsensusErrorMatrix`.
* `inv_mulVec_error_of_isUnit`, `similarity_error_step_of_isUnit`,
  `isUnit_reducedNormalizedLaplacian`, `isUnit_reducedCompactErrorMatrix`,
  `reducedCompactError_eq_mulVec_compactConsensusErrorMatrix`,
  `disagreementCoords_eq_inv_mulVec_reducedCompactError`,
  `reducedCompactError_eq_zero_iff_compactConsensusErrorMatrix_mulVec_eq_zero`.
* `compactWeightMatrix`, `posDef_compactWeightMatrix`, `compactHorizonCost`,
  `compactHorizonCost_eq_sum_agents`, `agentHorizonCost_le_compactHorizonCost`,
  `compactFeedbackLaw`.

## Source correspondence

Corresponds to `arXiv:2512.03708` (`arXiv:2512.03708v1`, `bare_jrnl_new_sample4.tex`):
* `\eqref{eq8}`–`\eqref{eq10}` and `\label{tab1}`: `stackStates`, `globalStateMatrix`,
  `globalInputMatrix`, `agentLocalStack`, `neighborSelectorMatrix`, `compactStateMatrix`,
  `compactInputMatrix`, `compactStateMatrix_tableOneGraph_zero`,
  `compactStateMatrix_tableOneGraph_one`, `compactStateMatrix_tableOneGraph_two`.
* `\label{q1}` and `\label{q2}` (Section V.B): `compactStateMatrix_exampleOneStarGraph_zero`,
  `compactStateMatrix_exampleTwoDistributedGraph_ne_globalStateMatrix`.
* `\eqref{eq12}`–`\eqref{eq16}`: `literalCompactErrorMatrix`,
  `det_literalCompactErrorMatrix_eq_zero`, `normalizedLaplacianMatrix`,
  `compactConsensusErrorMatrix`, `not_isUnit_compactConsensusErrorMatrix`,
  `similarity_error_step_of_isUnit`, `isUnit_reducedCompactErrorMatrix`.
* `\eqref{eq20}`–`\eqref{eq21}`: `compactWeightMatrix`, `compactHorizonCost`,
  `agentHorizonCost_le_compactHorizonCost`, `compactFeedbackLaw`.
-/

@[expose] public section

namespace Papers.arxiv_2512_03708

open scoped Kronecker Matrix

/-! ### 1. Global Augmented Multi-Agent Dynamics -/

section GlobalDynamics

variable {V n m : Type*}

/-- Stacks an indexed family of agent vectors $x : V \to \mathbb{R}^n$ into a single augmented
vector $X \in \mathbb{R}^{V \times n}$. -/
def stackStates (x : V → n → ℝ) : V × n → ℝ := fun p ↦ x p.1 p.2

theorem stackStates_def (x : V → n → ℝ) : stackStates x = fun p ↦ x p.1 p.2 := rfl

@[simp, grind =] theorem stackStates_apply (x : V → n → ℝ) (i : V) (c : n) :
    stackStates x (i, c) = x i c := rfl

/-- Canonical $\mathbb{R}$-linear equivalence unstacking an augmented vector in
$\mathbb{R}^{V \times n}$ into an indexed family of agent vectors $V \to \mathbb{R}^n$, with
inverse `stackStates`. -/
def stackStatesLinearEquiv (V n : Type*) : (V × n → ℝ) ≃ₗ[ℝ] (V → n → ℝ) where
  toFun X i c := X (i, c)
  invFun := stackStates
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem stackStatesLinearEquiv_apply (X : V × n → ℝ) (i : V) (c : n) :
    stackStatesLinearEquiv V n X i c = X (i, c) := rfl

@[simp, grind =] theorem stackStatesLinearEquiv_symm_apply (x : V → n → ℝ) :
    (stackStatesLinearEquiv V n).symm x = stackStates x := rfl

@[simp] theorem stackStatesLinearEquiv_stackStates (x : V → n → ℝ) :
    stackStatesLinearEquiv V n (stackStates x) = x := rfl

@[simp] theorem stackStates_stackStatesLinearEquiv (X : V × n → ℝ) :
    stackStates (stackStatesLinearEquiv V n X) = X := rfl

/-- Global block-diagonal state transition matrix $A_m = \mathrm{diag}\{A_i\}_{i \in V}$ on
$\mathbb{R}^{V \times n}$. -/
def globalStateMatrix [DecidableEq V] (A : V → Matrix n n ℝ) : Matrix (V × n) (V × n) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then A p.1 p.2 q.2 else 0

theorem globalStateMatrix_def [DecidableEq V] (A : V → Matrix n n ℝ) :
    globalStateMatrix A = Matrix.of fun p q ↦ if p.1 = q.1 then A p.1 p.2 q.2 else 0 := rfl

@[simp, grind =] theorem globalStateMatrix_apply [DecidableEq V] (A : V → Matrix n n ℝ)
    (i j : V) (c₁ c₂ : n) :
    globalStateMatrix A (i, c₁) (j, c₂) = if i = j then A i c₁ c₂ else 0 := rfl

/-- Global block-diagonal input matrix $B_m = \mathrm{diag}\{B_i\}_{i \in V}$ mapping
$\mathbb{R}^{V \times m}$ to $\mathbb{R}^{V \times n}$. -/
def globalInputMatrix [DecidableEq V] (B : V → Matrix n m ℝ) : Matrix (V × n) (V × m) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then B p.1 p.2 q.2 else 0

theorem globalInputMatrix_def [DecidableEq V] (B : V → Matrix n m ℝ) :
    globalInputMatrix B = Matrix.of fun p q ↦ if p.1 = q.1 then B p.1 p.2 q.2 else 0 := rfl

@[simp, grind =] theorem globalInputMatrix_apply [DecidableEq V] (B : V → Matrix n m ℝ)
    (i j : V) (c : n) (d : m) :
    globalInputMatrix B (i, c) (j, d) = if i = j then B i c d else 0 := rfl

section MulVec

variable [Fintype V] [DecidableEq V]

@[simp, grind =] theorem globalStateMatrix_mulVec_apply [Fintype n] (A : V → Matrix n n ℝ)
    (X : V × n → ℝ) (i : V) (c : n) :
    (globalStateMatrix A *ᵥ X) (i, c) = (A i *ᵥ fun c₂ ↦ X (i, c₂)) c := by
  simp only [Matrix.mulVec, dotProduct, globalStateMatrix_apply, ← Finset.univ_product_univ,
    Finset.sum_product, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

@[simp, grind =] theorem globalInputMatrix_mulVec_apply [Fintype m] (B : V → Matrix n m ℝ)
    (U : V × m → ℝ) (i : V) (c : n) :
    (globalInputMatrix B *ᵥ U) (i, c) = (B i *ᵥ fun d ↦ U (i, d)) c := by
  simp only [Matrix.mulVec, dotProduct, globalInputMatrix_apply, ← Finset.univ_product_univ,
    Finset.sum_product, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

variable [Fintype n] [Fintype m]

/-- One-step equivalence between the global augmented system $A_m X + B_m U$ and individual
heterogeneous agent dynamics $A_i x_i + B_i u_i$. -/
theorem globalStateMatrix_add_globalInputMatrix_mulVec_stackStates
    (A : V → Matrix n n ℝ) (B : V → Matrix n m ℝ) (x : V → n → ℝ) (u : V → m → ℝ)
    (i : V) (c : n) :
    (globalStateMatrix A *ᵥ stackStates x + globalInputMatrix B *ᵥ stackStates u) (i, c) =
      agentStep (A i) (B i) (x i) (u i) c := by
  simp only [Pi.add_apply, globalStateMatrix_mulVec_apply, globalInputMatrix_mulVec_apply,
    stackStates_apply, agentStep_apply]

/-- Multi-step trajectory equivalence: evolving the stacked state under $(A_m, B_m)$ agrees at
every time step $k$ with stacking the individual agent trajectories under $(A_i, B_i)$. -/
theorem controlTrajectory_globalStateMatrix_eq_stackStates
    (A : V → Matrix n n ℝ) (B : V → Matrix n m ℝ) (x₀ : V → n → ℝ) (u : ℕ → V → m → ℝ) (k : ℕ) :
    Matrix.controlTrajectory (globalStateMatrix A) (globalInputMatrix B) (stackStates x₀)
        (fun t ↦ stackStates (u t)) k =
      stackStates fun i ↦ Matrix.controlTrajectory (A i) (B i) (x₀ i) (fun t ↦ u t i) k := by
  induction k with
  | zero => simp only [Matrix.controlTrajectory_zero]
  | succ k ih =>
    ext ⟨i, c⟩
    rw [Matrix.controlTrajectory_succ, ih,
      globalStateMatrix_add_globalInputMatrix_mulVec_stackStates, stackStates_apply,
      controlTrajectory_succ_eq_agentStep]

end MulVec

end GlobalDynamics

/-! ### 2. Local Neighbor-Extraction Selector and Compact Matrices $A_c, B_c$ -/

section NeighborExtraction

variable {V n m : Type*}

/-- Agent $i$'s stacked state vector $X_i \in \mathbb{R}^{V \times n}$ combining its true local
state $x_i$ in block $i$ with its predicted states $\hat{x}_{ij}$ in blocks $j \neq i$. -/
def agentLocalStack [DecidableEq V] (x : V → n → ℝ) (xHat : V → V → n → ℝ) (i : V) : V × n → ℝ :=
  fun p ↦ if p.1 = i then x i p.2 else xHat i p.1 p.2

theorem agentLocalStack_def [DecidableEq V] (x : V → n → ℝ) (xHat : V → V → n → ℝ) (i : V) :
    agentLocalStack x xHat i = fun p ↦ if p.1 = i then x i p.2 else xHat i p.1 p.2 := rfl

@[simp, grind =] theorem agentLocalStack_apply [DecidableEq V] (x : V → n → ℝ)
    (xHat : V → V → n → ℝ) (i j : V) (c : n) :
    agentLocalStack x xHat i (j, c) = if j = i then x i c else xHat i j c := rfl

/-- The difference between the true global state stack $X$ and agent $i$'s local stack $X_i$
vanishes at block $i$ and equals `networkPredictionError (x j) (xHat i j)` at every $j \neq i$. -/
theorem stackStates_sub_agentLocalStack [DecidableEq V] (x : V → n → ℝ)
    (xHat : V → V → n → ℝ) (i : V) :
    stackStates x - agentLocalStack x xHat i =
      fun p ↦ if p.1 = i then 0 else networkPredictionError (x p.1) (xHat i p.1) p.2 := by
  ext ⟨j, c⟩
  by_cases hj : j = i <;> simp [hj, networkPredictionError_apply]

/-- Column-broadcast matrix $1_N^\top \otimes (\mathcal{A} + I_N)_{i*}^\top$ whose $(r, s)$ entry
equals $(\mathcal{A} + I)_i{}_r$. -/
def neighborRowBroadcast (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj] (i : V) :
    Matrix V V ℝ :=
  Matrix.of fun r _s ↦ (G.adjMatrix ℝ + 1) i r

theorem neighborRowBroadcast_def (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj] (i : V) :
    neighborRowBroadcast G i = Matrix.of fun r _s ↦ (G.adjMatrix ℝ + 1) i r := rfl

@[simp, grind =] theorem neighborRowBroadcast_apply (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] (i r s : V) :
    neighborRowBroadcast G i r s = (G.adjMatrix ℝ + 1) i r := rfl

/-- Explicit Kronecker realization of `neighborRowBroadcast G i` as the reindexed Kronecker product
$1_{1 \times V} \otimes (\mathcal{A} + I_V)_{i*}^\top$. -/
theorem neighborRowBroadcast_eq_reindex_kronecker (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] (i : V) :
    neighborRowBroadcast G i =
      Matrix.reindex (Equiv.punitProd V) (Equiv.prodPUnit V)
        ((Matrix.of fun (_ : Unit) (_ : V) ↦ (1 : ℝ)) ⊗ₖ
          (Matrix.of fun (r : V) (_ : Unit) ↦ (G.adjMatrix ℝ + 1) i r)) := by
  ext r s; simp [neighborRowBroadcast]

/-- Hadamard neighbor-extraction selector
$I_V \odot (1_V^\top \otimes (\mathcal{A} + I_V)_{i*}^\top)$ retaining diagonal entries in agent
$i$'s closed neighborhood $\mathcal{N}_i$. -/
def neighborSelectorMatrix (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj] (i : V) :
    Matrix V V ℝ :=
  (1 : Matrix V V ℝ) ⊙ neighborRowBroadcast G i

theorem neighborSelectorMatrix_def (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (i : V) :
    neighborSelectorMatrix G i = (1 : Matrix V V ℝ) ⊙ neighborRowBroadcast G i := rfl

@[simp, grind =] theorem neighborSelectorMatrix_apply (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] (i r s : V) :
    neighborSelectorMatrix G i r s = (1 : Matrix V V ℝ) r s * (G.adjMatrix ℝ + 1) i r := rfl

/-- `neighborSelectorMatrix G i` equals the diagonal indicator matrix of
`closedNeighborhood G i`. -/
theorem neighborSelectorMatrix_eq_diagonal (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (i : V) :
    neighborSelectorMatrix G i =
      Matrix.diagonal fun j : V ↦ if j ∈ closedNeighborhood G i then (1 : ℝ) else 0 := by
  ext r s
  by_cases hrs : r = s
  · subst hrs
    by_cases hri : r = i
    · subst hri; simp [SimpleGraph.adjMatrix_apply]
    · simp [SimpleGraph.adjMatrix_apply, hri, Ne.symm hri]
  · simp [Matrix.one_apply, hrs]

section CompactMatrices

variable (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
  [Fintype n] [DecidableEq n]

/-- Compact local state matrix
$A_c = (\mathrm{neighborSelectorMatrix}(G, i) \otimes I_n) A_m$ retaining state dynamics blocks
$A_j$ for $j \in \mathcal{N}_i$ and zeroing blocks $j \notin \mathcal{N}_i$. -/
def compactStateMatrix (A : V → Matrix n n ℝ) (i : V) : Matrix (V × n) (V × n) ℝ :=
  (neighborSelectorMatrix G i ⊗ₖ (1 : Matrix n n ℝ)) * globalStateMatrix A

theorem compactStateMatrix_def (A : V → Matrix n n ℝ) (i : V) :
    compactStateMatrix G A i =
      (neighborSelectorMatrix G i ⊗ₖ (1 : Matrix n n ℝ)) * globalStateMatrix A := rfl

/-- Compact local input matrix
$B_c = (\mathrm{neighborSelectorMatrix}(G, i) \otimes I_n) B_m$ retaining input blocks $B_j$ for
$j \in \mathcal{N}_i$ and zeroing blocks $j \notin \mathcal{N}_i$. -/
def compactInputMatrix (B : V → Matrix n m ℝ) (i : V) : Matrix (V × n) (V × m) ℝ :=
  (neighborSelectorMatrix G i ⊗ₖ (1 : Matrix n n ℝ)) * globalInputMatrix B

theorem compactInputMatrix_def (B : V → Matrix n m ℝ) (i : V) :
    compactInputMatrix G B i =
      (neighborSelectorMatrix G i ⊗ₖ (1 : Matrix n n ℝ)) * globalInputMatrix B := rfl

omit [Fintype n] in
private lemma neighborSelectorMatrix_kronecker_one_eq_diagonal (i : V) :
    neighborSelectorMatrix G i ⊗ₖ (1 : Matrix n n ℝ) =
      Matrix.diagonal fun p : V × n ↦ if p.1 ∈ closedNeighborhood G i then (1 : ℝ) else 0 := by
  rw [neighborSelectorMatrix_eq_diagonal G i, ← Matrix.diagonal_one,
    Matrix.diagonal_kronecker_diagonal]
  simp

/-- Block-diagonal characterization of `compactStateMatrix`: $A_c$ equals the block-diagonal matrix
with block $A_j$ for $j \in \mathcal{N}_i$ and $0$ otherwise. -/
theorem compactStateMatrix_eq_blockDiagonal (A : V → Matrix n n ℝ) (i : V) :
    compactStateMatrix G A i =
      globalStateMatrix fun j ↦ if j ∈ closedNeighborhood G i then A j else 0 := by
  rw [compactStateMatrix_def, neighborSelectorMatrix_kronecker_one_eq_diagonal]
  ext ⟨r, c₁⟩ ⟨s, c₂⟩
  rw [Matrix.diagonal_mul]
  rcases eq_or_ne r s with rfl | hrs
  · by_cases hr : r ∈ closedNeighborhood G i <;>
      simp only [globalStateMatrix_apply, ↓reduceIte, hr, one_mul, zero_mul, Matrix.zero_apply]
  · simp [hrs]

/-- Block-diagonal characterization of `compactInputMatrix`: $B_c$ equals the block-diagonal matrix
with block $B_j$ for $j \in \mathcal{N}_i$ and $0$ otherwise. -/
theorem compactInputMatrix_eq_blockDiagonal (B : V → Matrix n m ℝ) (i : V) :
    compactInputMatrix G B i =
      globalInputMatrix fun j ↦ if j ∈ closedNeighborhood G i then B j else 0 := by
  rw [compactInputMatrix_def, neighborSelectorMatrix_kronecker_one_eq_diagonal]
  ext ⟨r, c⟩ ⟨s, d⟩
  rw [Matrix.diagonal_mul]
  rcases eq_or_ne r s with rfl | hrs
  · by_cases hr : r ∈ closedNeighborhood G i <;>
      simp only [globalInputMatrix_apply, ↓reduceIte, hr, one_mul, zero_mul, Matrix.zero_apply]
  · simp [hrs]

/-- When every agent has a nonzero state matrix $A_j \neq 0$, agent $i$'s compact state matrix
$A_c$ equals the full global matrix $A_m$ if and only if agent $i$ observes all agents in the
network (`closedNeighborhood G i = Finset.univ`). -/
theorem compactStateMatrix_eq_globalStateMatrix_iff_closedNeighborhood_eq_univ
    {A : V → Matrix n n ℝ} (hA : ∀ j, A j ≠ 0) (i : V) :
    compactStateMatrix G A i = globalStateMatrix A ↔ closedNeighborhood G i = Finset.univ := by
  rw [compactStateMatrix_eq_blockDiagonal]
  refine ⟨fun heq ↦ Finset.eq_univ_iff_forall.mpr fun j ↦ ?_, fun huniv ↦ by simp [huniv]⟩
  by_contra hj
  apply hA j
  ext c₁ c₂
  have hentry := congrFun (congrFun heq (j, c₁)) (j, c₂)
  simp only [globalStateMatrix_apply, ↓reduceIte, hj, Matrix.zero_apply] at hentry
  exact hentry.symm

end CompactMatrices

section BenchmarkCompactMatrices

variable [Fintype n] [DecidableEq n]

/-- Row 1 of Table I (`\label{tab1}`): for hub `0` ($\mathcal{N}_1 = \{0, 1, 2\}$) in
`tableOneGraph`, $A_c = \mathrm{diag}\{A_0, A_1, A_2\}$. -/
theorem compactStateMatrix_tableOneGraph_zero (A : Fin 3 → Matrix n n ℝ) :
    compactStateMatrix tableOneGraph A 0 = globalStateMatrix A := by
  rw [compactStateMatrix_eq_blockDiagonal, closedNeighborhood_tableOneGraph_zero]
  congr 1; ext j; fin_cases j <;> simp

/-- Row 1 of Table I (`\label{tab1}`): for hub `0` ($\mathcal{N}_1 = \{0, 1, 2\}$) in
`tableOneGraph`, $B_c = \mathrm{diag}\{B_0, B_1, B_2\}$. -/
theorem compactInputMatrix_tableOneGraph_zero (B : Fin 3 → Matrix n m ℝ) :
    compactInputMatrix tableOneGraph B 0 = globalInputMatrix B := by
  rw [compactInputMatrix_eq_blockDiagonal, closedNeighborhood_tableOneGraph_zero]
  congr 1; ext j; fin_cases j <;> simp

/-- Row 2 of Table I (`\label{tab1}`): for agent `1` ($\mathcal{N}_2 = \{0, 1\}$) in
`tableOneGraph`, $A_c = \mathrm{diag}\{A_0, A_1, 0\}$. -/
theorem compactStateMatrix_tableOneGraph_one (A : Fin 3 → Matrix n n ℝ) :
    compactStateMatrix tableOneGraph A 1 = globalStateMatrix ![A 0, A 1, 0] := by
  rw [compactStateMatrix_eq_blockDiagonal, closedNeighborhood_tableOneGraph_one]
  congr 1; ext j; fin_cases j <;> simp

/-- Row 2 of Table I (`\label{tab1}`): for agent `1` ($\mathcal{N}_2 = \{0, 1\}$) in
`tableOneGraph`, $B_c = \mathrm{diag}\{B_0, B_1, 0\}$. -/
theorem compactInputMatrix_tableOneGraph_one (B : Fin 3 → Matrix n m ℝ) :
    compactInputMatrix tableOneGraph B 1 = globalInputMatrix ![B 0, B 1, 0] := by
  rw [compactInputMatrix_eq_blockDiagonal, closedNeighborhood_tableOneGraph_one]
  congr 1; ext j; fin_cases j <;> simp

/-- Row 3 of Table I (`\label{tab1}`): for agent `2` ($\mathcal{N}_3 = \{0, 2\}$) in
`tableOneGraph`, $A_c = \mathrm{diag}\{A_0, 0, A_2\}$. -/
theorem compactStateMatrix_tableOneGraph_two (A : Fin 3 → Matrix n n ℝ) :
    compactStateMatrix tableOneGraph A 2 = globalStateMatrix ![A 0, 0, A 2] := by
  rw [compactStateMatrix_eq_blockDiagonal, closedNeighborhood_tableOneGraph_two]
  congr 1; ext j; fin_cases j <;> simp

/-- Row 3 of Table I (`\label{tab1}`): for agent `2` ($\mathcal{N}_3 = \{0, 2\}$) in
`tableOneGraph`, $B_c = \mathrm{diag}\{B_0, 0, B_2\}$. -/
theorem compactInputMatrix_tableOneGraph_two (B : Fin 3 → Matrix n m ℝ) :
    compactInputMatrix tableOneGraph B 2 = globalInputMatrix ![B 0, 0, B 2] := by
  rw [compactInputMatrix_eq_blockDiagonal, closedNeighborhood_tableOneGraph_two]
  congr 1; ext j; fin_cases j <;> simp

/-- Centralized benchmark (`\label{q1}`): at the central hub `0` of `exampleOneStarGraph`, the
compact state matrix $A_c$ coincides with the full 9-agent global matrix $A_m$. -/
theorem compactStateMatrix_exampleOneStarGraph_zero (A : Fin 9 → Matrix n n ℝ) :
    compactStateMatrix exampleOneStarGraph A 0 = globalStateMatrix A := by
  rw [compactStateMatrix_eq_blockDiagonal, closedNeighborhood_exampleOneStarGraph_zero]
  simp

/-- Distributed benchmark (`\label{q2}`): on the 7-agent cycle `exampleTwoDistributedGraph` with
nonzero agent state matrices, no agent's compact matrix $A_c$ equals the global matrix $A_m$. -/
theorem compactStateMatrix_exampleTwoDistributedGraph_ne_globalStateMatrix
    {A : Fin 7 → Matrix n n ℝ} (hA : ∀ j, A j ≠ 0) (i : Fin 7) :
    compactStateMatrix exampleTwoDistributedGraph A i ≠ globalStateMatrix A :=
  (compactStateMatrix_eq_globalStateMatrix_iff_closedNeighborhood_eq_univ
    exampleTwoDistributedGraph hA i).not.mpr
    (closedNeighborhood_exampleTwoDistributedGraph_ne_univ i)

end BenchmarkCompactMatrices

end NeighborExtraction

/-! ### 3. Literal Compact Error Matrix $A_e$ and Rank-One Singularity Analysis -/

section LiteralCompactError

variable {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- Literal card-broadcast matrix $A_p 1_{1 \times V}$ whose $(r, s)$ entry is
$|\mathcal{N}_r| > 0$. -/
def literalCardBroadcast : Matrix V V ℝ :=
  Matrix.of fun r _s ↦ ((closedNeighborhood G r).card : ℝ)

theorem literalCardBroadcast_def :
    literalCardBroadcast G = Matrix.of fun r _s ↦ ((closedNeighborhood G r).card : ℝ) := rfl

@[simp, grind =] theorem literalCardBroadcast_apply (r s : V) :
    literalCardBroadcast G r s = ((closedNeighborhood G r).card : ℝ) := rfl

/-- Every entry of `literalCardBroadcast G` is strictly positive, satisfying the domain requirement
of the Hadamard inverse. -/
theorem literalCardBroadcast_pos (r s : V) : 0 < literalCardBroadcast G r s :=
  Nat.cast_pos.mpr (card_closedNeighborhood_pos G r)

/-- Literal diagonal shift matrix $A_q = \mathrm{diag}\{1 - |\mathcal{N}_r|\}_{r \in V}$. -/
def literalDiagShift : Matrix V V ℝ :=
  Matrix.diagonal fun r ↦ 1 - ((closedNeighborhood G r).card : ℝ)

theorem literalDiagShift_def :
    literalDiagShift G = Matrix.diagonal fun r ↦ 1 - ((closedNeighborhood G r).card : ℝ) := rfl

@[simp, grind =] theorem literalDiagShift_apply (r s : V) :
    literalDiagShift G r s =
      if r = s then 1 - ((closedNeighborhood G r).card : ℝ) else 0 :=
  Matrix.diagonal_apply _ r s

/-- Literal $V \times V$ matrix factor $-(A_p 1_{1 \times V})^{\circ(-1)} A_q$ written in
`\eqref{eq12}` via ordinary matrix multiplication. -/
noncomputable def literalScalarErrorMatrix : Matrix V V ℝ :=
  -(hadamardInv (literalCardBroadcast G) * literalDiagShift G)

theorem literalScalarErrorMatrix_def :
    literalScalarErrorMatrix G =
      -(hadamardInv (literalCardBroadcast G) * literalDiagShift G) := rfl

/-- Literal Kronecker compact error matrix
$A_e = (-(A_p 1_{1 \times V})^{\circ(-1)} A_q) \otimes I_n$ from `\eqref{eq12}`–`\eqref{eq13}`. -/
noncomputable def literalCompactErrorMatrix (n : Type*) [DecidableEq n] :
    Matrix (V × n) (V × n) ℝ :=
  literalScalarErrorMatrix G ⊗ₖ (1 : Matrix n n ℝ)

theorem literalCompactErrorMatrix_def (n : Type*) [DecidableEq n] :
    literalCompactErrorMatrix G n = literalScalarErrorMatrix G ⊗ₖ (1 : Matrix n n ℝ) := rfl

@[simp, grind =] theorem literalCompactErrorMatrix_apply (n : Type*) [DecidableEq n]
    (r s : V) (c₁ c₂ : n) :
    literalCompactErrorMatrix G n (r, c₁) (s, c₂) =
      literalScalarErrorMatrix G r s * (1 : Matrix n n ℝ) c₁ c₂ := rfl

/-- Outer-product factorization of the literal scalar error matrix:
$-(A_p 1_{1 \times V})^{\circ(-1)} A_q = u v^\top$ with $u_r = |\mathcal{N}_r|^{-1}$ and
$v_s = |\mathcal{N}_s| - 1$, showing that its rank is at most $1$. -/
theorem literalScalarErrorMatrix_eq_vecMulVec :
    literalScalarErrorMatrix G =
      Matrix.vecMulVec (fun r ↦ ((closedNeighborhood G r).card : ℝ)⁻¹)
        (fun s ↦ ((closedNeighborhood G s).card : ℝ) - 1) := by
  ext r s
  rw [literalScalarErrorMatrix_def, Matrix.neg_apply, literalDiagShift_def, Matrix.mul_diagonal,
    hadamardInv_apply, literalCardBroadcast_apply, Matrix.vecMulVec_apply]
  ring

/-- Universal singularity of `literalScalarErrorMatrix G`: on every nonempty vertex set $V$,
$\det(-(A_p 1_{1 \times V})^{\circ(-1)} A_q) = 0$. -/
theorem det_literalScalarErrorMatrix_eq_zero [Nonempty V] :
    (literalScalarErrorMatrix G).det = 0 := by
  by_cases hcard : Fintype.card V ≤ 1
  · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hcard
    have hzero : literalScalarErrorMatrix G = 0 := by
      rw [literalScalarErrorMatrix_eq_vecMulVec]
      ext r s
      have hempty : G.neighborFinset s = ∅ := by
        ext j
        simp only [SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false]
        exact fun hadj ↦ G.ne_of_adj hadj (Subsingleton.elim s j)
      have hdeg : G.degree s = 0 := by
        rw [← G.card_neighborFinset_eq_degree, hempty, Finset.card_empty]
      rw [Matrix.vecMulVec_apply, card_closedNeighborhood_eq_degree_add_one G s, hdeg]
      simp
    rw [hzero]
    exact Matrix.det_zero
  · by_contra hdet_ne
    have hunit : IsUnit (literalScalarErrorMatrix G) :=
      (literalScalarErrorMatrix G).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hdet_ne)
    have hinj : Function.Injective (literalScalarErrorMatrix G).vecMul :=
      Matrix.vecMul_injective_iff_isUnit.mpr hunit
    obtain ⟨r₁, r₂, hne⟩ := Fintype.one_lt_card_iff.mp (show 1 < Fintype.card V by omega)
    let u : V → ℝ := fun r ↦ ((closedNeighborhood G r).card : ℝ)⁻¹
    let w : V → ℝ := Pi.single r₁ (u r₂) - Pi.single r₂ (u r₁)
    have hw_zero : w ᵥ* literalScalarErrorMatrix G = 0 ᵥ* literalScalarErrorMatrix G := by
      ext s
      rw [literalScalarErrorMatrix_eq_vecMulVec, Matrix.zero_vecMul, Pi.zero_apply]
      simp only [Matrix.vecMul, dotProduct, Matrix.vecMulVec_apply, w, Pi.sub_apply, sub_mul,
        Finset.sum_sub_distrib, ← mul_assoc, Pi.single_apply, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    have hw_r₁ := congrFun (hinj hw_zero) r₁
    simp only [w, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne, sub_zero,
      Pi.zero_apply] at hw_r₁
    have hu_pos : 0 < u r₂ := inv_pos.mpr (Nat.cast_pos.mpr (card_closedNeighborhood_pos G r₂))
    linarith

/-- `literalScalarErrorMatrix G` is never invertible on a nonempty graph. -/
theorem not_isUnit_literalScalarErrorMatrix [Nonempty V] :
    ¬ IsUnit (literalScalarErrorMatrix G) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_literalScalarErrorMatrix_eq_zero]
  exact not_isUnit_zero

/-- Universal singularity of `literalCompactErrorMatrix G n`: for every nonempty vertex set $V$
and nonempty state dimension $n$, $\det(A_e) = 0$. -/
theorem det_literalCompactErrorMatrix_eq_zero [Nonempty V] (n : Type*) [Fintype n] [Nonempty n]
    [DecidableEq n] :
    (literalCompactErrorMatrix G n).det = 0 := by
  rw [literalCompactErrorMatrix_def, Matrix.det_kronecker, det_literalScalarErrorMatrix_eq_zero,
    zero_pow Fintype.card_ne_zero, zero_mul]

/-- `literalCompactErrorMatrix G n` is never invertible on a nonempty network with nonempty state
dimension, refuting the invertibility step `X_i(k) = A_e^{-1} E_i(k)` for the literal formula. -/
theorem not_isUnit_literalCompactErrorMatrix [Nonempty V] (n : Type*) [Fintype n] [Nonempty n]
    [DecidableEq n] :
    ¬ IsUnit (literalCompactErrorMatrix G n) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_literalCompactErrorMatrix_eq_zero]
  exact not_isUnit_zero

/-- Concrete connected spanning-tree witness: `tableOneGraph` is connected, yet its literal compact
error matrix on `Fin 1` is non-invertible. -/
theorem not_isUnit_literalCompactErrorMatrix_tableOneGraph :
    ¬ IsUnit (literalCompactErrorMatrix tableOneGraph (Fin 1)) :=
  not_isUnit_literalCompactErrorMatrix tableOneGraph (Fin 1)

/-- Concrete connected spanning-tree mismatch: on `tableOneGraph`, even at the exact consensus
state $x_0 = x_1 = x_2 = 1$, `(literalCompactErrorMatrix tableOneGraph (Fin 1) *ᵥ stackStates x)`
at `(0, 0)` equals $4 / 3 \neq 0$, disagreeing with `localConsensusError` (`= 0`). -/
theorem exists_literalCompactErrorMatrix_mulVec_ne_localConsensusError_tableOneGraph :
    tableOneGraph.Connected ∧
      ∃ x : Fin 3 → Fin 1 → ℝ,
        (literalCompactErrorMatrix tableOneGraph (Fin 1) *ᵥ stackStates x) (0, 0) ≠
          localConsensusError tableOneGraph x (fun _ j ↦ x j) 0 0 := by
  refine ⟨tableOneGraph_connected, ⟨fun _ _ ↦ 1, ?_⟩⟩
  have hlhs :
      (literalCompactErrorMatrix tableOneGraph (Fin 1) *ᵥ
        stackStates (fun _ : Fin 3 ↦ fun _ : Fin 1 ↦ (1 : ℝ))) (0, 0) = 4 / 3 := by
    simp only [Matrix.mulVec, dotProduct, ← Finset.univ_product_univ, Finset.sum_product,
      literalCompactErrorMatrix_apply, literalScalarErrorMatrix_eq_vecMulVec,
      Matrix.vecMulVec_apply, Matrix.one_apply, mul_one, stackStates_apply]
    rw [Fin.sum_univ_three, Fin.sum_univ_one]
    simp only [closedNeighborhood_tableOneGraph_zero, closedNeighborhood_tableOneGraph_one,
      closedNeighborhood_tableOneGraph_two]
    norm_num
  have hrhs :
      localConsensusError tableOneGraph (fun _ : Fin 3 ↦ fun _ : Fin 1 ↦ (1 : ℝ))
        (fun _ j ↦ fun _ ↦ 1) 0 0 = 0 := by
    have hzero := (forall_localConsensusError_eq_zero_iff (x := fun _ : Fin 3 ↦ fun _ : Fin 1 ↦ 1)
      (xHat := fun _ _ _ ↦ 1) (fun _ _ _ ↦ rfl) tableOneGraph_connected).mpr fun _ _ ↦ rfl
    simpa using congrFun (hzero 0) 0
  rw [hlhs, hrhs]; norm_num

end LiteralCompactError

/-! ### 4. Normalized Laplacian Repair, Disagreement Invertibility, and Compact Cost -/

section NormalizedLaplacianRepair

variable {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- Repaired $V \times V$ normalized consensus-error operator
$I_V - \mathrm{diag}(|\mathcal{N}_r|^{-1}) (\mathcal{A} + I_V)$ mapping any scalar state profile
$z \in \mathbb{R}^V$ to $r \mapsto z_r - |\mathcal{N}_r|^{-1}(z_r + \sum_{s \sim r} z_s)$. -/
noncomputable def normalizedLaplacianMatrix : Matrix V V ℝ :=
  1 - Matrix.diagonal (fun r ↦ ((closedNeighborhood G r).card : ℝ)⁻¹) * (G.adjMatrix ℝ + 1)

theorem normalizedLaplacianMatrix_def :
    normalizedLaplacianMatrix G =
      1 - Matrix.diagonal (fun r ↦ ((closedNeighborhood G r).card : ℝ)⁻¹) *
        (G.adjMatrix ℝ + 1) := rfl

@[simp, grind =] theorem normalizedLaplacianMatrix_apply (r s : V) :
    normalizedLaplacianMatrix G r s =
      if r = s then 1 - ((closedNeighborhood G r).card : ℝ)⁻¹
      else if G.Adj r s then -((closedNeighborhood G r).card : ℝ)⁻¹ else 0 := by
  rw [normalizedLaplacianMatrix_def, Matrix.sub_apply, Matrix.diagonal_mul]
  by_cases hrs : r = s
  · subst hrs; simp [SimpleGraph.adjMatrix_apply]
  · by_cases hadj : G.Adj r s <;> simp [SimpleGraph.adjMatrix_apply, hrs, hadj]

/-- Repaired Kronecker compact consensus error operator
$\mathrm{normalizedLaplacianMatrix}(G) \otimes I_n$ on $\mathbb{R}^{V \times n}$. -/
noncomputable def compactConsensusErrorMatrix (n : Type*) [DecidableEq n] :
    Matrix (V × n) (V × n) ℝ :=
  normalizedLaplacianMatrix G ⊗ₖ (1 : Matrix n n ℝ)

theorem compactConsensusErrorMatrix_def (n : Type*) [DecidableEq n] :
    compactConsensusErrorMatrix G n = normalizedLaplacianMatrix G ⊗ₖ (1 : Matrix n n ℝ) := rfl

@[simp, grind =] theorem compactConsensusErrorMatrix_apply (n : Type*) [DecidableEq n]
    (r s : V) (c₁ c₂ : n) :
    compactConsensusErrorMatrix G n (r, c₁) (s, c₂) =
      normalizedLaplacianMatrix G r s * (1 : Matrix n n ℝ) c₁ c₂ := rfl

/-- Exact Hadamard repair of `\eqref{eq12}`: replacing ordinary matrix multiplication by the
Hadamard product (`Matrix.hadamard`) against $A_q + \mathcal{A}$ recovers
`normalizedLaplacianMatrix G`. -/
theorem normalizedLaplacianMatrix_eq_neg_hadamard :
    normalizedLaplacianMatrix G =
      -(hadamardInv (literalCardBroadcast G) ⊙ (literalDiagShift G + G.adjMatrix ℝ)) := by
  ext r s
  by_cases hrs : r = s
  · subst hrs
    have hne : ((closedNeighborhood G r).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (card_closedNeighborhood_pos G r).ne'
    simp only [normalizedLaplacianMatrix_apply, ↓reduceIte, Matrix.neg_apply,
      Matrix.hadamard_apply, hadamardInv_apply, literalCardBroadcast_apply, Matrix.add_apply,
      literalDiagShift_apply, SimpleGraph.adjMatrix_apply, SimpleGraph.irrefl, add_zero]
    field_simp; ring
  · by_cases hadj : G.Adj r s <;>
      simp [normalizedLaplacianMatrix_apply, SimpleGraph.adjMatrix_apply, hrs, hadj]

/-- Left-multiplying `normalizedLaplacianMatrix G` by $\mathrm{diag}(|\mathcal{N}_r|)$ recovers
the combinatorial graph Laplacian `G.lapMatrix ℝ`. -/
theorem diagonal_card_mul_normalizedLaplacianMatrix :
    Matrix.diagonal (fun r ↦ ((closedNeighborhood G r).card : ℝ)) * normalizedLaplacianMatrix G =
      G.lapMatrix ℝ := by
  ext r s
  have hne : ((closedNeighborhood G r).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_closedNeighborhood_pos G r).ne'
  have hdeg : ((closedNeighborhood G r).card : ℝ) = (G.degree r : ℝ) + 1 := by
    exact_mod_cast card_closedNeighborhood_eq_degree_add_one G r
  rw [Matrix.diagonal_mul, SimpleGraph.lapMatrix]
  by_cases hrs : r = s
  · subst hrs
    simp only [normalizedLaplacianMatrix_apply, ↓reduceIte, Matrix.sub_apply,
      SimpleGraph.degMatrix, Matrix.diagonal_apply_eq, SimpleGraph.adjMatrix_apply,
      SimpleGraph.irrefl, sub_zero]
    rw [mul_sub, mul_one, mul_inv_cancel₀ hne, hdeg]; ring
  · by_cases hadj : G.Adj r s
    · simp only [normalizedLaplacianMatrix_apply, hrs, ↓reduceIte, hadj, mul_neg,
        mul_inv_cancel₀ hne, Matrix.sub_apply, SimpleGraph.degMatrix,
        Matrix.diagonal_apply_ne _ hrs, SimpleGraph.adjMatrix_apply, zero_sub]
    · simp [normalizedLaplacianMatrix_apply, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply,
        hrs, hadj]

private lemma kronecker_one_mulVec_apply {α β γ : Type*} [Fintype β] [Fintype γ] [DecidableEq γ]
    (M : Matrix α β ℝ) (X : β × γ → ℝ) (a : α) (c : γ) :
    ((M ⊗ₖ (1 : Matrix γ γ ℝ)) *ᵥ X) (a, c) = (M *ᵥ fun b ↦ X (b, c)) a := by
  simp only [Matrix.mulVec, dotProduct, Matrix.kronecker_apply, Matrix.one_apply,
    ← Finset.univ_product_univ, Finset.sum_product, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Action of `normalizedLaplacianMatrix G` on a vector $z : V \to \mathbb{R}$. -/
theorem normalizedLaplacianMatrix_mulVec_apply (z : V → ℝ) (r : V) :
    (normalizedLaplacianMatrix G *ᵥ z) r =
      z r - ((closedNeighborhood G r).card : ℝ)⁻¹ * (z r + ∑ s ∈ G.neighborFinset r, z s) := by
  rw [normalizedLaplacianMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.add_mulVec, Matrix.one_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal, Pi.add_apply,
    SimpleGraph.adjMatrix_mulVec_apply, add_comm]

/-- Evaluating `compactConsensusErrorMatrix G n *ᵥ agentLocalStack x xHat i` at agent $i$'s own
block $(i, c)$ yields `localConsensusError G x xHat i c` (`\eqref{eq81}`, `\eqref{eq1000}`). -/
theorem compactConsensusErrorMatrix_mulVec_agentLocalStack_self {n : Type*} [Fintype n]
    [DecidableEq n] (x : V → n → ℝ) (xHat : V → V → n → ℝ) (i : V) (c : n) :
    (compactConsensusErrorMatrix G n *ᵥ agentLocalStack x xHat i) (i, c) =
      localConsensusError G x xHat i c := by
  rw [compactConsensusErrorMatrix_def, kronecker_one_mulVec_apply,
    normalizedLaplacianMatrix_mulVec_apply, localConsensusError_apply, localConsensusPoint_apply]
  have hsum : ∑ s ∈ G.neighborFinset i, agentLocalStack x xHat i (s, c) =
      ∑ s ∈ G.neighborFinset i, xHat i s c :=
    Finset.sum_congr rfl fun s hs ↦ by
      have hne : s ≠ i := (G.ne_of_adj ((G.mem_neighborFinset i s).mp hs)).symm
      simp [hne]
  rw [hsum, agentLocalStack_apply]; simp only [↓reduceIte]

/-- Evaluating `compactConsensusErrorMatrix G n *ᵥ stackStates x` at any block $(r, c)$ yields
the exact-prediction consensus error `localConsensusError G x (fun _ j ↦ x j) r c`. -/
theorem compactConsensusErrorMatrix_mulVec_stackStates {n : Type*} [Fintype n] [DecidableEq n]
    (x : V → n → ℝ) (r : V) (c : n) :
    (compactConsensusErrorMatrix G n *ᵥ stackStates x) (r, c) =
      localConsensusError G x (fun _ j ↦ x j) r c := by
  rw [compactConsensusErrorMatrix_def, kronecker_one_mulVec_apply,
    normalizedLaplacianMatrix_mulVec_apply, localConsensusError_apply, localConsensusPoint_apply]
  rfl

/-- Constant vectors belong to the kernel of `normalizedLaplacianMatrix G`. -/
@[simp] theorem normalizedLaplacianMatrix_mulVec_const (a : ℝ) :
    normalizedLaplacianMatrix G *ᵥ (fun _ ↦ a) = 0 := by
  ext r
  have hne : ((closedNeighborhood G r).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_closedNeighborhood_pos G r).ne'
  have hdeg : ((closedNeighborhood G r).card : ℝ) = (G.degree r : ℝ) + 1 := by
    exact_mod_cast card_closedNeighborhood_eq_degree_add_one G r
  rw [normalizedLaplacianMatrix_mulVec_apply, Finset.sum_const, G.card_neighborFinset_eq_degree,
    nsmul_eq_mul, Pi.zero_apply]
  have hsum : a + (G.degree r : ℝ) * a = ((closedNeighborhood G r).card : ℝ) * a := by
    rw [hdeg]; ring
  rw [hsum, inv_mul_cancel_left₀ hne, sub_self]

/-- Multiplying `normalizedLaplacianMatrix G` on the right by `Matrix.consensusProjMatrix V` leaves
it unchanged. -/
theorem normalizedLaplacianMatrix_mul_consensusProjMatrix :
    normalizedLaplacianMatrix G * Matrix.consensusProjMatrix V = normalizedLaplacianMatrix G := by
  rw [Matrix.consensusProjMatrix_def, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul]
  have hones : normalizedLaplacianMatrix G * Matrix.of (fun _ _ : V ↦ (1 : ℝ)) = 0 := by
    ext r s
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using
      congrFun (normalizedLaplacianMatrix_mulVec_const G 1) r
  rw [hones, smul_zero, sub_zero]

/-- Even after the Hadamard repair, `compactConsensusErrorMatrix G n` vanishes on constant block
vectors and therefore is never invertible on the full consensus-plus-disagreement space
$\mathbb{R}^{V \times n}$ when `V` and `n` are nonempty. -/
theorem not_isUnit_compactConsensusErrorMatrix [Nonempty V] {n : Type*} [Fintype n] [Nonempty n]
    [DecidableEq n] :
    ¬ IsUnit (compactConsensusErrorMatrix G n) := by
  intro hunit
  have hinj := Matrix.mulVec_injective_iff_isUnit.mpr hunit
  let ones : V × n → ℝ := fun _ ↦ 1
  have hmul : compactConsensusErrorMatrix G n *ᵥ ones = compactConsensusErrorMatrix G n *ᵥ 0 := by
    rw [Matrix.mulVec_zero]
    ext ⟨r, c⟩
    rw [compactConsensusErrorMatrix_def, kronecker_one_mulVec_apply]
    simp [ones]
  have hzero : ones = 0 := hinj hmul
  obtain ⟨r₀⟩ := ‹Nonempty V›
  obtain ⟨c₀⟩ := ‹Nonempty n›
  have h10 := congrFun hzero (r₀, c₀)
  norm_num [ones] at h10

variable {G}

/-- Kernel of `normalizedLaplacianMatrix G` on a connected graph: `normalizedLaplacianMatrix G *ᵥ z
= 0` if and only if $z$ is constant across all agents. -/
theorem normalizedLaplacianMatrix_mulVec_eq_zero_iff (hG : G.Connected) {z : V → ℝ} :
    normalizedLaplacianMatrix G *ᵥ z = 0 ↔ ∀ r s : V, z r = z s := by
  have hlap_iff : normalizedLaplacianMatrix G *ᵥ z = 0 ↔ G.lapMatrix ℝ *ᵥ z = 0 := by
    refine ⟨fun hz ↦ ?_, fun hlap ↦ ?_⟩
    · rw [← diagonal_card_mul_normalizedLaplacianMatrix G, ← Matrix.mulVec_mulVec, hz,
        Matrix.mulVec_zero]
    · ext r
      have hne : ((closedNeighborhood G r).card : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (card_closedNeighborhood_pos G r).ne'
      have hr := congrFun hlap r
      rw [← diagonal_card_mul_normalizedLaplacianMatrix G, ← Matrix.mulVec_mulVec,
        Matrix.mulVec_diagonal, Pi.zero_apply] at hr
      exact (mul_eq_zero.mp hr).resolve_left hne
  rw [hlap_iff, G.lapMatrix_mulVec_eq_zero_iff_forall_reachable]
  exact ⟨fun h r s ↦ h r s (hG r s), fun h r s _ ↦ h r s⟩

/-- Consensus kernel of `compactConsensusErrorMatrix G n` on a connected graph: the compact error
vector vanishes if and only if all agent blocks share a single consensus vector in
$\mathbb{R}^n$. -/
theorem compactConsensusErrorMatrix_mulVec_eq_zero_iff (hG : G.Connected) {n : Type*} [Fintype n]
    [DecidableEq n] {X : V × n → ℝ} :
    compactConsensusErrorMatrix G n *ᵥ X = 0 ↔ ∀ r s : V, ∀ c : n, X (r, c) = X (s, c) := by
  refine ⟨fun hX r s c ↦ ?_, fun hconst ↦ ?_⟩
  · have hc : normalizedLaplacianMatrix G *ᵥ (fun j ↦ X (j, c)) = 0 := by
      ext j
      simpa [compactConsensusErrorMatrix_def, kronecker_one_mulVec_apply] using congrFun hX (j, c)
    exact (normalizedLaplacianMatrix_mulVec_eq_zero_iff hG).mp hc r s
  · ext ⟨j, c⟩
    have hc : normalizedLaplacianMatrix G *ᵥ (fun s ↦ X (s, c)) = 0 :=
      (normalizedLaplacianMatrix_mulVec_eq_zero_iff hG).mpr fun r s ↦ hconst r s c
    simpa [compactConsensusErrorMatrix_def, kronecker_one_mulVec_apply] using congrFun hc j

end NormalizedLaplacianRepair

section DisagreementInvertibilityAndDynamics

variable {V κ n m : Type*} [Fintype V] [DecidableEq V]

/-- State recovery under any invertible compact error transformation $A_e$ (`\eqref{eq15}`):
if $E = A_e X$, then $X = A_e^{-1} E$. -/
theorem inv_mulVec_error_of_isUnit [Fintype n] [DecidableEq n]
    {A_e : Matrix (V × n) (V × n) ℝ} (hAe : IsUnit A_e) {X_cur E_cur : V × n → ℝ}
    (hE_cur : E_cur = A_e *ᵥ X_cur) :
    X_cur = A_e⁻¹ *ᵥ E_cur := by
  subst hE_cur
  rw [Matrix.mulVec_mulVec, A_e.nonsing_inv_mul (A_e.isUnit_iff_isUnit_det.mp hAe),
    Matrix.one_mulVec]

/-- Similarity state-space error dynamics under any invertible transformation $A_e$
(`\eqref{eq14}`–`\eqref{eq16}`): if $X^+ = A_c X + B_c U$, $E = A_e X$, and $E^+ = A_e X^+$, then
$E^+ = (A_e A_c A_e^{-1}) E + (A_e B_c) U$. -/
theorem similarity_error_step_of_isUnit [Fintype n] [DecidableEq n] [Fintype m]
    {A_e A_c : Matrix (V × n) (V × n) ℝ} {B_c : Matrix (V × n) (V × m) ℝ}
    (hAe : IsUnit A_e) {X_cur X_next E_cur E_next : V × n → ℝ} {U_cur : V × m → ℝ}
    (hX_next : X_next = A_c *ᵥ X_cur + B_c *ᵥ U_cur)
    (hE_cur : E_cur = A_e *ᵥ X_cur) (hE_next : E_next = A_e *ᵥ X_next) :
    E_next = (A_e * A_c * A_e⁻¹) *ᵥ E_cur + (A_e * B_c) *ᵥ U_cur := by
  have hX := inv_mulVec_error_of_isUnit hAe hE_cur
  subst hE_next
  rw [hX_next, Matrix.mulVec_add, hX, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- On any connected graph $G$ (including non-regular graphs where `normalizedLaplacianMatrix G` is
asymmetric) and any orthonormal disagreement basis $R$, the reduced $(|V| - 1) \times (|V| - 1)$
operator $R^\top \mathrm{normalizedLaplacianMatrix}(G) R$ is invertible. -/
theorem isUnit_reducedNormalizedLaplacian [Nonempty V] [Fintype κ] [DecidableEq κ]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    {R : Matrix V κ ℝ} (hR : Matrix.IsDisagreementBasis R) :
    IsUnit (Rᵀ * normalizedLaplacianMatrix G * R) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro w₁ w₂ hw_eq
  let w : κ → ℝ := w₁ - w₂
  have hw : (Rᵀ * normalizedLaplacianMatrix G * R) *ᵥ w = 0 := by
    rw [show w = w₁ - w₂ from rfl, Matrix.mulVec_sub, sub_eq_zero]; exact hw_eq
  suffices w = 0 from sub_eq_zero.mp this
  let y : V → ℝ := R *ᵥ w
  have hRtw : Rᵀ *ᵥ (normalizedLaplacianMatrix G *ᵥ y) = 0 := by
    simpa only [y, Matrix.mul_assoc, ← Matrix.mulVec_mulVec] using hw
  have hproj : Matrix.consensusProjMatrix V *ᵥ (normalizedLaplacianMatrix G *ᵥ y) = 0 := by
    rw [← hR.mulVec_transpose_mulVec, hRtw, Matrix.mulVec_zero]
  obtain ⟨c, hc⟩ := (Matrix.consensusProjMatrix_mulVec_eq_zero_iff _).mp hproj
  have hLap_eq : G.lapMatrix ℝ *ᵥ y = fun r ↦ ((closedNeighborhood G r).card : ℝ) * c := by
    rw [← diagonal_card_mul_normalizedLaplacianMatrix G, ← Matrix.mulVec_mulVec, hc]
    ext r; simp [Matrix.mulVec_diagonal]
  have hsum_lap : ∑ r : V, (G.lapMatrix ℝ *ᵥ y) r = 0 := by
    calc ∑ r : V, (G.lapMatrix ℝ *ᵥ y) r
        = (1 : V → ℝ) ⬝ᵥ (G.lapMatrix ℝ *ᵥ y) := by simp [dotProduct]
      _ = ((G.lapMatrix ℝ)ᵀ *ᵥ (1 : V → ℝ)) ⬝ᵥ y := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      _ = 0 := by rw [(G.isSymm_lapMatrix ℝ).eq, G.lapMatrix_mulVec_one_eq_zero ℝ, zero_dotProduct]
  have hsum_rhs : (∑ r : V, ((closedNeighborhood G r).card : ℝ)) * c = 0 := by
    rw [Finset.sum_mul, ← hsum_lap]
    exact Finset.sum_congr rfl fun r _ ↦ (congrFun hLap_eq r).symm
  obtain ⟨r₀⟩ := ‹Nonempty V›
  have hsum_pos : 0 < ∑ r : V, ((closedNeighborhood G r).card : ℝ) :=
    Finset.sum_pos' (fun r _ ↦ Nat.cast_nonneg _)
      ⟨r₀, Finset.mem_univ r₀, Nat.cast_pos.mpr (card_closedNeighborhood_pos G r₀)⟩
  have hc0 : c = 0 := (mul_eq_zero.mp hsum_rhs).resolve_left hsum_pos.ne'
  have hLap_zero : G.lapMatrix ℝ *ᵥ y = 0 := by rw [hLap_eq, hc0]; ext r; simp
  have hy_const : y = fun _ ↦ y r₀ :=
    funext fun r ↦ (G.lapMatrix_mulVec_eq_zero_iff_forall_reachable.mp hLap_zero) r r₀ (hG r r₀)
  calc w = Rᵀ *ᵥ y := (hR.transpose_mulVec_mulVec w).symm
    _ = Rᵀ *ᵥ (fun _ ↦ y r₀) := by rw [hy_const]
    _ = 0 := hR.transpose_mulVec_const (y r₀)

/-- Kronecker lift of `isUnit_reducedNormalizedLaplacian`: the reduced disagreement error operator
$(R^\top \mathrm{normalizedLaplacianMatrix}(G) R) \otimes I_n$ on $\mathbb{R}^{\kappa \times n}$ is
invertible for every connected graph $G$. -/
theorem isUnit_reducedCompactErrorMatrix [Nonempty V] [Fintype κ] [DecidableEq κ]
    [Fintype n] [DecidableEq n] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    {R : Matrix V κ ℝ} (hR : Matrix.IsDisagreementBasis R) :
    IsUnit ((Rᵀ * normalizedLaplacianMatrix G * R) ⊗ₖ (1 : Matrix n n ℝ)) := by
  have hdet := (Rᵀ * normalizedLaplacianMatrix G * R).isUnit_iff_isUnit_det.mp
    (isUnit_reducedNormalizedLaplacian hG hR)
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_kronecker, Matrix.det_one, one_pow, mul_one]
  exact hdet.pow (Fintype.card n)

/-- Applying the reduced disagreement error operator to the disagreement coordinates
$(R^\top \otimes I_n) X$ equals projecting the full compact error vector
`compactConsensusErrorMatrix G n *ᵥ X` by $R^\top \otimes I_n$. -/
theorem reducedCompactError_eq_mulVec_compactConsensusErrorMatrix [Fintype κ] [DecidableEq κ]
    [Fintype n] [DecidableEq n] (G : SimpleGraph V) [DecidableRel G.Adj] {R : Matrix V κ ℝ}
    (hR : Matrix.IsDisagreementBasis R) (X : V × n → ℝ) :
    ((Rᵀ * normalizedLaplacianMatrix G * R) ⊗ₖ (1 : Matrix n n ℝ)) *ᵥ
        ((Rᵀ ⊗ₖ (1 : Matrix n n ℝ)) *ᵥ X) =
      (Rᵀ ⊗ₖ (1 : Matrix n n ℝ)) *ᵥ (compactConsensusErrorMatrix G n *ᵥ X) := by
  have hmat : (Rᵀ * normalizedLaplacianMatrix G * R) * Rᵀ =
      Rᵀ * normalizedLaplacianMatrix G := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hR.mul_transpose,
      normalizedLaplacianMatrix_mul_consensusProjMatrix]
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, hmat, Matrix.mul_one,
    compactConsensusErrorMatrix_def, Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul]

/-- Exact recovery of disagreement coordinates $z = (R^\top \otimes I_n) X$ from the reduced error
vector $E_{\mathrm{red}} = ((R^\top \mathrm{normalizedLaplacianMatrix}(G) R) \otimes I_n) z$ on any
connected graph $G$. -/
theorem disagreementCoords_eq_inv_mulVec_reducedCompactError [Nonempty V] [Fintype κ]
    [DecidableEq κ] [Fintype n] [DecidableEq n] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {R : Matrix V κ ℝ} (hR : Matrix.IsDisagreementBasis R) (z : κ × n → ℝ) :
    (((Rᵀ * normalizedLaplacianMatrix G * R) ⊗ₖ (1 : Matrix n n ℝ))⁻¹) *ᵥ
        (((Rᵀ * normalizedLaplacianMatrix G * R) ⊗ₖ (1 : Matrix n n ℝ)) *ᵥ z) = z :=
  (inv_mulVec_error_of_isUnit (isUnit_reducedCompactErrorMatrix hG hR) rfl).symm

/-- On a connected graph, the reduced disagreement error vanishes if and only if the full compact
consensus error `compactConsensusErrorMatrix G n *ᵥ X` vanishes. -/
theorem reducedCompactError_eq_zero_iff_compactConsensusErrorMatrix_mulVec_eq_zero [Nonempty V]
    [Fintype κ] [DecidableEq κ] [Fintype n] [DecidableEq n] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {R : Matrix V κ ℝ}
    (hR : Matrix.IsDisagreementBasis R) (X : V × n → ℝ) :
    ((Rᵀ * normalizedLaplacianMatrix G * R) ⊗ₖ (1 : Matrix n n ℝ)) *ᵥ
        ((Rᵀ ⊗ₖ (1 : Matrix n n ℝ)) *ᵥ X) = 0 ↔
      compactConsensusErrorMatrix G n *ᵥ X = 0 := by
  refine ⟨fun hzero ↦ ?_, fun hX0 ↦ ?_⟩
  · have hz : (Rᵀ ⊗ₖ (1 : Matrix n n ℝ)) *ᵥ X = 0 := by
      have hrec := disagreementCoords_eq_inv_mulVec_reducedCompactError hG hR
        ((Rᵀ ⊗ₖ (1 : Matrix n n ℝ)) *ᵥ X)
      rw [hzero, Matrix.mulVec_zero] at hrec; exact hrec.symm
    refine (compactConsensusErrorMatrix_mulVec_eq_zero_iff hG).mpr fun r s c ↦ ?_
    have hRt : Rᵀ *ᵥ (fun j ↦ X (j, c)) = 0 :=
      funext fun l ↦ by simpa [kronecker_one_mulVec_apply] using congrFun hz (l, c)
    have hproj : Matrix.consensusProjMatrix V *ᵥ (fun j ↦ X (j, c)) = 0 := by
      rw [← hR.mulVec_transpose_mulVec, hRt, Matrix.mulVec_zero]
    obtain ⟨a, ha⟩ := (Matrix.consensusProjMatrix_mulVec_eq_zero_iff _).mp hproj
    exact (congrFun ha r).trans (congrFun ha s).symm
  · rw [reducedCompactError_eq_mulVec_compactConsensusErrorMatrix G hR X, hX0, Matrix.mulVec_zero]

end DisagreementInvertibilityAndDynamics

section CompactCostAndFeedback

variable {V q n m : Type*}

/-- Block-diagonal compact weight matrix $I_V \otimes W = \mathrm{diag}\{W, \dots, W\}$ on
$\mathbb{R}^{V \times q}$ (`\eqref{eq20}`). -/
def compactWeightMatrix [DecidableEq V] (W : Matrix q q ℝ) : Matrix (V × q) (V × q) ℝ :=
  (1 : Matrix V V ℝ) ⊗ₖ W

theorem compactWeightMatrix_def [DecidableEq V] (W : Matrix q q ℝ) :
    compactWeightMatrix (V := V) W = (1 : Matrix V V ℝ) ⊗ₖ W := rfl

@[simp, grind =] theorem compactWeightMatrix_apply [DecidableEq V] (W : Matrix q q ℝ)
    (r s : V) (c₁ c₂ : q) :
    compactWeightMatrix W (r, c₁) (s, c₂) = (1 : Matrix V V ℝ) r s * W c₁ c₂ := rfl

/-- Quadratic form of `compactWeightMatrix W` decomposes as the sum of agent quadratic forms
$\sum_{r \in V} Z_r^\top W Z_r$. -/
theorem dotProduct_compactWeightMatrix_mulVec [Fintype V] [DecidableEq V] [Fintype q]
    (W : Matrix q q ℝ) (Z : V × q → ℝ) :
    Z ⬝ᵥ (compactWeightMatrix W *ᵥ Z) =
      ∑ r : V, (fun c ↦ Z (r, c)) ⬝ᵥ (W *ᵥ fun c ↦ Z (r, c)) := by
  have hmul : ∀ r : V, ∀ c₁ : q,
      (compactWeightMatrix W *ᵥ Z) (r, c₁) = (W *ᵥ fun c₂ ↦ Z (r, c₂)) c₁ := fun r c₁ ↦ by
    simp only [Matrix.mulVec, dotProduct, compactWeightMatrix_apply, Matrix.one_apply,
      ← Finset.univ_product_univ, Finset.sum_product, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_comm]; simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp only [dotProduct, ← Finset.univ_product_univ, Finset.sum_product]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c₁ _ ↦ by rw [hmul r c₁]

/-- If $W$ is positive semidefinite, then `compactWeightMatrix W` is positive semidefinite. -/
theorem posSemidef_compactWeightMatrix [Finite V] [DecidableEq V] [Finite q]
    {W : Matrix q q ℝ} (hW : W.PosSemidef) :
    (compactWeightMatrix (V := V) W).PosSemidef := by
  have := Fintype.ofFinite V; have := Fintype.ofFinite q
  have hHerm : (compactWeightMatrix (V := V) W).IsHermitian := by
    rw [Matrix.IsHermitian, compactWeightMatrix_def, Matrix.conjTranspose_kronecker,
      Matrix.isHermitian_one.eq, hW.isHermitian.eq]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun Z ↦ ?_
  rw [star_trivial, dotProduct_compactWeightMatrix_mulVec]
  exact Finset.sum_nonneg fun r _ ↦ by
    simpa [star_trivial] using hW.dotProduct_mulVec_nonneg (fun c ↦ Z (r, c))

/-- If $W$ is positive definite, then `compactWeightMatrix W` is positive definite. -/
theorem posDef_compactWeightMatrix [Finite V] [DecidableEq V] [Finite q]
    {W : Matrix q q ℝ} (hW : W.PosDef) :
    (compactWeightMatrix (V := V) W).PosDef := by
  have := Fintype.ofFinite V; have := Fintype.ofFinite q
  have hHerm := (posSemidef_compactWeightMatrix (V := V) hW.posSemidef).isHermitian
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun Z hZ ↦ ?_
  rw [star_trivial, dotProduct_compactWeightMatrix_mulVec]
  have hex : ∃ p : V × q, Z p ≠ 0 := by
    by_contra hall; push Not at hall; exact hZ (funext hall)
  obtain ⟨⟨r₀, c₀⟩, hrc⟩ := hex
  have hr₀_ne : (fun c ↦ Z (r₀, c)) ≠ 0 := fun h0 ↦ hrc (congrFun h0 c₀)
  refine Finset.sum_pos' (fun r _ ↦ ?_) ⟨r₀, Finset.mem_univ r₀, ?_⟩
  · simpa [star_trivial] using hW.posSemidef.dotProduct_mulVec_nonneg (fun c ↦ Z (r, c))
  · simpa [star_trivial] using hW.dotProduct_mulVec_pos hr₀_ne

section HorizonCost

variable [Fintype V] [DecidableEq V] [Fintype n] [Fintype m]

/-- Compact finite-horizon quadratic MPC cost
$J_i(k) = \sum_{p=0}^{N_\alpha} (E_i(k+p)^\top P_J E_i(k+p) + U_i(k+p)^\top Q_J U_i(k+p))$
summed over $p \in \{0, \dots, N_\alpha\}$ (`\eqref{eq20}`). -/
def compactHorizonCost (P : Matrix n n ℝ) (Q : Matrix m m ℝ) (E : ℕ → V × n → ℝ)
    (U : ℕ → V × m → ℝ) (k N_α : ℕ) : ℝ :=
  ∑ p ∈ Finset.range (N_α + 1),
    (E (k + p) ⬝ᵥ (compactWeightMatrix P *ᵥ E (k + p)) +
      U (k + p) ⬝ᵥ (compactWeightMatrix Q *ᵥ U (k + p)))

theorem compactHorizonCost_def (P : Matrix n n ℝ) (Q : Matrix m m ℝ) (E : ℕ → V × n → ℝ)
    (U : ℕ → V × m → ℝ) (k N_α : ℕ) :
    compactHorizonCost P Q E U k N_α =
      ∑ p ∈ Finset.range (N_α + 1),
        (E (k + p) ⬝ᵥ (compactWeightMatrix P *ᵥ E (k + p)) +
          U (k + p) ⬝ᵥ (compactWeightMatrix Q *ᵥ U (k + p))) := rfl

/-- Nonnegativity of `compactHorizonCost` under positive semidefinite weights $P$ and $Q$. -/
theorem compactHorizonCost_nonneg {P : Matrix n n ℝ} {Q : Matrix m m ℝ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) (E : ℕ → V × n → ℝ) (U : ℕ → V × m → ℝ)
    (k N_α : ℕ) :
    0 ≤ compactHorizonCost P Q E U k N_α := by
  have hPJ := posSemidef_compactWeightMatrix (V := V) hP
  have hQJ := posSemidef_compactWeightMatrix (V := V) hQ
  refine Finset.sum_nonneg fun p _ ↦ add_nonneg ?_ ?_
  · simpa [star_trivial] using hPJ.dotProduct_mulVec_nonneg (E (k + p))
  · simpa [star_trivial] using hQJ.dotProduct_mulVec_nonneg (U (k + p))

/-- Agentwise decomposition of `compactHorizonCost`: at each prediction step $p \in [0, N_\alpha]$,
the compact quadratic form splits as the sum over all agents $r \in V$ of the per-block error and
control quadratic forms. -/
theorem compactHorizonCost_eq_sum_agents (P : Matrix n n ℝ) (Q : Matrix m m ℝ)
    (E : ℕ → V × n → ℝ) (U : ℕ → V × m → ℝ) (k N_α : ℕ) :
    compactHorizonCost P Q E U k N_α =
      ∑ p ∈ Finset.range (N_α + 1),
        ∑ r : V,
          ((fun c ↦ E (k + p) (r, c)) ⬝ᵥ (P *ᵥ fun c ↦ E (k + p) (r, c)) +
            (fun d ↦ U (k + p) (r, d)) ⬝ᵥ (Q *ᵥ fun d ↦ U (k + p) (r, d))) := by
  rw [compactHorizonCost_def]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [dotProduct_compactWeightMatrix_mulVec, dotProduct_compactWeightMatrix_mulVec,
    ← Finset.sum_add_distrib]

/-- Under positive definite weights $P$ and $Q$, `compactHorizonCost` vanishes if and only if both
$E(k + p) = 0$ and $U(k + p) = 0$ at every prediction step $p \in [0, N_\alpha]$. -/
theorem compactHorizonCost_eq_zero_iff {P : Matrix n n ℝ} {Q : Matrix m m ℝ}
    (hP : P.PosDef) (hQ : Q.PosDef) (E : ℕ → V × n → ℝ) (U : ℕ → V × m → ℝ) (k N_α : ℕ) :
    compactHorizonCost P Q E U k N_α = 0 ↔
      ∀ p ∈ Finset.range (N_α + 1), E (k + p) = 0 ∧ U (k + p) = 0 := by
  have hPJ := posDef_compactWeightMatrix (V := V) hP
  have hQJ := posDef_compactWeightMatrix (V := V) hQ
  have hE_nn : ∀ p, 0 ≤ E (k + p) ⬝ᵥ (compactWeightMatrix P *ᵥ E (k + p)) := fun p ↦ by
    simpa [star_trivial] using hPJ.posSemidef.dotProduct_mulVec_nonneg (E (k + p))
  have hU_nn : ∀ p, 0 ≤ U (k + p) ⬝ᵥ (compactWeightMatrix Q *ᵥ U (k + p)) := fun p ↦ by
    simpa [star_trivial] using hQJ.posSemidef.dotProduct_mulVec_nonneg (U (k + p))
  rw [compactHorizonCost_def,
    Finset.sum_eq_zero_iff_of_nonneg fun p _ ↦ add_nonneg (hE_nn p) (hU_nn p)]
  refine forall₂_congr fun p _ ↦ ?_
  rw [add_eq_zero_iff_of_nonneg (hE_nn p) (hU_nn p)]
  refine and_congr ?_ ?_
  · refine ⟨fun h ↦ by_contra fun hne ↦ ?_, fun h ↦ by simp [h]⟩
    linarith [show 0 < E (k + p) ⬝ᵥ (compactWeightMatrix P *ᵥ E (k + p)) by
      simpa [star_trivial] using hPJ.dotProduct_mulVec_pos hne]
  · refine ⟨fun h ↦ by_contra fun hne ↦ ?_, fun h ↦ by simp [h]⟩
    linarith [show 0 < U (k + p) ⬝ᵥ (compactWeightMatrix Q *ᵥ U (k + p)) by
      simpa [star_trivial] using hQJ.dotProduct_mulVec_pos hne]

/-- Under positive semidefinite weights $P$ and $Q$, every individual agent's finite-horizon cost
$j_i(k)$ summed over $p \in \{1, \dots, N_\alpha\}$ (`\eqref{eq1001}`) is bounded above by the
compact horizon cost $J(k)$ summed over all agents and $p \in \{0, \dots, N_\alpha\}$
(`\eqref{eq20}`). -/
theorem agentHorizonCost_le_compactHorizonCost {P : Matrix n n ℝ} {Q : Matrix m m ℝ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) (E : ℕ → V × n → ℝ) (U : ℕ → V × m → ℝ)
    (i : V) (k N_α : ℕ) :
    agentHorizonCost P Q (fun t c ↦ E t (i, c)) (fun t d ↦ U t (i, d)) k N_α ≤
      compactHorizonCost P Q E U k N_α := by
  rw [agentHorizonCost_def, compactHorizonCost_eq_sum_agents]
  have hterm : ∀ (t : ℕ) (r : V),
      0 ≤ (fun c ↦ E t (r, c)) ⬝ᵥ (P *ᵥ fun c ↦ E t (r, c)) +
        (fun d ↦ U t (r, d)) ⬝ᵥ (Q *ᵥ fun d ↦ U t (r, d)) := fun t r ↦ by
    refine add_nonneg ?_ ?_
    · simpa [star_trivial] using hP.dotProduct_mulVec_nonneg (fun c ↦ E t (r, c))
    · simpa [star_trivial] using hQ.dotProduct_mulVec_nonneg (fun d ↦ U t (r, d))
  have hstep : ∑ p ∈ Finset.Icc 1 N_α,
      ((fun c ↦ E (k + p) (i, c)) ⬝ᵥ (P *ᵥ fun c ↦ E (k + p) (i, c)) +
        (fun d ↦ U (k + p) (i, d)) ⬝ᵥ (Q *ᵥ fun d ↦ U (k + p) (i, d))) ≤
      ∑ p ∈ Finset.Icc 1 N_α,
        ∑ r : V,
          ((fun c ↦ E (k + p) (r, c)) ⬝ᵥ (P *ᵥ fun c ↦ E (k + p) (r, c)) +
            (fun d ↦ U (k + p) (r, d)) ⬝ᵥ (Q *ᵥ fun d ↦ U (k + p) (r, d))) :=
    Finset.sum_le_sum fun p _ ↦
      Finset.single_le_sum (fun r _ ↦ hterm (k + p) r) (Finset.mem_univ i)
  refine hstep.trans (Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) (fun p _ _ ↦ ?_))
  · simp only [Finset.mem_Icc] at hp
    simp only [Finset.mem_range]
    omega
  · exact Finset.sum_nonneg fun r _ ↦ hterm (k + p) r

end HorizonCost

/-- Linear state-feedback control law $U = K E$ on the compact error state (`\eqref{eq21}`). -/
def compactFeedbackLaw [Fintype V] [Fintype n] (K : Matrix (V × m) (V × n) ℝ)
    (E : V × n → ℝ) : V × m → ℝ :=
  K *ᵥ E

theorem compactFeedbackLaw_def [Fintype V] [Fintype n] (K : Matrix (V × m) (V × n) ℝ)
    (E : V × n → ℝ) :
    compactFeedbackLaw K E = K *ᵥ E := rfl

@[simp, grind =] theorem compactFeedbackLaw_apply [Fintype V] [Fintype n]
    (K : Matrix (V × m) (V × n) ℝ) (E : V × n → ℝ) (i : V) (d : m) :
    compactFeedbackLaw K E (i, d) = (K *ᵥ E) (i, d) := rfl

@[simp, grind =] theorem compactFeedbackLaw_zero [Fintype V] [Fintype n]
    (K : Matrix (V × m) (V × n) ℝ) :
    compactFeedbackLaw K 0 = 0 :=
  Matrix.mulVec_zero K

end CompactCostAndFeedback

end Papers.arxiv_2512_03708
