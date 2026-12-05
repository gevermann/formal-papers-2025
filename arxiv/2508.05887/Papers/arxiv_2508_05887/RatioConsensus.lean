module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Apostolos I. Rikos, Nicola Bastianello,
   Themistoklis Charalambous, Karl H. Johansson, "Distributed Optimization and Learning for
   Automated Stepsize Selection with Finite Time Coordination", arXiv:2508.05887 (v1),
   https://arxiv.org/abs/2508.05887, DOI: https://doi.org/10.1109/CDC57313.2025.11312517.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.LinearAlgebra.Matrix.PerronPrimitive

/-!
# Directed Graph Topology and Asymptotic Ratio Consensus

This module formalizes Section II (Notation and Background, graph-theoretic framework) and
Section III.A (Ratio Consensus, Proposition 1) of `arXiv:2508.05887v1` on canonical `Digraph`
and `Matrix` carriers:

1. **Graph-theoretic framework and out-degree column-stochastic weight matrix**:
   For a finite loopless directed graph $\mathcal{G}_d = (\mathcal{V}, \mathcal{E})$ modeled by
   `D : Digraph V` with in-neighborhoods $\mathcal{N}_i^- = \mathrm{inNeighborSet}\ D\ i$,
   out-neighborhoods $\mathcal{N}_i^+ = \mathrm{outNeighborSet}\ D\ i$, in-degrees
   $\mathcal{D}_i^- = \mathrm{inDegree}\ D\ i$, and out-degrees
   $\mathcal{D}_i^+ = \mathrm{outDegree}\ D\ i$, we define the out-degree weight matrix
   `outDegreeWeightMatrix D` with entries $p_{ij} = \frac{1}{1 + \mathcal{D}_j^+}$ for
   $v_i \in \mathcal{N}_j^+ \cup \{v_j\}$ and $0$ otherwise. We prove that `outDegreeWeightMatrix D`
   is entrywise nonnegative, has strictly positive diagonal entries, is column-stochastic whenever
   `D` is loopless, and is irreducible and primitive whenever `D` is strongly connected.
2. **Parallel ratio-consensus iterations**:
   We formalize the two parallel linear iterations $y_i^{[t+1]} = p_{ii} y_i^{[t]} +
   \sum_{v_j \in \mathcal{N}_i^-} p_{ij} y_j^{[t]}$ (Equation (1a)) and
   $x_i^{[t+1]} = p_{ii} x_i^{[t]} + \sum_{v_j \in \mathcal{N}_i^-} p_{ij} x_j^{[t]}$
   (Equation (1b)) with $x^{[0]} = \mathbf{1}$, proving their equivalence to matrix-vector
   power iterations $y^{[t]} = P^t y^{[0]}$ and $x^{[t]} = P^t \mathbf{1}$, conservation of the
   network sum $\sum_{i \in \mathcal{V}} y_i^{[t]} = \sum_{i \in \mathcal{V}} y_i^{[0]}$, and strict
   positivity $x_i^{[t]} > 0$ at every node and time step.
3. **Asymptotic ratio consensus (Proposition 1)**:
   For any primitive column-stochastic weight matrix $P$ on a nonempty finite vertex set
   $\mathcal{V}$ (and in particular for `outDegreeWeightMatrix D` on any strongly connected
   loopless digraph), we prove that $P^t \to \pi \mathbf{1}^\top$ where $\pi$ is the unique
   strictly positive right Perron $1$-eigenvector of $P$ summing to $1$, that
   $\lim_{t \to \infty} y_i^{[t]} = \pi_i \sum_{j \in \mathcal{V}} y_j^{[0]}$ and
   $\lim_{t \to \infty} x_i^{[t]} = \pi_i |\mathcal{V}|$, and that the ratio
   $\mu_i^{[t]} = y_i^{[t]} / x_i^{[t]}$ converges to the exact network average
   $\frac{1}{|\mathcal{V}|} \sum_{j \in \mathcal{V}} y_j^{[0]}$ for every $v_i \in \mathcal{V}$.

## Main declarations

- `Papers.«arxiv-2508.05887».ConformsToDigraph`,
  `Papers.«arxiv-2508.05887».outDegreeWeightMatrix`,
  `Papers.«arxiv-2508.05887».outDegreeWeightMatrix_mem_colStochastic`,
  `Papers.«arxiv-2508.05887».isIrreducible_outDegreeWeightMatrix`,
  `Papers.«arxiv-2508.05887».isPrimitive_outDegreeWeightMatrix`
- `Papers.«arxiv-2508.05887».ratioConsensusY`,
  `Papers.«arxiv-2508.05887».ratioConsensusX`,
  `Papers.«arxiv-2508.05887».ratioConsensusMu`,
  `Papers.«arxiv-2508.05887».ratioConsensusY_succ_eq_inNeighbor_sum`,
  `Papers.«arxiv-2508.05887».ratioConsensusX_succ_eq_inNeighbor_sum`,
  `Papers.«arxiv-2508.05887».ratioConsensusX_pos`
- `Papers.«arxiv-2508.05887».existsUnique_rightStationaryVec_of_isPrimitive_colStochastic`,
  `Papers.«arxiv-2508.05887».rightStationaryVec`,
  `Papers.«arxiv-2508.05887».tendsto_pow_of_isPrimitive_colStochastic`,
  `Papers.«arxiv-2508.05887».tendsto_ratioConsensusY_of_isPrimitive_colStochastic`,
  `Papers.«arxiv-2508.05887».tendsto_ratioConsensusX_of_isPrimitive_colStochastic`,
  `Papers.«arxiv-2508.05887».tendsto_ratioConsensusMu_of_isPrimitive_colStochastic`,
  `Papers.«arxiv-2508.05887».tendsto_ratioConsensusMu_outDegreeWeightMatrix`

## Source correspondence

- `main_old7_UPLOAD_Arxiv.tex` (`arXiv:2508.05887v1`):
  - Section II (lines 239–248): graph-theoretic framework on `Digraph V`,
    `Digraph.inNeighborSet`, `Digraph.outNeighborSet`, `Digraph.inDegree`, `Digraph.outDegree`,
    `Digraph.IsLoopless`, `Digraph.IsStronglyConnected`.
  - Section III.A, Equations (1a)–(1b) (lines 272–278): `outDegreeWeightMatrix`,
    `ratioConsensusY`, `ratioConsensusX`, `ratioConsensusMu`,
    `ratioConsensusY_succ_eq_inNeighbor_sum`, `ratioConsensusX_succ_eq_inNeighbor_sum`.
  - Section III.A, Proposition 1 (lines 268–287):
    `tendsto_ratioConsensusMu_of_isPrimitive_colStochastic`,
    `tendsto_ratioConsensusMu_outDegreeWeightMatrix`.
-/

@[expose] public section

namespace Papers.arxiv_2508_05887

open Filter Finset Matrix Relation
open scoped Matrix Topology

/-! ### 1. Graph-Conforming Weight Matrices and Out-Degree Column-Stochastic Weights -/

section OutDegreeWeights

variable {V : Type*}

/-- A weight matrix $P \in \mathbb{R}^{V \times V}$ conforms to the topology of a directed graph
`D : Digraph V` if every off-diagonal nonzero entry $p_{ij} \ne 0$ ($i \ne j$) corresponds to an
incoming link $j \to i$ (`D.Adj j i`, i.e., $v_j \in \mathcal{N}_i^-$). -/
def ConformsToDigraph (D : Digraph V) (P : Matrix V V ℝ) : Prop :=
  ∀ i j : V, i ≠ j → ¬ D.Adj j i → P i j = 0

/-- Definitional unfolding of `ConformsToDigraph`. -/
lemma conformsToDigraph_def (D : Digraph V) (P : Matrix V V ℝ) :
    ConformsToDigraph D P = ∀ i j : V, i ≠ j → ¬ D.Adj j i → P i j = 0 := rfl

/-- Characterization of `ConformsToDigraph`. -/
@[simp, grind =] theorem conformsToDigraph_iff {D : Digraph V} {P : Matrix V V ℝ} :
    ConformsToDigraph D P ↔ ∀ i j : V, i ≠ j → ¬ D.Adj j i → P i j = 0 := .rfl

variable [Fintype V] [DecidableEq V]

/-- The out-degree column-stochastic weight matrix $P = [p_{ij}]$ of Proposition 1
(`arXiv:2508.05887v1`, Equation (1)), defined by $p_{ij} = \frac{1}{1 + \mathcal{D}_j^+}$ when
$v_i \in \mathcal{N}_j^+ \cup \{v_j\}$ (i.e., $i = j$ or `D.Adj j i`) and $0$ otherwise. -/
noncomputable def outDegreeWeightMatrix (D : Digraph V) : Matrix V V ℝ :=
  fun i j ↦ by
    classical
    exact if i = j ∨ D.Adj j i then 1 / (1 + (D.outDegree j : ℝ)) else 0

/-- Definitional unfolding of `outDegreeWeightMatrix`. -/
lemma outDegreeWeightMatrix_def (D : Digraph V) :
    outDegreeWeightMatrix D = fun i j ↦ by
      classical
      exact if i = j ∨ D.Adj j i then 1 / (1 + (D.outDegree j : ℝ)) else 0 := rfl

/-- Evaluation of `outDegreeWeightMatrix D` at `(i, j)`. -/
theorem outDegreeWeightMatrix_apply (D : Digraph V) [DecidableRel D.Adj] (i j : V) :
    outDegreeWeightMatrix D i j =
      if i = j ∨ D.Adj j i then 1 / (1 + (D.outDegree j : ℝ)) else 0 := by
  simp only [outDegreeWeightMatrix]
  congr 1

/-- Every diagonal entry of `outDegreeWeightMatrix D` equals $\frac{1}{1 + \mathcal{D}_i^+}$. -/
@[simp, grind =] theorem outDegreeWeightMatrix_diag (D : Digraph V) (i : V) :
    outDegreeWeightMatrix D i i = 1 / (1 + (D.outDegree i : ℝ)) := by
  simp [outDegreeWeightMatrix]

/-- Every diagonal entry of `outDegreeWeightMatrix D` is strictly positive. -/
theorem outDegreeWeightMatrix_diag_pos (D : Digraph V) (i : V) :
    0 < outDegreeWeightMatrix D i i := by
  rw [outDegreeWeightMatrix_diag]
  positivity

/-- For any directed edge `D.Adj j i` ($v_i \in \mathcal{N}_j^+$), the weight $p_{ij}$ equals
$\frac{1}{1 + \mathcal{D}_j^+}$ and is strictly positive. -/
theorem outDegreeWeightMatrix_of_adj {D : Digraph V} {i j : V} (h : D.Adj j i) :
    outDegreeWeightMatrix D i j = 1 / (1 + (D.outDegree j : ℝ)) := by
  simp [outDegreeWeightMatrix, h]

/-- For any directed edge `D.Adj j i`, $p_{ij} > 0$. -/
theorem outDegreeWeightMatrix_pos_of_adj {D : Digraph V} {i j : V} (h : D.Adj j i) :
    0 < outDegreeWeightMatrix D i j := by
  rw [outDegreeWeightMatrix_of_adj h]
  positivity

/-- Every entry of `outDegreeWeightMatrix D` is nonnegative. -/
theorem outDegreeWeightMatrix_nonneg (D : Digraph V) (i j : V) :
    0 ≤ outDegreeWeightMatrix D i j := by
  dsimp only [outDegreeWeightMatrix]
  split_ifs
  · positivity
  · exact le_rfl

/-- `outDegreeWeightMatrix D` conforms to the topology of `D`. -/
theorem conformsToDigraph_outDegreeWeightMatrix (D : Digraph V) :
    ConformsToDigraph D (outDegreeWeightMatrix D) := by
  intro i j hij hadj
  simp [outDegreeWeightMatrix, hij, hadj]

/-- For any loopless digraph `D`, each column of `outDegreeWeightMatrix D` sums to $1$. -/
theorem sum_col_outDegreeWeightMatrix {D : Digraph V} (hloop : D.IsLoopless) (j : V) :
    ∑ i : V, outDegreeWeightMatrix D i j = 1 := by
  classical
  have h1 : (1 : ℝ) + (D.outDegree j : ℝ) ≠ 0 := by positivity
  let S : Finset V := univ.filter fun i ↦ D.Adj j i
  have hjS : j ∉ S := by
    simp [S, hloop.not_adj_self j]
  have hcardS : S.card = D.outDegree j := (D.outDegree_eq_card_filter j).symm
  have hfilter : (univ.filter fun i ↦ i = j ∨ D.Adj j i) = insert j S := by
    ext i
    simp [S]
  have hsum_eq : ∑ i : V, outDegreeWeightMatrix D i j =
      ∑ i ∈ univ.filter (fun i ↦ i = j ∨ D.Adj j i), (1 / (1 + (D.outDegree j : ℝ))) := by
    rw [sum_filter]
    refine sum_congr rfl fun i _ ↦ ?_
    exact outDegreeWeightMatrix_apply D i j
  calc ∑ i : V, outDegreeWeightMatrix D i j
      = ∑ i ∈ univ.filter (fun i ↦ i = j ∨ D.Adj j i), (1 / (1 + (D.outDegree j : ℝ))) := hsum_eq
    _ = ((insert j S).card : ℝ) * (1 / (1 + (D.outDegree j : ℝ))) := by
          rw [hfilter, sum_const, nsmul_eq_mul]
    _ = (1 + (D.outDegree j : ℝ)) * (1 / (1 + (D.outDegree j : ℝ))) := by
          rw [card_insert_of_notMem hjS, hcardS, Nat.cast_add, Nat.cast_one, add_comm]
    _ = 1 := mul_one_div_cancel h1

/-- For any loopless digraph `D`, `outDegreeWeightMatrix D` is column-stochastic. -/
theorem outDegreeWeightMatrix_mem_colStochastic {D : Digraph V} (hloop : D.IsLoopless) :
    outDegreeWeightMatrix D ∈ colStochastic ℝ V := by
  rw [mem_colStochastic_iff_sum]
  exact ⟨outDegreeWeightMatrix_nonneg D, sum_col_outDegreeWeightMatrix hloop⟩

/-- The transpose of `outDegreeWeightMatrix D` is row-stochastic when `D` is loopless. -/
theorem transpose_outDegreeWeightMatrix_mem_rowStochastic {D : Digraph V} (hloop : D.IsLoopless) :
    (outDegreeWeightMatrix D)ᵀ ∈ rowStochastic ℝ V :=
  transpose_mem_rowStochastic_iff_mem_colStochastic.mpr
    (outDegreeWeightMatrix_mem_colStochastic hloop)

/-- If `D` is strongly connected, then `outDegreeWeightMatrix D` is an irreducible matrix. -/
theorem isIrreducible_outDegreeWeightMatrix {D : Digraph V} (hsc : D.IsStronglyConnected) :
    (outDegreeWeightMatrix D).IsIrreducible := by
  rw [isIrreducible_iff_isStronglyConnected_and_exists_pos (outDegreeWeightMatrix_nonneg D)]
  refine ⟨?_, fun i ↦ ⟨i, outDegreeWeightMatrix_diag_pos D i⟩⟩
  have hrev : D.reverse.IsStronglyConnected := Digraph.isStronglyConnected_reverse_iff.mpr hsc
  refine hrev.mono fun i j hadj ↦ ?_
  exact outDegreeWeightMatrix_pos_of_adj hadj

/-- On a nonempty finite vertex set, if `D` is strongly connected, then `outDegreeWeightMatrix D`
is primitive. -/
theorem isPrimitive_outDegreeWeightMatrix [Nonempty V] {D : Digraph V}
    (hsc : D.IsStronglyConnected) : (outDegreeWeightMatrix D).IsPrimitive := by
  obtain ⟨i₀⟩ := ‹Nonempty V›
  exact isPrimitive_of_isIrreducible_of_pos_diag (isIrreducible_outDegreeWeightMatrix hsc)
    ⟨i₀, outDegreeWeightMatrix_diag_pos D i₀⟩

end OutDegreeWeights

/-! ### 2. Parallel Ratio-Consensus Dynamics (Equations (1a)–(1b)) -/

section RatioConsensusIterations

variable {V : Type*} [Fintype V]

/-- For any matrix $P$ conforming to a loopless digraph `D`, the matrix-vector product
$(P w)_i$ decomposes into the self-weight term plus the in-neighbor sum
$p_{ii} w_i + \sum_{v_j \in \mathcal{N}_i^-} p_{ij} w_j$ of Equations (1a)–(1b). -/
theorem mulVec_eq_diag_add_inNeighbor_sum {D : Digraph V} (hloop : D.IsLoopless)
    {P : Matrix V V ℝ} (hP : ConformsToDigraph D P) [DecidableRel D.Adj] (w : V → ℝ) (i : V) :
    (P *ᵥ w) i =
      P i i * w i + ∑ j ∈ univ.filter (fun j ↦ D.Adj j i), P i j * w j := by
  classical
  rw [mulVec, dotProduct, ← add_sum_erase univ _ (mem_univ i)]
  congr 1
  have hsub : univ.filter (fun j ↦ D.Adj j i) ⊆ univ.erase i := by
    intro j hj
    rw [mem_filter] at hj
    exact mem_erase.mpr ⟨hloop.ne_of_adj hj.2, mem_univ j⟩
  refine (sum_subset hsub fun j hj hnot ↦ ?_).symm
  rw [mem_erase] at hj
  rw [mem_filter, not_and] at hnot
  rw [hP i j hj.1.symm (hnot hj.2), zero_mul]

variable [DecidableEq V]

/-- The numerator iteration $y^{[t]} = P^t y^{[0]}$ of ratio consensus (Equation (1a)). -/
def ratioConsensusY (P : Matrix V V ℝ) (y0 : V → ℝ) (t : ℕ) : V → ℝ :=
  (P ^ t) *ᵥ y0

/-- Definitional unfolding of `ratioConsensusY`. -/
lemma ratioConsensusY_def (P : Matrix V V ℝ) (y0 : V → ℝ) (t : ℕ) :
    ratioConsensusY P y0 t = (P ^ t) *ᵥ y0 := rfl

/-- At $t = 0$, $y^{[0]}$ equals the initial state `y0`. -/
@[simp, grind =] theorem ratioConsensusY_zero (P : Matrix V V ℝ) (y0 : V → ℝ) :
    ratioConsensusY P y0 0 = y0 := by
  simp [ratioConsensusY]

/-- One step of the numerator iteration satisfies $y^{[t+1]} = P y^{[t]}$. -/
@[simp] theorem ratioConsensusY_succ (P : Matrix V V ℝ) (y0 : V → ℝ) (t : ℕ) :
    ratioConsensusY P y0 (t + 1) = P *ᵥ ratioConsensusY P y0 t := by
  rw [ratioConsensusY, pow_succ', ← mulVec_mulVec, ratioConsensusY]

/-- Componentwise distributed update law for $y_i^{[t+1]}$ (Equation (1a)). -/
theorem ratioConsensusY_succ_eq_inNeighbor_sum {D : Digraph V} (hloop : D.IsLoopless)
    {P : Matrix V V ℝ} (hP : ConformsToDigraph D P) [DecidableRel D.Adj]
    (y0 : V → ℝ) (t : ℕ) (i : V) :
    ratioConsensusY P y0 (t + 1) i =
      P i i * ratioConsensusY P y0 t i +
        ∑ j ∈ univ.filter (fun j ↦ D.Adj j i), P i j * ratioConsensusY P y0 t j := by
  rw [ratioConsensusY_succ, mulVec_eq_diag_add_inNeighbor_sum hloop hP]

/-- For a column-stochastic matrix $P$, the total network sum $\sum_{i \in V} y_i^{[t]}$ is
conserved for all $t \in \mathbb{N}$. -/
theorem sum_ratioConsensusY {P : Matrix V V ℝ} (hP : P ∈ colStochastic ℝ V)
    (y0 : V → ℝ) (t : ℕ) :
    ∑ i : V, ratioConsensusY P y0 t i = ∑ i : V, y0 i := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [ratioConsensusY_succ, sum_mulVec_of_mem_colStochastic hP, ih]

/-- The denominator iteration $x^{[t]} = P^t \mathbf{1}$ of ratio consensus (Equation (1b)) with
initial condition $x_i^{[0]} = 1$. -/
def ratioConsensusX (P : Matrix V V ℝ) (t : ℕ) : V → ℝ :=
  (P ^ t) *ᵥ fun _ ↦ 1

/-- Definitional unfolding of `ratioConsensusX`. -/
lemma ratioConsensusX_def (P : Matrix V V ℝ) (t : ℕ) :
    ratioConsensusX P t = (P ^ t) *ᵥ fun _ ↦ 1 := rfl

/-- `ratioConsensusX P` is `ratioConsensusY P` initialized at $\mathbf{1}$. -/
theorem ratioConsensusX_eq_ratioConsensusY (P : Matrix V V ℝ) (t : ℕ) :
    ratioConsensusX P t = ratioConsensusY P (fun _ ↦ 1) t := rfl

/-- At $t = 0$, $x_i^{[0]} = 1$ for all $i \in V$. -/
@[simp, grind =] theorem ratioConsensusX_zero (P : Matrix V V ℝ) (i : V) :
    ratioConsensusX P 0 i = 1 := by
  simp [ratioConsensusX]

/-- One step of the denominator iteration satisfies $x^{[t+1]} = P x^{[t]}$. -/
@[simp] theorem ratioConsensusX_succ (P : Matrix V V ℝ) (t : ℕ) :
    ratioConsensusX P (t + 1) = P *ᵥ ratioConsensusX P t := by
  rw [ratioConsensusX, pow_succ', ← mulVec_mulVec, ratioConsensusX]

/-- Componentwise distributed update law for $x_i^{[t+1]}$ (Equation (1b)). -/
theorem ratioConsensusX_succ_eq_inNeighbor_sum {D : Digraph V} (hloop : D.IsLoopless)
    {P : Matrix V V ℝ} (hP : ConformsToDigraph D P) [DecidableRel D.Adj] (t : ℕ) (i : V) :
    ratioConsensusX P (t + 1) i =
      P i i * ratioConsensusX P t i +
        ∑ j ∈ univ.filter (fun j ↦ D.Adj j i), P i j * ratioConsensusX P t j :=
  ratioConsensusY_succ_eq_inNeighbor_sum hloop hP (fun _ ↦ 1) t i

/-- If $P$ is entrywise nonnegative and every row of $P$ has a positive entry (in particular, if
$P$ is irreducible or has positive diagonal entries), then $x_i^{[t]} > 0$ for all
$t \in \mathbb{N}$ and $i \in V$. -/
theorem ratioConsensusX_pos_of_row_pos {P : Matrix V V ℝ} (hnonneg : ∀ i j, 0 ≤ P i j)
    (hrow : ∀ i, ∃ j, 0 < P i j) (t : ℕ) (i : V) :
    0 < ratioConsensusX P t i := by
  induction t generalizing i with
  | zero => simp
  | succ t ih =>
    rw [ratioConsensusX_succ, mulVec, dotProduct]
    obtain ⟨j, hj⟩ := hrow i
    exact sum_pos' (fun k _ ↦ mul_nonneg (hnonneg i k) (ih k).le)
      ⟨j, mem_univ j, mul_pos hj (ih j)⟩

/-- For any irreducible matrix $P$, $x_i^{[t]} > 0$ for all $t \in \mathbb{N}$ and $i \in V$. -/
theorem ratioConsensusX_pos {P : Matrix V V ℝ} (hirr : P.IsIrreducible) (t : ℕ) (i : V) :
    0 < ratioConsensusX P t i :=
  ratioConsensusX_pos_of_row_pos hirr.nonneg
    ((isIrreducible_iff_isStronglyConnected_and_exists_pos hirr.nonneg).mp hirr).2 t i

/-- The ratio consensus estimate $\mu_i^{[t]} = y_i^{[t]} / x_i^{[t]}$ at node $i$ and step $t$. -/
noncomputable def ratioConsensusMu (P : Matrix V V ℝ) (y0 : V → ℝ) (t : ℕ) (i : V) : ℝ :=
  ratioConsensusY P y0 t i / ratioConsensusX P t i

/-- Definitional unfolding of `ratioConsensusMu`. -/
lemma ratioConsensusMu_def (P : Matrix V V ℝ) (y0 : V → ℝ) (t : ℕ) (i : V) :
    ratioConsensusMu P y0 t i = ratioConsensusY P y0 t i / ratioConsensusX P t i := rfl

/-- Evaluation of `ratioConsensusMu`. -/
@[simp, grind =] theorem ratioConsensusMu_apply (P : Matrix V V ℝ) (y0 : V → ℝ) (t : ℕ) (i : V) :
    ratioConsensusMu P y0 t i = ratioConsensusY P y0 t i / ratioConsensusX P t i := rfl

end RatioConsensusIterations

/-! ### 3. Asymptotic Ratio Consensus (Proposition 1) -/

section AsymptoticRatioConsensus

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

/-- Every primitive column-stochastic matrix $P$ on a nonempty finite vertex set $V$ has a unique
strictly positive right stationary probability vector $\pi : V \to \mathbb{R}$ satisfying
$\forall i, 0 < \pi_i$, $\sum_{i \in V} \pi_i = 1$, and $P \pi = \pi$. -/
theorem existsUnique_rightStationaryVec_of_isPrimitive_colStochastic {P : Matrix V V ℝ}
    (hcol : P ∈ colStochastic ℝ V) (hprim : P.IsPrimitive) :
    ∃! π : V → ℝ, (∀ i, 0 < π i) ∧ (∑ i, π i = 1) ∧ P *ᵥ π = π := by
  have hrow : Pᵀ ∈ rowStochastic ℝ V :=
    transpose_mem_rowStochastic_iff_mem_colStochastic.mpr hcol
  have hirrT : Pᵀ.IsIrreducible := (IsPrimitive.transpose hprim).isIrreducible
  simpa [vecMul_transpose] using
    existsUnique_stationaryVec_of_isIrreducible_rowStochastic hrow hirrT

/-- The unique strictly positive right stationary probability vector $\pi$ of a primitive
column-stochastic matrix $P$. -/
noncomputable def rightStationaryVec {P : Matrix V V ℝ} (hcol : P ∈ colStochastic ℝ V)
    (hprim : P.IsPrimitive) : V → ℝ :=
  (existsUnique_rightStationaryVec_of_isPrimitive_colStochastic hcol hprim).choose

/-- Each coordinate of `rightStationaryVec hcol hprim` is strictly positive. -/
theorem rightStationaryVec_pos {P : Matrix V V ℝ} (hcol : P ∈ colStochastic ℝ V)
    (hprim : P.IsPrimitive) (i : V) :
    0 < rightStationaryVec hcol hprim i :=
  (existsUnique_rightStationaryVec_of_isPrimitive_colStochastic hcol hprim).choose_spec.1.1 i

/-- The coordinates of `rightStationaryVec hcol hprim` sum to $1$. -/
@[simp] theorem sum_rightStationaryVec {P : Matrix V V ℝ} (hcol : P ∈ colStochastic ℝ V)
    (hprim : P.IsPrimitive) :
    ∑ i : V, rightStationaryVec hcol hprim i = 1 :=
  (existsUnique_rightStationaryVec_of_isPrimitive_colStochastic hcol hprim).choose_spec.1.2.1

/-- `rightStationaryVec hcol hprim` is a right $1$-eigenvector of $P$. -/
@[simp] theorem mulVec_rightStationaryVec {P : Matrix V V ℝ} (hcol : P ∈ colStochastic ℝ V)
    (hprim : P.IsPrimitive) :
    P *ᵥ rightStationaryVec hcol hprim = rightStationaryVec hcol hprim :=
  (existsUnique_rightStationaryVec_of_isPrimitive_colStochastic hcol hprim).choose_spec.1.2.2

/-- Powers of a primitive column-stochastic matrix $P$ converge to the rank-one matrix
$\pi \mathbf{1}^\top = \mathrm{vecMulVec}\ \pi\ \mathbf{1}$. -/
theorem tendsto_pow_of_isPrimitive_colStochastic {P : Matrix V V ℝ}
    (hcol : P ∈ colStochastic ℝ V) (hprim : P.IsPrimitive) :
    Tendsto (fun t : ℕ ↦ P ^ t) atTop
      (𝓝 (vecMulVec (rightStationaryVec hcol hprim) (fun _ ↦ (1 : ℝ)))) := by
  have hrow : Pᵀ ∈ rowStochastic ℝ V :=
    transpose_mem_rowStochastic_iff_mem_colStochastic.mpr hcol
  have hprimT : Pᵀ.IsPrimitive := IsPrimitive.transpose hprim
  have ⟨hirrT, hperT⟩ := isPrimitive_iff_isIrreducible_and_matrixPeriod_eq_one.mp hprimT
  have hπA : rightStationaryVec hcol hprim ᵥ* Pᵀ = rightStationaryVec hcol hprim := by
    rw [vecMul_transpose, mulVec_rightStationaryVec]
  have hlimT := tendsto_pow_of_isIrreducible_rowStochastic_of_matrixPeriod_eq_one
    hrow hirrT hperT (rightStationaryVec_pos hcol hprim) (sum_rightStationaryVec hcol hprim) hπA
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  have hij := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlimT j)) i
  simpa [← transpose_pow, transpose_apply, vecMulVec_apply, mul_comm] using hij

/-- As $t \to \infty$, the numerator state $y_i^{[t]}$ at node $v_i$ converges to
$\pi_i \sum_{j \in \mathcal{V}} y_j^{[0]}$. -/
theorem tendsto_ratioConsensusY_of_isPrimitive_colStochastic {P : Matrix V V ℝ}
    (hcol : P ∈ colStochastic ℝ V) (hprim : P.IsPrimitive) (y0 : V → ℝ) (i : V) :
    Tendsto (fun t : ℕ ↦ ratioConsensusY P y0 t i) atTop
      (𝓝 (rightStationaryVec hcol hprim i * ∑ j : V, y0 j)) := by
  have hlim := tendsto_pow_of_isPrimitive_colStochastic hcol hprim
  have hcont : Continuous fun M : Matrix V V ℝ ↦ ∑ j : V, M i j * y0 j :=
    continuous_finsetSum _ fun j _ ↦
      Continuous.mul ((continuous_apply j).comp (continuous_apply i)) continuous_const
  have hsum := (hcont.tendsto (vecMulVec (rightStationaryVec hcol hprim) (fun _ ↦ (1 : ℝ)))).comp
    hlim
  simpa [Function.comp_def, ratioConsensusY, mulVec, dotProduct, vecMulVec_apply, ← mul_sum]
    using hsum

/-- As $t \to \infty$, the denominator state $x_i^{[t]}$ at node $v_i$ converges to
$\pi_i |\mathcal{V}|$. -/
theorem tendsto_ratioConsensusX_of_isPrimitive_colStochastic {P : Matrix V V ℝ}
    (hcol : P ∈ colStochastic ℝ V) (hprim : P.IsPrimitive) (i : V) :
    Tendsto (fun t : ℕ ↦ ratioConsensusX P t i) atTop
      (𝓝 (rightStationaryVec hcol hprim i * (Fintype.card V : ℝ))) := by
  simpa [ratioConsensusX_eq_ratioConsensusY] using
    tendsto_ratioConsensusY_of_isPrimitive_colStochastic hcol hprim (fun _ ↦ 1) i

/-- **Proposition 1 (General Primitive Column-Stochastic Ratio Consensus)**:
For any primitive column-stochastic weight matrix $P$ on a nonempty finite vertex set $V$ and any
initial node states $y^{[0]} : V \to \mathbb{R}$, the ratio $\mu_i^{[t]} = y_i^{[t]} / x_i^{[t]}$
at every node $v_i \in V$ converges as $t \to \infty$ to the exact average
$\frac{\sum_{j \in V} y_j^{[0]}}{|V|}$. -/
theorem tendsto_ratioConsensusMu_of_isPrimitive_colStochastic {P : Matrix V V ℝ}
    (hcol : P ∈ colStochastic ℝ V) (hprim : P.IsPrimitive) (y0 : V → ℝ) (i : V) :
    Tendsto (fun t : ℕ ↦ ratioConsensusMu P y0 t i) atTop
      (𝓝 ((∑ j : V, y0 j) / (Fintype.card V : ℝ))) := by
  have hy := tendsto_ratioConsensusY_of_isPrimitive_colStochastic hcol hprim y0 i
  have hx := tendsto_ratioConsensusX_of_isPrimitive_colStochastic hcol hprim i
  have hπ : rightStationaryVec hcol hprim i ≠ 0 := (rightStationaryVec_pos hcol hprim i).ne'
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hdenom : rightStationaryVec hcol hprim i * (Fintype.card V : ℝ) ≠ 0 :=
    mul_ne_zero hπ hcard
  have hdiv := hy.div hx hdenom
  rwa [mul_div_mul_left _ _ hπ] at hdiv

/-- **Proposition 1 (Out-Degree Ratio Consensus on Strongly Connected Digraphs)**:
On any strongly connected loopless directed graph $\mathcal{G}_d = (\mathcal{V}, \mathcal{E})$
with out-degree weights $p_{ij} = \frac{1}{1 + \mathcal{D}_j^+}$ for
$v_i \in \mathcal{N}_j^+ \cup \{v_j\}$ (`outDegreeWeightMatrix D`) and initial condition
$x_i^{[0]} = 1$, the ratio consensus iteration asymptotically solves the average consensus problem:
$\lim_{t \to \infty} \mu_i^{[t]} = \frac{\sum_{v_j \in \mathcal{V}} y_j^{[0]}}{|\mathcal{V}|}$ for
every $v_i \in \mathcal{V}$. -/
theorem tendsto_ratioConsensusMu_outDegreeWeightMatrix {D : Digraph V}
    (hloop : D.IsLoopless) (hsc : D.IsStronglyConnected) (y0 : V → ℝ) (i : V) :
    Tendsto (fun t : ℕ ↦ ratioConsensusMu (outDegreeWeightMatrix D) y0 t i) atTop
      (𝓝 ((∑ j : V, y0 j) / (Fintype.card V : ℝ))) :=
  tendsto_ratioConsensusMu_of_isPrimitive_colStochastic
    (outDegreeWeightMatrix_mem_colStochastic hloop)
    (isPrimitive_outDegreeWeightMatrix hsc) y0 i

end AsymptoticRatioConsensus

end Papers.arxiv_2508_05887
