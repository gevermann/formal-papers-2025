module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadreza Doostmohammadian, Mohammad
   Pirani, "On the Design of Resilient Distributed Single Time-Scale Estimators: A
   Graph-Theoretic Approach", arXiv:2505.01757 (v1), https://arxiv.org/abs/2505.01757. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Papers.arxiv_2505_01757.LinObservability
public import Papers.arxiv_2505_01757.StructuralObservability

import PaperLib.Optimization.Control.Riccati.InfiniteHorizon

/-!
# Single Time-Scale Distributed Estimator and Kronecker Error Dynamics

This module formalizes the single time-scale distributed estimation protocol, row-stochastic
consensus matrices, local and Kronecker-product error dynamics, and unconstrained-gain
stabilizability under Kalman observability from Section 3.1 of `arXiv:2505.01757v1`. The
identification with `Matrix.metropolisHastings` lives in
`Papers.arxiv_2505_01757.MetropolisBridge`, and Kronecker structural observability plus Lemma 2
counterexamples/refutations live in
`Papers.arxiv_2505_01757.KroneckerObservability` and
`Papers.arxiv_2505_01757.LemmaTwoRefutation`.

## Source correspondence

Correspondence with `link-rev3.tex` (`arXiv:2505.01757v1`):

* Equations (5)–(6) (`eq_p`, `eq_m`, `link-rev3.tex:208-212`): a-priori consensus prediction
  `aprioriEstimate` and a-posteriori innovation update `aposterioriEstimate` / `estimatorStep`.
* Footnote 2 (`link-rev3.tex:213-220`): uniform averaging matrix `uniformConsensusMatrix` and
  Metropolis–Hastings matrix `metropolisHastingsMatrix`, both proved row-stochastic
  (`Matrix.rowStochastic ℝ m`) with support and influence digraph characterizations
  (`supportDigraph_uniformConsensusMatrix`, `influenceDigraph_uniformConsensusMatrix`,
  `metropolisHastingsMatrix_diag_pos`, `supportDigraph_metropolisHastingsMatrix`,
  `influenceDigraph_metropolisHastingsMatrix`) and symmetry under symmetric sensor graphs
  (`isSymm_metropolisHastingsMatrix_of_isSymmetric`).
* Equations (7)–(8) (`eq_err_semi`, `eq_err_i`, `link-rev3.tex:225-251`): local error recurrence
  `local_error_dynamics_eq_eight` using row-stochasticity (`sum_smul_of_mem_rowStochastic`).
* Equation (9) (`eq_err1`, `link-rev3.tex:252-266`): stacked Kronecker error dynamics
  `global_error_dynamics_eq_nine` with transition matrix `errorTransitionMatrix`, block-diagonal
  gain `blockDiag K_loc` (defined transparently via Mathlib's `Matrix.blockDiagonal`), and
  `sharedMeasurementMatrix C_loc` (with sensed vertices characterized in
  `sensedVertices_sharedMeasurementMatrix`).
* Lemma 2 (`lem_sc`, `link-rev3.tex:273-278`), unconstrained-gain stabilizability portion:
  `schurStabilizable_unconstrainedGain_of_isObservable` conditional on genuine Kalman
  observability `IsObservable (W ⊗ₖ A) (sharedMeasurementMatrix C_loc)` and invertibility
  `IsUnit (W ⊗ₖ A).det` (see `KroneckerObservability` and `LemmaTwoRefutation` for Kronecker
  structural observability and the Lemma 2 refutations).

## Source notes

* Equations (7)–(8) (`eq_err_semi`, `eq_err_i`, `link-rev3.tex:230, 236, 240-241, 250`): the
  source writes `x̂_i` instead of `x̂_j` in the neighbor consensus sums (`:230, :236, :241`) and
  writes `C_i ζ_i(k)` (and omits `C_iᵀ` at `:240`) instead of `C_iᵀ ζ_i(k)` in `η_i(k)` (`:250`).
  Repaired in `localErrorNoise` and `local_error_dynamics_eq_eight`.
* Lemma 2 (`lem_sc`, `link-rev3.tex:273-278`): `schurStabilizable_unconstrainedGain_of_isObservable`
  yields only an unconstrained `(m × n) × (m × n)` gain `K` under genuine Kalman observability;
  Kronecker structural observability and the refutations showing failure for block-diagonal gains
  `blockDiag K_loc` live in `KroneckerObservability` and `LemmaTwoRefutation`.
-/

public section

namespace Papers.arxiv_2505_01757

open Matrix
open scoped Kronecker

variable {m n p : Type*}

section EstimatorProtocol

variable [Fintype m] [Fintype n]

/-- A-priori state prediction at sensor `i` via single-step consensus fusion of neighbor
a-posteriori estimates: `x̂_i(k | k - 1) = ∑ j, W_{ij} A x̂_j(k - 1 | k - 1)`. -/
def aprioriEstimate (W : Matrix m m ℝ) (A : Matrix n n ℝ) (x_hat : m → n → ℝ) (i : m) : n → ℝ :=
  ∑ j : m, W i j • (A *ᵥ x_hat j)

lemma aprioriEstimate_def (W : Matrix m m ℝ) (A : Matrix n n ℝ) (x_hat : m → n → ℝ) (i : m) :
    aprioriEstimate W A x_hat i = ∑ j : m, W i j • (A *ᵥ x_hat j) := by
  rw [aprioriEstimate]

@[simp]
theorem aprioriEstimate_apply (W : Matrix m m ℝ) (A : Matrix n n ℝ) (x_hat : m → n → ℝ)
    (i : m) (v : n) :
    aprioriEstimate W A x_hat i v = ∑ j : m, W i j * (A *ᵥ x_hat j) v := by
  simp [aprioriEstimate]

variable [Fintype p]

/-- A-posteriori state estimate at sensor `i` via local measurement innovation update:
`x̂_i(k | k) = x̂_i(k | k - 1) + K_i C_iᵀ (y_i(k) - C_i x̂_i(k | k - 1))`. -/
def aposterioriEstimate (C_i : Matrix p n ℝ) (K_i : Matrix n n ℝ) (x_pred : n → ℝ)
    (y_i : p → ℝ) : n → ℝ :=
  x_pred + K_i *ᵥ (C_iᵀ *ᵥ (y_i - C_i *ᵥ x_pred))

lemma aposterioriEstimate_def (C_i : Matrix p n ℝ) (K_i : Matrix n n ℝ) (x_pred : n → ℝ)
    (y_i : p → ℝ) :
    aposterioriEstimate C_i K_i x_pred y_i =
      x_pred + K_i *ᵥ (C_iᵀ *ᵥ (y_i - C_i *ᵥ x_pred)) := by
  rw [aposterioriEstimate]

@[simp]
theorem aposterioriEstimate_apply (C_i : Matrix p n ℝ) (K_i : Matrix n n ℝ) (x_pred : n → ℝ)
    (y_i : p → ℝ) (v : n) :
    aposterioriEstimate C_i K_i x_pred y_i v =
      x_pred v + (K_i *ᵥ (C_iᵀ *ᵥ (y_i - C_i *ᵥ x_pred))) v := by
  rw [aposterioriEstimate_def]; rfl

/-- One complete single time-scale distributed estimation update combining a-priori prediction and
a-posteriori local innovation across all sensors `i : m`. -/
def estimatorStep (W : Matrix m m ℝ) (A : Matrix n n ℝ) (C_loc : m → Matrix p n ℝ)
    (K_loc : m → Matrix n n ℝ) (x_hat : m → n → ℝ) (y : m → p → ℝ) (i : m) : n → ℝ :=
  aposterioriEstimate (C_loc i) (K_loc i) (aprioriEstimate W A x_hat i) (y i)

lemma estimatorStep_def (W : Matrix m m ℝ) (A : Matrix n n ℝ) (C_loc : m → Matrix p n ℝ)
    (K_loc : m → Matrix n n ℝ) (x_hat : m → n → ℝ) (y : m → p → ℝ) (i : m) :
    estimatorStep W A C_loc K_loc x_hat y i =
      aposterioriEstimate (C_loc i) (K_loc i) (aprioriEstimate W A x_hat i) (y i) := by
  rw [estimatorStep]

end EstimatorProtocol

section RowStochasticWeightDesigns

variable [Fintype m]

/-- Uniform averaging consensus matrix setting `W_{ij} = 1 / 𝒢.outDegree i` when `𝒢.Adj i j` and
`0` otherwise. -/
noncomputable def uniformConsensusMatrix (𝒢 : Digraph m) : Matrix m m ℝ := by
  classical
  exact Matrix.of fun i j ↦ if 𝒢.Adj i j then (𝒢.outDegree i : ℝ)⁻¹ else 0

lemma uniformConsensusMatrix_def (𝒢 : Digraph m) [DecidableRel 𝒢.Adj] :
    uniformConsensusMatrix 𝒢 =
      Matrix.of fun i j ↦ if 𝒢.Adj i j then (𝒢.outDegree i : ℝ)⁻¹ else 0 := by
  ext i j
  simp [uniformConsensusMatrix]

@[simp]
theorem uniformConsensusMatrix_apply (𝒢 : Digraph m) [DecidableRel 𝒢.Adj] (i j : m) :
    uniformConsensusMatrix 𝒢 i j = if 𝒢.Adj i j then (𝒢.outDegree i : ℝ)⁻¹ else 0 := by
  simp [uniformConsensusMatrix]

/-- If every sensor node in `𝒢` has positive out-degree, `uniformConsensusMatrix 𝒢` is
row-stochastic. -/
theorem uniformConsensusMatrix_mem_rowStochastic [DecidableEq m] {𝒢 : Digraph m}
    (hpos : ∀ i : m, 0 < 𝒢.outDegree i) :
    uniformConsensusMatrix 𝒢 ∈ rowStochastic ℝ m := by
  classical
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [uniformConsensusMatrix_apply]
    split_ifs
    · positivity
    · exact le_rfl
  · simp only [uniformConsensusMatrix_apply]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero,
      ← Digraph.outDegree_eq_card_filter, nsmul_eq_mul]
    have hne : (𝒢.outDegree i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hpos i).ne'
    exact mul_inv_cancel₀ hne

/-- The positive-weight support digraph of `uniformConsensusMatrix 𝒢` coincides with `𝒢` whenever
every sensor node has positive out-degree. -/
theorem supportDigraph_uniformConsensusMatrix {𝒢 : Digraph m}
    (hpos : ∀ i : m, 0 < 𝒢.outDegree i) :
    (uniformConsensusMatrix 𝒢).supportDigraph = 𝒢 := by
  classical
  ext i j
  rw [Matrix.supportDigraph_adj, uniformConsensusMatrix_apply]
  split_ifs with h
  · have hpos_real : (0 : ℝ) < (𝒢.outDegree i : ℝ) := Nat.cast_pos.mpr (hpos i)
    simpa [h] using inv_pos.mpr hpos_real
  · simp [h]

/-- The influence digraph of `uniformConsensusMatrix 𝒢` is `𝒢.reverse` whenever every sensor node
has positive out-degree. -/
theorem influenceDigraph_uniformConsensusMatrix {𝒢 : Digraph m}
    (hpos : ∀ i : m, 0 < 𝒢.outDegree i) :
    influenceDigraph (uniformConsensusMatrix 𝒢) = 𝒢.reverse := by
  classical
  ext i j
  rw [influenceDigraph_adj, Digraph.reverse_adj, uniformConsensusMatrix_apply]
  split_ifs with h
  · have hpos_real : (0 : ℝ) < (𝒢.outDegree j : ℝ) := Nat.cast_pos.mpr (hpos j)
    simpa [h] using (inv_pos.mpr hpos_real).ne'
  · simp [h]

/-- Off-diagonal Metropolis–Hastings weight between distinct adjacent nodes `i` and `j`:
`1 / (max(d_i, d_j) + 1)` when `𝒢.Adj i j ∧ i ≠ j`, and `0` otherwise. -/
noncomputable def metropolisHastingsOffDiag (𝒢 : Digraph m) (i j : m) : ℝ := by
  classical
  exact if 𝒢.Adj i j ∧ i ≠ j then ((max (𝒢.outDegree i) (𝒢.outDegree j) + 1 : ℕ) : ℝ)⁻¹ else 0

lemma metropolisHastingsOffDiag_def (𝒢 : Digraph m) [DecidableRel 𝒢.Adj] [DecidableEq m]
    (i j : m) :
    metropolisHastingsOffDiag 𝒢 i j =
      if 𝒢.Adj i j ∧ i ≠ j then
        ((max (𝒢.outDegree i) (𝒢.outDegree j) + 1 : ℕ) : ℝ)⁻¹
      else 0 := by
  simp [metropolisHastingsOffDiag]

@[simp]
theorem metropolisHastingsOffDiag_self (𝒢 : Digraph m) (i : m) :
    metropolisHastingsOffDiag 𝒢 i i = 0 := by
  simp [metropolisHastingsOffDiag]

theorem metropolisHastingsOffDiag_nonneg (𝒢 : Digraph m) (i j : m) :
    0 ≤ metropolisHastingsOffDiag 𝒢 i j := by
  classical
  dsimp [metropolisHastingsOffDiag]
  split_ifs
  · positivity
  · exact le_rfl

/-- Metropolis–Hastings consensus matrix assigning `1 - ∑ k, metropolisHastingsOffDiag 𝒢 i k` on
each diagonal entry `(i, i)` and `metropolisHastingsOffDiag 𝒢 i j` off the diagonal. -/
noncomputable def metropolisHastingsMatrix (𝒢 : Digraph m) : Matrix m m ℝ := by
  classical
  exact Matrix.of fun i j ↦
    if i = j then 1 - ∑ k : m, metropolisHastingsOffDiag 𝒢 i k
    else metropolisHastingsOffDiag 𝒢 i j

lemma metropolisHastingsMatrix_def (𝒢 : Digraph m) [DecidableEq m] :
    metropolisHastingsMatrix 𝒢 =
      Matrix.of fun i j ↦
        if i = j then 1 - ∑ k : m, metropolisHastingsOffDiag 𝒢 i k
        else metropolisHastingsOffDiag 𝒢 i j := by
  ext i j
  simp [metropolisHastingsMatrix]

@[simp]
theorem metropolisHastingsMatrix_apply (𝒢 : Digraph m) [DecidableEq m] (i j : m) :
    metropolisHastingsMatrix 𝒢 i j =
      if i = j then 1 - ∑ k : m, metropolisHastingsOffDiag 𝒢 i k
      else metropolisHastingsOffDiag 𝒢 i j := by
  simp [metropolisHastingsMatrix]

/-- For every sensor `i`, the sum of off-diagonal Metropolis–Hastings weights is strictly less
than `1` (at most `d_i / (d_i + 1) < 1`). -/
theorem sum_metropolisHastingsOffDiag_lt_one (𝒢 : Digraph m) (i : m) :
    ∑ j : m, metropolisHastingsOffDiag 𝒢 i j < 1 := by
  classical
  let S : Finset m := Finset.univ.filter fun j ↦ 𝒢.Adj i j
  have hle_term : ∀ j : m,
      metropolisHastingsOffDiag 𝒢 i j ≤
        if j ∈ S then ((𝒢.outDegree i + 1 : ℕ) : ℝ)⁻¹ else 0 := by
    intro j
    dsimp [metropolisHastingsOffDiag, S]
    split_ifs with h1 h2 h2
    · apply inv_anti₀ (by positivity)
      exact_mod_cast Nat.add_le_add_right (le_max_left (𝒢.outDegree i) (𝒢.outDegree j)) 1
    · exfalso; exact h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1.1⟩)
    · positivity
    · exact le_rfl
  calc
    ∑ j : m, metropolisHastingsOffDiag 𝒢 i j
      ≤ ∑ j : m, if j ∈ S then ((𝒢.outDegree i + 1 : ℕ) : ℝ)⁻¹ else 0 :=
        Finset.sum_le_sum fun j _ ↦ hle_term j
    _ = (S.card : ℝ) * ((𝒢.outDegree i + 1 : ℕ) : ℝ)⁻¹ := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    _ = (𝒢.outDegree i : ℝ) * ((𝒢.outDegree i : ℝ) + 1)⁻¹ := by
        rw [← Digraph.outDegree_eq_card_filter, Nat.cast_add, Nat.cast_one]
    _ < 1 := by
        rw [← div_eq_mul_inv, div_lt_one (by positivity)]
        linarith

/-- For every sensor `i`, the sum of off-diagonal Metropolis–Hastings weights is at most `1`. -/
theorem sum_metropolisHastingsOffDiag_le_one (𝒢 : Digraph m) (i : m) :
    ∑ j : m, metropolisHastingsOffDiag 𝒢 i j ≤ 1 :=
  (sum_metropolisHastingsOffDiag_lt_one 𝒢 i).le

/-- Every diagonal entry of `metropolisHastingsMatrix 𝒢` is strictly positive, so `𝒢`'s
Metropolis–Hastings consensus matrix always has self-loops. -/
theorem metropolisHastingsMatrix_diag_pos (𝒢 : Digraph m) (i : m) :
    0 < metropolisHastingsMatrix 𝒢 i i := by
  classical
  simp only [metropolisHastingsMatrix_apply, ↓reduceIte]
  linarith [sum_metropolisHastingsOffDiag_lt_one 𝒢 i]

/-- Off-diagonal entries of `metropolisHastingsMatrix 𝒢` are strictly positive whenever
`𝒢.Adj i j` and `i ≠ j`. -/
theorem metropolisHastingsMatrix_adj_pos {𝒢 : Digraph m} {i j : m} (hadj : 𝒢.Adj i j)
    (hne : i ≠ j) : 0 < metropolisHastingsMatrix 𝒢 i j := by
  classical
  simp only [metropolisHastingsMatrix_apply, hne, ↓reduceIte, metropolisHastingsOffDiag, hadj,
    ne_eq, not_false_eq_true, and_self]
  positivity

/-- The Metropolis–Hastings consensus matrix is row-stochastic for any sensor digraph `𝒢`. -/
theorem metropolisHastingsMatrix_mem_rowStochastic [DecidableEq m] (𝒢 : Digraph m) :
    metropolisHastingsMatrix 𝒢 ∈ rowStochastic ℝ m := by
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [metropolisHastingsMatrix_apply]
    split_ifs
    · exact (sum_metropolisHastingsOffDiag_lt_one 𝒢 i).le |> fun h ↦ by linarith
    · exact metropolisHastingsOffDiag_nonneg 𝒢 i j
  · have hrew : ∀ j : m,
        metropolisHastingsMatrix 𝒢 i j =
          (if i = j then 1 - ∑ k : m, metropolisHastingsOffDiag 𝒢 i k else 0) +
            metropolisHastingsOffDiag 𝒢 i j := by
      intro j
      rw [metropolisHastingsMatrix_apply]
      split_ifs with hij
      · subst hij
        simp [metropolisHastingsOffDiag_self]
      · ring
    simp_rw [hrew]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp

/-- The support digraph of `metropolisHastingsMatrix 𝒢` equals `𝒢 ⊔ Digraph.diagDigraph m`. -/
theorem supportDigraph_metropolisHastingsMatrix (𝒢 : Digraph m) :
    (metropolisHastingsMatrix 𝒢).supportDigraph = 𝒢 ⊔ Digraph.diagDigraph m := by
  classical
  ext i j
  rw [Matrix.supportDigraph_adj, Digraph.sup_adj, Digraph.diagDigraph_adj]
  by_cases hij : i = j
  · subst hij
    simpa using metropolisHastingsMatrix_diag_pos 𝒢 i
  · rw [metropolisHastingsMatrix_apply, ite_eq_right_iff.mpr fun h ↦ (hij h).elim]
    simp only [hij, or_false, metropolisHastingsOffDiag]
    by_cases hadj : 𝒢.Adj i j
    · simp only [hadj, hij, ne_eq, not_false_eq_true, and_self, ↓reduceIte, iff_true]
      positivity
    · simp [hadj]

/-- The influence digraph of `metropolisHastingsMatrix 𝒢` equals
`(𝒢 ⊔ Digraph.diagDigraph m).reverse`. -/
theorem influenceDigraph_metropolisHastingsMatrix (𝒢 : Digraph m) :
    influenceDigraph (metropolisHastingsMatrix 𝒢) = (𝒢 ⊔ Digraph.diagDigraph m).reverse := by
  classical
  ext i j
  rw [influenceDigraph_adj, Digraph.reverse_adj, Digraph.sup_adj, Digraph.diagDigraph_adj]
  by_cases hij : j = i
  · subst hij
    simpa using (metropolisHastingsMatrix_diag_pos 𝒢 j).ne'
  · rw [metropolisHastingsMatrix_apply, ite_eq_right_iff.mpr fun h ↦ (hij h).elim]
    simp only [hij, or_false, metropolisHastingsOffDiag]
    by_cases hadj : 𝒢.Adj j i
    · simp only [hadj, hij, ne_eq, not_false_eq_true, and_self, ↓reduceIte, iff_true]
      positivity
    · simp [hadj]

/-- If the sensor digraph `𝒢` is symmetric, then `metropolisHastingsMatrix 𝒢` is symmetric. -/
theorem isSymm_metropolisHastingsMatrix_of_isSymmetric {𝒢 : Digraph m} (hsymm : 𝒢.IsSymmetric) :
    (metropolisHastingsMatrix 𝒢).IsSymm := by
  classical
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij; rfl
  · have hji : j ≠ i := Ne.symm hij
    simp only [metropolisHastingsMatrix_apply, hji, hij, ↓reduceIte, metropolisHastingsOffDiag]
    by_cases hadj : 𝒢.Adj i j
    · have hadj' : 𝒢.Adj j i := hsymm hadj
      simp only [hadj, hadj', hji, hij, ne_eq, not_false_eq_true, and_self, ↓reduceIte,
        max_comm]
    · have hnadj' : ¬ 𝒢.Adj j i := fun h ↦ hadj (hsymm h)
      simp [hadj, hnadj']

end RowStochasticWeightDesigns

section LocalAndGlobalErrorDynamics

/-- Block-diagonal matrix indexed over `κ × a` by `κ × b`, defined transparently via Mathlib's
`Matrix.blockDiagonal` conjugated by `Equiv.prodComm`. -/
abbrev blockDiag {κ a b R : Type*} [Zero R] [DecidableEq κ] (Y : κ → Matrix a b R) :
    Matrix (κ × a) (κ × b) R :=
  (Matrix.blockDiagonal Y).reindex (Equiv.prodComm a κ) (Equiv.prodComm b κ)

@[simp]
theorem blockDiag_apply {κ a b R : Type*} [Zero R] [DecidableEq κ] (Y : κ → Matrix a b R)
    (p : κ × a) (q : κ × b) :
    blockDiag Y p q = if p.1 = q.1 then Y p.1 p.2 q.2 else 0 := by
  simp [blockDiag, Matrix.blockDiagonal_apply]

theorem blockDiag_mulVec_uncurry {κ a b R : Type*} [Fintype κ] [Fintype b] [DecidableEq κ]
    [NonUnitalNonAssocSemiring R] (Y : κ → Matrix a b R) (x : κ → b → R) :
    blockDiag Y *ᵥ Function.uncurry x = Function.uncurry fun i ↦ Y i *ᵥ x i := by
  ext ⟨i, v⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, blockDiag_apply,
    Function.uncurry_apply_pair]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Ne.symm hji]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- Local state estimation error `e_i(k) := x(k) - x̂_i(k | k)` at sensor `i`. -/
def localError (x : n → ℝ) (x_hat : m → n → ℝ) (i : m) : n → ℝ :=
  x - x_hat i

lemma localError_def (x : n → ℝ) (x_hat : m → n → ℝ) (i : m) :
    localError x x_hat i = x - x_hat i := by
  rw [localError]

@[simp]
theorem localError_apply (x : n → ℝ) (x_hat : m → n → ℝ) (i : m) (v : n) :
    localError x x_hat i v = x v - x_hat i v := by
  rw [localError_def]; rfl

private lemma uncurry_add {κ ν R : Type*} [Add R] (u v : κ → ν → R) :
    Function.uncurry (fun i ↦ u i + v i) = Function.uncurry u + Function.uncurry v :=
  rfl

private lemma uncurry_sub {κ ν R : Type*} [Sub R] (u v : κ → ν → R) :
    Function.uncurry (fun i ↦ u i - v i) = Function.uncurry u - Function.uncurry v :=
  rfl

/-- Global block-diagonal measurement information matrix `D_C := blockdiag[C_iᵀ C_i]`. -/
def sharedMeasurementMatrix [Fintype p] [DecidableEq m] (C_loc : m → Matrix p n ℝ) :
    Matrix (m × n) (m × n) ℝ :=
  blockDiag fun i ↦ (C_loc i)ᵀ * C_loc i

lemma sharedMeasurementMatrix_def [Fintype p] [DecidableEq m] (C_loc : m → Matrix p n ℝ) :
    sharedMeasurementMatrix C_loc = blockDiag fun i ↦ (C_loc i)ᵀ * C_loc i := by
  rw [sharedMeasurementMatrix]

/-- The sensed composite vertices of `sharedMeasurementMatrix C_loc` are precisely pairs `(i, v)`
such that state `v` is directly sensed by local output matrix `C_loc i`. -/
@[simp]
theorem sensedVertices_sharedMeasurementMatrix [DecidableEq m] [Fintype p]
    (C_loc : m → Matrix p n ℝ) :
    sensedVertices (sharedMeasurementMatrix C_loc) =
      {idx : m × n | idx.2 ∈ sensedVertices (C_loc idx.1)} := by
  ext ⟨j, v⟩
  simp only [mem_sensedVertices_iff, Set.mem_ofPred_eq, sharedMeasurementMatrix_def]
  constructor
  · rintro ⟨⟨i, u⟩, hne⟩
    have hij : i = j := by
      by_contra h
      simp [blockDiag_apply, h] at hne
    subst hij
    by_contra hv
    push Not at hv
    apply hne
    simp [blockDiag_apply, Matrix.mul_apply, hv]
  · rintro ⟨r₀, hr₀⟩
    refine ⟨(j, v), ?_⟩
    simp only [blockDiag_apply, ↓reduceIte, Matrix.mul_apply,
      Matrix.transpose_apply]
    have hpos : 0 < ∑ r : p, (C_loc j r v) ^ 2 := by
      refine lt_of_lt_of_le (sq_pos_of_ne_zero hr₀) ?_
      exact Finset.single_le_sum (f := fun r ↦ (C_loc j r v) ^ 2)
        (fun r _ ↦ sq_nonneg _) (Finset.mem_univ r₀)
    simpa [sq] using hpos.ne'

variable [Fintype n] [Fintype p]

/-- Local noise disturbance term `η_i(k) := ν(k - 1) - K_i (C_iᵀ ζ_i(k) + C_iᵀ C_i ν(k - 1))`
in the local error recurrence. -/
def localErrorNoise (C_i : Matrix p n ℝ) (K_i : Matrix n n ℝ) (ν : n → ℝ) (ζ_i : p → ℝ) :
    n → ℝ :=
  ν - K_i *ᵥ (C_iᵀ *ᵥ ζ_i + (C_iᵀ * C_i) *ᵥ ν)

lemma localErrorNoise_def (C_i : Matrix p n ℝ) (K_i : Matrix n n ℝ) (ν : n → ℝ)
    (ζ_i : p → ℝ) :
    localErrorNoise C_i K_i ν ζ_i =
      ν - K_i *ᵥ (C_iᵀ *ᵥ ζ_i + (C_iᵀ * C_i) *ᵥ ν) := by
  rw [localErrorNoise]

@[simp]
theorem localErrorNoise_zero (C_i : Matrix p n ℝ) (K_i : Matrix n n ℝ) :
    localErrorNoise C_i K_i 0 0 = 0 := by
  simp [localErrorNoise]

variable [Fintype m]

omit [Fintype n] in
/-- Row-stochastic consensus invariance identity: for any row-stochastic matrix `W` and vector
`u : n → ℝ`, `∑ j, W_{ij} u = u`. -/
theorem sum_smul_of_mem_rowStochastic [DecidableEq m] {W : Matrix m m ℝ}
    (hW : W ∈ rowStochastic ℝ m) (i : m) (u : n → ℝ) :
    ∑ j : m, W i j • u = u := by
  rw [← Finset.sum_smul, sum_row_of_mem_rowStochastic hW i, one_smul]

/-- Row-stochastic difference identity: `A x - ∑ j, W_{ij} A x̂_j = ∑ j, W_{ij} A (x - x̂_j)`. -/
theorem apriori_error_eq_sum_smul [DecidableEq m] {W : Matrix m m ℝ}
    (hW : W ∈ rowStochastic ℝ m) (A : Matrix n n ℝ) (x : n → ℝ) (x_hat : m → n → ℝ) (i : m) :
    A *ᵥ x - aprioriEstimate W A x_hat i =
      ∑ j : m, W i j • (A *ᵥ localError x x_hat j) := by
  rw [aprioriEstimate_def, ← sum_smul_of_mem_rowStochastic hW i (A *ᵥ x), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← smul_sub, ← Matrix.mulVec_sub]
  rfl

/-- Local estimation error recurrence: for any row-stochastic consensus matrix `W`,
`e_i(k) = ∑ j, W_{ij} A e_j(k - 1) - K_i C_iᵀ C_i ∑ j, W_{ij} A e_j(k - 1) + η_i(k)`. -/
theorem local_error_dynamics_eq_eight [DecidableEq m] {W : Matrix m m ℝ}
    (hW : W ∈ rowStochastic ℝ m) (A : Matrix n n ℝ) (C_loc : m → Matrix p n ℝ)
    (K_loc : m → Matrix n n ℝ) (x ν : n → ℝ) (x_hat : m → n → ℝ) (ζ : m → p → ℝ) (i : m) :
    let x_next := ltiNextState A x ν
    let y := fun j ↦ localMeasurement (C_loc j) x_next (ζ j)
    let x_hat_next := estimatorStep W A C_loc K_loc x_hat y
    let e := localError x x_hat
    localError x_next x_hat_next i =
      (∑ j : m, W i j • (A *ᵥ e j)) -
        K_loc i *ᵥ (((C_loc i)ᵀ * C_loc i) *ᵥ (∑ j : m, W i j • (A *ᵥ e j))) +
        localErrorNoise (C_loc i) (K_loc i) ν (ζ i) := by
  dsimp only
  have hpred := apriori_error_eq_sum_smul hW A x x_hat i
  rw [localError_def, estimatorStep_def, aposterioriEstimate_def, localMeasurement_def,
    ltiNextState_def, localErrorNoise_def, ← hpred]
  have hmeas :
      C_loc i *ᵥ (A *ᵥ x + ν) + ζ i - C_loc i *ᵥ aprioriEstimate W A x_hat i =
        C_loc i *ᵥ (A *ᵥ x - aprioriEstimate W A x_hat i) + (C_loc i *ᵥ ν + ζ i) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_sub]
    abel
  rw [hmeas, Matrix.mulVec_add (C_loc i)ᵀ, Matrix.mulVec_add (C_loc i)ᵀ (C_loc i *ᵥ ν) (ζ i),
    Matrix.mulVec_add (K_loc i), ← Matrix.mulVec_mulVec (A *ᵥ x - aprioriEstimate W A x_hat i),
    ← Matrix.mulVec_mulVec ν, add_comm ((C_loc i)ᵀ *ᵥ ζ i), Matrix.mulVec_add (K_loc i)]
  abel

/-- Action of the Kronecker product `W ⊗ₖ A` on `Function.uncurry e` computes the consensus
prediction `∑ j, W_{ij} A e_j` at each sensor `i`. -/
theorem kronecker_mulVec_stackVec (W : Matrix m m ℝ) (A : Matrix n n ℝ) (e : m → n → ℝ) :
    (W ⊗ₖ A) *ᵥ Function.uncurry e = Function.uncurry (fun i ↦ ∑ j : m, W i j • (A *ᵥ e j)) := by
  ext ⟨i, v⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Function.uncurry_apply_pair,
    Fintype.sum_prod_type, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  ring

/-- Closed-loop global error transition matrix `Â := W ⊗ₖ A - K D_C (W ⊗ₖ A)` with block-diagonal
gain `K = blockDiag K_loc`. -/
def errorTransitionMatrix [DecidableEq m] (W : Matrix m m ℝ) (A : Matrix n n ℝ)
    (C_loc : m → Matrix p n ℝ) (K_loc : m → Matrix n n ℝ) : Matrix (m × n) (m × n) ℝ :=
  W ⊗ₖ A - blockDiag K_loc * sharedMeasurementMatrix C_loc * (W ⊗ₖ A)

lemma errorTransitionMatrix_def [DecidableEq m] (W : Matrix m m ℝ) (A : Matrix n n ℝ)
    (C_loc : m → Matrix p n ℝ) (K_loc : m → Matrix n n ℝ) :
    errorTransitionMatrix W A C_loc K_loc =
      W ⊗ₖ A - blockDiag K_loc * sharedMeasurementMatrix C_loc * (W ⊗ₖ A) := by
  rw [errorTransitionMatrix]

/-- Global Kronecker error dynamics: for any row-stochastic consensus matrix `W`,
`e(k) = (W ⊗ₖ A - K D_C (W ⊗ₖ A)) e(k - 1) + η(k)`. -/
theorem global_error_dynamics_eq_nine [DecidableEq m] {W : Matrix m m ℝ}
    (hW : W ∈ rowStochastic ℝ m) (A : Matrix n n ℝ) (C_loc : m → Matrix p n ℝ)
    (K_loc : m → Matrix n n ℝ) (x ν : n → ℝ) (x_hat : m → n → ℝ) (ζ : m → p → ℝ) :
    let x_next := ltiNextState A x ν
    let y := fun j ↦ localMeasurement (C_loc j) x_next (ζ j)
    let x_hat_next := estimatorStep W A C_loc K_loc x_hat y
    Function.uncurry (localError x_next x_hat_next) =
      errorTransitionMatrix W A C_loc K_loc *ᵥ Function.uncurry (localError x x_hat) +
        Function.uncurry (fun i ↦ localErrorNoise (C_loc i) (K_loc i) ν (ζ i)) := by
  dsimp only
  have hloc :
      localError (ltiNextState A x ν)
          (estimatorStep W A C_loc K_loc x_hat
            (fun j ↦ localMeasurement (C_loc j) (ltiNextState A x ν) (ζ j))) =
        fun i ↦
          (∑ j : m, W i j • (A *ᵥ localError x x_hat j)) -
            K_loc i *ᵥ (((C_loc i)ᵀ * C_loc i) *ᵥ
              (∑ j : m, W i j • (A *ᵥ localError x x_hat j))) +
            localErrorNoise (C_loc i) (K_loc i) ν (ζ i) := by
    ext i v
    exact congr_fun (local_error_dynamics_eq_eight hW A C_loc K_loc x ν x_hat ζ i) v
  rw [hloc, uncurry_add, uncurry_sub, errorTransitionMatrix_def, sharedMeasurementMatrix_def,
    Matrix.sub_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    kronecker_mulVec_stackVec, blockDiag_mulVec_uncurry, blockDiag_mulVec_uncurry]

/-- Blockwise action of `errorTransitionMatrix W A C_loc K_loc` on a stacked vector
`Function.uncurry u`: each sensor `i` applies `(1 - K_loc i * ((C_loc i)ᵀ * C_loc i))` to its
consensus-weighted prediction `∑ j, W i j • (A *ᵥ u j)`. -/
theorem errorTransitionMatrix_mulVec_stackVec [DecidableEq m] [DecidableEq n] (W : Matrix m m ℝ)
    (A : Matrix n n ℝ) (C_loc : m → Matrix p n ℝ) (K_loc : m → Matrix n n ℝ)
    (u : m → n → ℝ) :
    errorTransitionMatrix W A C_loc K_loc *ᵥ Function.uncurry u =
      Function.uncurry (fun i ↦
        (1 - K_loc i * ((C_loc i)ᵀ * C_loc i)) *ᵥ (∑ j : m, W i j • (A *ᵥ u j))) := by
  rw [errorTransitionMatrix_def, sharedMeasurementMatrix_def, Matrix.sub_mulVec,
    Matrix.mul_assoc, ← Matrix.mulVec_mulVec (Function.uncurry u),
    ← Matrix.mulVec_mulVec (Function.uncurry u), kronecker_mulVec_stackVec,
    blockDiag_mulVec_uncurry, blockDiag_mulVec_uncurry, ← uncurry_sub]
  congr 1
  ext i v
  simp [Matrix.sub_mulVec]

/-- Explicit `(i, v), (j, w)` entry formula for `errorTransitionMatrix W A C_loc K_loc`. -/
theorem errorTransitionMatrix_apply [DecidableEq m] [DecidableEq n] (W : Matrix m m ℝ)
    (A : Matrix n n ℝ) (C_loc : m → Matrix p n ℝ) (K_loc : m → Matrix n n ℝ)
    (i j : m) (v w : n) :
    errorTransitionMatrix W A C_loc K_loc (i, v) (j, w) =
      W i j * (((1 : Matrix n n ℝ) - K_loc i * ((C_loc i)ᵀ * C_loc i)) * A) v w := by
  rw [errorTransitionMatrix_def, sharedMeasurementMatrix_def, Matrix.sub_apply,
    Matrix.kroneckerMap_apply, Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
  have hsum :
      (∑ x : m, ∑ y : n,
          (blockDiag K_loc) (i, v) (x, y) *
            (blockDiag (fun k ↦ (C_loc k)ᵀ * C_loc k) *
              (W ⊗ₖ A)) (x, y) (j, w)) =
        W i j * ((K_loc i * ((C_loc i)ᵀ * C_loc i)) * A) v w := by
    rw [Finset.sum_eq_single i]
    · simp only [blockDiag_apply, ↓reduceIte, Matrix.mul_apply,
        Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
      let D : Matrix n n ℝ := (C_loc i)ᵀ * C_loc i
      change (∑ y : n, K_loc i v y *
          ∑ x : m, ∑ z : n, (if i = x then D y z else 0) * (W x j * A z w)) =
        W i j * ((K_loc i * D) * A) v w
      have hinner : ∀ y : n,
          (∑ x : m, ∑ z : n, (if i = x then D y z else 0) * (W x j * A z w)) =
            W i j * ∑ z : n, D y z * A z w := by
        intro y
        rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte, Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          ring
        · intro x _ hxi
          simp [hxi.symm]
        · intro hi
          exact (hi (Finset.mem_univ i)).elim
      simp only [hinner, Finset.mul_sum, Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      ring
    · intro x _ hxi
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      simp [blockDiag_apply, hxi.symm]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  rw [hsum, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply]
  ring

end LocalAndGlobalErrorDynamics

section UnconstrainedGainStabilizability

/-- Right-multiplying the output matrix `D` by a nonsingular transition matrix `M` (`IsUnit M.det`)
preserves Kalman observability `Matrix.IsObservable`. -/
theorem isObservable_mul_right_of_isUnit_det {N P : Type*} [Fintype N] [DecidableEq N]
    {M : Matrix N N ℝ} {D : Matrix P N ℝ} (hM : IsUnit M.det) (hobs : IsObservable M D) :
    IsObservable M (D * M) := by
  rw [Matrix.isObservable_iff_forall_eq_zero] at hobs ⊢
  intro x hx
  have hMx : M *ᵥ x = 0 := by
    apply hobs
    intro k
    have hpow : (D * M) * M ^ k = (D * M ^ k) * M := by
      rw [Matrix.mul_assoc, ← pow_succ', pow_succ, ← Matrix.mul_assoc]
    have hxk := hx k
    rwa [hpow, ← Matrix.mulVec_mulVec] at hxk
  have hleft : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hM
  calc
    x = (1 : Matrix N N ℝ) *ᵥ x := (Matrix.one_mulVec x).symm
    _ = (M⁻¹ * M) *ᵥ x := by rw [hleft]
    _ = M⁻¹ *ᵥ (M *ᵥ x) := (Matrix.mulVec_mulVec x M⁻¹ M).symm
    _ = 0 := by rw [hMx, Matrix.mulVec_zero]

/-- If `(W ⊗ₖ A, sharedMeasurementMatrix C_loc)` is genuinely Kalman observable and `W ⊗ₖ A` is
nonsingular (`IsUnit (W ⊗ₖ A).det`), then there exists an unconstrained `(m × n) × (m × n)`
feedback gain matrix `K` making `W ⊗ₖ A - K * sharedMeasurementMatrix C_loc * (W ⊗ₖ A)` Schur
stable. This does not yield the block-diagonal gain `K = blockDiag K_loc`
required by the decentralized estimator, which fails even on Kalman-observable instances (proved
in `LemmaTwoRefutation`). -/
theorem schurStabilizable_unconstrainedGain_of_isObservable [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] [Fintype p] {W : Matrix m m ℝ} {A : Matrix n n ℝ}
    {C_loc : m → Matrix p n ℝ} (hdet : IsUnit (W ⊗ₖ A).det)
    (hobs : IsObservable (W ⊗ₖ A) (sharedMeasurementMatrix C_loc)) :
    ∃ K : Matrix (m × n) (m × n) ℝ,
      (W ⊗ₖ A - K * sharedMeasurementMatrix C_loc * (W ⊗ₖ A)).IsSchurStable := by
  have hobs' : IsObservable (W ⊗ₖ A) (sharedMeasurementMatrix C_loc * (W ⊗ₖ A)) :=
    isObservable_mul_right_of_isUnit_det hdet hobs
  obtain ⟨K, hK⟩ := Matrix.isDetectable_iff.mp hobs'.isDetectable
  exact ⟨K, by simpa [Matrix.mul_assoc] using hK⟩

end UnconstrainedGainStabilizability

end Papers.arxiv_2505_01757
