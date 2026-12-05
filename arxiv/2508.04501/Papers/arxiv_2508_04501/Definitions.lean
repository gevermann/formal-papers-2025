module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Calvert, Dana Randall, "Local-global
   correlations of dynamics on disordered energy landscapes", arXiv:2508.04501,
   https://arxiv.org/abs/2508.04501. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import PaperLib.Statistics.Nonparametric.HigherMoments
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.Variance

import Mathlib.Combinatorics.SimpleGraph.Circulant
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Core Definitions for Arrhenius Dynamics on Disordered Energy Landscapes

Foundational objects and probability-theoretic predicates for continuous-time Markov chains with
generalized Arrhenius transition rates on simple graphs, Boltzmann stationary distributions,
local-global correlation, disordered energy landscapes, and random energy model (REM) dynamics.

## Main declarations

* `Papers.arxiv_2508_04501.arrheniusGenRateMatrix`: generalized Arrhenius generator matrix with
  vertex wells `W`, barriers `B`, and forces `F`.
* `Papers.arxiv_2508_04501.arrheniusRateMatrix`: reversible Arrhenius generator matrix with
  wells `W` and barriers `B`.
* `Papers.arxiv_2508_04501.remRateMatrix`: Bouchaud trap / REM transition rate matrix at
  locality parameter `λ`.
* `Papers.arxiv_2508_04501.exitRate`: state exit rate `q_i = ∑_{j ~ i} Q_{ij}`.
* `Papers.arxiv_2508_04501.boltzmannDist`: Boltzmann probability distribution `π_i ∝ exp(-W_i)`.
* `Papers.arxiv_2508_04501.stationaryDist`: unique stationary probability distribution of an
  irreducible finite-state Markov generator.
* `Papers.arxiv_2508_04501.localGlobalCorr`: Pearson correlation `ρ(Q) = Corr(-log π_I, log q_I)`
  for a uniformly random state `I`.
* `Papers.arxiv_2508_04501.barrierLogSum`: neighbor barrier log-sum-exp `A_i(B)`.
* `Papers.arxiv_2508_04501.IsDisorderedEnergyLandscape`: `(σ_W, σ_B)`-disordered energy
  landscape on a simple graph `G`.
* `Papers.arxiv_2508_04501.IsSeparableDisorderedLandscape`: separability condition on
  `B_{ij} - f(W_i)`.
* `Papers.arxiv_2508_04501.centralMoment`: `m`-th absolute central moment `E[|X - E[X]|^m]`.

## Source correspondence

`main.tex` (`arXiv:2508.04501v1`):
* Eq. (1) (`\label{eq:rates_w_b_f}`): `arrheniusGenRateMatrix`.
* Eq. (2) (`\label{eq:boltzmann}`): `boltzmannDist`,
  `stationaryDist_arrheniusRateMatrix_eq_boltzmannDist`.
* Eq. (3) (`\label{eq:def_rho}`): `localGlobalCorr`, `WellDefinedCorr`.
* Eq. (4) (`\label{eq:rates_w_b}`): `arrheniusRateMatrix`.
* Definition 2.1 (`\label{def:landscape}`): `IsDisorderedEnergyLandscape`.
* Definition 2.2 (`\label{def:separable}`): `IsSeparableDisorderedLandscape`.
* Eq. (6) (`\label{eq:rem_dynamics}`): `remRateMatrix`.
* Eq. (7) (`\label{eq:def_of_A}`): `barrierLogSum`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix SimpleGraph
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2508_04501

/-! ### 1. Transition rate matrices, exit rates, and Boltzmann stationary distribution -/

section RateMatrices

variable {V : Type*} [Fintype V]

/-- Generalized Arrhenius continuous-time Markov generator `Q` on a simple graph `G` with well
depths `W`, barrier heights `B`, and forces `F`, having off-diagonal entries
`Q_{ij} = exp(W_i - B_{ij} + F_{ij})` for `G.Adj i j` and diagonal entries
`Q_{ii} = -∑_{j ≠ i} Q_{ij}`. -/
noncomputable def arrheniusGenRateMatrix (G : SimpleGraph V) (W : V → ℝ)
    (B F : V → V → ℝ) : Matrix V V ℝ := by
  classical
  exact ProbabilityTheory.jumpRateMatrix fun i j ↦
    if G.Adj i j then Real.exp (W i - B i j + F i j) else 0

lemma arrheniusGenRateMatrix_def (G : SimpleGraph V) (W : V → ℝ) (B F : V → V → ℝ) :
    arrheniusGenRateMatrix G W B F = by
      classical
      exact ProbabilityTheory.jumpRateMatrix fun i j ↦
        if G.Adj i j then Real.exp (W i - B i j + F i j) else 0 := rfl

/-- Adjacent entry of `arrheniusGenRateMatrix`. -/
@[simp] lemma arrheniusGenRateMatrix_of_adj (G : SimpleGraph V) (W : V → ℝ) (B F : V → V → ℝ)
    {i j : V} (hadj : G.Adj i j) :
    arrheniusGenRateMatrix G W B F i j = Real.exp (W i - B i j + F i j) := by
  classical
  simp only [arrheniusGenRateMatrix_def]
  rw [ProbabilityTheory.jumpRateMatrix_of_ne _ hadj.ne]
  simp only [hadj, ↓reduceIte]

/-- Non-adjacent off-diagonal entry of `arrheniusGenRateMatrix`. -/
@[simp] lemma arrheniusGenRateMatrix_of_not_adj (G : SimpleGraph V) (W : V → ℝ) (B F : V → V → ℝ)
    {i j : V} (hij : i ≠ j) (hnadj : ¬ G.Adj i j) :
    arrheniusGenRateMatrix G W B F i j = 0 := by
  classical
  simp only [arrheniusGenRateMatrix_def]
  rw [ProbabilityTheory.jumpRateMatrix_of_ne _ hij]
  simp only [hnadj, ↓reduceIte]

/-- Every generalized Arrhenius rate matrix is a conservative Markov generator. -/
theorem isMarkovGenerator_arrheniusGenRateMatrix (G : SimpleGraph V) (W : V → ℝ)
    (B F : V → V → ℝ) : (arrheniusGenRateMatrix G W B F).IsMarkovGenerator := by
  classical
  rw [arrheniusGenRateMatrix_def, Matrix.isMarkovGenerator_jumpRateMatrix_iff]
  intro i j _
  dsimp only
  split_ifs
  · exact Real.exp_nonneg _
  · exact le_rfl

/-- Reversible Arrhenius transition rate matrix `Arr_G(W, B)` with zero forcing (`F = 0`), having
entries `Q_{ij} = exp(W_i - B_{ij})` along edges `(i, j) ∈ E(G)`. -/
noncomputable def arrheniusRateMatrix (G : SimpleGraph V) (W : V → ℝ)
    (B : V → V → ℝ) : Matrix V V ℝ :=
  arrheniusGenRateMatrix G W B 0

lemma arrheniusRateMatrix_def (G : SimpleGraph V) (W : V → ℝ) (B : V → V → ℝ) :
    arrheniusRateMatrix G W B = arrheniusGenRateMatrix G W B 0 := rfl

/-- Adjacent entry of `arrheniusRateMatrix`. -/
@[simp] lemma arrheniusRateMatrix_of_adj (G : SimpleGraph V) (W : V → ℝ) (B : V → V → ℝ)
    {i j : V} (hadj : G.Adj i j) :
    arrheniusRateMatrix G W B i j = Real.exp (W i - B i j) := by
  simp [arrheniusRateMatrix_def, hadj]

/-- Non-adjacent off-diagonal entry of `arrheniusRateMatrix`. -/
@[simp] lemma arrheniusRateMatrix_of_not_adj (G : SimpleGraph V) (W : V → ℝ) (B : V → V → ℝ)
    {i j : V} (hij : i ≠ j) (hnadj : ¬ G.Adj i j) :
    arrheniusRateMatrix G W B i j = 0 := by
  simp [arrheniusRateMatrix_def, hij, hnadj]

/-- Every Arrhenius rate matrix `Arr_G(W, B)` is a conservative Markov generator. -/
theorem isMarkovGenerator_arrheniusRateMatrix (G : SimpleGraph V) (W : V → ℝ)
    (B : V → V → ℝ) : (arrheniusRateMatrix G W B).IsMarkovGenerator :=
  isMarkovGenerator_arrheniusGenRateMatrix G W B 0

/-- Random energy model (REM) / Bouchaud trap dynamics transition rate matrix `REM_G(λ, W)` with
entries `R_{ij} = exp(λ W_i - (1 - λ) W_j)` along edges `(i, j) ∈ E(G)`. -/
noncomputable def remRateMatrix (G : SimpleGraph V) (lam : ℝ) (W : V → ℝ) : Matrix V V ℝ :=
  arrheniusRateMatrix G W (fun i j ↦ (1 - lam) * (W i + W j))

lemma remRateMatrix_def (G : SimpleGraph V) (lam : ℝ) (W : V → ℝ) :
    remRateMatrix G lam W = arrheniusRateMatrix G W (fun i j ↦ (1 - lam) * (W i + W j)) := rfl

/-- Adjacent entry of `remRateMatrix`. -/
@[simp] lemma remRateMatrix_of_adj (G : SimpleGraph V) (lam : ℝ) (W : V → ℝ)
    {i j : V} (hadj : G.Adj i j) :
    remRateMatrix G lam W i j = Real.exp (lam * W i - (1 - lam) * W j) := by
  rw [remRateMatrix_def, arrheniusRateMatrix_of_adj G W _ hadj]
  congr 1
  ring

/-- Non-adjacent off-diagonal entry of `remRateMatrix`. -/
@[simp] lemma remRateMatrix_of_not_adj (G : SimpleGraph V) (lam : ℝ) (W : V → ℝ)
    {i j : V} (hij : i ≠ j) (hnadj : ¬ G.Adj i j) :
    remRateMatrix G lam W i j = 0 := by
  rw [remRateMatrix_def, arrheniusRateMatrix_of_not_adj G W _ hij hnadj]

/-- Every REM rate matrix `REM_G(λ, W)` is a conservative Markov generator. -/
theorem isMarkovGenerator_remRateMatrix (G : SimpleGraph V) (lam : ℝ) (W : V → ℝ) :
    (remRateMatrix G lam W).IsMarkovGenerator :=
  isMarkovGenerator_arrheniusRateMatrix G W _

/-- Total exit rate `q_i = ∑_{j ≠ i} Q_{ij}` from state `i`. -/
noncomputable def exitRate (Q : Matrix V V ℝ) (i : V) : ℝ := by
  classical
  exact Matrix.departureRate Q i

lemma exitRate_def (Q : Matrix V V ℝ) (i : V) :
    exitRate Q i = by
      classical
      exact Matrix.departureRate Q i := rfl

/-- On an Arrhenius rate matrix `Arr_G(W, B)`, `exitRate` sums `exp(W_i - B_{ij})` over neighbors
of `i`. -/
theorem exitRate_arrheniusRateMatrix (G : SimpleGraph V) (W : V → ℝ) (B : V → V → ℝ) (i : V) :
    exitRate (arrheniusRateMatrix G W B) i =
      ∑ j ∈ (by classical exact G.neighborFinset i), Real.exp (W i - B i j) := by
  classical
  rw [exitRate_def, Matrix.departureRate_def]
  have hsub : G.neighborFinset i ⊆ Finset.univ.erase i := by
    intro j hj
    rw [mem_neighborFinset] at hj
    exact Finset.mem_erase.mpr ⟨hj.ne', Finset.mem_univ j⟩
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [mem_neighborFinset] at hj
    exact arrheniusRateMatrix_of_adj G W B hj
  · intro j hj hnot
    rw [Finset.mem_erase] at hj
    rw [mem_neighborFinset] at hnot
    exact arrheniusRateMatrix_of_not_adj G W B hj.1.symm hnot

/-- Exit rate of `Arr_G(W, B)` is strictly positive whenever `i` has at least one neighbor. -/
theorem exitRate_arrheniusRateMatrix_pos (G : SimpleGraph V) (W : V → ℝ) (B : V → V → ℝ)
    {i j : V} (hadj : G.Adj i j) : 0 < exitRate (arrheniusRateMatrix G W B) i := by
  classical
  rw [exitRate_arrheniusRateMatrix]
  exact Finset.sum_pos (fun k _ ↦ Real.exp_pos _)
    ⟨j, (mem_neighborFinset G i j).mpr hadj⟩

/-- Boltzmann probability distribution `π_i = exp(-W_i) / ∑_{k ∈ V} exp(-W_k)`. -/
noncomputable def boltzmannDist (W : V → ℝ) (i : V) : ℝ :=
  Real.exp (-W i) / ∑ k : V, Real.exp (-W k)

lemma boltzmannDist_def (W : V → ℝ) (i : V) :
    boltzmannDist W i = Real.exp (-W i) / ∑ k : V, Real.exp (-W k) := rfl

/-- Every entry of `boltzmannDist W` is strictly positive on a nonempty vertex set. -/
theorem boltzmannDist_pos [Nonempty V] (W : V → ℝ) (i : V) : 0 < boltzmannDist W i := by
  rw [boltzmannDist_def]
  exact div_pos (Real.exp_pos _) (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty)

/-- `boltzmannDist W` is a probability distribution on any nonempty finite state space `V`. -/
theorem isProbDist_boltzmannDist [Nonempty V] (W : V → ℝ) :
    ProbabilityTheory.IsProbDist (boltzmannDist W) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun i ↦ (boltzmannDist_pos W i).le, ?_⟩
  simp only [boltzmannDist_def, ← Finset.sum_div]
  have hZ : 0 < ∑ k : V, Real.exp (-W k) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  exact div_self hZ.ne'

/-- Effective potential `-log π_i` of the Boltzmann distribution equals `W_i + log Z`. -/
theorem neg_log_boltzmannDist [Nonempty V] (W : V → ℝ) (i : V) :
    -Real.log (boltzmannDist W i) = W i + Real.log (∑ k : V, Real.exp (-W k)) := by
  have hZ : 0 < ∑ k : V, Real.exp (-W k) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  rw [boltzmannDist_def, Real.log_div (Real.exp_ne_zero _) hZ.ne', Real.log_exp]
  ring

/-- Detailed balance of `boltzmannDist W` with respect to `arrheniusRateMatrix G W B` when `B`
is symmetric along edges of `G`. -/
theorem detailedBalance_boltzmannDist_arrheniusRateMatrix (G : SimpleGraph V) (W : V → ℝ)
    (B : V → V → ℝ) (hsymm : ∀ i j, G.Adj i j → B i j = B j i) (i j : V) :
    boltzmannDist W i * arrheniusRateMatrix G W B i j =
      boltzmannDist W j * arrheniusRateMatrix G W B j i := by
  by_cases hij : i = j
  · subst hij; rfl
  · by_cases hadj : G.Adj i j
    · rw [arrheniusRateMatrix_of_adj G W B hadj, arrheniusRateMatrix_of_adj G W B hadj.symm,
        boltzmannDist_def, boltzmannDist_def, div_mul_eq_mul_div, div_mul_eq_mul_div,
        ← Real.exp_add, ← Real.exp_add]
      congr 2
      have hB := hsymm i j hadj
      linarith
    · have hadj' : ¬ G.Adj j i := fun h ↦ hadj h.symm
      rw [arrheniusRateMatrix_of_not_adj G W B hij hadj,
        arrheniusRateMatrix_of_not_adj G W B (Ne.symm hij) hadj', mul_zero, mul_zero]

/-- Stationarity `π ᵥ* Arr_G(W, B) = 0` of `boltzmannDist W` when `B` is symmetric on edges. -/
theorem vecMul_arrheniusRateMatrix_boltzmannDist (G : SimpleGraph V) (W : V → ℝ)
    (B : V → V → ℝ) (hsymm : ∀ i j, G.Adj i j → B i j = B j i) :
    boltzmannDist W ᵥ* arrheniusRateMatrix G W B = 0 := by
  classical
  have hgen := isMarkovGenerator_arrheniusRateMatrix G W B
  ext j
  simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
  calc
    ∑ i : V, boltzmannDist W i * arrheniusRateMatrix G W B i j
        = ∑ i : V, boltzmannDist W j * arrheniusRateMatrix G W B j i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact detailedBalance_boltzmannDist_arrheniusRateMatrix G W B hsymm i j
    _ = boltzmannDist W j * ∑ i : V, arrheniusRateMatrix G W B j i := by
          rw [← Finset.mul_sum]
    _ = 0 := by
          rw [hgen.row_sum j, mul_zero]

/-! ### 2. Uniqueness of stationary distributions and local-global correlation -/

/-- Canonical stationary probability distribution of a finite-state Markov generator `Q`, defined
via unique existence `∃! π, IsProbDist π ∧ π ᵥ* Q = 0` (and `0` if not unique). -/
noncomputable def stationaryDist (Q : Matrix V V ℝ) : V → ℝ := by
  classical
  exact if h : ∃! π : V → ℝ, ProbabilityTheory.IsProbDist π ∧ π ᵥ* Q = 0
    then Classical.choose h.exists
    else 0

lemma stationaryDist_def (Q : Matrix V V ℝ) :
    stationaryDist Q = by
      classical
      exact if h : ∃! π : V → ℝ, ProbabilityTheory.IsProbDist π ∧ π ᵥ* Q = 0
        then Classical.choose h.exists
        else 0 := rfl

/-- If `π` is the unique stationary probability distribution of `Q`, then `stationaryDist Q = π`. -/
theorem stationaryDist_eq_of_unique {Q : Matrix V V ℝ} {π : V → ℝ}
    (hπ : ProbabilityTheory.IsProbDist π) (hstat : π ᵥ* Q = 0)
    (huniq : ∀ π' : V → ℝ, ProbabilityTheory.IsProbDist π' → π' ᵥ* Q = 0 → π' = π) :
    stationaryDist Q = π := by
  classical
  have hex : ∃! π' : V → ℝ, ProbabilityTheory.IsProbDist π' ∧ π' ᵥ* Q = 0 :=
    ⟨π, ⟨hπ, hstat⟩, fun π' h' ↦ huniq π' h'.1 h'.2⟩
  rw [stationaryDist_def]
  simp only [hex, ↓reduceDIte]
  have hspec := Classical.choose_spec hex.exists
  exact huniq _ hspec.1 hspec.2

private lemma pow_entry_nonneg [DecidableEq V] {P : Matrix V V ℝ}
    (hP : ∀ i j, 0 ≤ P i j) (n : ℕ) (i j : V) : 0 ≤ (P ^ n) i j := by
  induction n generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (ih i k) (hP k j)

private lemma pow_pos_of_walk [DecidableEq V] {G : SimpleGraph V} {P : Matrix V V ℝ}
    (hP_nonneg : ∀ i j, 0 ≤ P i j) (hP_edge : ∀ i j, G.Adj i j → 0 < P i j)
    {u v : V} (w : G.Walk u v) : 0 < (P ^ w.length) u v := by
  induction w with
  | nil =>
    simp
  | @cons a b c hab w' ih =>
    rw [SimpleGraph.Walk.length_cons, pow_succ', Matrix.mul_apply]
    refine Finset.sum_pos' (fun k _ ↦ mul_nonneg (hP_nonneg a k) (pow_entry_nonneg hP_nonneg _ k c))
      ⟨b, Finset.mem_univ b, mul_pos (hP_edge a b hab) ih⟩

/-- Uniformization of a Markov generator `Q` with strictly positive rates on edges of a connected
graph `G` produces an irreducible stochastic matrix. -/
theorem isIrreducible_uniformizedChain_of_connected [DecidableEq V] [Nonempty V] {G : SimpleGraph V}
    (hconn : G.Connected) {Q : Matrix V V ℝ} (hQ : Q.IsMarkovGenerator)
    (hpos : ∀ i j, G.Adj i j → 0 < Q i j) :
    (Q.uniformizedChain (Q.maxDepartureRate + 1)).IsIrreducible := by
  set Λ : ℝ := Q.maxDepartureRate + 1
  have hΛ_gt : Q.maxDepartureRate < Λ := lt_add_one _
  have hΛ_pos : 0 < Λ := lt_of_le_of_lt (Matrix.maxDepartureRate_nonneg hQ.isMetzler) hΛ_gt
  have hP_stoch : ProbabilityTheory.IsStochasticMatrix (Q.uniformizedChain Λ) :=
    Matrix.isStochasticMatrix_uniformizedChain hQ hΛ_pos
      (fun i ↦ (Matrix.departureRate_le_maxDepartureRate Q i).trans hΛ_gt.le)
  have hP_diag : ∀ i, 0 < Q.uniformizedChain Λ i i := by
    intro i
    rw [Matrix.uniformizedChain_diag, hQ.diag_eq_neg_departureRate]
    have hdep : Q.departureRate i < Λ :=
      lt_of_le_of_lt (Matrix.departureRate_le_maxDepartureRate Q i) hΛ_gt
    have hmul : 1 + Λ⁻¹ * -Q.departureRate i = 1 - Q.departureRate i / Λ := by ring
    rw [hmul, sub_pos, div_lt_one hΛ_pos]
    exact hdep
  have hP_edge : ∀ i j, G.Adj i j → 0 < Q.uniformizedChain Λ i j := by
    intro i j hadj
    rw [Matrix.uniformizedChain_of_ne Q Λ hadj.ne]
    exact mul_pos (inv_pos.mpr hΛ_pos) (hpos i j hadj)
  rw [Matrix.isIrreducible_iff_exists_pow_pos hP_stoch.nonneg]
  intro i j
  obtain ⟨w⟩ := hconn i j
  rcases Nat.eq_zero_or_pos w.length with hlen | hlen
  · have hij : i = j := SimpleGraph.Walk.eq_of_length_eq_zero hlen
    subst hij
    exact ⟨1, zero_lt_one, by simpa using hP_diag i⟩
  · exact ⟨w.length, hlen, pow_pos_of_walk hP_stoch.nonneg hP_edge w⟩

/-- Uniqueness of stationary probability distribution when the uniformized chain is irreducible. -/
theorem unique_stationary_of_isIrreducible_uniformizedChain [DecidableEq V] [Nonempty V]
    {Q : Matrix V V ℝ} (hQ : Q.IsMarkovGenerator)
    (hirr : (Q.uniformizedChain (Q.maxDepartureRate + 1)).IsIrreducible)
    {π₁ π₂ : V → ℝ} (hπ₁ : ProbabilityTheory.IsProbDist π₁) (hstat₁ : π₁ ᵥ* Q = 0)
    (hπ₂ : ProbabilityTheory.IsProbDist π₂) (hstat₂ : π₂ ᵥ* Q = 0) :
    π₁ = π₂ := by
  set Λ : ℝ := Q.maxDepartureRate + 1
  have hΛ_gt : Q.maxDepartureRate < Λ := lt_add_one _
  have hΛ_ne : Λ ≠ 0 :=
    (lt_of_le_of_lt (Matrix.maxDepartureRate_nonneg hQ.isMetzler) hΛ_gt).ne'
  set P : Matrix V V ℝ := Q.uniformizedChain Λ
  have hst1 : ProbabilityTheory.IsStationaryMeasure P π₁ :=
    (Matrix.isStationaryMeasure_uniformizedChain_iff Q hΛ_ne π₁).mpr hstat₁
  have hst2 : ProbabilityTheory.IsStationaryMeasure P π₂ :=
    (Matrix.isStationaryMeasure_uniformizedChain_iff Q hΛ_ne π₂).mpr hstat₂
  have hπ₁_pos : ∀ i, 0 < π₁ i :=
    Matrix.IsIrreducible.pos_of_mulVec_eq_smul hirr.transpose hπ₁.nonneg
      (fun h0 ↦ by have := hπ₁.sum_eq_one; simp [h0] at this)
      (by rw [Matrix.mulVec_transpose, one_smul]; exact hst1)
  have hπ₂_ne : π₂ ≠ 0 := fun h0 ↦ by have := hπ₂.sum_eq_one; simp [h0] at this
  obtain ⟨c, _, hc⟩ := Matrix.IsIrreducible.exists_pos_eq_smul_of_mulVec_eq_smul
    hirr.transpose hπ₁_pos
    (by rw [Matrix.mulVec_transpose, one_smul]; exact hst1) hπ₂.nonneg hπ₂_ne
    (by rw [Matrix.mulVec_transpose, one_smul]; exact hst2)
  have hc1 : c = 1 := by
    have hsum := congr_arg (fun v : V → ℝ ↦ ∑ i, v i) hc
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hπ₁.sum_eq_one,
      hπ₂.sum_eq_one, mul_one] at hsum
    exact hsum.symm
  rw [hc, hc1, one_smul]

/-- For a reversible Arrhenius generator `Arr_G(W, B)` on a connected graph `G`, `stationaryDist`
coincides with `boltzmannDist W`. -/
theorem stationaryDist_arrheniusRateMatrix_eq_boltzmannDist {G : SimpleGraph V}
    (hconn : G.Connected) (W : V → ℝ) (B : V → V → ℝ)
    (hsymm : ∀ i j, G.Adj i j → B i j = B j i) :
    stationaryDist (arrheniusRateMatrix G W B) = boltzmannDist W := by
  classical
  have : Nonempty V := hconn.nonempty
  have hQ := isMarkovGenerator_arrheniusRateMatrix G W B
  have hirr := isIrreducible_uniformizedChain_of_connected hconn hQ fun i j hadj ↦ by
    rw [arrheniusRateMatrix_of_adj G W B hadj]
    exact Real.exp_pos _
  exact stationaryDist_eq_of_unique (isProbDist_boltzmannDist W)
    (vecMul_arrheniusRateMatrix_boltzmannDist G W B hsymm)
    (fun π' hπ' hstat' ↦ unique_stationary_of_isIrreducible_uniformizedChain hQ hirr
      hπ' hstat' (isProbDist_boltzmannDist W)
      (vecMul_arrheniusRateMatrix_boltzmannDist G W B hsymm))

/-- Local-global correlation `ρ(Q) = Corr(-log π_I, log q_I)` for uniformly random `I`. -/
noncomputable def localGlobalCorr (Q : Matrix V V ℝ) : ℝ :=
  ProbabilityTheory.empiricalCorrelation
    (fun i ↦ -Real.log (stationaryDist Q i))
    (fun i ↦ Real.log (exitRate Q i))

lemma localGlobalCorr_def (Q : Matrix V V ℝ) :
    localGlobalCorr Q =
      ProbabilityTheory.empiricalCorrelation
        (fun i ↦ -Real.log (stationaryDist Q i))
        (fun i ↦ Real.log (exitRate Q i)) := rfl

/-- Well-definedness of `ρ(Q)`: unique positive stationary distribution `π`, positive exit rates
`q`, and positive variance of both `-log π_I` and `log q_I`. -/
def WellDefinedCorr (Q : Matrix V V ℝ) : Prop :=
  (∃! π : V → ℝ, ProbabilityTheory.IsProbDist π ∧ π ᵥ* Q = 0) ∧
  (∀ i, 0 < stationaryDist Q i) ∧
  (∀ i, 0 < exitRate Q i) ∧
  0 < ProbabilityTheory.sampleVariance (fun i ↦ -Real.log (stationaryDist Q i)) ∧
  0 < ProbabilityTheory.sampleVariance (fun i ↦ Real.log (exitRate Q i))

lemma wellDefinedCorr_def (Q : Matrix V V ℝ) :
    WellDefinedCorr Q =
      ((∃! π : V → ℝ, ProbabilityTheory.IsProbDist π ∧ π ᵥ* Q = 0) ∧
       (∀ i, 0 < stationaryDist Q i) ∧
       (∀ i, 0 < exitRate Q i) ∧
       0 < ProbabilityTheory.sampleVariance (fun i ↦ -Real.log (stationaryDist Q i)) ∧
       0 < ProbabilityTheory.sampleVariance (fun i ↦ Real.log (exitRate Q i))) := rfl

/-- Universal bound `|ρ(Q)| ≤ 1` for every rate matrix `Q`. -/
theorem abs_localGlobalCorr_le_one (Q : Matrix V V ℝ) : |localGlobalCorr Q| ≤ 1 :=
  ProbabilityTheory.abs_empiricalCorrelation_le_one _ _

/-! ### 3. Neighbor barrier log-sum-exp and disordered energy landscapes -/

/-- Neighbor barrier log-sum-exp `A_i(B) = log ∑_{j ~ i} exp(-B_{ij})`. -/
noncomputable def barrierLogSum (G : SimpleGraph V) (B : V → V → ℝ) (i : V) : ℝ := by
  classical
  exact (G.neighborFinset i).logSumExp (fun j ↦ -B i j)

lemma barrierLogSum_def (G : SimpleGraph V) (B : V → V → ℝ) (i : V) :
    barrierLogSum G B i = by
      classical
      exact (G.neighborFinset i).logSumExp (fun j ↦ -B i j) := rfl

/-- For any vertex `i` with at least one neighbor, `log q_i = W_i + A_i(B)` for `Arr_G(W, B)`. -/
theorem log_exitRate_arrheniusRateMatrix (G : SimpleGraph V) (W : V → ℝ) (B : V → V → ℝ)
    {i j : V} (hadj : G.Adj i j) :
    Real.log (exitRate (arrheniusRateMatrix G W B) i) = W i + barrierLogSum G B i := by
  classical
  have hne : (G.neighborFinset i).Nonempty := ⟨j, (mem_neighborFinset G i j).mpr hadj⟩
  have hexit : exitRate (arrheniusRateMatrix G W B) i =
      Real.exp (W i) * ∑ k ∈ G.neighborFinset i, Real.exp (-B i k) := by
    rw [exitRate_arrheniusRateMatrix, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [sub_eq_add_neg, Real.exp_add]
  have hsum_pos : 0 < ∑ k ∈ G.neighborFinset i, Real.exp (-B i k) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hne
  rw [hexit, Real.log_mul (Real.exp_ne_zero _) hsum_pos.ne', Real.log_exp, barrierLogSum_def,
    Finset.logSumExp_def]

/-- On a connected graph with `2 ≤ |V|`, every vertex has at least one neighbor. -/
theorem exists_adj_of_connected {G : SimpleGraph V} (hconn : G.Connected)
    (hcard : 2 ≤ Fintype.card V) (i : V) : ∃ j, G.Adj i j := by
  have hne : ∃ k : V, k ≠ i := by
    by_contra! hall
    have hle : Fintype.card V ≤ 1 :=
      Fintype.card_le_one_iff.mpr fun a b ↦ (hall a).trans (hall b).symm
    omega
  obtain ⟨k, hki⟩ := hne
  obtain ⟨w⟩ := hconn i k
  cases w with
  | nil => exact absurd rfl hki
  | @cons _ b _ hab _ => exact ⟨b, hab⟩

/-- Reduction of `localGlobalCorr (Arr_G(W, B))` to `Corr(W_I, W_I + A_I)` on connected graphs. -/
theorem localGlobalCorr_arrheniusRateMatrix_eq {G : SimpleGraph V} (hconn : G.Connected)
    (hcard : 2 ≤ Fintype.card V) (W : V → ℝ) (B : V → V → ℝ)
    (hsymm : ∀ i j, G.Adj i j → B i j = B j i) :
    localGlobalCorr (arrheniusRateMatrix G W B) =
      ProbabilityTheory.empiricalCorrelation W (fun i ↦ W i + barrierLogSum G B i) := by
  have : Nonempty V := hconn.nonempty
  have hstat := stationaryDist_arrheniusRateMatrix_eq_boltzmannDist hconn W B hsymm
  have hlog_pi : (fun i ↦ -Real.log (stationaryDist (arrheniusRateMatrix G W B) i)) =
      fun i ↦ W i + Real.log (∑ k : V, Real.exp (-W k)) := by
    ext i; rw [hstat, neg_log_boltzmannDist]
  have hlog_q : (fun i ↦ Real.log (exitRate (arrheniusRateMatrix G W B) i)) =
      fun i ↦ W i + barrierLogSum G B i := by
    ext i
    obtain ⟨j, hadj⟩ := exists_adj_of_connected hconn hcard i
    exact log_exitRate_arrheniusRateMatrix G W B hadj
  rw [localGlobalCorr_def, hlog_pi, hlog_q,
    ProbabilityTheory.empiricalCorrelation_add_const_left]

/-- Equivalence characterizing `WellDefinedCorr (Arr_G(W, B))` on a connected graph with `n ≥ 2`
vertices and symmetric barriers `B`. -/
theorem wellDefinedCorr_arrheniusRateMatrix_iff {G : SimpleGraph V} (hconn : G.Connected)
    (hcard : 2 ≤ Fintype.card V) (W : V → ℝ) (B : V → V → ℝ)
    (hsymm : ∀ i j, G.Adj i j → B i j = B j i) :
    WellDefinedCorr (arrheniusRateMatrix G W B) ↔
      0 < ProbabilityTheory.sampleVariance W ∧
      0 < ProbabilityTheory.sampleVariance (fun i ↦ W i + barrierLogSum G B i) := by
  classical
  have : Nonempty V := hconn.nonempty
  have hQ := isMarkovGenerator_arrheniusRateMatrix G W B
  have hirr := isIrreducible_uniformizedChain_of_connected hconn hQ fun i j hadj ↦ by
    rw [arrheniusRateMatrix_of_adj G W B hadj]; exact Real.exp_pos _
  have hstat := stationaryDist_arrheniusRateMatrix_eq_boltzmannDist hconn W B hsymm
  have hlog_pi : (fun i ↦ -Real.log (stationaryDist (arrheniusRateMatrix G W B) i)) =
      fun i ↦ W i + Real.log (∑ k : V, Real.exp (-W k)) := by
    ext i; rw [hstat, neg_log_boltzmannDist]
  have hlog_q : (fun i ↦ Real.log (exitRate (arrheniusRateMatrix G W B) i)) =
      fun i ↦ W i + barrierLogSum G B i := by
    ext i
    obtain ⟨j, hadj⟩ := exists_adj_of_connected hconn hcard i
    exact log_exitRate_arrheniusRateMatrix G W B hadj
  rw [wellDefinedCorr_def]
  refine ⟨fun h ↦ ?_, fun ⟨hW, hWA⟩ ↦ ?_⟩
  · refine ⟨?_, ?_⟩
    · have h1 := h.2.2.2.1
      rwa [hlog_pi, ProbabilityTheory.sampleVariance_add_const] at h1
    · have h2 := h.2.2.2.2
      rwa [hlog_q] at h2
  · refine ⟨⟨boltzmannDist W, ⟨isProbDist_boltzmannDist W,
        vecMul_arrheniusRateMatrix_boltzmannDist G W B hsymm⟩,
      fun π' hπ' ↦ unique_stationary_of_isIrreducible_uniformizedChain hQ hirr
        hπ'.1 hπ'.2 (isProbDist_boltzmannDist W)
        (vecMul_arrheniusRateMatrix_boltzmannDist G W B hsymm)⟩,
      fun i ↦ by rw [hstat]; exact boltzmannDist_pos W i,
      fun i ↦ ?_, ?_, ?_⟩
    · obtain ⟨j, hadj⟩ := exists_adj_of_connected hconn hcard i
      exact exitRate_arrheniusRateMatrix_pos G W B hadj
    · rwa [hlog_pi, ProbabilityTheory.sampleVariance_add_const]
    · rwa [hlog_q]

/-- A `(σ_W, σ_B)`-disordered energy landscape on `G`: i.i.d. `N(0, σ_W^2)` well depths `W` and
symmetric edge barriers `B_{ij} = B_{ji} ~ N(0, σ_B^2)`. -/
structure IsDisorderedEnergyLandscape {Ω : Type*} [MeasurableSpace Ω]
    (G : SimpleGraph V) (σW σB : ℝ) (W : Ω → V → ℝ) (B : Ω → V → V → ℝ)
    (P : Measure Ω) : Prop where
  sigmaW_pos : 0 < σW
  sigmaB_pos : 0 < σB
  indep_W : ProbabilityTheory.iIndepFun (fun i ω ↦ W ω i) P
  law_W : ∀ i : V, ProbabilityTheory.HasLaw (fun ω ↦ W ω i)
    (ProbabilityTheory.gaussianReal 0 ⟨σW ^ 2, sq_nonneg σW⟩) P
  symm_B : ∀ ω i j, G.Adj i j → B ω i j = B ω j i
  law_B : ∀ i j, G.Adj i j → ProbabilityTheory.HasLaw (fun ω ↦ B ω i j)
    (ProbabilityTheory.gaussianReal 0 ⟨σB ^ 2, sq_nonneg σB⟩) P

end RateMatrices

/-- Separability of a disordered energy landscape `(W, B)` on `G`: there exist measurable
`f : ℝ → ℝ` and `σ > 0` such that for each vertex `i`, `(B_{ij} - f(W_i))_{j ~ i}` are i.i.d.
`N(0, σ^2)` and independent of `W_i`. -/
def IsSeparableDisorderedLandscape {Ω V : Type*} [MeasurableSpace Ω]
    (G : SimpleGraph V) (W : Ω → V → ℝ) (B : Ω → V → V → ℝ) (P : Measure Ω) : Prop :=
  ∃ (f : ℝ → ℝ) (σ : ℝ), Measurable f ∧ 0 < σ ∧
    ∀ i : V,
      ProbabilityTheory.iIndepFun
        (fun (j : G.neighborSet i) ω ↦ B ω i j.1 - f (W ω i)) P ∧
      (∀ j : G.neighborSet i,
        ProbabilityTheory.HasLaw (fun ω ↦ B ω i j.1 - f (W ω i))
          (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) ∧
      ProbabilityTheory.IndepFun (fun ω ↦ W ω i)
        (fun ω (j : G.neighborSet i) ↦ B ω i j.1 - f (W ω i)) P

lemma isSeparableDisorderedLandscape_def {Ω V : Type*} [MeasurableSpace Ω]
    (G : SimpleGraph V) (W : Ω → V → ℝ) (B : Ω → V → V → ℝ) (P : Measure Ω) :
    IsSeparableDisorderedLandscape G W B P ↔
      ∃ (f : ℝ → ℝ) (σ : ℝ), Measurable f ∧ 0 < σ ∧
        ∀ i : V,
          ProbabilityTheory.iIndepFun
            (fun (j : G.neighborSet i) ω ↦ B ω i j.1 - f (W ω i)) P ∧
          (∀ j : G.neighborSet i,
            ProbabilityTheory.HasLaw (fun ω ↦ B ω i j.1 - f (W ω i))
              (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) ∧
          ProbabilityTheory.IndepFun (fun ω ↦ W ω i)
            (fun ω (j : G.neighborSet i) ↦ B ω i j.1 - f (W ω i)) P := Iff.rfl

/-- `m`-th absolute central moment `μ_m(X) = E[|X - E[X]|^m]`. -/
noncomputable def centralMoment {Ω : Type*} [MeasurableSpace Ω]
    (m : ℕ) (X : Ω → ℝ) (P : Measure Ω) : ℝ :=
  ∫ ω, |X ω - ∫ ω', X ω' ∂P| ^ m ∂P

lemma centralMoment_def {Ω : Type*} [MeasurableSpace Ω]
    (m : ℕ) (X : Ω → ℝ) (P : Measure Ω) :
    centralMoment m X P = ∫ ω, |X ω - ∫ ω', X ω' ∂P| ^ m ∂P := rfl

/-- The second absolute central moment `centralMoment 2 X P` equals `ProbabilityTheory.variance X P`
for a.e.-measurable `X`. -/
theorem centralMoment_two_eq_variance {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ} {P : Measure Ω} (hX : AEMeasurable X P) :
    centralMoment 2 X P = ProbabilityTheory.variance X P := by
  rw [centralMoment_def, ProbabilityTheory.variance_eq_integral hX]
  congr 1
  ext ω
  exact sq_abs _

/-! ### 4. Non-vacuity witness on a concrete regular graph -/

/-- Non-vacuity check on the `6`-vertex complete graph `⊤ : SimpleGraph (Fin 6)` with zero barriers
and non-constant wells: `WellDefinedCorr` holds and `localGlobalCorr = 1`. -/
theorem exists_concrete_wellDefinedCorr_fin_six :
    ∃ (W : Fin 6 → ℝ) (B : Fin 6 → Fin 6 → ℝ),
      (⊤ : SimpleGraph (Fin 6)).Connected ∧
      (⊤ : SimpleGraph (Fin 6)).IsRegularOfDegree 5 ∧
      (∀ i j, (⊤ : SimpleGraph (Fin 6)).Adj i j → B i j = B j i) ∧
      WellDefinedCorr (arrheniusRateMatrix (⊤ : SimpleGraph (Fin 6)) W B) ∧
      localGlobalCorr (arrheniusRateMatrix (⊤ : SimpleGraph (Fin 6)) W B) = 1 := by
  let W : Fin 6 → ℝ := fun i ↦ (i : ℝ)
  let B : Fin 6 → Fin 6 → ℝ := 0
  have hconn : (⊤ : SimpleGraph (Fin 6)).Connected := SimpleGraph.connected_top
  have hreg : (⊤ : SimpleGraph (Fin 6)).IsRegularOfDegree 5 := fun v ↦ by
    fin_cases v <;> decide
  have hsymm : ∀ i j, (⊤ : SimpleGraph (Fin 6)).Adj i j → B i j = B j i := fun _ _ _ ↦ rfl
  have hA : barrierLogSum (⊤ : SimpleGraph (Fin 6)) B = fun _ ↦ Real.log 5 := by
    ext v
    rw [barrierLogSum_def, Finset.logSumExp_def]
    congr 1
    have hcard : ((⊤ : SimpleGraph (Fin 6)).neighborFinset v).card = 5 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      exact hreg v
    convert (show ∑ j ∈ (⊤ : SimpleGraph (Fin 6)).neighborFinset v, Real.exp (-B v j) = 5 by
      simp only [B, Pi.zero_apply, neg_zero, Real.exp_zero, Finset.sum_const, nsmul_eq_mul,
        mul_one]
      exact_mod_cast hcard)
  have hW_var : 0 < ProbabilityTheory.sampleVariance W := by
    rw [ProbabilityTheory.sampleVariance_pos_iff]
    refine ⟨0, 1, ?_⟩
    norm_num [W]
  have hWA_eq : (fun i ↦ W i + barrierLogSum (⊤ : SimpleGraph (Fin 6)) B i) =
      fun i ↦ W i + Real.log 5 := by
    ext i; rw [hA]
  have hWA_var : 0 < ProbabilityTheory.sampleVariance
      (fun i ↦ W i + barrierLogSum (⊤ : SimpleGraph (Fin 6)) B i) := by
    rw [hWA_eq, ProbabilityTheory.sampleVariance_add_const]
    exact hW_var
  have hwell : WellDefinedCorr (arrheniusRateMatrix (⊤ : SimpleGraph (Fin 6)) W B) :=
    (wellDefinedCorr_arrheniusRateMatrix_iff hconn (by decide) W B hsymm).mpr ⟨hW_var, hWA_var⟩
  have hcorr : localGlobalCorr (arrheniusRateMatrix (⊤ : SimpleGraph (Fin 6)) W B) = 1 := by
    rw [localGlobalCorr_arrheniusRateMatrix_eq hconn (by decide) W B hsymm, hWA_eq,
      ProbabilityTheory.empiricalCorrelation_add_const_right,
      ProbabilityTheory.empiricalCorrelation_self hW_var]
  exact ⟨W, B, hconn, hreg, hsymm, hwell, hcorr⟩

end Papers.arxiv_2508_04501
