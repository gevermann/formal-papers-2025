module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lasse Leskelä, Maximilien Dreveton,
   "Robust estimation of a Markov chain transition matrix from multiple sample paths",
   arXiv:2506.20325v2, https://arxiv.org/abs/2506.20325v2, DOI: https://doi.org/10.1111/stan.70023
   (Statistica Neerlandica 80(1):e70023, 2026). Original paper copyright (c) 2026 The Author(s).
   Statistica Neerlandica published by John Wiley & Sons Ltd on behalf of Netherlands Society for
   Statistics and Operations Research; licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md.
-/

public import PaperLib.InformationTheory.Renyi.DataProcessing
public import PaperLib.Probability.MarkovChain.RelaxationTime
public import PaperLib.Probability.MarkovChain.ReversibleBernstein
public import PaperLib.Probability.MarkovChain.WeightedLp
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Probability.Independence.Basic

import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Model Definitions, Ensemble Parameters, and Canonical Path Laws

Foundational definitions, stationary and pseudo-spectral gap theory, sample-path frequency
estimators, ensemble model parameters, and canonical finite-horizon Markov path and ensemble laws in
standard Lean axioms for multi-trajectory Markov chain estimation under heterogeneity and
nonstationarity.

## Main declarations

* **Stationary distributions and pseudo-spectral gaps**: `stationaryDist`,
  `existsUnique_stationaryDist`, `timeReversal`, `revSpectralGap`, `pseudoSpectralGap`,
  `symmetrizedMarkov_timeReversal_pow_mul_pow`, `secondEigenvalue_timeReversal_pow_mul_pow_nonneg`,
  `weightedL2OpNorm_pow_sub_stationaryProj_le`, `pseudoSpectralGap_pos`,
  `pseudoSpectralGap_le_one`, `exists_pos_nat_pseudoSpectralGap_eq`.
* **Sample counts and empirical estimators**: `rowStateCount`, `rowTransitionCount`, `stateCount`,
  `transitionCount`, `empiricalTransitionMatrix`, `empiricalDist`, `meanTransitionMatrix`,
  `stateCount_mul_meanTransitionMatrix_apply`, `empiricalTransitionMatrix_isStochasticMatrix`,
  `empiricalDist_isProbDist`, `meanTransitionMatrix_isStochasticMatrix`.
* **Matrix $\ell_\infty$ operator norm and ensemble parameters**: `pi_norm_eq_sup_abs`,
  `row_sum_abs_le_linfty_opNorm`, `linfty_opNorm_le_iff_of_nonneg`, `linfty_opNorm_eq_sup_sum`,
  `linfty_opNorm_sub_eq_two_mul_sup_tvDistVec`, `linfty_opNorm_sub_le_two_of_isStochasticMatrix`,
  `meanDeviation`, `maxDeviation`, `avgStationaryDist`, `avgMinStationaryDist`,
  `minPseudoSpectralGap`, `effectiveTime`, `vecMeasure`, `renyiDiv_two_vecMeasure_ne_top`,
  `renyiNonstationarity`.
* **Canonical ensemble path law and random-array bridge**: `markovPathWeight`, `markovPathLaw`,
  `markovPathLaw_eq_map_markovChainLaw`, `ensemblePathLaw`, `iIndepFun_ensemblePathLaw`,
  `IsMarkovChainRow`, `isMarkovChainRow_iff_measureReal_eq`, `isMarkovChainRow_ensemblePathLaw`,
  `IsMarkovChain`, `IsMarkovChainRow.isMarkovChain`,
  `exists_isProbDist_isMarkovChainRow_of_isMarkovChain`, `map_eq_ensemblePathLaw`,
  `measureReal_preimage_eq_ensemblePathLaw`.

## Source correspondence

In `Paper-2025-12-04-Revision1-Submitted.tex` (`arXiv:2506.20325v2`):
* `\label{sec:Model}`: `rowStateCount`, `rowTransitionCount`, `stateCount`,
  `transitionCount`, `empiricalTransitionMatrix`, `empiricalDist`, `markovPathWeight`,
  `markovPathLaw`, `ensemblePathLaw`, `IsMarkovChainRow`, `IsMarkovChain`,
  `map_eq_ensemblePathLaw`, `measureReal_preimage_eq_ensemblePathLaw`.
* `\label{sec:NonasymptoticErrorBoundsNew}`: `meanDeviation`, `maxDeviation`, `avgStationaryDist`,
  `avgMinStationaryDist`, `minPseudoSpectralGap`, `effectiveTime`, `vecMeasure`,
  `renyiNonstationarity`.
* `\label{sec:Notation}`: `stationaryDist`, `timeReversal`, `revSpectralGap`, `pseudoSpectralGap`,
  `pi_norm_eq_sup_abs`, `row_sum_abs_le_linfty_opNorm`, `linfty_opNorm_le_iff_of_nonneg`,
  `linfty_opNorm_eq_sup_sum`, `linfty_opNorm_sub_eq_two_mul_sup_tvDistVec`,
  `linfty_opNorm_sub_le_two_of_isStochasticMatrix`.
* `\label{sec:ConcentrationTransitionFrequencies}`: `meanTransitionMatrix`,
  `stateCount_mul_meanTransitionMatrix_apply`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset MeasureTheory Matrix ProbabilityTheory
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2506_20325

/-! ### 1. Stationary Distribution and Pseudo-Spectral Gap -/

section StationaryAndSpectralGap

/-- Every irreducible row-stochastic matrix on a nonempty finite state space admits a unique
stationary probability distribution. -/
theorem existsUnique_stationaryDist {Ω : Type*} [Fintype Ω] [Nonempty Ω] {P : Matrix Ω Ω ℝ}
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) :
    ∃! π : Ω → ℝ, IsProbDist π ∧ IsStationaryMeasure P π := by
  obtain ⟨r, _, v, hv, hPv⟩ := hIrr.transpose.exists_mulVec_eq_smul
  have hv_vec : v ᵥ* P = r • v := by rwa [Matrix.mulVec_transpose] at hPv
  have hs_pos : 0 < ∑ x : Ω, v x := Finset.sum_pos (fun x _ ↦ hv x) Finset.univ_nonempty
  have hsum_lhs : ∑ y : Ω, (v ᵥ* P) y = ∑ x : Ω, v x := by
    simp only [Matrix.vecMul, dotProduct]
    rw [Finset.sum_comm]
    calc ∑ x : Ω, ∑ y : Ω, v x * P x y
        = ∑ x : Ω, v x * ∑ y : Ω, P x y := Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum ..).symm
      _ = ∑ x : Ω, v x := Finset.sum_congr rfl fun x _ ↦ by rw [hP.row_sum x, mul_one]
  have hr1 : r = 1 := by
    have hsum_rhs : ∑ y : Ω, (r • v) y = r * ∑ x : Ω, v x := by
      simp [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    have heq : ∑ x : Ω, v x = r * ∑ x : Ω, v x := hsum_lhs.symm.trans (by rw [hv_vec, hsum_rhs])
    exact mul_right_cancel₀ hs_pos.ne' (by linarith)
  set s : ℝ := ∑ x : Ω, v x
  let π₀ : Ω → ℝ := fun x ↦ v x / s
  have hπ₀_prob : IsProbDist π₀ := by
    refine ⟨fun x ↦ div_nonneg (hv x).le hs_pos.le, ?_⟩
    simp only [π₀, ← Finset.sum_div]
    exact div_self hs_pos.ne'
  have hπ₀_stat : IsStationaryMeasure P π₀ := by
    rw [isStationaryMeasure_iff]
    ext y
    simp only [Matrix.vecMul, dotProduct, π₀, div_mul_eq_mul_div, ← Finset.sum_div]
    have hy := congrFun hv_vec y
    simp only [Matrix.vecMul, dotProduct, hr1, one_smul] at hy
    rw [hy]
  refine ⟨π₀, ⟨hπ₀_prob, hπ₀_stat⟩, fun π₁ ⟨hπ₁_prob, hπ₁_stat⟩ ↦ ?_⟩
  have hπ₀_pos : ∀ x : Ω, 0 < π₀ x := fun x ↦ div_pos (hv x) hs_pos
  have h0 : Pᵀ *ᵥ π₀ = (1 : ℝ) • π₀ := by
    rw [Matrix.mulVec_transpose, one_smul]; exact (isStationaryMeasure_iff P π₀).mp hπ₀_stat
  have h1 : Pᵀ *ᵥ π₁ = (1 : ℝ) • π₁ := by
    rw [Matrix.mulVec_transpose, one_smul]; exact (isStationaryMeasure_iff P π₁).mp hπ₁_stat
  obtain ⟨c, rfl⟩ := hIrr.transpose.exists_eq_smul_of_mulVec_eq_smul hπ₀_pos h0 h1
  have hc : c = 1 := by
    have hsum := hπ₁_prob.sum_eq_one
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hπ₀_prob.sum_eq_one, mul_one] at hsum
    exact hsum
  simp [hc]

/-- Stationary probability distribution of a square matrix $P$ on a finite state space $\Omega$,
defaulting to the uniform distribution when no stationary probability distribution exists. -/
noncomputable def stationaryDist {Ω : Type*} [Fintype Ω] (P : Matrix Ω Ω ℝ) : Ω → ℝ :=
  @dite _ (∃ π : Ω → ℝ, IsProbDist π ∧ IsStationaryMeasure P π) (Classical.propDecidable _)
    (fun h ↦ h.choose) (fun _ _ ↦ (Fintype.card Ω : ℝ)⁻¹)
lemma stationaryDist_def {Ω : Type*} [Fintype Ω] (P : Matrix Ω Ω ℝ) :
    stationaryDist P =
      @dite _ (∃ π : Ω → ℝ, IsProbDist π ∧ IsStationaryMeasure P π) (Classical.propDecidable _)
        (fun h ↦ h.choose) (fun _ _ ↦ (Fintype.card Ω : ℝ)⁻¹) := rfl
lemma stationaryDist_nonneg {Ω : Type*} [Fintype Ω] (P : Matrix Ω Ω ℝ) (x : Ω) :
    0 ≤ stationaryDist P x := by
  rw [stationaryDist_def]; split_ifs with h
  · exact h.choose_spec.1.nonneg x
  · positivity

/-- On any nonempty finite state space, `stationaryDist P` is unconditionally a probability
distribution. -/
theorem stationaryDist_isProbDist {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (P : Matrix Ω Ω ℝ) : IsProbDist (stationaryDist P) := by
  rw [stationaryDist_def]; split_ifs with h
  · exact h.choose_spec.1
  · exact ⟨fun _ ↦ by positivity, by simp [Finset.sum_const, nsmul_eq_mul]⟩

/-- For an irreducible row-stochastic matrix $P$, `stationaryDist P` is a stationary measure of
$P$. -/
theorem stationaryDist_isStationaryMeasure {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) :
    IsStationaryMeasure P (stationaryDist P) := by
  have hex : ∃ π : Ω → ℝ, IsProbDist π ∧ IsStationaryMeasure P π :=
    (existsUnique_stationaryDist hP hIrr).exists
  rw [stationaryDist_def]; split_ifs; exact hex.choose_spec.2

/-- Every entry of `stationaryDist P` is strictly positive when $P$ is irreducible and
row-stochastic. -/
theorem stationaryDist_pos {Ω : Type*} [Fintype Ω] [Nonempty Ω] {P : Matrix Ω Ω ℝ}
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) (x : Ω) : 0 < stationaryDist P x :=
  IsProbDist.pos_of_isIrreducible_of_isStationaryMeasure hIrr
    (stationaryDist_isStationaryMeasure hP hIrr) (stationaryDist_isProbDist P) x
lemma stationaryDist_ne_zero {Ω : Type*} [Fintype Ω] [Nonempty Ω] {P : Matrix Ω Ω ℝ}
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) (x : Ω) : stationaryDist P x ≠ 0 :=
  (stationaryDist_pos hP hIrr x).ne'

/-- Any stationary probability distribution of an irreducible row-stochastic matrix equals
`stationaryDist P`. -/
theorem eq_stationaryDist_of_isStationaryMeasure {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) {π : Ω → ℝ}
    (hπ : IsProbDist π) (hstat : IsStationaryMeasure P π) : π = stationaryDist P :=
  (existsUnique_stationaryDist hP hIrr).unique ⟨hπ, hstat⟩
    ⟨stationaryDist_isProbDist P, stationaryDist_isStationaryMeasure hP hIrr⟩

/-- Time-reversal matrix $P^*$ of $P$ with respect to `stationaryDist P`, with entries
$P^*_{i,j} = (\pi_j / \pi_i) P_{j,i}$. -/
noncomputable def timeReversal {Ω : Type*} [Fintype Ω] (P : Matrix Ω Ω ℝ) : Matrix Ω Ω ℝ :=
  ProbabilityTheory.weightedAdjoint (stationaryDist P) P
lemma timeReversal_def {Ω : Type*} [Fintype Ω] (P : Matrix Ω Ω ℝ) :
    timeReversal P = ProbabilityTheory.weightedAdjoint (stationaryDist P) P := rfl
@[simp, grind =] lemma timeReversal_apply {Ω : Type*} [Fintype Ω] (P : Matrix Ω Ω ℝ) (i j : Ω) :
    timeReversal P i j = (stationaryDist P j / stationaryDist P i) * P j i := rfl

/-- The time-reversal matrix $P^*$ of an irreducible row-stochastic matrix $P$ is row-stochastic. -/
theorem isStochasticMatrix_timeReversal {Ω : Type*} [Fintype Ω] [Nonempty Ω] {P : Matrix Ω Ω ℝ}
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) :
    IsStochasticMatrix (timeReversal P) :=
  ProbabilityTheory.isStochasticMatrix_weightedAdjoint hP
    (stationaryDist_isStationaryMeasure hP hIrr) (stationaryDist_pos hP hIrr)

/-- The stationary distribution of an irreducible row-stochastic matrix $P$ is also stationary for
its time reversal $P^*$. -/
theorem isStationaryMeasure_timeReversal {Ω : Type*} [Fintype Ω] [Nonempty Ω] {P : Matrix Ω Ω ℝ}
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) :
    IsStationaryMeasure (timeReversal P) (stationaryDist P) :=
  ProbabilityTheory.isStationaryMeasure_weightedAdjoint hP (stationaryDist_ne_zero hP hIrr)
lemma timeReversal_pow {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {P : Matrix Ω Ω ℝ}
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) (k : ℕ) :
    (timeReversal P) ^ k = ProbabilityTheory.weightedAdjoint (stationaryDist P) (P ^ k) :=
  ProbabilityTheory.weightedAdjoint_pow (stationaryDist_ne_zero hP hIrr) P k

/-- Spectral gap $\gamma_{\mathrm{rev}}(R) = 1 - \lambda_2(R)$ of a reversible matrix $R$. -/
noncomputable def revSpectralGap {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (R : Matrix Ω Ω ℝ) : ℝ := 1 - R.secondEigenvalue
lemma revSpectralGap_def {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (R : Matrix Ω Ω ℝ) :
    revSpectralGap R = 1 - R.secondEigenvalue := rfl

/-- Paulin's pseudo-spectral gap
$\gamma(P) = \sup_{k \ge 1} \gamma_{\mathrm{rev}}(P^{*k} P^k) / k$. -/
noncomputable def pseudoSpectralGap {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : Matrix Ω Ω ℝ) : ℝ :=
  sSup {r : ℝ | ∃ k : ℕ, 0 < k ∧ r = revSpectralGap ((timeReversal P) ^ k * P ^ k) / (k : ℝ)}
lemma pseudoSpectralGap_def {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (P : Matrix Ω Ω ℝ) :
    pseudoSpectralGap P = sSup {r : ℝ | ∃ k : ℕ, 0 < k ∧
      r = revSpectralGap ((timeReversal P) ^ k * P ^ k) / (k : ℝ)} := rfl

/-- The multiplicative reversibilization $P^{*k} P^k$ is row-stochastic. -/
theorem isStochasticMatrix_timeReversal_pow_mul_pow {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [Nonempty Ω] {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (k : ℕ) : IsStochasticMatrix ((timeReversal P) ^ k * P ^ k) :=
  ((isStochasticMatrix_timeReversal hP hIrr).pow k).mul (hP.pow k)

/-- The multiplicative reversibilization $P^{*k} P^k$ is reversible with respect to
`stationaryDist P`. -/
theorem isReversibleMeasure_timeReversal_pow_mul_pow {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [Nonempty Ω] {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (k : ℕ) : IsReversibleMeasure ((timeReversal P) ^ k * P ^ k) (stationaryDist P) := by
  rw [ProbabilityTheory.isReversibleMeasure_iff_weightedAdjoint_eq (stationaryDist_pos hP hIrr),
    timeReversal_pow hP hIrr k, ProbabilityTheory.weightedAdjoint_mul
      (stationaryDist_ne_zero hP hIrr), ProbabilityTheory.weightedAdjoint_involutive
      (stationaryDist_ne_zero hP hIrr)]

/-- Symmetrization of the multiplicative reversibilization $P^{*k} P^k$ factors as $B^\top B$ where
$B = (\mathrm{symmetrizedMarkov}\ P\ \pi)^k$. -/
theorem symmetrizedMarkov_timeReversal_pow_mul_pow {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [Nonempty Ω] {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (k : ℕ) : Matrix.symmetrizedMarkov ((timeReversal P) ^ k * P ^ k) (stationaryDist P) =
      (Matrix.symmetrizedMarkov P (stationaryDist P) ^ k)ᵀ *
        (Matrix.symmetrizedMarkov P (stationaryDist P) ^ k) := by
  set π := stationaryDist P
  have hpos : ∀ x : Ω, 0 < π x := stationaryDist_pos hP hIrr
  have hmul : ∀ A B : Matrix Ω Ω ℝ, Matrix.symmetrizedMarkov (A * B) π =
      Matrix.symmetrizedMarkov A π * Matrix.symmetrizedMarkov B π := fun A B ↦ by
    ext x z
    simp only [Matrix.symmetrizedMarkov_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hsy : √(π y) ≠ 0 := (Real.sqrt_pos.mpr (hpos y)).ne'
    have hsz : √(π z) ≠ 0 := (Real.sqrt_pos.mpr (hpos z)).ne'
    field_simp [hsy, hsz]
  rw [hmul, timeReversal_pow hP hIrr k, ProbabilityTheory.symmetrizedMarkov_weightedAdjoint hpos,
    ← Matrix.symmetrizedMarkov_pow hpos k]

/-- The second eigenvalue of the multiplicative reversibilization $P^{*k} P^k$ is nonnegative. -/
theorem secondEigenvalue_timeReversal_pow_mul_pow_nonneg {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [Nonempty Ω] {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (k : ℕ) : 0 ≤ ((timeReversal P) ^ k * P ^ k).secondEigenvalue := by
  set R := (timeReversal P) ^ k * P ^ k
  set π := stationaryDist P
  have hR : IsStochasticMatrix R := isStochasticMatrix_timeReversal_pow_mul_pow hP hIrr k
  have hrev : IsReversibleMeasure R π := isReversibleMeasure_timeReversal_pow_mul_pow hP hIrr k
  have hπ_prob : IsProbDist π := stationaryDist_isProbDist P
  have hπ : ∀ x : Ω, 0 < π x := stationaryDist_pos hP hIrr
  rcases subsingleton_or_nontrivial Ω with hsub | hnontriv
  · have hcard : Fintype.card Ω ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
    have hdim : Module.finrank ℝ (Matrix.meanZeroSubmodule π) = 0 := by
      have := Matrix.finrank_meanZeroSubmodule hπ_prob; omega
    have hcp : R.charpoly = Polynomial.X - Polynomial.C (1 : ℝ) := by
      rw [Matrix.charpoly_eq_X_sub_one_mul_prod_meanZeroEigenvalues hR hrev hπ_prob hπ]
      have hempty : IsEmpty (Fin (Module.finrank ℝ (Matrix.meanZeroSubmodule π))) := by
        rw [hdim]; infer_instance
      simp
    have hset : {r : ℝ | (r ≠ 1 ∧ R.charpoly.IsRoot r) ∨
        (r = 1 ∧ 2 ≤ R.charpoly.rootMultiplicity 1)} = ∅ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_or, not_and]
      rw [hcp]
      refine ⟨fun hne hr ↦ hne ?_, fun _ ↦ ?_⟩
      · simpa [Polynomial.IsRoot.def, sub_eq_zero] using hr
      · rw [Polynomial.rootMultiplicity_X_sub_C]; simp
    rw [Matrix.secondEigenvalue_def, hset, Real.sSup_empty]
  · rw [Matrix.secondEigenvalue_eq_sup'_meanZeroEigenvalues hR hrev hπ_prob hπ]
    obtain ⟨j₀, hj₀⟩ := Matrix.meanZeroFin_nonempty hπ_prob
    refine le_trans ?_ (Finset.le_sup' (Matrix.meanZeroEigenvalues hR hrev hπ) hj₀)
    set u : EuclideanSpace ℝ Ω := (Matrix.meanZeroEigenvectorBasis hR hrev hπ j₀ :
      EuclideanSpace ℝ Ω)
    have hu_eig := Matrix.mulVec_meanZeroEigenvectorBasis hR hrev hπ j₀
    have hu_norm : ‖u‖ = 1 :=
      (Matrix.meanZeroEigenvectorBasis hR hrev hπ).orthonormal.norm_eq_one j₀
    have hu_dot : dotProduct (⇑u) (⇑u) = 1 := by
      have hsq : ‖u‖ ^ 2 = 1 := by rw [hu_norm]; norm_num
      rwa [PiLp.norm_sq_eq_of_L2, show (∑ x : Ω, ‖u x‖ ^ 2) = dotProduct (⇑u) (⇑u) from
        Finset.sum_congr rfl fun x _ ↦ by simp [Real.norm_eq_abs, sq]] at hsq
    set B := Matrix.symmetrizedMarkov P π ^ k
    have hquad : dotProduct (⇑u) (Matrix.symmetrizedMarkov R π *ᵥ ⇑u) =
        dotProduct (B *ᵥ ⇑u) (B *ᵥ ⇑u) := by
      rw [symmetrizedMarkov_timeReversal_pow_mul_pow hP hIrr k, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
        dotProduct_comm]
    have hrhs : dotProduct (⇑u) (Matrix.symmetrizedMarkov R π *ᵥ ⇑u) =
        Matrix.meanZeroEigenvalues hR hrev hπ j₀ := by
      rw [hu_eig, dotProduct_smul, smul_eq_mul, hu_dot, mul_one]
    rw [← hrhs, hquad]; exact Finset.sum_nonneg fun x _ ↦ mul_self_nonneg _

/-- The reversible spectral gap of $P^{*k} P^k$ lies in $[0, 1]$. -/
theorem revSpectralGap_timeReversal_pow_mul_pow_mem_Icc {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [Nonempty Ω] {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (k : ℕ) : revSpectralGap ((timeReversal P) ^ k * P ^ k) ∈ Set.Icc (0 : ℝ) 1 := by
  rw [revSpectralGap_def, Set.mem_Icc]
  have hle1 :=
    Matrix.secondEigenvalue_le_one (isStochasticMatrix_timeReversal_pow_mul_pow hP hIrr k)
  have hge0 := secondEigenvalue_timeReversal_pow_mul_pow_nonneg hP hIrr k
  exact ⟨by linarith, by linarith⟩

/-- Operator-norm bridge on $L^2(\pi)$: the $k$-step centered contraction norm
$\|P^k - E_\pi\|_{L^2(\pi) \to L^2(\pi)}$ is at most $\sqrt{\lambda_2(P^{*k} P^k)}$. -/
theorem weightedL2OpNorm_pow_sub_stationaryProj_le {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [Nonempty Ω] {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (k : ℕ) : ProbabilityTheory.weightedL2OpNorm (stationaryDist P)
      (P ^ k - ProbabilityTheory.stationaryProj (stationaryDist P)) ≤
      Real.sqrt (((timeReversal P) ^ k * P ^ k).secondEigenvalue) := by
  set π := stationaryDist P
  set R := (timeReversal P) ^ k * P ^ k
  have hπ_prob : IsProbDist π := stationaryDist_isProbDist P
  have hπ : ∀ x : Ω, 0 < π x := stationaryDist_pos hP hIrr
  have hR : IsStochasticMatrix R := isStochasticMatrix_timeReversal_pow_mul_pow hP hIrr k
  have hrev : IsReversibleMeasure R π := isReversibleMeasure_timeReversal_pow_mul_pow hP hIrr k
  refine ProbabilityTheory.weightedL2OpNorm_le_of_mulVec_le (Real.sqrt_nonneg _) fun f ↦ ?_
  let c : ℝ := ∑ y : Ω, π y * f y
  let g : Ω → ℝ := fun x ↦ f x - c
  have hg_act : (P ^ k - ProbabilityTheory.stationaryProj π) *ᵥ f = P ^ k *ᵥ g := by
    ext x; rw [Matrix.sub_mulVec, Pi.sub_apply, ProbabilityTheory.stationaryProj_mulVec]
    simp only [Matrix.mulVec, dotProduct, g, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, (hP.pow k).row_sum x, one_mul, c]
  have hg_mean : l2Inner π g (fun _ ↦ 1) = 0 := by
    simp only [l2Inner_def, g, mul_one, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hπ_prob.sum_eq_one, one_mul, c, sub_self]
  have hg_var : ∑ x : Ω, π x * (g x) ^ 2 ≤ ∑ x : Ω, π x * (f x) ^ 2 := by
    have hexp : ∑ x : Ω, π x * (g x) ^ 2 = (∑ x : Ω, π x * (f x) ^ 2) - c ^ 2 := by
      simp_rw [show ∀ x : Ω, π x * (g x) ^ 2 = π x * (f x) ^ 2 - 2 * c * (π x * f x) + c ^ 2 * π x
        from fun x ↦ by simp only [g]; ring, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, hπ_prob.sum_eq_one]
      change (∑ x : Ω, π x * (f x) ^ 2) - 2 * c * c + c ^ 2 * 1 = _; ring
    nlinarith [sq_nonneg c]
  rw [hg_act, ProbabilityTheory.weightedL2Norm_def, ProbabilityTheory.weightedL2Norm_def,
    ← Real.sqrt_mul (secondEigenvalue_timeReversal_pow_mul_pow_nonneg hP hIrr k)]
  refine Real.sqrt_le_sqrt ?_
  have hinner_eq : ∑ x : Ω, π x * ((P ^ k *ᵥ g) x) ^ 2 = l2Inner π (R *ᵥ g) g := by
    calc ∑ x : Ω, π x * ((P ^ k *ᵥ g) x) ^ 2
        = l2Inner π (P ^ k *ᵥ g) (P ^ k *ᵥ g) := by
            simp only [l2Inner_def]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = l2Inner π g (ProbabilityTheory.weightedAdjoint π (P ^ k) *ᵥ (P ^ k *ᵥ g)) :=
            ProbabilityTheory.l2Inner_mulVec_eq_weightedAdjoint (fun x ↦ (hπ x).ne') (P ^ k) g _
      _ = l2Inner π (R *ᵥ g) g := by
            rw [← timeReversal_pow hP hIrr k, Matrix.mulVec_mulVec, l2Inner_comm]
  rw [hinner_eq]
  rcases subsingleton_or_nontrivial Ω with hsub | hnontriv
  · obtain ⟨x₀⟩ := ‹Nonempty Ω›
    have hg0 : g = 0 := by
      ext x; rw [Subsingleton.elim x x₀, Pi.zero_apply]
      have hm := hg_mean
      have hp1 : π x₀ = 1 := by
        have hs := hπ_prob.sum_eq_one; rwa [Fintype.sum_subsingleton _ x₀] at hs
      simp only [l2Inner_def, Fintype.sum_subsingleton _ x₀, hp1, one_mul, mul_one] at hm
      exact hm
    rw [hg0, Matrix.mulVec_zero, show l2Inner π 0 0 = 0 by simp [l2Inner_def]]
    exact mul_nonneg (secondEigenvalue_timeReversal_pow_mul_pow_nonneg hP hIrr k)
      (Finset.sum_nonneg fun x _ ↦ mul_nonneg (hπ_prob.nonneg x) (sq_nonneg _))
  · set v : EuclideanSpace ℝ Ω := WithLp.toLp 2 (fun x ↦ √(π x) * g x)
    have hv_mem : v ∈ Matrix.meanZeroSubmodule π :=
      (Matrix.mem_meanZeroSubmodule_mul_sqrt_iff hπ_prob.nonneg g).mpr hg_mean
    let b := Matrix.meanZeroEigenvectorBasis hR hrev hπ
    let T := Matrix.symmetrizedMarkovRestrict hR hrev hπ
    let w : Matrix.meanZeroSubmodule π := ⟨v, hv_mem⟩
    have hRv : WithLp.toLp 2 (fun x ↦ √(π x) * (R *ᵥ g) x) =
        ((T w : Matrix.meanZeroSubmodule π) : EuclideanSpace ℝ Ω) := by
      rw [Matrix.coe_symmetrizedMarkovRestrict_apply]; ext x
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.symmetrizedMarkov_apply,
        PiLp.toLp_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ ↦ by
        have hsy : √(π y) ≠ 0 := (Real.sqrt_pos.mpr (hπ y)).ne'
        change √(π x) * (R x y * g y) = √(π x) * R x y / √(π y) * (√(π y) * g y)
        field_simp [hsy]
    have hquad_le : l2Inner π (R *ᵥ g) g ≤ R.secondEigenvalue * ∑ x : Ω, π x * (g x) ^ 2 := by
      rw [Matrix.l2Inner_eq_inner_mul_sqrt hπ_prob.nonneg (R *ᵥ g) g, hRv,
        show (⟪((T w : Matrix.meanZeroSubmodule π) : EuclideanSpace ℝ Ω), v⟫) =
          ⟪T w, w⟫ from rfl]
      have hexp_inner : ⟪T w, w⟫ =
          ∑ j : Fin (Module.finrank ℝ (Matrix.meanZeroSubmodule π)),
            Matrix.meanZeroEigenvalues hR hrev hπ j * (⟪b j, w⟫) ^ 2 := by
        have hTw : T w = ∑ j, (b.repr w j) • T (b j) := by
          conv_lhs => rw [← b.sum_repr w, map_sum]
          exact Finset.sum_congr rfl fun j _ ↦ map_smul T _ _
        rw [hTw, sum_inner]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Matrix.apply_meanZeroEigenvectorBasis hR hrev hπ j, smul_smul,
          real_inner_smul_left, b.repr_apply_apply]
        ring
      have hnorm_w : ∑ x : Ω, π x * (g x) ^ 2 =
          ∑ j : Fin (Module.finrank ℝ (Matrix.meanZeroSubmodule π)), (⟪b j, w⟫) ^ 2 := by
        have hw_sq : ‖w‖ ^ 2 = ∑ x : Ω, π x * (g x) ^ 2 := by
          change ‖v‖ ^ 2 = _; rw [PiLp.norm_sq_eq_of_L2]
          exact Finset.sum_congr rfl fun x _ ↦ by
            rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hπ_prob.nonneg x)]
        rw [← hw_sq, ← b.sum_sq_norm_inner_right w]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]
      rw [hexp_inner, hnorm_w, Finset.mul_sum,
        Matrix.secondEigenvalue_eq_sup'_meanZeroEigenvalues hR hrev hπ_prob hπ]
      refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
        (Finset.le_sup' (Matrix.meanZeroEigenvalues hR hrev hπ) (Finset.mem_univ j)) (sq_nonneg _)
    exact hquad_le.trans (mul_le_mul_of_nonneg_left hg_var
      (secondEigenvalue_timeReversal_pow_mul_pow_nonneg hP hIrr k))

private lemma bddAbove_pseudoSpectralGap_set {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) :
    BddAbove {r : ℝ | ∃ k : ℕ, 0 < k ∧
      r = revSpectralGap ((timeReversal P) ^ k * P ^ k) / (k : ℝ)} := by
  refine ⟨1, ?_⟩; rintro r ⟨k, hk, rfl⟩
  have hmem := revSpectralGap_timeReversal_pow_mul_pow_mem_Icc hP hIrr k
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  exact (div_le_one (by positivity)).mpr (hmem.2.trans hk1)

/-- Each normalized $k$-step reversible gap $\gamma_{\mathrm{rev}}(P^{*k} P^k) / k$ is at most
`pseudoSpectralGap P`. -/
theorem div_le_pseudoSpectralGap {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) {k : ℕ}
    (hk : 0 < k) : revSpectralGap ((timeReversal P) ^ k * P ^ k) / (k : ℝ) ≤ pseudoSpectralGap P :=
  le_csSup (bddAbove_pseudoSpectralGap_set hP hIrr) ⟨k, hk, rfl⟩

/-- For any irreducible row-stochastic matrix $P$, `pseudoSpectralGap P` is nonnegative. -/
theorem pseudoSpectralGap_nonneg {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) :
    0 ≤ pseudoSpectralGap P :=
  (div_nonneg (revSpectralGap_timeReversal_pow_mul_pow_mem_Icc hP hIrr 1).1 (by positivity)).trans
    (div_le_pseudoSpectralGap hP hIrr zero_lt_one)

/-- For any irreducible row-stochastic matrix $P$, $\gamma(P) \le 1$. -/
theorem pseudoSpectralGap_le_one {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) :
    pseudoSpectralGap P ≤ 1 := by
  rw [pseudoSpectralGap_def]
  have hs : {r : ℝ | ∃ k : ℕ, 0 < k ∧
      r = revSpectralGap ((timeReversal P) ^ k * P ^ k) / (k : ℝ)}.Nonempty :=
    ⟨_, 1, zero_lt_one, rfl⟩
  refine csSup_le hs ?_; rintro r ⟨k, hk, rfl⟩
  have hmem := revSpectralGap_timeReversal_pow_mul_pow_mem_Icc hP hIrr k
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  exact (div_le_one (by positivity)).mpr (hmem.2.trans hk1)

/-- Every irreducible and aperiodic row-stochastic matrix on a nonempty finite state space has a
strictly positive pseudo-spectral gap. -/
theorem pseudoSpectralGap_pos {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hAper : P.IsAperiodic) : 0 < pseudoSpectralGap P := by
  have hPrim : P.IsPrimitive :=
    (Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic P).mpr ⟨hIrr, hAper⟩
  obtain ⟨k, hk, hPk_pos⟩ := hPrim.exists_pos_pow
  set R := (timeReversal P) ^ k * P ^ k
  have hπ_pos := stationaryDist_pos hP hIrr
  have hR_pos : ∀ i j : Ω, 0 < R i j := fun i j ↦ by
    simp only [R, Matrix.mul_apply, timeReversal_pow hP hIrr k,
      ProbabilityTheory.weightedAdjoint_apply]
    refine Finset.sum_pos (fun z _ ↦ ?_) Finset.univ_nonempty
    exact mul_pos (mul_pos (div_pos (hπ_pos z) (hπ_pos i)) (hPk_pos z i)) (hPk_pos z j)
  have hR_prim : R.IsPrimitive :=
    ⟨fun i j ↦ (hR_pos i j).le, 1, zero_lt_one, fun i j ↦ by simpa using hR_pos i j⟩
  have hlt : R.secondEigenvalue < 1 := Matrix.secondEigenvalue_lt_one_of_isPrimitive
    (isStochasticMatrix_timeReversal_pow_mul_pow hP hIrr k) hR_prim
  have hgap_pos : 0 < revSpectralGap R := by rw [revSpectralGap_def]; linarith
  exact (div_pos hgap_pos (Nat.cast_pos.mpr hk)).trans_le (div_le_pseudoSpectralGap hP hIrr hk)

/-- The supremum defining `pseudoSpectralGap P` is attained at some positive integer $k \ge 1$
whenever $P$ is irreducible and aperiodic. -/
theorem exists_pos_nat_pseudoSpectralGap_eq {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hAper : P.IsAperiodic) : ∃ k : ℕ, 0 < k ∧
      revSpectralGap ((timeReversal P) ^ k * P ^ k) / (k : ℝ) = pseudoSpectralGap P := by
  have hpos := pseudoSpectralGap_pos hP hIrr hAper
  rw [pseudoSpectralGap_def] at hpos
  have hs : {r : ℝ | ∃ k : ℕ, 0 < k ∧
      r = revSpectralGap ((timeReversal P) ^ k * P ^ k) / (k : ℝ)}.Nonempty :=
    ⟨_, 1, zero_lt_one, rfl⟩
  obtain ⟨r₀, ⟨k₀, hk₀, rfl⟩, hr₀_pos⟩ := exists_lt_of_lt_csSup hs hpos
  let g : ℕ → ℝ := fun k ↦ revSpectralGap ((timeReversal P) ^ k * P ^ k) / (k : ℝ)
  change 0 < g k₀ at hr₀_pos
  let K : ℕ := max k₀ (Nat.ceil (1 / g k₀) + 1)
  have h1K : 1 ≤ K := le_trans hk₀ (le_max_left _ _)
  have hne : (Finset.Icc 1 K).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, h1K⟩⟩
  obtain ⟨k_opt, hk_opt_mem, hk_opt_eq⟩ := Finset.exists_mem_eq_sup' hne g
  have hk_opt_pos : 0 < k_opt := (Finset.mem_Icc.mp hk_opt_mem).1
  have hk₀_mem : k₀ ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨hk₀, le_max_left _ _⟩
  have hg_k₀_le : g k₀ ≤ g k_opt := hk_opt_eq ▸ Finset.le_sup' g hk₀_mem
  refine ⟨k_opt, hk_opt_pos, le_antisymm (div_le_pseudoSpectralGap hP hIrr hk_opt_pos) ?_⟩
  rw [pseudoSpectralGap_def]
  refine csSup_le hs ?_
  rintro r ⟨k, hk, rfl⟩
  change g k ≤ g k_opt
  by_cases hkK : k ≤ K
  · exact hk_opt_eq ▸ Finset.le_sup' g (Finset.mem_Icc.mpr ⟨hk, hkK⟩)
  · push Not at hkK
    have hceil_lt : (1 / g k₀ : ℝ) < (k : ℝ) := by
      have h1 : (Nat.ceil (1 / g k₀) : ℝ) < (K : ℝ) := by
        have hle : Nat.ceil (1 / g k₀) + 1 ≤ K := le_max_right _ _
        exact_mod_cast Nat.lt_of_succ_le hle
      have h2 : (K : ℝ) < (k : ℝ) := by exact_mod_cast hkK
      exact (Nat.le_ceil (1 / g k₀)).trans_lt (h1.trans h2)
    have hk_pos_real : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hinv_lt : 1 / (k : ℝ) < g k₀ := by
      rw [div_lt_iff₀ hk_pos_real]
      have hm := (div_lt_iff₀ hr₀_pos).mp hceil_lt
      linarith
    have hgk_le : g k ≤ 1 / (k : ℝ) :=
      div_le_div_of_nonneg_right
        (revSpectralGap_timeReversal_pow_mul_pow_mem_Icc hP hIrr k).2 hk_pos_real.le
    exact (hgk_le.trans hinv_lt.le).trans hg_k₀_le

end StationaryAndSpectralGap

/-! ### 2. Data Array Counts, Empirical Estimators, and Ensemble Parameters -/

section CountsAndEstimators

/-- Number of visits $N_{m,i} = \sum_{t=0}^{T-1} \mathbf{1}(x_{m,t} = i)$ to state $i$ along
trajectory $m$ prior to the final time step. -/
noncomputable def rowStateCount {Ω : Type*} {M T : ℕ} (x : Fin M → Fin (T + 1) → Ω)
    (m : Fin M) (i : Ω) : ℕ :=
  ∑ t : Fin T, @ite ℕ (x m t.castSucc = i) (Classical.propDecidable _) 1 0
lemma rowStateCount_def {Ω : Type*} {M T : ℕ} (x : Fin M → Fin (T + 1) → Ω)
    (m : Fin M) (i : Ω) : rowStateCount x m i =
      ∑ t : Fin T, @ite ℕ (x m t.castSucc = i) (Classical.propDecidable _) 1 0 := rfl
lemma rowStateCount_eq_sum_ite {Ω : Type*} [DecidableEq Ω] {M T : ℕ}
    (x : Fin M → Fin (T + 1) → Ω) (m : Fin M) (i : Ω) :
    rowStateCount x m i = ∑ t : Fin T, if x m t.castSucc = i then 1 else 0 := by
  rw [rowStateCount_def]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl
lemma cast_rowStateCount_eq_sum_indicator {Ω : Type*} {M T : ℕ}
    (x : Fin M → Fin (T + 1) → Ω) (m : Fin M) (i : Ω) : (rowStateCount x m i : ℝ) =
      ∑ t : Fin T, ({i} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) (x m t.castSucc) := by
  rw [rowStateCount_def, Nat.cast_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases h : x m t.castSucc = i <;> simp [h]
lemma cast_rowStateCount_eq_sum_ite {Ω : Type*} [DecidableEq Ω] {M T : ℕ}
    (x : Fin M → Fin (T + 1) → Ω) (m : Fin M) (i : Ω) :
    (rowStateCount x m i : ℝ) = ∑ t : Fin T, if x m t.castSucc = i then (1 : ℝ) else 0 := by
  rw [rowStateCount_eq_sum_ite, Nat.cast_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp

/-- Number of transitions $N_{m,i,j} = \sum_{t=0}^{T-1} \mathbf{1}(x_{m,t} = i, x_{m,t+1} = j)$
from $i$ to $j$ along trajectory $m$. -/
noncomputable def rowTransitionCount {Ω : Type*} {M T : ℕ} (x : Fin M → Fin (T + 1) → Ω)
    (m : Fin M) (i j : Ω) : ℕ :=
  ∑ t : Fin T, @ite ℕ (x m t.castSucc = i ∧ x m t.succ = j) (Classical.propDecidable _) 1 0
lemma rowTransitionCount_def {Ω : Type*} {M T : ℕ} (x : Fin M → Fin (T + 1) → Ω)
    (m : Fin M) (i j : Ω) : rowTransitionCount x m i j =
      ∑ t : Fin T, @ite ℕ (x m t.castSucc = i ∧ x m t.succ = j) (Classical.propDecidable _) 1 0 :=
  rfl
lemma rowTransitionCount_eq_sum_ite {Ω : Type*} [DecidableEq Ω] {M T : ℕ}
    (x : Fin M → Fin (T + 1) → Ω) (m : Fin M) (i j : Ω) : rowTransitionCount x m i j =
      ∑ t : Fin T, if x m t.castSucc = i ∧ x m t.succ = j then 1 else 0 := by
  rw [rowTransitionCount_def]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl
lemma cast_rowTransitionCount_eq_sum_indicator {Ω : Type*} {M T : ℕ}
    (x : Fin M → Fin (T + 1) → Ω) (m : Fin M) (i j : Ω) : (rowTransitionCount x m i j : ℝ) =
      ∑ t : Fin T, ({i} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) (x m t.castSucc) *
        ({j} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) (x m t.succ) := by
  rw [rowTransitionCount_def, Nat.cast_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases hi : x m t.castSucc = i <;> by_cases hj : x m t.succ = j <;> simp [hi, hj]
lemma cast_rowTransitionCount_eq_sum_ite {Ω : Type*} [DecidableEq Ω] {M T : ℕ}
    (x : Fin M → Fin (T + 1) → Ω) (m : Fin M) (i j : Ω) : (rowTransitionCount x m i j : ℝ) =
      ∑ t : Fin T, if x m t.castSucc = i ∧ x m t.succ = j then (1 : ℝ) else 0 := by
  rw [rowTransitionCount_eq_sum_ite, Nat.cast_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp

/-- Total visit count $N_i = \sum_{m=1}^M N_{m,i}$ across all $M$ trajectories. -/
noncomputable def stateCount {Ω : Type*} {M T : ℕ} (x : Fin M → Fin (T + 1) → Ω) (i : Ω) : ℕ :=
  ∑ m : Fin M, rowStateCount x m i
lemma stateCount_def {Ω : Type*} {M T : ℕ} (x : Fin M → Fin (T + 1) → Ω) (i : Ω) :
    stateCount x i = ∑ m : Fin M, rowStateCount x m i := rfl
lemma cast_stateCount {Ω : Type*} {M T : ℕ} (x : Fin M → Fin (T + 1) → Ω) (i : Ω) :
    (stateCount x i : ℝ) = ∑ m : Fin M, (rowStateCount x m i : ℝ) := by
  rw [stateCount_def, Nat.cast_sum]

/-- Total transition count $N_{i,j} = \sum_{m=1}^M N_{m,i,j}$ across all $M$ trajectories. -/
noncomputable def transitionCount {Ω : Type*} {M T : ℕ} (x : Fin M → Fin (T + 1) → Ω)
    (i j : Ω) : ℕ := ∑ m : Fin M, rowTransitionCount x m i j
lemma transitionCount_def {Ω : Type*} {M T : ℕ} (x : Fin M → Fin (T + 1) → Ω) (i j : Ω) :
    transitionCount x i j = ∑ m : Fin M, rowTransitionCount x m i j := rfl
lemma cast_transitionCount {Ω : Type*} {M T : ℕ} (x : Fin M → Fin (T + 1) → Ω) (i j : Ω) :
    (transitionCount x i j : ℝ) = ∑ m : Fin M, (rowTransitionCount x m i j : ℝ) := by
  rw [transitionCount_def, Nat.cast_sum]
lemma rowTransitionCount_le_rowStateCount {Ω : Type*} {M T : ℕ}
    (x : Fin M → Fin (T + 1) → Ω) (m : Fin M) (i j : Ω) :
    rowTransitionCount x m i j ≤ rowStateCount x m i := by
  rw [rowTransitionCount_def, rowStateCount_def]; refine Finset.sum_le_sum fun t _ ↦ ?_
  by_cases hi : x m t.castSucc = i <;> by_cases hj : x m t.succ = j <;> simp [hi, hj]
lemma transitionCount_le_stateCount {Ω : Type*} {M T : ℕ}
    (x : Fin M → Fin (T + 1) → Ω) (i j : Ω) :
    transitionCount x i j ≤ stateCount x i :=
  Finset.sum_le_sum fun m _ ↦ rowTransitionCount_le_rowStateCount x m i j

/-- Along row $m$, summing transition counts out of state $i$ over all destination states $j$
recovers `rowStateCount x m i`. -/
theorem sum_rowTransitionCount_eq_rowStateCount {Ω : Type*} [Fintype Ω] {M T : ℕ}
    (x : Fin M → Fin (T + 1) → Ω) (m : Fin M) (i : Ω) :
    ∑ j : Ω, rowTransitionCount x m i j = rowStateCount x m i := by
  classical
  simp_rw [rowTransitionCount_eq_sum_ite, rowStateCount_eq_sum_ite]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases hi : x m t.castSucc = i <;> simp [hi]

/-- Summing total transition counts $N_{i,j}$ over $j \in \Omega$ equals the state visit count
$N_i$. -/
theorem sum_transitionCount_eq_stateCount {Ω : Type*} [Fintype Ω] {M T : ℕ}
    (x : Fin M → Fin (T + 1) → Ω) (i : Ω) :
    ∑ j : Ω, transitionCount x i j = stateCount x i := by
  simp_rw [transitionCount_def, stateCount_def]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ ↦ sum_rowTransitionCount_eq_rowStateCount x m i

/-- Summing `rowStateCount x m i` over all states $i \in \Omega$ equals $T$. -/
theorem sum_rowStateCount_eq {Ω : Type*} [Fintype Ω] {M T : ℕ}
    (x : Fin M → Fin (T + 1) → Ω) (m : Fin M) : ∑ i : Ω, rowStateCount x m i = T := by
  classical
  simp_rw [rowStateCount_eq_sum_ite]; rw [Finset.sum_comm]; simp

/-- Summing total state visit counts $N_i$ over all states $i \in \Omega$ equals $M T$. -/
theorem sum_stateCount_eq {Ω : Type*} [Fintype Ω] {M T : ℕ}
    (x : Fin M → Fin (T + 1) → Ω) : ∑ i : Ω, stateCount x i = M * T := by
  simp_rw [stateCount_def]; rw [Finset.sum_comm]; simp [sum_rowStateCount_eq]
lemma rowStateCount_le {Ω : Type*} {M T : ℕ} (x : Fin M → Fin (T + 1) → Ω) (m : Fin M) (i : Ω) :
    rowStateCount x m i ≤ T := by
  rw [rowStateCount_def]
  refine (Finset.sum_le_sum (g := fun _ ↦ 1) fun _ _ ↦ ?_).trans (by simp)
  split_ifs <;> omega
lemma stateCount_le {Ω : Type*} {M T : ℕ} (x : Fin M → Fin (T + 1) → Ω) (i : Ω) :
    stateCount x i ≤ M * T :=
  (Finset.sum_le_sum fun m _ ↦ rowStateCount_le x m i).trans (by simp)

/-- Empirical transition matrix $\hat{P}$ from an $M \times (T + 1)$ sample-path array $x$,
setting unvisited rows ($N_i = 0$) to the uniform distribution $1 / |\Omega|$. -/
noncomputable def empiricalTransitionMatrix {Ω : Type*} [Fintype Ω] {M T : ℕ}
    (x : Fin M → Fin (T + 1) → Ω) : Matrix Ω Ω ℝ :=
  Matrix.of fun i j ↦
    if 0 < stateCount x i then (transitionCount x i j : ℝ) / (stateCount x i : ℝ)
    else 1 / (Fintype.card Ω : ℝ)
lemma empiricalTransitionMatrix_def {Ω : Type*} [Fintype Ω] {M T : ℕ}
    (x : Fin M → Fin (T + 1) → Ω) : empiricalTransitionMatrix x = Matrix.of fun i j ↦
      if 0 < stateCount x i then (transitionCount x i j : ℝ) / (stateCount x i : ℝ)
      else 1 / (Fintype.card Ω : ℝ) := rfl
@[simp, grind =] lemma empiricalTransitionMatrix_apply {Ω : Type*} [Fintype Ω] {M T : ℕ}
    (x : Fin M → Fin (T + 1) → Ω) (i j : Ω) : empiricalTransitionMatrix x i j =
      if 0 < stateCount x i then (transitionCount x i j : ℝ) / (stateCount x i : ℝ)
      else 1 / (Fintype.card Ω : ℝ) := rfl

/-- On any nonempty finite state space, `empiricalTransitionMatrix x` is row-stochastic. -/
theorem empiricalTransitionMatrix_isStochasticMatrix {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {M T : ℕ} (x : Fin M → Fin (T + 1) → Ω) :
    IsStochasticMatrix (empiricalTransitionMatrix x) := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · simp only [empiricalTransitionMatrix_apply]; split_ifs <;> positivity
  · simp only [empiricalTransitionMatrix_apply]
    by_cases h : 0 < stateCount x i
    · simp only [h, ↓reduceIte, ← Finset.sum_div]
      have hsum : (∑ j : Ω, (transitionCount x i j : ℝ)) = (stateCount x i : ℝ) := by
        exact_mod_cast sum_transitionCount_eq_stateCount x i
      rw [hsum, div_self (Nat.cast_ne_zero.mpr h.ne')]
    · simp only [h, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hcard : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      field_simp [hcard]

/-- Empirical state-visit distribution $\hat{\pi}_i = N_i / (M T)$. -/
noncomputable def empiricalDist {Ω : Type*} {M T : ℕ}
    (x : Fin M → Fin (T + 1) → Ω) (i : Ω) : ℝ := (stateCount x i : ℝ) / ((M : ℝ) * (T : ℝ))
lemma empiricalDist_def {Ω : Type*} {M T : ℕ} (x : Fin M → Fin (T + 1) → Ω) :
    empiricalDist x = fun i ↦ (stateCount x i : ℝ) / ((M : ℝ) * (T : ℝ)) := rfl
@[simp, grind =] lemma empiricalDist_apply {Ω : Type*} {M T : ℕ} (x : Fin M → Fin (T + 1) → Ω)
    (i : Ω) : empiricalDist x i = (stateCount x i : ℝ) / ((M : ℝ) * (T : ℝ)) := rfl
lemma empiricalDist_nonneg {Ω : Type*} {M T : ℕ} (x : Fin M → Fin (T + 1) → Ω) (i : Ω) :
    0 ≤ empiricalDist x i := by rw [empiricalDist_apply]; positivity

/-- For $M, T > 0$, `empiricalDist x` is a probability distribution on $\Omega$. -/
theorem empiricalDist_isProbDist {Ω : Type*} [Fintype Ω] {M T : ℕ} (hM : 0 < M) (hT : 0 < T)
    (x : Fin M → Fin (T + 1) → Ω) : IsProbDist (empiricalDist x) := by
  refine ⟨empiricalDist_nonneg x, ?_⟩
  simp only [empiricalDist_apply, ← Finset.sum_div]
  have hsum : (∑ i : Ω, (stateCount x i : ℝ)) = (M : ℝ) * (T : ℝ) := by
    exact_mod_cast sum_stateCount_eq x
  rw [hsum, div_self (mul_ne_zero (Nat.cast_ne_zero.mpr hM.ne') (Nat.cast_ne_zero.mpr hT.ne'))]

/-- Visit-weighted mean transition matrix $\tilde{P}$ of an ensemble `P_ens` along sample array $x$,
with entries $\sum_m (N_{m,i} / N_i) P_{m,i,j}$ when $N_i > 0$ and $1 / |\Omega|$ otherwise. -/
noncomputable def meanTransitionMatrix {Ω : Type*} [Fintype Ω] {M T : ℕ}
    (P_ens : Fin M → Matrix Ω Ω ℝ) (x : Fin M → Fin (T + 1) → Ω) : Matrix Ω Ω ℝ :=
  Matrix.of fun i j ↦
    if 0 < stateCount x i then
      ∑ m : Fin M, ((rowStateCount x m i : ℝ) / (stateCount x i : ℝ)) * P_ens m i j
    else 1 / (Fintype.card Ω : ℝ)
lemma meanTransitionMatrix_def {Ω : Type*} [Fintype Ω] {M T : ℕ}
    (P_ens : Fin M → Matrix Ω Ω ℝ) (x : Fin M → Fin (T + 1) → Ω) :
    meanTransitionMatrix P_ens x = Matrix.of fun i j ↦
      if 0 < stateCount x i then
        ∑ m : Fin M, ((rowStateCount x m i : ℝ) / (stateCount x i : ℝ)) * P_ens m i j
      else 1 / (Fintype.card Ω : ℝ) := rfl
@[simp, grind =] lemma meanTransitionMatrix_apply {Ω : Type*} [Fintype Ω] {M T : ℕ}
    (P_ens : Fin M → Matrix Ω Ω ℝ) (x : Fin M → Fin (T + 1) → Ω) (i j : Ω) :
    meanTransitionMatrix P_ens x i j =
      if 0 < stateCount x i then
        ∑ m : Fin M, ((rowStateCount x m i : ℝ) / (stateCount x i : ℝ)) * P_ens m i j
      else 1 / (Fintype.card Ω : ℝ) := rfl

/-- Identity $N_i \tilde{P}_{i,j} = \sum_m N_{m,i} P_{m,i,j}$ valid regardless of whether
$N_i = 0$ or $N_i > 0$. -/
theorem stateCount_mul_meanTransitionMatrix_apply {Ω : Type*} [Fintype Ω] {M T : ℕ}
    (P_ens : Fin M → Matrix Ω Ω ℝ) (x : Fin M → Fin (T + 1) → Ω) (i j : Ω) :
    (stateCount x i : ℝ) * meanTransitionMatrix P_ens x i j =
      ∑ m : Fin M, (rowStateCount x m i : ℝ) * P_ens m i j := by
  rw [meanTransitionMatrix_apply]
  by_cases h : 0 < stateCount x i
  · simp only [h, ↓reduceIte, Finset.mul_sum]
    have hne : (stateCount x i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.ne'
    exact Finset.sum_congr rfl fun m _ ↦ by field_simp [hne]
  · have h0 : stateCount x i = 0 := Nat.eq_zero_of_not_pos h
    simp only [h0, Nat.cast_zero, zero_mul]
    have hall : ∀ m : Fin M, rowStateCount x m i = 0 := fun m ↦
      Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ m)).trans_eq h0)
    simp [hall]

/-- When every ensemble transition matrix `P_ens m` is row-stochastic on a nonempty finite state
space, `meanTransitionMatrix P_ens x` is row-stochastic. -/
theorem meanTransitionMatrix_isStochasticMatrix {Ω : Type*} [Fintype Ω] [Nonempty Ω] {M T : ℕ}
    {P_ens : Fin M → Matrix Ω Ω ℝ} (hP : ∀ m, IsStochasticMatrix (P_ens m))
    (x : Fin M → Fin (T + 1) → Ω) :
    IsStochasticMatrix (meanTransitionMatrix P_ens x) := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · simp only [meanTransitionMatrix_apply]
    split_ifs
    · exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (by positivity) ((hP m).nonneg i j)
    · positivity
  · simp only [meanTransitionMatrix_apply]
    by_cases h : 0 < stateCount x i
    · simp only [h, ↓reduceIte]
      rw [Finset.sum_comm]
      calc ∑ m : Fin M, ∑ j : Ω,
              ((rowStateCount x m i : ℝ) / (stateCount x i : ℝ)) * P_ens m i j
          = ∑ m : Fin M, ((rowStateCount x m i : ℝ) / (stateCount x i : ℝ)) *
              ∑ j : Ω, P_ens m i j :=
            Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum ..).symm
        _ = (∑ m : Fin M, (rowStateCount x m i : ℝ)) / (stateCount x i : ℝ) := by
            rw [Finset.sum_div]
            exact Finset.sum_congr rfl fun m _ ↦ by rw [(hP m).row_sum i, mul_one]
        _ = 1 := by
            rw [← cast_stateCount]
            exact div_self (Nat.cast_ne_zero.mpr h.ne')
    · simp only [h, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hcard : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      field_simp [hcard]

end CountsAndEstimators

/-! ### 3. Matrix $\ell_\infty$ Operator Norm and Ensemble Model Parameters -/

section MatrixLinftyAndEnsemble

open scoped Matrix.Norms.Operator

/-- Explicit supremum-norm formula $\|v\|_\infty = \max_i |v_i|$ on a nonempty finite state
space. -/
theorem pi_norm_eq_sup_abs {Ω : Type*} [Fintype Ω] [Nonempty Ω] (v : Ω → ℝ) :
    ‖v‖ = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |v i|) := by
  obtain ⟨i₀⟩ := ‹Nonempty Ω›
  have h0 : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |v i|) :=
    (abs_nonneg (v i₀)).trans (Finset.le_sup' (fun i ↦ |v i|) (Finset.mem_univ i₀))
  refine le_antisymm ((pi_norm_le_iff_of_nonneg h0).mpr fun i ↦ ?_)
    (Finset.sup'_le _ _ fun i _ ↦ (Real.norm_eq_abs (v i)).symm.trans_le (norm_le_pi_norm v i))
  rw [Real.norm_eq_abs]
  exact Finset.le_sup' (fun j ↦ |v j|) (Finset.mem_univ i)

/-- Every row's $\ell_1$ norm $\sum_j |A_{i,j}|$ is bounded above by $\|A\|_\infty$. -/
theorem row_sum_abs_le_linfty_opNorm {Ω : Type*} [Fintype Ω] (A : Matrix Ω Ω ℝ) (i : Ω) :
    ∑ j : Ω, |A i j| ≤ ‖A‖ := by
  rw [Matrix.linfty_opNorm_def,
    show ∑ j : Ω, |A i j| = ((∑ j : Ω, ‖A i j‖₊ : ℝ≥0) : ℝ) by simp [NNReal.coe_sum],
    NNReal.coe_le_coe]
  exact Finset.le_sup (f := fun k : Ω ↦ ∑ j : Ω, ‖A k j‖₊) (Finset.mem_univ i)

/-- For $c \ge 0$, $\|A\|_\infty \le c$ if and only if every row sum $\sum_j |A_{i,j}| \le c$. -/
theorem linfty_opNorm_le_iff_of_nonneg {Ω : Type*} [Fintype Ω] (A : Matrix Ω Ω ℝ) {c : ℝ}
    (hc : 0 ≤ c) : ‖A‖ ≤ c ↔ ∀ i : Ω, ∑ j : Ω, |A i j| ≤ c := by
  refine ⟨fun h i ↦ (row_sum_abs_le_linfty_opNorm A i).trans h, fun h ↦ ?_⟩
  rw [Matrix.linfty_opNorm_def]
  exact (NNReal.coe_le_coe.mpr (Finset.sup_le fun i _ ↦ NNReal.coe_le_coe.mp
    (by simpa [NNReal.coe_sum, Real.norm_eq_abs] using h i))).trans_eq (NNReal.coe_mk c hc)

/-- Explicit maximum-row-sum formula $\|A\|_\infty = \max_i \sum_j |A_{i,j}|$ on a nonempty finite
state space. -/
theorem linfty_opNorm_eq_sup_sum {Ω : Type*} [Fintype Ω] [Nonempty Ω] (A : Matrix Ω Ω ℝ) :
    ‖A‖ = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ∑ j : Ω, |A i j|) := by
  obtain ⟨i₀⟩ := ‹Nonempty Ω›
  have h0 : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ∑ j : Ω, |A i j|) :=
    (Finset.sum_nonneg fun j _ ↦ abs_nonneg (A i₀ j)).trans
      (Finset.le_sup' (fun i ↦ ∑ j : Ω, |A i j|) (Finset.mem_univ i₀))
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun i _ ↦ row_sum_abs_le_linfty_opNorm A i)
  rw [linfty_opNorm_le_iff_of_nonneg A h0]
  exact fun i ↦ Finset.le_sup' (fun k ↦ ∑ j : Ω, |A k j|) (Finset.mem_univ i)

/-- The $\ell_\infty$ operator distance $\|P - Q\|_\infty$ equals twice the largest rowwise total
variation distance $2 \max_i d_{\mathrm{tv}}(P_{i,:}, Q_{i,:})$. -/
theorem linfty_opNorm_sub_eq_two_mul_sup_tvDistVec {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (P Q : Matrix Ω Ω ℝ) : ‖P - Q‖ = 2 * Finset.univ.sup' Finset.univ_nonempty
      (fun i ↦ ProbabilityTheory.tvDistVec (P i) (Q i)) := by
  rw [linfty_opNorm_eq_sup_sum]
  have hrow : ∀ i : Ω, ∑ j : Ω, |(P - Q) i j| = 2 * tvDistVec (P i) (Q i) := fun i ↦ by
    simp only [Matrix.sub_apply, tvDistVec_apply]; ring
  refine le_antisymm (Finset.sup'_le _ _ fun i hi ↦ (hrow i).trans_le
    (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun k ↦ tvDistVec (P k) (Q k)) hi) zero_le_two)) ?_
  obtain ⟨i₀, hi₀, hsup⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ tvDistVec (P i) (Q i))
  exact (congrArg (2 * ·) hsup).trans_le ((hrow i₀).symm.trans_le
    (Finset.le_sup' (fun i ↦ ∑ j : Ω, |(P - Q) i j|) hi₀))

/-- For any two row-stochastic matrices $P$ and $Q$, $\|P - Q\|_\infty \le 2$. -/
theorem linfty_opNorm_sub_le_two_of_isStochasticMatrix {Ω : Type*} [Fintype Ω]
    {P Q : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) (hQ : IsStochasticMatrix Q) : ‖P - Q‖ ≤ 2 := by
  rw [linfty_opNorm_le_iff_of_nonneg (P - Q) zero_le_two]; intro i
  have hle : ∑ j : Ω, |(P - Q) i j| ≤ ∑ j : Ω, (P i j + Q i j) := Finset.sum_le_sum fun j _ ↦ by
    rw [Matrix.sub_apply]
    exact (abs_sub (P i j) (Q i j)).trans_eq
      (by rw [abs_of_nonneg (hP.nonneg i j), abs_of_nonneg (hQ.nonneg i j)])
  rw [Finset.sum_add_distrib, hP.row_sum i, hQ.row_sum i] at hle; linarith

/-- Mean transition-matrix deviation $\Delta_1 = \frac{1}{M} \sum_{m=1}^M \|P_m - P\|_\infty$. -/
noncomputable def meanDeviation {Ω : Type*} [Fintype Ω] {M : ℕ}
    (P_ens : Fin M → Matrix Ω Ω ℝ) (P : Matrix Ω Ω ℝ) : ℝ :=
  ((M : ℝ)⁻¹) * ∑ m : Fin M, ‖P_ens m - P‖
lemma meanDeviation_def {Ω : Type*} [Fintype Ω] {M : ℕ}
    (P_ens : Fin M → Matrix Ω Ω ℝ) (P : Matrix Ω Ω ℝ) :
    meanDeviation P_ens P = ((M : ℝ)⁻¹) * ∑ m : Fin M, ‖P_ens m - P‖ := rfl
lemma meanDeviation_nonneg {Ω : Type*} [Fintype Ω] {M : ℕ}
    (P_ens : Fin M → Matrix Ω Ω ℝ) (P : Matrix Ω Ω ℝ) : 0 ≤ meanDeviation P_ens P :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

/-- Maximum transition-matrix deviation $\Delta_\infty = \max_m \|P_m - P\|_\infty$. -/
noncomputable def maxDeviation {Ω : Type*} [Fintype Ω] {M : ℕ}
    (P_ens : Fin M → Matrix Ω Ω ℝ) (P : Matrix Ω Ω ℝ) : ℝ :=
  ↑(Finset.univ.sup fun m : Fin M ↦ ‖P_ens m - P‖₊)
lemma maxDeviation_def {Ω : Type*} [Fintype Ω] {M : ℕ}
    (P_ens : Fin M → Matrix Ω Ω ℝ) (P : Matrix Ω Ω ℝ) :
    maxDeviation P_ens P = ↑(Finset.univ.sup fun m : Fin M ↦ ‖P_ens m - P‖₊) := rfl
lemma maxDeviation_nonneg {Ω : Type*} [Fintype Ω] {M : ℕ}
    (P_ens : Fin M → Matrix Ω Ω ℝ) (P : Matrix Ω Ω ℝ) : 0 ≤ maxDeviation P_ens P := by
  rw [maxDeviation_def]; positivity
lemma norm_sub_le_maxDeviation {Ω : Type*} [Fintype Ω] {M : ℕ}
    (P_ens : Fin M → Matrix Ω Ω ℝ) (P : Matrix Ω Ω ℝ) (m : Fin M) :
    ‖P_ens m - P‖ ≤ maxDeviation P_ens P := by
  rw [maxDeviation_def, ← coe_nnNorm, NNReal.coe_le_coe]
  exact Finset.le_sup (f := fun k : Fin M ↦ ‖P_ens k - P‖₊) (Finset.mem_univ m)

private lemma coe_sup_eq_sup'_coe {M : ℕ} (hM : 0 < M) (f : Fin M → ℝ≥0) :
    ((Finset.univ.sup f : ℝ≥0) : ℝ) = Finset.univ.sup'
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hM)) (fun m ↦ (f m : ℝ)) := by
  let hne := Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hM)
  obtain ⟨m₀, hm₀, hsup⟩ := Finset.exists_mem_eq_sup' hne f
  rw [show Finset.univ.sup f = f m₀ from le_antisymm
    (Finset.sup_le fun m hm ↦ (Finset.le_sup' f hm).trans_eq hsup) (Finset.le_sup hm₀)]
  exact le_antisymm (Finset.le_sup' (fun m ↦ (f m : ℝ)) hm₀) (Finset.sup'_le hne _
    fun m hm ↦ NNReal.coe_le_coe.mpr ((Finset.le_sup' f hm).trans_eq hsup))

/-- For $M > 0$, `maxDeviation P_ens P` equals `Finset.sup'` of $\|P_m - P\|_\infty$. -/
theorem maxDeviation_eq_sup' {Ω : Type*} [Fintype Ω] {M : ℕ} (hM : 0 < M)
    (P_ens : Fin M → Matrix Ω Ω ℝ) (P : Matrix Ω Ω ℝ) : maxDeviation P_ens P =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hM))
        (fun m ↦ ‖P_ens m - P‖) :=
  (coe_sup_eq_sup'_coe hM (fun m ↦ ‖P_ens m - P‖₊)).trans
    (Finset.sup'_congr _ rfl fun m _ ↦ coe_nnNorm (P_ens m - P))

/-- For $M > 0$, the mean deviation $\Delta_1$ is at most the maximum deviation $\Delta_\infty$. -/
theorem meanDeviation_le_maxDeviation {Ω : Type*} [Fintype Ω] {M : ℕ} (hM : 0 < M)
    (P_ens : Fin M → Matrix Ω Ω ℝ) (P : Matrix Ω Ω ℝ) :
    meanDeviation P_ens P ≤ maxDeviation P_ens P :=
  (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun m _ ↦ norm_sub_le_maxDeviation P_ens P m
    ).trans_eq (by simp)) (by positivity)).trans_eq
    (inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hM.ne') _)

/-- Ensemble-averaged stationary distribution $\bar{\pi}(i) = \frac{1}{M} \sum_{m=1}^M \pi_m(i)$. -/
noncomputable def avgStationaryDist {Ω : Type*} [Fintype Ω] {M : ℕ}
    (P_ens : Fin M → Matrix Ω Ω ℝ) (i : Ω) : ℝ :=
  ((M : ℝ)⁻¹) * ∑ m : Fin M, stationaryDist (P_ens m) i
lemma avgStationaryDist_def {Ω : Type*} [Fintype Ω] {M : ℕ} (P_ens : Fin M → Matrix Ω Ω ℝ) :
    avgStationaryDist P_ens = fun i ↦ ((M : ℝ)⁻¹) * ∑ m : Fin M, stationaryDist (P_ens m) i := rfl
@[simp, grind =] lemma avgStationaryDist_apply {Ω : Type*} [Fintype Ω] {M : ℕ}
    (P_ens : Fin M → Matrix Ω Ω ℝ) (i : Ω) :
    avgStationaryDist P_ens i = ((M : ℝ)⁻¹) * ∑ m : Fin M, stationaryDist (P_ens m) i := rfl
lemma avgStationaryDist_nonneg {Ω : Type*} [Fintype Ω] {M : ℕ}
    (P_ens : Fin M → Matrix Ω Ω ℝ) (i : Ω) : 0 ≤ avgStationaryDist P_ens i :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ ↦ stationaryDist_nonneg (P_ens m) i)

/-- For $M > 0$ on a nonempty state space, `avgStationaryDist P_ens` is a probability vector. -/
theorem avgStationaryDist_isProbDist {Ω : Type*} [Fintype Ω] [Nonempty Ω] {M : ℕ} (hM : 0 < M)
    (P_ens : Fin M → Matrix Ω Ω ℝ) : IsProbDist (avgStationaryDist P_ens) := by
  refine ⟨avgStationaryDist_nonneg P_ens, ?_⟩
  simp only [avgStationaryDist_apply, ← Finset.mul_sum]; rw [Finset.sum_comm]
  have hsum : ∑ m : Fin M, ∑ i : Ω, stationaryDist (P_ens m) i = (M : ℝ) := by
    simp [(stationaryDist_isProbDist _).sum_eq_one]
  rw [hsum, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hM.ne')]
lemma avgStationaryDist_le_one {Ω : Type*} [Fintype Ω] [Nonempty Ω] {M : ℕ} (hM : 0 < M)
    (P_ens : Fin M → Matrix Ω Ω ℝ) (i : Ω) : avgStationaryDist P_ens i ≤ 1 := by
  have hprob := avgStationaryDist_isProbDist hM P_ens
  exact (Finset.single_le_sum (fun j _ ↦ hprob.nonneg j) (Finset.mem_univ i)).trans_eq
    hprob.sum_eq_one

/-- Positivity of `avgStationaryDist` for a nonempty ensemble of irreducible chains. -/
theorem avgStationaryDist_pos {Ω : Type*} [Fintype Ω] [Nonempty Ω] {M : ℕ} (hM : 0 < M)
    {P_ens : Fin M → Matrix Ω Ω ℝ} (hP : ∀ m, IsStochasticMatrix (P_ens m))
    (hIrr : ∀ m, (P_ens m).IsIrreducible) (i : Ω) : 0 < avgStationaryDist P_ens i :=
  mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hM))
    (Finset.sum_pos (fun m _ ↦ stationaryDist_pos (hP m) (hIrr m) i)
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hM)))

/-- Minimum ensemble-averaged stationary mass $\bar{\pi}_{\min} = \min_i \bar{\pi}(i)$. -/
noncomputable def avgMinStationaryDist {Ω : Type*} [Fintype Ω] [Nonempty Ω] {M : ℕ}
    (P_ens : Fin M → Matrix Ω Ω ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (avgStationaryDist P_ens)
lemma avgMinStationaryDist_def {Ω : Type*} [Fintype Ω] [Nonempty Ω] {M : ℕ}
    (P_ens : Fin M → Matrix Ω Ω ℝ) : avgMinStationaryDist P_ens =
      Finset.univ.inf' Finset.univ_nonempty (avgStationaryDist P_ens) := rfl
lemma avgMinStationaryDist_le {Ω : Type*} [Fintype Ω] [Nonempty Ω] {M : ℕ}
    (P_ens : Fin M → Matrix Ω Ω ℝ) (i : Ω) :
    avgMinStationaryDist P_ens ≤ avgStationaryDist P_ens i :=
  Finset.inf'_le (avgStationaryDist P_ens) (Finset.mem_univ i)
lemma avgMinStationaryDist_nonneg {Ω : Type*} [Fintype Ω] [Nonempty Ω] {M : ℕ}
    (P_ens : Fin M → Matrix Ω Ω ℝ) : 0 ≤ avgMinStationaryDist P_ens :=
  Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ avgStationaryDist_nonneg P_ens i
lemma avgMinStationaryDist_le_one {Ω : Type*} [Fintype Ω] [Nonempty Ω] {M : ℕ} (hM : 0 < M)
    (P_ens : Fin M → Matrix Ω Ω ℝ) : avgMinStationaryDist P_ens ≤ 1 :=
  (avgStationaryDist_isProbDist hM P_ens).inf'_le_one

/-- Strict positivity $\bar{\pi}_{\min} > 0$ for a nonempty ensemble of irreducible chains. -/
theorem avgMinStationaryDist_pos {Ω : Type*} [Fintype Ω] [Nonempty Ω] {M : ℕ} (hM : 0 < M)
    {P_ens : Fin M → Matrix Ω Ω ℝ} (hP : ∀ m, IsStochasticMatrix (P_ens m))
    (hIrr : ∀ m, (P_ens m).IsIrreducible) : 0 < avgMinStationaryDist P_ens :=
  (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ avgStationaryDist_pos hM hP hIrr i

/-- Minimum pseudo-spectral gap $\gamma_{\min} = \min_m \gamma(P_m)$ across `P_ens` ($0$ if
$M = 0$). -/
noncomputable def minPseudoSpectralGap {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {M : ℕ}
    (P_ens : Fin M → Matrix Ω Ω ℝ) : ℝ :=
  @dite _ (Nonempty (Fin M)) (Classical.propDecidable _)
    (fun h ↦ Finset.univ.inf' (@Finset.univ_nonempty (Fin M) _ h)
      (fun m ↦ pseudoSpectralGap (P_ens m))) (fun _ ↦ 0)
lemma minPseudoSpectralGap_def {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {M : ℕ}
    (P_ens : Fin M → Matrix Ω Ω ℝ) :
    minPseudoSpectralGap P_ens = @dite _ (Nonempty (Fin M)) (Classical.propDecidable _)
      (fun h ↦ Finset.univ.inf' (@Finset.univ_nonempty (Fin M) _ h)
        (fun m ↦ pseudoSpectralGap (P_ens m))) (fun _ ↦ 0) := rfl
lemma minPseudoSpectralGap_eq_inf' {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {M : ℕ} (hM : 0 < M)
    (P_ens : Fin M → Matrix Ω Ω ℝ) : minPseudoSpectralGap P_ens =
      Finset.univ.inf' (@Finset.univ_nonempty (Fin M) _ (Fin.pos_iff_nonempty.mp hM))
        (fun m ↦ pseudoSpectralGap (P_ens m)) := by
  rw [minPseudoSpectralGap_def]; split_ifs with h
  · rfl
  · exact absurd (Fin.pos_iff_nonempty.mp hM) h
lemma minPseudoSpectralGap_le {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {M : ℕ} (hM : 0 < M)
    (P_ens : Fin M → Matrix Ω Ω ℝ) (m : Fin M) :
    minPseudoSpectralGap P_ens ≤ pseudoSpectralGap (P_ens m) := by
  rw [minPseudoSpectralGap_eq_inf' hM]
  exact Finset.inf'_le (fun k ↦ pseudoSpectralGap (P_ens k)) (Finset.mem_univ m)

/-- Positivity $\gamma_{\min} > 0$ for a nonempty ensemble of irreducible aperiodic chains. -/
theorem minPseudoSpectralGap_pos {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {M : ℕ}
    (hM : 0 < M) {P_ens : Fin M → Matrix Ω Ω ℝ} (hP : ∀ m, IsStochasticMatrix (P_ens m))
    (hIrr : ∀ m, (P_ens m).IsIrreducible) (hAper : ∀ m, (P_ens m).IsAperiodic) :
    0 < minPseudoSpectralGap P_ens := by
  rw [minPseudoSpectralGap_eq_inf' hM]
  exact (Finset.lt_inf'_iff _).mpr fun m _ ↦ pseudoSpectralGap_pos (hP m) (hIrr m) (hAper m)

/-- Upper bound $\gamma_{\min} \le 1$ for a nonempty ensemble of irreducible chains. -/
theorem minPseudoSpectralGap_le_one {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {M : ℕ}
    (hM : 0 < M) {P_ens : Fin M → Matrix Ω Ω ℝ} (hP : ∀ m, IsStochasticMatrix (P_ens m))
    (hIrr : ∀ m, (P_ens m).IsIrreducible) : minPseudoSpectralGap P_ens ≤ 1 :=
  (minPseudoSpectralGap_le hM P_ens ⟨0, hM⟩).trans (pseudoSpectralGap_le_one (hP _) (hIrr _))

/-- Mixing-discounted effective time $T' = (\gamma_{\min} T) / (1 + 1 / (\gamma_{\min} T))$. -/
noncomputable def effectiveTime {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {M : ℕ}
    (P_ens : Fin M → Matrix Ω Ω ℝ) (T : ℕ) : ℝ :=
  (minPseudoSpectralGap P_ens * (T : ℝ)) / (1 + 1 / (minPseudoSpectralGap P_ens * (T : ℝ)))
lemma effectiveTime_def {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {M : ℕ}
    (P_ens : Fin M → Matrix Ω Ω ℝ) (T : ℕ) :
    effectiveTime P_ens T = (minPseudoSpectralGap P_ens * (T : ℝ)) /
      (1 + 1 / (minPseudoSpectralGap P_ens * (T : ℝ))) := rfl

/-- When $\gamma_{\min} > 0$ and $T > 0$, the effective time $T'$ is strictly positive. -/
theorem effectiveTime_pos {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {M : ℕ}
    {P_ens : Fin M → Matrix Ω Ω ℝ} {T : ℕ} (hγ : 0 < minPseudoSpectralGap P_ens) (hT : 0 < T) :
    0 < effectiveTime P_ens T := by
  rw [effectiveTime_def]
  have hγT : 0 < minPseudoSpectralGap P_ens * (T : ℝ) := mul_pos hγ (Nat.cast_pos.mpr hT)
  positivity

/-- For any nonempty ensemble of irreducible and aperiodic row-stochastic chains, $T' \le T$. -/
theorem effectiveTime_le {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {M : ℕ} (hM : 0 < M)
    {P_ens : Fin M → Matrix Ω Ω ℝ} (hP : ∀ m, IsStochasticMatrix (P_ens m))
    (hIrr : ∀ m, (P_ens m).IsIrreducible) (hAper : ∀ m, (P_ens m).IsAperiodic) (T : ℕ) :
    effectiveTime P_ens T ≤ (T : ℝ) := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp [effectiveTime_def]
  · rw [effectiveTime_def]
    have hγ_pos : 0 < minPseudoSpectralGap P_ens := minPseudoSpectralGap_pos hM hP hIrr hAper
    have hγ_le : minPseudoSpectralGap P_ens ≤ 1 := minPseudoSpectralGap_le_one hM hP hIrr
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
    have hγT_pos : 0 < minPseudoSpectralGap P_ens * (T : ℝ) := mul_pos hγ_pos hT_pos
    exact (div_le_self hγT_pos.le (le_add_of_nonneg_right (by positivity))).trans
      ((mul_le_mul_of_nonneg_right hγ_le hT_pos.le).trans_eq (one_mul _))

/-- Finite measure $\sum_{x \in \Omega} \mathrm{ofReal}(\mu(x)) \, \delta_x$ induced by $\mu$. -/
noncomputable def vecMeasure {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] (μ : Ω → ℝ) :
    Measure Ω := ∑ x : Ω, ENNReal.ofReal (μ x) • Measure.dirac x
lemma vecMeasure_def {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] (μ : Ω → ℝ) :
    vecMeasure μ = ∑ x : Ω, ENNReal.ofReal (μ x) • Measure.dirac x := rfl
lemma vecMeasure_apply {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] (μ : Ω → ℝ) {s : Set Ω}
    (hs : MeasurableSet s) :
    vecMeasure μ s = ∑ x : Ω, s.indicator (fun x ↦ ENNReal.ofReal (μ x)) x := by
  have hsum : ∀ (F : Finset Ω) (g : Ω → Measure Ω), (∑ x ∈ F, g x) s = ∑ x ∈ F, g x s := by
    intro F g; classical
    induction F using Finset.induction_on with
    | empty => simp
    | insert a F ha ih => simp [Finset.sum_insert ha, ih]
  rw [vecMeasure_def, hsum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' x hs]
  by_cases hx : x ∈ s <;> simp [hx]
@[simp, grind =] lemma vecMeasure_singleton {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Ω → ℝ) (x : Ω) :
    vecMeasure μ {x} = ENNReal.ofReal (μ x) := by
  classical
  rw [vecMeasure_apply μ (measurableSet_singleton x)]; simp [Set.indicator_singleton]

/-- When $\mu$ is a probability distribution, `vecMeasure μ` is a probability measure. -/
theorem isProbabilityMeasure_vecMeasure {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] {μ : Ω → ℝ}
    (hμ : IsProbDist μ) : IsProbabilityMeasure (vecMeasure μ) := by
  refine ⟨?_⟩; rw [vecMeasure_apply μ MeasurableSet.univ]; simp only [Set.indicator_univ]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hμ.nonneg x), hμ.sum_eq_one, ENNReal.ofReal_one]

/-- Support inclusion $\nu(x) = 0 \implies \mu(x) = 0$ for $\nu \ge 0$ yields
`vecMeasure μ ≪ vecMeasure ν`. -/
theorem vecMeasure_absolutelyContinuous {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] {μ ν : Ω → ℝ}
    (hν : ∀ x, 0 ≤ ν x) (h : ∀ x, ν x = 0 → μ x = 0) : vecMeasure μ ≪ vecMeasure ν := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hνs ↦ ?_
  rw [vecMeasure_apply ν hs, Finset.sum_eq_zero_iff] at hνs
  rw [vecMeasure_apply μ hs]; refine Finset.sum_eq_zero fun x hx ↦ ?_
  by_cases hxs : x ∈ s
  · have hx0 := hνs x hx; rw [Set.indicator_of_mem hxs, ENNReal.ofReal_eq_zero] at hx0
    simp [hxs, h x (le_antisymm hx0 (hν x))]
  · simp [hxs]

/-- Finiteness of $D_2(\mu \Vert \nu)$ between `vecMeasure μ` and `vecMeasure ν` when $\nu > 0$. -/
theorem renyiDiv_two_vecMeasure_ne_top {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] {μ ν : Ω → ℝ}
    (hμ : IsProbDist μ) (hν : IsProbDist ν) (hν_pos : ∀ x, 0 < ν x) :
    InformationTheory.renyiDiv 2 (vecMeasure μ) (vecMeasure ν) ≠ ∞ := by
  have : Nonempty Ω := hμ.nonempty
  have : IsProbabilityMeasure (vecMeasure μ) := isProbabilityMeasure_vecMeasure hμ
  have : IsProbabilityMeasure (vecMeasure ν) := isProbabilityMeasure_vecMeasure hν
  let ν_min : ℝ := Finset.univ.inf' Finset.univ_nonempty ν
  have hν_min_pos : 0 < ν_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun x _ ↦ hν_pos x
  let c : ℝ := ν_min⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hν_min_pos
  have hdom : ∀ s : Set Ω, MeasurableSet s →
      vecMeasure μ s ≤ (ENNReal.ofReal c • vecMeasure ν) s := fun s hs ↦ by
    rw [smul_apply, smul_eq_mul, vecMeasure_apply μ hs, vecMeasure_apply ν hs, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    by_cases hxs : x ∈ s
    · simp only [Set.indicator_of_mem hxs, ← ENNReal.ofReal_mul hc_pos.le]
      refine ENNReal.ofReal_le_ofReal ?_
      have hμ1 : μ x ≤ 1 :=
        (Finset.single_le_sum (fun y _ ↦ hμ.nonneg y) (Finset.mem_univ x)).trans_eq hμ.sum_eq_one
      exact hμ1.trans ((inv_mul_cancel₀ hν_min_pos.ne').symm.trans_le
        (mul_le_mul_of_nonneg_left (Finset.inf'_le ν (Finset.mem_univ x)) hc_pos.le))
    · simp [hxs]
  have hac : vecMeasure μ ≪ vecMeasure ν :=
    vecMeasure_absolutelyContinuous hν.nonneg fun x hx ↦ absurd hx (hν_pos x).ne'
  have hae : (vecMeasure μ).rnDeriv (vecMeasure ν) ≤ᵐ[vecMeasure ν] fun _ ↦ ENNReal.ofReal c :=
    ae_le_of_forall_setLIntegral_le_of_sigmaFinite
      (Measure.measurable_rnDeriv (vecMeasure μ) (vecMeasure ν)) fun s hs _ ↦
        (Measure.setLIntegral_rnDeriv_le s).trans ((hdom s hs).trans_eq (by simp [smul_eq_mul]))
  have hH_lt : InformationTheory.hellingerIntegral 2 (vecMeasure μ) (vecMeasure ν) < ∞ := by
    rw [InformationTheory.hellingerIntegral_of_pos_of_ac zero_lt_two hac]
    refine (lintegral_mono_ae (hae.mono fun _ hx ↦ ENNReal.rpow_le_rpow hx zero_le_two)).trans_lt ?_
    simp only [lintegral_const, measure_univ, mul_one]
    exact ENNReal.rpow_lt_top_of_nonneg zero_le_two ENNReal.ofReal_ne_top
  rw [InformationTheory.renyiDiv_of_ne two_ne_zero (by norm_num) ENNReal.ofNat_ne_top]
  have htr : ((2 : ℝ≥0∞).toReal - 1)⁻¹ = 1 := by norm_num
  rw [htr, EReal.coe_one, one_mul, ne_eq, EReal.toENNReal_eq_top_iff, ENNReal.log_eq_top_iff]
  exact hH_lt.ne

/-- Ensemble Rényi nonstationarity $\eta = \frac{1}{M} \sum_{m=1}^M D_2(\mu_m \Vert \pi_m)$. -/
noncomputable def renyiNonstationarity {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] {M : ℕ}
    (μ_ens : Fin M → Ω → ℝ) (P_ens : Fin M → Matrix Ω Ω ℝ) : ℝ :=
  ((M : ℝ)⁻¹) * ∑ m : Fin M,
    (InformationTheory.renyiDiv 2
      (vecMeasure (μ_ens m)) (vecMeasure (stationaryDist (P_ens m)))).toReal
lemma renyiNonstationarity_def {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] {M : ℕ}
    (μ_ens : Fin M → Ω → ℝ) (P_ens : Fin M → Matrix Ω Ω ℝ) :
    renyiNonstationarity μ_ens P_ens = ((M : ℝ)⁻¹) * ∑ m : Fin M,
      (InformationTheory.renyiDiv 2
        (vecMeasure (μ_ens m)) (vecMeasure (stationaryDist (P_ens m)))).toReal := rfl
lemma renyiNonstationarity_nonneg {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] {M : ℕ}
    (μ_ens : Fin M → Ω → ℝ) (P_ens : Fin M → Matrix Ω Ω ℝ) :
    0 ≤ renyiNonstationarity μ_ens P_ens :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)

/-- When every chain starts from its stationary distribution ($\mu_m = \pi_m$), $\eta = 0$. -/
theorem renyiNonstationarity_stationary_eq_zero {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] {M : ℕ}
    {μ_ens : Fin M → Ω → ℝ} {P_ens : Fin M → Matrix Ω Ω ℝ}
    (hμ : μ_ens = fun m ↦ stationaryDist (P_ens m)) : renyiNonstationarity μ_ens P_ens = 0 := by
  subst hμ; rw [renyiNonstationarity_def]
  rcases isEmpty_or_nonempty Ω with hempty | hne
  · have hzero : ∀ m : Fin M, vecMeasure (stationaryDist (P_ens m)) = 0 :=
      fun _ ↦ by simp [vecMeasure_def]
    have hd0 : InformationTheory.renyiDiv 2 (0 : Measure Ω) 0 = 0 := by
      rw [InformationTheory.renyiDiv_of_ne two_ne_zero (by norm_num) ENNReal.ofNat_ne_top,
        InformationTheory.hellingerIntegral_of_pos_of_ac
          (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) Measure.AbsolutelyContinuous.rfl]
      have htr : ((2 : ℝ≥0∞).toReal - 1)⁻¹ = 1 := by norm_num
      rw [htr, EReal.coe_one, one_mul, show ∫⁻ _ : Ω, (0 : Measure Ω).rnDeriv 0 _ ^
        (2 : ℝ≥0∞).toReal ∂0 = 0 by simp, ENNReal.log_zero, EReal.toENNReal_eq_zero_iff]
      exact bot_le
    simp [hzero, hd0]
  · have : ∀ m : Fin M, IsProbabilityMeasure (vecMeasure (stationaryDist (P_ens m))) :=
      fun m ↦ isProbabilityMeasure_vecMeasure (stationaryDist_isProbDist (P_ens m))
    simp [InformationTheory.renyiDiv_self]

end MatrixLinftyAndEnsemble

/-! ### 4. Canonical Finite-Horizon Markov Path Law and Ensemble Law -/

section EnsemblePathLaw

/-- Finite-horizon Markov path weight $\mu(p_0) \prod_{t=0}^{T-1} P(p_t, p_{t+1})$. -/
noncomputable def markovPathWeight {Ω : Type*} (μ : Ω → ℝ) (P : Matrix Ω Ω ℝ) {T : ℕ}
    (p : Fin (T + 1) → Ω) : ℝ := μ (p 0) * ∏ t : Fin T, P (p t.castSucc) (p t.succ)
lemma markovPathWeight_def {Ω : Type*} (μ : Ω → ℝ) (P : Matrix Ω Ω ℝ) {T : ℕ}
    (p : Fin (T + 1) → Ω) :
    markovPathWeight μ P p = μ (p 0) * ∏ t : Fin T, P (p t.castSucc) (p t.succ) := rfl
lemma markovPathWeight_nonneg {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} {P : Matrix Ω Ω ℝ}
    (hμ : IsProbDist μ) (hP : IsStochasticMatrix P) {T : ℕ} (p : Fin (T + 1) → Ω) :
    0 ≤ markovPathWeight μ P p :=
  mul_nonneg (hμ.nonneg _) (Finset.prod_nonneg fun _ _ ↦ hP.nonneg _ _)

private lemma sum_markovPathWeight {Ω : Type*} [Fintype Ω] (ν : Ω → ℝ) {P : Matrix Ω Ω ℝ}
    (hP : IsStochasticMatrix P) (T : ℕ) :
    ∑ p : Fin (T + 1) → Ω, markovPathWeight ν P p = ∑ x : Ω, ν x := by
  induction T with
  | zero =>
    simp only [markovPathWeight_def, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    exact (Equiv.funUnique (Fin 1) Ω).sum_comp ν
  | succ T ih =>
    rw [← (Fin.snocEquiv (fun _ : Fin (T + 2) ↦ Ω)).sum_comp (markovPathWeight ν P),
      Fintype.sum_prod_type, Finset.sum_comm]
    have hstep : ∀ (q : Fin (T + 1) → Ω) (x : Ω),
        markovPathWeight ν P (Fin.snoc q x) = markovPathWeight ν P q * P (q (Fin.last T)) x := by
      intro q x; simp only [markovPathWeight_def]
      have h0 : (Fin.snoc q x : Fin (T + 2) → Ω) 0 = q 0 := by
        rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
      rw [h0, Fin.prod_univ_castSucc, mul_assoc]; congr 2
      · refine Finset.prod_congr rfl fun s _ ↦ ?_
        rw [Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc]
      · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
    simp_rw [Fin.snocEquiv, Equiv.coe_fn_mk, hstep, ← Finset.mul_sum, hP.row_sum, mul_one]
    exact ih

/-- When $\mu$ is a probability distribution and $P$ is row-stochastic, path weights sum to $1$. -/
theorem sum_markovPathWeight_eq_one {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} {P : Matrix Ω Ω ℝ}
    (hμ : IsProbDist μ) (hP : IsStochasticMatrix P) (T : ℕ) :
    ∑ p : Fin (T + 1) → Ω, markovPathWeight μ P p = 1 :=
  (sum_markovPathWeight μ hP T).trans hμ.sum_eq_one

/-- Canonical finite-horizon Markov path law on $\Omega^{T+1}$. -/
noncomputable def markovPathLaw {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] (μ : Ω → ℝ)
    (P : Matrix Ω Ω ℝ) (T : ℕ) : Measure (Fin (T + 1) → Ω) :=
  ∑ p : Fin (T + 1) → Ω, ENNReal.ofReal (markovPathWeight μ P p) • Measure.dirac p
lemma markovPathLaw_def {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] (μ : Ω → ℝ)
    (P : Matrix Ω Ω ℝ) (T : ℕ) : markovPathLaw μ P T =
      ∑ p : Fin (T + 1) → Ω, ENNReal.ofReal (markovPathWeight μ P p) • Measure.dirac p := rfl

/-- When $\mu$ is a probability vector and $P$ is row-stochastic, `markovPathLaw μ P T` is a
probability measure. -/
theorem isProbabilityMeasure_markovPathLaw {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    {μ : Ω → ℝ} {P : Matrix Ω Ω ℝ} (hμ : IsProbDist μ) (hP : IsStochasticMatrix P) (T : ℕ) :
    IsProbabilityMeasure (markovPathLaw μ P T) :=
  isProbabilityMeasure_vecMeasure
    ⟨markovPathWeight_nonneg hμ hP, sum_markovPathWeight_eq_one hμ hP T⟩
@[simp, grind =] lemma markovPathLaw_singleton {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] (μ : Ω → ℝ) (P : Matrix Ω Ω ℝ) {T : ℕ}
    (p : Fin (T + 1) → Ω) :
    markovPathLaw μ P T {p} = ENNReal.ofReal (markovPathWeight μ P p) :=
  vecMeasure_singleton (markovPathWeight μ P) p

/-- Finite-sum expectation formula under `markovPathLaw μ P T`. -/
theorem integral_markovPathLaw_eq_sum {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {μ : Ω → ℝ} {P : Matrix Ω Ω ℝ} (hμ : IsProbDist μ)
    (hP : IsStochasticMatrix P) (T : ℕ) (F : (Fin (T + 1) → Ω) → ℝ) :
    ∫ p, F p ∂(markovPathLaw μ P T) = ∑ p : Fin (T + 1) → Ω, markovPathWeight μ P p * F p := by
  have : IsProbabilityMeasure (markovPathLaw μ P T) := isProbabilityMeasure_markovPathLaw hμ hP T
  rw [integral_fintype Integrable.of_finite]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [smul_eq_mul, Measure.real, markovPathLaw_singleton,
    ENNReal.toReal_ofReal (markovPathWeight_nonneg hμ hP p)]

/-- Finite-sum real-measure formula for any event $S \subseteq \Omega^{T+1}$. -/
theorem measureReal_markovPathLaw_eq_sum {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {μ : Ω → ℝ} {P : Matrix Ω Ω ℝ} (hμ : IsProbDist μ)
    (hP : IsStochasticMatrix P) (T : ℕ) (S : Set (Fin (T + 1) → Ω)) :
    (markovPathLaw μ P T).real S = ∑ p : Fin (T + 1) → Ω, S.indicator (markovPathWeight μ P) p := by
  have : IsProbabilityMeasure (markovPathLaw μ P T) := isProbabilityMeasure_markovPathLaw hμ hP T
  rw [show (markovPathLaw μ P T).real S =
      ∫ p, S.indicator (fun _ ↦ (1 : ℝ)) p ∂(markovPathLaw μ P T) by
        rw [integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul, mul_one],
    integral_markovPathLaw_eq_sum hμ hP T]
  exact Finset.sum_congr rfl fun p _ ↦ by by_cases hp : p ∈ S <;> simp [hp]

/-- Prefix-pushforward bridge from `TauCeti.Probability.markovChainLaw` to `markovPathLaw`. -/
theorem markovPathLaw_eq_map_markovChainLaw {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] {μ : Ω → ℝ} {P : Matrix Ω Ω ℝ}
    (hμ : IsProbDist μ) (hP : IsStochasticMatrix P) (T : ℕ) :
    markovPathLaw μ P T = (TauCeti.Probability.markovChainLaw
      (ProbabilityTheory.probVecMeasure μ hμ.nonneg hμ.sum_eq_one)
      (ProbabilityTheory.stochasticMatrixKernel P hP.nonneg hP.row_sum)).map
        (fun ω (t : Fin (T + 1)) ↦ ω t.1) := by
  have : IsProbabilityMeasure (markovPathLaw μ P T) := isProbabilityMeasure_markovPathLaw hμ hP T
  let Q₀ := TauCeti.Probability.markovChainLaw
    (ProbabilityTheory.probVecMeasure μ hμ.nonneg hμ.sum_eq_one)
    (ProbabilityTheory.stochasticMatrixKernel P hP.nonneg hP.row_sum)
  let proj : (ℕ → Ω) → (Fin (T + 1) → Ω) := fun ω t ↦ ω t.1
  have hproj : Measurable proj := measurable_pi_iff.mpr fun t ↦ measurable_pi_apply t.1
  have : IsProbabilityMeasure (Q₀.map proj) :=
    ⟨by rw [Measure.map_apply hproj MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  ext S _
  refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ S) (measure_ne_top _ S)).mp ?_
  change (markovPathLaw μ P T).real S = (Q₀.map proj).real S
  rw [measureReal_markovPathLaw_eq_sum hμ hP T S, Measure.real,
    Measure.map_apply hproj MeasurableSet.of_discrete, ← Measure.real]
  exact (ProbabilityTheory.measureReal_markovChainLaw_prefix
    hμ.nonneg hμ.sum_eq_one hP.nonneg hP.row_sum T S).symm

/-- Canonical joint law $\bigotimes_{m=1}^M \mathrm{markovPathLaw}(\mu_m, P_m, T)$ on
$\Omega^{M \times (T+1)}$. -/
noncomputable def ensemblePathLaw {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] {M : ℕ}
    (μ_ens : Fin M → Ω → ℝ) (P_ens : Fin M → Matrix Ω Ω ℝ) (T : ℕ) :
    Measure (Fin M → Fin (T + 1) → Ω) := Measure.pi (fun m ↦ markovPathLaw (μ_ens m) (P_ens m) T)
lemma ensemblePathLaw_def {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] {M : ℕ}
    (μ_ens : Fin M → Ω → ℝ) (P_ens : Fin M → Matrix Ω Ω ℝ) (T : ℕ) :
    ensemblePathLaw μ_ens P_ens T = Measure.pi (fun m ↦ markovPathLaw (μ_ens m) (P_ens m) T) := rfl

/-- `ensemblePathLaw μ_ens P_ens T` is a probability measure for valid ensemble parameters. -/
theorem isProbabilityMeasure_ensemblePathLaw {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] {M : ℕ}
    {μ_ens : Fin M → Ω → ℝ} {P_ens : Fin M → Matrix Ω Ω ℝ}
    (hμ : ∀ m, IsProbDist (μ_ens m)) (hP : ∀ m, IsStochasticMatrix (P_ens m)) (T : ℕ) :
    IsProbabilityMeasure (ensemblePathLaw μ_ens P_ens T) := by
  rw [ensemblePathLaw_def]
  have : ∀ m, IsProbabilityMeasure (markovPathLaw (μ_ens m) (P_ens m) T) :=
    fun m ↦ isProbabilityMeasure_markovPathLaw (hμ m) (hP m) T
  infer_instance

/-- Under `ensemblePathLaw μ_ens P_ens T`, the $M$ trajectory rows are mutually independent. -/
theorem iIndepFun_ensemblePathLaw {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] {M : ℕ}
    {μ_ens : Fin M → Ω → ℝ} {P_ens : Fin M → Matrix Ω Ω ℝ}
    (hμ : ∀ m, IsProbDist (μ_ens m)) (hP : ∀ m, IsStochasticMatrix (P_ens m)) (T : ℕ) :
    iIndepFun (fun m (x : Fin M → Fin (T + 1) → Ω) ↦ x m) (ensemblePathLaw μ_ens P_ens T) := by
  rw [ensemblePathLaw_def]
  have : ∀ m, IsProbabilityMeasure (markovPathLaw (μ_ens m) (P_ens m) T) :=
    fun m ↦ isProbabilityMeasure_markovPathLaw (hμ m) (hP m) T
  exact ProbabilityTheory.iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id

/-- Predicate that $Y : E \to \Omega^{T+1}$ is measurable with law `markovPathLaw μ P T`. -/
def IsMarkovChainRow {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] {E : Type*} [MeasurableSpace E]
    (P₀ : Measure E) {T : ℕ} (Y : E → Fin (T + 1) → Ω) (μ : Ω → ℝ) (P : Matrix Ω Ω ℝ) : Prop :=
  Measurable Y ∧ P₀.map Y = markovPathLaw μ P T
lemma isMarkovChainRow_def {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] {E : Type*}
    [MeasurableSpace E] (P₀ : Measure E) {T : ℕ} (Y : E → Fin (T + 1) → Ω) (μ : Ω → ℝ)
    (P : Matrix Ω Ω ℝ) :
    IsMarkovChainRow P₀ Y μ P ↔ Measurable Y ∧ P₀.map Y = markovPathLaw μ P T := Iff.rfl

/-- Characterization of `IsMarkovChainRow` on a probability space via finite-path probabilities. -/
theorem isMarkovChainRow_iff_measureReal_eq {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {E : Type*} [MeasurableSpace E] (P₀ : Measure E)
    [IsProbabilityMeasure P₀] {T : ℕ} {Y : E → Fin (T + 1) → Ω} {μ : Ω → ℝ}
    {P : Matrix Ω Ω ℝ} (hμ : IsProbDist μ) (hP : IsStochasticMatrix P) : IsMarkovChainRow P₀ Y μ P ↔
      Measurable Y ∧ ∀ p : Fin (T + 1) → Ω, P₀.real {e | Y e = p} = markovPathWeight μ P p := by
  refine ⟨fun ⟨hY, hmap⟩ ↦ ⟨hY, fun p ↦ ?_⟩, fun ⟨hY, hreal⟩ ↦ ⟨hY, ?_⟩⟩
  · have hp : P₀.real {e | Y e = p} = (P₀.map Y).real {p} := by
      rw [Measure.real, Measure.real, Measure.map_apply hY (measurableSet_singleton p)]; rfl
    rw [hp, hmap, Measure.real, markovPathLaw_singleton,
      ENNReal.toReal_ofReal (markovPathWeight_nonneg hμ hP p)]
  · have hsing : ∀ p : Fin (T + 1) → Ω, (P₀.map Y) {p} = markovPathLaw μ P T {p} := fun p ↦ by
      rw [Measure.map_apply hY (measurableSet_singleton p), markovPathLaw_singleton, ← hreal p,
        Measure.real, ENNReal.ofReal_toReal (measure_ne_top P₀ _)]; rfl
    ext S _; rw [← Set.Finite.coe_toFinset S.toFinite, ← sum_measure_singleton,
      ← sum_measure_singleton]; exact Finset.sum_congr rfl fun p _ ↦ hsing p

/-- Each row coordinate under `ensemblePathLaw μ_ens P_ens T` satisfies `IsMarkovChainRow`. -/
theorem isMarkovChainRow_ensemblePathLaw {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] {M : ℕ}
    {μ_ens : Fin M → Ω → ℝ} {P_ens : Fin M → Matrix Ω Ω ℝ}
    (hμ : ∀ m, IsProbDist (μ_ens m)) (hP : ∀ m, IsStochasticMatrix (P_ens m))
    (T : ℕ) (m : Fin M) : IsMarkovChainRow (ensemblePathLaw μ_ens P_ens T)
      (fun x : Fin M → Fin (T + 1) → Ω ↦ x m) (μ_ens m) (P_ens m) := by
  refine ⟨measurable_pi_apply m, ?_⟩; rw [ensemblePathLaw_def]
  have : ∀ k, IsProbabilityMeasure (markovPathLaw (μ_ens k) (P_ens k) T) :=
    fun k ↦ isProbabilityMeasure_markovPathLaw (hμ k) (hP k) T
  exact (MeasureTheory.measurePreserving_eval
    (fun k ↦ markovPathLaw (μ_ens k) (P_ens k) T) m).map_eq

/-- Predicate that $Y : E \to \Omega^{T+1}$ is a Markov chain with transition matrix $P$. -/
def IsMarkovChain {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] {E : Type*} [MeasurableSpace E]
    (P₀ : Measure E) {T : ℕ} (Y : E → Fin (T + 1) → Ω) (P : Matrix Ω Ω ℝ) : Prop :=
  IsMarkovChainRow P₀ Y (fun x ↦ P₀.real {e | Y e 0 = x}) P
lemma isMarkovChain_def {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] {E : Type*}
    [MeasurableSpace E] (P₀ : Measure E) {T : ℕ} (Y : E → Fin (T + 1) → Ω) (P : Matrix Ω Ω ℝ) :
    IsMarkovChain P₀ Y P ↔ IsMarkovChainRow P₀ Y (fun x ↦ P₀.real {e | Y e 0 = x}) P := Iff.rfl

/-- Any `IsMarkovChainRow` with probability initial distribution $\mu$ and row-stochastic $P$
satisfies `IsMarkovChain`. -/
theorem IsMarkovChainRow.isMarkovChain {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {E : Type*} [MeasurableSpace E] {P₀ : Measure E}
    {T : ℕ} {Y : E → Fin (T + 1) → Ω} {μ : Ω → ℝ}
    {P : Matrix Ω Ω ℝ} (hμ : IsProbDist μ) (hP : IsStochasticMatrix P)
    (h : IsMarkovChainRow P₀ Y μ P) : IsMarkovChain P₀ Y P := by
  have hinit : (fun x ↦ P₀.real {e | Y e 0 = x}) = μ := by
    ext x; have hpre : P₀.real {e : E | Y e 0 = x} =
        (P₀.map Y).real {p : Fin (T + 1) → Ω | p 0 = x} := by
      rw [Measure.real, Measure.real, Measure.map_apply h.1 MeasurableSet.of_discrete]; rfl
    rw [hpre, h.2, measureReal_markovPathLaw_eq_sum hμ hP T]
    have hind : ∀ p : Fin (T + 1) → Ω,
        ({p : Fin (T + 1) → Ω | p 0 = x} : Set _).indicator (markovPathWeight μ P) p =
          markovPathWeight (({x} : Set Ω).indicator μ) P p := fun p ↦ by
      by_cases hp : p 0 = x <;> simp [markovPathWeight_def, hp]
    simp_rw [hind]; rw [sum_markovPathWeight _ hP T]; classical simp [Set.indicator_singleton]
  rwa [isMarkovChain_def, hinit]

/-- Every `IsMarkovChain` on a probability space admits an `IsProbDist` initial distribution. -/
theorem exists_isProbDist_isMarkovChainRow_of_isMarkovChain {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] {E : Type*} [MeasurableSpace E]
    {P₀ : Measure E} [IsProbabilityMeasure P₀] {T : ℕ} {Y : E → Fin (T + 1) → Ω}
    {P : Matrix Ω Ω ℝ} (h : IsMarkovChain P₀ Y P) :
    ∃ μ : Ω → ℝ, IsProbDist μ ∧ IsMarkovChainRow P₀ Y μ P := by
  refine ⟨fun x ↦ P₀.real {e | Y e 0 = x}, ⟨fun _ ↦ measureReal_nonneg, ?_⟩, h⟩
  let Y₀ : E → Ω := fun e ↦ Y e 0
  have hY₀ : Measurable Y₀ := (measurable_pi_apply 0).comp h.1
  have : IsProbabilityMeasure (P₀.map Y₀) :=
    ⟨by rw [Measure.map_apply hY₀ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hterm : ∀ x : Ω, P₀.real {e | Y e 0 = x} = (P₀.map Y₀).real {x} := fun x ↦ by
    rw [Measure.real, Measure.real, Measure.map_apply hY₀ (measurableSet_singleton x)]; rfl
  simp_rw [hterm, Measure.real]
  rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _), sum_measure_singleton]; simp

/-- Joint-law identification `P₀.map X = ensemblePathLaw μ_ens P_ens T` for independent rows. -/
theorem map_eq_ensemblePathLaw {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] {E : Type*}
    [MeasurableSpace E] {P₀ : Measure E} {M T : ℕ} {X : E → Fin M → Fin (T + 1) → Ω}
    {μ_ens : Fin M → Ω → ℝ} {P_ens : Fin M → Matrix Ω Ω ℝ}
    (hIndep : iIndepFun (fun m e ↦ X e m) P₀)
    (hRow : ∀ m, IsMarkovChainRow P₀ (fun e ↦ X e m) (μ_ens m) (P_ens m)) :
    Measurable X ∧ P₀.map X = ensemblePathLaw μ_ens P_ens T := by
  refine ⟨measurable_pi_iff.mpr fun m ↦ (hRow m).1, ?_⟩
  rw [ensemblePathLaw_def, hIndep.map_fun_eq_pi_map fun m ↦ (hRow m).1.aemeasurable]
  congr 1; ext m : 1; exact (hRow m).2

/-- Event-probability transfer from an arbitrary probability space to `ensemblePathLaw`. -/
theorem measureReal_preimage_eq_ensemblePathLaw {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {E : Type*} [MeasurableSpace E] {P₀ : Measure E} {M T : ℕ}
    {X : E → Fin M → Fin (T + 1) → Ω} {μ_ens : Fin M → Ω → ℝ} {P_ens : Fin M → Matrix Ω Ω ℝ}
    (hIndep : iIndepFun (fun m e ↦ X e m) P₀)
    (hRow : ∀ m, IsMarkovChainRow P₀ (fun e ↦ X e m) (μ_ens m) (P_ens m))
    (S : Set (Fin M → Fin (T + 1) → Ω)) :
    P₀.real (X ⁻¹' S) = (ensemblePathLaw μ_ens P_ens T).real S := by
  obtain ⟨hX_meas, hX_map⟩ := map_eq_ensemblePathLaw hIndep hRow
  rw [← hX_map, Measure.real, Measure.real, Measure.map_apply hX_meas MeasurableSet.of_discrete]

end EnsemblePathLaw

end Papers.arxiv_2506_20325
