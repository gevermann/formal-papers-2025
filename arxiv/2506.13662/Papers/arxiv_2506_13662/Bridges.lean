module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Rinaldo B. Schinazi, "An elementary proof of
existence and uniqueness of stationary distributions for irreducible Markov chains",
arXiv:2506.13662 (v1), https://arxiv.org/abs/2506.13662. Original paper copyright (c) 2025
Rinaldo B. Schinazi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import «Papers».arxiv_2506_13662.MainTheorem
public import PaperLib.Probability.MarkovChain.OcinneidePerturbation
public import PaperLib.Probability.MixingCutoff.ContinuousChain
public import TauCeti.Probability.Process.MarkovChain

/-!
# Bridges Between `arXiv:2506.13662v1` and `PaperLib` / `TauCeti` Markov Chains

This module connects the elementary stationary distribution `irreducibleStationaryDist` and
stationary probability mass function `irreducibleStationaryPMF` constructed in
`Papers.«arxiv-2506.13662».MainTheorem` (for Rinaldo B. Schinazi, `arXiv:2506.13662v1`) to the
canonical Markov chain and Markov kernel frameworks in `PaperLib` and `TauCeti`.

## Main declarations

* `Papers.«arxiv-2506.13662».instIsMarkovKernelToKernel`: scoped `IsMarkovKernel` instance for
  `hP.toKernel`.
* `Papers.«arxiv-2506.13662».irreducibleStationaryDist_eq_stationaryDist`: identifies
  `irreducibleStationaryDist hP hirr` with the Markov Chain Tree Theorem distribution
  `P.stationaryDist`.
* `Papers.«arxiv-2506.13662».irreducibleStationaryDist_apply_eq_treeWeightSum_div`: expresses
  `irreducibleStationaryDist hP hirr r` as the normalized directed spanning-tree weight
  `Matrix.treeWeightSum P r / ∑ s : ι, Matrix.treeWeightSum P s`.
* `Papers.«arxiv-2506.13662».invariant_toKernel_irreducibleStationaryPMF`: proves that the
  measure `(irreducibleStationaryPMF _ hirr).toMeasure` is invariant under `hP.toKernel`.
* `Papers.«arxiv-2506.13662».markovChainLaw_map_eval_irreducibleStationaryPMF`: proves that
  every time-`n` marginal of `TauCeti.Probability.markovChainLaw` started from
  `(irreducibleStationaryPMF _ hirr).toMeasure` with kernel `hP.toKernel` equals the initial
  stationary measure.
* `Papers.«arxiv-2506.13662».markovChainLaw_setOf_apply_irreducibleStationaryPMF`: computes the
  one-dimensional coordinate-event law of `TauCeti.Probability.markovChainLaw` at stationarity.
* Discrete-time primitive TV convergence, continuous-time TV convergence, and `3 × 3` witness:
  `Papers.«arxiv-2506.13662».tendsto_maxTvDist_irreducibleStationaryDist_of_isPrimitive`,
  `Papers.«arxiv-2506.13662».tendsto_tvDistVec_vecMul_pow_irreducibleStationaryDist_of_isPrimitive`,
  `Papers.«arxiv-2506.13662».tendsto_ctmcMaxTvDist_irreducibleStationaryDist`, and
  `Papers.«arxiv-2506.13662».asymmetricChainFinThree_stationaryDist_eq`.
-/

public section

namespace Papers.arxiv_2506_13662

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

/-- Scoped `IsMarkovKernel` instance for the Markov kernel `hP.toKernel` induced by a stochastic
matrix `P`. -/
scoped instance instIsMarkovKernelToKernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {P : Matrix ι ι ℝ}
    (hP : IsStochasticMatrix P) : IsMarkovKernel hP.toKernel :=
  hP.isMarkovKernel_toKernel

/-! ### Stationary distribution identifications with `Matrix.stationaryDist` and tree weights -/

/-- Schinazi's `irreducibleStationaryDist` coincides with the canonical Markov Chain Tree Theorem
stationary distribution `P.stationaryDist`. -/
theorem irreducibleStationaryDist_eq_stationaryDist {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {P : Matrix ι ι ℝ} (hP : P ∈ rowStochastic ℝ ι) (hirr : P.IsIrreducible) :
    irreducibleStationaryDist hP hirr = P.stationaryDist :=
  Matrix.eq_stationaryDist_of_isStationaryMeasure
    ((isStochasticMatrix_iff_mem_rowStochastic P).mpr hP) hirr
    (isStationaryMeasure_irreducibleStationaryDist hP hirr)
    (isProbDist_irreducibleStationaryDist hP hirr)

/-- Pointwise Markov Chain Tree Theorem formula for `irreducibleStationaryDist` in terms of
`Matrix.treeWeightSum`. -/
theorem irreducibleStationaryDist_apply_eq_treeWeightSum_div {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {P : Matrix ι ι ℝ} (hP : P ∈ rowStochastic ℝ ι)
    (hirr : P.IsIrreducible) (r : ι) :
    irreducibleStationaryDist hP hirr r =
      Matrix.treeWeightSum P r / ∑ s : ι, Matrix.treeWeightSum P s := by
  rw [irreducibleStationaryDist_eq_stationaryDist hP hirr, Matrix.stationaryDist_def]

/-! ### Kernel invariance and `TauCeti` Markov chain path-law stationarity -/

/-- The probability measure associated with `irreducibleStationaryPMF` is invariant under the
transition kernel `hP.toKernel`. -/
theorem invariant_toKernel_irreducibleStationaryPMF {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {P : Matrix ι ι ℝ} (hP : IsStochasticMatrix P) (hirr : P.IsIrreducible) :
    (hP.toKernel).Invariant
      (irreducibleStationaryPMF
        ((isStochasticMatrix_iff_mem_rowStochastic P).mp hP) hirr).toMeasure := by
  rw [irreducibleStationaryPMF_def,
    hP.invariant_toKernel_iff (isProbDist_irreducibleStationaryDist _ hirr)]
  exact isStationaryMeasure_irreducibleStationaryDist _ hirr

/-- Every time-`n` one-dimensional marginal of the homogeneous Markov chain path law
`TauCeti.Probability.markovChainLaw` started at `(irreducibleStationaryPMF _ hirr).toMeasure`
with transition kernel `hP.toKernel` coincides with the initial stationary measure. -/
theorem markovChainLaw_map_eval_irreducibleStationaryPMF {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {P : Matrix ι ι ℝ} (hP : IsStochasticMatrix P) (hirr : P.IsIrreducible) (n : ℕ) :
    (TauCeti.Probability.markovChainLaw
      (irreducibleStationaryPMF
        ((isStochasticMatrix_iff_mem_rowStochastic P).mp hP) hirr).toMeasure
      hP.toKernel).map (fun x ↦ x n) =
      (irreducibleStationaryPMF
        ((isStochasticMatrix_iff_mem_rowStochastic P).mp hP) hirr).toMeasure := by
  rw [MeasureTheory.Measure.markovChainLaw_map_eval]
  exact ((invariant_toKernel_irreducibleStationaryPMF hP hirr).pow n).def

/-- At every step `n`, the `TauCeti` Markov chain started from `irreducibleStationaryPMF` visits
state `y` with probability `ENNReal.ofReal (irreducibleStationaryDist _ hirr y)`. -/
theorem markovChainLaw_setOf_apply_irreducibleStationaryPMF {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {P : Matrix ι ι ℝ} (hP : IsStochasticMatrix P) (hirr : P.IsIrreducible) (n : ℕ) (y : ι) :
    TauCeti.Probability.markovChainLaw
      (irreducibleStationaryPMF
        ((isStochasticMatrix_iff_mem_rowStochastic P).mp hP) hirr).toMeasure
      hP.toKernel {x | x n = y} =
      ENNReal.ofReal
        (irreducibleStationaryDist
          ((isStochasticMatrix_iff_mem_rowStochastic P).mp hP) hirr y) := by
  rw [MeasureTheory.Measure.markovChainLaw_setOf_apply_eq_comp,
    ((invariant_toKernel_irreducibleStationaryPMF hP hirr).pow n).def,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y),
    irreducibleStationaryPMF_apply]

/-! ### Ergodic convergence and concrete witness bridges -/

/-- If `P` is primitive, worst-case discrete-time total-variation distance `P.maxTvDist` to
`irreducibleStationaryDist hP hirr` converges to `0`. -/
theorem tendsto_maxTvDist_irreducibleStationaryDist_of_isPrimitive {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {P : Matrix ι ι ℝ} (hP : P ∈ rowStochastic ℝ ι)
    (hirr : P.IsIrreducible) (hprim : P.IsPrimitive) :
    Tendsto (P.maxTvDist (irreducibleStationaryDist hP hirr)) atTop (𝓝 0) :=
  hprim.tendsto_maxTvDist ((isStochasticMatrix_iff_mem_rowStochastic P).mpr hP)
    (isStationaryMeasure_irreducibleStationaryDist hP hirr)
    (isProbDist_irreducibleStationaryDist hP hirr)

/-- If `P` is primitive, the discrete-time distribution `ν ᵥ* P ^ n` converges in total-variation
distance to `irreducibleStationaryDist hP hirr` for every initial probability distribution `ν`. -/
theorem tendsto_tvDistVec_vecMul_pow_irreducibleStationaryDist_of_isPrimitive {ι : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {P : Matrix ι ι ℝ} (hP : P ∈ rowStochastic ℝ ι)
    (hirr : P.IsIrreducible) (hprim : P.IsPrimitive) {ν : ι → ℝ} (hν : IsProbDist ν) :
    Tendsto (fun n : ℕ ↦ tvDistVec (ν ᵥ* P ^ n) (irreducibleStationaryDist hP hirr)) atTop
      (𝓝 0) :=
  squeeze_zero'
    (Filter.Eventually.of_forall fun _ ↦ tvDistVec_nonneg _ _)
    (Filter.Eventually.of_forall fun n ↦
      Matrix.tvDistVec_vecMul_pow_le_maxTvDist P (irreducibleStationaryDist hP hirr) n hν)
    (tendsto_maxTvDist_irreducibleStationaryDist_of_isPrimitive hP hirr hprim)

/-- The rate-one continuous-time Markov chain `P - 1` converges in worst-case total-variation
distance to `irreducibleStationaryDist hP hirr`. -/
theorem tendsto_ctmcMaxTvDist_irreducibleStationaryDist {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {P : Matrix ι ι ℝ} (hP : P ∈ rowStochastic ℝ ι) (hirr : P.IsIrreducible) :
    Tendsto ((P - (1 : Matrix ι ι ℝ)).ctmcMaxTvDist (irreducibleStationaryDist hP hirr)) atTop
      (𝓝 0) :=
  ((isStochasticMatrix_iff_mem_rowStochastic P).mpr hP).tendsto_ctmcMaxTvDist_of_isIrreducible
    hirr (isStationaryMeasure_irreducibleStationaryDist hP hirr)
    (isProbDist_irreducibleStationaryDist hP hirr)

/-- Concrete `3 × 3` bridge witness: `asymmetricChainFinThree.stationaryDist` equals
`![8 / 23, 9 / 23, 6 / 23]`. -/
theorem asymmetricChainFinThree_stationaryDist_eq :
    asymmetricChainFinThree.stationaryDist = ![(8 : ℝ) / 23, 9 / 23, 6 / 23] := by
  rw [← irreducibleStationaryDist_eq_stationaryDist asymmetricChainFinThree_mem_rowStochastic
    asymmetricChainFinThree_isIrreducible]
  exact irreducibleStationaryDist_asymmetricChainFinThree

end Papers.arxiv_2506_13662
