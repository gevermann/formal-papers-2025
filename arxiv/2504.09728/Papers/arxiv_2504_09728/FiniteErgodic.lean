module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dawid Tarłowski, "Sleeping Beauty and Markov
   chains", arXiv:2504.09728, https://arxiv.org/abs/2504.09728. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovChain.Unichain
public import TauCeti.Probability.Kernel.Matrix.Basic
public import TauCeti.Probability.Process.MarkovChain

import TauCeti.Combinatorics.Enumerative.SuccessorArray
import TauCeti.Probability.MarkovChain.Period
import TauCeti.Probability.Process.Occupation

/-!
# Finite Ergodic Markov Chains and Markov-Chain Strong Law of Large Numbers

This module formalizes the finite-state ergodic Markov-chain definitions and theorems stated in
Section 2 of Dawid Tarłowski, *Sleeping Beauty and Markov chains* (`arXiv:2504.09728`), bridging the
paper's textbook matrix formulations to the finite-state Markov-chain and unichain machinery in
`PaperLib` and `TauCeti`:

- **Irreducibility and aperiodicity (`Matrix.IsIrreducible`, `Matrix.IsAperiodic`, `returnPeriod`,
  `Nat.setGcd`)**: class invariance of the return-length GCD
  `Nat.setGcd {n : ℕ | 0 < n ∧ 0 < (P ^ n) i i}` across all states of a finite irreducible
  matrix, equivalence with `Matrix.statePeriod` and `Matrix.matrixPeriod`, equivalence with
  `Matrix.IsAperiodic`, and the one-step positive-diagonal aperiodicity criterion (`0 < P i i`).
- **Ergodicity and unique stationary distribution (`IsErgodic`,
  `IsErgodic.existsUnique_stationary`)**: an irreducible aperiodic finite stochastic matrix $P$
  possesses a unique stationary probability distribution $\pi$ satisfying
  $\pi \mathbin{\mathbf{v}*} P = \pi$.
- **Ergodic marginal convergence (Theorem 1)**: for a finite irreducible aperiodic stochastic
  matrix $P$ with stationary probability distribution $\pi$, both
  $P_1 \mathbin{\mathbf{v}*} P^n \to \pi$ for every initial probability distribution $P_1$ and
  $\mathbb{P}[X_t = x_i] \to \pi_i$ for any process realizing the Markov chain path law.
- **Markov-chain strong law of large numbers (Theorem 2, `MC-LLN`)**: for every finite
  irreducible (even finite unichain) Markov chain realization $X$ with path law
  `markovChainLaw ν κ` and every function $f : S \to \mathbb{R}$,
  $\frac{1}{n} \sum_{i = 0}^{n - 1} f(X_i) \to \sum_{x \in S} f(x) \pi(x)$ and
  $\frac{1}{n} \sum_{i = 1}^{n} f(X_i) \to \sum_{x \in S} f(x) \pi(x)$ hold almost surely,
  independently of the initial distribution $\nu$.

## Main declarations

- `Papers.arxiv_2504_09728.returnPeriod`,
  `Papers.arxiv_2504_09728.returnPeriod_eq_statePeriod`,
  `Papers.arxiv_2504_09728.returnPeriod_eq_of_isIrreducible`,
  `Papers.arxiv_2504_09728.isAperiodic_iff_forall_returnPeriod_eq_one`,
  `Papers.arxiv_2504_09728.isAperiodic_of_isIrreducible_of_pos_diag`: return-length GCD class
  invariance and aperiodicity equivalence matching Definitions 1–2.
- `Papers.arxiv_2504_09728.IsErgodic`,
  `Papers.arxiv_2504_09728.existsUnique_stationary_of_isIrreducible`,
  `Papers.arxiv_2504_09728.IsErgodic.existsUnique_stationary`: ergodicity and existence and
  uniqueness of the stationary probability distribution.
- `Papers.arxiv_2504_09728.tendsto_vecMul_pow_of_isAperiodic`,
  `Papers.arxiv_2504_09728.tendsto_prob_eq_of_isAperiodic`: asymptotic marginal convergence of
  $\nu P^n$ and $\mathbb{P}[X_t = x]$ to $\pi$ for arbitrary initial distributions (Theorem 1).
- `Papers.arxiv_2504_09728.ae_tendsto_cesaro_markovChainLaw`,
  `Papers.arxiv_2504_09728.ae_tendsto_cesaro_succ_of_hasLaw_markovChainLaw`,
  `Papers.arxiv_2504_09728.ae_tendsto_cesaro_of_hasLaw_markovChainLaw`,
  `Papers.arxiv_2504_09728.ae_tendsto_cesaro_succ_of_isIrreducible`: Markov-chain strong law
  of large numbers (`MC-LLN`, Theorem 2).

## Source correspondence

Corresponds to `Sleeping.Tarlowski.tex`, Section 2
(`\\label{Markov}`, lines 268–300):
- Definition 1 (`\\label{Com}`): `Matrix.isIrreducible_iff_exists_pow_pos`.
- Definition 2 (`\\label{Def2}`): `Papers.arxiv_2504_09728.returnPeriod`,
  `Papers.arxiv_2504_09728.isAperiodic_iff_forall_returnPeriod_eq_one`.
- Return-length GCD class invariance (lines 281–283):
  `Papers.arxiv_2504_09728.returnPeriod_eq_of_isIrreducible`,
  `Papers.arxiv_2504_09728.isAperiodic_of_isIrreducible_of_pos_diag`.
- Stationary distribution equation $\pi P = \pi$, ergodicity, and uniqueness (lines 285–288):
  `ProbabilityTheory.IsProbDist`, `ProbabilityTheory.IsStationaryMeasure`,
  `Papers.arxiv_2504_09728.IsErgodic`,
  `Papers.arxiv_2504_09728.IsErgodic.existsUnique_stationary`.
- Theorem 1 (lines 289–294): `Papers.arxiv_2504_09728.tendsto_vecMul_pow_of_isAperiodic`,
  `Papers.arxiv_2504_09728.tendsto_prob_eq_of_isAperiodic`.
- Theorem 2 (`MC-LLN`, lines 295–299):
  `Papers.arxiv_2504_09728.ae_tendsto_cesaro_succ_of_isIrreducible`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_09728

open Filter Matrix MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology

section ReturnPeriod

variable {S R : Type*} [Fintype S] [DecidableEq S]

/-- The return-time greatest common divisor $\mathrm{GCD}(\{n > 0 \mid (P^n)_{i, i} > 0\})$ of
state `i` for matrix `P`. -/
noncomputable def returnPeriod [Semiring R] [PartialOrder R] (P : Matrix S S R) (i : S) : ℕ :=
  Nat.setGcd {n : ℕ | 0 < n ∧ 0 < (P ^ n) i i}

/-- Definitional equality for `returnPeriod`. -/
theorem returnPeriod_def [Semiring R] [PartialOrder R] (P : Matrix S S R) (i : S) :
    returnPeriod P i = Nat.setGcd {n : ℕ | 0 < n ∧ 0 < (P ^ n) i i} :=
  rfl

/-- `returnPeriod` coincides with `Matrix.statePeriod` on every square matrix. -/
@[simp, grind =]
theorem returnPeriod_eq_statePeriod [Semiring R] [PartialOrder R] (P : Matrix S S R) (i : S) :
    returnPeriod P i = statePeriod P i := by
  rw [returnPeriod_def, statePeriod_def]
  exact congrArg Nat.setGcd (Set.ext fun _ ↦ and_congr_left fun _ ↦ Nat.succ_le_iff.symm)

/-- For an irreducible matrix over a linearly ordered commutative ring, every state has the same
return-length greatest common divisor `returnPeriod P i = matrixPeriod P`. -/
theorem returnPeriod_eq_matrixPeriod [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {P : Matrix S S R} (hP : P.IsIrreducible) (i : S) :
    returnPeriod P i = matrixPeriod P :=
  (returnPeriod_eq_statePeriod P i).trans (matrixPeriod_eq_statePeriod hP i).symm

/-- **Class invariance of the return-length GCD**: in any finite irreducible matrix over a linearly
ordered commutative ring, any two states `i, j` have equal return-length greatest common divisor. -/
theorem returnPeriod_eq_of_isIrreducible [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {P : Matrix S S R} (hP : P.IsIrreducible) (i j : S) :
    returnPeriod P i = returnPeriod P j :=
  (returnPeriod_eq_matrixPeriod hP i).trans (returnPeriod_eq_matrixPeriod hP j).symm

/-- For an irreducible matrix on a nonempty finite state space, `P.IsAperiodic` is equivalent to
every state having return-length GCD `1` (`returnPeriod P i = 1`). -/
theorem isAperiodic_iff_forall_returnPeriod_eq_one [Nonempty S] [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {P : Matrix S S R} (hP : P.IsIrreducible) :
    P.IsAperiodic ↔ ∀ i : S, returnPeriod P i = 1 := by
  rw [isAperiodic_iff_matrixPeriod_eq_one hP]
  refine ⟨fun h i ↦ (returnPeriod_eq_matrixPeriod hP i).trans h, fun h ↦ ?_⟩
  obtain ⟨i⟩ := ‹Nonempty S›
  exact (returnPeriod_eq_matrixPeriod hP i).symm.trans (h i)

/-- For an irreducible matrix, `returnPeriod P i₀ = 1` at a single state `i₀` suffices for
aperiodicity (`P.IsAperiodic`). -/
theorem isAperiodic_of_isIrreducible_of_returnPeriod_eq_one [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {P : Matrix S S R} (hP : P.IsIrreducible) (i₀ : S)
    (h1 : returnPeriod P i₀ = 1) : P.IsAperiodic := by
  have hne : Nonempty S := ⟨i₀⟩
  exact (isAperiodic_iff_forall_returnPeriod_eq_one hP).mpr fun j ↦
    (returnPeriod_eq_of_isIrreducible hP j i₀).trans h1

/-- If an irreducible matrix has a positive diagonal entry `0 < P i₀ i₀`, then
`returnPeriod P i₀ = 1` and `P` is aperiodic (`P.IsAperiodic`). -/
theorem isAperiodic_of_isIrreducible_of_pos_diag [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {P : Matrix S S R} (hP : P.IsIrreducible) (i₀ : S)
    (hdiag : 0 < P i₀ i₀) : P.IsAperiodic := by
  refine isAperiodic_of_isIrreducible_of_returnPeriod_eq_one hP i₀ ?_
  refine Nat.dvd_one.mp (Nat.setGcd_dvd_of_mem ⟨Nat.zero_lt_one, by simpa only [pow_one]⟩)

end ReturnPeriod

section ErgodicityAndTheorem1

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- A finite row-stochastic matrix `P` is **ergodic** if it is both irreducible and aperiodic. -/
def IsErgodic (P : Matrix S S ℝ) : Prop :=
  IsStochasticMatrix P ∧ P.IsIrreducible ∧ P.IsAperiodic

/-- Definitional equality for `IsErgodic`. -/
theorem isErgodic_def (P : Matrix S S ℝ) :
    IsErgodic P = (IsStochasticMatrix P ∧ P.IsIrreducible ∧ P.IsAperiodic) :=
  rfl

/-- Characterization of `IsErgodic`. -/
@[simp, grind =]
theorem isErgodic_iff {P : Matrix S S ℝ} :
    IsErgodic P ↔ IsStochasticMatrix P ∧ P.IsIrreducible ∧ P.IsAperiodic :=
  Iff.rfl

omit [DecidableEq S] in
/-- Every finite irreducible row-stochastic matrix on a nonempty state space has a unique
stationary probability distribution. -/
theorem existsUnique_stationary_of_isIrreducible [Nonempty S] {P : Matrix S S ℝ}
    (hStoch : IsStochasticMatrix P) (hIrr : P.IsIrreducible) :
    ∃! π : S → ℝ, IsProbDist π ∧ IsStationaryMeasure P π := by
  classical
  exact (isUnichain_iff_existsUnique_stationary hStoch).mp (hIrr.isUnichain hStoch)

/-- Every finite ergodic stochastic matrix on a nonempty state space has a unique stationary
probability distribution. -/
theorem IsErgodic.existsUnique_stationary [Nonempty S] {P : Matrix S S ℝ} (hErg : IsErgodic P) :
    ∃! π : S → ℝ, IsProbDist π ∧ IsStationaryMeasure P π :=
  existsUnique_stationary_of_isIrreducible hErg.1 hErg.2.1

/-- Entrywise and vector convergence for a finite irreducible aperiodic stochastic matrix $P$ with
stationary probability distribution $\pi$: for every initial probability distribution $P_1$,
`P_1 ᵥ* P ^ n → π` in `S → ℝ` as `n → ∞`. -/
theorem tendsto_vecMul_pow_of_isAperiodic {P : Matrix S S ℝ}
    (hStoch : IsStochasticMatrix P) (hIrr : P.IsIrreducible) (hAp : P.IsAperiodic)
    {π : S → ℝ} (hπ_prob : IsProbDist π) (hπ_stat : IsStationaryMeasure P π)
    {P₁ : S → ℝ} (hP₁ : IsProbDist P₁) :
    Tendsto (fun n : ℕ ↦ P₁ ᵥ* P ^ n) atTop (𝓝 π) := by
  have : Nonempty S := hπ_prob.nonempty
  have hUni : P.IsUnichain := hIrr.isUnichain hStoch
  have hπ_eq : π = hUni.stationary := hUni.eq_stationary hπ_prob hπ_stat
  rw [hπ_eq, tendsto_pi_nhds]
  intro j
  have htv := hUni.tendsto_tvDistVec_vecMul_pow_of_isAperiodic hAp hP₁
  have hzero : Tendsto (fun n : ℕ ↦ |(P₁ ᵥ* P ^ n) j - hUni.stationary j|) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) (by simpa using htv.const_mul 2)
    have hle : |(P₁ ᵥ* P ^ n) j - hUni.stationary j| ≤
        ∑ k : S, |(P₁ ᵥ* P ^ n) k - hUni.stationary k| :=
      Finset.single_le_sum (f := fun k ↦ |(P₁ ᵥ* P ^ n) k - hUni.stationary k|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
    rw [tvDistVec_apply]
    linarith
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hzero)

/-- Componentwise asymptotic state probabilities: for a finite irreducible aperiodic chain
realized by a process `X : ℕ → Ω → S` with path law `markovChainLaw ν κ` (whose transition
kernel `κ` has stochastic matrix `P`) and stationary distribution `π`, `ℙ[X t = x] → π x` as
`t → ∞` regardless of the initial law `ν`. -/
theorem tendsto_prob_eq_of_isAperiodic [MeasurableSpace S]
    [MeasurableSingletonClass S] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → S} {ν : Measure S} [IsProbabilityMeasure ν]
    {P : Matrix S S ℝ} (hStoch : IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hAp : P.IsAperiodic) {π : S → ℝ} (hπ_prob : IsProbDist π)
    (hπ_stat : IsStationaryMeasure P π)
    (hX : HasLaw (fun ω n ↦ X n ω)
      (markovChainLaw ν (rowStochastic.toKernel (IsStochasticMatrix.toRowStochastic hStoch))) μ)
    (x : S) :
    Tendsto (fun t : ℕ ↦ μ.real {ω | X t ω = x}) atTop (𝓝 (π x)) := by
  let κ := rowStochastic.toKernel (IsStochasticMatrix.toRowStochastic hStoch)
  let ν₀ : S → ℝ := fun s ↦ ν.real {s}
  have hν₀ : IsProbDist ν₀ := by
    refine isProbDist_iff.mpr ⟨fun _ ↦ measureReal_nonneg, ?_⟩
    simp only [ν₀, Measure.real_def]
    rw [← ENNReal.toReal_sum (fun s _ ↦ measure_ne_top ν {s}),
      ← measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
        (fun _ _ ↦ measurableSet_singleton _)]
    simp [Set.iUnion_of_singleton]
  have hvec := tendsto_vecMul_pow_of_isAperiodic hStoch hIrr hAp hπ_prob hπ_stat hν₀
  have hcoord : Tendsto (fun t : ℕ ↦ (ν₀ ᵥ* P ^ t) x) atTop (𝓝 (π x)) :=
    (continuous_apply x).continuousAt.tendsto.comp hvec
  refine hcoord.congr fun t ↦ ?_
  have heval : μ.real {ω | X t ω = x} = ((κ ^ t) ∘ₘ ν).real {x} := by
    have hlaw := (hX.eval_markovChainLaw ν κ t).map_eq
    rw [Measure.real_def, Measure.real_def]
    congr 1
    rw [← hlaw, Measure.map_apply_of_aemeasurable (hX.eval_markovChainLaw ν κ t).aemeasurable
      (measurableSet_singleton x)]
    rfl
  rw [heval, Measure.real_def, Measure.bind_apply (measurableSet_singleton x) (κ ^ t).aemeasurable,
    lintegral_fintype, ENNReal.toReal_sum (fun a _ ↦ ENNReal.mul_ne_top
      (measure_ne_top ((κ ^ t) a) {x}) (measure_ne_top ν {a}))]
  simp only [Matrix.vecMul, dotProduct]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [ENNReal.toReal_mul, ← rowStochastic.toKernel_pow, rowStochastic.toKernel_apply_singleton,
    SubmonoidClass.coe_pow, ENNReal.coe_toReal,
    IsStochasticMatrix.coe_toRowStochastic_pow_apply hStoch, mul_comm]
  rfl

end ErgodicityAndTheorem1

section Theorem2

variable {S : Type*} [MeasurableSpace S] [Fintype S] [MeasurableSingletonClass S]

/-- **Cesàro strong law of large numbers for finite unichain canonical path laws**: for every
initial measure `ν` and function `f : S → ℝ`, the positive-time empirical average
`n⁻¹ * ∑ i ∈ Finset.range n, f (ω (i + 1))` converges almost surely to
`∑ x : S, f x * hκ.stationary.real {x}` under `markovChainLaw ν κ`. -/
theorem ae_tendsto_cesaro_markovChainLaw {κ : Kernel S S} [IsMarkovKernel κ]
    (hκ : κ.IsUnichain) (ν : Measure S) (f : S → ℝ) :
    ∀ᵐ ω ∂markovChainLaw ν κ,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f (ω (i + 1)))
        atTop (𝓝 (∑ x : S, f x * hκ.stationary.real {x})) := by
  classical
  have hall : ∀ᵐ ω ∂markovChainLaw ν κ, ∀ y : S,
      Tendsto (fun n : ℕ ↦ (visitCount (fun k ↦ ω (k + 1)) y n : ℝ) / n)
        atTop (𝓝 (hκ.stationary.real {y})) :=
    ae_all_iff.mpr fun y ↦ hκ.ae_tendsto_visitCount_div_markovChainLaw ν y
  filter_upwards [hall] with ω hω
  have hsum : Tendsto (fun n : ℕ ↦ ∑ y : S, f y *
      ((visitCount (fun k ↦ ω (k + 1)) y n : ℝ) / n))
      atTop (𝓝 (∑ y : S, f y * hκ.stationary.real {y})) :=
    tendsto_finsetSum Finset.univ fun y _ ↦
      (tendsto_const_nhds (x := f y)).mul (hω y)
  refine hsum.congr fun n ↦ ?_
  have hid : ∑ y : S, f y * (visitCount (fun k ↦ ω (k + 1)) y n : ℝ) =
      ∑ i ∈ Finset.range n, f (ω (i + 1)) := by
    have hcount (y : S) : (visitCount (fun k ↦ ω (k + 1)) y n : ℝ) =
        ∑ i ∈ Finset.range n, if ω (i + 1) = y then (1 : ℝ) else 0 := by
      rw [visitCount_eq_count, Nat.count_eq_card_filter_range, Finset.card_filter]
      simp
    simp_rw [hcount, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mul_ite, mul_one, mul_zero]
  rw [← hid, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  ring

/-- **Cesàro strong law for arbitrary realizations (`1`-based shifted indexing)**: if a process
`X : ℕ → Ω → S` has path law `markovChainLaw ν κ` for a finite unichain kernel `κ`, then
`(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f (X (i + 1) ω)` converges almost surely to
`∑ x : S, f x * hκ.stationary.real {x}`. -/
theorem ae_tendsto_cesaro_succ_of_hasLaw_markovChainLaw {κ : Kernel S S} [IsMarkovKernel κ]
    (hκ : κ.IsUnichain) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ν : Measure S}
    {X : ℕ → Ω → S}
    (hX : HasLaw (fun ω n ↦ X n ω) (markovChainLaw ν κ) μ) (f : S → ℝ) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f (X (i + 1) ω))
        atTop (𝓝 (∑ x : S, f x * hκ.stationary.real {x})) := by
  have h := ae_tendsto_cesaro_markovChainLaw hκ ν f
  rw [← hX.map_eq] at h
  exact ae_of_ae_map hX.aemeasurable h

/-- **Cesàro strong law including time zero**: if `X : ℕ → Ω → S` has path law `markovChainLaw ν κ`,
then `(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f (X i ω)` also converges almost surely to
`∑ x : S, f x * hκ.stationary.real {x}`. -/
theorem ae_tendsto_cesaro_of_hasLaw_markovChainLaw {κ : Kernel S S} [IsMarkovKernel κ]
    (hκ : κ.IsUnichain) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ν : Measure S}
    {X : ℕ → Ω → S}
    (hX : HasLaw (fun ω n ↦ X n ω) (markovChainLaw ν κ) μ) (f : S → ℝ) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f (X i ω))
        atTop (𝓝 (∑ x : S, f x * hκ.stationary.real {x})) := by
  filter_upwards [ae_tendsto_cesaro_succ_of_hasLaw_markovChainLaw hκ hX f] with ω hω
  have : Nonempty S := ⟨X 0 ω⟩
  have hdiff : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f (X i ω) -
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f (X (i + 1) ω)) atTop (𝓝 0) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) (by
        simpa using (tendsto_const_div_atTop_nhds_zero_nat 1).const_mul (|f (X 0 ω)| +
          (Finset.univ.sup' Finset.univ_nonempty fun s ↦ |f s|))))
    · by_cases hn : n = 0
      · simp [hn]
      · have hsplit : ∑ i ∈ Finset.range n, f (X i ω) -
            ∑ i ∈ Finset.range n, f (X (i + 1) ω) = f (X 0 ω) - f (X n ω) := by
          have h1 := Finset.sum_range_succ (fun i ↦ f (X i ω)) n
          have h2 := Finset.sum_range_succ' (fun i ↦ f (X i ω)) n
          linarith
        rw [sub_zero, ← mul_sub, hsplit, Real.norm_eq_abs, abs_mul, abs_inv,
          abs_of_nonneg (Nat.cast_nonneg n)]
        have hbd : |f (X 0 ω) - f (X n ω)| ≤
            |f (X 0 ω)| + Finset.univ.sup' Finset.univ_nonempty fun s ↦ |f s| :=
          (abs_sub _ _).trans
            (add_le_add le_rfl (Finset.le_sup' (fun s ↦ |f s|) (Finset.mem_univ _)))
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hbd (inv_nonneg.mpr (Nat.cast_nonneg n))
  simpa using hdiff.add hω

/-- Integration against the PMF measure induced by a finite probability distribution `π` equals
the finite weighted sum `∑ x, f x * π x`. -/
theorem integral_toPMF_toMeasure {π : S → ℝ} (hπ : IsProbDist π) (f : S → ℝ) :
    (∫ x, f x ∂hπ.toPMF.toMeasure) = ∑ x : S, f x * π x := by
  rw [integral_fintype]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [Measure.real_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
      ENNReal.toReal_ofReal (hπ.nonneg x), smul_eq_mul, mul_comm]
  · exact Integrable.of_finite

/-- **Theorem 2 (`MC-LLN`)**: for a finite irreducible row-stochastic matrix `P` with stationary
probability distribution `π`, any Markov chain realization `X` with path law `markovChainLaw ν κ`
(regardless of the initial distribution `ν`) and any real function `f : S → ℝ`, the empirical
averages `n⁻¹ * ∑ i ∈ Finset.range n, f (X i ω)` converge `μ`-almost surely to
`∑ x : S, f x * π x`. -/
theorem ae_tendsto_cesaro_of_isIrreducible [DecidableEq S] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ν : Measure S} {X : ℕ → Ω → S}
    {P : Matrix S S ℝ} (hStoch : IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    {π : S → ℝ} (hπ_prob : IsProbDist π) (hπ_stat : IsStationaryMeasure P π)
    (hX : HasLaw (fun ω n ↦ X n ω)
      (markovChainLaw ν (rowStochastic.toKernel (IsStochasticMatrix.toRowStochastic hStoch))) μ)
    (f : S → ℝ) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f (X i ω))
        atTop (𝓝 (∑ x : S, f x * π x)) := by
  have : Nonempty S := hπ_prob.nonempty
  have hUni : P.IsUnichain := hIrr.isUnichain hStoch
  have hπ_eq : π = hUni.stationary := hUni.eq_stationary hπ_prob hπ_stat
  have hκ :=
    (isUnichain_iff_isUnichain_toKernel_of_isStochasticMatrix hStoch).mp hUni
  have hlim := ae_tendsto_cesaro_of_hasLaw_markovChainLaw hκ hX f
  refine hlim.mono fun ω hω ↦ ?_
  have hstat_eq : ∑ x : S, f x * hκ.stationary.real {x} = ∑ x : S, f x * π x := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← hUni.stationary_eq_toKernel_stationary x, ← hπ_eq]
  rwa [hstat_eq] at hω

/-- Shifted-index form of **Theorem 2 (`MC-LLN`)**:
`(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f (X (i + 1) ω)` converges `μ`-almost surely to
`∑ x : S, f x * π x`. -/
theorem ae_tendsto_cesaro_succ_of_isIrreducible [DecidableEq S] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ν : Measure S} {X : ℕ → Ω → S}
    {P : Matrix S S ℝ} (hStoch : IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    {π : S → ℝ} (hπ_prob : IsProbDist π) (hπ_stat : IsStationaryMeasure P π)
    (hX : HasLaw (fun ω n ↦ X n ω)
      (markovChainLaw ν (rowStochastic.toKernel (IsStochasticMatrix.toRowStochastic hStoch))) μ)
    (f : S → ℝ) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f (X (i + 1) ω))
        atTop (𝓝 (∑ x : S, f x * π x)) := by
  have : Nonempty S := hπ_prob.nonempty
  have hUni : P.IsUnichain := hIrr.isUnichain hStoch
  have hπ_eq : π = hUni.stationary := hUni.eq_stationary hπ_prob hπ_stat
  have hκ :=
    (isUnichain_iff_isUnichain_toKernel_of_isStochasticMatrix hStoch).mp hUni
  have hlim := ae_tendsto_cesaro_succ_of_hasLaw_markovChainLaw hκ hX f
  refine hlim.mono fun ω hω ↦ ?_
  have hstat_eq : ∑ x : S, f x * hκ.stationary.real {x} = ∑ x : S, f x * π x := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← hUni.stationary_eq_toKernel_stationary x, ← hπ_eq]
  rwa [hstat_eq] at hω

end Theorem2

end Papers.arxiv_2504_09728
