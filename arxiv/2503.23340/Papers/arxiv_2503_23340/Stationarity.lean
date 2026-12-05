module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheyuan Lai, Michael C. H. Choi,
   "Information-theoretic coordinate subset and partition selection of multivariate Markov
   chains via submodular optimization", arXiv:2503.23340, https://arxiv.org/abs/2503.23340, DOI:
   https://doi.org/10.1007/s10878-026-01417-4. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.SubmodularityRatio.BatchGreedy
public import Papers.arxiv_2503_23340.GeneralizedDistortedGreedy
public import Papers.arxiv_2503_23340.Models
public import Papers.arxiv_2503_23340.PartitionTensor

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Optimization of Distance to Stationarity on Multivariate Markov Chains

This module formalizes batch greedy maximization and distorted / generalized-distorted greedy
supermodular minimization for coordinate-subset, complement-subset, tensorized $k$-subpartition,
and complement-$k$-subpartition distances to stationarity of multivariate Markov chains under
standard Lean axioms.

## Main declarations

- `leaveOutDistToStat_empty`, `batch_greedy_lower_bound`, `distToStat_batch_greedy_bound`,
  `distToStat_batch_greedy_bound_sup'`,
  `supermodularityRatio_distToStat_eq_one_of_isProductProbDist`: unconditional batch greedy
  approximation bounds for maximizing `distToStat π P` via submodularity and supermodularity
  ratios, and supermodularity ratio evaluation `η = 1` under product stationary distributions.
- `distToStat_insert_sub_le_of_isProductProbDist`, `distToStat_insert_sub_of_isProductProbDist`,
  `neg_distToStat_erase_univ_sub_eq_entropy`,
  `neg_distToStat_erase_univ_sub_eq_distToFact_add`,
  `korteVygenMonotonize_neg_distToStat_eq_entropy`,
  `korteVygenMonotonize_neg_distToStat_eq_distToFact_add`,
  `distToStat_distorted_greedy_bound`, `distToStat_distorted_greedy_bound_sup'`:
  increasing-returns marginal inequality, single-coordinate decrement and Korte–Vygen
  monotonization identities, and distorted greedy $(1 - e^{-1})$ guarantees for minimizing
  `distToStat π P` under product stationary distributions.
- `leaveOutDistToStat_distorted_greedy_bound`, `leaveOutDistToStat_batch_greedy_bound`,
  `leaveOutDistToStat_unshifted_counterexample`: baseline-shifted $(1 - e^{-1})$ guarantees for
  complement distance to stationarity via zero-cost distorted greedy and unit-step batch greedy,
  with a genuine-carrier counterexample to the unshifted inequality when $f(\emptyset) < 0$.
- `kDistToStat_mono`, `isOrthantSupermodular_kDistToStat_of_isProductProbDist`,
  `isOrthantSubmodular_neg_kDistToStat_of_isProductProbDist`,
  `neg_kDistToStat_eraseAt_sub_eq`, `orthantMonotonize_neg_kDistToStat_eq_of_le`,
  `genDistortedGreedySet_neg_kDistToStat_congr`, `kDistToStat_gen_distorted_greedy_bound`,
  `orthantMonotonize_neg_kDistToStat_fin_one`, `kModularCost_neg_kDistToStat_fin_one`:
  orthant supermodularity, decrement identity, constrained orthant monotonization, trajectory
  congruence, generalized distorted greedy $(1 - e^{-1})$ guarantee, and $k = 1$ reduction.
- `antitone_kDistToStat_complIn`, `isKSupermodular_kDistToStat_complIn_of_isProductProbDist`,
  `kDistToStat_complIn_gen_distorted_greedy_bound`, `kDistToStat_complIn_fin_one`,
  `kDistToStat_complIn_unshifted_counterexample`,
  `coupledFlipMatrix_stationarity_nonvacuity`: unconditional antitonicity, product-form
  $k$-supermodularity, sharp baseline-shifted generalized distorted greedy $(1 - e^{-1})$
  guarantee, $k = 1$ reduction to `leaveOutDistToStat`, unshifted counterexample, and joint
  intended-domain non-vacuity check on `coupledFlipMatrix`.

## Source correspondence

Source file: `submodular_untracked.tex` (`arXiv:2503.23340`):

- `\label{sec:dist2stat}`, unnumbered batch-greedy corollary:
  `batch_greedy_lower_bound`, `distToStat_batch_greedy_bound`,
  `distToStat_batch_greedy_bound_sup'`,
  `supermodularityRatio_distToStat_eq_one_of_isProductProbDist`.
- `\label{lem:dist2stationarity}`,
  `\label{cor:dist2stat}`: `distToStat_insert_sub_le_of_isProductProbDist`,
  `neg_distToStat_erase_univ_sub_eq_entropy`, `neg_distToStat_erase_univ_sub_eq_distToFact_add`,
  `korteVygenMonotonize_neg_distToStat_eq_entropy`,
  `korteVygenMonotonize_neg_distToStat_eq_distToFact_add`,
  `distToStat_distorted_greedy_bound`, `distToStat_distorted_greedy_bound_sup'`.
- `\label{sec:dist2stat_c}`, `\label{eq:map_dist2sta_c}`:
  `leaveOutDistToStat_distorted_greedy_bound`, `leaveOutDistToStat_batch_greedy_bound`,
  `leaveOutDistToStat_unshifted_counterexample`.
- `\label{sec:gen_dist2stat}`,
  `\label{cor:gen_distgrdy_dist2stat}`:
  `isOrthantSupermodular_kDistToStat_of_isProductProbDist`,
  `isOrthantSubmodular_neg_kDistToStat_of_isProductProbDist`,
  `neg_kDistToStat_eraseAt_sub_eq`, `orthantMonotonize_neg_kDistToStat_eq_of_le`,
  `genDistortedGreedySet_neg_kDistToStat_congr`, `kDistToStat_gen_distorted_greedy_bound`,
  `orthantMonotonize_neg_kDistToStat_fin_one`, `kModularCost_neg_kDistToStat_fin_one`.
- `\label{sec:gen_dist2stat_c}`,
  unnumbered $(1 - e^{-1})$ corollary: `antitone_kDistToStat_complIn`,
  `isKSupermodular_kDistToStat_complIn_of_isProductProbDist`,
  `kDistToStat_complIn_gen_distorted_greedy_bound`, `kDistToStat_complIn_fin_one`,
  `kDistToStat_complIn_unshifted_counterexample`.

## Formalization Notes

- **Negative baseline $f(\emptyset) < 0$ / $g(\bot) < 0$ in `\label{sec:dist2stat_c}` and
  `\label{sec:gen_dist2stat_c}`**: For $f(S) = -D(P^{(-S)} \Vert \Pi^{(-S)})$ and
  $g(\mathbf{S}) = -D(\bigotimes_j P^{(V_j \setminus S_j)} \Vert \bigotimes_j
  \Pi^{(V_j \setminus S_j)})$, the baseline values $f(\emptyset) = -D(P \Vert \Pi)$ and
  $g(\bot) = -D(\bigotimes_j P^{(V_j)} \Vert \bigotimes_j \Pi^{(V_j)})$ are strictly negative
  whenever the chain is not at stationarity in one step, violating the $g(\emptyset) \ge 0$
  requirement of `\label{alg:generalized_distorted_greedy}` / `\label{thm:lb_gen_distgrdy}` and
  Nemhauser–Wolsey–Fisher greedy maximization. Whenever $g(\mathbf{OPT}) < 0$, every feasible
  output $\mathbf{S}_m$ satisfies $g(\mathbf{S}_m) \le g(\mathbf{OPT}) <
  (1 - e^{-1}) g(\mathbf{OPT})$, refuting the unshifted inequality
  (`leaveOutDistToStat_unshifted_counterexample`, `kDistToStat_complIn_unshifted_counterexample`).
  Subtracting $g(\bot)$ yields the sharp baseline-shifted $(1 - e^{-1})$ guarantees
  `leaveOutDistToStat_distorted_greedy_bound`, `leaveOutDistToStat_batch_greedy_bound`, and
  `kDistToStat_complIn_gen_distorted_greedy_bound`.
-/

public section

namespace Papers.arxiv_2503_23340

open Finset Matrix Optimization ProbabilityTheory InformationTheory
open scoped BigOperators

/-! ### 1. Batch Greedy Maximization of Distance to Stationarity -/

noncomputable section BatchGreedyStationarity

variable {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

/-- Leave-`∅`-out distance to stationarity coincides with `distToStat π P Finset.univ`. -/
@[simp, grind =]
theorem leaveOutDistToStat_empty (π : CoordSpace X → ℝ)
    (P : Matrix (CoordSpace X) (CoordSpace X) ℝ) :
    leaveOutDistToStat π P ∅ = distToStat π P Finset.univ := by
  rw [leaveOutDistToStat_def, Finset.sdiff_empty]

omit [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] in
/-- Batch greedy lower bound over `U.powersetCard m` for any monotone set function `f` on `I` with
`f ∅ = 0` and batch schedule summing to `m` (`1 ≤ m ≤ U.card`). -/
theorem batch_greedy_lower_bound {f : Finset I → ℝ} (h0 : f ∅ = 0) (hf : Monotone f)
    {U : Finset I} {m l : ℕ} (hm : 1 ≤ m) (hmU : m ≤ U.card) {q : ℕ → ℕ}
    (hsum : ∑ i ∈ Finset.range l, q i = m) :
    (batchGreedySet f U q l).card = m ∧
      (1 - ∏ i ∈ Finset.range l,
          (1 - (q i : ℝ) * supermodularityRatio f U (q i) * submodularityRatio f U m / m)) *
        (U.powersetCard m).sup' (Finset.powersetCard_nonempty.mpr hmU) f ≤
          f (batchGreedySet f U q l) :=
  batch_greedy_approx_sup'_of_sum_eq h0 hf hm hmU hsum

/-- Unconditional batch greedy pointwise approximation guarantee for `distToStat π P` on
`Finset.univ` (valid for every full-support distribution $\pi$ and stochastic matrix $P$, without
requiring product structure or stationarity). -/
theorem distToStat_batch_greedy_bound {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    {m l : ℕ} (hm : 1 ≤ m) {q : ℕ → ℕ} (hsum : ∑ i ∈ Finset.range l, q i = m)
    {OPT : Finset I} (hOPT : OPT.card ≤ m) :
    let f := distToStat π P
    let U := (Finset.univ : Finset I)
    (1 - ∏ i ∈ Finset.range l,
        (1 - (q i : ℝ) * supermodularityRatio f U (q i) * submodularityRatio f U m / m)) *
      f OPT ≤ f (batchGreedySet f U q l) :=
  batch_greedy_approx_of_sum_eq (distToStat_empty hπ hP) (distToStat_mono hπ hP) Finset.univ
    hm hsum (Finset.subset_univ OPT) hOPT

/-- Unconditional batch greedy exact-cardinality and `powersetCard m` optimum guarantee for
`distToStat π P` when `1 ≤ m ≤ Fintype.card I` and `∑ i ∈ Finset.range l, q i = m`. -/
theorem distToStat_batch_greedy_bound_sup' {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    {m l : ℕ} (hm : 1 ≤ m) (hmI : m ≤ Fintype.card I) {q : ℕ → ℕ}
    (hsum : ∑ i ∈ Finset.range l, q i = m) :
    let f := distToStat π P
    let U := (Finset.univ : Finset I)
    let S_l := batchGreedySet f U q l
    have hne : (U.powersetCard m).Nonempty :=
      Finset.powersetCard_nonempty.mpr (by simpa [U, Finset.card_univ] using hmI)
    S_l.card = m ∧
      (1 - ∏ i ∈ Finset.range l,
          (1 - (q i : ℝ) * supermodularityRatio f U (q i) * submodularityRatio f U m / m)) *
        (U.powersetCard m).sup' hne f ≤ f S_l :=
  batch_greedy_approx_sup'_of_sum_eq (distToStat_empty hπ hP) (distToStat_mono hπ hP)
    hm (by simpa [Finset.card_univ] using hmI) hsum

/-- When $P$ is $\pi$-stationary under a product-form full-support distribution $\pi$,
`distToStat π P` is supermodular and its supermodularity ratio equals `1` for every ground set `U`
and batch size `q`. -/
theorem supermodularityRatio_distToStat_eq_one_of_isProductProbDist {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) (hprod : IsProductProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    (hstat : IsStationaryMeasure P π) (U : Finset I) (q : ℕ) :
    supermodularityRatio (distToStat π P) U q = 1 :=
  supermodularityRatio_eq_one_of_isSubmodular_neg (distToStat_mono hπ hP)
    (isSubmodular_neg_distToStat_of_isProductProbDist hπ hprod hP hstat) U q

end BatchGreedyStationarity

/-! ### 2. Product-Form Supermodularity and Distorted Greedy Minimization of `distToStat` -/

noncomputable section ProductDistToStat

variable {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

/-- Increasing-returns marginal inequality for `distToStat π P` when $P$ is $\pi$-stationary under
a product-form full-support distribution $\pi$: for `S ⊆ T` and `e ∉ T`,
$D(P^{(S \cup \{e\})} \Vert \Pi^{(S \cup \{e\})}) - D(P^{(S)} \Vert \Pi^{(S)}) \le
D(P^{(T \cup \{e\})} \Vert \Pi^{(T \cup \{e\})}) - D(P^{(T)} \Vert \Pi^{(T)})$. -/
theorem distToStat_insert_sub_le_of_isProductProbDist {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) (hprod : IsProductProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    (hstat : IsStationaryMeasure P π) {S T : Finset I} (hST : S ⊆ T) {e : I} (heT : e ∉ T) :
    distToStat π P (insert e S) - distToStat π P S ≤
      distToStat π P (insert e T) - distToStat π P T := by
  have hsub :=
    (isSubmodular_neg_distToStat_of_isProductProbDist hπ hprod hP hstat).apply (insert e S) T
  have hunion : insert e S ∪ T = insert e T := by
    rw [Finset.insert_union, Finset.union_eq_right.mpr hST]
  have hinter : insert e S ∩ T = S := by
    rw [Finset.insert_inter_of_notMem heT, Finset.inter_eq_left.mpr hST]
  rw [hunion, hinter] at hsub
  linarith

/-- Single-coordinate marginal increment of `distToStat π P` at `e ∉ A` under product-form
stationarity:
$D(P^{(A \cup \{e\})} \Vert \Pi^{(A \cup \{e\})}) - D(P^{(A)} \Vert \Pi^{(A)}) =
D(P^{(A \cup \{e\})} \Vert P^{(\{e\})} \otimes P^{(A)}) + D(P^{(\{e\})} \Vert \Pi^{(\{e\})})$. -/
theorem distToStat_insert_sub_of_isProductProbDist {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) (hprod : IsProductProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    (hstat : IsStationaryMeasure P π) {A : Finset I} {e : I} (he : e ∉ A) :
    distToStat π P (insert e A) - distToStat π P A =
      disjointPairFact π P {e} A + distToStat π P {e} := by
  have hdisj : Disjoint ({e} : Finset I) A := Finset.disjoint_singleton_left.mpr he
  have hunion : ({e} : Finset I) ∪ A = insert e A := Finset.singleton_union e A
  have hent_ins := finiteShannonEntropy_marginalDist_of_isProductProbDist hprod (insert e A)
  have hent_A := finiteShannonEntropy_marginalDist_of_isProductProbDist hprod A
  have hent_e := finiteShannonEntropy_marginalDist_of_isProductProbDist hprod {e}
  rw [Finset.sum_insert he] at hent_ins
  rw [Finset.sum_singleton] at hent_e
  rw [distToStat_eq_entropy hπ hstat (insert e A), distToStat_eq_entropy hπ hstat A,
    distToStat_eq_entropy hπ hstat {e}, disjointPairFact_eq_entropyRate hπ hP hdisj, hunion]
  linarith

/-- At `Finset.univ`, `disjointPairFact π P {e} (Finset.univ \ {e})` equals
`distToFact π P {e}`. -/
theorem disjointPairFact_singleton_sdiff_univ {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) {P : Matrix (CoordSpace X) (CoordSpace X) ℝ}
    (hP : IsStochasticMatrix P) (e : I) :
    disjointPairFact π P {e} (Finset.univ \ {e}) = distToFact π P {e} := by
  have hdisj : Disjoint ({e} : Finset I) (Finset.univ \ {e}) := disjoint_sdiff_self_right
  have hunion : ({e} : Finset I) ∪ (Finset.univ \ {e}) = Finset.univ :=
    Finset.union_sdiff_of_subset (Finset.subset_univ {e})
  rw [disjointPairFact_eq_entropyRate hπ hP hdisj, hunion, keepInEntropyRate_univ hπ P,
    distToFact_eq_entropyRate hπ hP {e}]

/-- Entropy-form erase decrement of `-distToStat π P` at `Finset.univ` under $\pi$-stationarity
(without requiring `IsProductProbDist π`):
$(-D(P^{(-e)} \Vert \Pi^{(-e)})) - (-D(P \Vert \Pi)) =
H(P^{(-e)}) - H(\pi^{(-e)}) - H(P) + H(\pi)$. -/
theorem neg_distToStat_erase_univ_sub_eq_entropy {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) {P : Matrix (CoordSpace X) (CoordSpace X) ℝ}
    (hstat : IsStationaryMeasure P π) (e : I) :
    (-distToStat π P (Finset.univ.erase e)) - (-distToStat π P Finset.univ) =
      keepInEntropyRate π P (Finset.univ \ {e}) -
        finiteShannonEntropy (marginalDist π (Finset.univ \ {e})) -
        markovEntropyRate π P + finiteShannonEntropy π := by
  have hmarg_univ :
      finiteShannonEntropy (marginalDist π Finset.univ) = finiteShannonEntropy π := by
    rw [show marginalDist π Finset.univ = π ∘ subCoordUnivEquiv.symm from
      funext (marginalDist_univ π)]
    exact finiteShannonEntropy_comp_equiv subCoordUnivEquiv.symm π
  rw [← Finset.sdiff_singleton_eq_erase, distToStat_eq_entropy hπ hstat (Finset.univ \ {e}),
    distToStat_eq_entropy hπ hstat Finset.univ, hmarg_univ, keepInEntropyRate_univ hπ P]
  ring

/-- KL-divergence form of the erase decrement of `-distToStat π P` at `Finset.univ` when $P$ is
$\pi$-stationary under a product-form full-support distribution $\pi$:
$(-D(P^{(-e)} \Vert \Pi^{(-e)})) - (-D(P \Vert \Pi)) =
D(P \Vert P^{(e)} \otimes P^{(-e)}) + D(P^{(e)} \Vert \Pi^{(e)})$. -/
theorem neg_distToStat_erase_univ_sub_eq_distToFact_add {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) (hprod : IsProductProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    (hstat : IsStationaryMeasure P π) (e : I) :
    (-distToStat π P (Finset.univ.erase e)) - (-distToStat π P Finset.univ) =
      distToFact π P {e} + distToStat π P {e} := by
  have hins : insert e (Finset.univ.erase e) = (Finset.univ : Finset I) :=
    Finset.insert_erase (Finset.mem_univ e)
  have hnot : e ∉ (Finset.univ : Finset I).erase e := Finset.notMem_erase e Finset.univ
  have hinc := distToStat_insert_sub_of_isProductProbDist hπ hprod hP hstat hnot
  rw [hins, ← Finset.sdiff_singleton_eq_erase,
    disjointPairFact_singleton_sdiff_univ hπ hP e] at hinc
  rw [← Finset.sdiff_singleton_eq_erase]
  linarith

/-- Entropy-form Korte–Vygen monotonization of `S ↦ -distToStat π P S` on `Finset.univ`. -/
theorem korteVygenMonotonize_neg_distToStat_eq_entropy {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) {P : Matrix (CoordSpace X) (CoordSpace X) ℝ}
    (hstat : IsStationaryMeasure P π) (β : ℝ) (S : Finset I) :
    korteVygenMonotonize (fun T ↦ -distToStat π P T) β Finset.univ S =
      -distToStat π P S - β +
        ∑ e ∈ S,
          (keepInEntropyRate π P (Finset.univ \ {e}) -
            finiteShannonEntropy (marginalDist π (Finset.univ \ {e})) -
            markovEntropyRate π P + finiteShannonEntropy π) := by
  rw [korteVygenMonotonize_def]
  congr 1
  exact Finset.sum_congr rfl fun e _ ↦ neg_distToStat_erase_univ_sub_eq_entropy hπ hstat e

/-- KL-divergence form of Korte–Vygen monotonization of `S ↦ -distToStat π P S` on `Finset.univ`
under product-form stationarity. -/
theorem korteVygenMonotonize_neg_distToStat_eq_distToFact_add {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) (hprod : IsProductProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    (hstat : IsStationaryMeasure P π) (β : ℝ) (S : Finset I) :
    korteVygenMonotonize (fun T ↦ -distToStat π P T) β Finset.univ S =
      -distToStat π P S - β + ∑ e ∈ S, (distToFact π P {e} + distToStat π P {e}) := by
  rw [korteVygenMonotonize_def]
  congr 1
  exact Finset.sum_congr rfl fun e _ ↦
    neg_distToStat_erase_univ_sub_eq_distToFact_add hπ hprod hP hstat e

/-- Nonnegativity of the modular coordinate penalty `distToFact π P {e} + distToStat π P {e}`. -/
theorem distToFact_add_distToStat_singleton_nonneg {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) {P : Matrix (CoordSpace X) (CoordSpace X) ℝ}
    (hP : IsStochasticMatrix P) (e : I) :
    0 ≤ distToFact π P {e} + distToStat π P {e} :=
  add_nonneg (distToFact_nonneg hπ hP {e}) (distToStat_nonneg hπ hP {e})

/-- Distorted greedy $(1 - e^{-1})$ lower bound for supermodular minimization of `distToStat π P`
when $P$ is $\pi$-stationary under a product-form full-support distribution $\pi$: `S_m.card ≤ m`
and $(1 - e^{-1}) g(\mathrm{OPT}) - c(\mathrm{OPT}) \le -D(P^{(S_m)} \Vert \Pi^{(S_m)})$ for every
`OPT` with `OPT.card ≤ m`. -/
theorem distToStat_distorted_greedy_bound {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) (hprod : IsProductProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    (hstat : IsStationaryMeasure P π) (m : ℕ) {OPT : Finset I} (hcard : OPT.card ≤ m) :
    let g := korteVygenMonotonize (fun T ↦ -distToStat π P T) 0 Finset.univ
    let w₀ : I → ℝ := fun e ↦ distToFact π P {e} + distToStat π P {e}
    let S_m := distortedGreedySet g w₀ Finset.univ m
    S_m.card ≤ m ∧
      (1 - Real.exp (-1)) * g OPT - modularCost w₀ OPT ≤ -distToStat π P S_m := by
  intro g w₀ S_m
  have hf_sub := isSubmodular_neg_distToStat_of_isProductProbDist hπ hprod hP hstat
  have hg_sub : TauCeti.IsSubmodular g := isSubmodular_korteVygenMonotonize hf_sub 0 Finset.univ
  have hg_mono : Monotone g :=
    fun _ _ hAB ↦ monotoneOn_korteVygenMonotonize hf_sub 0 hAB (Finset.subset_univ _)
  have hg0 : 0 ≤ g ∅ := by simp [g, distToStat_empty hπ hP]
  have hw : ∀ e ∈ (Finset.univ : Finset I), 0 ≤ w₀ e :=
    fun e _ ↦ distToFact_add_distToStat_singleton_nonneg hπ hP e
  refine ⟨card_distortedGreedySet_le g w₀ Finset.univ m, ?_⟩
  have hbound := distorted_greedy_bound hg_sub hg_mono hg0 hw m (Finset.subset_univ OPT) hcard
  have hrec : g S_m - modularCost w₀ S_m = -distToStat π P S_m := by
    rw [show g S_m =
        -distToStat π P S_m - 0 + ∑ e ∈ S_m, (distToFact π P {e} + distToStat π P {e}) from
      korteVygenMonotonize_neg_distToStat_eq_distToFact_add hπ hprod hP hstat 0 S_m,
      modularCost_def]
    ring
  rwa [hrec] at hbound

/-- Supremum form of `distToStat_distorted_greedy_bound` over `{S : Finset I | S.card ≤ m}`. -/
theorem distToStat_distorted_greedy_bound_sup' {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) (hprod : IsProductProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    (hstat : IsStationaryMeasure P π) (m : ℕ) :
    let g := korteVygenMonotonize (fun T ↦ -distToStat π P T) 0 Finset.univ
    let w₀ : I → ℝ := fun e ↦ distToFact π P {e} + distToStat π P {e}
    let S_m := distortedGreedySet g w₀ Finset.univ m
    let feas := (Finset.univ : Finset I).powerset.filter (fun S ↦ S.card ≤ m)
    have hne : feas.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨by simp, by simp⟩⟩
    S_m.card ≤ m ∧
      feas.sup' hne (fun OPT ↦ (1 - Real.exp (-1)) * g OPT - modularCost w₀ OPT) ≤
        -distToStat π P S_m := by
  intro g w₀ S_m feas hne
  refine ⟨card_distortedGreedySet_le g w₀ Finset.univ m, Finset.sup'_le hne _ fun OPT hOPT ↦ ?_⟩
  exact (distToStat_distorted_greedy_bound hπ hprod hP hstat m (Finset.mem_filter.mp hOPT).2).2

end ProductDistToStat

/-! ### 3. Complement Subset Distance to Stationarity -/

noncomputable section LeaveOutDistToStat

variable {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

/-- Baseline-shifted $(1 - e^{-1})$ guarantee for `f(S) = -leaveOutDistToStat π P S` via zero-cost
`distortedGreedySet` under product-form stationarity. -/
theorem leaveOutDistToStat_distorted_greedy_bound {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) (hprod : IsProductProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    (hstat : IsStationaryMeasure P π) (m : ℕ) {OPT : Finset I} (hcard : OPT.card ≤ m) :
    let f := fun S : Finset I ↦ -leaveOutDistToStat π P S
    let S_m := distortedGreedySet f 0 Finset.univ m
    S_m.card ≤ m ∧
      (1 - Real.exp (-1)) *
          (distToStat π P Finset.univ - leaveOutDistToStat π P OPT) ≤
        distToStat π P Finset.univ - leaveOutDistToStat π P S_m := by
  intro f S_m
  have hf_sub : TauCeti.IsSubmodular f :=
    isSubmodular_neg_leaveOutDistToStat_of_isProductProbDist hπ hprod hP hstat
  have hf_mono : Monotone f := fun _ _ hAB ↦ neg_le_neg (leaveOutDistToStat_anti hπ hP hAB)
  refine ⟨card_distortedGreedySet_le f 0 Finset.univ m, ?_⟩
  have hsh := distorted_greedy_bound_zero_cost_shifted hf_sub hf_mono m
    (Finset.subset_univ OPT) hcard
  have h0 : f ∅ = -distToStat π P Finset.univ := by simp [f]
  have h1 : f OPT - f ∅ = distToStat π P Finset.univ - leaveOutDistToStat π P OPT := by
    rw [h0]; dsimp [f]; ring
  have h2 : f S_m - f ∅ = distToStat π P Finset.univ - leaveOutDistToStat π P S_m := by
    rw [h0]; dsimp [f]; ring
  rwa [h1, h2] at hsh

/-- Baseline-shifted $(1 - e^{-1})$ guarantee for complement distance to stationarity via
unit-step `batchGreedySet` (`q = fun _ ↦ 1`, where `supermodularityRatio = 1` and
`submodularityRatio = 1` under product-form stationarity). -/
theorem leaveOutDistToStat_batch_greedy_bound {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) (hprod : IsProductProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    (hstat : IsStationaryMeasure P π) (m : ℕ) {OPT : Finset I} (hcard : OPT.card ≤ m) :
    let f_shift := fun S : Finset I ↦ distToStat π P Finset.univ - leaveOutDistToStat π P S
    let S_m := batchGreedySet f_shift Finset.univ (fun _ ↦ 1) m
    S_m.card ≤ m ∧ (m ≤ Fintype.card I → S_m.card = m) ∧
      (1 - Real.exp (-1)) *
          (distToStat π P Finset.univ - leaveOutDistToStat π P OPT) ≤
        distToStat π P Finset.univ - leaveOutDistToStat π P S_m := by
  intro f_shift S_m
  have hsum : ∑ _ ∈ Finset.range m, 1 = m := by simp
  have hcard_le : S_m.card ≤ m := by
    rw [card_batchGreedySet f_shift Finset.univ (fun _ ↦ 1) m]
    exact (Nat.min_le_left _ _).trans hsum.le
  have hcard_eq : m ≤ Fintype.card I → S_m.card = m := fun hm ↦
    card_batchGreedySet_eq_of_sum_eq f_shift hsum (by simpa [Finset.card_univ] using hm)
  refine ⟨hcard_le, hcard_eq, ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)]
    simp [S_m]
  · have h0 : f_shift ∅ = 0 := by simp [f_shift]
    have hf_mono : Monotone f_shift :=
      fun _ _ hAB ↦ sub_le_sub_left (leaveOutDistToStat_anti hπ hP hAB) _
    have hf_sub : TauCeti.IsSubmodular f_shift := by
      have hadd := (TauCeti.isSubmodular_const (distToStat π P Finset.univ)).add
        (isSubmodular_neg_leaveOutDistToStat_of_isProductProbDist hπ hprod hP hstat)
      simpa [f_shift, sub_eq_add_neg] using hadd
    have hbg := batch_greedy_approx_of_sum_eq h0 hf_mono Finset.univ hm hsum
      (Finset.subset_univ OPT) hcard
    rw [supermodularityRatio_one,
      hf_mono.submodularityRatio_eq_one_of_isSubmodular hf_sub Finset.univ hm] at hbg
    simp only [Nat.cast_one, one_mul, Finset.prod_const, Finset.card_range] at hbg
    have hexp : (1 - 1 / (m : ℝ)) ^ m ≤ Real.exp (-1) :=
      Real.one_sub_div_pow_le_exp_neg (by exact_mod_cast hm)
    have hOPT_nn : 0 ≤ f_shift OPT := h0 ▸ hf_mono (Finset.empty_subset OPT)
    exact (mul_le_mul_of_nonneg_right (by linarith) hOPT_nn).trans hbg

/-- Genuine-carrier counterexample to the unshifted $(1 - e^{-1})$ inequality for
`f(S) = -leaveOutDistToStat π P S` on `coupledFlipMatrix 2 (1 / 2)` at `m = 1`: every subset of
size at most `1` leaves a nonempty complement strictly away from equilibrium, so `f(OPT) < 0` and
`(1 - e^{-1}) f(OPT) > f(OPT) ≥ f(S_1)`. -/
theorem leaveOutDistToStat_unshifted_counterexample :
    let π := uniformBoolCubeDist 2
    let P := coupledFlipMatrix 2 (1 / 2)
    let f := fun S : Finset (Fin 2) ↦ -leaveOutDistToStat π P S
    let feas := (Finset.univ : Finset (Fin 2)).powerset.filter (fun S ↦ S.card ≤ 1)
    let S_dg := distortedGreedySet f 0 Finset.univ 1
    let S_bg := batchGreedySet
      (fun S ↦ distToStat π P Finset.univ - leaveOutDistToStat π P S) Finset.univ (fun _ ↦ 1) 1
    IsFullSupportProbDist π ∧ IsProductProbDist π ∧
      IsStochasticMatrix P ∧ IsStationaryMeasure P π ∧
      ∃ OPT ∈ feas, (∀ T ∈ feas, f T ≤ f OPT) ∧
        ¬ ((1 - Real.exp (-1)) * f OPT ≤ f S_dg) ∧
        ¬ ((1 - Real.exp (-1)) * f OPT ≤ f S_bg) := by
  intro π P f feas S_dg S_bg
  have hpIoo : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := by norm_num
  have hpIcc : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  refine ⟨isFullSupportProbDist_uniformBoolCubeDist 2, isProductProbDist_uniformBoolCubeDist 2,
    isStochasticMatrix_coupledFlipMatrix 2 hpIcc, isStationaryMeasure_coupledFlipMatrix 2 (1 / 2),
    ?_⟩
  have hne : feas.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨by simp, by simp⟩⟩
  obtain ⟨OPT, hOPT, hmax⟩ := Finset.exists_max_image feas f hne
  have hOPT_card : OPT.card ≤ 1 := (Finset.mem_filter.mp hOPT).2
  have hcompl_card : 1 ≤ (Finset.univ \ OPT).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ OPT), Finset.card_univ, Fintype.card_fin]
    omega
  have hpos : 0 < leaveOutDistToStat π P OPT :=
    subsetDistToStat_coupledFlipMatrix_pos hcompl_card hpIoo
  have hfOPT_neg : f OPT < 0 := by dsimp [f]; linarith
  have hSdg_mem : S_dg ∈ feas := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), card_distortedGreedySet_le f 0 Finset.univ 1⟩
  have hSbg_mem : S_bg ∈ feas := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
    rw [card_batchGreedySet _ Finset.univ (fun _ ↦ 1) 1]
    exact (Nat.min_le_left _ _).trans (by simp)
  have hexp : 0 < Real.exp (-1) := Real.exp_pos (-1)
  refine ⟨OPT, hOPT, hmax, fun hle ↦ ?_, fun hle ↦ ?_⟩
  · nlinarith [hmax S_dg hSdg_mem]
  · nlinarith [hmax S_bg hSbg_mem]

end LeaveOutDistToStat

/-! ### 4. Tensorized $k$-Subpartition Distance to Stationarity -/

noncomputable section TensorizedDistToStat

variable {k : ℕ} {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

/-- Unconditional monotonicity of `kDistToStat π P` on `KSubpartition k I`. -/
theorem kDistToStat_mono {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P) :
    Monotone (kDistToStat π P : KSubpartition k I → ℝ) := by
  intro S T hST
  rw [kDistToStat_eq_sum hπ hP S, kDistToStat_eq_sum hπ hP T]
  exact monotone_sum_of_monotone (fun _ ↦ distToStat_mono hπ hP) hST

/-- Orthant supermodularity of `kDistToStat π P` when $P$ is $\pi$-stationary under a product-form
full-support distribution $\pi$. -/
theorem isOrthantSupermodular_kDistToStat_of_isProductProbDist {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) (hprod : IsProductProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    (hstat : IsStationaryMeasure P π) :
    IsOrthantSupermodular (kDistToStat π P : KSubpartition k I → ℝ) := by
  have h := isOrthantSupermodular_sum (k := k) (F := fun _ ↦ distToStat π P)
    (fun _ ↦ isSubmodular_neg_distToStat_of_isProductProbDist hπ hprod hP hstat)
  convert h using 1
  ext S
  exact kDistToStat_eq_sum hπ hP S

/-- Orthant submodularity of `S ↦ -kDistToStat π P S` when $P$ is $\pi$-stationary under a
product-form full-support distribution $\pi$. -/
theorem isOrthantSubmodular_neg_kDistToStat_of_isProductProbDist {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) (hprod : IsProductProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    (hstat : IsStationaryMeasure P π) :
    IsOrthantSubmodular (fun S : KSubpartition k I ↦ -kDistToStat π P S) := by
  have h := isOrthantSubmodular_sum (k := k) (F := fun _ A ↦ -distToStat π P A)
    (fun _ ↦ isSubmodular_neg_distToStat_of_isProductProbDist hπ hprod hP hstat)
  convert h using 1
  ext S
  rw [kDistToStat_eq_sum hπ hP S, Finset.sum_neg_distrib]

/-- Erase decrement identity for `-kDistToStat π P` at `e ∈ V.parts i` under product-form
stationarity:
$(-D(\bigotimes_j P^{(V_{-e,i,j})} \Vert \bigotimes_j \Pi^{(V_{-e,i,j})})) -
(-D(\bigotimes_j P^{(V_j)} \Vert \bigotimes_j \Pi^{(V_j)})) =
D(P^{(V_i)} \Vert P^{(\{e\})} \otimes P^{(V_i \setminus \{e\})}) +
D(P^{(\{e\})} \Vert \Pi^{(\{e\})})$. -/
theorem neg_kDistToStat_eraseAt_sub_eq {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) (hprod : IsProductProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    (hstat : IsStationaryMeasure P π) {V : KSubpartition k I} {i : Fin k} {e : I}
    (he : e ∈ V.parts i) :
    (-kDistToStat π P (V.eraseAt i e)) - (-kDistToStat π P V) =
      disjointPairFact π P {e} (V.parts i \ {e}) + distToStat π P {e} := by
  have hsub : kDistToStat π P V - kDistToStat π P (V.eraseAt i e) =
      distToStat π P (V.parts i) - distToStat π P ((V.parts i).erase e) := by
    rw [kDistToStat_eq_sum hπ hP V, kDistToStat_eq_sum hπ hP (V.eraseAt i e),
      ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · rw [V.eraseAt_parts_self]
    · intro j _ hji; rw [V.eraseAt_parts_ne e hji, sub_self]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hins : insert e ((V.parts i).erase e) = V.parts i := Finset.insert_erase he
  have hnot : e ∉ (V.parts i).erase e := Finset.notMem_erase e (V.parts i)
  have hinc := distToStat_insert_sub_of_isProductProbDist hπ hprod hP hstat hnot
  rw [hins, ← Finset.sdiff_singleton_eq_erase] at hinc
  rw [← Finset.sdiff_singleton_eq_erase] at hsub
  linarith

/-- Nonnegativity of the block-dependent modular weight
`disjointPairFact π P {e} (V.parts i \ {e}) + distToStat π P {e}`. -/
theorem kDistToStat_weight_nonneg {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    (V : KSubpartition k I) (i : Fin k) (e : I) :
    0 ≤ disjointPairFact π P {e} (V.parts i \ {e}) + distToStat π P {e} :=
  add_nonneg (disjointPairFact_nonneg hπ hP disjoint_sdiff_self_right)
    (distToStat_nonneg hπ hP {e})

/-- Explicit KL-divergence formula for `orthantMonotonize` of `T ↦ -kDistToStat π P T` on `S ≤ V`
under product-form stationarity. -/
theorem orthantMonotonize_neg_kDistToStat_eq_of_le {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) (hprod : IsProductProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    (hstat : IsStationaryMeasure P π) (β : ℝ) {V S : KSubpartition k I} (hSV : S ≤ V) :
    orthantMonotonize (fun T ↦ -kDistToStat π P T) V β S =
      -kDistToStat π P S - β +
        ∑ i : Fin k, ∑ e ∈ S.parts i,
          (disjointPairFact π P {e} (V.parts i \ {e}) + distToStat π P {e}) := by
  rw [orthantMonotonize_def]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun e he ↦
    neg_kDistToStat_eraseAt_sub_eq hπ hprod hP hstat (hSV i he)

/-- Trajectory congruence: running `genDistortedGreedySet` on clamped `orthantMonotonize`,
unclamped `orthantMonotonize`, or the explicit KL-penalized objective of `-kDistToStat π P` yields
the identical output `S_m`. -/
theorem genDistortedGreedySet_neg_kDistToStat_congr {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) (hprod : IsProductProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    (hstat : IsStationaryMeasure P π) (V : KSubpartition k I) (m : ℕ) :
    let f : KSubpartition k I → ℝ := fun T ↦ -kDistToStat π P T
    let w : Fin k → I → ℝ := fun i e ↦
      disjointPairFact π P {e} (V.parts i \ {e}) + distToStat π P {e}
    genDistortedGreedySet (fun S ↦ orthantMonotonize f V 0 (S ⊓ V)) w V m =
      genDistortedGreedySet (orthantMonotonize f V 0) w V m ∧
    genDistortedGreedySet (orthantMonotonize f V 0) w V m =
      genDistortedGreedySet (fun S ↦ -kDistToStat π P S + kModularCost w S) w V m := by
  intro f w
  refine ⟨genDistortedGreedySet_congr_of_le
    (fun _ hTV ↦ orthantMonotonize_inf_eq_of_le f 0 hTV) (fun _ _ _ ↦ rfl) m,
    genDistortedGreedySet_congr_of_le (fun T hTV ↦ ?_) (fun _ _ _ ↦ rfl) m⟩
  rw [orthantMonotonize_neg_kDistToStat_eq_of_le hπ hprod hP hstat 0 hTV, kModularCost_def]
  ring

/-- Generalized distorted greedy $(1 - e^{-1})$ lower bound for minimizing `kDistToStat π P` below
`V` when $P$ is $\pi$-stationary under a product-form full-support distribution $\pi$. -/
theorem kDistToStat_gen_distorted_greedy_bound {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) (hprod : IsProductProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    (hstat : IsStationaryMeasure P π) {V OPT : KSubpartition k I} (m : ℕ)
    (hOPTV : OPT ≤ V) (hcard : OPT.supp.card ≤ m) :
    let f : KSubpartition k I → ℝ := fun T ↦ -kDistToStat π P T
    let g := orthantMonotonize f V 0
    let w : Fin k → I → ℝ := fun i e ↦
      disjointPairFact π P {e} (V.parts i \ {e}) + distToStat π P {e}
    let S_m := genDistortedGreedySet g w V m
    S_m ≤ V ∧ S_m.supp.card ≤ m ∧
      (1 - Real.exp (-1)) * g OPT - kModularCost w OPT ≤ -kDistToStat π P S_m := by
  intro f g w S_m
  have hf_ort :=
    isOrthantSubmodular_neg_kDistToStat_of_isProductProbDist hπ hprod hP hstat (k := k)
  let gClamp : KSubpartition k I → ℝ := fun S ↦ orthantMonotonize f V 0 (S ⊓ V)
  have hg_sub : IsKSubmodular gClamp := isKSubmodular_orthantMonotonize_inf hf_ort V 0
  have hg_mono : Monotone gClamp := monotone_orthantMonotonize_inf hf_ort V 0
  have hg0 : 0 ≤ gClamp ⊥ := by simp [gClamp, f, kDistToStat_bot hπ hP]
  have hw : ∀ j e, 0 ≤ w j e := fun j e ↦ kDistToStat_weight_nonneg hπ hP V j e
  refine ⟨genDistortedGreedySet_le g w V m, card_supp_genDistortedGreedySet_le g w V m, ?_⟩
  have hbound := gen_distorted_greedy_bound hg_sub hg_mono hg0 hw m hOPTV hcard
  have hcongr := (genDistortedGreedySet_neg_kDistToStat_congr hπ hprod hP hstat V m).1
  rw [hcongr] at hbound
  have hSm_le : S_m ≤ V := genDistortedGreedySet_le g w V m
  have hgOPT : gClamp OPT = g OPT := orthantMonotonize_inf_eq_of_le f 0 hOPTV
  have hrec : gClamp S_m - kModularCost w S_m = -kDistToStat π P S_m := by
    rw [show gClamp S_m = g S_m from orthantMonotonize_inf_eq_of_le f 0 hSm_le]
    dsimp only [g, f]
    rw [orthantMonotonize_neg_kDistToStat_eq_of_le hπ hprod hP hstat 0 hSm_le, kModularCost_def]
    ring
  change (1 - Real.exp (-1)) * g OPT - kModularCost w OPT ≤ -kDistToStat π P S_m
  rw [← hgOPT, ← hrec]
  exact hbound

/-- At $k = 1$ and $V = \mathrm{finOneOrderIso}^{-1}(\mathrm{univ})$, `orthantMonotonize` of
`-kDistToStat π P` reduces directly to `korteVygenMonotonize` of `-distToStat π P` on
`Finset.univ`. -/
theorem orthantMonotonize_neg_kDistToStat_fin_one {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) (hprod : IsProductProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    (hstat : IsStationaryMeasure P π) (β : ℝ) (A : Finset I) :
    orthantMonotonize (fun T : KSubpartition 1 I ↦ -kDistToStat π P T)
        (KSubpartition.finOneOrderIso.symm Finset.univ) β
        (KSubpartition.finOneOrderIso.symm A) =
      korteVygenMonotonize (fun B ↦ -distToStat π P B) β Finset.univ A := by
  have hle : KSubpartition.finOneOrderIso.symm A ≤
      KSubpartition.finOneOrderIso.symm (Finset.univ : Finset I) :=
    KSubpartition.finOneOrderIso.symm.monotone (Finset.subset_univ A)
  rw [orthantMonotonize_neg_kDistToStat_eq_of_le hπ hprod hP hstat β hle,
    kDistToStat_fin_one hπ P A,
    korteVygenMonotonize_neg_distToStat_eq_distToFact_add hπ hprod hP hstat β A,
    Fin.sum_univ_one, KSubpartition.finOneOrderIso_symm_parts,
    KSubpartition.finOneOrderIso_symm_parts]
  congr 1
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [disjointPairFact_singleton_sdiff_univ hπ hP e]

/-- At $k = 1$ and $V = \mathrm{finOneOrderIso}^{-1}(\mathrm{univ})$, `kModularCost` of the
`-kDistToStat` coordinate weights reduces to
`modularCost (fun e ↦ distToFact π P {e} + distToStat π P {e})`. -/
theorem kModularCost_neg_kDistToStat_fin_one {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) {P : Matrix (CoordSpace X) (CoordSpace X) ℝ}
    (hP : IsStochasticMatrix P) (A : Finset I) :
    kModularCost
        (fun (i : Fin 1) (e : I) ↦
          disjointPairFact π P {e}
            ((KSubpartition.finOneOrderIso.symm (Finset.univ : Finset I)).parts i \ {e}) +
          distToStat π P {e})
        (KSubpartition.finOneOrderIso.symm A) =
      modularCost (fun e ↦ distToFact π P {e} + distToStat π P {e}) A := by
  rw [kModularCost_fin_one, OrderIso.apply_symm_apply, modularCost_def, modularCost_def]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [KSubpartition.finOneOrderIso_symm_parts, disjointPairFact_singleton_sdiff_univ hπ hP e]

end TensorizedDistToStat

/-! ### 5. Complement $k$-Subpartition Distance to Stationarity and Non-Vacuity -/

noncomputable section ComplInKDistToStat

variable {k : ℕ} {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

/-- Unconditional antitonicity of `S ↦ kDistToStat π P (V.complIn S)` for every full-support
distribution $\pi$ and stochastic matrix $P$. -/
theorem antitone_kDistToStat_complIn {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    (V : KSubpartition k I) :
    Antitone (fun S : KSubpartition k I ↦ kDistToStat π P (V.complIn S)) :=
  fun _ _ hST ↦ kDistToStat_mono hπ hP (V.complIn_anti hST)

/-- When $P$ is $\pi$-stationary under a product-form full-support distribution $\pi$,
`S ↦ kDistToStat π P (V.complIn S)` is $k$-supermodular on `KSubpartition k I`. -/
theorem isKSupermodular_kDistToStat_complIn_of_isProductProbDist {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) (hprod : IsProductProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    (hstat : IsStationaryMeasure P π) (V : KSubpartition k I) :
    IsKSupermodular (fun S : KSubpartition k I ↦ kDistToStat π P (V.complIn S)) := by
  have hanti : ∀ j : Fin k, Antitone (fun A : Finset I ↦ distToStat π P (V.parts j \ A)) :=
    fun j _ _ hAB ↦ distToStat_mono hπ hP (Finset.sdiff_subset_sdiff Subset.rfl hAB)
  have hsup : ∀ j : Fin k,
      TauCeti.IsSubmodular (fun A : Finset I ↦ -distToStat π P (V.parts j \ A)) :=
    fun j ↦ isSubmodular_compl_finset
      (isSubmodular_neg_distToStat_of_isProductProbDist hπ hprod hP hstat) (V.parts j)
  have hsum := isKSupermodular_sum_of_antitone hanti hsup
  convert hsum using 1
  ext S
  exact kDistToStat_complIn_eq_sum hπ hP V S

/-- Sharp baseline-shifted $(1 - e^{-1})$ guarantee for complement $k$-subpartition distance to
stationarity via zero-cost `genDistortedGreedySet` under product-form stationarity: for
`g(S) = -kDistToStat π P (V.complIn S)` (with `g(⊥) = -kDistToStat π P V ≤ 0`), `S_m ≤ V`,
`S_m.supp.card ≤ m`, and
$(1 - e^{-1})(D(\bigotimes_j P^{(V_j)} \Vert \bigotimes_j \Pi^{(V_j)}) -
D(\bigotimes_j P^{(V_j \setminus \mathrm{OPT}_j)} \Vert \bigotimes_j
\Pi^{(V_j \setminus \mathrm{OPT}_j)})) \le
D(\bigotimes_j P^{(V_j)} \Vert \bigotimes_j \Pi^{(V_j)}) -
D(\bigotimes_j P^{(V_j \setminus S_{m,j})} \Vert \bigotimes_j \Pi^{(V_j \setminus S_{m,j})})$ for
every `OPT ≤ V` with `OPT.supp.card ≤ m`. -/
theorem kDistToStat_complIn_gen_distorted_greedy_bound {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) (hprod : IsProductProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    (hstat : IsStationaryMeasure P π) {V OPT : KSubpartition k I} (m : ℕ)
    (hOPTV : OPT ≤ V) (hcard : OPT.supp.card ≤ m) :
    let g : KSubpartition k I → ℝ := fun S ↦ -kDistToStat π P (V.complIn S)
    let S_m := genDistortedGreedySet g 0 V m
    S_m ≤ V ∧ S_m.supp.card ≤ m ∧
      (1 - Real.exp (-1)) *
          (kDistToStat π P V - kDistToStat π P (V.complIn OPT)) ≤
        kDistToStat π P V - kDistToStat π P (V.complIn S_m) := by
  intro g S_m
  have hg_sub : IsKSubmodular g :=
    (isKSupermodular_def _).mp (isKSupermodular_kDistToStat_complIn_of_isProductProbDist
      hπ hprod hP hstat V)
  have hg_mono : Monotone g :=
    fun _ _ hAB ↦ neg_le_neg (antitone_kDistToStat_complIn hπ hP V hAB)
  refine ⟨genDistortedGreedySet_le g 0 V m, card_supp_genDistortedGreedySet_le g 0 V m, ?_⟩
  have hsh := gen_distorted_greedy_bound_zero_cost_shifted hg_sub hg_mono m hOPTV hcard
  have hbot : g ⊥ = -kDistToStat π P V := by simp [g, KSubpartition.complIn_bot]
  have h1 : g OPT - g ⊥ = kDistToStat π P V - kDistToStat π P (V.complIn OPT) := by
    rw [hbot]; dsimp [g]; ring
  have h2 : g S_m - g ⊥ = kDistToStat π P V - kDistToStat π P (V.complIn S_m) := by
    rw [hbot]; dsimp [g]; ring
  rwa [h1, h2] at hsh

/-- At $k = 1$ and $V = \mathrm{finOneOrderIso}^{-1}(\mathrm{univ})$, complement $k$-subpartition
distance to stationarity reduces directly to `leaveOutDistToStat π P`. -/
theorem kDistToStat_complIn_fin_one {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    (P : Matrix (CoordSpace X) (CoordSpace X) ℝ) (A : Finset I) :
    kDistToStat π P
        ((KSubpartition.finOneOrderIso.symm (Finset.univ : Finset I)).complIn
          (KSubpartition.finOneOrderIso.symm A)) =
      leaveOutDistToStat π P A := by
  have heq : (KSubpartition.finOneOrderIso.symm (Finset.univ : Finset I)).complIn
      (KSubpartition.finOneOrderIso.symm A) =
      KSubpartition.finOneOrderIso.symm (Finset.univ \ A) := by
    apply KSubpartition.ext; funext i
    rw [KSubpartition.complIn_parts, KSubpartition.finOneOrderIso_symm_parts,
      KSubpartition.finOneOrderIso_symm_parts, KSubpartition.finOneOrderIso_symm_parts]
  rw [heq, kDistToStat_fin_one hπ P (Finset.univ \ A), leaveOutDistToStat_def]

/-- Genuine-carrier counterexample to the unshifted $(1 - e^{-1})$ inequality for
`g(S) = -kDistToStat π P (V.complIn S)` on `coupledFlipMatrix 3 (1 / 2)` at `k = 2`, `m = 1`:
for `V` partitioning `Fin 3` into `{0, 1}` and `{2}`, every feasible `S ≤ V` with
`S.supp.card ≤ 1` leaves `1 ≤ (V.parts 0 \ S.parts 0).card`, so `g(OPT) < 0` and
`(1 - e^{-1}) g(OPT) > g(OPT) ≥ g(S_1)`. -/
theorem kDistToStat_complIn_unshifted_counterexample :
    let π := uniformBoolCubeDist 3
    let P := coupledFlipMatrix 3 (1 / 2)
    let V : KSubpartition 2 (Fin 3) :=
      { parts := ![{0, 1}, {2}]
        pairwise_disjoint := fun i j hij ↦ by
          fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide }
    let g : KSubpartition 2 (Fin 3) → ℝ := fun S ↦ -kDistToStat π P (V.complIn S)
    let feas := V.belowFinset.filter (fun S ↦ S.supp.card ≤ 1)
    let S_1 := genDistortedGreedySet g 0 V 1
    IsFullSupportProbDist π ∧ IsProductProbDist π ∧
      IsStochasticMatrix P ∧ IsStationaryMeasure P π ∧
      ∃ OPT ∈ feas, (∀ T ∈ feas, g T ≤ g OPT) ∧
        ¬ ((1 - Real.exp (-1)) * g OPT ≤ g S_1) := by
  intro π P V g feas S_1
  have hpIoo : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := by norm_num
  have hpIcc : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  have hπ := isFullSupportProbDist_uniformBoolCubeDist 3
  have hP := isStochasticMatrix_coupledFlipMatrix 3 hpIcc
  refine ⟨hπ, isProductProbDist_uniformBoolCubeDist 3, hP,
    isStationaryMeasure_coupledFlipMatrix 3 (1 / 2), ?_⟩
  have hne : feas.Nonempty :=
    ⟨⊥, Finset.mem_filter.mpr ⟨KSubpartition.mem_belowFinset_iff.mpr bot_le, by simp⟩⟩
  obtain ⟨OPT, hOPT, hmax⟩ := Finset.exists_max_image feas g hne
  rcases Finset.mem_filter.mp hOPT with ⟨hOPTbelow, hOPTcard⟩
  have hOPTV : OPT ≤ V := KSubpartition.mem_belowFinset_iff.mp hOPTbelow
  have hOPT0_le : (OPT.parts 0).card ≤ 1 := by
    calc
      (OPT.parts 0).card ≤ OPT.supp.card := Finset.card_le_card (OPT.subset_supp 0)
      _ ≤ 1 := hOPTcard
  have hV0_card : (V.parts 0).card = 2 := by decide
  have hsdiff0 : 1 ≤ (V.parts 0 \ OPT.parts 0).card := by
    rw [Finset.card_sdiff_of_subset (hOPTV 0), hV0_card]
    omega
  have hpos0 : 0 < distToStat π P (V.parts 0 \ OPT.parts 0) :=
    subsetDistToStat_coupledFlipMatrix_pos hsdiff0 hpIoo
  have hpos : 0 < kDistToStat π P (V.complIn OPT) := by
    rw [kDistToStat_complIn_eq_sum hπ hP V OPT]
    exact lt_of_lt_of_le hpos0 (Finset.single_le_sum
      (fun l _ ↦ distToStat_nonneg hπ hP (V.parts l \ OPT.parts l)) (Finset.mem_univ 0))
  have hgOPT_neg : g OPT < 0 := by dsimp [g]; linarith
  have hS1_mem : S_1 ∈ feas := Finset.mem_filter.mpr
    ⟨KSubpartition.mem_belowFinset_iff.mpr (genDistortedGreedySet_le g 0 V 1),
      card_supp_genDistortedGreedySet_le g 0 V 1⟩
  have hexp : 0 < Real.exp (-1) := Real.exp_pos (-1)
  refine ⟨OPT, hOPT, hmax, fun hle ↦ ?_⟩
  nlinarith [hmax S_1 hS1_mem]

/-- Intended-domain joint non-vacuity check on `coupledFlipMatrix d p` (`2 ≤ d`,
`p ∈ Set.Ioo 0 1`): `uniformBoolCubeDist d` and `coupledFlipMatrix d p` jointly satisfy full
support, product structure, stochasticity, stationarity, strict positivity of `distToStat` on
every nonempty subset, `supermodularityRatio = 1`, and strict positivity of `kDistToStat` on
nontrivial $k$-subpartitions. -/
theorem coupledFlipMatrix_stationarity_nonvacuity {d : ℕ} (hd : 2 ≤ d) {p : ℝ}
    (hp : p ∈ Set.Ioo 0 1) :
    let π := uniformBoolCubeDist d
    let P := coupledFlipMatrix d p
    IsFullSupportProbDist π ∧ IsProductProbDist π ∧
      IsStochasticMatrix P ∧ IsStationaryMeasure P π ∧
      0 < distToStat π P Finset.univ ∧
      supermodularityRatio (distToStat π P) Finset.univ 2 = 1 ∧
      ∃ V : KSubpartition 2 (Fin d), 0 < kDistToStat π P V := by
  intro π P
  have hπ := isFullSupportProbDist_uniformBoolCubeDist d
  have hprod := isProductProbDist_uniformBoolCubeDist d
  have hP := isStochasticMatrix_coupledFlipMatrix d (Set.Ioo_subset_Icc_self hp)
  have hstat := isStationaryMeasure_coupledFlipMatrix d p
  refine ⟨hπ, hprod, hP, hstat, distToStat_coupledFlipMatrix_pos (by omega) hp,
    supermodularityRatio_distToStat_eq_one_of_isProductProbDist hπ hprod hP hstat Finset.univ 2,
    ?_⟩
  let A : Finset (Fin d) := {⟨0, by omega⟩}
  have hdisj : Disjoint A (⊥ : KSubpartition 2 (Fin d)).supp := by simp
  let V := (⊥ : KSubpartition 2 (Fin d)).unionAt 0 A hdisj
  refine ⟨V, ?_⟩
  rw [kDistToStat_eq_sum hπ hP V, Fin.sum_univ_two]
  have hV0 : V.parts 0 = A := by simp [V, KSubpartition.unionAt_parts_self]
  have hV1 : V.parts 1 = ∅ := by
    dsimp [V]
    rw [KSubpartition.unionAt_parts_ne _ A hdisj (by decide : (1 : Fin 2) ≠ 0),
      KSubpartition.bot_parts]
  rw [hV0, hV1, distToStat_empty hπ hP, add_zero]
  exact subsetDistToStat_coupledFlipMatrix_pos (by simp [A]) hp

end ComplInKDistToStat

end Papers.arxiv_2503_23340
