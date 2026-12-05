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
# Supermodular Minimization of Distance to Independence on Multivariate Markov Chains

This module formalizes supermodular minimization (equivalently submodular and orthant-submodular
maximization of the negated objective) for coordinate-subset, complement-subset, tensorized
$k$-subpartition, and complement-$k$-subpartition distances to independence of multivariate Markov
chains under standard Lean axioms.

## Main declarations

- `subsetDistToIndep_eq_zero_of_card_le_one`, `leaveOutDistToIndep_eq_zero_of_sub_one_le_card`,
  `subsetDistToIndep_insert_sub`, `neg_subsetDistToIndep_erase_univ_sub`,
  `korteVygenMonotonize_neg_subsetDistToIndep_eq_entropyRate`,
  `korteVygenMonotonize_neg_subsetDistToIndep_eq_distToFact`,
  `subsetDistToIndep_distorted_greedy_bound`, `subsetDistToIndep_distorted_greedy_bound_card_eq`,
  `subsetDistToIndep_distorted_greedy_bound_sup'`: small-cardinality and large-complement
  triviality, Korte–Vygen monotonization identities, and distorted greedy $(1 - e^{-1})$
  guarantees for subset distance to independence.
- `leaveOutDistToIndep_distorted_greedy_bound`, `leaveOutDistToIndep_batch_greedy_bound`,
  `leaveOutDistToIndep_unshifted_counterexample`: baseline-shifted $(1 - e^{-1})$ guarantees for
  complement distance to independence via zero-cost distorted greedy and unit-step batch greedy,
  with a genuine-carrier counterexample to the unshifted inequality when $f(\emptyset) < 0$.
- `kDistToIndep_eq_zero_of_parts_card_le_one`, `exists_parts_card_le_one_of_le_k`,
  `exists_two_le_card_parts_of_lt_card_supp`, `kDistToIndep_mono`,
  `kMarginalGain_kDistToIndep_of_notMem_supp`, `kMarginalGain_add_kDistToIndep_of_notMem_supp`,
  `isPairwiseMonotone_kDistToIndep`, `kMarginalGain_add_kDistToIndep_pos_iff`,
  `kMarginalGain_add_kDistToIndep_bot_eq_zero`,
  `kMarginalGain_add_kDistToIndep_coupledFlipMatrix_pos_iff`,
  `isOrthantSupermodular_kDistToIndep_of_isProductProbDist`,
  `isOrthantSubmodular_neg_kDistToIndep_of_isProductProbDist`,
  `not_isKSupermodular_kDistToIndep_of_pos`,
  `isKSupermodular_kDistToIndep_iff_distToIndep_eq_zero`: pigeonhole triviality, unconditional
  pairwise monotonicity, sharp strict-positivity criteria, orthant supermodularity under product
  stationary distributions, and failure of $k$-supermodularity for non-factorizable chains.
- `neg_kDistToIndep_eraseAt_sub_eq_disjointPairFact`,
  `neg_kDistToIndep_eraseAt_sub_eq_entropyRate`,
  `orthantMonotonize_neg_kDistToIndep_eq_of_le`,
  `genDistortedGreedySet_neg_kDistToIndep_congr`,
  `kDistToIndep_gen_distorted_greedy_bound`,
  `orthantMonotonize_neg_kDistToIndep_fin_one`,
  `kModularCost_neg_kDistToIndep_fin_one`: constrained orthant monotonization, trajectory
  congruence, generalized distorted greedy $(1 - e^{-1})$ guarantee, and $k = 1$ reduction.
- `antitone_kDistToIndep_complIn`, `isKSupermodular_kDistToIndep_complIn_of_isProductProbDist`,
  `kDistToIndep_complIn_eq_zero_of_card_sdiff_le_one`,
  `exists_two_le_card_sdiff_of_le`, `exists_le_complIn_parts_card_le_one`,
  `kDistToIndep_complIn_gen_distorted_greedy_bound`,
  `kDistToIndep_complIn_unshifted_counterexample`: unconditional antitonicity, product-form
  $k$-supermodularity, pigeonhole triviality, and sharp baseline-shifted generalized distorted
  greedy $(1 - e^{-1})$ guarantee for complement $k$-subpartition distance to independence.

## Source correspondence

Source file: `submodular_untracked.tex` (`arXiv:2503.23340`):

- `\label{sec:dist2indp}`, `\label{cor:dist2indp}`:
  `subsetDistToIndep_eq_zero_of_card_le_one`, `neg_subsetDistToIndep_erase_univ_sub`,
  `korteVygenMonotonize_neg_subsetDistToIndep_eq_entropyRate`,
  `korteVygenMonotonize_neg_subsetDistToIndep_eq_distToFact`,
  `subsetDistToIndep_distorted_greedy_bound`, `subsetDistToIndep_distorted_greedy_bound_card_eq`,
  `subsetDistToIndep_distorted_greedy_bound_sup'`.
- `\label{sec:dist2indp_c}`: `leaveOutDistToIndep_eq_zero_of_sub_one_le_card`,
  `leaveOutDistToIndep_distorted_greedy_bound`, `leaveOutDistToIndep_batch_greedy_bound`,
  `leaveOutDistToIndep_unshifted_counterexample`.
- `\label{lem:ind_dist2indp}`, unnumbered pairwise-monotonicity lemma, `\label{cor:gen_dist2indp}`:
  `kDistToIndep_eq_zero_of_parts_card_le_one`, `exists_parts_card_le_one_of_le_k`,
  `exists_two_le_card_parts_of_lt_card_supp`, `kMarginalGain_add_kDistToIndep_of_notMem_supp`,
  `isPairwiseMonotone_kDistToIndep`, `kMarginalGain_add_kDistToIndep_pos_iff`,
  `kMarginalGain_add_kDistToIndep_bot_eq_zero`,
  `kMarginalGain_add_kDistToIndep_coupledFlipMatrix_pos_iff`,
  `isOrthantSupermodular_kDistToIndep_of_isProductProbDist`,
  `not_isKSupermodular_kDistToIndep_of_pos`, `neg_kDistToIndep_eraseAt_sub_eq_disjointPairFact`,
  `neg_kDistToIndep_eraseAt_sub_eq_entropyRate`, `orthantMonotonize_neg_kDistToIndep_eq_of_le`,
  `genDistortedGreedySet_neg_kDistToIndep_congr`, `kDistToIndep_gen_distorted_greedy_bound`,
  `orthantMonotonize_neg_kDistToIndep_fin_one`.
- `\label{sec:gen_dist2indp_c}`,
  unnumbered $k$-supermodularity lemma and $(1 - e^{-1})$ corollary:
  `antitone_kDistToIndep_complIn`, `isKSupermodular_kDistToIndep_complIn_of_isProductProbDist`,
  `kDistToIndep_complIn_eq_zero_of_card_sdiff_le_one`, `exists_two_le_card_sdiff_of_le`,
  `exists_le_complIn_parts_card_le_one`, `kDistToIndep_complIn_gen_distorted_greedy_bound`,
  `kDistToIndep_complIn_unshifted_counterexample`.

## Formalization Notes

- **Product-form hypothesis `IsProductProbDist π` in supermodularity-dependent claims**: As noted
  in `InformationDistances.lean`, submodularity of $S \mapsto -\mathbb{I}(P^{(S)})$ and
  $S \mapsto -\mathbb{I}(P^{(-S)})$ requires `IsProductProbDist π`; accordingly
  `\label{cor:dist2indp}`, and the
  $k$-supermodularity / greedy statements of `\label{sec:gen_dist2indp_c}` include
  `IsProductProbDist π`, whereas pairwise monotonicity of `kDistToIndep`, failure of
  $k$-supermodularity for $0 < \mathbb{I}(P)$, and antitonicity of
  $\mathbf{S} \mapsto \mathbb{I}(\bigotimes_j P^{(V_j \setminus S_j)})$ hold unconditionally for
  every full-support $\pi$ and stochastic $P$.
- **Strict pairwise monotonicity at $\mathbf{S} = \bot$ in Section 5.2**: The unnumbered lemma in
  Section 5.2 asserts that when $P$ is non-factorizable and $\pi$-stationary,
  $\Delta_{e,i} f(\mathbf{S}) + \Delta_{e,j} f(\mathbf{S}) > 0$ for all $i \ne j$ and
  $e \notin \mathrm{supp}(\mathbf{S})$. At $\mathbf{S} = \bot$ ($S_i = S_j = \emptyset$), however,
  $D(P^{(\{e\})} \Vert P^{(\emptyset)} \otimes P^{(\{e\})}) = 0$, so the pairwise marginal-gain
  sum vanishes identically (`kMarginalGain_add_kDistToIndep_bot_eq_zero`, instantiated on the
  $\pi$-stationary globally non-factorizable chain `coupledFlipMatrix` in
  `coupledFlipMatrix_pairwise_strict_bot_counterexample`). We prove the exact positivity criterion
  `kMarginalGain_add_kDistToIndep_pos_iff` and show on `coupledFlipMatrix d p` that strict
  positivity holds if and only if $(S_i \ne \emptyset \lor S_j \ne \emptyset)$
  (`kMarginalGain_add_kDistToIndep_coupledFlipMatrix_pos_iff`).
- **Negative baseline $f(\emptyset) < 0$ / $g(\bot) < 0$ in `\label{sec:dist2indp_c}` and
  `\label{sec:gen_dist2indp_c}`**: For $f(S) = -\mathbb{I}(P^{(-S)})$ and
  $g(\mathbf{S}) = -\mathbb{I}(\bigotimes_j P^{(V_j \setminus S_j)})$, the empty-set values
  $f(\emptyset) = -\mathbb{I}(P)$ and $g(\bot) = -\mathbb{I}(\bigotimes_j P^{(V_j)})$ are strictly
  negative whenever the chain is non-independent, violating the $g(\emptyset) \ge 0$ requirement
  of `\label{alg:generalized_distorted_greedy}` / `\label{thm:lb_gen_distgrdy}` and Nemhauser–
  Wolsey–Fisher greedy maximization. Moreover, whenever the feasible maximum satisfies
  $g(\mathbf{OPT}) < 0$, any feasible output $\mathbf{S}_m$ satisfies
  $g(\mathbf{S}_m) \le g(\mathbf{OPT}) < (1 - e^{-1}) g(\mathbf{OPT})$, refuting the unshifted
  inequality (`leaveOutDistToIndep_unshifted_counterexample`,
  `kDistToIndep_complIn_unshifted_counterexample`). Subtracting $g(\bot)$ yields the sharp
  baseline-shifted $(1 - e^{-1})$ guarantees `leaveOutDistToIndep_distorted_greedy_bound`,
  `leaveOutDistToIndep_batch_greedy_bound`, and `kDistToIndep_complIn_gen_distorted_greedy_bound`.
-/

public section

namespace Papers.arxiv_2503_23340

open Finset Matrix Optimization ProbabilityTheory InformationTheory
open scoped BigOperators

/-! ### 1. Subset Distance to Independence and Distorted Greedy Minimization -/

noncomputable section SubsetDistToIndep

variable {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

/-- Whenever `S.card ≤ 1` (`S = ∅` or `S = {e}`), `subsetDistToIndep π P S = 0`. -/
theorem subsetDistToIndep_eq_zero_of_card_le_one {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) {P : Matrix (CoordSpace X) (CoordSpace X) ℝ}
    (hP : IsStochasticMatrix P) {S : Finset I} (hS : S.card ≤ 1) :
    subsetDistToIndep π P S = 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hS with h0 | h1
  · rw [Finset.card_eq_zero.mp h0]
    exact subsetDistToIndep_empty hπ hP
  · obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp h1
    exact subsetDistToIndep_singleton π P e

/-- Whenever `Fintype.card I - 1 ≤ S.card`, the complement `Finset.univ \ S` has at most one
coordinate and `leaveOutDistToIndep π P S = 0`. -/
theorem leaveOutDistToIndep_eq_zero_of_sub_one_le_card {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) {P : Matrix (CoordSpace X) (CoordSpace X) ℝ}
    (hP : IsStochasticMatrix P) {S : Finset I} (hS : Fintype.card I - 1 ≤ S.card) :
    leaveOutDistToIndep π P S = 0 := by
  rw [leaveOutDistToIndep_def]
  apply subsetDistToIndep_eq_zero_of_card_le_one hπ hP
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
  omega

/-- Marginal increment of `subsetDistToIndep` upon inserting a fresh coordinate `e ∉ A`:
$\mathbb{I}(P^{(A \cup \{e\})}) - \mathbb{I}(P^{(A)}) =
D_{\mathrm{KL}}(P^{(A \cup \{e\})} \Vert P^{(A)} \otimes P^{(\{e\})})$. -/
theorem subsetDistToIndep_insert_sub {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    {A : Finset I} {e : I} (he : e ∉ A) :
    subsetDistToIndep π P (insert e A) - subsetDistToIndep π P A =
      disjointPairFact π P A {e} := by
  have hdisj : Disjoint A {e} := Finset.disjoint_singleton_right.mpr he
  have hunion : A ∪ {e} = insert e A := Finset.union_comm A {e}
  rw [subsetDistToIndep_eq_sum_keepInEntropyRate_sub hπ hP (insert e A),
    subsetDistToIndep_eq_sum_keepInEntropyRate_sub hπ hP A,
    Finset.sum_insert he, disjointPairFact_eq_entropyRate hπ hP hdisj, hunion]
  ring

/-- At `Finset.univ`, `disjointPairFact π P (Finset.univ \ {e}) {e}` coincides with
`distToFact π P {e}`. -/
theorem disjointPairFact_sdiff_singleton_univ {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) {P : Matrix (CoordSpace X) (CoordSpace X) ℝ}
    (hP : IsStochasticMatrix P) (e : I) :
    disjointPairFact π P (Finset.univ \ {e}) {e} = distToFact π P {e} := by
  have hdisj : Disjoint (Finset.univ \ {e} : Finset I) {e} := disjoint_sdiff_self_left
  have hunion : (Finset.univ \ {e} : Finset I) ∪ {e} = Finset.univ :=
    Finset.sdiff_union_of_subset (Finset.subset_univ {e})
  rw [disjointPairFact_eq_entropyRate hπ hP hdisj, hunion, keepInEntropyRate_univ hπ P,
    distToFact_eq_entropyRate hπ hP {e}]
  ring

/-- Single-coordinate erase decrement of `S ↦ -subsetDistToIndep π P S` at `Finset.univ`: both
the entropy-rate expansion $H(P^{(-e)}) + H(P^{(e)}) - H(P)$ and the KL divergence
`distToFact π P {e}` equal
`(-subsetDistToIndep π P (Finset.univ.erase e)) - (-subsetDistToIndep π P Finset.univ)`. -/
theorem neg_subsetDistToIndep_erase_univ_sub {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) {P : Matrix (CoordSpace X) (CoordSpace X) ℝ}
    (hP : IsStochasticMatrix P) (e : I) :
    (-subsetDistToIndep π P (Finset.univ.erase e)) - (-subsetDistToIndep π P Finset.univ) =
      distToFact π P {e} ∧
    distToFact π P {e} =
      keepInEntropyRate π P (Finset.univ \ {e}) + keepInEntropyRate π P {e} -
        markovEntropyRate π P := by
  refine ⟨?_, by rw [distToFact_eq_entropyRate hπ hP {e}]; ring⟩
  have hins : insert e (Finset.univ.erase e) = (Finset.univ : Finset I) :=
    Finset.insert_erase (Finset.mem_univ e)
  have hnot : e ∉ (Finset.univ : Finset I).erase e := Finset.notMem_erase e Finset.univ
  have hstep := subsetDistToIndep_insert_sub hπ hP hnot
  rw [hins, ← Finset.sdiff_singleton_eq_erase,
    disjointPairFact_sdiff_singleton_univ hπ hP e] at hstep
  rw [← Finset.sdiff_singleton_eq_erase]
  linarith

/-- Entropy-rate form of Korte–Vygen monotonization of `S ↦ -subsetDistToIndep π P S` on
`Finset.univ`. -/
theorem korteVygenMonotonize_neg_subsetDistToIndep_eq_entropyRate {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) {P : Matrix (CoordSpace X) (CoordSpace X) ℝ}
    (hP : IsStochasticMatrix P) (β : ℝ) (S : Finset I) :
    korteVygenMonotonize (fun T ↦ -subsetDistToIndep π P T) β Finset.univ S =
      -subsetDistToIndep π P S - β +
        ∑ e ∈ S,
          (keepInEntropyRate π P (Finset.univ \ {e}) + keepInEntropyRate π P {e} -
            markovEntropyRate π P) := by
  rw [korteVygenMonotonize_def]
  congr 1
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rcases neg_subsetDistToIndep_erase_univ_sub hπ hP e with ⟨h1, h2⟩
  exact h1.trans h2

/-- KL-divergence form of Korte–Vygen monotonization of `S ↦ -subsetDistToIndep π P S` on
`Finset.univ`: adding $\sum_{e \in S} D_{\mathrm{KL}}(P \Vert P^{(e)} \otimes P^{(-e)})$ yields a
globally monotone submodular objective when $\pi$ has product form. -/
theorem korteVygenMonotonize_neg_subsetDistToIndep_eq_distToFact {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) {P : Matrix (CoordSpace X) (CoordSpace X) ℝ}
    (hP : IsStochasticMatrix P) (β : ℝ) (S : Finset I) :
    korteVygenMonotonize (fun T ↦ -subsetDistToIndep π P T) β Finset.univ S =
      -subsetDistToIndep π P S - β + ∑ e ∈ S, distToFact π P {e} := by
  rw [korteVygenMonotonize_def]
  congr 1
  exact Finset.sum_congr rfl fun e _ ↦ (neg_subsetDistToIndep_erase_univ_sub hπ hP e).1

/-- Distorted greedy $(1 - e^{-1})$ lower bound for supermodular minimization of
`subsetDistToIndep π P` under a product-form full-support distribution $\pi$: running
`distortedGreedySet` on
`g = korteVygenMonotonize (fun T ↦ -subsetDistToIndep π P T) 0 Finset.univ` and modular weights
`w₀ e = distToFact π P {e}` returns `S_m` with `S_m.card ≤ m` and
$(1 - e^{-1}) g(\mathrm{OPT}) - c(\mathrm{OPT}) \le -\mathbb{I}(P^{(S_m)})$ for every `OPT` with
`OPT.card ≤ m`. -/
theorem subsetDistToIndep_distorted_greedy_bound {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) (hprod : IsProductProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    (m : ℕ) {OPT : Finset I} (hcard : OPT.card ≤ m) :
    let g := korteVygenMonotonize (fun T ↦ -subsetDistToIndep π P T) 0 Finset.univ
    let w₀ : I → ℝ := fun e ↦ distToFact π P {e}
    let S_m := distortedGreedySet g w₀ Finset.univ m
    S_m.card ≤ m ∧
      (1 - Real.exp (-1)) * g OPT - modularCost w₀ OPT ≤ -subsetDistToIndep π P S_m := by
  intro g w₀ S_m
  have hf_sub := isSubmodular_neg_subsetDistToIndep_of_isProductProbDist hπ hprod hP
  have hg_sub : TauCeti.IsSubmodular g := isSubmodular_korteVygenMonotonize hf_sub 0 Finset.univ
  have hg_mono : Monotone g :=
    fun _ _ hAB ↦ monotoneOn_korteVygenMonotonize hf_sub 0 hAB (Finset.subset_univ _)
  have hg0 : 0 ≤ g ∅ := by simp [g, subsetDistToIndep_empty hπ hP]
  have hw : ∀ e ∈ (Finset.univ : Finset I), 0 ≤ w₀ e :=
    fun e _ ↦ distToFact_nonneg hπ hP {e}
  refine ⟨card_distortedGreedySet_le g w₀ Finset.univ m, ?_⟩
  have hbound := distorted_greedy_bound hg_sub hg_mono hg0 hw m (Finset.subset_univ OPT) hcard
  have hrec : g S_m - modularCost w₀ S_m = -subsetDistToIndep π P S_m := by
    rw [show g S_m = -subsetDistToIndep π P S_m - 0 + ∑ e ∈ S_m, distToFact π P {e} from
      korteVygenMonotonize_neg_subsetDistToIndep_eq_distToFact hπ hP 0 S_m, modularCost_def]
    ring
  rwa [hrec] at hbound

/-- Specialization of `subsetDistToIndep_distorted_greedy_bound` to exact-cardinality competitors
`OPT` with `OPT.card = m`. -/
theorem subsetDistToIndep_distorted_greedy_bound_card_eq {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) (hprod : IsProductProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    {m : ℕ} {OPT : Finset I} (hcard : OPT.card = m) :
    let g := korteVygenMonotonize (fun T ↦ -subsetDistToIndep π P T) 0 Finset.univ
    let w₀ : I → ℝ := fun e ↦ distToFact π P {e}
    let S_m := distortedGreedySet g w₀ Finset.univ m
    S_m.card ≤ m ∧
      (1 - Real.exp (-1)) * g OPT - modularCost w₀ OPT ≤ -subsetDistToIndep π P S_m :=
  subsetDistToIndep_distorted_greedy_bound hπ hprod hP m hcard.le

/-- Exact-cardinality `powersetCard m` supremum form of `subsetDistToIndep_distorted_greedy_bound`
when `m ≤ Fintype.card I` (in particular when `2 ≤ m ≤ Fintype.card I`): there exists an exact
maximizer `OPT ∈ (Finset.univ : Finset I).powersetCard m` of `-subsetDistToIndep π P` satisfying
the distorted greedy $(1 - e^{-1})$ lower bound, and the bound holds uniformly over all
`powersetCard m` competitors. -/
theorem subsetDistToIndep_distorted_greedy_bound_sup' {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) (hprod : IsProductProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    {m : ℕ} (hm : m ≤ Fintype.card I) :
    let g := korteVygenMonotonize (fun T ↦ -subsetDistToIndep π P T) 0 Finset.univ
    let w₀ : I → ℝ := fun e ↦ distToFact π P {e}
    let S_m := distortedGreedySet g w₀ Finset.univ m
    let feas := (Finset.univ : Finset I).powersetCard m
    have hne : feas.Nonempty :=
      Finset.powersetCard_nonempty.mpr (by simpa [Finset.card_univ] using hm)
    S_m.card ≤ m ∧
      feas.sup' hne (fun OPT ↦ (1 - Real.exp (-1)) * g OPT - modularCost w₀ OPT) ≤
        -subsetDistToIndep π P S_m ∧
      ∃ OPT ∈ feas,
        -subsetDistToIndep π P OPT = feas.sup' hne (fun T ↦ -subsetDistToIndep π P T) ∧
          (1 - Real.exp (-1)) * g OPT - modularCost w₀ OPT ≤ -subsetDistToIndep π P S_m := by
  intro g w₀ S_m feas hne
  refine ⟨card_distortedGreedySet_le g w₀ Finset.univ m, ?_, ?_⟩
  · refine Finset.sup'_le hne _ fun OPT hOPT ↦ ?_
    exact (subsetDistToIndep_distorted_greedy_bound_card_eq hπ hprod hP
      (Finset.mem_powersetCard.mp hOPT).2).2
  · obtain ⟨OPT, hOPT, hmax⟩ := Finset.exists_mem_eq_sup' hne (fun T ↦ -subsetDistToIndep π P T)
    exact ⟨OPT, hOPT, hmax.symm,
      (subsetDistToIndep_distorted_greedy_bound_card_eq hπ hprod hP
        (Finset.mem_powersetCard.mp hOPT).2).2⟩

end SubsetDistToIndep

/-! ### 2. Complement Subset Distance to Independence -/

noncomputable section LeaveOutDistToIndep

variable {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

/-- Baseline-shifted $(1 - e^{-1})$ guarantee for `f(S) = -leaveOutDistToIndep π P S` via
zero-cost `distortedGreedySet` under `IsProductProbDist π`: since $f(\emptyset) =
-\mathbb{I}(P) \le 0$, the gain $f(S_m) - f(\emptyset) = \mathbb{I}(P) - \mathbb{I}(P^{(-S_m)})$
achieves at least $(1 - e^{-1})(\mathbb{I}(P) - \mathbb{I}(P^{(-\mathrm{OPT})}))$ for every `OPT`
with `OPT.card ≤ m`. -/
theorem leaveOutDistToIndep_distorted_greedy_bound {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) (hprod : IsProductProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    (m : ℕ) {OPT : Finset I} (hcard : OPT.card ≤ m) :
    let f := fun S : Finset I ↦ -leaveOutDistToIndep π P S
    let S_m := distortedGreedySet f 0 Finset.univ m
    S_m.card ≤ m ∧
      (1 - Real.exp (-1)) * (distToIndep π P - leaveOutDistToIndep π P OPT) ≤
        distToIndep π P - leaveOutDistToIndep π P S_m := by
  intro f S_m
  have hf_sub : TauCeti.IsSubmodular f :=
    isSubmodular_neg_leaveOutDistToIndep_of_isProductProbDist hπ hprod hP
  have hf_mono : Monotone f := fun _ _ hAB ↦ neg_le_neg (leaveOutDistToIndep_anti hπ hP hAB)
  refine ⟨card_distortedGreedySet_le f 0 Finset.univ m, ?_⟩
  have hsh := distorted_greedy_bound_zero_cost_shifted hf_sub hf_mono m
    (Finset.subset_univ OPT) hcard
  have h0 : f ∅ = -distToIndep π P := by simp [f, leaveOutDistToIndep_empty hπ P]
  have h1 : f OPT - f ∅ = distToIndep π P - leaveOutDistToIndep π P OPT := by
    rw [h0]; dsimp [f]; ring
  have h2 : f S_m - f ∅ = distToIndep π P - leaveOutDistToIndep π P S_m := by
    rw [h0]; dsimp [f]; ring
  rwa [h1, h2] at hsh

/-- Baseline-shifted $(1 - e^{-1})$ guarantee for complement distance to independence via
unit-step `batchGreedySet` (`q = fun _ ↦ 1`, where `supermodularityRatio = 1` and
`submodularityRatio = 1` under `IsProductProbDist π`). -/
theorem leaveOutDistToIndep_batch_greedy_bound {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) (hprod : IsProductProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    (m : ℕ) {OPT : Finset I} (hcard : OPT.card ≤ m) :
    let f_shift := fun S : Finset I ↦ distToIndep π P - leaveOutDistToIndep π P S
    let S_m := batchGreedySet f_shift Finset.univ (fun _ ↦ 1) m
    S_m.card ≤ m ∧ (m ≤ Fintype.card I → S_m.card = m) ∧
      (1 - Real.exp (-1)) * (distToIndep π P - leaveOutDistToIndep π P OPT) ≤
        distToIndep π P - leaveOutDistToIndep π P S_m := by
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
    simp [S_m, leaveOutDistToIndep_empty hπ P]
  · have h0 : f_shift ∅ = 0 := by simp [f_shift, leaveOutDistToIndep_empty hπ P]
    have hf_mono : Monotone f_shift :=
      fun _ _ hAB ↦ sub_le_sub_left (leaveOutDistToIndep_anti hπ hP hAB) _
    have hf_sub : TauCeti.IsSubmodular f_shift := by
      have hadd := (TauCeti.isSubmodular_const (distToIndep π P)).add
        (isSubmodular_neg_leaveOutDistToIndep_of_isProductProbDist hπ hprod hP)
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
`f(S) = -leaveOutDistToIndep π P S` on `coupledFlipMatrix 4 (1 / 2)` at `m = 1 ≤ 4 - 2`: every
feasible subset `S` of size at most `1` leaves at least `3 ≥ 2` coupled coordinates, so
`f(OPT) < 0` and `(1 - e^{-1}) f(OPT) > f(OPT) ≥ f(S_1)` for every feasible output `S_1`. -/
theorem leaveOutDistToIndep_unshifted_counterexample :
    let π := uniformBoolCubeDist 4
    let P := coupledFlipMatrix 4 (1 / 2)
    let f := fun S : Finset (Fin 4) ↦ -leaveOutDistToIndep π P S
    let feas := (Finset.univ : Finset (Fin 4)).powerset.filter (fun S ↦ S.card ≤ 1)
    let S_dg := distortedGreedySet f 0 Finset.univ 1
    let S_bg := batchGreedySet
      (fun S ↦ distToIndep π P - leaveOutDistToIndep π P S) Finset.univ (fun _ ↦ 1) 1
    IsFullSupportProbDist π ∧ IsProductProbDist π ∧
      IsStochasticMatrix P ∧ IsStationaryMeasure P π ∧
      ∃ OPT ∈ feas, (∀ T ∈ feas, f T ≤ f OPT) ∧
        ¬ ((1 - Real.exp (-1)) * f OPT ≤ f S_dg) ∧
        ¬ ((1 - Real.exp (-1)) * f OPT ≤ f S_bg) := by
  intro π P f feas S_dg S_bg
  have hpIoo : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := by norm_num
  have hpIcc : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  refine ⟨isFullSupportProbDist_uniformBoolCubeDist 4, isProductProbDist_uniformBoolCubeDist 4,
    isStochasticMatrix_coupledFlipMatrix 4 hpIcc, isStationaryMeasure_coupledFlipMatrix 4 (1 / 2),
    ?_⟩
  have hne : feas.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨by simp, by simp⟩⟩
  obtain ⟨OPT, hOPT, hmax⟩ := Finset.exists_max_image feas f hne
  have hOPT_card : OPT.card ≤ 1 := (Finset.mem_filter.mp hOPT).2
  have hcompl_card : 2 ≤ (Finset.univ \ OPT).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ OPT), Finset.card_univ, Fintype.card_fin]
    omega
  have hpos : 0 < leaveOutDistToIndep π P OPT :=
    subsetDistToIndep_coupledFlipMatrix_pos hcompl_card hpIoo
  have hfOPT_neg : f OPT < 0 := by dsimp [f]; linarith
  have hSdg_mem : S_dg ∈ feas := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), card_distortedGreedySet_le f 0 Finset.univ 1⟩
  have hSbg_mem : S_bg ∈ feas := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
    rw [card_batchGreedySet _ Finset.univ (fun _ ↦ 1) 1]
    exact (Nat.min_le_left _ _).trans (by simp)
  have hexp : 0 < Real.exp (-1) := Real.exp_pos (-1)
  refine ⟨OPT, hOPT, hmax, ?_, ?_⟩
  · intro hle
    nlinarith [hmax S_dg hSdg_mem]
  · intro hle
    nlinarith [hmax S_bg hSbg_mem]

end LeaveOutDistToIndep

/-! ### 3. Tensorized $k$-Subpartition Distance to Independence -/

noncomputable section TensorizedDistToIndep

variable {k : ℕ} {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

/-- Whenever every part `S.parts j` has cardinality at most `1`, `kDistToIndep π P S = 0`. -/
theorem kDistToIndep_eq_zero_of_parts_card_le_one {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) {P : Matrix (CoordSpace X) (CoordSpace X) ℝ}
    (hP : IsStochasticMatrix P) {S : KSubpartition k I}
    (hS : ∀ j : Fin k, (S.parts j).card ≤ 1) :
    kDistToIndep π P S = 0 := by
  rw [kDistToIndep_eq_sum hπ hP]
  exact Finset.sum_eq_zero fun j _ ↦ subsetDistToIndep_eq_zero_of_card_le_one hπ hP (hS j)

/-- Whenever `m ≤ k` and `m ≤ Fintype.card I`, there exists a $k$-subpartition `S` of exact
support cardinality `m` whose parts all have cardinality at most `1`, so
`kDistToIndep π P S = 0`. -/
theorem exists_parts_card_le_one_of_le_k {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    {m : ℕ} (hmk : m ≤ k) (hmI : m ≤ Fintype.card I) :
    ∃ S : KSubpartition k I,
      S.supp.card = m ∧ (∀ j : Fin k, (S.parts j).card ≤ 1) ∧ kDistToIndep π P S = 0 := by
  obtain ⟨A, -, hAcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset I))
    (by simpa [Finset.card_univ] using hmI)
  let emb := A.equivFin.trans (Fin.castOrderIso hAcard).toEquiv
  let S : KSubpartition k I :=
    { parts := fun j ↦
        if hj : j.1 < m then {(emb.symm ⟨j.1, hj⟩).1} else ∅
      pairwise_disjoint := fun j₁ j₂ hj12 ↦ by
        simp only [Function.onFun]
        split_ifs with h1 h2
        · refine Finset.disjoint_singleton.mpr fun hval ↦ hj12 (Fin.ext ?_)
          have heq : emb.symm ⟨j₁.1, h1⟩ = emb.symm ⟨j₂.1, h2⟩ := Subtype.ext hval
          simpa using congrArg Fin.val (emb.symm.injective heq)
        · exact Finset.disjoint_empty_right _
        · exact Finset.disjoint_empty_left _
        · exact Finset.disjoint_empty_left _ }
  have hle1 : ∀ j : Fin k, (S.parts j).card ≤ 1 := fun j ↦ by
    dsimp [S]; split_ifs <;> simp
  have hsupp_card : S.supp.card = m := by
    rw [S.card_supp]
    have hsum : (∑ j : Fin k, (S.parts j).card) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 < m), 1 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [S]; split_ifs <;> simp
    rw [hsum, Finset.sum_const, smul_eq_mul, mul_one]
    refine (Finset.card_bij (fun j _ ↦ j.1)
      (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
      (fun a _ b _ hab ↦ Fin.ext hab)
      (fun n hn ↦ ⟨⟨n, (Finset.mem_range.mp hn).trans_le hmk⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hn⟩, rfl⟩)).trans
      (Finset.card_range m)
  exact ⟨S, hsupp_card, hle1, kDistToIndep_eq_zero_of_parts_card_le_one hπ hP hle1⟩

omit [Fintype I] in
/-- Pigeonhole principle on $k$-subpartitions: if `k + 1 ≤ S.supp.card`, then at least one part
`S.parts j` contains at least two coordinates (`2 ≤ (S.parts j).card`). -/
theorem exists_two_le_card_parts_of_lt_card_supp {S : KSubpartition k I}
    (hcard : k + 1 ≤ S.supp.card) :
    ∃ j : Fin k, 2 ≤ (S.parts j).card := by
  by_contra! hlt
  have hsum : S.supp.card ≤ k := by
    rw [S.card_supp]
    calc
      ∑ j : Fin k, (S.parts j).card ≤ ∑ _ : Fin k, 1 :=
        Finset.sum_le_sum fun j _ ↦ Nat.lt_succ_iff.mp (hlt j)
      _ = k := by simp
  omega

/-- Unconditional monotonicity of `kDistToIndep π P` on `KSubpartition k I`. -/
theorem kDistToIndep_mono {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P) :
    Monotone (kDistToIndep π P : KSubpartition k I → ℝ) := by
  intro S T hST
  rw [kDistToIndep_eq_sum hπ hP S, kDistToIndep_eq_sum hπ hP T]
  exact monotone_sum_of_monotone (fun _ ↦ subsetDistToIndep_mono hπ hP) hST

/-- Single-coordinate marginal gain of `kDistToIndep π P` at `e ∉ S.supp`:
$\Delta_{e,i} \mathbb{I}(\bigotimes_l P^{(S_l)}) =
D_{\mathrm{KL}}(P^{(S_i \cup \{e\})} \Vert P^{(S_i)} \otimes P^{(\{e\})})$. -/
theorem kMarginalGain_kDistToIndep_of_notMem_supp {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) {P : Matrix (CoordSpace X) (CoordSpace X) ℝ}
    (hP : IsStochasticMatrix P) (i : Fin k) {e : I} {S : KSubpartition k I} (he : e ∉ S.supp) :
    kMarginalGain (kDistToIndep π P) i e S = disjointPairFact π P (S.parts i) {e} := by
  rw [kMarginalGain_def, kDistToIndep_eq_sum hπ hP, kDistToIndep_eq_sum hπ hP,
    ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · rw [S.assign_parts_self]
    exact subsetDistToIndep_insert_sub hπ hP fun h ↦ he (S.subset_supp i h)
  · intro l _ hli
    rw [S.assign_parts_of_notMem_supp i he l]
    simp [hli]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Pairwise marginal-gain identity for `kDistToIndep π P` at `e ∉ S.supp`:
$\Delta_{e,i} f(\mathbf{S}) + \Delta_{e,j} f(\mathbf{S}) =
D_{\mathrm{KL}}(P^{(S_i \cup \{e\})} \Vert P^{(S_i)} \otimes P^{(\{e\})}) +
D_{\mathrm{KL}}(P^{(S_j \cup \{e\})} \Vert P^{(S_j)} \otimes P^{(\{e\})})$. -/
theorem kMarginalGain_add_kDistToIndep_of_notMem_supp {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) {P : Matrix (CoordSpace X) (CoordSpace X) ℝ}
    (hP : IsStochasticMatrix P) (i j : Fin k) {e : I} {S : KSubpartition k I} (he : e ∉ S.supp) :
    kMarginalGain (kDistToIndep π P) i e S + kMarginalGain (kDistToIndep π P) j e S =
      disjointPairFact π P (S.parts i) {e} + disjointPairFact π P (S.parts j) {e} := by
  rw [kMarginalGain_kDistToIndep_of_notMem_supp hπ hP i he,
    kMarginalGain_kDistToIndep_of_notMem_supp hπ hP j he]

/-- Unconditional pairwise monotonicity of `kDistToIndep π P` for every full-support distribution
$\pi$ and stochastic matrix $P$. -/
theorem isPairwiseMonotone_kDistToIndep {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P) :
    IsPairwiseMonotone (kDistToIndep π P : KSubpartition k I → ℝ) :=
  (kDistToIndep_mono hπ hP).isPairwiseMonotone

/-- Exact strict-positivity criterion for the pairwise marginal-gain sum of `kDistToIndep π P` at
`e ∉ S.supp`: the sum is strictly positive if and only if at least one of
`disjointPairFact π P (S.parts i) {e}` or `disjointPairFact π P (S.parts j) {e}` is strictly
positive. -/
theorem kMarginalGain_add_kDistToIndep_pos_iff {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) {P : Matrix (CoordSpace X) (CoordSpace X) ℝ}
    (hP : IsStochasticMatrix P) (i j : Fin k) {e : I} {S : KSubpartition k I} (he : e ∉ S.supp) :
    0 < kMarginalGain (kDistToIndep π P) i e S + kMarginalGain (kDistToIndep π P) j e S ↔
      0 < disjointPairFact π P (S.parts i) {e} ∨ 0 < disjointPairFact π P (S.parts j) {e} := by
  rw [kMarginalGain_add_kDistToIndep_of_notMem_supp hπ hP i j he]
  have h1 := disjointPairFact_nonneg hπ hP
    (Finset.disjoint_singleton_right.mpr fun h ↦ he (S.subset_supp i h))
  have h2 := disjointPairFact_nonneg hπ hP
    (Finset.disjoint_singleton_right.mpr fun h ↦ he (S.subset_supp j h))
  refine ⟨fun hpos ↦ ?_, fun hor ↦ ?_⟩
  · by_contra! hle
    linarith [hle.1, hle.2]
  · rcases hor with ha | hb <;> linarith

/-- At the empty $k$-subpartition `⊥`, the pairwise marginal-gain sum of `kDistToIndep π P`
vanishes identically for every chain `(π, P)`. -/
@[grind =]
theorem kMarginalGain_add_kDistToIndep_bot_eq_zero {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) {P : Matrix (CoordSpace X) (CoordSpace X) ℝ}
    (hP : IsStochasticMatrix P) (i j : Fin k) (e : I) :
    kMarginalGain (kDistToIndep π P) i e (⊥ : KSubpartition k I) +
      kMarginalGain (kDistToIndep π P) j e (⊥ : KSubpartition k I) = 0 := by
  have he : e ∉ (⊥ : KSubpartition k I).supp := by simp
  rw [kMarginalGain_add_kDistToIndep_of_notMem_supp hπ hP i j he,
    KSubpartition.bot_parts, KSubpartition.bot_parts,
    disjointPairFact_empty_left hπ hP {e}]
  ring

/-- Genuine-carrier counterexample to strict pairwise monotonicity at `S = ⊥`: for `2 ≤ d`,
`2 ≤ k`, and `p ∈ Set.Ioo 0 1`, `coupledFlipMatrix d p` is $\pi$-stationary with full-support
product $\pi$ and has strictly positive `distToFact` on every nonempty proper subset (as well as
`0 < distToIndep`), yet for distinct blocks `i ≠ j` and any `e`, the pairwise marginal-gain sum at
`⊥` equals `0`. -/
theorem coupledFlipMatrix_pairwise_strict_bot_counterexample {d k : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    let π := uniformBoolCubeDist d
    let P := coupledFlipMatrix d p
    let i₀ : Fin k := ⟨0, by omega⟩
    let j₀ : Fin k := ⟨1, by omega⟩
    let e₀ : Fin d := ⟨0, by omega⟩
    IsFullSupportProbDist π ∧ IsProductProbDist π ∧
      IsStochasticMatrix P ∧ IsStationaryMeasure P π ∧
      0 < distToIndep π P ∧
      (∀ A : Finset (Fin d), A.Nonempty → A ≠ Finset.univ → 0 < distToFact π P A) ∧
      i₀ ≠ j₀ ∧ e₀ ∉ (⊥ : KSubpartition k (Fin d)).supp ∧
      kMarginalGain (kDistToIndep π P) i₀ e₀ (⊥ : KSubpartition k (Fin d)) +
        kMarginalGain (kDistToIndep π P) j₀ e₀ (⊥ : KSubpartition k (Fin d)) = 0 := by
  intro π P i₀ j₀ e₀
  have hπ := isFullSupportProbDist_uniformBoolCubeDist d
  have hP := isStochasticMatrix_coupledFlipMatrix d (Set.Ioo_subset_Icc_self hp)
  refine ⟨hπ, isProductProbDist_uniformBoolCubeDist d, hP,
    isStationaryMeasure_coupledFlipMatrix d p, distToIndep_coupledFlipMatrix_pos hd hp, ?_,
    by simp [i₀, j₀, Fin.ext_iff], by simp,
    kMarginalGain_add_kDistToIndep_bot_eq_zero hπ hP i₀ j₀ e₀⟩
  intro A hAne hAuniv
  have hlt : A.card < d := by
    have hle : A.card ≤ d := by simpa using Finset.card_le_univ A
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact absurd (Finset.eq_univ_of_card A (by simpa using heq)) hAuniv
    · exact hlt
  exact distToFact_coupledFlipMatrix_pos (Finset.card_pos.mpr hAne) hlt hp

/-- On `coupledFlipMatrix d p` (`p ∈ Set.Ioo 0 1`), `disjointPairFact` between any nonempty subset
`A` and a fresh singleton `{e}` (`e ∉ A`) is strictly positive. -/
theorem disjointPairFact_coupledFlipMatrix_singleton_pos {d : ℕ} {A : Finset (Fin d)}
    (hA : A.Nonempty) {e : Fin d} (he : e ∉ A) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    0 < disjointPairFact (uniformBoolCubeDist d) (coupledFlipMatrix d p) A {e} := by
  let n := A.card
  have hn : 1 ≤ n := Finset.card_pos.mpr hA
  have hdisj : Disjoint A {e} := Finset.disjoint_singleton_right.mpr he
  have hcard_union : (A ∪ {e}).card = n + 1 := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
  have hπd := isFullSupportProbDist_uniformBoolCubeDist d
  have hPd := isStochasticMatrix_coupledFlipMatrix d (Set.Ioo_subset_Icc_self hp)
  have hπn := isFullSupportProbDist_uniformBoolCubeDist (n + 1)
  have hPn := isStochasticMatrix_coupledFlipMatrix (n + 1) (Set.Ioo_subset_Icc_self hp)
  let S₀ : Finset (Fin (n + 1)) := {0}
  have hS0_card : S₀.card = 1 := Finset.card_singleton 0
  have hcompl_card : (Finset.univ \ S₀).card = n := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S₀), Finset.card_univ, Fintype.card_fin,
      hS0_card]
    omega
  have hpos := distToFact_coupledFlipMatrix_pos (d := n + 1) (S := S₀)
    (by omega) (by omega) hp
  rw [distToFact_eq_entropyRate hπn hPn S₀, keepInEntropyRate_coupledFlipMatrix_eq,
    keepInEntropyRate_coupledFlipMatrix_eq, hS0_card, hcompl_card] at hpos
  rw [disjointPairFact_eq_entropyRate hπd hPd hdisj, keepInEntropyRate_coupledFlipMatrix_eq,
    keepInEntropyRate_coupledFlipMatrix_eq, keepInEntropyRate_coupledFlipMatrix_eq,
    Finset.card_singleton, hcard_union]
  linarith

/-- Sharp repair for strict pairwise monotonicity on `coupledFlipMatrix d p` (`p ∈ Set.Ioo 0 1`):
for `e ∉ S.supp`, the pairwise marginal-gain sum of `kDistToIndep` at `(i, j)` is strictly
positive if and only if `(S.parts i).Nonempty ∨ (S.parts j).Nonempty`. -/
theorem kMarginalGain_add_kDistToIndep_coupledFlipMatrix_pos_iff {d : ℕ} {p : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (i j : Fin k) {e : Fin d} {S : KSubpartition k (Fin d)}
    (he : e ∉ S.supp) :
    0 < kMarginalGain (kDistToIndep (uniformBoolCubeDist d) (coupledFlipMatrix d p)) i e S +
          kMarginalGain (kDistToIndep (uniformBoolCubeDist d) (coupledFlipMatrix d p)) j e S ↔
      (S.parts i).Nonempty ∨ (S.parts j).Nonempty := by
  have hπ := isFullSupportProbDist_uniformBoolCubeDist d
  have hP := isStochasticMatrix_coupledFlipMatrix d (Set.Ioo_subset_Icc_self hp)
  rw [kMarginalGain_add_kDistToIndep_pos_iff hπ hP i j he]
  have hpart : ∀ l : Fin k,
      0 < disjointPairFact (uniformBoolCubeDist d) (coupledFlipMatrix d p) (S.parts l) {e} ↔
        (S.parts l).Nonempty := fun l ↦ by
    refine ⟨fun hpos ↦ ?_, fun hne ↦
      disjointPairFact_coupledFlipMatrix_singleton_pos hne (fun h ↦ he (S.subset_supp l h)) hp⟩
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, disjointPairFact_empty_left hπ hP {e}] at hpos
    exact lt_irrefl 0 hpos
  rw [hpart i, hpart j]

/-- Orthant supermodularity of `kDistToIndep π P` under a product-form full-support distribution
$\pi$. -/
theorem isOrthantSupermodular_kDistToIndep_of_isProductProbDist {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) (hprod : IsProductProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P) :
    IsOrthantSupermodular (kDistToIndep π P : KSubpartition k I → ℝ) := by
  have h := isOrthantSupermodular_sum (k := k) (F := fun _ ↦ subsetDistToIndep π P)
    (fun _ ↦ isSubmodular_neg_subsetDistToIndep_of_isProductProbDist hπ hprod hP)
  convert h using 1
  ext S
  exact kDistToIndep_eq_sum hπ hP S

/-- Orthant submodularity of `S ↦ -kDistToIndep π P S` under a product-form full-support
distribution $\pi$. -/
theorem isOrthantSubmodular_neg_kDistToIndep_of_isProductProbDist {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) (hprod : IsProductProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P) :
    IsOrthantSubmodular (fun S : KSubpartition k I ↦ -kDistToIndep π P S) := by
  have h := isOrthantSubmodular_sum (k := k) (F := fun _ A ↦ -subsetDistToIndep π P A)
    (fun _ ↦ isSubmodular_neg_subsetDistToIndep_of_isProductProbDist hπ hprod hP)
  convert h using 1
  ext S
  rw [kDistToIndep_eq_sum hπ hP S, Finset.sum_neg_distrib]

/-- Failure of $k$-supermodularity of `kDistToIndep π P` for every non-factorizable chain
(`2 ≤ k`, `0 < distToIndep π P`, unconditional on `IsProductProbDist π` or stationarity). -/
theorem not_isKSupermodular_kDistToIndep_of_pos (hk : 2 ≤ k) {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) {P : Matrix (CoordSpace X) (CoordSpace X) ℝ}
    (hP : IsStochasticMatrix P) (hpos : 0 < distToIndep π P) :
    ¬ IsKSupermodular (kDistToIndep π P : KSubpartition k I → ℝ) := by
  intro hksup
  have hanti := (isKSupermodular_iff_isOrthantSupermodular_and_isPairwiseAntitone.mp hksup).2
  let i₀ : Fin k := ⟨0, by omega⟩
  let j₀ : Fin k := ⟨1, by omega⟩
  have hij : i₀ ≠ j₀ := by simp [i₀, j₀, Fin.ext_iff]
  have hstep_zero : ∀ (A : Finset I) {e : I}, e ∉ A →
      subsetDistToIndep π P (insert e A) = subsetDistToIndep π P A := by
    intro A e heA
    have hdisj : Disjoint A (⊥ : KSubpartition k I).supp := by simp
    let S : KSubpartition k I := (⊥ : KSubpartition k I).unionAt i₀ A hdisj
    have hSsupp : S.supp = A := by simp [S, KSubpartition.supp_unionAt]
    have heS : e ∉ S.supp := by rwa [hSsupp]
    have hSi : S.parts i₀ = A := by simp [S, KSubpartition.unionAt_parts_self]
    have hSj : S.parts j₀ = ∅ := by
      dsimp [S]; rw [KSubpartition.unionAt_parts_ne _ A hdisj hij.symm, KSubpartition.bot_parts]
    have hle := hanti S hij heS
    rw [kMarginalGain_add_kDistToIndep_of_notMem_supp hπ hP i₀ j₀ heS, hSi, hSj,
      disjointPairFact_empty_left hπ hP {e}, add_zero, ← subsetDistToIndep_insert_sub hπ hP heA]
      at hle
    have hge := subsetDistToIndep_mono hπ hP (Finset.subset_insert e A)
    linarith
  have hall_zero : ∀ B : Finset I, subsetDistToIndep π P B = 0 := by
    intro B
    induction B using Finset.induction_on with
    | empty => exact subsetDistToIndep_empty hπ hP
    | @insert e A heA ih => rw [hstep_zero A heA, ih]
  have huniv := hall_zero Finset.univ
  rw [subsetDistToIndep_univ hπ P] at huniv
  linarith

/-- For `2 ≤ k` and any full-support distribution $\pi$ and stochastic matrix $P$,
`kDistToIndep π P` is $k$-supermodular if and only if `distToIndep π P = 0`. -/
theorem isKSupermodular_kDistToIndep_iff_distToIndep_eq_zero (hk : 2 ≤ k)
    {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P) :
    IsKSupermodular (kDistToIndep π P : KSubpartition k I → ℝ) ↔ distToIndep π P = 0 := by
  refine ⟨fun hksup ↦ ?_, fun hzero ↦ ?_⟩
  · by_contra hne
    exact not_isKSupermodular_kDistToIndep_of_pos hk hπ hP
      (lt_of_le_of_ne (distToIndep_nonneg hπ hP) (Ne.symm hne)) hksup
  · have hall : ∀ A : Finset I, subsetDistToIndep π P A = 0 := fun A ↦ by
      have hle := subsetDistToIndep_mono hπ hP (Finset.subset_univ A)
      rw [subsetDistToIndep_univ hπ P, hzero] at hle
      exact le_antisymm hle (subsetDistToIndep_nonneg hπ hP A)
    have hconst : (kDistToIndep π P : KSubpartition k I → ℝ) = fun _ ↦ 0 := by
      ext S; rw [kDistToIndep_eq_sum hπ hP]; simp [hall]
    rw [hconst, isKSupermodular_def]
    simpa using isKSubmodular_const (k := k) (E := I) (0 : ℝ)

/-- KL-divergence form of the erase decrement of `-kDistToIndep π P` at `e ∈ V.parts i`. -/
theorem neg_kDistToIndep_eraseAt_sub_eq_disjointPairFact {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) {P : Matrix (CoordSpace X) (CoordSpace X) ℝ}
    (hP : IsStochasticMatrix P) {V : KSubpartition k I} {i : Fin k} {e : I}
    (he : e ∈ V.parts i) :
    (-kDistToIndep π P (V.eraseAt i e)) - (-kDistToIndep π P V) =
      disjointPairFact π P (V.parts i \ {e}) {e} := by
  have hsub : kDistToIndep π P V - kDistToIndep π P (V.eraseAt i e) =
      subsetDistToIndep π P (V.parts i) - subsetDistToIndep π P ((V.parts i).erase e) := by
    rw [kDistToIndep_eq_sum hπ hP V, kDistToIndep_eq_sum hπ hP (V.eraseAt i e),
      ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · rw [V.eraseAt_parts_self]
    · intro j _ hji; rw [V.eraseAt_parts_ne e hji, sub_self]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hins : insert e ((V.parts i).erase e) = V.parts i := Finset.insert_erase he
  have hnot : e ∉ (V.parts i).erase e := Finset.notMem_erase e (V.parts i)
  have hinc := subsetDistToIndep_insert_sub hπ hP hnot
  rw [hins, ← Finset.sdiff_singleton_eq_erase] at hinc
  rw [← Finset.sdiff_singleton_eq_erase] at hsub
  linarith

/-- Entropy-rate form of the erase decrement of `-kDistToIndep π P` at `e ∈ V.parts i`. -/
theorem neg_kDistToIndep_eraseAt_sub_eq_entropyRate {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) {P : Matrix (CoordSpace X) (CoordSpace X) ℝ}
    (hP : IsStochasticMatrix P) {V : KSubpartition k I} {i : Fin k} {e : I}
    (he : e ∈ V.parts i) :
    (-kDistToIndep π P (V.eraseAt i e)) - (-kDistToIndep π P V) =
      keepInEntropyRate π P (V.parts i \ {e}) + keepInEntropyRate π P {e} -
        keepInEntropyRate π P (V.parts i) := by
  rw [neg_kDistToIndep_eraseAt_sub_eq_disjointPairFact hπ hP he,
    disjointPairFact_eq_entropyRate hπ hP disjoint_sdiff_self_left,
    Finset.sdiff_union_of_subset (Finset.singleton_subset_iff.mpr he)]

/-- Explicit KL-divergence and entropy-rate formulas for `orthantMonotonize` of
`T ↦ -kDistToIndep π P T` on any `S ≤ V`. -/
theorem orthantMonotonize_neg_kDistToIndep_eq_of_le {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) {P : Matrix (CoordSpace X) (CoordSpace X) ℝ}
    (hP : IsStochasticMatrix P) (β : ℝ) {V S : KSubpartition k I} (hSV : S ≤ V) :
    orthantMonotonize (fun T ↦ -kDistToIndep π P T) V β S =
      -kDistToIndep π P S - β +
        ∑ i : Fin k, ∑ e ∈ S.parts i, disjointPairFact π P (V.parts i \ {e}) {e} ∧
    orthantMonotonize (fun T ↦ -kDistToIndep π P T) V β S =
      -kDistToIndep π P S - β +
        ∑ i : Fin k, ∑ e ∈ S.parts i,
          (keepInEntropyRate π P (V.parts i \ {e}) + keepInEntropyRate π P {e} -
            keepInEntropyRate π P (V.parts i)) := by
  refine ⟨?_, ?_⟩
  · rw [orthantMonotonize_def]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun e he ↦
      neg_kDistToIndep_eraseAt_sub_eq_disjointPairFact hπ hP (hSV i he)
  · rw [orthantMonotonize_def]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun e he ↦
      neg_kDistToIndep_eraseAt_sub_eq_entropyRate hπ hP (hSV i he)

/-- Trajectory congruence: running `genDistortedGreedySet` on clamped `orthantMonotonize`,
unclamped `orthantMonotonize`, or the explicit KL-penalized objective produces the identical
$k$-subpartition output `S_m`. -/
theorem genDistortedGreedySet_neg_kDistToIndep_congr {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) {P : Matrix (CoordSpace X) (CoordSpace X) ℝ}
    (hP : IsStochasticMatrix P) (V : KSubpartition k I) (m : ℕ) :
    let f : KSubpartition k I → ℝ := fun T ↦ -kDistToIndep π P T
    let w : Fin k → I → ℝ := fun i e ↦ disjointPairFact π P (V.parts i \ {e}) {e}
    genDistortedGreedySet (fun S ↦ orthantMonotonize f V 0 (S ⊓ V)) w V m =
      genDistortedGreedySet (orthantMonotonize f V 0) w V m ∧
    genDistortedGreedySet (orthantMonotonize f V 0) w V m =
      genDistortedGreedySet (fun S ↦ -kDistToIndep π P S + kModularCost w S) w V m := by
  intro f w
  refine ⟨genDistortedGreedySet_congr_of_le
    (fun _ hTV ↦ orthantMonotonize_inf_eq_of_le f 0 hTV) (fun _ _ _ ↦ rfl) m,
    genDistortedGreedySet_congr_of_le (fun T hTV ↦ ?_) (fun _ _ _ ↦ rfl) m⟩
  rw [(orthantMonotonize_neg_kDistToIndep_eq_of_le hπ hP 0 hTV).1, kModularCost_def]
  ring

/-- Generalized distorted greedy $(1 - e^{-1})$ lower bound for minimizing `kDistToIndep π P`
below `V` under a product-form full-support distribution $\pi$: `S_m ≤ V`, `S_m.supp.card ≤ m`,
and $(1 - e^{-1}) g(\mathbf{OPT}) - c(\mathbf{OPT}) \le -\mathbb{I}(\bigotimes_j P^{(S_{m,j})})$
for every `OPT ≤ V` with `OPT.supp.card ≤ m` (including `OPT.supp.card = m`). -/
theorem kDistToIndep_gen_distorted_greedy_bound {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) (hprod : IsProductProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    {V OPT : KSubpartition k I} (m : ℕ) (hOPTV : OPT ≤ V) (hcard : OPT.supp.card ≤ m) :
    let f : KSubpartition k I → ℝ := fun T ↦ -kDistToIndep π P T
    let g := orthantMonotonize f V 0
    let w : Fin k → I → ℝ := fun i e ↦ disjointPairFact π P (V.parts i \ {e}) {e}
    let S_m := genDistortedGreedySet g w V m
    S_m ≤ V ∧ S_m.supp.card ≤ m ∧
      (1 - Real.exp (-1)) * g OPT - kModularCost w OPT ≤ -kDistToIndep π P S_m := by
  intro f g w S_m
  have hf_ort := isOrthantSubmodular_neg_kDistToIndep_of_isProductProbDist hπ hprod hP (k := k)
  let gClamp : KSubpartition k I → ℝ := fun S ↦ orthantMonotonize f V 0 (S ⊓ V)
  have hg_sub : IsKSubmodular gClamp := isKSubmodular_orthantMonotonize_inf hf_ort V 0
  have hg_mono : Monotone gClamp := monotone_orthantMonotonize_inf hf_ort V 0
  have hg0 : 0 ≤ gClamp ⊥ := by
    simp [gClamp, f, kDistToIndep_bot hπ hP]
  have hw : ∀ j e, 0 ≤ w j e :=
    fun j e ↦ disjointPairFact_nonneg hπ hP disjoint_sdiff_self_left
  refine ⟨genDistortedGreedySet_le g w V m, card_supp_genDistortedGreedySet_le g w V m, ?_⟩
  have hbound := gen_distorted_greedy_bound hg_sub hg_mono hg0 hw m hOPTV hcard
  have hcongr := (genDistortedGreedySet_neg_kDistToIndep_congr hπ hP V m).1
  rw [hcongr] at hbound
  have hSm_le : S_m ≤ V := genDistortedGreedySet_le g w V m
  have hgOPT : gClamp OPT = g OPT := orthantMonotonize_inf_eq_of_le f 0 hOPTV
  have hrec : gClamp S_m - kModularCost w S_m = -kDistToIndep π P S_m := by
    rw [show gClamp S_m = g S_m from orthantMonotonize_inf_eq_of_le f 0 hSm_le]
    dsimp only [g, f]
    rw [(orthantMonotonize_neg_kDistToIndep_eq_of_le hπ hP 0 hSm_le).1, kModularCost_def]
    ring
  change (1 - Real.exp (-1)) * g OPT - kModularCost w OPT ≤ -kDistToIndep π P S_m
  rw [← hgOPT, ← hrec]
  exact hbound

/-- At $k = 1$ and $V = \mathrm{finOneOrderIso}^{-1}(\mathrm{univ})$, `orthantMonotonize` of
`-kDistToIndep π P` reduces directly to `korteVygenMonotonize` of `-subsetDistToIndep π P` on
`Finset.univ`. -/
theorem orthantMonotonize_neg_kDistToIndep_fin_one {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) {P : Matrix (CoordSpace X) (CoordSpace X) ℝ}
    (hP : IsStochasticMatrix P) (β : ℝ) (A : Finset I) :
    orthantMonotonize (fun T : KSubpartition 1 I ↦ -kDistToIndep π P T)
        (KSubpartition.finOneOrderIso.symm Finset.univ) β
        (KSubpartition.finOneOrderIso.symm A) =
      korteVygenMonotonize (fun B ↦ -subsetDistToIndep π P B) β Finset.univ A := by
  have hle : KSubpartition.finOneOrderIso.symm A ≤
      KSubpartition.finOneOrderIso.symm (Finset.univ : Finset I) :=
    KSubpartition.finOneOrderIso.symm.monotone (Finset.subset_univ A)
  rw [(orthantMonotonize_neg_kDistToIndep_eq_of_le hπ hP β hle).1, kDistToIndep_fin_one,
    korteVygenMonotonize_neg_subsetDistToIndep_eq_distToFact hπ hP β A, Fin.sum_univ_one,
    KSubpartition.finOneOrderIso_symm_parts, KSubpartition.finOneOrderIso_symm_parts]
  congr 1
  exact Finset.sum_congr rfl fun e _ ↦ disjointPairFact_sdiff_singleton_univ hπ hP e

/-- At $k = 1$ and $V = \mathrm{finOneOrderIso}^{-1}(\mathrm{univ})$, the coordinate-modular cost
of `-kDistToIndep` reduces directly to `modularCost (fun e ↦ distToFact π P {e})`. -/
theorem kModularCost_neg_kDistToIndep_fin_one {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) {P : Matrix (CoordSpace X) (CoordSpace X) ℝ}
    (hP : IsStochasticMatrix P) (A : Finset I) :
    kModularCost
        (fun (i : Fin 1) (e : I) ↦
          disjointPairFact π P
            ((KSubpartition.finOneOrderIso.symm (Finset.univ : Finset I)).parts i \ {e}) {e})
        (KSubpartition.finOneOrderIso.symm A) =
      modularCost (fun e ↦ distToFact π P {e}) A := by
  rw [kModularCost_fin_one, OrderIso.apply_symm_apply, modularCost_def, modularCost_def]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [KSubpartition.finOneOrderIso_symm_parts]
  exact disjointPairFact_sdiff_singleton_univ hπ hP e

end TensorizedDistToIndep

/-! ### 4. Complement $k$-Subpartition Distance to Independence -/

noncomputable section ComplInKDistToIndep

variable {k : ℕ} {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

/-- Unconditional antitonicity of `S ↦ kDistToIndep π P (V.complIn S)` for every full-support
distribution $\pi$ and stochastic matrix $P$. -/
theorem antitone_kDistToIndep_complIn {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    (V : KSubpartition k I) :
    Antitone (fun S : KSubpartition k I ↦ kDistToIndep π P (V.complIn S)) :=
  fun _ _ hST ↦ kDistToIndep_mono hπ hP (V.complIn_anti hST)

/-- Under a product-form full-support distribution $\pi$, `S ↦ kDistToIndep π P (V.complIn S)` is
$k$-supermodular on `KSubpartition k I`. -/
theorem isKSupermodular_kDistToIndep_complIn_of_isProductProbDist {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) (hprod : IsProductProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    (V : KSubpartition k I) :
    IsKSupermodular (fun S : KSubpartition k I ↦ kDistToIndep π P (V.complIn S)) := by
  have hanti : ∀ j : Fin k, Antitone (fun A : Finset I ↦ subsetDistToIndep π P (V.parts j \ A)) :=
    fun j _ _ hAB ↦ subsetDistToIndep_mono hπ hP (Finset.sdiff_subset_sdiff Subset.rfl hAB)
  have hsup : ∀ j : Fin k,
      TauCeti.IsSubmodular (fun A : Finset I ↦ -subsetDistToIndep π P (V.parts j \ A)) :=
    fun j ↦ isSubmodular_compl_finset
      (isSubmodular_neg_subsetDistToIndep_of_isProductProbDist hπ hprod hP) (V.parts j)
  have hsum := isKSupermodular_sum_of_antitone hanti hsup
  convert hsum using 1
  ext S
  exact kDistToIndep_complIn_eq_sum hπ hP V S

/-- Whenever every complement block `V.parts j \ S.parts j` has cardinality at most `1`,
`kDistToIndep π P (V.complIn S) = 0`. -/
theorem kDistToIndep_complIn_eq_zero_of_card_sdiff_le_one {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) {P : Matrix (CoordSpace X) (CoordSpace X) ℝ}
    (hP : IsStochasticMatrix P) {V S : KSubpartition k I}
    (hcard : ∀ j : Fin k, (V.parts j \ S.parts j).card ≤ 1) :
    kDistToIndep π P (V.complIn S) = 0 :=
  kDistToIndep_eq_zero_of_parts_card_le_one hπ hP fun j ↦ by
    rw [KSubpartition.complIn_parts]; exact hcard j

omit [Fintype I] in
/-- Pigeonhole non-triviality for complement $k$-subpartitions: if `S ≤ V` and
`S.supp.card + k + 1 ≤ V.supp.card`, then at least one complement block `V.parts j \ S.parts j`
has cardinality at least `2`. -/
theorem exists_two_le_card_sdiff_of_le {V S : KSubpartition k I} (hSV : S ≤ V)
    (hcard : S.supp.card + k + 1 ≤ V.supp.card) :
    ∃ j : Fin k, 2 ≤ (V.parts j \ S.parts j).card := by
  have hcompl : k + 1 ≤ (V.complIn S).supp.card := by
    have hadd : (V.complIn S).supp.card + S.supp.card = V.supp.card := by
      rw [KSubpartition.card_supp, KSubpartition.card_supp, KSubpartition.card_supp,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [KSubpartition.complIn_parts, Finset.card_sdiff_add_card_eq_card (hSV j)]
    omega
  obtain ⟨j, hj⟩ := exists_two_le_card_parts_of_lt_card_supp hcompl
  exact ⟨j, by simpa [KSubpartition.complIn_parts] using hj⟩

/-- Triviality threshold for complement $k$-subpartitions: whenever
`∑ j : Fin k, ((V.parts j).card - 1) ≤ m` (in particular whenever every part of `V` is nonempty
and `V.supp.card ≤ m + k`), there exists `S ≤ V` with `S.supp.card ≤ m` leaving at most one
coordinate in every `V.parts j \ S.parts j`, so `kDistToIndep π P (V.complIn S) = 0`. -/
theorem exists_le_complIn_parts_card_le_one {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    {V : KSubpartition k I} {m : ℕ}
    (hm : ∑ j : Fin k, ((V.parts j).card - 1) ≤ m) :
    ∃ S ≤ V, S.supp.card ≤ m ∧
      (∀ j : Fin k, (V.parts j \ S.parts j).card ≤ 1) ∧
      kDistToIndep π P (V.complIn S) = 0 := by
  choose R hRsub hRcard using fun j : Fin k ↦
    Finset.exists_subset_card_eq (s := V.parts j) (Nat.min_le_right 1 (V.parts j).card)
  let S : KSubpartition k I :=
    { parts := fun j ↦ V.parts j \ R j
      pairwise_disjoint := fun i j hij ↦
        (V.disjoint_parts_of_ne hij).mono Finset.sdiff_subset Finset.sdiff_subset }
  have hSV : S ≤ V := fun j ↦ Finset.sdiff_subset
  have hsdiff : ∀ j : Fin k, V.parts j \ S.parts j = R j := fun j ↦
    Finset.sdiff_sdiff_eq_self (hRsub j)
  have hle1 : ∀ j : Fin k, (V.parts j \ S.parts j).card ≤ 1 := fun j ↦ by
    rw [hsdiff j, hRcard j]; exact Nat.min_le_left 1 _
  have hScard : S.supp.card ≤ m := by
    rw [S.card_supp]
    have hterm : ∀ j : Fin k, (S.parts j).card = (V.parts j).card - 1 := fun j ↦ by
      dsimp [S]
      rw [Finset.card_sdiff_of_subset (hRsub j), hRcard j]
      omega
    simp_rw [hterm]
    exact hm
  exact ⟨S, hSV, hScard, hle1, kDistToIndep_complIn_eq_zero_of_card_sdiff_le_one hπ hP hle1⟩

/-- Sharp baseline-shifted $(1 - e^{-1})$ guarantee for complement $k$-subpartition distance to
independence via zero-cost `genDistortedGreedySet` under `IsProductProbDist π`: for
`g(S) = -kDistToIndep π P (V.complIn S)` (with `g(⊥) = -kDistToIndep π P V ≤ 0`), `S_m ≤ V`,
`S_m.supp.card ≤ m`, and
$(1 - e^{-1})(\mathbb{I}(\bigotimes_j P^{(V_j)}) -
\mathbb{I}(\bigotimes_j P^{(V_j \setminus \mathrm{OPT}_j)})) \le
\mathbb{I}(\bigotimes_j P^{(V_j)}) - \mathbb{I}(\bigotimes_j P^{(V_j \setminus S_{m,j})})$ for
every `OPT ≤ V` with `OPT.supp.card ≤ m`. -/
theorem kDistToIndep_complIn_gen_distorted_greedy_bound {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) (hprod : IsProductProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    {V OPT : KSubpartition k I} (m : ℕ) (hOPTV : OPT ≤ V) (hcard : OPT.supp.card ≤ m) :
    let g : KSubpartition k I → ℝ := fun S ↦ -kDistToIndep π P (V.complIn S)
    let S_m := genDistortedGreedySet g 0 V m
    S_m ≤ V ∧ S_m.supp.card ≤ m ∧
      (1 - Real.exp (-1)) *
          (kDistToIndep π P V - kDistToIndep π P (V.complIn OPT)) ≤
        kDistToIndep π P V - kDistToIndep π P (V.complIn S_m) := by
  intro g S_m
  have hg_sub : IsKSubmodular g :=
    (isKSupermodular_def _).mp (isKSupermodular_kDistToIndep_complIn_of_isProductProbDist
      hπ hprod hP V)
  have hg_mono : Monotone g :=
    fun _ _ hAB ↦ neg_le_neg (antitone_kDistToIndep_complIn hπ hP V hAB)
  refine ⟨genDistortedGreedySet_le g 0 V m, card_supp_genDistortedGreedySet_le g 0 V m, ?_⟩
  have hsh := gen_distorted_greedy_bound_zero_cost_shifted hg_sub hg_mono m hOPTV hcard
  have hbot : g ⊥ = -kDistToIndep π P V := by simp [g, KSubpartition.complIn_bot]
  have h1 : g OPT - g ⊥ = kDistToIndep π P V - kDistToIndep π P (V.complIn OPT) := by
    rw [hbot]; dsimp [g]; ring
  have h2 : g S_m - g ⊥ = kDistToIndep π P V - kDistToIndep π P (V.complIn S_m) := by
    rw [hbot]; dsimp [g]; ring
  rwa [h1, h2] at hsh

/-- Genuine-carrier counterexample to the unshifted $(1 - e^{-1})$ inequality for
`g(S) = -kDistToIndep π P (V.complIn S)` on `coupledFlipMatrix 5 (1 / 2)` at `k = 2`, `m = 1`
(`5 ≥ k + 1` and `m ≤ 5 - k - 1`): for a partition `V` of `Fin 5` into blocks of sizes `3` and
`2`, every feasible `S ≤ V` with `S.supp.card ≤ 1` satisfies `2 ≤ (V.parts 0 \ S.parts 0).card`,
so `g(OPT) < 0` and `(1 - e^{-1}) g(OPT) > g(OPT) ≥ g(S_1)`. -/
theorem kDistToIndep_complIn_unshifted_counterexample :
    let π := uniformBoolCubeDist 5
    let P := coupledFlipMatrix 5 (1 / 2)
    let V : KSubpartition 2 (Fin 5) :=
      { parts := ![{0, 1, 2}, {3, 4}]
        pairwise_disjoint := fun i j hij ↦ by
          fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide }
    let g : KSubpartition 2 (Fin 5) → ℝ := fun S ↦ -kDistToIndep π P (V.complIn S)
    let feas := V.belowFinset.filter (fun S ↦ S.supp.card ≤ 1)
    let S_1 := genDistortedGreedySet g 0 V 1
    IsFullSupportProbDist π ∧ IsProductProbDist π ∧
      IsStochasticMatrix P ∧ IsStationaryMeasure P π ∧
      ∃ OPT ∈ feas, (∀ T ∈ feas, g T ≤ g OPT) ∧
        ¬ ((1 - Real.exp (-1)) * g OPT ≤ g S_1) := by
  intro π P V g feas S_1
  have hpIoo : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := by norm_num
  have hpIcc : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  have hπ := isFullSupportProbDist_uniformBoolCubeDist 5
  have hP := isStochasticMatrix_coupledFlipMatrix 5 hpIcc
  refine ⟨hπ, isProductProbDist_uniformBoolCubeDist 5, hP,
    isStationaryMeasure_coupledFlipMatrix 5 (1 / 2), ?_⟩
  have hne : feas.Nonempty :=
    ⟨⊥, Finset.mem_filter.mpr ⟨KSubpartition.mem_belowFinset_iff.mpr bot_le, by simp⟩⟩
  obtain ⟨OPT, hOPT, hmax⟩ := Finset.exists_max_image feas g hne
  rcases Finset.mem_filter.mp hOPT with ⟨hOPTbelow, hOPTcard⟩
  have hOPTV : OPT ≤ V := KSubpartition.mem_belowFinset_iff.mp hOPTbelow
  have hVcard : V.supp.card = 5 := by
    rw [V.card_supp, Fin.sum_univ_two]; decide
  have htwo := exists_two_le_card_sdiff_of_le hOPTV (by omega)
  obtain ⟨j, hj⟩ := htwo
  have hpos_j : 0 < subsetDistToIndep π P (V.parts j \ OPT.parts j) :=
    subsetDistToIndep_coupledFlipMatrix_pos hj hpIoo
  have hpos : 0 < kDistToIndep π P (V.complIn OPT) := by
    rw [kDistToIndep_complIn_eq_sum hπ hP V OPT]
    exact lt_of_lt_of_le hpos_j (Finset.single_le_sum
      (fun l _ ↦ subsetDistToIndep_nonneg hπ hP (V.parts l \ OPT.parts l)) (Finset.mem_univ j))
  have hgOPT_neg : g OPT < 0 := by dsimp [g]; linarith
  have hS1_mem : S_1 ∈ feas := Finset.mem_filter.mpr
    ⟨KSubpartition.mem_belowFinset_iff.mpr (genDistortedGreedySet_le g 0 V 1),
      card_supp_genDistortedGreedySet_le g 0 V 1⟩
  have hexp : 0 < Real.exp (-1) := Real.exp_pos (-1)
  refine ⟨OPT, hOPT, hmax, fun hle ↦ ?_⟩
  nlinarith [hmax S_1 hS1_mem]

/-- Intended-domain joint non-vacuity check on `coupledFlipMatrix d p` (`4 ≤ d`,
`p ∈ Set.Ioo 0 1`): `uniformBoolCubeDist d` and `coupledFlipMatrix d p` jointly satisfy full
support, product structure, stochasticity, stationarity, strict non-independence
(`0 < distToIndep`), failure of $2$-supermodularity of `kDistToIndep`, and strict positivity on
`2`-subpartitions with a block of size `2` (`0 < kDistToIndep`). -/
theorem coupledFlipMatrix_independence_nonvacuity {d : ℕ} (hd : 4 ≤ d) {p : ℝ}
    (hp : p ∈ Set.Ioo 0 1) :
    let π := uniformBoolCubeDist d
    let P := coupledFlipMatrix d p
    IsFullSupportProbDist π ∧ IsProductProbDist π ∧
      IsStochasticMatrix P ∧ IsStationaryMeasure P π ∧
      0 < distToIndep π P ∧
      ¬ IsKSupermodular (kDistToIndep π P : KSubpartition 2 (Fin d) → ℝ) ∧
      ∃ V : KSubpartition 2 (Fin d), 0 < kDistToIndep π P V := by
  intro π P
  have hπ := isFullSupportProbDist_uniformBoolCubeDist d
  have hP := isStochasticMatrix_coupledFlipMatrix d (Set.Ioo_subset_Icc_self hp)
  have hpos := distToIndep_coupledFlipMatrix_pos (by omega : 2 ≤ d) hp
  refine ⟨hπ, isProductProbDist_uniformBoolCubeDist d, hP,
    isStationaryMeasure_coupledFlipMatrix d p, hpos,
    not_isKSupermodular_kDistToIndep_of_pos (by norm_num) hπ hP hpos, ?_⟩
  let A : Finset (Fin d) := {⟨0, by omega⟩, ⟨1, by omega⟩}
  have hAcard : A.card = 2 := by
    rw [Finset.card_pair]; simp [Fin.ext_iff]
  have hdisj : Disjoint A (⊥ : KSubpartition 2 (Fin d)).supp := by simp
  let V := (⊥ : KSubpartition 2 (Fin d)).unionAt 0 A hdisj
  refine ⟨V, ?_⟩
  rw [kDistToIndep_eq_sum hπ hP V, Fin.sum_univ_two]
  have hV0 : V.parts 0 = A := by simp [V, KSubpartition.unionAt_parts_self]
  have hV1 : V.parts 1 = ∅ := by
    dsimp [V]
    rw [KSubpartition.unionAt_parts_ne _ A hdisj (by decide : (1 : Fin 2) ≠ 0),
      KSubpartition.bot_parts]
  rw [hV0, hV1, subsetDistToIndep_empty hπ hP, add_zero]
  exact subsetDistToIndep_coupledFlipMatrix_pos (by omega) hp

end ComplInKDistToIndep

end Papers.arxiv_2503_23340
