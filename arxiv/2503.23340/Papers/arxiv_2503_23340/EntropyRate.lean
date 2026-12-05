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

public import PaperLib.Optimization.Combinatorial.LocalSearch
public import Papers.arxiv_2503_23340.GeneralizedDistortedGreedy
public import Papers.arxiv_2503_23340.Models
public import Papers.arxiv_2503_23340.PartitionTensor

/-!
# Submodular and $k$-Submodular Maximization of Projected Markov Entropy Rates

This module formalizes subset and $k$-subpartition maximization of keep-$S$-in Markov entropy
rates $H_{\pi^{(S)}}(P_\pi^{(S)})$ and tensorized entropy rates
$H(\bigotimes_{j=1}^k P_\pi^{(S_j)})$ via unconstrained local search, product-form edge-entropy
decomposition, and Korte–Vygen / shifted / positive-part distorted greedy algorithms under
standard Lean axioms:

1. **Unconstrained local search and product-form subset maximization**: the
   $(\frac{1}{3} - \frac{\varepsilon}{d})$ unconstrained local search guarantee for
   `keepInEntropyRate`, the product-form difference decomposition into monotone submodular edge
   entropy `keepInEdgeEntropy` minus modular coordinate Shannon entropies, and the $(1 - e^{-1})$
   distorted greedy lower bound.
2. **Monotonized subset entropy rate maximization**: the single-coordinate boundary decrement
   identity $H(P^{(-e)}) - H(P) = D(P \Vert P^{(e)} \otimes P^{(-e)}) - H(P^{(e)})$ and its
   $-\log |\mathcal{X}^{(e)}|$ lower bound, Korte–Vygen affine monotonization properties, and
   per-element $\beta$-shifted and positive-part distorted greedy $(1 - e^{-1})$ guarantees.
3. **Tensorized $k$-subpartition entropy rate maximization**: the monotone $k$-submodular
   separable edge-entropy sum `kKeepInEdgeEntropySum`, the product-form generalized distorted
   greedy $(1 - e^{-1})$ bound and its $k = 1$ reduction, orthant submodularity of
   `kKeepInEntropyRate` under product-form $\pi$, block-erasure decrement identities, and
   $\beta$-shifted / positive-part orthant-monotonized $(1 - e^{-1})$ guarantees.
4. **Intended-domain non-vacuity and non-monotonicity witnesses**: joint hypothesis satisfaction
   with strictly positive entropy rate on `coupledFlipMatrix d p`, plus an everywhere-positive
   stationary noisy coordinate-swap Markov chain on $\{0, 1\}^2$ demonstrating that
   `keepInEntropyRate` can fail to be monotone even when $\pi$ has product form.

## Main declarations

- `keepInEntropyRate_localSearchRun_bound`, `keepInEntropyRate_localSearchRun_bound_sup'`:
  unconstrained $(\frac{1}{3} - \frac{\varepsilon}{d})$ local search guarantees for
  `keepInEntropyRate`.
- `keepInEntropyRate_eq_keepInEdgeEntropy_sub_modularCost`,
  `keepInEntropyRate_productForm_distortedGreedy_bound`,
  `keepInEntropyRate_productForm_distortedGreedy_bound_sup'`: product-form edge-entropy
  decomposition and $(1 - e^{-1})$ distorted greedy lower bounds.
- `keepInEntropyRate_erase_univ_sub`, `neg_log_card_le_keepInEntropyRate_erase_univ_sub`,
  `korteVygenMonotonize_keepInEntropyRate_eq`,
  `keepInEntropyRate_shiftedMonotonize_distortedGreedy_bound`,
  `keepInEntropyRate_shiftedMonotonize_distortedGreedy_bound_sup'`,
  `keepInEntropyRate_posPartMonotonize_distortedGreedy_bound`: boundary decrement identities and
  monotonized subset distorted greedy bounds.
- `kKeepInEdgeEntropySum`, `monotone_kKeepInEdgeEntropySum`,
  `isKSubmodular_kKeepInEdgeEntropySum`, `sum_marginalDist_entropy_eq_kModularCost`,
  `kKeepInEntropyRate_productForm_genDistortedGreedy_bound`,
  `kKeepInEntropyRate_productForm_genDistortedGreedy_bound_sup'`,
  `kKeepInEntropyRate_productForm_fin_one_set_eq_of_unique`: $k$-subpartition product-form
  edge-entropy maximization and $k = 1$ reduction.
- `isOrthantSubmodular_kKeepInEntropyRate_of_isProductProbDist`,
  `kKeepInEntropyRate_eraseAt_sub`, `neg_log_card_le_kKeepInEntropyRate_eraseAt_sub`,
  `kKeepInEntropyRate_shiftedOrthantMonotonize_genDistortedGreedy_bound`,
  `kKeepInEntropyRate_shiftedOrthantMonotonize_genDistortedGreedy_bound_sup'`,
  `kKeepInEntropyRate_posPartOrthantMonotonize_genDistortedGreedy_bound`: orthant submodularity,
  block decrement bounds, and orthant-monotonized generalized distorted greedy guarantees.
- `keepInEntropyRate_coupledFlipMatrix_joint_nonvacuity`,
  `exists_isProductProbDist_not_monotone_keepInEntropyRate`: intended-domain positivity and
  non-monotonicity witnesses.

## Source correspondence

Source file: `submodular_untracked.tex` (`arXiv:2503.23340`):

- `\label{sec:entropy_rate}`, `\label{eq:maxentropyrate}`:
  `keepInEntropyRate_localSearchRun_bound`, `keepInEntropyRate_localSearchRun_bound_sup'`.
- `\label{eq:map_productform_entropyrate}`, `\label{cor:productform_entropyrate}`:
  `keepInEntropyRate_eq_keepInEdgeEntropy_sub_modularCost`,
  `keepInEntropyRate_productForm_distortedGreedy_bound`,
  `keepInEntropyRate_productForm_distortedGreedy_bound_sup'`.
- `\label{eq:gentropyrate}`, `\label{cor:entropyrate}`:
  `keepInEntropyRate_erase_univ_sub`, `neg_log_card_le_keepInEntropyRate_erase_univ_sub`,
  `korteVygenMonotonize_keepInEntropyRate_eq`,
  `keepInEntropyRate_shiftedMonotonize_distortedGreedy_bound`,
  `keepInEntropyRate_shiftedMonotonize_distortedGreedy_bound_sup'`,
  `keepInEntropyRate_posPartMonotonize_distortedGreedy_bound`.
- `\label{map:gen_entropy_rate}`, `\label{cor:productform_gen_entropyrate}`:
  `kKeepInEdgeEntropySum`, `monotone_kKeepInEdgeEntropySum`,
  `isKSubmodular_kKeepInEdgeEntropySum`, `sum_marginalDist_entropy_eq_kModularCost`,
  `kKeepInEntropyRate_productForm_genDistortedGreedy_bound`,
  `kKeepInEntropyRate_productForm_genDistortedGreedy_bound_sup'`,
  `kKeepInEntropyRate_productForm_fin_one_set_eq_of_unique`.
- `\label{eq:g_k_submod_entropyrate}`,
  `\label{cor:gen_entropyrate}`:
  `isOrthantSubmodular_kKeepInEntropyRate_of_isProductProbDist`,
  `kKeepInEntropyRate_eraseAt_sub`, `neg_log_card_le_kKeepInEntropyRate_eraseAt_sub`,
  `kKeepInEntropyRate_shiftedOrthantMonotonize_genDistortedGreedy_bound`,
  `kKeepInEntropyRate_shiftedOrthantMonotonize_genDistortedGreedy_bound_sup'`,
  `kKeepInEntropyRate_posPartOrthantMonotonize_genDistortedGreedy_bound`.

## Formalization Notes

- **Product-form stationary distribution hypothesis in `\label{cor:entropyrate}`, the orthant
  submodularity lemma of `\label{sec:entropy_rate}`, and `\label{cor:gen_entropyrate}`**:
  Submodularity of $S \mapsto H(P^{(S)})$ and orthant submodularity of
  $\mathbf{S} \mapsto \sum_{j=1}^k H(P^{(S_j)})$ inherit the `IsProductProbDist π` requirement
  from `\label{thm:submod_mc}` (whereas `monotone_kKeepInEdgeEntropySum`,
  `isKSubmodular_kKeepInEdgeEntropySum`, and the boundary decrement identities hold
  unconditionally for arbitrary full-support $\pi$).
- **Homogeneous per-element $-\beta$ modular cost in `\label{eq:gentropyrate}`, and
  `\label{cor:gen_entropyrate}`**:
  The distorted greedy and generalized distorted greedy algorithms require a homogeneous modular
  cost $c(\emptyset) = 0$ with
  nonnegative per-element weights $w(e) \ge 0$, whereas placing $-\beta$ once outside the sum
  gives $c(\emptyset) = -\beta > 0$ and leaves individual marginal costs negative. Placing
  $-\beta$ inside each element weight via `Optimization.shiftedMonotonize` and
  `shiftedOrthantMonotonize` preserves $g - c = f$, satisfies $c(\emptyset) = 0$ and $w \ge 0$
  under the paper's exact thresholds $\beta \le -\sum_i \log |\mathcal{X}^{(i)}|$ and
  $\beta \le -\sum_{j=1}^k \sum_{e \in V_j} \log |\mathcal{X}^{(e)}|$, and yields the stated
  $(1 - e^{-1}) g(\mathrm{OPT}) - c(\mathrm{OPT})$ lower bounds alongside parameter-free
  positive-part corollaries.
-/

public section

namespace Papers.arxiv_2503_23340

open Finset Matrix ProbabilityTheory InformationTheory Optimization
open scoped BigOperators

/-! ### 1. Unconstrained Local Search and Product-Form Subset Entropy Rate Maximization -/

noncomputable section SubsetEntropyRate

variable {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

/-- Unconstrained $(\frac{1}{3} - \frac{\varepsilon}{|I|})$ local search approximation guarantee
for `keepInEntropyRate π P` on a nonempty coordinate set `I` under product-form `π`. -/
theorem keepInEntropyRate_localSearchRun_bound [Nonempty I] {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) (hprod : IsProductProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    {ε : ℝ} (hε : 0 < ε) (OPT : Finset I) :
    let S_ls := localSearchRun (keepInEntropyRate π P) Finset.univ Finset.univ_nonempty ε
    (1 / 3 - ε / (Fintype.card I : ℝ)) * keepInEntropyRate π P OPT ≤
      max (keepInEntropyRate π P S_ls) (keepInEntropyRate π P (Finset.univ \ S_ls)) := by
  intro S_ls
  have hbound := localSearchRun_approx_bound (f := keepInEntropyRate π P)
    (U := Finset.univ) Finset.univ_nonempty
    (isSubmodular_keepInEntropyRate_of_isProductProbDist hπ hprod hP)
    (fun A _ ↦ keepInEntropyRate_nonneg hπ hP A) hε (Finset.subset_univ OPT)
  simpa only [Finset.card_univ] using hbound

/-- Powerset-supremum $(\frac{1}{3} - \frac{\varepsilon}{|I|})$ local search guarantee for
`keepInEntropyRate π P`. -/
theorem keepInEntropyRate_localSearchRun_bound_sup' [Nonempty I] {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) (hprod : IsProductProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    {ε : ℝ} (hε : 0 < ε) :
    let S_ls := localSearchRun (keepInEntropyRate π P) Finset.univ Finset.univ_nonempty ε
    (1 / 3 - ε / (Fintype.card I : ℝ)) *
        (Finset.univ : Finset I).powerset.sup' (Finset.univ : Finset I).powerset_nonempty
          (keepInEntropyRate π P) ≤
      max (keepInEntropyRate π P S_ls) (keepInEntropyRate π P (Finset.univ \ S_ls)) := by
  intro S_ls
  have hbound := localSearchRun_approx_bound_sup' (f := keepInEntropyRate π P)
    (U := Finset.univ) Finset.univ_nonempty
    (isSubmodular_keepInEntropyRate_of_isProductProbDist hπ hprod hP)
    (fun A _ ↦ keepInEntropyRate_nonneg hπ hP A) hε
  simpa only [Finset.card_univ] using hbound

/-- Under a product-form full-support distribution `π`, `keepInEntropyRate π P S` decomposes as
the monotone submodular edge entropy `keepInEdgeEntropy π P S` minus the modular cost of
singleton marginal Shannon entropies. -/
theorem keepInEntropyRate_eq_keepInEdgeEntropy_sub_modularCost {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) (hprod : IsProductProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P) (S : Finset I) :
    keepInEntropyRate π P S =
      keepInEdgeEntropy π P S -
        modularCost (fun e ↦ finiteShannonEntropy (marginalDist π {e})) S := by
  rw [keepInEntropyRate_eq_keepInEdgeEntropy_sub hπ hP S,
    finiteShannonEntropy_marginalDist_of_isProductProbDist hprod S, modularCost_def]

/-- Nonnegativity of singleton marginal Shannon entropy $H(\pi^{(\{e\})}) \ge 0$. -/
theorem finiteShannonEntropy_marginalDist_singleton_nonneg {π : CoordSpace X → ℝ}
    (hπ : IsProbDist π) (e : I) :
    0 ≤ finiteShannonEntropy (marginalDist π {e}) :=
  finiteShannonEntropy_nonneg (isProbDist_marginalDist hπ {e})

/-- Product-form distorted greedy $(1 - e^{-1})$ lower bound for `keepInEntropyRate`: running
`distortedGreedySet` on `g = keepInEdgeEntropy π P` and modular weights
$w(e) = H(\pi^{(\{e\})})$ returns `S_m` of cardinality at most `m` satisfying
$H(P^{(S_m)}) \ge (1 - e^{-1}) H(\pi^{(\mathrm{OPT})} \boxtimes P^{(\mathrm{OPT})}) -
H(\pi^{(\mathrm{OPT})})$ for every `OPT` with `OPT.card ≤ m`. -/
theorem keepInEntropyRate_productForm_distortedGreedy_bound {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) (hprod : IsProductProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    (m : ℕ) {OPT : Finset I} (hcard : OPT.card ≤ m) :
    let w₀ : I → ℝ := fun e ↦ finiteShannonEntropy (marginalDist π {e})
    let S_m := distortedGreedySet (keepInEdgeEntropy π P) w₀ Finset.univ m
    S_m.card ≤ m ∧
      (1 - Real.exp (-1)) * keepInEdgeEntropy π P OPT -
          finiteShannonEntropy (marginalDist π OPT) ≤
        keepInEntropyRate π P S_m := by
  intro w₀ S_m
  refine ⟨card_distortedGreedySet_le _ _ _ _, ?_⟩
  have hbd := distorted_greedy_bound (isSubmodular_keepInEdgeEntropy hπ hP)
    (monotone_keepInEdgeEntropy hπ hP) (keepInEdgeEntropy_empty hπ hP).symm.le
    (w₀ := w₀) (fun e _ ↦ finiteShannonEntropy_marginalDist_singleton_nonneg hπ.isProbDist e)
    m (Finset.subset_univ OPT) hcard
  rw [← keepInEntropyRate_eq_keepInEdgeEntropy_sub_modularCost hπ hprod hP S_m,
    modularCost_def, ← finiteShannonEntropy_marginalDist_of_isProductProbDist hprod OPT] at hbd
  exact hbd

/-- Supremum form of `keepInEntropyRate_productForm_distortedGreedy_bound` over all subsets
`OPT` of cardinality at most `m`. -/
theorem keepInEntropyRate_productForm_distortedGreedy_bound_sup' {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) (hprod : IsProductProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P) (m : ℕ) :
    let w₀ : I → ℝ := fun e ↦ finiteShannonEntropy (marginalDist π {e})
    let S_m := distortedGreedySet (keepInEdgeEntropy π P) w₀ Finset.univ m
    let feas := (Finset.univ : Finset I).powerset.filter (fun S ↦ S.card ≤ m)
    have hne : feas.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨by simp, by simp⟩⟩
    S_m.card ≤ m ∧
      feas.sup' hne (fun OPT ↦ (1 - Real.exp (-1)) * keepInEdgeEntropy π P OPT -
          finiteShannonEntropy (marginalDist π OPT)) ≤
        keepInEntropyRate π P S_m := by
  intro w₀ S_m feas hne
  refine ⟨card_distortedGreedySet_le _ _ _ _, Finset.sup'_le hne _ fun OPT hOPT ↦ ?_⟩
  exact (keepInEntropyRate_productForm_distortedGreedy_bound hπ hprod hP m
    (Finset.mem_filter.mp hOPT).2).2

/-! ### 2. Monotonized Subset Entropy Rate and Shifted Distorted Greedy Maximization -/

/-- Exact single-coordinate boundary decrement identity
$H(P^{(-e)}) - H(P) = D(P \Vert P^{(e)} \otimes P^{(-e)}) - H(P^{(e)})$, holding unconditionally
for every full-support distribution `π` and row-stochastic matrix `P`. -/
theorem keepInEntropyRate_erase_univ_sub {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P) (e : I) :
    keepInEntropyRate π P (Finset.univ.erase e) - keepInEntropyRate π P Finset.univ =
      distToFact π P {e} - keepInEntropyRate π P {e} := by
  rw [Finset.erase_eq, keepInEntropyRate_univ hπ P, distToFact_eq_entropyRate hπ hP {e}]
  ring

/-- Single-coordinate boundary decrement lower bound
$-\log |\mathcal{X}^{(e)}| \le H(P^{(-e)}) - H(P)$. -/
theorem neg_log_card_le_keepInEntropyRate_erase_univ_sub {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) {P : Matrix (CoordSpace X) (CoordSpace X) ℝ}
    (hP : IsStochasticMatrix P) (e : I) :
    -Real.log (Fintype.card (X e)) ≤
      keepInEntropyRate π P (Finset.univ.erase e) - keepInEntropyRate π P Finset.univ := by
  rw [keepInEntropyRate_erase_univ_sub hπ hP e]
  linarith [distToFact_nonneg hπ hP {e}, keepInEntropyRate_singleton_le_log_card hπ hP e]

/-- Explicit KL-and-entropy formula for the Korte–Vygen affine monotonization of
`keepInEntropyRate π P` on `Finset.univ`. -/
theorem korteVygenMonotonize_keepInEntropyRate_eq {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) {P : Matrix (CoordSpace X) (CoordSpace X) ℝ}
    (hP : IsStochasticMatrix P) (β : ℝ) (S : Finset I) :
    korteVygenMonotonize (keepInEntropyRate π P) β Finset.univ S =
      keepInEntropyRate π P S - β +
        ∑ e ∈ S, (distToFact π P {e} - keepInEntropyRate π P {e}) := by
  rw [korteVygenMonotonize_def]
  congr 1
  exact Finset.sum_congr rfl fun e _ ↦ keepInEntropyRate_erase_univ_sub hπ hP e

/-- Under product-form `π`, `korteVygenMonotonize (keepInEntropyRate π P) β Finset.univ` is
globally monotone and submodular on `Finset I`. -/
theorem monotone_and_isSubmodular_korteVygenMonotonize_keepInEntropyRate {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) (hprod : IsProductProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P) (β : ℝ) :
    Monotone (korteVygenMonotonize (keepInEntropyRate π P) β Finset.univ) ∧
      TauCeti.IsSubmodular (korteVygenMonotonize (keepInEntropyRate π P) β Finset.univ) := by
  have hf := isSubmodular_keepInEntropyRate_of_isProductProbDist hπ hprod hP
  exact ⟨fun S T hST ↦ monotoneOn_korteVygenMonotonize hf β hST (Finset.subset_univ T),
    isSubmodular_korteVygenMonotonize hf β Finset.univ⟩

/-- Explicit KL-and-entropy formula for the per-element shifted monotonization weight of
`keepInEntropyRate π P`. -/
theorem shiftedMonotonizeWeight_keepInEntropyRate_eq {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) {P : Matrix (CoordSpace X) (CoordSpace X) ℝ}
    (hP : IsStochasticMatrix P) (β : ℝ) (e : I) :
    shiftedMonotonizeWeight (keepInEntropyRate π P) Finset.univ β e =
      -β + (distToFact π P {e} - keepInEntropyRate π P {e}) := by
  rw [shiftedMonotonizeWeight_def, keepInEntropyRate_erase_univ_sub hπ hP e]

omit [∀ i, DecidableEq (X i)] in
private lemma log_card_coord_nonneg {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    (i : I) : 0 ≤ Real.log (Fintype.card (X i)) := by
  obtain ⟨x₀⟩ := hπ.nonempty
  have : Nonempty (X i) := ⟨x₀ i⟩
  exact Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := X i))

/-- Whenever $\beta \le -\sum_{i \in I} \log |\mathcal{X}^{(i)}|$, we have $\beta \le 0$ and
every per-element shifted weight of `keepInEntropyRate π P` is nonnegative. -/
theorem shiftedMonotonizeWeight_keepInEntropyRate_nonneg {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) {P : Matrix (CoordSpace X) (CoordSpace X) ℝ}
    (hP : IsStochasticMatrix P) {β : ℝ}
    (hβ : β ≤ -∑ i : I, Real.log (Fintype.card (X i))) (e : I) :
    0 ≤ shiftedMonotonizeWeight (keepInEntropyRate π P) Finset.univ β e := by
  apply shiftedMonotonizeWeight_nonneg_of_le
  have hle_sum : Real.log (Fintype.card (X e)) ≤ ∑ i : I, Real.log (Fintype.card (X i)) :=
    Finset.single_le_sum (fun i _ ↦ log_card_coord_nonneg hπ i) (Finset.mem_univ e)
  linarith [neg_log_card_le_keepInEntropyRate_erase_univ_sub hπ hP e]

/-- Shifted-monotonized distorted greedy $(1 - e^{-1})$ guarantee for `keepInEntropyRate π P`
under $\beta \le -\sum_{i \in I} \log |\mathcal{X}^{(i)}|$ and product-form `π`. -/
theorem keepInEntropyRate_shiftedMonotonize_distortedGreedy_bound {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) (hprod : IsProductProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    {β : ℝ} (hβ : β ≤ -∑ i : I, Real.log (Fintype.card (X i)))
    (m : ℕ) {OPT : Finset I} (hcard : OPT.card ≤ m) :
    let g := shiftedMonotonize (keepInEntropyRate π P) Finset.univ β
    let w₀ := shiftedMonotonizeWeight (keepInEntropyRate π P) Finset.univ β
    let S_m := distortedGreedySet g w₀ Finset.univ m
    S_m.card ≤ m ∧
      (1 - Real.exp (-1)) * g OPT - modularCost w₀ OPT ≤ keepInEntropyRate π P S_m := by
  intro g w₀ S_m
  have hsum_nn : 0 ≤ ∑ i : I, Real.log (Fintype.card (X i)) :=
    Finset.sum_nonneg fun i _ ↦ log_card_coord_nonneg hπ i
  have hβ0 : β ≤ 0 := by linarith
  have hβ_elem : ∀ e ∈ (Finset.univ : Finset I),
      β ≤ keepInEntropyRate π P (Finset.univ.erase e) - keepInEntropyRate π P Finset.univ :=
    fun e _ ↦ by
      have hle_sum : Real.log (Fintype.card (X e)) ≤ ∑ i : I, Real.log (Fintype.card (X i)) :=
        Finset.single_le_sum (fun i _ ↦ log_card_coord_nonneg hπ i) (Finset.mem_univ e)
      linarith [neg_log_card_le_keepInEntropyRate_erase_univ_sub hπ hP e]
  have hres := shiftedMonotonize_distorted_greedy_bound
    (isSubmodular_keepInEntropyRate_of_isProductProbDist hπ hprod hP)
    (keepInEntropyRate_empty hπ hP).symm.le hβ0 hβ_elem m (Finset.subset_univ OPT) hcard
  exact ⟨hres.2.1, hres.2.2⟩

/-- Supremum form of `keepInEntropyRate_shiftedMonotonize_distortedGreedy_bound` over all subsets
`OPT` of cardinality at most `m`. -/
theorem keepInEntropyRate_shiftedMonotonize_distortedGreedy_bound_sup' {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) (hprod : IsProductProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    {β : ℝ} (hβ : β ≤ -∑ i : I, Real.log (Fintype.card (X i))) (m : ℕ) :
    let g := shiftedMonotonize (keepInEntropyRate π P) Finset.univ β
    let w₀ := shiftedMonotonizeWeight (keepInEntropyRate π P) Finset.univ β
    let S_m := distortedGreedySet g w₀ Finset.univ m
    let feas := (Finset.univ : Finset I).powerset.filter (fun S ↦ S.card ≤ m)
    have hne : feas.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨by simp, by simp⟩⟩
    S_m.card ≤ m ∧
      feas.sup' hne (fun OPT ↦ (1 - Real.exp (-1)) * g OPT - modularCost w₀ OPT) ≤
        keepInEntropyRate π P S_m := by
  intro g w₀ S_m feas hne
  refine ⟨card_distortedGreedySet_le _ _ _ _, Finset.sup'_le hne _ fun OPT hOPT ↦ ?_⟩
  exact (keepInEntropyRate_shiftedMonotonize_distortedGreedy_bound hπ hprod hP hβ m
    (Finset.mem_filter.mp hOPT).2).2

/-- Parameter-free positive-part monotonized distorted greedy $(1 - e^{-1})$ guarantee for
`keepInEntropyRate π P` under product-form `π`. -/
theorem keepInEntropyRate_posPartMonotonize_distortedGreedy_bound {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) (hprod : IsProductProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    (m : ℕ) {OPT : Finset I} (hcard : OPT.card ≤ m) :
    let g := posPartMonotonize (keepInEntropyRate π P) Finset.univ
    let w₀ := posPartMonotonizeWeight (keepInEntropyRate π P) Finset.univ
    let S_m := distortedGreedySet g w₀ Finset.univ m
    S_m.card ≤ m ∧
      (1 - Real.exp (-1)) * g OPT - modularCost w₀ OPT ≤ keepInEntropyRate π P S_m := by
  intro g w₀ S_m
  have hres := posPartMonotonize_distorted_greedy_bound
    (isSubmodular_keepInEntropyRate_of_isProductProbDist hπ hprod hP)
    (keepInEntropyRate_empty hπ hP).symm.le m (Finset.subset_univ OPT) hcard
  exact ⟨hres.2.1, hres.2.2⟩

end SubsetEntropyRate

/-! ### 3. Tensorized $k$-Subpartition Entropy Rate Maximization -/

noncomputable section KSubpartitionEntropyRate

variable {k : ℕ} {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

/-- Separable $k$-subpartition projected edge-entropy sum
$g(\mathbf{S}) = \sum_{j=1}^k H(\pi^{(S_j)} \boxtimes P_\pi^{(S_j)})$. -/
def kKeepInEdgeEntropySum (π : CoordSpace X → ℝ)
    (P : Matrix (CoordSpace X) (CoordSpace X) ℝ) (S : KSubpartition k I) : ℝ :=
  ∑ j : Fin k, keepInEdgeEntropy π P (S.parts j)

lemma kKeepInEdgeEntropySum_def (π : CoordSpace X → ℝ)
    (P : Matrix (CoordSpace X) (CoordSpace X) ℝ) :
    kKeepInEdgeEntropySum (k := k) π P =
      fun S ↦ ∑ j : Fin k, keepInEdgeEntropy π P (S.parts j) := by rfl

@[simp, grind =] lemma kKeepInEdgeEntropySum_apply (π : CoordSpace X → ℝ)
    (P : Matrix (CoordSpace X) (CoordSpace X) ℝ) (S : KSubpartition k I) :
    kKeepInEdgeEntropySum π P S = ∑ j : Fin k, keepInEdgeEntropy π P (S.parts j) := by rfl

/-- `kKeepInEdgeEntropySum` vanishes on the empty $k$-subpartition `⊥`. -/
@[grind =] theorem kKeepInEdgeEntropySum_bot {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) {P : Matrix (CoordSpace X) (CoordSpace X) ℝ}
    (hP : IsStochasticMatrix P) :
    kKeepInEdgeEntropySum π P (⊥ : KSubpartition k I) = 0 := by
  simp [keepInEdgeEntropy_empty hπ hP]

/-- Unconditional monotonicity of `kKeepInEdgeEntropySum π P` for arbitrary full-support `π` and
row-stochastic `P`. -/
theorem monotone_kKeepInEdgeEntropySum {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P) :
    Monotone (kKeepInEdgeEntropySum (k := k) π P) :=
  monotone_sum_of_monotone fun _ ↦ monotone_keepInEdgeEntropy hπ hP

/-- Unconditional $k$-submodularity of `kKeepInEdgeEntropySum π P` for arbitrary full-support `π`
and row-stochastic `P`. -/
theorem isKSubmodular_kKeepInEdgeEntropySum {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) {P : Matrix (CoordSpace X) (CoordSpace X) ℝ}
    (hP : IsStochasticMatrix P) :
    IsKSubmodular (kKeepInEdgeEntropySum (k := k) π P) :=
  isKSubmodular_sum_of_monotone (fun _ ↦ monotone_keepInEdgeEntropy hπ hP)
    (fun _ ↦ isSubmodular_keepInEdgeEntropy hπ hP)

/-- At $k = 1$, `kKeepInEdgeEntropySum` agrees with `keepInEdgeEntropy` along
`KSubpartition.finOneOrderIso`. -/
@[grind =] theorem kKeepInEdgeEntropySum_fin_one (π : CoordSpace X → ℝ)
    (P : Matrix (CoordSpace X) (CoordSpace X) ℝ) (S : KSubpartition 1 I) :
    kKeepInEdgeEntropySum π P S = keepInEdgeEntropy π P (KSubpartition.finOneOrderIso S) := by
  rw [kKeepInEdgeEntropySum_apply, Fin.sum_univ_one, KSubpartition.finOneOrderIso_apply]

/-- Under product-form `π`, the sum of block marginal Shannon entropies
$\sum_{j=1}^k H(\pi^{(S_j)})$ equals the coordinate-modular cost with singleton marginal entropy
weights. -/
theorem sum_marginalDist_entropy_eq_kModularCost {π : CoordSpace X → ℝ}
    (hprod : IsProductProbDist π) (S : KSubpartition k I) :
    (∑ j : Fin k, finiteShannonEntropy (marginalDist π (S.parts j))) =
      kModularCost (fun _ e ↦ finiteShannonEntropy (marginalDist π {e})) S := by
  rw [kModularCost_def]
  exact Finset.sum_congr rfl fun j _ ↦
    finiteShannonEntropy_marginalDist_of_isProductProbDist hprod (S.parts j)

/-- Difference decomposition of `kKeepInEntropyRate` under product-form `π` into
`kKeepInEdgeEntropySum` minus `kModularCost`. -/
theorem kKeepInEntropyRate_eq_kKeepInEdgeEntropySum_sub_kModularCost {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) (hprod : IsProductProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    (S : KSubpartition k I) :
    kKeepInEntropyRate π P S =
      kKeepInEdgeEntropySum π P S -
        kModularCost (fun _ e ↦ finiteShannonEntropy (marginalDist π {e})) S := by
  rw [kKeepInEntropyRate_eq_sub_of_isProductProbDist hπ hprod hP S,
    kKeepInEdgeEntropySum_apply, kModularCost_def]

/-- Generalized distorted greedy $(1 - e^{-1})$ guarantee for `kKeepInEntropyRate` under
product-form `π`: running `genDistortedGreedySet` on `g = kKeepInEdgeEntropySum π P` and
$w_j(e) = H(\pi^{(\{e\})})$ outputs `S_m ≤ V` with `S_m.supp.card ≤ m` and
$H(\bigotimes_{j=1}^k P^{(S_{m,j})}) \ge (1 - e^{-1}) g(\mathbf{OPT}) -
\sum_{j=1}^k H(\pi^{(\mathrm{OPT}_j)})$ for every `OPT ≤ V` with `OPT.supp.card ≤ m`. -/
theorem kKeepInEntropyRate_productForm_genDistortedGreedy_bound {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) (hprod : IsProductProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    {V OPT : KSubpartition k I} (m : ℕ) (hOPTV : OPT ≤ V) (hcard : OPT.supp.card ≤ m) :
    let w : Fin k → I → ℝ := fun _ e ↦ finiteShannonEntropy (marginalDist π {e})
    let S_m := genDistortedGreedySet (kKeepInEdgeEntropySum π P) w V m
    S_m ≤ V ∧ S_m.supp.card ≤ m ∧
      (1 - Real.exp (-1)) * kKeepInEdgeEntropySum π P OPT -
          (∑ j : Fin k, finiteShannonEntropy (marginalDist π (OPT.parts j))) ≤
        kKeepInEntropyRate π P S_m := by
  intro w S_m
  refine ⟨genDistortedGreedySet_le _ _ _ _, card_supp_genDistortedGreedySet_le _ _ _ _, ?_⟩
  have hbd := gen_distorted_greedy_bound (isKSubmodular_kKeepInEdgeEntropySum hπ hP)
    (monotone_kKeepInEdgeEntropySum hπ hP) (kKeepInEdgeEntropySum_bot hπ hP).symm.le
    (w := w) (fun _ e ↦ finiteShannonEntropy_marginalDist_singleton_nonneg hπ.isProbDist e)
    m hOPTV hcard
  rw [← kKeepInEntropyRate_eq_kKeepInEdgeEntropySum_sub_kModularCost hπ hprod hP S_m,
    ← sum_marginalDist_entropy_eq_kModularCost hprod OPT] at hbd
  exact hbd

/-- Supremum form of `kKeepInEntropyRate_productForm_genDistortedGreedy_bound` over all
`OPT ≤ V` with `OPT.supp.card ≤ m`. -/
theorem kKeepInEntropyRate_productForm_genDistortedGreedy_bound_sup' {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) (hprod : IsProductProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    (V : KSubpartition k I) (m : ℕ) :
    let w : Fin k → I → ℝ := fun _ e ↦ finiteShannonEntropy (marginalDist π {e})
    let S_m := genDistortedGreedySet (kKeepInEdgeEntropySum π P) w V m
    let feas := V.belowFinset.filter (fun S ↦ S.supp.card ≤ m)
    have hne : feas.Nonempty := ⟨⊥, Finset.mem_filter.mpr ⟨by simp [bot_le], by simp⟩⟩
    S_m ≤ V ∧ S_m.supp.card ≤ m ∧
      feas.sup' hne (fun OPT ↦ (1 - Real.exp (-1)) * kKeepInEdgeEntropySum π P OPT -
          (∑ j : Fin k, finiteShannonEntropy (marginalDist π (OPT.parts j)))) ≤
        kKeepInEntropyRate π P S_m := by
  intro w S_m feas hne
  refine ⟨genDistortedGreedySet_le _ _ _ _, card_supp_genDistortedGreedySet_le _ _ _ _,
    Finset.sup'_le hne _ fun OPT hOPT ↦ ?_⟩
  rcases Finset.mem_filter.mp hOPT with ⟨hbelow, hcard⟩
  exact (kKeepInEntropyRate_productForm_genDistortedGreedy_bound hπ hprod hP m
    (KSubpartition.mem_belowFinset_iff.mp hbelow) hcard).2.2

/-- Trajectory-level reduction at $k = 1$ and $V = \mathrm{finOneOrderIso}^{-1}(\mathrm{univ})$:
when each positive distorted marginal gain has a unique maximizer, the generalized product-form
entropy-rate trajectory recovers the subset distorted greedy output. -/
theorem kKeepInEntropyRate_productForm_fin_one_set_eq_of_unique (π : CoordSpace X → ℝ)
    (P : Matrix (CoordSpace X) (CoordSpace X) ℝ) (m : ℕ)
    (huniq : ∀ i < m,
      let w₀ : I → ℝ := fun e ↦ finiteShannonEntropy (marginalDist π {e})
      let S := distortedGreedySeq (keepInEdgeEntropy π P) w₀ Finset.univ m i
      ∀ e₁ ∈ Finset.univ \ S, ∀ e₂ ∈ Finset.univ \ S,
        0 < distortedRawGain (keepInEdgeEntropy π P) w₀ m i S e₁ →
        distortedRawGain (keepInEdgeEntropy π P) w₀ m i S e₁ =
          distortedRawGain (keepInEdgeEntropy π P) w₀ m i S e₂ → e₁ = e₂) :
    KSubpartition.finOneOrderIso
      (genDistortedGreedySet (kKeepInEdgeEntropySum (k := 1) π P)
        (fun _ e ↦ finiteShannonEntropy (marginalDist π {e}))
        (KSubpartition.finOneOrderIso.symm Finset.univ) m) =
      distortedGreedySet (keepInEdgeEntropy π P)
        (fun e ↦ finiteShannonEntropy (marginalDist π {e})) Finset.univ m := by
  have hcomp : kKeepInEdgeEntropySum (k := 1) π P =
      keepInEdgeEntropy π P ∘ KSubpartition.finOneOrderIso :=
    funext fun S ↦ kKeepInEdgeEntropySum_fin_one π P S
  rw [hcomp]
  exact finOneOrderIso_genDistortedGreedySet_eq_of_unique _ _ Finset.univ m huniq

/-- Orthant submodularity of the tensorized entropy rate `kKeepInEntropyRate π P` under a
product-form full-support distribution `π`. -/
theorem isOrthantSubmodular_kKeepInEntropyRate_of_isProductProbDist {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) (hprod : IsProductProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P) :
    IsOrthantSubmodular (kKeepInEntropyRate (k := k) π P) := by
  have heq : kKeepInEntropyRate (k := k) π P =
      fun S ↦ ∑ j : Fin k, keepInEntropyRate π P (S.parts j) :=
    funext fun S ↦ kKeepInEntropyRate_eq_sum hπ hP S
  rw [heq]
  exact isOrthantSubmodular_sum fun _ ↦
    isSubmodular_keepInEntropyRate_of_isProductProbDist hπ hprod hP

/-- Erasing `e` at block `j` changes `kKeepInEntropyRate π P V` by
$H(P^{(V_j \setminus \{e\})}) - H(P^{(V_j)})$. -/
theorem kKeepInEntropyRate_eraseAt_sub_eq_keepInEntropyRate {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) {P : Matrix (CoordSpace X) (CoordSpace X) ℝ}
    (hP : IsStochasticMatrix P) (V : KSubpartition k I) (j : Fin k) (e : I) :
    kKeepInEntropyRate π P (V.eraseAt j e) - kKeepInEntropyRate π P V =
      keepInEntropyRate π P (V.parts j \ {e}) - keepInEntropyRate π P (V.parts j) := by
  rw [kKeepInEntropyRate_eq_sum hπ hP, kKeepInEntropyRate_eq_sum hπ hP, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single j]
  · rw [V.eraseAt_parts_self, Finset.erase_eq]
  · intro l _ hlj; rw [V.eraseAt_parts_ne e hlj, sub_self]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Block-erasure KL-and-entropy decrement identity: for $e \in V_j$,
$H(\bigotimes_l P^{(V_{-e,j,l})}) - H(\bigotimes_l P^{(V_l)}) =
D(P^{(V_j)} \Vert P^{(e)} \otimes P^{(V_j \setminus \{e\})}) - H(P^{(e)})$. -/
theorem kKeepInEntropyRate_eraseAt_sub {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) {P : Matrix (CoordSpace X) (CoordSpace X) ℝ}
    (hP : IsStochasticMatrix P) {V : KSubpartition k I} {j : Fin k} {e : I}
    (he : e ∈ V.parts j) :
    kKeepInEntropyRate π P (V.eraseAt j e) - kKeepInEntropyRate π P V =
      disjointPairFact π P {e} (V.parts j \ {e}) - keepInEntropyRate π P {e} := by
  have hdisj : Disjoint ({e} : Finset I) (V.parts j \ {e}) :=
    Finset.disjoint_singleton_left.mpr fun h ↦
      (Finset.mem_sdiff.mp h).2 (Finset.mem_singleton_self e)
  have hunion : ({e} : Finset I) ∪ (V.parts j \ {e}) = V.parts j :=
    Finset.union_sdiff_of_subset (Finset.singleton_subset_iff.mpr he)
  rw [kKeepInEntropyRate_eraseAt_sub_eq_keepInEntropyRate hπ hP V j e,
    disjointPairFact_eq_entropyRate hπ hP hdisj, hunion]
  ring

/-- Block-erasure decrement lower bound: for $e \in V_j$,
$-\log |\mathcal{X}^{(e)}| \le H(\bigotimes_l P^{(V_{-e,j,l})}) - H(\bigotimes_l P^{(V_l)})$. -/
theorem neg_log_card_le_kKeepInEntropyRate_eraseAt_sub {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) {P : Matrix (CoordSpace X) (CoordSpace X) ℝ}
    (hP : IsStochasticMatrix P) {V : KSubpartition k I} {j : Fin k} {e : I}
    (he : e ∈ V.parts j) :
    -Real.log (Fintype.card (X e)) ≤
      kKeepInEntropyRate π P (V.eraseAt j e) - kKeepInEntropyRate π P V := by
  have hdisj : Disjoint ({e} : Finset I) (V.parts j \ {e}) :=
    Finset.disjoint_singleton_left.mpr fun h ↦
      (Finset.mem_sdiff.mp h).2 (Finset.mem_singleton_self e)
  rw [kKeepInEntropyRate_eraseAt_sub hπ hP he]
  linarith [disjointPairFact_nonneg hπ hP hdisj, keepInEntropyRate_singleton_le_log_card hπ hP e]

/-- Explicit KL-and-entropy formula for `shiftedOrthantWeight` of `kKeepInEntropyRate π P` at
any $e \in V_j$. -/
theorem shiftedOrthantWeight_kKeepInEntropyRate_eq {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) {P : Matrix (CoordSpace X) (CoordSpace X) ℝ}
    (hP : IsStochasticMatrix P) {V : KSubpartition k I} (β : ℝ) {j : Fin k} {e : I}
    (he : e ∈ V.parts j) :
    shiftedOrthantWeight (kKeepInEntropyRate π P) V β j e =
      -β + (disjointPairFact π P {e} (V.parts j \ {e}) - keepInEntropyRate π P {e}) := by
  rw [shiftedOrthantWeight_def, kKeepInEntropyRate_eraseAt_sub hπ hP he]

/-- Nonnegativity of `shiftedOrthantWeight (kKeepInEntropyRate π P) V β j e` for $e \in V_j$
whenever $\beta \le -\sum_{l=1}^k \sum_{x \in V_l} \log |\mathcal{X}^{(x)}|$. -/
theorem shiftedOrthantWeight_kKeepInEntropyRate_nonneg {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) {P : Matrix (CoordSpace X) (CoordSpace X) ℝ}
    (hP : IsStochasticMatrix P) {V : KSubpartition k I} {β : ℝ}
    (hβ : β ≤ -∑ l : Fin k, ∑ x ∈ V.parts l, Real.log (Fintype.card (X x)))
    {j : Fin k} {e : I} (he : e ∈ V.parts j) :
    0 ≤ shiftedOrthantWeight (kKeepInEntropyRate π P) V β j e := by
  apply shiftedOrthantWeight_nonneg_of_le
  have h1 : Real.log (Fintype.card (X e)) ≤ ∑ x ∈ V.parts j, Real.log (Fintype.card (X x)) :=
    Finset.single_le_sum (fun x _ ↦ log_card_coord_nonneg hπ x) he
  have h2 : ∑ x ∈ V.parts j, Real.log (Fintype.card (X x)) ≤
      ∑ l : Fin k, ∑ x ∈ V.parts l, Real.log (Fintype.card (X x)) :=
    Finset.single_le_sum
      (fun l _ ↦ Finset.sum_nonneg fun x _ ↦ log_card_coord_nonneg hπ x) (Finset.mem_univ j)
  linarith [neg_log_card_le_kKeepInEntropyRate_eraseAt_sub hπ hP he]

/-- Shifted orthant-monotonized generalized distorted greedy $(1 - e^{-1})$ guarantee for
`kKeepInEntropyRate π P` under product-form `π` and
$\beta \le -\sum_{j=1}^k \sum_{e \in V_j} \log |\mathcal{X}^{(e)}|$. -/
theorem kKeepInEntropyRate_shiftedOrthantMonotonize_genDistortedGreedy_bound
    {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π) (hprod : IsProductProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    {V OPT : KSubpartition k I} {β : ℝ}
    (hβ : β ≤ -∑ j : Fin k, ∑ e ∈ V.parts j, Real.log (Fintype.card (X e)))
    (m : ℕ) (hOPTV : OPT ≤ V) (hcard : OPT.supp.card ≤ m) :
    let g := shiftedOrthantMonotonize (kKeepInEntropyRate π P) V β
    let w := shiftedOrthantWeight (kKeepInEntropyRate π P) V β
    let S_m := genDistortedGreedySet g w V m
    S_m ≤ V ∧ S_m.supp.card ≤ m ∧
      (1 - Real.exp (-1)) * g OPT - kModularCost w OPT ≤ kKeepInEntropyRate π P S_m := by
  have hsum_nn : 0 ≤ ∑ j : Fin k, ∑ e ∈ V.parts j, Real.log (Fintype.card (X e)) :=
    Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun e _ ↦ log_card_coord_nonneg hπ e
  have hβ0 : β ≤ 0 := by linarith
  have hβ_elem : ∀ j, ∀ e ∈ V.parts j,
      β ≤ kKeepInEntropyRate π P (V.eraseAt j e) - kKeepInEntropyRate π P V := fun j e he ↦ by
    have h1 : Real.log (Fintype.card (X e)) ≤ ∑ x ∈ V.parts j, Real.log (Fintype.card (X x)) :=
      Finset.single_le_sum (fun x _ ↦ log_card_coord_nonneg hπ x) he
    have h2 : ∑ x ∈ V.parts j, Real.log (Fintype.card (X x)) ≤
        ∑ l : Fin k, ∑ x ∈ V.parts l, Real.log (Fintype.card (X x)) :=
      Finset.single_le_sum
        (fun l _ ↦ Finset.sum_nonneg fun x _ ↦ log_card_coord_nonneg hπ x) (Finset.mem_univ j)
    linarith [neg_log_card_le_kKeepInEntropyRate_eraseAt_sub hπ hP he]
  exact shiftedOrthantMonotonize_gen_distorted_greedy_bound
    (isOrthantSubmodular_kKeepInEntropyRate_of_isProductProbDist hπ hprod hP)
    (kKeepInEntropyRate_bot hπ hP).symm.le hβ0 hβ_elem m hOPTV hcard

/-- Supremum form of `kKeepInEntropyRate_shiftedOrthantMonotonize_genDistortedGreedy_bound` over
all `OPT ≤ V` with `OPT.supp.card ≤ m`. -/
theorem kKeepInEntropyRate_shiftedOrthantMonotonize_genDistortedGreedy_bound_sup'
    {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π) (hprod : IsProductProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    (V : KSubpartition k I) {β : ℝ}
    (hβ : β ≤ -∑ j : Fin k, ∑ e ∈ V.parts j, Real.log (Fintype.card (X e))) (m : ℕ) :
    let g := shiftedOrthantMonotonize (kKeepInEntropyRate π P) V β
    let w := shiftedOrthantWeight (kKeepInEntropyRate π P) V β
    let S_m := genDistortedGreedySet g w V m
    let feas := V.belowFinset.filter (fun S ↦ S.supp.card ≤ m)
    have hne : feas.Nonempty := ⟨⊥, Finset.mem_filter.mpr ⟨by simp [bot_le], by simp⟩⟩
    S_m ≤ V ∧ S_m.supp.card ≤ m ∧
      feas.sup' hne (fun OPT ↦ (1 - Real.exp (-1)) * g OPT - kModularCost w OPT) ≤
        kKeepInEntropyRate π P S_m := by
  intro g w S_m feas hne
  refine ⟨genDistortedGreedySet_le _ _ _ _, card_supp_genDistortedGreedySet_le _ _ _ _,
    Finset.sup'_le hne _ fun OPT hOPT ↦ ?_⟩
  rcases Finset.mem_filter.mp hOPT with ⟨hbelow, hcard⟩
  exact (kKeepInEntropyRate_shiftedOrthantMonotonize_genDistortedGreedy_bound hπ hprod hP hβ m
    (KSubpartition.mem_belowFinset_iff.mp hbelow) hcard).2.2

/-- Parameter-free positive-part orthant-monotonized generalized distorted greedy $(1 - e^{-1})$
guarantee for `kKeepInEntropyRate π P` under product-form `π`. -/
theorem kKeepInEntropyRate_posPartOrthantMonotonize_genDistortedGreedy_bound
    {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π) (hprod : IsProductProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    {V OPT : KSubpartition k I} (m : ℕ) (hOPTV : OPT ≤ V) (hcard : OPT.supp.card ≤ m) :
    let g := posPartOrthantMonotonize (kKeepInEntropyRate π P) V
    let w := posPartOrthantWeight (kKeepInEntropyRate π P) V
    let S_m := genDistortedGreedySet g w V m
    S_m ≤ V ∧ S_m.supp.card ≤ m ∧
      (1 - Real.exp (-1)) * g OPT - kModularCost w OPT ≤ kKeepInEntropyRate π P S_m :=
  posPartOrthantMonotonize_gen_distorted_greedy_bound
    (isOrthantSubmodular_kKeepInEntropyRate_of_isProductProbDist hπ hprod hP)
    (kKeepInEntropyRate_bot hπ hP).symm.le m hOPTV hcard

end KSubpartitionEntropyRate

/-! ### 4. Intended-Domain Joint Non-Vacuity and Non-Monotonicity Witnesses -/

noncomputable section NonVacuityAndNonMonotone

/-- Intended-domain joint non-vacuity on `coupledFlipMatrix d p` (`2 ≤ d`, `p ∈ Set.Ioo 0 1`):
`uniformBoolCubeDist d` and `coupledFlipMatrix d p` jointly satisfy `IsFullSupportProbDist`,
`IsProductProbDist`, `IsStochasticMatrix`, everywhere-positivity, and `IsStationaryMeasure`, with
strictly positive singleton and full-space entropy rates and a concrete shift threshold
`β = -(d : ℝ) * Real.log 2` instantiating the distorted greedy bounds. -/
theorem keepInEntropyRate_coupledFlipMatrix_joint_nonvacuity {d : ℕ} (hd : 2 ≤ d) {p : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (m : ℕ) :
    let π := uniformBoolCubeDist d
    let P := coupledFlipMatrix d p
    let β := -(d : ℝ) * Real.log 2
    IsFullSupportProbDist π ∧
      IsProductProbDist π ∧
      IsStochasticMatrix P ∧
      (∀ x y, 0 < P x y) ∧
      IsStationaryMeasure P π ∧
      0 < keepInEntropyRate π P ({⟨0, by omega⟩} : Finset (Fin d)) ∧
      0 < keepInEntropyRate π P Finset.univ ∧
      β ≤ -∑ _i : Fin d, Real.log (Fintype.card Bool) ∧
      let w₀ : Fin d → ℝ := fun e ↦ finiteShannonEntropy (marginalDist π {e})
      let S_m := distortedGreedySet (keepInEdgeEntropy π P) w₀ Finset.univ m
      S_m.card ≤ m ∧
        ∀ OPT : Finset (Fin d), OPT.card ≤ m →
          (1 - Real.exp (-1)) * keepInEdgeEntropy π P OPT -
              finiteShannonEntropy (marginalDist π OPT) ≤
            keepInEntropyRate π P S_m := by
  intro π P β
  have hπ := isFullSupportProbDist_uniformBoolCubeDist d
  have hprod := isProductProbDist_uniformBoolCubeDist d
  have hP := isStochasticMatrix_coupledFlipMatrix d (Set.Ioo_subset_Icc_self hp)
  have hβ : β ≤ -∑ _i : Fin d, Real.log (Fintype.card Bool) := by
    simp [β, Finset.sum_const, nsmul_eq_mul]
  refine ⟨hπ, hprod, hP, coupledFlipMatrix_pos d hp,
    isStationaryMeasure_coupledFlipMatrix d p,
    keepInEntropyRate_coupledFlipMatrix_pos (by simp) hp,
    keepInEntropyRate_coupledFlipMatrix_pos (by simp; omega) hp,
    hβ, card_distortedGreedySet_le _ _ _ _,
    fun OPT hOPT ↦ (keepInEntropyRate_productForm_distortedGreedy_bound hπ hprod hP m hOPT).2⟩

private def boolFinTwoEquiv : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := i = 1
  left_inv b := by cases b <;> decide
  right_inv i := by fin_cases i <;> decide

private def swapCoord2 (x : CoordSpace (fun _ : Fin 2 ↦ Bool)) :
    CoordSpace (fun _ : Fin 2 ↦ Bool) :=
  fun i ↦ if i = 0 then x 1 else x 0

private lemma swapCoord2_involutive : Function.Involutive swapCoord2 := fun x ↦ by
  ext i; fin_cases i <;> rfl

private def noisySwapMatrix :
    Matrix (CoordSpace (fun _ : Fin 2 ↦ Bool)) (CoordSpace (fun _ : Fin 2 ↦ Bool)) ℝ :=
  Matrix.of fun x y ↦ (7 / 8 : ℝ) * (if y = swapCoord2 x then 1 else 0) + 1 / 32

private lemma noisySwapMatrix_pos (x y : CoordSpace (fun _ : Fin 2 ↦ Bool)) :
    0 < noisySwapMatrix x y := by
  dsimp [noisySwapMatrix]; split_ifs <;> norm_num

private lemma isStochasticMatrix_noisySwapMatrix : IsStochasticMatrix noisySwapMatrix := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun x y ↦ (noisySwapMatrix_pos x y).le, fun x ↦ ?_⟩
  simp only [noisySwapMatrix, Matrix.of_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 : (∑ y : CoordSpace (fun _ : Fin 2 ↦ Bool),
      if y = swapCoord2 x then (1 : ℝ) else 0) = 1 := by
    rw [Finset.sum_eq_single (swapCoord2 x)] <;> simp
  have h2 : (∑ _y : CoordSpace (fun _ : Fin 2 ↦ Bool), (1 / 32 : ℝ)) = 1 / 8 := by
    simp [Finset.sum_const, nsmul_eq_mul]; norm_num
  linarith

private lemma isStationaryMeasure_noisySwapMatrix :
    IsStationaryMeasure noisySwapMatrix (uniformBoolCubeDist 2) := by
  rw [isStationaryMeasure_iff]
  ext y
  simp only [vecMul, dotProduct, uniformBoolCubeDist_apply, noisySwapMatrix, Matrix.of_apply]
  have hcol : (∑ x : CoordSpace (fun _ : Fin 2 ↦ Bool),
      ((1 / 2 : ℝ) ^ 2) * ((7 / 8 : ℝ) * (if y = swapCoord2 x then 1 else 0) + 1 / 32)) =
      (1 / 4 : ℝ) * ((7 / 8 : ℝ) *
        (∑ x : CoordSpace (fun _ : Fin 2 ↦ Bool), if x = swapCoord2 y then 1 else 0) +
        ∑ _x : CoordSpace (fun _ : Fin 2 ↦ Bool), (1 / 32 : ℝ)) := by
    rw [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num, ← Finset.mul_sum, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    congr 3
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hiff : (y = swapCoord2 x) ↔ (x = swapCoord2 y) :=
      ⟨fun h ↦ by rw [h, swapCoord2_involutive], fun h ↦ by rw [h, swapCoord2_involutive]⟩
    simp [hiff]
  rw [hcol]
  have h1 : (∑ x : CoordSpace (fun _ : Fin 2 ↦ Bool),
      if x = swapCoord2 y then (1 : ℝ) else 0) = 1 := by
    rw [Finset.sum_eq_single (swapCoord2 y)] <;> simp
  have h2 : (∑ _x : CoordSpace (fun _ : Fin 2 ↦ Bool), (1 / 32 : ℝ)) = 1 / 8 := by
    simp [Finset.sum_const, nsmul_eq_mul]; norm_num
  rw [h1, h2]; norm_num

private lemma filter_restrict_zero_pair
    (zS : SubCoordSpace (fun _ : Fin 2 ↦ Bool) ({0} : Finset (Fin 2))) (b : Bool) :
    let a : Bool := zS ⟨0, Finset.mem_singleton_self 0⟩
    Finset.univ.filter
      (fun z : CoordSpace (fun _ : Fin 2 ↦ Bool) ↦ ({0} : Finset (Fin 2)).restrict z = zS) =
      {fun i ↦ if i = 0 then a else b, fun i ↦ if i = 0 then a else !b} := by
  intro a; ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  refine ⟨fun hz ↦ ?_, ?_⟩
  · have hz0 : z 0 = a := congrFun hz ⟨0, Finset.mem_singleton_self 0⟩
    by_cases hz1 : z 1 = b
    · left; ext i; fin_cases i <;> simp [hz0, hz1]
    · right; ext i; fin_cases i <;> [simp [hz0]; (cases hzb : z 1 <;> cases hb : b <;> simp_all)]
  · rintro (rfl | rfl) <;> (ext ⟨i, hi⟩; obtain rfl := Finset.mem_singleton.mp hi; rfl)

private lemma keepInMatrix_noisySwapMatrix_zero_apply
    (xS yS : SubCoordSpace (fun _ : Fin 2 ↦ Bool) ({0} : Finset (Fin 2))) :
    keepInMatrix (uniformBoolCubeDist 2) noisySwapMatrix {0} xS yS = 1 / 2 := by
  let u : Bool := xS ⟨0, Finset.mem_singleton_self 0⟩
  let v : Bool := yS ⟨0, Finset.mem_singleton_self 0⟩
  let x₀ : CoordSpace (fun _ : Fin 2 ↦ Bool) := fun i ↦ if i = 0 then u else v
  let x₁ : CoordSpace (fun _ : Fin 2 ↦ Bool) := fun i ↦ if i = 0 then u else !v
  let y₀ : CoordSpace (fun _ : Fin 2 ↦ Bool) := fun i ↦ if i = 0 then v else u
  let y₁ : CoordSpace (fun _ : Fin 2 ↦ Bool) := fun i ↦ if i = 0 then v else !u
  have hx_ne : x₀ ≠ x₁ := fun h ↦ by have h1 := congrFun h 1; simp [x₀, x₁] at h1
  have hy_ne : y₀ ≠ y₁ := fun h ↦ by have h1 := congrFun h 1; simp [y₀, y₁] at h1
  have hswap0 : swapCoord2 x₀ = y₀ := by ext i; fin_cases i <;> rfl
  have hswap1_0 : y₀ ≠ swapCoord2 x₁ := fun h ↦ by
    have h0 := congrFun h 0; simp [y₀, swapCoord2, x₁] at h0
  have hswap1_1 : y₁ ≠ swapCoord2 x₁ := fun h ↦ by
    have h0 := congrFun h 0; simp [y₁, swapCoord2, x₁] at h0
  have hmarg : marginalDist (uniformBoolCubeDist 2) {0} xS = 1 / 2 := by
    simpa using marginalDist_uniformBoolCubeDist 2 ({0} : Finset (Fin 2)) xS
  have hfx : Finset.univ.filter
      (fun z : CoordSpace (fun _ : Fin 2 ↦ Bool) ↦ ({0} : Finset (Fin 2)).restrict z = xS) =
      {x₀, x₁} := filter_restrict_zero_pair xS v
  have hfy : Finset.univ.filter
      (fun z : CoordSpace (fun _ : Fin 2 ↦ Bool) ↦ ({0} : Finset (Fin 2)).restrict z = yS) =
      {y₀, y₁} := filter_restrict_zero_pair yS u
  rw [keepInMatrix_apply, hmarg, hfx, Finset.sum_pair hx_ne]
  simp only [hfy, Finset.sum_pair hy_ne, uniformBoolCubeDist_apply, noisySwapMatrix,
    Matrix.of_apply, hswap0, ↓reduceIte, hy_ne.symm, hswap1_0, hswap1_1]
  norm_num

private lemma keepInEntropyRate_noisySwapMatrix_zero :
    keepInEntropyRate (uniformBoolCubeDist 2) noisySwapMatrix {0} = Real.log 2 := by
  rw [keepInEntropyRate_def, markovEntropyRate_eq_sum_finiteShannonEntropy]
  have hrow : ∀ xS : SubCoordSpace (fun _ : Fin 2 ↦ Bool) {0},
      finiteShannonEntropy (keepInMatrix (uniformBoolCubeDist 2) noisySwapMatrix {0} xS) =
        Real.log 2 := fun xS ↦ by
    have heq : keepInMatrix (uniformBoolCubeDist 2) noisySwapMatrix {0} xS =
        (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ∘
          ((subCoordSingletonEquiv (X := fun _ : Fin 2 ↦ Bool) 0).trans boolFinTwoEquiv) := by
      ext yS
      rw [Function.comp_apply, keepInMatrix_noisySwapMatrix_zero_apply]
    rw [heq, finiteShannonEntropy_comp_equiv, finiteShannonEntropy_uniform_fin_two]
  simp_rw [hrow, ← Finset.sum_mul,
    (isProbDist_marginalDist (isFullSupportProbDist_uniformBoolCubeDist 2).isProbDist
      {0}).sum_eq_one,
    one_mul]

private lemma keepInEntropyRate_noisySwapMatrix_univ_lt_log_two :
    keepInEntropyRate (uniformBoolCubeDist 2) noisySwapMatrix Finset.univ < Real.log 2 := by
  have hπ := isFullSupportProbDist_uniformBoolCubeDist 2
  rw [keepInEntropyRate_univ hπ, markovEntropyRate_eq_sum_finiteShannonEntropy]
  have hrow : ∀ x : CoordSpace (fun _ : Fin 2 ↦ Bool),
      finiteShannonEntropy (noisySwapMatrix x) =
        5 * Real.log 2 - (29 / 32 : ℝ) * Real.log 29 := fun x ↦ by
    rw [finiteShannonEntropy_def,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (swapCoord2 x))]
    have hdiag : noisySwapMatrix x (swapCoord2 x) = 29 / 32 := by
      simp [noisySwapMatrix]; norm_num
    have hoff : ∀ y ∈ Finset.univ.erase (swapCoord2 x),
        noisySwapMatrix x y * Real.log (noisySwapMatrix x y) =
          (1 / 32 : ℝ) * Real.log (1 / 32) := fun y hy ↦ by
      have hne : y ≠ swapCoord2 x := Finset.ne_of_mem_erase hy
      have hv : noisySwapMatrix x y = 1 / 32 := by simp [noisySwapMatrix, hne]
      rw [hv]
    rw [hdiag, Finset.sum_congr rfl hoff, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have hcard : Fintype.card (CoordSpace (fun _ : Fin 2 ↦ Bool)) = 4 := by simp
    rw [hcard]
    have h32 : (32 : ℝ) = 2 ^ (5 : ℕ) := by norm_num
    have hlog29 : Real.log (29 / 32 : ℝ) = Real.log 29 - 5 * Real.log 2 := by
      rw [Real.log_div (by norm_num) (by norm_num), h32, Real.log_pow]; push_cast; ring
    have hlog1 : Real.log (1 / 32 : ℝ) = -5 * Real.log 2 := by
      rw [one_div, Real.log_inv, h32, Real.log_pow]; push_cast; ring
    rw [hlog29, hlog1, nsmul_eq_mul]; push_cast; ring
  simp_rw [hrow, ← Finset.sum_mul, hπ.isProbDist.sum_eq_one, one_mul]
  have hpow : (2 : ℝ) ^ (128 : ℕ) < (29 : ℝ) ^ (29 : ℕ) := by norm_num
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-- Concrete 2-coordinate witness showing that `keepInEntropyRate π P` can fail to be `Monotone`
even on an everywhere-positive stationary Markov chain with full-support product-form stationary
distribution `π`. -/
theorem exists_isProductProbDist_not_monotone_keepInEntropyRate :
    ∃ (π : CoordSpace (fun _ : Fin 2 ↦ Bool) → ℝ)
      (P : Matrix (CoordSpace (fun _ : Fin 2 ↦ Bool)) (CoordSpace (fun _ : Fin 2 ↦ Bool)) ℝ),
      IsFullSupportProbDist π ∧ IsProductProbDist π ∧ IsStochasticMatrix P ∧
      (∀ x y, 0 < P x y) ∧ IsStationaryMeasure P π ∧
      TauCeti.IsSubmodular (keepInEntropyRate π P) ∧
      keepInEntropyRate π P Finset.univ < keepInEntropyRate π P {0} ∧
      ¬ Monotone (keepInEntropyRate π P) := by
  have hπ := isFullSupportProbDist_uniformBoolCubeDist 2
  have hprod := isProductProbDist_uniformBoolCubeDist 2
  have hP := isStochasticMatrix_noisySwapMatrix
  have hlt : keepInEntropyRate (uniformBoolCubeDist 2) noisySwapMatrix Finset.univ <
      keepInEntropyRate (uniformBoolCubeDist 2) noisySwapMatrix {0} := by
    rw [keepInEntropyRate_noisySwapMatrix_zero]
    exact keepInEntropyRate_noisySwapMatrix_univ_lt_log_two
  refine ⟨uniformBoolCubeDist 2, noisySwapMatrix, hπ, hprod, hP, noisySwapMatrix_pos,
    isStationaryMeasure_noisySwapMatrix,
    isSubmodular_keepInEntropyRate_of_isProductProbDist hπ hprod hP, hlt, fun hmono ↦ ?_⟩
  exact not_le_of_gt hlt (hmono (Finset.subset_univ {0}))

end NonVacuityAndNonMonotone

end Papers.arxiv_2503_23340
