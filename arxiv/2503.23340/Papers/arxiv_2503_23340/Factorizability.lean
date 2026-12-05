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
public import PaperLib.Optimization.SubmodularityRatio.BatchGreedy
public import Papers.arxiv_2503_23340.GeneralizedDistortedGreedy
public import Papers.arxiv_2503_23340.Models
public import Papers.arxiv_2503_23340.PartitionTensor

/-!
# Submodular and $k$-Submodular Optimization of Distance to Factorizability

This module formalizes subset minimization, subset maximization, $k$-subpartition maximization,
and fixed-set batch greedy maximization of Markov distances to factorizability under standard Lean
axioms:

1. **Complement symmetry and nontrivial subset minimization**: `isSymmetricOn_distToFact`,
   `nontrivialSubsets`, `nontrivialSubsetsCardLe`,
   `exists_min_distToFact_nontrivialSubsetsCardLe`, and half-cardinality reduction
   `inf'_distToFact_nontrivialSubsetsCardLe_eq_of_div_two_le`.
2. **Symmetric local search and distorted greedy subset maximization**:
   `distToFact_max_localSearchRun_compl`, `distToFact_localSearchRun_bound` / `_sup'`,
   `distToFact_erase_univ_sub`, `distToFactMonotonize` ($\beta = 0$ Korte–Vygen / positive-part
   monotonization), and `distToFact_distortedGreedy_bound` / `_sup'`.
3. **Tensorized $k$-subpartition distance to factorizability**: two-bracket proof of
   `isOrthantSubmodular_kDistToFact_of_isProductProbDist`, non-$k$-submodularity
   `not_isPairwiseMonotone_and_not_isKSubmodular_kDistToFact` (`_coupledFlip`), block-erasure
   decrements `kDistToFact_eraseAt_sub_eq_entropyRate` and `kDistToFact_eraseAt_sub`,
   orthant-monotonized $(1 - e^{-1})$ bounds
   `kDistToFact_shiftedOrthantMonotonize_genDistortedGreedy_bound` / `_sup'` and
   `kDistToFact_posPartOrthantMonotonize_genDistortedGreedy_bound`, and $k = 1$ reduction
   `kDistToFact_fin_one_set_eq_of_unique`.
4. **Fixed-set distance to factorizability and batch greedy maximization**:
   `disjointPairFact_sdiff_self`, `monotone_disjointPairFact_of_isProductProbDist`,
   `sdiff_univ_powersetCard_eq`, `disjointPairFact_batchGreedy_bound` / `_sup'`, and joint
   non-vacuity `factorizability_coupledFlipMatrix_joint_nonvacuity`.

## Source correspondence

Source file: `submodular_untracked.tex` (`arXiv:2503.23340`):
- `\label{sec:dist2fact}`: `isSymmetricOn_distToFact`, `nontrivialSubsets`,
  `nontrivialSubsetsCardLe`, `exists_min_distToFact_nontrivialSubsetsCardLe`,
  `inf'_distToFact_nontrivialSubsetsCardLe_eq_of_div_two_le`.
- `\label{eq:max_dist2fact}`,
  `\label{cor:dist2fact}`: `distToFact_max_localSearchRun_compl`,
  `distToFact_localSearchRun_bound`, `distToFact_localSearchRun_bound_sup'`,
  `distToFact_erase_univ_sub`, `distToFactMonotonize`, `korteVygenMonotonize_distToFact_zero_eq`,
  `distToFact_distortedGreedy_bound`, `distToFact_distortedGreedy_bound_sup'`.
- `\label{eq:map_generalized_dist2fact}`, `\label{cor:gen_dist2fact}`:
  `kMarginalGain_kDistToFact_of_notMem_supp`,
  `isOrthantSubmodular_kDistToFact_of_isProductProbDist`,
  `not_isPairwiseMonotone_and_not_isKSubmodular_kDistToFact`,
  `not_isPairwiseMonotone_and_not_isKSubmodular_kDistToFact_coupledFlip`,
  `kDistToFact_eraseAt_sub_eq_entropyRate`, `kDistToFact_eraseAt_sub`,
  `neg_keepInEntropyRate_add_le_kDistToFact_eraseAt_sub`,
  `kDistToFact_shiftedOrthantMonotonize_genDistortedGreedy_bound`,
  `kDistToFact_shiftedOrthantMonotonize_genDistortedGreedy_bound_sup'`,
  `kDistToFact_posPartOrthantMonotonize_genDistortedGreedy_bound`,
  `kDistToFact_fin_one_set_eq_of_unique`.
- `\label{sec:dist2fact_fixed}`,
  `\label{cor:dist2fact_fixed}`: `disjointPairFact_sdiff_self`,
  `monotone_disjointPairFact_of_isProductProbDist`, `sdiff_univ_powersetCard_eq`,
  `disjointPairFact_batchGreedy_bound`, `disjointPairFact_batchGreedy_bound_sup'`.

## Formalization Notes

- **Product-form stationary distribution hypothesis in `\label{sec:dist2fact}`, and
  `\label{cor:dist2fact_fixed}`**:
  Submodularity of `distToFact`, orthant submodularity of `kDistToFact`, and monotonicity of
  `disjointPairFact π P W` inherit the `IsProductProbDist π` requirement from
  `\label{thm:submod_mc}`.
- **Per-element $-\beta$ weight and complement support in `\label{eq:g_gen_dist2fact}`, and
  `\label{cor:gen_dist2fact}`**: Generalized distorted greedy requires a homogeneous
  coordinate-modular cost
  $c(\emptyset) = 0$ with per-element nonnegative weights (`shiftedOrthantMonotonize`). Moreover,
  erasing $e \in V_i$ from $\mathbf{V}$ enlarges the complement of the support to
  $(I \setminus \mathrm{supp}(\mathbf{V})) \cup \{e\}$ (`insert e (Finset.univ \ V.supp)`), and
  upper-bounding $D(P^{((I \setminus \mathrm{supp}(\mathbf{V})) \cup \{e\})} \Vert
  P^{(I \setminus \mathrm{supp}(\mathbf{V}))} \otimes P^{(e)})$ requires
  $H(P^{(I \setminus \mathrm{supp}(\mathbf{V}))}) + H(P^{(e)})$ because `keepInEntropyRate` is not
  monotone in general.
-/

public section

namespace Papers.arxiv_2503_23340

open Finset Matrix ProbabilityTheory InformationTheory Optimization
open scoped BigOperators

/-! ### 1. Complement Symmetry and Nontrivial Minimization of `distToFact` -/

noncomputable section SymmetryAndMinimization

/-- Nontrivial proper coordinate subsets $\{S \subseteq I \mid S \neq \emptyset \land S \neq I\}$.
-/
def nontrivialSubsets (I : Type*) [Fintype I] [DecidableEq I] : Finset (Finset I) :=
  Finset.univ.powerset.filter (fun S ↦ S.Nonempty ∧ S ≠ Finset.univ)

lemma nontrivialSubsets_def (I : Type*) [Fintype I] [DecidableEq I] :
    nontrivialSubsets I =
      Finset.univ.powerset.filter (fun S ↦ S.Nonempty ∧ S ≠ Finset.univ) := by rfl

/-- Cardinality-constrained nontrivial proper coordinate subsets
$\{S \subseteq I \mid S \neq \emptyset \land S \neq I \land |S| \le m\}$. -/
def nontrivialSubsetsCardLe (I : Type*) [Fintype I] [DecidableEq I] (m : ℕ) :
    Finset (Finset I) :=
  Finset.univ.powerset.filter (fun S ↦ S.Nonempty ∧ S ≠ Finset.univ ∧ S.card ≤ m)

lemma nontrivialSubsetsCardLe_def (I : Type*) [Fintype I] [DecidableEq I] (m : ℕ) :
    nontrivialSubsetsCardLe I m =
      Finset.univ.powerset.filter (fun S ↦ S.Nonempty ∧ S ≠ Finset.univ ∧ S.card ≤ m) := by rfl

variable {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

/-- Complement symmetry of `distToFact π P` on `Finset.univ`. -/
theorem isSymmetricOn_distToFact {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P) :
    IsSymmetricOn (distToFact π P) Finset.univ :=
  fun S _ ↦ distToFact_compl hπ hP S

@[simp, grind =] lemma mem_nontrivialSubsets_iff {S : Finset I} :
    S ∈ nontrivialSubsets I ↔ S.Nonempty ∧ S ≠ Finset.univ := by
  simp [nontrivialSubsets_def]

@[simp, grind =] lemma mem_nontrivialSubsetsCardLe_iff {m : ℕ} {S : Finset I} :
    S ∈ nontrivialSubsetsCardLe I m ↔ S.Nonempty ∧ S ≠ Finset.univ ∧ S.card ≤ m := by
  simp [nontrivialSubsetsCardLe_def]

/-- `nontrivialSubsetsCardLe I m` is a subset of `nontrivialSubsets I`. -/
theorem nontrivialSubsetsCardLe_subset (m : ℕ) :
    nontrivialSubsetsCardLe I m ⊆ nontrivialSubsets I := by
  intro S hS
  rcases mem_nontrivialSubsetsCardLe_iff.mp hS with ⟨h1, h2, _⟩
  exact mem_nontrivialSubsets_iff.mpr ⟨h1, h2⟩

/-- Whenever `2 ≤ Fintype.card I` and `1 ≤ m`, `nontrivialSubsetsCardLe I m` is nonempty. -/
theorem nontrivialSubsetsCardLe_nonempty (hd : 2 ≤ Fintype.card I) {m : ℕ} (hm : 1 ≤ m) :
    (nontrivialSubsetsCardLe I m).Nonempty := by
  have ⟨i⟩ : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  refine ⟨{i}, mem_nontrivialSubsetsCardLe_iff.mpr ⟨Finset.singleton_nonempty i, ?_, by simpa⟩⟩
  intro heq
  have hc := congrArg Finset.card heq
  simp only [Finset.card_singleton, Finset.card_univ] at hc
  omega

/-- Whenever `2 ≤ Fintype.card I`, `nontrivialSubsets I` is nonempty. -/
theorem nontrivialSubsets_nonempty (hd : 2 ≤ Fintype.card I) :
    (nontrivialSubsets I).Nonempty :=
  (nontrivialSubsetsCardLe_nonempty hd (le_refl 1)).mono (nontrivialSubsetsCardLe_subset 1)

/-- Existence of a nontrivial cardinality-constrained minimizer $S^*$ of `distToFact π P` over
$\emptyset \neq S \subsetneq I$ with $|S| \le m$ whenever `2 ≤ Fintype.card I` and `1 ≤ m`. -/
theorem exists_min_distToFact_nontrivialSubsetsCardLe (π : CoordSpace X → ℝ)
    (P : Matrix (CoordSpace X) (CoordSpace X) ℝ) (hd : 2 ≤ Fintype.card I)
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ S_star ∈ nontrivialSubsetsCardLe I m,
      ∀ S ∈ nontrivialSubsetsCardLe I m, distToFact π P S_star ≤ distToFact π P S :=
  Finset.exists_min_image (nontrivialSubsetsCardLe I m) (distToFact π P)
    (nontrivialSubsetsCardLe_nonempty hd hm)

/-- Half-cardinality symmetry reduction: whenever `2 ≤ Fintype.card I` and
`Fintype.card I / 2 ≤ m`, the constrained nontrivial minimum of `distToFact π P` over
`nontrivialSubsetsCardLe I m` equals the unconstrained nontrivial minimum over
`nontrivialSubsets I`. -/
theorem inf'_distToFact_nontrivialSubsetsCardLe_eq_of_div_two_le {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) {P : Matrix (CoordSpace X) (CoordSpace X) ℝ}
    (hP : IsStochasticMatrix P) (hd : 2 ≤ Fintype.card I) {m : ℕ}
    (hm : Fintype.card I / 2 ≤ m) :
    (nontrivialSubsetsCardLe I m).inf'
        (nontrivialSubsetsCardLe_nonempty hd (by omega)) (distToFact π P) =
      (nontrivialSubsets I).inf' (nontrivialSubsets_nonempty hd) (distToFact π P) := by
  have hm1 : 1 ≤ m := by omega
  let hne_c := nontrivialSubsetsCardLe_nonempty (I := I) hd hm1
  let hne_u := nontrivialSubsets_nonempty (I := I) hd
  apply le_antisymm
  · refine Finset.le_inf' hne_u _ fun S hS ↦ ?_
    rcases mem_nontrivialSubsets_iff.mp hS with ⟨hSne, hSnuniv⟩
    have hsum : S.card + (Finset.univ \ S).card = Fintype.card I := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
      exact Nat.add_sub_of_le S.card_le_univ
    by_cases hcard : S.card ≤ m
    · exact Finset.inf'_le _ (mem_nontrivialSubsetsCardLe_iff.mpr ⟨hSne, hSnuniv, hcard⟩)
    · have hc_card : (Finset.univ \ S).card ≤ m := by omega
      have hc_ne : (Finset.univ \ S).Nonempty :=
        Finset.sdiff_nonempty.mpr fun hsub ↦
          hSnuniv (Finset.Subset.antisymm (Finset.subset_univ S) hsub)
      have hc_nuniv : Finset.univ \ S ≠ Finset.univ := by
        obtain ⟨x, hx⟩ := hSne
        intro heq
        have hx' : x ∈ Finset.univ \ S := heq.symm ▸ Finset.mem_univ x
        exact (Finset.mem_sdiff.mp hx').2 hx
      have hc_mem : Finset.univ \ S ∈ nontrivialSubsetsCardLe I m :=
        mem_nontrivialSubsetsCardLe_iff.mpr ⟨hc_ne, hc_nuniv, hc_card⟩
      simpa only [distToFact_compl hπ hP S] using Finset.inf'_le (distToFact π P) hc_mem
  · exact Finset.inf'_mono (distToFact π P) (nontrivialSubsetsCardLe_subset m) hne_c

end SymmetryAndMinimization

/-! ### 2. Symmetric Local Search and Distorted Greedy Subset Maximization of `distToFact` -/

noncomputable section SubsetMaximization

variable {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

/-- By complement symmetry, `max (distToFact π P S_ls) (distToFact π P (Finset.univ \ S_ls))`
simplifies directly to `distToFact π P S_ls`. -/
theorem distToFact_max_localSearchRun_compl [Nonempty I] {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) {P : Matrix (CoordSpace X) (CoordSpace X) ℝ}
    (hP : IsStochasticMatrix P) (ε : ℝ) :
    let S_ls := localSearchRun (distToFact π P) Finset.univ Finset.univ_nonempty ε
    max (distToFact π P S_ls) (distToFact π P (Finset.univ \ S_ls)) =
      distToFact π P S_ls :=
  (isSymmetricOn_distToFact hπ hP).max_self_sdiff (localSearchRun_subset _ _ _ _)

/-- Unconstrained $(\frac{1}{2} - \frac{\varepsilon}{|I|})$ symmetric local search approximation
guarantee for `distToFact π P` under product-form `π`. -/
theorem distToFact_localSearchRun_bound [Nonempty I] {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) (hprod : IsProductProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    {ε : ℝ} (hε : 0 < ε) (OPT : Finset I) :
    let S_ls := localSearchRun (distToFact π P) Finset.univ Finset.univ_nonempty ε
    (1 / 2 - ε / (Fintype.card I : ℝ)) * distToFact π P OPT ≤ distToFact π P S_ls := by
  intro S_ls
  have hbd := localSearchRun_symm_approx_bound (f := distToFact π P)
    (U := Finset.univ) Finset.univ_nonempty
    (isSubmodular_distToFact_of_isProductProbDist hπ hprod hP)
    (isSymmetricOn_distToFact hπ hP)
    (fun A _ ↦ distToFact_nonneg hπ hP A) hε (Finset.subset_univ OPT)
  simpa only [Finset.card_univ] using hbd

/-- Powerset-supremum $(\frac{1}{2} - \frac{\varepsilon}{|I|})$ symmetric local search guarantee
for `distToFact π P`. -/
theorem distToFact_localSearchRun_bound_sup' [Nonempty I] {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) (hprod : IsProductProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    {ε : ℝ} (hε : 0 < ε) :
    let S_ls := localSearchRun (distToFact π P) Finset.univ Finset.univ_nonempty ε
    (1 / 2 - ε / (Fintype.card I : ℝ)) *
        (Finset.univ : Finset I).powerset.sup' (Finset.univ : Finset I).powerset_nonempty
          (distToFact π P) ≤
      distToFact π P S_ls := by
  intro S_ls
  have hbd := localSearchRun_symm_approx_bound_sup' (f := distToFact π P)
    (U := Finset.univ) Finset.univ_nonempty
    (isSubmodular_distToFact_of_isProductProbDist hπ hprod hP)
    (isSymmetricOn_distToFact hπ hP)
    (fun A _ ↦ distToFact_nonneg hπ hP A) hε
  simpa only [Finset.card_univ] using hbd

/-- Boundary decrement of `distToFact π P` at `Finset.univ`:
`distToFact π P (Finset.univ.erase e) - distToFact π P Finset.univ = distToFact π P {e}`. -/
theorem distToFact_erase_univ_sub {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P) (e : I) :
    distToFact π P (Finset.univ.erase e) - distToFact π P Finset.univ =
      distToFact π P {e} := by
  rw [Finset.erase_eq, distToFact_compl hπ hP {e}, distToFact_univ hπ hP, sub_zero]

/-- Monotonized distance-to-factorizability objective
$g(S) = D(P \Vert P^{(S)} \otimes P^{(-S)}) + \sum_{e \in S} D(P \Vert P^{(e)} \otimes P^{(-e)})$.
-/
def distToFactMonotonize (π : CoordSpace X → ℝ)
    (P : Matrix (CoordSpace X) (CoordSpace X) ℝ) (S : Finset I) : ℝ :=
  distToFact π P S + ∑ e ∈ S, distToFact π P {e}

lemma distToFactMonotonize_def (π : CoordSpace X → ℝ)
    (P : Matrix (CoordSpace X) (CoordSpace X) ℝ) :
    distToFactMonotonize π P = fun S ↦ distToFact π P S + ∑ e ∈ S, distToFact π P {e} := by rfl

@[simp, grind =] lemma distToFactMonotonize_apply (π : CoordSpace X → ℝ)
    (P : Matrix (CoordSpace X) (CoordSpace X) ℝ) (S : Finset I) :
    distToFactMonotonize π P S = distToFact π P S + ∑ e ∈ S, distToFact π P {e} := by rfl

/-- `distToFactMonotonize` vanishes on `∅`. -/
@[grind =] theorem distToFactMonotonize_empty {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) {P : Matrix (CoordSpace X) (CoordSpace X) ℝ}
    (hP : IsStochasticMatrix P) : distToFactMonotonize π P ∅ = 0 := by
  simp [distToFact_empty hπ hP]

/-- `korteVygenMonotonize (distToFact π P) 0 Finset.univ` equals `distToFactMonotonize π P`. -/
theorem korteVygenMonotonize_distToFact_zero_eq {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) {P : Matrix (CoordSpace X) (CoordSpace X) ℝ}
    (hP : IsStochasticMatrix P) (S : Finset I) :
    korteVygenMonotonize (distToFact π P) 0 Finset.univ S = distToFactMonotonize π P S := by
  rw [korteVygenMonotonize_def, sub_zero, distToFactMonotonize_apply]
  congr 1
  exact Finset.sum_congr rfl fun e _ ↦ distToFact_erase_univ_sub hπ hP e

/-- `posPartMonotonizeWeight (distToFact π P) Finset.univ e` equals `distToFact π P {e}`. -/
theorem posPartMonotonizeWeight_distToFact_eq {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) {P : Matrix (CoordSpace X) (CoordSpace X) ℝ}
    (hP : IsStochasticMatrix P) (e : I) :
    posPartMonotonizeWeight (distToFact π P) Finset.univ e = distToFact π P {e} := by
  rw [posPartMonotonizeWeight_def, distToFact_erase_univ_sub hπ hP e,
    max_eq_right (distToFact_nonneg hπ hP {e})]

/-- `posPartMonotonize (distToFact π P) Finset.univ` equals `distToFactMonotonize π P`. -/
theorem posPartMonotonize_distToFact_eq {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) {P : Matrix (CoordSpace X) (CoordSpace X) ℝ}
    (hP : IsStochasticMatrix P) (S : Finset I) :
    posPartMonotonize (distToFact π P) Finset.univ S = distToFactMonotonize π P S := by
  rw [posPartMonotonize_def, distToFactMonotonize_apply]
  congr 1
  exact Finset.sum_congr rfl fun e _ ↦ posPartMonotonizeWeight_distToFact_eq hπ hP e

/-- Under product-form `π`, `distToFactMonotonize π P` is globally monotone and submodular on
`Finset I`. -/
theorem monotone_and_isSubmodular_distToFactMonotonize {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) (hprod : IsProductProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P) :
    Monotone (distToFactMonotonize π P) ∧ TauCeti.IsSubmodular (distToFactMonotonize π P) := by
  have heq : distToFactMonotonize π P = korteVygenMonotonize (distToFact π P) 0 Finset.univ :=
    funext fun S ↦ (korteVygenMonotonize_distToFact_zero_eq hπ hP S).symm
  have hf := isSubmodular_distToFact_of_isProductProbDist hπ hprod hP
  rw [heq]
  exact ⟨fun S T hST ↦ monotoneOn_korteVygenMonotonize hf 0 hST (Finset.subset_univ T),
    isSubmodular_korteVygenMonotonize hf 0 Finset.univ⟩

/-- Distorted greedy $(1 - e^{-1})$ guarantee for maximizing `distToFact π P` under cardinality
constraint `m` and product-form `π`. -/
theorem distToFact_distortedGreedy_bound {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) (hprod : IsProductProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    (m : ℕ) {OPT : Finset I} (hcard : OPT.card ≤ m) :
    let w₀ : I → ℝ := fun e ↦ distToFact π P {e}
    let S_m := distortedGreedySet (distToFactMonotonize π P) w₀ Finset.univ m
    S_m.card ≤ m ∧
      (1 - Real.exp (-1)) * distToFactMonotonize π P OPT - modularCost w₀ OPT ≤
        distToFact π P S_m := by
  intro w₀ S_m
  obtain ⟨hmono, hsub⟩ := monotone_and_isSubmodular_distToFactMonotonize hπ hprod hP
  refine ⟨card_distortedGreedySet_le _ _ _ _, ?_⟩
  have hbd := distorted_greedy_bound hsub hmono (distToFactMonotonize_empty hπ hP).symm.le
    (w₀ := w₀) (fun e _ ↦ distToFact_nonneg hπ hP {e}) m (Finset.subset_univ OPT) hcard
  have hrec : distToFactMonotonize π P S_m - modularCost w₀ S_m = distToFact π P S_m := by
    rw [distToFactMonotonize_apply, modularCost_def]; ring
  rwa [hrec] at hbd

/-- Supremum form of `distToFact_distortedGreedy_bound` over all subsets `OPT` with
`OPT.card ≤ m`. -/
theorem distToFact_distortedGreedy_bound_sup' {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) (hprod : IsProductProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P) (m : ℕ) :
    let w₀ : I → ℝ := fun e ↦ distToFact π P {e}
    let S_m := distortedGreedySet (distToFactMonotonize π P) w₀ Finset.univ m
    let feas := (Finset.univ : Finset I).powerset.filter (fun S ↦ S.card ≤ m)
    have hne : feas.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨by simp, by simp⟩⟩
    S_m.card ≤ m ∧
      feas.sup' hne (fun OPT ↦ (1 - Real.exp (-1)) * distToFactMonotonize π P OPT -
          modularCost w₀ OPT) ≤
        distToFact π P S_m := by
  intro w₀ S_m feas hne
  refine ⟨card_distortedGreedySet_le _ _ _ _, Finset.sup'_le hne _ fun OPT hOPT ↦ ?_⟩
  exact (distToFact_distortedGreedy_bound hπ hprod hP m (Finset.mem_filter.mp hOPT).2).2

end SubsetMaximization

/-! ### 3. $k$-Submodular Maximization of Tensorized Distance to Factorizability -/

noncomputable section KSubpartitionMaximization

variable {k : ℕ} {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

/-- Coordinate marginal gain formula for `kDistToFact π P` at an unassigned coordinate
`e ∉ S.supp`:
$\Delta_{e,i} f(\mathbf{S}) = (H(P^{(S_i \cup \{e\})}) - H(P^{(S_i)})) +
(H(P^{(I \setminus (\mathrm{supp}(\mathbf{S}) \cup \{e\}))}) -
H(P^{(I \setminus \mathrm{supp}(\mathbf{S}))}))$. -/
theorem kMarginalGain_kDistToFact_of_notMem_supp {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) {P : Matrix (CoordSpace X) (CoordSpace X) ℝ}
    (hP : IsStochasticMatrix P) {S : KSubpartition k I} (i : Fin k) {e : I}
    (heS : e ∉ S.supp) :
    kMarginalGain (kDistToFact π P) i e S =
      (keepInEntropyRate π P (insert e (S.parts i)) - keepInEntropyRate π P (S.parts i)) +
        (keepInEntropyRate π P (Finset.univ \ insert e S.supp) -
          keepInEntropyRate π P (Finset.univ \ S.supp)) := by
  rw [kMarginalGain_def, kDistToFact_eq_entropyRate hπ hP (S.assign i e),
    kDistToFact_eq_entropyRate hπ hP S, KSubpartition.supp_assign]
  have hparts : (∑ j : Fin k, keepInEntropyRate π P ((S.assign i e).parts j)) -
      (∑ j : Fin k, keepInEntropyRate π P (S.parts j)) =
      keepInEntropyRate π P (insert e (S.parts i)) - keepInEntropyRate π P (S.parts i) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · rw [S.assign_parts_self]
    · intro j _ hji; rw [S.assign_parts_of_notMem_supp i heS j]; simp [hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  linarith

/-- Orthant submodularity of `kDistToFact π P` under product-form `π`, proved via the two-bracket
submodular marginal-return decomposition on $S_i \subseteq T_i$ and
$I \setminus (\mathrm{supp}(\mathbf{T}) \cup \{e\}) \subseteq
I \setminus (\mathrm{supp}(\mathbf{S}) \cup \{e\})$. -/
theorem isOrthantSubmodular_kDistToFact_of_isProductProbDist {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) (hprod : IsProductProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P) :
    IsOrthantSubmodular (kDistToFact (k := k) π P) := by
  intro S T hST i e heT
  have heS : e ∉ S.supp := fun h ↦ heT (KSubpartition.supp_mono hST h)
  have hf := isSubmodular_keepInEntropyRate_of_isProductProbDist hπ hprod hP
  rw [kMarginalGain_kDistToFact_of_notMem_supp hπ hP i heT,
    kMarginalGain_kDistToFact_of_notMem_supp hπ hP i heS]
  have h1 : keepInEntropyRate π P (insert e (T.parts i)) - keepInEntropyRate π P (T.parts i) ≤
      keepInEntropyRate π P (insert e (S.parts i)) - keepInEntropyRate π P (S.parts i) := by
    simpa only [marginalReturn_def] using
      hf.marginalReturn_le_of_subset (hST i) (fun h ↦ heT (T.subset_supp i h))
  let A : Finset I := Finset.univ \ insert e T.supp
  let B : Finset I := Finset.univ \ insert e S.supp
  have hAB : A ⊆ B := Finset.sdiff_subset_sdiff Subset.rfl
    (Finset.insert_subset_insert e (KSubpartition.supp_mono hST))
  have heB : e ∉ B := fun h ↦ (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self e S.supp)
  have hinsA : insert e A = Finset.univ \ T.supp := by
    ext x; simp only [A, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_univ, true_and]
    by_cases hxe : x = e <;> simp [hxe, heT]
  have hinsB : insert e B = Finset.univ \ S.supp := by
    ext x; simp only [B, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_univ, true_and]
    by_cases hxe : x = e <;> simp [hxe, heS]
  have h2 : keepInEntropyRate π P (Finset.univ \ S.supp) - keepInEntropyRate π P B ≤
      keepInEntropyRate π P (Finset.univ \ T.supp) - keepInEntropyRate π P A := by
    simpa only [marginalReturn_def, hinsA, hinsB] using hf.marginalReturn_le_of_subset hAB heB
  linarith

/-- Whenever `2 ≤ k` and some coordinate `e` has strictly positive singleton distance to
factorizability `0 < distToFact π P {e}`, `kDistToFact π P` is neither pairwise monotone nor
$k$-submodular. -/
theorem not_isPairwiseMonotone_and_not_isKSubmodular_kDistToFact (hk : 2 ≤ k)
    {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    {e : I} (he_pos : 0 < distToFact π P {e}) :
    ¬ IsPairwiseMonotone (kDistToFact (k := k) π P) ∧
      ¬ IsKSubmodular (kDistToFact (k := k) π P) := by
  have hnot_pm : ¬ IsPairwiseMonotone (kDistToFact (k := k) π P) := by
    intro hpm
    let i₀ : Fin k := ⟨0, by omega⟩
    let i₁ : Fin k := ⟨1, by omega⟩
    have hi01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
    let S : KSubpartition k I :=
      { parts := fun l ↦ if l = i₀ then Finset.univ.erase e else ∅
        pairwise_disjoint := fun l₁ l₂ hl ↦ by
          change Disjoint _ _; dsimp only; split_ifs with h1 h2
          · exact absurd (h1.trans h2.symm) hl
          · exact Finset.disjoint_empty_right _
          · exact Finset.disjoint_empty_left _
          · exact Finset.disjoint_empty_left _ }
    have hsupp : S.supp = Finset.univ.erase e := by
      ext x; simp only [KSubpartition.mem_supp_iff, S]
      refine ⟨fun ⟨l, hl⟩ ↦ ?_, fun hx ↦ ⟨i₀, by simp [hx]⟩⟩
      split_ifs at hl with hli
      · exact hl
      · exact absurd hl (Finset.notMem_empty x)
    have heS : e ∉ S.supp := by rw [hsupp]; exact Finset.notMem_erase e Finset.univ
    have hcompl_S : Finset.univ \ S.supp = {e} := by
      rw [hsupp]; ext x; simp
    have hval_S : kDistToFact π P S = distToFact π P {e} := by
      rw [kDistToFact_eq_entropyRate hπ hP S, hcompl_S, Finset.sum_eq_single i₀]
      · simp only [S, ↓reduceIte, Finset.erase_eq]
        rw [distToFact_eq_entropyRate hπ hP {e}]; ring
      · intro l _ hl; simp [S, hl, keepInEntropyRate_empty hπ hP]
      · intro hi; exact absurd (Finset.mem_univ i₀) hi
    have hval_i₀ : kDistToFact π P (S.assign i₀ e) = 0 := by
      have hsupp0 : (S.assign i₀ e).supp = Finset.univ := by
        rw [KSubpartition.supp_assign, hsupp, Finset.insert_erase (Finset.mem_univ e)]
      rw [kDistToFact_eq_entropyRate hπ hP (S.assign i₀ e), hsupp0, Finset.sdiff_self,
        keepInEntropyRate_empty hπ hP, Finset.sum_eq_single i₀]
      · rw [S.assign_parts_self]
        simp only [S, ↓reduceIte, Finset.insert_erase (Finset.mem_univ e)]
        rw [keepInEntropyRate_univ hπ P]; ring
      · intro l _ hl
        rw [S.assign_parts_of_notMem_supp i₀ heS l]; simp [S, hl, keepInEntropyRate_empty hπ hP]
      · intro hi; exact absurd (Finset.mem_univ i₀) hi
    have hval_i₁ : kDistToFact π P (S.assign i₁ e) = distToFact π P {e} := by
      have hsupp1 : (S.assign i₁ e).supp = Finset.univ := by
        rw [KSubpartition.supp_assign, hsupp, Finset.insert_erase (Finset.mem_univ e)]
      rw [kDistToFact_eq_entropyRate hπ hP (S.assign i₁ e), hsupp1, Finset.sdiff_self,
        keepInEntropyRate_empty hπ hP,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
        Finset.sum_eq_single i₁]
      · rw [S.assign_parts_of_notMem_supp i₁ heS i₀, S.assign_parts_self]
        simp only [S, hi01, ↓reduceIte, hi01.symm, Finset.insert_empty, Finset.erase_eq]
        rw [distToFact_eq_entropyRate hπ hP {e}]; ring
      · intro l hl hli₁
        have hli₀ : l ≠ i₀ := Finset.ne_of_mem_erase hl
        rw [S.assign_parts_of_notMem_supp i₁ heS l]
        simp [S, hli₀, hli₁, keepInEntropyRate_empty hπ hP]
      · intro hm; exact absurd (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i₁⟩) hm
    have hgain := hpm S hi01 heS
    rw [kMarginalGain_def, kMarginalGain_def, hval_i₀, hval_i₁, hval_S] at hgain
    linarith
  exact ⟨hnot_pm, fun hks ↦ hnot_pm hks.isPairwiseMonotone⟩

/-- Concrete instance on `coupledFlipMatrix 2 (1 / 2)` (`d = 2, k = 2`): even under the uniform
product-form stationary distribution `uniformBoolCubeDist 2`, `kDistToFact` fails to be pairwise
monotone and fails to be $2$-submodular. -/
theorem not_isPairwiseMonotone_and_not_isKSubmodular_kDistToFact_coupledFlip :
    let π := uniformBoolCubeDist 2
    let P := coupledFlipMatrix 2 (1 / 2)
    IsFullSupportProbDist π ∧
      IsProductProbDist π ∧
      IsStochasticMatrix P ∧
      IsStationaryMeasure P π ∧
      IsOrthantSubmodular (kDistToFact (k := 2) π P) ∧
      ¬ IsPairwiseMonotone (kDistToFact (k := 2) π P) ∧
      ¬ IsKSubmodular (kDistToFact (k := 2) π P) := by
  intro π P
  have hπ := isFullSupportProbDist_uniformBoolCubeDist 2
  have hprod := isProductProbDist_uniformBoolCubeDist 2
  have hP := isStochasticMatrix_coupledFlipMatrix 2 (p := (1 / 2 : ℝ)) (by norm_num)
  have hpos : 0 < distToFact π P ({0} : Finset (Fin 2)) :=
    distToFact_coupledFlipMatrix_pos (d := 2) (p := (1 / 2 : ℝ)) (by simp) (by simp) (by norm_num)
  obtain ⟨hnpm, hnks⟩ := not_isPairwiseMonotone_and_not_isKSubmodular_kDistToFact
    (k := 2) (by omega) hπ hP hpos
  exact ⟨hπ, hprod, hP, isStationaryMeasure_coupledFlipMatrix 2 (1 / 2),
    isOrthantSubmodular_kDistToFact_of_isProductProbDist hπ hprod hP, hnpm, hnks⟩

omit [Fintype I] in
private lemma supp_eraseAt_of_mem {V : KSubpartition k I} {i : Fin k} {e : I}
    (he : e ∈ V.parts i) : (V.eraseAt i e).supp = V.supp.erase e := by
  ext x; simp only [KSubpartition.mem_supp_iff, Finset.mem_erase]
  constructor
  · rintro ⟨j, hj⟩
    by_cases hji : j = i
    · rw [hji, V.eraseAt_parts_self] at hj
      exact ⟨(Finset.mem_erase.mp hj).1, i, (Finset.mem_erase.mp hj).2⟩
    · rw [V.eraseAt_parts_ne e hji] at hj
      exact ⟨fun hxe ↦ V.notMem_parts_of_mem_of_ne (Ne.symm hji) he (hxe ▸ hj), j, hj⟩
  · rintro ⟨hxe, j, hj⟩
    refine ⟨j, ?_⟩
    by_cases hji : j = i
    · rw [hji, V.eraseAt_parts_self]; exact Finset.mem_erase.mpr ⟨hxe, hji ▸ hj⟩
    · rwa [V.eraseAt_parts_ne e hji]

/-- Entropy-rate form of the block-erasure decrement of `kDistToFact π P` for $e \in V_i$. -/
theorem kDistToFact_eraseAt_sub_eq_entropyRate {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) {P : Matrix (CoordSpace X) (CoordSpace X) ℝ}
    (hP : IsStochasticMatrix P) {V : KSubpartition k I} {i : Fin k} {e : I}
    (he : e ∈ V.parts i) :
    kDistToFact π P (V.eraseAt i e) - kDistToFact π P V =
      keepInEntropyRate π P (V.parts i \ {e}) +
        keepInEntropyRate π P (insert e (Finset.univ \ V.supp)) -
        keepInEntropyRate π P (V.parts i) -
        keepInEntropyRate π P (Finset.univ \ V.supp) := by
  rw [kDistToFact_eq_entropyRate hπ hP (V.eraseAt i e), kDistToFact_eq_entropyRate hπ hP V,
    supp_eraseAt_of_mem he]
  have hcompl : Finset.univ \ (V.supp.erase e) = insert e (Finset.univ \ V.supp) := by
    have he_supp : e ∈ V.supp := V.subset_supp i he
    ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_erase,
      Finset.mem_insert]
    tauto
  have hparts : (∑ j : Fin k, keepInEntropyRate π P ((V.eraseAt i e).parts j)) -
      (∑ j : Fin k, keepInEntropyRate π P (V.parts j)) =
      keepInEntropyRate π P (V.parts i \ {e}) - keepInEntropyRate π P (V.parts i) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · rw [V.eraseAt_parts_self, Finset.erase_eq]
    · intro j _ hji; rw [V.eraseAt_parts_ne e hji, sub_self]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hcompl]; linarith

/-- Disjoint-pair KL divergence form of the block-erasure decrement of `kDistToFact π P` for
$e \in V_i$:
$f(\mathbf{V}_{-e,i}) - f(\mathbf{V}) =
D(P^{(V_i)} \Vert P^{(V_i \setminus \{e\})} \otimes P^{(e)}) -
D(P^{((I \setminus \mathrm{supp}(\mathbf{V})) \cup \{e\})} \Vert
P^{(I \setminus \mathrm{supp}(\mathbf{V}))} \otimes P^{(e)})$. -/
theorem kDistToFact_eraseAt_sub {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) {P : Matrix (CoordSpace X) (CoordSpace X) ℝ}
    (hP : IsStochasticMatrix P) {V : KSubpartition k I} {i : Fin k} {e : I}
    (he : e ∈ V.parts i) :
    kDistToFact π P (V.eraseAt i e) - kDistToFact π P V =
      disjointPairFact π P (V.parts i \ {e}) {e} -
        disjointPairFact π P (Finset.univ \ V.supp) {e} := by
  have hd1 : Disjoint (V.parts i \ {e}) ({e} : Finset I) :=
    Finset.disjoint_singleton_right.mpr fun h ↦
      (Finset.mem_sdiff.mp h).2 (Finset.mem_singleton_self e)
  have hu1 : (V.parts i \ {e}) ∪ {e} = V.parts i :=
    Finset.sdiff_union_of_subset (Finset.singleton_subset_iff.mpr he)
  have hd2 : Disjoint (Finset.univ \ V.supp) ({e} : Finset I) :=
    Finset.disjoint_singleton_right.mpr fun h ↦
      (Finset.mem_sdiff.mp h).2 (V.subset_supp i he)
  have hu2 : (Finset.univ \ V.supp) ∪ {e} = insert e (Finset.univ \ V.supp) := by
    rw [Finset.union_comm, Finset.singleton_union]
  rw [kDistToFact_eraseAt_sub_eq_entropyRate hπ hP he,
    disjointPairFact_eq_entropyRate hπ hP hd1, hu1,
    disjointPairFact_eq_entropyRate hπ hP hd2, hu2]
  ring

/-- Block-erasure decrement lower bound for `kDistToFact π P` at $e \in V_i$:
$-(H(P^{(I \setminus \mathrm{supp}(\mathbf{V}))}) + H(P^{(e)})) \le
f(\mathbf{V}_{-e,i}) - f(\mathbf{V})$. -/
theorem neg_keepInEntropyRate_add_le_kDistToFact_eraseAt_sub {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) {P : Matrix (CoordSpace X) (CoordSpace X) ℝ}
    (hP : IsStochasticMatrix P) {V : KSubpartition k I} {i : Fin k} {e : I}
    (he : e ∈ V.parts i) :
    -(keepInEntropyRate π P (Finset.univ \ V.supp) + keepInEntropyRate π P {e}) ≤
      kDistToFact π P (V.eraseAt i e) - kDistToFact π P V := by
  have hd1 : Disjoint (V.parts i \ {e}) ({e} : Finset I) :=
    Finset.disjoint_singleton_right.mpr fun h ↦
      (Finset.mem_sdiff.mp h).2 (Finset.mem_singleton_self e)
  have hd2 : Disjoint (Finset.univ \ V.supp) ({e} : Finset I) :=
    Finset.disjoint_singleton_right.mpr fun h ↦
      (Finset.mem_sdiff.mp h).2 (V.subset_supp i he)
  rw [kDistToFact_eraseAt_sub hπ hP he, disjointPairFact_eq_entropyRate hπ hP hd2]
  linarith [disjointPairFact_nonneg hπ hP hd1,
    keepInEntropyRate_nonneg hπ hP ((Finset.univ \ V.supp) ∪ {e})]

/-- Explicit disjoint-pair KL formula for `shiftedOrthantWeight (kDistToFact π P) V β i e` at
$e \in V_i$. -/
theorem shiftedOrthantWeight_kDistToFact_eq {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) {P : Matrix (CoordSpace X) (CoordSpace X) ℝ}
    (hP : IsStochasticMatrix P) {V : KSubpartition k I} (β : ℝ) {i : Fin k} {e : I}
    (he : e ∈ V.parts i) :
    shiftedOrthantWeight (kDistToFact π P) V β i e =
      -β + (disjointPairFact π P (V.parts i \ {e}) {e} -
        disjointPairFact π P (Finset.univ \ V.supp) {e}) := by
  rw [shiftedOrthantWeight_def, kDistToFact_eraseAt_sub hπ hP he]

private lemma beta_le_kDistToFact_eraseAt_sub {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) {P : Matrix (CoordSpace X) (CoordSpace X) ℝ}
    (hP : IsStochasticMatrix P) {V : KSubpartition k I} {β : ℝ}
    (hβ : β ≤ -∑ l : Fin k, ∑ x ∈ V.parts l,
      (keepInEntropyRate π P (Finset.univ \ V.supp) + keepInEntropyRate π P {x}))
    {i : Fin k} {e : I} (he : e ∈ V.parts i) :
    β ≤ kDistToFact π P (V.eraseAt i e) - kDistToFact π P V := by
  have hnn : ∀ x : I,
      0 ≤ keepInEntropyRate π P (Finset.univ \ V.supp) + keepInEntropyRate π P {x} :=
    fun x ↦ add_nonneg (keepInEntropyRate_nonneg hπ hP _) (keepInEntropyRate_nonneg hπ hP _)
  have h1 := Finset.single_le_sum (fun x _ ↦ hnn x) he
  have h2 := Finset.single_le_sum
    (f := fun l : Fin k ↦ ∑ x ∈ V.parts l,
      (keepInEntropyRate π P (Finset.univ \ V.supp) + keepInEntropyRate π P {x}))
    (fun l _ ↦ Finset.sum_nonneg fun x _ ↦ hnn x) (Finset.mem_univ i)
  linarith [neg_keepInEntropyRate_add_le_kDistToFact_eraseAt_sub hπ hP he]

/-- Nonnegativity of `shiftedOrthantWeight (kDistToFact π P) V β i e` for $e \in V_i$ whenever
$\beta \le -\sum_{l=1}^k \sum_{x \in V_l}
(H(P^{(I \setminus \mathrm{supp}(\mathbf{V}))}) + H(P^{(x)}))$. -/
theorem shiftedOrthantWeight_kDistToFact_nonneg {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) {P : Matrix (CoordSpace X) (CoordSpace X) ℝ}
    (hP : IsStochasticMatrix P) {V : KSubpartition k I} {β : ℝ}
    (hβ : β ≤ -∑ l : Fin k, ∑ x ∈ V.parts l,
      (keepInEntropyRate π P (Finset.univ \ V.supp) + keepInEntropyRate π P {x}))
    {i : Fin k} {e : I} (he : e ∈ V.parts i) :
    0 ≤ shiftedOrthantWeight (kDistToFact π P) V β i e :=
  shiftedOrthantWeight_nonneg_of_le (beta_le_kDistToFact_eraseAt_sub hπ hP hβ he)

/-- Shifted orthant-monotonized generalized distorted greedy $(1 - e^{-1})$ guarantee for
`kDistToFact π P` under product-form `π` and
$\beta \le -\sum_{i=1}^k \sum_{e \in V_i}
(H(P^{(I \setminus \mathrm{supp}(\mathbf{V}))}) + H(P^{(e)}))$. -/
theorem kDistToFact_shiftedOrthantMonotonize_genDistortedGreedy_bound
    {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π) (hprod : IsProductProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    {V OPT : KSubpartition k I} {β : ℝ}
    (hβ : β ≤ -∑ i : Fin k, ∑ e ∈ V.parts i,
      (keepInEntropyRate π P (Finset.univ \ V.supp) + keepInEntropyRate π P {e}))
    (m : ℕ) (hOPTV : OPT ≤ V) (hcard : OPT.supp.card ≤ m) :
    let g := shiftedOrthantMonotonize (kDistToFact π P) V β
    let w := shiftedOrthantWeight (kDistToFact π P) V β
    let S_m := genDistortedGreedySet g w V m
    S_m ≤ V ∧ S_m.supp.card ≤ m ∧
      (1 - Real.exp (-1)) * g OPT - kModularCost w OPT ≤ kDistToFact π P S_m := by
  have hsum_nn : 0 ≤ ∑ i : Fin k, ∑ e ∈ V.parts i,
      (keepInEntropyRate π P (Finset.univ \ V.supp) + keepInEntropyRate π P {e}) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun e _ ↦
      add_nonneg (keepInEntropyRate_nonneg hπ hP _) (keepInEntropyRate_nonneg hπ hP _)
  exact shiftedOrthantMonotonize_gen_distorted_greedy_bound
    (isOrthantSubmodular_kDistToFact_of_isProductProbDist hπ hprod hP)
    (kDistToFact_bot hπ hP).symm.le (by linarith)
    (fun i e he ↦ beta_le_kDistToFact_eraseAt_sub hπ hP hβ he) m hOPTV hcard

/-- Supremum form of `kDistToFact_shiftedOrthantMonotonize_genDistortedGreedy_bound` over all
`OPT ≤ V` with `OPT.supp.card ≤ m`. -/
theorem kDistToFact_shiftedOrthantMonotonize_genDistortedGreedy_bound_sup'
    {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π) (hprod : IsProductProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    (V : KSubpartition k I) {β : ℝ}
    (hβ : β ≤ -∑ i : Fin k, ∑ e ∈ V.parts i,
      (keepInEntropyRate π P (Finset.univ \ V.supp) + keepInEntropyRate π P {e})) (m : ℕ) :
    let g := shiftedOrthantMonotonize (kDistToFact π P) V β
    let w := shiftedOrthantWeight (kDistToFact π P) V β
    let S_m := genDistortedGreedySet g w V m
    let feas := V.belowFinset.filter (fun S ↦ S.supp.card ≤ m)
    have hne : feas.Nonempty := ⟨⊥, Finset.mem_filter.mpr ⟨by simp [bot_le], by simp⟩⟩
    S_m ≤ V ∧ S_m.supp.card ≤ m ∧
      feas.sup' hne (fun OPT ↦ (1 - Real.exp (-1)) * g OPT - kModularCost w OPT) ≤
        kDistToFact π P S_m := by
  intro g w S_m feas hne
  refine ⟨genDistortedGreedySet_le _ _ _ _, card_supp_genDistortedGreedySet_le _ _ _ _,
    Finset.sup'_le hne _ fun OPT hOPT ↦ ?_⟩
  rcases Finset.mem_filter.mp hOPT with ⟨hbelow, hcard⟩
  exact (kDistToFact_shiftedOrthantMonotonize_genDistortedGreedy_bound hπ hprod hP hβ m
    (KSubpartition.mem_belowFinset_iff.mp hbelow) hcard).2.2

/-- Parameter-free positive-part orthant-monotonized generalized distorted greedy $(1 - e^{-1})$
guarantee for `kDistToFact π P` under product-form `π`. -/
theorem kDistToFact_posPartOrthantMonotonize_genDistortedGreedy_bound
    {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π) (hprod : IsProductProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    {V OPT : KSubpartition k I} (m : ℕ) (hOPTV : OPT ≤ V) (hcard : OPT.supp.card ≤ m) :
    let g := posPartOrthantMonotonize (kDistToFact π P) V
    let w := posPartOrthantWeight (kDistToFact π P) V
    let S_m := genDistortedGreedySet g w V m
    S_m ≤ V ∧ S_m.supp.card ≤ m ∧
      (1 - Real.exp (-1)) * g OPT - kModularCost w OPT ≤ kDistToFact π P S_m :=
  posPartOrthantMonotonize_gen_distorted_greedy_bound
    (isOrthantSubmodular_kDistToFact_of_isProductProbDist hπ hprod hP)
    (kDistToFact_bot hπ hP).symm.le m hOPTV hcard

/-- Trajectory-level reduction at $k = 1$ and $V = \mathrm{finOneOrderIso}^{-1}(\mathrm{univ})$:
when each positive distorted marginal gain has a unique maximizer, the generalized
positive-part-monotonized `kDistToFact` trajectory recovers the subset `distToFact` distorted
greedy output. -/
theorem kDistToFact_fin_one_set_eq_of_unique {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) {P : Matrix (CoordSpace X) (CoordSpace X) ℝ}
    (hP : IsStochasticMatrix P) (m : ℕ)
    (huniq : ∀ i < m,
      let w₀ : I → ℝ := fun e ↦ distToFact π P {e}
      let S := distortedGreedySeq (distToFactMonotonize π P) w₀ Finset.univ m i
      ∀ e₁ ∈ Finset.univ \ S, ∀ e₂ ∈ Finset.univ \ S,
        0 < distortedRawGain (distToFactMonotonize π P) w₀ m i S e₁ →
        distortedRawGain (distToFactMonotonize π P) w₀ m i S e₁ =
          distortedRawGain (distToFactMonotonize π P) w₀ m i S e₂ → e₁ = e₂) :
    let V : KSubpartition 1 I := KSubpartition.finOneOrderIso.symm Finset.univ
    KSubpartition.finOneOrderIso
      (genDistortedGreedySet (posPartOrthantMonotonize (kDistToFact (k := 1) π P) V)
        (posPartOrthantWeight (kDistToFact (k := 1) π P) V) V m) =
      distortedGreedySet (distToFactMonotonize π P) (fun e ↦ distToFact π P {e})
        Finset.univ m := by
  intro V
  have hw : posPartOrthantWeight (kDistToFact (k := 1) π P) V =
      fun _ e ↦ distToFact π P {e} := by
    ext j e
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    have her : V.eraseAt 0 e = KSubpartition.finOneOrderIso.symm (Finset.univ.erase e) := by
      ext l x; rw [Subsingleton.elim l 0, V.eraseAt_parts_self]; rfl
    rw [posPartOrthantWeight_def, her, kDistToFact_fin_one, kDistToFact_fin_one,
      distToFact_erase_univ_sub hπ hP e, max_eq_right (distToFact_nonneg hπ hP {e})]
  have hg : posPartOrthantMonotonize (kDistToFact (k := 1) π P) V =
      distToFactMonotonize π P ∘ KSubpartition.finOneOrderIso := by
    ext S
    have hS : S = KSubpartition.finOneOrderIso.symm (KSubpartition.finOneOrderIso S) :=
      (KSubpartition.finOneOrderIso.symm_apply_apply S).symm
    conv_lhs =>
      rw [posPartOrthantMonotonize_def, hw, Fin.sum_univ_one]
      arg 1
      rw [hS, kDistToFact_fin_one]
    simp [distToFactMonotonize_apply, KSubpartition.finOneOrderIso_apply]
  rw [hg, hw]
  exact finOneOrderIso_genDistortedGreedySet_eq_of_unique _ _ Finset.univ m huniq

end KSubpartitionMaximization

/-! ### 4. Distance to Factorizability over a Fixed Set and Batch Greedy Maximization -/

noncomputable section FixedSetBatchGreedy

variable {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

/-- Removing $W$ from $S$ leaves `disjointPairFact π P W S` unchanged. -/
theorem disjointPairFact_sdiff_self (π : CoordSpace X → ℝ)
    (P : Matrix (CoordSpace X) (CoordSpace X) ℝ) (W S : Finset I) :
    disjointPairFact π P W (S \ W) = disjointPairFact π P W S := by
  rw [disjointPairFact_eq_of_disjoint π P disjoint_sdiff_self_right, ← disjointPairFact_def]

/-- Under a product-form full-support distribution `π`, `disjointPairFact π P W` is globally
monotone on `Finset I`. -/
theorem monotone_disjointPairFact_of_isProductProbDist {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) (hprod : IsProductProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P) (W : Finset I) :
    Monotone (disjointPairFact π P W) := by
  intro S T hST
  rw [← disjointPairFact_sdiff_self π P W S, ← disjointPairFact_sdiff_self π P W T]
  exact disjointPairFact_mono_of_isProductProbDist hπ hprod hP
    (Finset.sdiff_subset_sdiff hST Subset.rfl) disjoint_sdiff_self_right

/-- Equivalence between `(Finset.univ \ W).powersetCard m` and
$\{S \subseteq I \mid S \cap W = \emptyset \land |S| = m\}$. -/
theorem sdiff_univ_powersetCard_eq (W : Finset I) (m : ℕ) :
    (Finset.univ \ W).powersetCard m =
      Finset.univ.powerset.filter (fun S ↦ Disjoint S W ∧ S.card = m) := by
  ext S
  simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.mem_powerset,
    Finset.subset_univ, true_and, Finset.subset_sdiff]

/-- Batch greedy approximation guarantee for maximizing
$f(S) = D(P^{(W \cup S)} \Vert P^{(W)} \otimes P^{(S)})$ over $U = I \setminus W$ under
product-form `π` when $\sum_{i=0}^{l-1} q_i = m$. -/
theorem disjointPairFact_batchGreedy_bound {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) (hprod : IsProductProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    (W : Finset I) {m l : ℕ} (hm : 1 ≤ m) {q : ℕ → ℕ}
    (hsum : ∑ i ∈ Finset.range l, q i = m) {T : Finset I} (hTW : Disjoint W T)
    (hTm : T.card ≤ m) :
    let U := Finset.univ \ W
    let f := disjointPairFact π P W
    let S_l := batchGreedySet f U q l
    S_l ⊆ U ∧ Disjoint W S_l ∧
      (1 - ∏ i ∈ Finset.range l,
          (1 - (q i : ℝ) * supermodularityRatio f U (q i) * submodularityRatio f U m / m)) *
        f T ≤ f S_l := by
  intro U f S_l
  have hsub : S_l ⊆ U := batchGreedySet_subset f U q l
  have hTU : T ⊆ U := Finset.subset_sdiff.mpr ⟨Finset.subset_univ T, hTW.symm⟩
  refine ⟨hsub, disjoint_sdiff_self_right.mono_right hsub,
    batch_greedy_approx_of_sum_eq (disjointPairFact_empty hπ hP W)
      (monotone_disjointPairFact_of_isProductProbDist hπ hprod hP W) U hm hsum hTU hTm⟩

/-- Exact cardinality-`m` supremum form of `disjointPairFact_batchGreedy_bound` over
`(Finset.univ \ W).powersetCard m` when `1 ≤ m ≤ (Finset.univ \ W).card` and
`∑ i ∈ Finset.range l, q i = m`. -/
theorem disjointPairFact_batchGreedy_bound_sup' {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) (hprod : IsProductProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    (W : Finset I) {m l : ℕ} (hm : 1 ≤ m) (hmU : m ≤ (Finset.univ \ W).card)
    {q : ℕ → ℕ} (hsum : ∑ i ∈ Finset.range l, q i = m) :
    let U := Finset.univ \ W
    let f := disjointPairFact π P W
    let S_l := batchGreedySet f U q l
    S_l ⊆ U ∧ Disjoint W S_l ∧ S_l.card = m ∧
      (1 - ∏ i ∈ Finset.range l,
          (1 - (q i : ℝ) * supermodularityRatio f U (q i) * submodularityRatio f U m / m)) *
        (U.powersetCard m).sup' (Finset.powersetCard_nonempty.mpr hmU) f ≤ f S_l := by
  intro U f S_l
  have hsub : S_l ⊆ U := batchGreedySet_subset f U q l
  obtain ⟨hcard, hbd⟩ := batch_greedy_approx_sup'_of_sum_eq
    (disjointPairFact_empty hπ hP W)
    (monotone_disjointPairFact_of_isProductProbDist hπ hprod hP W) hm hmU hsum
  exact ⟨hsub, disjoint_sdiff_self_right.mono_right hsub, hcard, hbd⟩

end FixedSetBatchGreedy

/-! ### 5. Intended-Domain Joint Non-Vacuity on `coupledFlipMatrix d p` -/

noncomputable section CoupledFlipNonVacuity

/-- For two distinct coordinates `i₀ ≠ i₁`, `disjointPairFact π P {i₀} {i₁}` equals the pair
distance to independence `subsetDistToIndep π P {i₀, i₁}`. -/
theorem disjointPairFact_singleton_eq_subsetDistToIndep_pair {I : Type*} [Fintype I]
    [DecidableEq I] {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    {i₀ i₁ : I} (hne : i₀ ≠ i₁) :
    disjointPairFact π P {i₀} {i₁} = subsetDistToIndep π P {i₀, i₁} := by
  have hdisj : Disjoint ({i₀} : Finset I) {i₁} := Finset.disjoint_singleton.mpr hne
  have hunion : ({i₀} : Finset I) ∪ {i₁} = {i₀, i₁} := by ext x; simp
  rw [disjointPairFact_eq_entropyRate hπ hP hdisj, hunion,
    subsetDistToIndep_eq_sum_keepInEntropyRate_sub hπ hP {i₀, i₁}, Finset.sum_pair hne]

/-- On `coupledFlipMatrix d p` (`2 ≤ d`, `p ∈ Set.Ioo 0 1`), any two distinct singleton
coordinates have strictly positive `disjointPairFact`. -/
theorem disjointPairFact_coupledFlipMatrix_pair_singleton_pos {d : ℕ} {i₀ i₁ : Fin d}
    (hne : i₀ ≠ i₁) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    0 < disjointPairFact (uniformBoolCubeDist d) (coupledFlipMatrix d p) {i₀} {i₁} := by
  rw [disjointPairFact_singleton_eq_subsetDistToIndep_pair
    (isFullSupportProbDist_uniformBoolCubeDist d)
    (isStochasticMatrix_coupledFlipMatrix d (Set.Ioo_subset_Icc_self hp)) hne]
  exact subsetDistToIndep_coupledFlipMatrix_pos (by simp [Finset.card_pair hne]) hp

/-- Intended-domain joint non-vacuity on `coupledFlipMatrix d p` (`3 ≤ d`, `p ∈ Set.Ioo 0 1`):
all standing hypotheses hold jointly with strictly positive nontrivial minimum of `distToFact`
and strictly positive fixed-set `disjointPairFact` on `W = {⟨0, _⟩}`, instantiating the
minimization, distorted greedy, and batch greedy guarantees simultaneously. -/
theorem factorizability_coupledFlipMatrix_joint_nonvacuity {d : ℕ} (hd : 3 ≤ d) {p : ℝ}
    (hp : p ∈ Set.Ioo 0 1) :
    let π := uniformBoolCubeDist d
    let P := coupledFlipMatrix d p
    let i₀ : Fin d := ⟨0, by omega⟩
    let i₁ : Fin d := ⟨1, by omega⟩
    let W : Finset (Fin d) := {i₀}
    let U : Finset (Fin d) := Finset.univ \ W
    have hd2 : 2 ≤ Fintype.card (Fin d) := by simpa using Nat.le_of_succ_le hd
    have h1U : 1 ≤ U.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ W), Finset.card_univ, Fintype.card_fin,
        Finset.card_singleton]; omega
    IsFullSupportProbDist π ∧
      IsProductProbDist π ∧
      IsStochasticMatrix P ∧
      (∀ x y, 0 < P x y) ∧
      IsStationaryMeasure P π ∧
      0 < (nontrivialSubsets (Fin d)).inf' (nontrivialSubsets_nonempty hd2) (distToFact π P) ∧
      0 < disjointPairFact π P W {i₁} ∧
      (batchGreedySet (disjointPairFact π P W) U (fun _ ↦ 1) 1).card = 1 ∧
      (1 - ∏ j ∈ Finset.range 1,
          (1 - ((1 : ℕ) : ℝ) * supermodularityRatio (disjointPairFact π P W) U 1 *
            submodularityRatio (disjointPairFact π P W) U 1 / ((1 : ℕ) : ℝ))) *
        (U.powersetCard 1).sup' (Finset.powersetCard_nonempty.mpr h1U) (disjointPairFact π P W) ≤
        disjointPairFact π P W (batchGreedySet (disjointPairFact π P W) U (fun _ ↦ 1) 1) := by
  intro π P i₀ i₁ W U hd2 h1U
  have hπ := isFullSupportProbDist_uniformBoolCubeDist d
  have hprod := isProductProbDist_uniformBoolCubeDist d
  have hP := isStochasticMatrix_coupledFlipMatrix d (Set.Ioo_subset_Icc_self hp)
  have hinf_pos : 0 < (nontrivialSubsets (Fin d)).inf' (nontrivialSubsets_nonempty hd2)
      (distToFact π P) := by
    rw [Finset.lt_inf'_iff]
    intro S hS
    rcases mem_nontrivialSubsets_iff.mp hS with ⟨hSne, hSnuniv⟩
    have hlt : S.card < d := by
      have hle : S.card ≤ d := S.card_le_univ.trans_eq (Fintype.card_fin d)
      refine lt_of_le_of_ne hle fun heq ↦ hSnuniv ?_
      exact Finset.eq_of_subset_of_card_le (Finset.subset_univ S)
        (by rw [Finset.card_univ, Fintype.card_fin, heq])
    exact distToFact_coupledFlipMatrix_pos hSne.card_pos hlt hp
  have hi01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  obtain ⟨_, _, hcard, hbg⟩ := disjointPairFact_batchGreedy_bound_sup' hπ hprod hP W
    (m := 1) (l := 1) (q := fun _ ↦ 1) (le_refl 1) h1U (by simp)
  exact ⟨hπ, hprod, hP, coupledFlipMatrix_pos d hp,
    isStationaryMeasure_coupledFlipMatrix d p, hinf_pos,
    disjointPairFact_coupledFlipMatrix_pair_singleton_pos hi01 hp, hcard, hbg⟩

end CoupledFlipNonVacuity

end Papers.arxiv_2503_23340
