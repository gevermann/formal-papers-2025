module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivek S Borkar, S Sowmya, Raghavendra
   Tripathi, "Small noise limits of Markov chains and the PageRank", arXiv:2503.05137,
   https://arxiv.org/abs/2503.05137v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_05137.ClosedClasses

import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.MetricSpace.Basic

/-!
# Small-Noise Singular Perturbation Limits for Finite Markov Chains

This module formalizes the singular perturbation and zero-noise PageRank limit theory of Borkar,
Sowmya, and Tripathi (`arXiv:2503.05137v2`):

1. **Perturbed and aggregated transition matrices**: the convex-combination chain
   $P_\varepsilon = (1 - \varepsilon) P + \varepsilon Q$, the absorption-weighted aggregated
   class transition matrix `weightedAggMatrix P D Q`, and the unweighted block-average matrix
   `unweightedAggMatrix D Q`.
2. **Unichainity and irreducibility of $P_\varepsilon$**: whenever `weightedAggMatrix P D Q` is
   unichain, $P_\varepsilon$ is unichain for all $\varepsilon \in (0, 1)$ with unique stationary
   distribution `perturbedStationary`; when `D.transientSet = ∅` and `weightedAggMatrix P D Q`
   is irreducible, $P_\varepsilon$ is irreducible for all $\varepsilon \in (0, 1)$.
3. **General zero-noise limit**: the exact finite-$\varepsilon$ harmonic orthogonality identity
   `perturbedStationary_dot_absorptionProb` and compactness-based convergence
   $\lim_{\varepsilon \downarrow 0} \pi^{(\varepsilon)}(v) = \pi_{\Gamma}(k)\,\pi_k(v)$ for
   $v \in C_k$, $\lim_{\varepsilon \downarrow 0} \pi^{(\varepsilon)}(C_k) = \pi_{\Gamma}(k)$, and
   $\lim_{\varepsilon \downarrow 0} \pi^{(\varepsilon)}(t) = 0$ for transient $t$.
4. **Unweighted block-average conditions and personalized PageRank**: equality
   `weightedAggMatrix P D Q = unweightedAggMatrix D Q` when `D.transientSet = ∅` and either each
   class stationary distribution is uniform or $Q$ has constant class-to-class row sums, together
   with the general personalized PageRank limit for $Q = \mathbf{1}\nu^{\mathsf{T}}$.
5. **Uniform PageRank limit**: irreducibility of $P_\varepsilon$ for
   $Q = \frac{1}{|S|}\mathbf{1}\mathbf{1}^{\mathsf{T}}$, convergence of class masses to
   $\bigl(|C_k| + \sum_{t \in T} h_k(t)\bigr) / |S|$, and specialization to $1/m$ when
   $T = \emptyset$ and all classes have equal cardinality.

## Main declarations

* `perturbedMatrix`, `isStochasticMatrix_perturbedMatrix`, `weightedAggMatrix`,
  `weightedAggMatrix_apply_split`, `isStochasticMatrix_weightedAggMatrix`, `unweightedAggMatrix`.
* `isUnichain_perturbedMatrix`, `isIrreducible_perturbedMatrix_of_noTransient`,
  `perturbedStationary`, `isProbDist_perturbedStationary`,
  `isStationaryMeasure_perturbedStationary`, `eq_perturbedStationary`.
* `perturbedStationary_dot_absorptionProb`, `tendsto_perturbedStationary_general`,
  `tendsto_perturbedStationary_general_of_isIrreducible`, `tendsto_perturbedStationary_classSum`,
  `tendsto_perturbedStationary_transient`.
* `weightedAggMatrix_eq_unweightedAggMatrix_of_uniform`,
  `weightedAggMatrix_eq_unweightedAggMatrix_of_rowConst`, `tendsto_perturbedStationary_unweighted`.
* `personalizedPageRankMatrix`, `isStochasticMatrix_personalizedPageRankMatrix`,
  `weightedAggMatrix_personalizedPageRankMatrix`, `tendsto_personalizedPageRank`,
  `tendsto_personalizedPageRank_classSum`, `tendsto_personalizedPageRank_of_transient_eq_zero`.
* `uniformPerturbMatrix`, `isStochasticMatrix_uniformPerturbMatrix`,
  `isIrreducible_perturbedMatrix_uniform`, `weightedAggMatrix_uniformPerturbMatrix`,
  `tendsto_perturbedStationary_uniform`, `tendsto_perturbedStationary_uniform_classSum`,
  `tendsto_perturbedStationary_uniform_noTransient`,
  `tendsto_perturbedStationary_uniform_equalWeight`,
  `tendsto_perturbedStationary_uniform_equalSize`.

## Source correspondence

Formalizes Section 2 of `main-2.tex`:
* General perturbation limit: `weightedAggMatrix`,
  `isUnichain_perturbedMatrix`, `perturbedStationary_dot_absorptionProb`,
  `tendsto_perturbedStationary_general`, `tendsto_perturbedStationary_general_of_isIrreducible`,
  `tendsto_perturbedStationary_classSum`, `tendsto_perturbedStationary_transient`.
* Unweighted block-average and personalized PageRank (`Remark 2.4(3),(5)`):
  `weightedAggMatrix_eq_unweightedAggMatrix_of_uniform`,
  `weightedAggMatrix_eq_unweightedAggMatrix_of_rowConst`, `tendsto_perturbedStationary_unweighted`,
  `personalizedPageRankMatrix`, `tendsto_personalizedPageRank`.
* Uniform PageRank limit: `uniformPerturbMatrix`,
  `isIrreducible_perturbedMatrix_uniform`, `weightedAggMatrix_uniformPerturbMatrix`,
  `tendsto_perturbedStationary_uniform`, `tendsto_perturbedStationary_uniform_noTransient`,
  `tendsto_perturbedStationary_uniform_equalSize`.

## Formalization Notes

In `arXiv:2503.05137v2`, Theorems 2.2 and 2.3 omit transient-state absorption weights and weight
class exits uniformly by $1/|C_i|$ instead of the class stationary distribution $\pi_i$. The
repaired theorems here use `weightedAggMatrix P D Q`, and the literal unweighted formulas are
proved under sharp sufficient conditions in `ZeroNoiseLimit` and `TreeExpansion`.
-/

public section

open scoped BigOperators Matrix Topology
open Filter Finset ProbabilityTheory

namespace Papers.arxiv_2503_05137

/-! ### Helper Lemmas -/

section Helpers

private lemma mem_iUnion_classes_of_notMem_transientSet {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (D : ClosedClassDecomposition P) {y : S} (hy : y ∉ D.transientSet) :
    y ∈ ⋃ k, D.classes k := by
  by_contra hyU
  exact hy ((D.mem_transientSet_iff y).mpr fun k hk ↦ hyU (Set.mem_iUnion.mpr ⟨k, hk⟩))

private lemma sum_filter_transientSet_eq_zero {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (D : ClosedClassDecomposition P) [DecidablePred (· ∈ D.transientSet)]
    (hnoT : D.transientSet = ∅) (f : S → ℝ) :
    ∑ t ∈ univ.filter (· ∈ D.transientSet), f t = 0 := by
  have hempty : univ.filter (· ∈ D.transientSet) = ∅ := by ext y; simp [hnoT]
  rw [hempty, Finset.sum_empty]

private lemma sum_transient_mul_eq_zero {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (D : ClosedClassDecomposition P) [DecidablePred (· ∈ D.transientSet)]
    {π : S → ℝ} (hπ_tr : ∀ t ∈ D.transientSet, π t = 0) (g : S → ℝ) :
    ∑ t ∈ univ.filter (· ∈ D.transientSet), π t * g t = 0 :=
  Finset.sum_eq_zero fun t ht ↦ by rw [hπ_tr t (mem_filter.mp ht).2, zero_mul]

private lemma sum_classes_add_transient {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (D : ClosedClassDecomposition P)
    [DecidablePred (· ∈ D.transientSet)] [∀ i, DecidablePred (· ∈ D.classes i)]
    (f : S → ℝ) :
    (∑ i : Fin D.m, ∑ x ∈ univ.filter (· ∈ D.classes i), f x) +
      ∑ t ∈ univ.filter (· ∈ D.transientSet), f t = ∑ x : S, f x := by
  have hdisj : Set.PairwiseDisjoint (univ : Finset (Fin D.m))
      (fun i ↦ univ.filter (· ∈ D.classes i)) := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hxi hxj
    exact hij (D.mem_unique (mem_filter.mp hxi).2 (mem_filter.mp hxj).2)
  have hunion : (univ : Finset (Fin D.m)).biUnion (fun i ↦ univ.filter (· ∈ D.classes i)) =
      univ.filter (fun x ↦ x ∉ D.transientSet) := by
    ext x
    simp only [mem_biUnion, mem_univ, true_and, mem_filter, D.mem_transientSet_iff, not_forall,
      not_not]
  rw [← Finset.sum_biUnion hdisj, hunion, add_comm,
    Finset.sum_filter_add_sum_filter_not univ (· ∈ D.transientSet) f]

private lemma sum_mul_classStationary_of_mem {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (D : ClosedClassDecomposition P) (w : Fin D.m → ℝ)
    {k₀ : Fin D.m} {v : S} (hv : v ∈ D.classes k₀) :
    ∑ k : Fin D.m, w k * classStationary P (D.classes k) v =
      w k₀ * classStationary P (D.classes k₀) v := by
  have hterm (k : Fin D.m) : w k * classStationary P (D.classes k) v =
      if k = k₀ then w k₀ * classStationary P (D.classes k₀) v else 0 := by
    by_cases hk : k = k₀
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h, hk]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk,
        classStationary_eq_zero_of_notMem P (D.classes k) fun h ↦ hk (D.mem_unique h hv),
        mul_zero]
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_ite_eq',
    ite_eq_left_iff.mpr fun h ↦ absurd (mem_univ k₀) h]

end Helpers

/-! ### 1. Perturbed Matrix and Aggregated Matrices -/

section PerturbedAndAggregated

/-- Singularly perturbed transition matrix `(1 - ε) • P + ε • Q`. -/
def perturbedMatrix {S : Type*} (P Q : Matrix S S ℝ) (ε : ℝ) : Matrix S S ℝ :=
  (1 - ε) • P + ε • Q

/-- Definitional equality for `perturbedMatrix`. -/
theorem perturbedMatrix_def {S : Type*} (P Q : Matrix S S ℝ) (ε : ℝ) :
    perturbedMatrix P Q ε = (1 - ε) • P + ε • Q := by rfl

/-- Entrywise evaluation of `perturbedMatrix`. -/
@[simp, grind =]
theorem perturbedMatrix_apply {S : Type*} (P Q : Matrix S S ℝ) (ε : ℝ) (i j : S) :
    perturbedMatrix P Q ε i j = (1 - ε) * P i j + ε * Q i j := by rfl

/-- Convex combination `(1 - ε) • P + ε • Q` of row-stochastic matrices is row-stochastic for
`ε ∈ [0, 1]`. -/
theorem isStochasticMatrix_perturbedMatrix {S : Type*} [Fintype S]
    {P Q : Matrix S S ℝ} (hP : IsStochasticMatrix P) (hQ : IsStochasticMatrix Q)
    {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    IsStochasticMatrix (perturbedMatrix P Q ε) := by
  rcases hε with ⟨h0, h1⟩
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · simp only [perturbedMatrix_apply]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr h1) (hP.nonneg i j))
      (mul_nonneg h0 (hQ.nonneg i j))
  · simp only [perturbedMatrix_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
      hP.row_sum i, hQ.row_sum i]
    ring

/-- Absorption-weighted aggregated class transition matrix associated with a closed class
decomposition `D` of `P` and perturbation matrix `Q`. -/
noncomputable def weightedAggMatrix {S : Type*} [Fintype S] [DecidableEq S]
    (P : Matrix S S ℝ) (D : ClosedClassDecomposition P) (Q : Matrix S S ℝ) :
    Matrix (Fin D.m) (Fin D.m) ℝ := by
  classical
  exact Matrix.of fun i j ↦
    ∑ x ∈ univ.filter (· ∈ D.classes i),
      classStationary P (D.classes i) x * ∑ y : S, Q x y * absorptionProb P D y j

/-- Definitional equality for `weightedAggMatrix`. -/
theorem weightedAggMatrix_def {S : Type*} [Fintype S] [DecidableEq S]
    (P : Matrix S S ℝ) (D : ClosedClassDecomposition P) (Q : Matrix S S ℝ) :
    weightedAggMatrix P D Q =
      Matrix.of fun i j ↦
        let _ := Classical.decPred (· ∈ D.classes i)
        ∑ x ∈ univ.filter (· ∈ D.classes i),
          classStationary P (D.classes i) x * ∑ y : S, Q x y * absorptionProb P D y j := by
  classical
  rfl

/-- Entrywise evaluation of `weightedAggMatrix`. -/
theorem weightedAggMatrix_apply {S : Type*} [Fintype S] [DecidableEq S]
    (P : Matrix S S ℝ) (D : ClosedClassDecomposition P) (Q : Matrix S S ℝ) (i j : Fin D.m) :
    let _ := Classical.decPred (· ∈ D.classes i)
    weightedAggMatrix P D Q i j =
      ∑ x ∈ univ.filter (· ∈ D.classes i),
        classStationary P (D.classes i) x * ∑ y : S, Q x y * absorptionProb P D y j := by
  dsimp only
  classical
  rfl

/-- Splitting the inner target sum of `weightedAggMatrix` into direct transitions into class `j`
and absorption-weighted transitions through `D.transientSet`. -/
theorem weightedAggMatrix_apply_split {S : Type*} [Fintype S] [DecidableEq S]
    (P : Matrix S S ℝ) (D : ClosedClassDecomposition P) (Q : Matrix S S ℝ) (i j : Fin D.m) :
    let _ := Classical.decPred (· ∈ D.classes i)
    let _ := Classical.decPred (· ∈ D.classes j)
    let _ := Classical.decPred (· ∈ D.transientSet)
    weightedAggMatrix P D Q i j =
      ∑ x ∈ univ.filter (· ∈ D.classes i),
        classStationary P (D.classes i) x *
          ((∑ y ∈ univ.filter (· ∈ D.classes j), Q x y) +
            ∑ y ∈ univ.filter (· ∈ D.transientSet),
              Q x y * absorptionProb P D y j) := by
  dsimp only
  classical
  rw [weightedAggMatrix_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  congr 1
  have hterm (y : S) :
      Q x y * absorptionProb P D y j =
        (if y ∈ D.classes j then Q x y else 0) +
          (if y ∈ D.transientSet then Q x y * absorptionProb P D y j else 0) := by
    by_cases hyT : y ∈ D.transientSet
    · have hyj : y ∉ D.classes j := (D.mem_transientSet_iff y).mp hyT j
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hyj,
        ite_eq_left_iff.mpr fun h ↦ absurd hyT h, zero_add]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hyT, add_zero]
      by_cases hyj : y ∈ D.classes j
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hyj h, absorptionProb_of_mem D hyj, mul_one]
      · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (mem_iUnion_classes_of_notMem_transientSet D hyT)
        have hkj : k ≠ j := fun h ↦ hyj (h ▸ hk)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hyj,
          absorptionProb_of_mem_ne D hkj hk, mul_zero]
  have hsum : ∑ y : S, Q x y * absorptionProb P D y j =
      (∑ y : S, if y ∈ D.classes j then Q x y else 0) +
        ∑ y : S, if y ∈ D.transientSet then Q x y * absorptionProb P D y j else 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ hterm y
  rw [hsum, ← Finset.sum_filter, ← Finset.sum_filter]

/-- The absorption-weighted aggregated matrix `weightedAggMatrix P D Q` is row-stochastic. -/
theorem isStochasticMatrix_weightedAggMatrix {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (D : ClosedClassDecomposition P)
    {Q : Matrix S S ℝ} (hQ : IsStochasticMatrix Q) :
    IsStochasticMatrix (weightedAggMatrix P D Q) := by
  classical
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [weightedAggMatrix_apply]
    refine Finset.sum_nonneg fun x _ ↦ mul_nonneg
      ((isProbDist_classStationary hP (D.isClosedClass i)).nonneg x)
      (Finset.sum_nonneg fun y _ ↦ mul_nonneg (hQ.nonneg x y) (absorptionProb_nonneg hP D y j))
  · simp_rw [weightedAggMatrix_apply]
    rw [Finset.sum_comm]
    have hinner (x : S) :
        (∑ j : Fin D.m, ∑ y : S, Q x y * absorptionProb P D y j) = 1 := by
      rw [Finset.sum_comm]
      have hterm (y : S) : (∑ j : Fin D.m, Q x y * absorptionProb P D y j) = Q x y := by
        rw [← Finset.mul_sum, sum_absorptionProb_eq_one hP D y, mul_one]
      simp_rw [hterm, hQ.row_sum x]
    have hterm2 (x : S) :
        (∑ j : Fin D.m, classStationary P (D.classes i) x *
          ∑ y : S, Q x y * absorptionProb P D y j) =
          classStationary P (D.classes i) x := by
      rw [← Finset.mul_sum, hinner x, mul_one]
    simp_rw [hterm2, sum_classStationary_mem_eq_one hP (D.isClosedClass i)]

/-- Unweighted block-average aggregated matrix associated with a closed class decomposition `D`
of `P` and perturbation matrix `Q`. -/
noncomputable def unweightedAggMatrix {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (D : ClosedClassDecomposition P) (Q : Matrix S S ℝ) :
    Matrix (Fin D.m) (Fin D.m) ℝ := by
  classical
  exact Matrix.of fun i j ↦
    (1 / ((univ.filter (· ∈ D.classes i)).card : ℝ)) *
      ∑ x ∈ univ.filter (· ∈ D.classes i),
        ∑ y ∈ univ.filter (· ∈ D.classes j), Q x y

/-- Definitional equality for `unweightedAggMatrix`. -/
theorem unweightedAggMatrix_def {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (D : ClosedClassDecomposition P) (Q : Matrix S S ℝ) :
    unweightedAggMatrix D Q =
      Matrix.of fun i j ↦
        let _ := Classical.decPred (· ∈ D.classes i)
        let _ := Classical.decPred (· ∈ D.classes j)
        (1 / ((univ.filter (· ∈ D.classes i)).card : ℝ)) *
          ∑ x ∈ univ.filter (· ∈ D.classes i),
            ∑ y ∈ univ.filter (· ∈ D.classes j), Q x y := by
  classical
  rfl

/-- Entrywise evaluation of `unweightedAggMatrix`. -/
theorem unweightedAggMatrix_apply {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (D : ClosedClassDecomposition P) (Q : Matrix S S ℝ) (i j : Fin D.m) :
    let _ := Classical.decPred (· ∈ D.classes i)
    let _ := Classical.decPred (· ∈ D.classes j)
    unweightedAggMatrix D Q i j =
      (1 / ((univ.filter (· ∈ D.classes i)).card : ℝ)) *
        ∑ x ∈ univ.filter (· ∈ D.classes i),
          ∑ y ∈ univ.filter (· ∈ D.classes j), Q x y := by
  dsimp only
  classical
  rfl

end PerturbedAndAggregated

/-! ### 2. Unichainity and Irreducibility of Perturbed Chains -/

section UnichainAndIrreducible

private lemma pow_apply_pos_perturbedMatrix_of_pow_pos {S : Type*} [Fintype S] [DecidableEq S]
    {P Q : Matrix S S ℝ} (hP : IsStochasticMatrix P) (hQ : IsStochasticMatrix Q)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) {n : ℕ} {x y : S} (hpos : 0 < (P ^ n) x y) :
    0 < (perturbedMatrix P Q ε ^ n) x y := by
  rcases hε with ⟨h0, h1⟩
  have hPε := isStochasticMatrix_perturbedMatrix hP hQ ⟨h0.le, h1.le⟩
  induction n generalizing x y with
  | zero =>
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy] at hpos
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply] at hpos ⊢
    obtain ⟨w, _, hw⟩ := (Finset.sum_pos_iff_of_nonneg fun z _ ↦
      mul_nonneg (hP.nonneg x z) (Matrix.pow_apply_nonneg hP.nonneg n z y)).mp hpos
    have hPxw : 0 < P x w := pos_of_mul_pos_left hw (Matrix.pow_apply_nonneg hP.nonneg n w y)
    have hPwy : 0 < (P ^ n) w y := pos_of_mul_pos_right hw (hP.nonneg x w)
    have hPε_xw : 0 < perturbedMatrix P Q ε x w := by
      rw [perturbedMatrix_apply]
      linarith [mul_pos (sub_pos.mpr h1) hPxw, mul_nonneg h0.le (hQ.nonneg x w)]
    exact Finset.sum_pos'
      (fun z _ ↦ mul_nonneg (hPε.nonneg x z) (Matrix.pow_apply_nonneg hPε.nonneg n z y))
      ⟨w, mem_univ w, mul_pos hPε_xw (ih hPwy)⟩

private lemma exists_pow_pos_of_absorptionProb_pos {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (D : ClosedClassDecomposition P)
    {y : S} {j : Fin D.m} (hy_pos : 0 < absorptionProb P D y j) :
    ∃ z ∈ D.classes j, ∃ m : ℕ, 0 < (P ^ m) y z := by
  classical
  by_cases hyT : y ∈ D.transientSet
  · by_contra hno
    let R : Set S := {u : S | ¬ ∃ z ∈ D.classes j, ∃ m : ℕ, 0 < (P ^ m) u z}
    have hR_step : ∀ {u w : S}, u ∈ R → 0 < P u w → w ∈ R := by
      rintro u w hu huw ⟨z, hzj, m, hm⟩
      exact hu ⟨z, hzj, 1 + m,
        Matrix.pow_apply_add_pos_of_pos hP.nonneg (by simpa using huw) hm⟩
    have hR_notMem : ∀ {u : S}, u ∈ R → u ∉ D.classes j := fun {u} hu huC ↦
      hu ⟨u, huC, 0, by simp⟩
    let TR := {u : S // u ∈ D.transientSet ∧ u ∈ R}
    obtain ⟨u₀, _, hu₀_max⟩ := Finset.exists_max_image univ
      (fun u : TR ↦ absorptionProb P D u.1 j) ⟨⟨y, hyT, hno⟩, mem_univ _⟩
    set M : ℝ := absorptionProb P D u₀.1 j
    have hM_pos : 0 < M := lt_of_lt_of_le hy_pos (hu₀_max ⟨y, hyT, hno⟩ (mem_univ _))
    have hstep_max : ∀ u : TR, M ≤ absorptionProb P D u.1 j →
        ∀ w : S, 0 < P u.1 w → ∃ hw : w ∈ D.transientSet ∧ w ∈ R,
          M ≤ absorptionProb P D (⟨w, hw⟩ : TR).1 j := by
      intro u huM w huw
      have heq := absorptionProb_transient_eq hP D u.2.1 j
      dsimp only at heq
      have hfirst0 : ∑ v ∈ univ.filter (· ∈ D.classes j), P u.1 v = 0 :=
        Finset.sum_eq_zero fun v hv ↦ by
          by_contra hne
          exact hR_notMem (hR_step u.2.2 (lt_of_le_of_ne (hP.nonneg u.1 v) (Ne.symm hne)))
            (mem_filter.mp hv).2
      rw [hfirst0, zero_add] at heq
      have hle_M : ∀ t ∈ univ.filter (· ∈ D.transientSet),
          P u.1 t * absorptionProb P D t j ≤ P u.1 t * M := fun t ht ↦ by
        by_cases htR : t ∈ R
        · exact mul_le_mul_of_nonneg_left
            (hu₀_max ⟨t, (mem_filter.mp ht).2, htR⟩ (mem_univ _)) (hP.nonneg u.1 t)
        · have ht0 : P u.1 t = 0 := by
            by_contra hne
            exact htR (hR_step u.2.2 (lt_of_le_of_ne (hP.nonneg u.1 t) (Ne.symm hne)))
          simp [ht0]
      set sT : ℝ := ∑ t ∈ univ.filter (· ∈ D.transientSet), P u.1 t
      have hsT_mul : M ≤ sT * M :=
        huM.trans (heq ▸ (Finset.sum_le_sum hle_M).trans_eq (Finset.sum_mul ..).symm)
      have hsT_le1 : sT ≤ 1 :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun v _ _ ↦ hP.nonneg u.1 v)).trans_eq (hP.row_sum u.1)
      have hsT_eq1 : sT = 1 := le_antisymm hsT_le1 (le_of_mul_le_mul_right (by linarith) hM_pos)
      have hcompl0 : ∑ v ∈ univ.filter (fun v ↦ v ∉ D.transientSet), P u.1 v = 0 := by
        have hrow := hP.row_sum u.1
        rw [← Finset.sum_filter_add_sum_filter_not univ (· ∈ D.transientSet) (P u.1)] at hrow
        change sT + ∑ v ∈ univ.filter (fun v ↦ v ∉ D.transientSet), P u.1 v = 1 at hrow
        linarith
      have hwT : w ∈ D.transientSet := by
        by_contra hw_not
        have hw0 := (Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦ hP.nonneg u.1 v).mp
          hcompl0 w (mem_filter.mpr ⟨mem_univ w, hw_not⟩)
        linarith
      refine ⟨⟨hwT, hR_step u.2.2 huw⟩, ?_⟩
      have hdiff_nn : ∀ t ∈ univ.filter (· ∈ D.transientSet),
          0 ≤ P u.1 t * (M - absorptionProb P D t j) := fun t ht ↦ by
        have h1 := hle_M t ht; linarith
      have h1 : ∑ t ∈ univ.filter (· ∈ D.transientSet),
          P u.1 t * (M - absorptionProb P D t j) =
          sT * M - ∑ t ∈ univ.filter (· ∈ D.transientSet),
            P u.1 t * absorptionProb P D t j := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; rfl
      rw [hsT_eq1, one_mul] at h1
      have h2 := Finset.sum_nonneg hdiff_nn
      have hdiff_sum : ∑ t ∈ univ.filter (· ∈ D.transientSet),
          P u.1 t * (M - absorptionProb P D t j) = 0 := by linarith [huM.trans heq.le]
      have hw_zero := (Finset.sum_eq_zero_iff_of_nonneg hdiff_nn).mp hdiff_sum w
        (mem_filter.mpr ⟨mem_univ w, hwT⟩)
      linarith [(mul_eq_zero.mp hw_zero).resolve_left huw.ne']
    have hpow_T : ∀ (n : ℕ) (u : TR), M ≤ absorptionProb P D u.1 j →
        ∀ w : S, 0 < (P ^ n) u.1 w → w ∈ D.transientSet := by
      intro n
      induction n with
      | zero =>
        intro u _ w hw
        by_cases huw : u.1 = w
        · exact huw ▸ u.2.1
        · simp [huw] at hw
      | succ n ih =>
        intro u huM w hw
        rw [pow_succ', Matrix.mul_apply] at hw
        obtain ⟨v, _, hv⟩ := (Finset.sum_pos_iff_of_nonneg fun z _ ↦
          mul_nonneg (hP.nonneg u.1 z) (Matrix.pow_apply_nonneg hP.nonneg n z w)).mp hw
        obtain ⟨hvTR, hvM⟩ := hstep_max u huM v
          (pos_of_mul_pos_left hv (Matrix.pow_apply_nonneg hP.nonneg n v w))
        exact ih ⟨v, hvTR⟩ hvM w (pos_of_mul_pos_right hv (hP.nonneg u.1 v))
    obtain ⟨k, z, hzk, n, hn⟩ := D.reaches_union u₀.1
    exact (D.mem_transientSet_iff z).mp (hpow_T n u₀ le_rfl z hn) k hzk
  · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (mem_iUnion_classes_of_notMem_transientSet D hyT)
    by_cases hkj : k = j
    · subst hkj; exact ⟨y, hk, 0, by simp⟩
    · exfalso; linarith [absorptionProb_of_mem_ne D hkj hk]

private lemma exists_pow_pos_within_class {S : Type*} [Fintype S] [DecidableEq S]
    {P Q : Matrix S S ℝ} (hP : IsStochasticMatrix P) (hQ : IsStochasticMatrix Q)
    (D : ClosedClassDecomposition P) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (i : Fin D.m) {u v : S} (hu : u ∈ D.classes i) (hv : v ∈ D.classes i) :
    ∃ n : ℕ, 0 < n ∧ 0 < (perturbedMatrix P Q ε ^ n) u v := by
  classical
  obtain ⟨n, hn, hpos⟩ :=
    ((D.isClosedClass i).isIrreducible_classRestriction hP).hasAccess ⟨u, hu⟩ ⟨v, hv⟩
  rw [(D.isClosedClass i).pow_classRestriction_apply n hu hv] at hpos
  exact ⟨n, hn, pow_apply_pos_perturbedMatrix_of_pow_pos hP hQ hε hpos⟩

private lemma exists_pow_pos_of_weightedAggMatrix_pos {S : Type*} [Fintype S] [DecidableEq S]
    {P Q : Matrix S S ℝ} (hP : IsStochasticMatrix P) (hQ : IsStochasticMatrix Q)
    (D : ClosedClassDecomposition P) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    {i j : Fin D.m} (hpos : 0 < weightedAggMatrix P D Q i j) :
    ∀ u ∈ D.classes i, ∀ v ∈ D.classes j,
      ∃ n : ℕ, 0 < n ∧ 0 < (perturbedMatrix P Q ε ^ n) u v := by
  classical
  have hPε := isStochasticMatrix_perturbedMatrix hP hQ (Set.Ioo_subset_Icc_self hε)
  rw [weightedAggMatrix_apply] at hpos
  obtain ⟨x, hxF, hx_pos⟩ := (Finset.sum_pos_iff_of_nonneg fun x _ ↦ mul_nonneg
    ((isProbDist_classStationary hP (D.isClosedClass i)).nonneg x)
    (Finset.sum_nonneg fun y _ ↦
      mul_nonneg (hQ.nonneg x y) (absorptionProb_nonneg hP D y j))).mp hpos
  have hsumy_pos : 0 < ∑ y : S, Q x y * absorptionProb P D y j :=
    pos_of_mul_pos_right hx_pos ((isProbDist_classStationary hP (D.isClosedClass i)).nonneg x)
  obtain ⟨y, _, hy_pos⟩ := (Finset.sum_pos_iff_of_nonneg fun y _ ↦
    mul_nonneg (hQ.nonneg x y) (absorptionProb_nonneg hP D y j)).mp hsumy_pos
  obtain ⟨z, hz, m, hm⟩ := exists_pow_pos_of_absorptionProb_pos hP D
    (pos_of_mul_pos_right hy_pos (hQ.nonneg x y))
  have hPε_xy : 0 < (perturbedMatrix P Q ε ^ 1) x y := by
    rw [pow_one, perturbedMatrix_apply]
    linarith [mul_nonneg (sub_nonneg.mpr hε.2.le) (hP.nonneg x y),
      mul_pos hε.1 (pos_of_mul_pos_left hy_pos (absorptionProb_nonneg hP D y j))]
  have hPε_xz : 0 < (perturbedMatrix P Q ε ^ (1 + m)) x z :=
    Matrix.pow_apply_add_pos_of_pos hPε.nonneg hPε_xy
      (pow_apply_pos_perturbedMatrix_of_pow_pos hP hQ hε hm)
  intro u hu v hv
  obtain ⟨n₁, _, hux⟩ := exists_pow_pos_within_class hP hQ D hε i hu (mem_filter.mp hxF).2
  obtain ⟨n₃, _, hzv⟩ := exists_pow_pos_within_class hP hQ D hε j hz hv
  exact ⟨n₁ + (1 + m) + n₃, by omega, Matrix.pow_apply_add_pos_of_pos hPε.nonneg
    (Matrix.pow_apply_add_pos_of_pos hPε.nonneg hux hPε_xz) hzv⟩

private lemma exists_pow_pos_of_weightedAggMatrix_pow_pos {S : Type*} [Fintype S] [DecidableEq S]
    {P Q : Matrix S S ℝ} (hP : IsStochasticMatrix P) (hQ : IsStochasticMatrix Q)
    (D : ClosedClassDecomposition P) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    {t : ℕ} {i j : Fin D.m} (hpos : 0 < (weightedAggMatrix P D Q ^ t) i j) :
    ∀ u ∈ D.classes i, ∀ v ∈ D.classes j,
      ∃ n : ℕ, 0 < n ∧ 0 < (perturbedMatrix P Q ε ^ n) u v := by
  have hPε := isStochasticMatrix_perturbedMatrix hP hQ (Set.Ioo_subset_Icc_self hε)
  have hΓ := isStochasticMatrix_weightedAggMatrix hP D hQ
  induction t generalizing i j with
  | zero =>
    by_cases hij : i = j
    · subst hij; exact fun u hu v hv ↦ exists_pow_pos_within_class hP hQ D hε i hu hv
    · simp [hij] at hpos
  | succ t ih =>
    rw [pow_succ, Matrix.mul_apply] at hpos
    obtain ⟨l, _, hl⟩ := (Finset.sum_pos_iff_of_nonneg fun k _ ↦
      mul_nonneg (Matrix.pow_apply_nonneg hΓ.nonneg t i k) (hΓ.nonneg k j)).mp hpos
    obtain ⟨w, hw⟩ := (D.isClosedClass l).nonempty
    intro u hu v hv
    obtain ⟨n₁, hn₁, huw⟩ := ih (pos_of_mul_pos_left hl (hΓ.nonneg l j)) u hu w hw
    obtain ⟨n₂, _, hwv⟩ := exists_pow_pos_of_weightedAggMatrix_pos hP hQ D hε
      (pos_of_mul_pos_right hl (Matrix.pow_apply_nonneg hΓ.nonneg t i l)) w hw v hv
    exact ⟨n₁ + n₂, Nat.add_pos_left hn₁ n₂,
      Matrix.pow_apply_add_pos_of_pos hPε.nonneg huw hwv⟩

/-- Whenever the absorption-weighted aggregated matrix `weightedAggMatrix P D Q` is unichain,
the perturbed chain `perturbedMatrix P Q ε` is unichain for every `ε ∈ (0, 1)`. -/
theorem isUnichain_perturbedMatrix {S : Type*} [Fintype S] [DecidableEq S]
    {P Q : Matrix S S ℝ} {D : ClosedClassDecomposition P}
    (hP : IsStochasticMatrix P) (hQ : IsStochasticMatrix Q)
    (hΓ : (weightedAggMatrix P D Q).IsUnichain) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    (perturbedMatrix P Q ε).IsUnichain := by
  have hPε := isStochasticMatrix_perturbedMatrix hP hQ (Set.Ioo_subset_Icc_self hε)
  rw [Matrix.isUnichain_iff_exists_forall_pow_pos hPε]
  obtain ⟨j₀, hj₀⟩ := (Matrix.isUnichain_iff_exists_forall_pow_pos hΓ.isStochasticMatrix).mp hΓ
  obtain ⟨y₀, hy₀⟩ := (D.isClosedClass j₀).nonempty
  refine ⟨y₀, fun x ↦ ?_⟩
  obtain ⟨i, u, hu, n₁, hn₁⟩ := D.reaches_union x
  obtain ⟨t, ht⟩ := hj₀ i
  obtain ⟨n₂, _, hn₂⟩ :=
    exists_pow_pos_of_weightedAggMatrix_pow_pos hP hQ D hε ht u hu y₀ hy₀
  exact ⟨n₁ + n₂, Matrix.pow_apply_add_pos_of_pos hPε.nonneg
    (pow_apply_pos_perturbedMatrix_of_pow_pos hP hQ hε hn₁) hn₂⟩

/-- When `P` has no transient states and `weightedAggMatrix P D Q` is irreducible,
`perturbedMatrix P Q ε` is irreducible for every `ε ∈ (0, 1)`. -/
theorem isIrreducible_perturbedMatrix_of_noTransient {S : Type*} [Fintype S] [DecidableEq S]
    {P Q : Matrix S S ℝ} {D : ClosedClassDecomposition P}
    (hP : IsStochasticMatrix P) (hQ : IsStochasticMatrix Q)
    (hnoT : D.transientSet = ∅) (hΓ : (weightedAggMatrix P D Q).IsIrreducible)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    (perturbedMatrix P Q ε).IsIrreducible := by
  have hPε := isStochasticMatrix_perturbedMatrix hP hQ (Set.Ioo_subset_Icc_self hε)
  rw [Matrix.isIrreducible_iff_exists_pow_pos hPε.nonneg]
  intro x y
  have hxT : x ∉ D.transientSet := by rw [hnoT]; exact Set.notMem_empty x
  have hyT : y ∉ D.transientSet := by rw [hnoT]; exact Set.notMem_empty y
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (mem_iUnion_classes_of_notMem_transientSet D hxT)
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (mem_iUnion_classes_of_notMem_transientSet D hyT)
  obtain ⟨t, _, ht⟩ := hΓ.hasAccess i j
  exact exists_pow_pos_of_weightedAggMatrix_pow_pos hP hQ D hε ht x hi y hj

/-- The unique stationary probability distribution of `perturbedMatrix P Q ε` for `ε ∈ (0, 1)`
when `weightedAggMatrix P D Q` is unichain (and `0` outside `(0, 1)`). -/
noncomputable def perturbedStationary {S : Type*} [Fintype S] [DecidableEq S]
    {P Q : Matrix S S ℝ} {D : ClosedClassDecomposition P}
    (hP : IsStochasticMatrix P) (hQ : IsStochasticMatrix Q)
    (hΓ : (weightedAggMatrix P D Q).IsUnichain) (ε : ℝ) : S → ℝ :=
  if h : ε ∈ Set.Ioo (0 : ℝ) 1 then (isUnichain_perturbedMatrix hP hQ hΓ h).stationary else 0

/-- Definitional equality for `perturbedStationary`. -/
theorem perturbedStationary_def {S : Type*} [Fintype S] [DecidableEq S]
    {P Q : Matrix S S ℝ} {D : ClosedClassDecomposition P}
    (hP : IsStochasticMatrix P) (hQ : IsStochasticMatrix Q)
    (hΓ : (weightedAggMatrix P D Q).IsUnichain) (ε : ℝ) :
    perturbedStationary hP hQ hΓ ε =
      if h : ε ∈ Set.Ioo (0 : ℝ) 1 then
        (isUnichain_perturbedMatrix hP hQ hΓ h).stationary
      else 0 := by rfl

/-- Evaluation of `perturbedStationary` on `ε ∈ (0, 1)`. -/
@[simp, grind =]
theorem perturbedStationary_apply_of_mem {S : Type*} [Fintype S] [DecidableEq S]
    {P Q : Matrix S S ℝ} {D : ClosedClassDecomposition P}
    (hP : IsStochasticMatrix P) (hQ : IsStochasticMatrix Q)
    (hΓ : (weightedAggMatrix P D Q).IsUnichain) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    perturbedStationary hP hQ hΓ ε = (isUnichain_perturbedMatrix hP hQ hΓ hε).stationary := by
  unfold perturbedStationary; split_ifs; rfl

/-- For `ε ∈ (0, 1)`, `perturbedStationary hP hQ hΓ ε` is a probability distribution. -/
theorem isProbDist_perturbedStationary {S : Type*} [Fintype S] [DecidableEq S]
    {P Q : Matrix S S ℝ} {D : ClosedClassDecomposition P}
    (hP : IsStochasticMatrix P) (hQ : IsStochasticMatrix Q)
    (hΓ : (weightedAggMatrix P D Q).IsUnichain) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    IsProbDist (perturbedStationary hP hQ hΓ ε) := by
  rw [perturbedStationary_apply_of_mem hP hQ hΓ hε]
  exact (isUnichain_perturbedMatrix hP hQ hΓ hε).isProbDist_stationary

/-- For `ε ∈ (0, 1)`, `perturbedStationary hP hQ hΓ ε` is stationary for `perturbedMatrix P Q ε`.
-/
theorem isStationaryMeasure_perturbedStationary {S : Type*} [Fintype S] [DecidableEq S]
    {P Q : Matrix S S ℝ} {D : ClosedClassDecomposition P}
    (hP : IsStochasticMatrix P) (hQ : IsStochasticMatrix Q)
    (hΓ : (weightedAggMatrix P D Q).IsUnichain) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    IsStationaryMeasure (perturbedMatrix P Q ε) (perturbedStationary hP hQ hΓ ε) := by
  rw [perturbedStationary_apply_of_mem hP hQ hΓ hε]
  exact (isUnichain_perturbedMatrix hP hQ hΓ hε).isStationaryMeasure_stationary

/-- Any stationary probability distribution of `perturbedMatrix P Q ε` for `ε ∈ (0, 1)` equals
`perturbedStationary hP hQ hΓ ε`. -/
theorem eq_perturbedStationary {S : Type*} [Fintype S] [DecidableEq S]
    {P Q : Matrix S S ℝ} {D : ClosedClassDecomposition P}
    (hP : IsStochasticMatrix P) (hQ : IsStochasticMatrix Q)
    (hΓ : (weightedAggMatrix P D Q).IsUnichain) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    {π : S → ℝ} (hπ_prob : IsProbDist π)
    (hπ_stat : IsStationaryMeasure (perturbedMatrix P Q ε) π) :
    π = perturbedStationary hP hQ hΓ ε := by
  rw [perturbedStationary_apply_of_mem hP hQ hΓ hε]
  exact (isUnichain_perturbedMatrix hP hQ hΓ hε).eq_stationary hπ_prob hπ_stat

end UnichainAndIrreducible

/-! ### 3. Repaired General Zero-Noise Limit -/

section GeneralZeroNoiseLimit

/-- Exact finite-`ε` identity obtained by testing `π_ε P_ε = π_ε` against the `P`-harmonic
absorption probability vector `x ↦ absorptionProb P D x k`. -/
theorem perturbedStationary_dot_absorptionProb {S : Type*} [Fintype S] [DecidableEq S]
    {P Q : Matrix S S ℝ} {D : ClosedClassDecomposition P}
    (hP : IsStochasticMatrix P) (hQ : IsStochasticMatrix Q)
    (hΓ : (weightedAggMatrix P D Q).IsUnichain) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (k : Fin D.m) :
    ∑ x : S, perturbedStationary hP hQ hΓ ε x *
        ∑ y : S, Q x y * absorptionProb P D y k =
      ∑ x : S, perturbedStationary hP hQ hΓ ε x * absorptionProb P D x k := by
  set π := perturbedStationary hP hQ hΓ ε
  set h : S → ℝ := fun x ↦ absorptionProb P D x k
  set A : ℝ := ∑ x : S, π x * h x
  set B : ℝ := ∑ x : S, π x * ∑ y : S, Q x y * h y
  have hharm : ∑ x : S, π x * ∑ y : S, P x y * h y = A := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hx := absorptionProb_harmonic hP D k x
    simp only [Matrix.mulVec, dotProduct] at hx
    rw [hx]
  have hstat := (isStationaryMeasure_iff (perturbedMatrix P Q ε) π).mp
    (isStationaryMeasure_perturbedStationary hP hQ hΓ hε)
  have hA : A = (1 - ε) * A + ε * B := by
    calc A = ∑ y : S, π y * h y := by rfl
      _ = ∑ y : S, (π ᵥ* perturbedMatrix P Q ε) y * h y :=
            Finset.sum_congr rfl fun y _ ↦ by rw [hstat]
      _ = ∑ y : S, ∑ x : S, π x * ((1 - ε) * P x y + ε * Q x y) * h y := by
            simp only [Matrix.vecMul, dotProduct, perturbedMatrix_apply, Finset.sum_mul]
      _ = ∑ x : S, ∑ y : S, π x * ((1 - ε) * P x y + ε * Q x y) * h y := Finset.sum_comm
      _ = (1 - ε) * (∑ x : S, π x * ∑ y : S, P x y * h y) +
            ε * (∑ x : S, π x * ∑ y : S, Q x y * h y) := by
            simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
      _ = (1 - ε) * A + ε * B := by rw [hharm]
  linarith [(mul_eq_zero.mp (by linarith : ε * (B - A) = 0)).resolve_left hε.1.ne']

private lemma clusterPt_prod_zero_of_clusterPt {X : Type*} [TopologicalSpace X]
    {f : ℝ → X} {x : X} (hx : ClusterPt x (Filter.map f (nhdsWithin 0 (Set.Ioi 0)))) :
    ClusterPt (x, (0 : ℝ)) (Filter.map (fun ε ↦ (f ε, ε)) (nhdsWithin 0 (Set.Ioi 0))) := by
  let l : Filter ℝ := nhdsWithin 0 (Set.Ioi 0)
  rw [ClusterPt, Filter.inf_neBot_iff]
  intro W hW A hA
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hW
  rcases hW with ⟨U, hU, V, hV, hUV⟩
  have hB : V ∩ (fun ε ↦ (f ε, ε)) ⁻¹' A ∈ l := Filter.inter_mem (nhdsWithin_le_nhds hV) hA
  have hne : (U ∩ f '' (V ∩ (fun ε ↦ (f ε, ε)) ⁻¹' A)).Nonempty := by
    have : NeBot (𝓝 x ⊓ Filter.map f l) := hx
    exact Filter.nonempty_of_mem (Filter.inter_mem_inf hU (Filter.image_mem_map hB))
  rcases hne with ⟨_, hyU, ε, ⟨hεV, hεA⟩, rfl⟩
  exact ⟨(f ε, ε), hUV ⟨hyU, hεV⟩, hεA⟩

private lemma clusterPt_eval_eq_zero {X : Type*} [TopologicalSpace X]
    {f : ℝ → X} {x : X}
    (hx : ClusterPt (x, (0 : ℝ))
      (Filter.map (fun ε ↦ (f ε, ε)) (nhdsWithin 0 (Set.Ioi 0))))
    (Φ : X × ℝ → ℝ) (hΦ : Continuous Φ)
    (hvan : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, Φ (f ε, ε) = 0) :
    Φ (x, 0) = 0 := by
  have htend : Filter.Tendsto (fun ε ↦ Φ (f ε, ε)) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
    tendsto_nhds_of_eventually_eq (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) hvan)
  have hcl : ClusterPt (Φ (x, 0)) (𝓝 0) := hx.map hΦ.continuousAt htend
  have : NeBot (𝓝 (Φ (x, 0)) ⊓ 𝓝 (0 : ℝ)) := hcl
  exact tendsto_nhds_unique (f := id) inf_le_left inf_le_right

private lemma clusterPt_unique_limit {S : Type*} [Fintype S] [DecidableEq S]
    {P Q : Matrix S S ℝ} {D : ClosedClassDecomposition P}
    (hP : IsStochasticMatrix P) (hQ : IsStochasticMatrix Q)
    (hΓ : (weightedAggMatrix P D Q).IsUnichain) (π : S → ℝ)
    (hπ : ClusterPt π
      (Filter.map (perturbedStationary hP hQ hΓ) (nhdsWithin 0 (Set.Ioi 0)))) :
    π = fun v ↦ ∑ k : Fin D.m, hΓ.stationary k * classStationary P (D.classes k) v := by
  classical
  have hg := clusterPt_prod_zero_of_clusterPt hπ
  have hπ_nn : ∀ x : S, 0 ≤ π x := fun x ↦
    max_eq_right_iff.mp (sub_eq_zero.mp (clusterPt_eval_eq_zero hg
      (fun p : (S → ℝ) × ℝ ↦ max 0 (p.1 x) - p.1 x) (by fun_prop) fun ε hε ↦ by
        simp [(isProbDist_perturbedStationary hP hQ hΓ hε).nonneg x]))
  have hπ_sum : ∑ x : S, π x = 1 := sub_eq_zero.mp (clusterPt_eval_eq_zero hg
    (fun p : (S → ℝ) × ℝ ↦ (∑ x : S, p.1 x) - 1) (by fun_prop) fun ε hε ↦ by
      linarith [(isProbDist_perturbedStationary hP hQ hΓ hε).sum_eq_one])
  have hπ_stat : IsStationaryMeasure P π := by
    rw [isStationaryMeasure_iff]
    ext y
    simp only [Matrix.vecMul, dotProduct]
    have h0 := clusterPt_eval_eq_zero hg
      (fun p : (S → ℝ) × ℝ ↦
        (1 - p.2) * (∑ x : S, p.1 x * P x y) + p.2 * (∑ x : S, p.1 x * Q x y) - p.1 y)
      (by fun_prop) fun ε hε ↦ by
        have hst := congrFun ((isStationaryMeasure_iff (perturbedMatrix P Q ε)
          (perturbedStationary hP hQ hΓ ε)).mp
          (isStationaryMeasure_perturbedStationary hP hQ hΓ hε)) y
        simp only [Matrix.vecMul, dotProduct, perturbedMatrix_apply] at hst
        have hexp : ∑ x : S, perturbedStationary hP hQ hΓ ε x * ((1 - ε) * P x y + ε * Q x y) =
            (1 - ε) * (∑ x : S, perturbedStationary hP hQ hΓ ε x * P x y) +
              ε * (∑ x : S, perturbedStationary hP hQ hΓ ε x * Q x y) := by
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun x _ ↦ by ring
        linarith
    exact sub_eq_zero.mp (by simpa using h0)
  have hπ_dot : ∀ j : Fin D.m,
      ∑ x : S, π x * ∑ y : S, Q x y * absorptionProb P D y j =
        ∑ x : S, π x * absorptionProb P D x j := fun j ↦
    sub_eq_zero.mp (clusterPt_eval_eq_zero hg
      (fun p : (S → ℝ) × ℝ ↦
        (∑ x : S, p.1 x * ∑ y : S, Q x y * absorptionProb P D y j) -
          ∑ x : S, p.1 x * absorptionProb P D x j)
      (by fun_prop) fun ε hε ↦
        sub_eq_zero.mpr (perturbedStationary_dot_absorptionProb hP hQ hΓ hε j))
  have hπ_tr : ∀ t ∈ D.transientSet, π t = 0 :=
    eq_zero_of_mem_transientSet_of_isStationaryMeasure hP D hπ_stat hπ_nn
  have hπ_dec := stationary_decomposition hP D hπ_stat hπ_nn
  let c : Fin D.m → ℝ := fun i ↦ ∑ x ∈ univ.filter (· ∈ D.classes i), π x
  have hc_prob : IsProbDist c := ⟨fun i ↦ Finset.sum_nonneg fun x _ ↦ hπ_nn x, by
    have hpart := sum_classes_add_transient D π
    have htr0 : ∑ t ∈ univ.filter (· ∈ D.transientSet), π t = 0 :=
      Finset.sum_eq_zero fun t ht ↦ hπ_tr t (mem_filter.mp ht).2
    rw [htr0, add_zero, hπ_sum] at hpart
    exact hpart⟩
  have hc_stat : IsStationaryMeasure (weightedAggMatrix P D Q) c := by
    rw [isStationaryMeasure_iff]
    ext j
    simp only [Matrix.vecMul, dotProduct]
    have hlhs : ∑ x : S, π x * ∑ y : S, Q x y * absorptionProb P D y j =
        ∑ i : Fin D.m, c i * weightedAggMatrix P D Q i j := by
      have hpart := sum_classes_add_transient D
        (fun x ↦ π x * ∑ y : S, Q x y * absorptionProb P D y j)
      rw [sum_transient_mul_eq_zero D hπ_tr, add_zero] at hpart
      rw [← hpart]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [weightedAggMatrix_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hdec := hπ_dec i x (mem_filter.mp hx).2
      dsimp only at hdec
      rw [hdec, mul_assoc]
    have hrhs : ∑ x : S, π x * absorptionProb P D x j = c j := by
      have hpart := sum_classes_add_transient D (fun x ↦ π x * absorptionProb P D x j)
      rw [sum_transient_mul_eq_zero D hπ_tr, add_zero] at hpart
      rw [← hpart]
      have hterm (i : Fin D.m) :
          (∑ x ∈ univ.filter (· ∈ D.classes i), π x * absorptionProb P D x j) =
            if i = j then c j else 0 := by
        by_cases hij : i = j
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hij h, hij]
          exact Finset.sum_congr rfl fun x hx ↦ by
            rw [absorptionProb_of_mem D (mem_filter.mp hx).2, mul_one]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
          exact Finset.sum_eq_zero fun x hx ↦ by
            rw [absorptionProb_of_mem_ne D hij (mem_filter.mp hx).2, mul_zero]
      simp_rw [hterm, Finset.sum_ite_eq', mem_univ, ite_true]
    rw [← hlhs, hπ_dot j, hrhs]
  have hc_eq : c = hΓ.stationary := hΓ.eq_stationary hc_prob hc_stat
  ext v
  by_cases hvT : v ∈ D.transientSet
  · rw [hπ_tr v hvT]
    exact (Finset.sum_eq_zero fun k _ ↦ by
      rw [classStationary_eq_zero_of_notMem P (D.classes k)
        ((D.mem_transientSet_iff v).mp hvT k), mul_zero]).symm
  · obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.mp (mem_iUnion_classes_of_notMem_transientSet D hvT)
    have hdec := hπ_dec k₀ v hk₀
    dsimp only at hdec
    rw [hdec]
    change c k₀ * classStationary P (D.classes k₀) v = _
    rw [hc_eq, sum_mul_classStationary_of_mem D hΓ.stationary hk₀]

/-- **General Zero-Noise Limit (Function-Space Form)**: as `ε ↓ 0`, `perturbedStationary hP hQ hΓ ε`
converges to `∑ k, hΓ.stationary k * classStationary P (D.classes k)`. -/
theorem tendsto_perturbedStationary {S : Type*} [Fintype S] [DecidableEq S]
    {P Q : Matrix S S ℝ} {D : ClosedClassDecomposition P}
    (hP : IsStochasticMatrix P) (hQ : IsStochasticMatrix Q)
    (hΓ : (weightedAggMatrix P D Q).IsUnichain) :
    Filter.Tendsto (perturbedStationary hP hQ hΓ) (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 fun v ↦ ∑ k : Fin D.m, hΓ.stationary k * classStationary P (D.classes k) v) := by
  let K : Set (S → ℝ) := Set.univ.pi fun _ : S ↦ Set.Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hmem : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      perturbedStationary hP hQ hΓ ε ∈ K := by
    refine Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun ε hε x _ ↦ ?_
    have hp := isProbDist_perturbedStationary hP hQ hΓ hε
    exact ⟨hp.nonneg x, hp.le_one x⟩
  exact IsCompact.le_nhds_of_unique_clusterPt hK (Filter.mem_map.mpr hmem)
    fun π _ hπ ↦ clusterPt_unique_limit hP hQ hΓ π hπ

/-- **Repaired General Zero-Noise Limit (Pointwise Form)**: for every closed communicating class
`D.classes k` and state `v ∈ D.classes k`, `π_ε v` converges as `ε ↓ 0` to
`classStationary P (D.classes k) v * hΓ.stationary k`. -/
theorem tendsto_perturbedStationary_general {S : Type*} [Fintype S] [DecidableEq S]
    {P Q : Matrix S S ℝ} {D : ClosedClassDecomposition P}
    (hP : IsStochasticMatrix P) (hQ : IsStochasticMatrix Q)
    (hΓ : (weightedAggMatrix P D Q).IsUnichain) {k : Fin D.m} {v : S} (hv : v ∈ D.classes k) :
    Filter.Tendsto (fun ε ↦ perturbedStationary hP hQ hΓ ε v) (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (classStationary P (D.classes k) v * hΓ.stationary k)) := by
  have hlim := ((continuous_apply v).tendsto _).comp (tendsto_perturbedStationary hP hQ hΓ)
  change Filter.Tendsto (fun ε ↦ perturbedStationary hP hQ hΓ ε v) (nhdsWithin 0 (Set.Ioi 0))
    (𝓝 (∑ j : Fin D.m, hΓ.stationary j * classStationary P (D.classes j) v)) at hlim
  rw [sum_mul_classStationary_of_mem D hΓ.stationary hv, mul_comm] at hlim
  exact hlim

/-- **Repaired General Zero-Noise Limit under Irreducible `weightedAggMatrix P D Q`**: corollary
matching the irreducible aggregated-chain formulation. -/
theorem tendsto_perturbedStationary_general_of_isIrreducible
    {S : Type*} [Fintype S] [DecidableEq S] {P Q : Matrix S S ℝ} {D : ClosedClassDecomposition P}
    (hP : IsStochasticMatrix P) (hQ : IsStochasticMatrix Q)
    (hΓIrr : (weightedAggMatrix P D Q).IsIrreducible) {π_Γ : Fin D.m → ℝ}
    (hπΓ : IsProbDist π_Γ ∧ IsStationaryMeasure (weightedAggMatrix P D Q) π_Γ)
    {k : Fin D.m} {v : S} (hv : v ∈ D.classes k) :
    let hΓ : (weightedAggMatrix P D Q).IsUnichain :=
      have : Nonempty (Fin D.m) := ⟨⟨0, D.m_pos⟩⟩
      hΓIrr.isUnichain (isStochasticMatrix_weightedAggMatrix hP D hQ)
    Filter.Tendsto (fun ε ↦ perturbedStationary hP hQ hΓ ε v) (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (classStationary P (D.classes k) v * π_Γ k)) := by
  have : Nonempty (Fin D.m) := ⟨⟨0, D.m_pos⟩⟩
  let hΓ := hΓIrr.isUnichain (isStochasticMatrix_weightedAggMatrix hP D hQ)
  rw [hΓ.eq_stationary hπΓ.1 hπΓ.2]
  exact tendsto_perturbedStationary_general hP hQ hΓ hv

/-- **Repaired General Zero-Noise Limit (Class-Mass Form)**: for every closed communicating class
`D.classes k`, the total stationary mass `∑ v ∈ filter (· ∈ D.classes k), π_ε v` converges as
`ε ↓ 0` to `hΓ.stationary k`. -/
theorem tendsto_perturbedStationary_classSum {S : Type*} [Fintype S] [DecidableEq S]
    {P Q : Matrix S S ℝ} {D : ClosedClassDecomposition P}
    (hP : IsStochasticMatrix P) (hQ : IsStochasticMatrix Q)
    (hΓ : (weightedAggMatrix P D Q).IsUnichain) (k : Fin D.m) :
    let _ := Classical.decPred (· ∈ D.classes k)
    Filter.Tendsto (fun ε ↦ ∑ v ∈ univ.filter (· ∈ D.classes k), perturbedStationary hP hQ hΓ ε v)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (hΓ.stationary k)) := by
  dsimp only
  classical
  have hsum := tendsto_finsetSum (univ.filter (· ∈ D.classes k)) fun v hv ↦
    tendsto_perturbedStationary_general hP hQ hΓ (mem_filter.mp hv).2
  have hval : (∑ v ∈ univ.filter (· ∈ D.classes k),
      classStationary P (D.classes k) v * hΓ.stationary k) = hΓ.stationary k := by
    rw [← Finset.sum_mul, sum_classStationary_mem_eq_one hP (D.isClosedClass k), one_mul]
  rwa [hval] at hsum

/-- **Zero-Noise Vanishing on Transient States**: for every `t ∈ D.transientSet`, `π_ε t`
converges to `0` as `ε ↓ 0`. -/
theorem tendsto_perturbedStationary_transient {S : Type*} [Fintype S] [DecidableEq S]
    {P Q : Matrix S S ℝ} {D : ClosedClassDecomposition P}
    (hP : IsStochasticMatrix P) (hQ : IsStochasticMatrix Q)
    (hΓ : (weightedAggMatrix P D Q).IsUnichain) {t : S} (ht : t ∈ D.transientSet) :
    Filter.Tendsto (fun ε ↦ perturbedStationary hP hQ hΓ ε t)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
  have hlim := ((continuous_apply t).tendsto _).comp (tendsto_perturbedStationary hP hQ hΓ)
  change Filter.Tendsto (fun ε ↦ perturbedStationary hP hQ hΓ ε t) (nhdsWithin 0 (Set.Ioi 0))
    (𝓝 (∑ k : Fin D.m, hΓ.stationary k * classStationary P (D.classes k) t)) at hlim
  have hval : (∑ k : Fin D.m, hΓ.stationary k * classStationary P (D.classes k) t) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      rw [classStationary_eq_zero_of_notMem P (D.classes k)
        ((D.mem_transientSet_iff t).mp ht k), mul_zero]
  rwa [hval] at hlim

end GeneralZeroNoiseLimit

/-! ### 4. Unweighted Block-Average Conditions and Personalized PageRank -/

section UnweightedAndPersonalized

/-- When `D.transientSet = ∅` and every closed class stationary distribution is uniform on its
class, `weightedAggMatrix P D Q` coincides with `unweightedAggMatrix D Q`. -/
theorem weightedAggMatrix_eq_unweightedAggMatrix_of_uniform
    {S : Type*} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ} (D : ClosedClassDecomposition P)
    (Q : Matrix S S ℝ) (hnoT : D.transientSet = ∅)
    (hunif : ∀ k : Fin D.m, ∀ x ∈ D.classes k,
      let _ := Classical.decPred (· ∈ D.classes k)
      classStationary P (D.classes k) x = 1 / ((univ.filter (· ∈ D.classes k)).card : ℝ)) :
    weightedAggMatrix P D Q = unweightedAggMatrix D Q := by
  classical
  ext i j
  have hsplit := weightedAggMatrix_apply_split P D Q i j
  have hunw := unweightedAggMatrix_apply D Q i j
  dsimp only at hsplit hunw
  rw [hsplit, hunw, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hu := hunif i x (mem_filter.mp hx).2
  dsimp only at hu
  rw [sum_filter_transientSet_eq_zero D hnoT, add_zero, hu]

/-- When `D.transientSet = ∅` and `Q` has constant class-to-class row sums on each closed class,
`weightedAggMatrix P D Q` coincides with `unweightedAggMatrix D Q`. -/
theorem weightedAggMatrix_eq_unweightedAggMatrix_of_rowConst
    {S : Type*} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    (D : ClosedClassDecomposition P) (Q : Matrix S S ℝ) (hnoT : D.transientSet = ∅)
    (hconst : ∀ i j : Fin D.m, ∀ x₁ ∈ D.classes i, ∀ x₂ ∈ D.classes i,
      let _ := Classical.decPred (· ∈ D.classes j)
      ∑ y ∈ univ.filter (· ∈ D.classes j), Q x₁ y =
        ∑ y ∈ univ.filter (· ∈ D.classes j), Q x₂ y) :
    weightedAggMatrix P D Q = unweightedAggMatrix D Q := by
  classical
  ext i j
  obtain ⟨x₀, hx₀⟩ := (D.isClosedClass i).nonempty
  set c : ℝ := ∑ y ∈ univ.filter (· ∈ D.classes j), Q x₀ y
  have hsplit := weightedAggMatrix_apply_split P D Q i j
  have hunw := unweightedAggMatrix_apply D Q i j
  dsimp only at hsplit hunw
  rw [hsplit, hunw]
  have hrow_eq : ∀ x ∈ univ.filter (· ∈ D.classes i),
      (∑ y ∈ univ.filter (· ∈ D.classes j), Q x y) = c := fun x hx ↦ by
    have hc := hconst i j x (mem_filter.mp hx).2 x₀ hx₀
    dsimp only at hc
    simpa only [Finset.filter_congr_decidable] using hc
  have h1 : (∑ x ∈ univ.filter (· ∈ D.classes i),
      classStationary P (D.classes i) x *
        ((∑ y ∈ univ.filter (· ∈ D.classes j), Q x y) +
          ∑ y ∈ univ.filter (· ∈ D.transientSet), Q x y * absorptionProb P D y j)) = c := by
    calc (∑ x ∈ univ.filter (· ∈ D.classes i),
            classStationary P (D.classes i) x *
              ((∑ y ∈ univ.filter (· ∈ D.classes j), Q x y) +
                ∑ y ∈ univ.filter (· ∈ D.transientSet), Q x y * absorptionProb P D y j))
        = (∑ x ∈ univ.filter (· ∈ D.classes i), classStationary P (D.classes i) x) * c := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            rw [sum_filter_transientSet_eq_zero D hnoT, add_zero]
            simpa only [Finset.filter_congr_decidable] using
              congrArg (classStationary P (D.classes i) x * ·) (hrow_eq x hx)
      _ = c := by rw [sum_classStationary_mem_eq_one hP (D.isClosedClass i), one_mul]
  have hcard_ne : ((univ.filter (· ∈ D.classes i)).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨x₀, mem_filter.mpr ⟨mem_univ x₀, hx₀⟩⟩).ne'
  have h2 : (1 / ((univ.filter (· ∈ D.classes i)).card : ℝ)) *
      ∑ x ∈ univ.filter (· ∈ D.classes i), ∑ y ∈ univ.filter (· ∈ D.classes j), Q x y = c := by
    have hsum_c : ∑ x ∈ univ.filter (· ∈ D.classes i),
        ∑ y ∈ univ.filter (· ∈ D.classes j), Q x y =
        ∑ _x ∈ univ.filter (· ∈ D.classes i), c :=
      Finset.sum_congr rfl fun x hx ↦ by
        simpa only [Finset.filter_congr_decidable] using hrow_eq x hx
    rw [hsum_c, Finset.sum_const, nsmul_eq_mul]
    field_simp [hcard_ne]
  rw [h1, h2]

/-- **Literal Unweighted Zero-Noise Limit under Sharp Sufficient Conditions**: when
`D.transientSet = ∅`, either class stationary distributions are uniform or `Q` has constant
class-to-class row sums, and `unweightedAggMatrix D Q` is irreducible, `perturbedMatrix P Q ε`
is irreducible for `ε ∈ (0, 1)` and its stationary distribution converges to the unweighted
block-average limit. -/
theorem tendsto_perturbedStationary_unweighted
    {S : Type*} [Fintype S] [DecidableEq S] {P Q : Matrix S S ℝ} {D : ClosedClassDecomposition P}
    (hP : IsStochasticMatrix P) (hQ : IsStochasticMatrix Q) (hnoT : D.transientSet = ∅)
    (hcond :
      (∀ k : Fin D.m, ∀ x ∈ D.classes k,
        let _ := Classical.decPred (· ∈ D.classes k)
        classStationary P (D.classes k) x = 1 / ((univ.filter (· ∈ D.classes k)).card : ℝ)) ∨
      (∀ i j : Fin D.m, ∀ x₁ ∈ D.classes i, ∀ x₂ ∈ D.classes i,
        let _ := Classical.decPred (· ∈ D.classes j)
        ∑ y ∈ univ.filter (· ∈ D.classes j), Q x₁ y =
          ∑ y ∈ univ.filter (· ∈ D.classes j), Q x₂ y))
    (hΓQ : (unweightedAggMatrix D Q).IsIrreducible) {π_Γ : Fin D.m → ℝ}
    (hπΓ : IsProbDist π_Γ ∧ IsStationaryMeasure (unweightedAggMatrix D Q) π_Γ) :
    have hEq : weightedAggMatrix P D Q = unweightedAggMatrix D Q :=
      hcond.elim (weightedAggMatrix_eq_unweightedAggMatrix_of_uniform D Q hnoT)
        (weightedAggMatrix_eq_unweightedAggMatrix_of_rowConst hP D Q hnoT)
    let hΓ : (weightedAggMatrix P D Q).IsUnichain :=
      have : Nonempty (Fin D.m) := ⟨⟨0, D.m_pos⟩⟩
      (hEq ▸ hΓQ).isUnichain (isStochasticMatrix_weightedAggMatrix hP D hQ)
    (∀ ε ∈ Set.Ioo (0 : ℝ) 1, (perturbedMatrix P Q ε).IsIrreducible) ∧
      (∀ {k : Fin D.m} {v : S}, v ∈ D.classes k →
        Filter.Tendsto (fun ε ↦ perturbedStationary hP hQ hΓ ε v) (nhdsWithin 0 (Set.Ioi 0))
          (𝓝 (classStationary P (D.classes k) v * π_Γ k))) ∧
      (∀ k : Fin D.m,
        let _ := Classical.decPred (· ∈ D.classes k)
        Filter.Tendsto
          (fun ε ↦ ∑ v ∈ univ.filter (· ∈ D.classes k), perturbedStationary hP hQ hΓ ε v)
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (π_Γ k))) := by
  have : Nonempty (Fin D.m) := ⟨⟨0, D.m_pos⟩⟩
  have hEq : weightedAggMatrix P D Q = unweightedAggMatrix D Q :=
    hcond.elim (weightedAggMatrix_eq_unweightedAggMatrix_of_uniform D Q hnoT)
      (weightedAggMatrix_eq_unweightedAggMatrix_of_rowConst hP D Q hnoT)
  have hΓIrr : (weightedAggMatrix P D Q).IsIrreducible := hEq ▸ hΓQ
  let hΓ := hΓIrr.isUnichain (isStochasticMatrix_weightedAggMatrix hP D hQ)
  have heq_stat : π_Γ = hΓ.stationary := hΓ.eq_stationary hπΓ.1 (hEq ▸ hπΓ.2)
  refine ⟨fun ε hε ↦ isIrreducible_perturbedMatrix_of_noTransient hP hQ hnoT hΓIrr hε,
    fun {k v} hv ↦ ?_, fun k ↦ ?_⟩
  · rw [heq_stat]; exact tendsto_perturbedStationary_general hP hQ hΓ hv
  · dsimp only; rw [heq_stat]; exact tendsto_perturbedStationary_classSum hP hQ hΓ k

/-- Rank-one personalized PageRank teleportation matrix `Q x y = ν y`. -/
def personalizedPageRankMatrix {S : Type*} (ν : S → ℝ) : Matrix S S ℝ :=
  Matrix.of fun _ y ↦ ν y

/-- Definitional equality for `personalizedPageRankMatrix`. -/
theorem personalizedPageRankMatrix_def {S : Type*} (ν : S → ℝ) :
    personalizedPageRankMatrix ν = Matrix.of fun _ y ↦ ν y := by rfl

/-- Entrywise evaluation of `personalizedPageRankMatrix`. -/
@[simp, grind =]
theorem personalizedPageRankMatrix_apply {S : Type*} (ν : S → ℝ) (x y : S) :
    personalizedPageRankMatrix ν x y = ν y := by rfl

/-- `personalizedPageRankMatrix ν` is row-stochastic whenever `ν` is a probability distribution. -/
theorem isStochasticMatrix_personalizedPageRankMatrix {S : Type*} [Fintype S]
    {ν : S → ℝ} (hν : IsProbDist ν) : IsStochasticMatrix (personalizedPageRankMatrix ν) :=
  ⟨fun _ y ↦ hν.nonneg y, fun _ ↦ hν.sum_eq_one⟩

/-- Explicit row-constant formula for `weightedAggMatrix P D (personalizedPageRankMatrix ν)`. -/
theorem weightedAggMatrix_personalizedPageRankMatrix
    {S : Type*} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    (D : ClosedClassDecomposition P) (ν : S → ℝ) (i j : Fin D.m) :
    let _ := Classical.decPred (· ∈ D.classes j)
    let _ := Classical.decPred (· ∈ D.transientSet)
    weightedAggMatrix P D (personalizedPageRankMatrix ν) i j =
      (∑ y ∈ univ.filter (· ∈ D.classes j), ν y) +
        ∑ t ∈ univ.filter (· ∈ D.transientSet), ν t * absorptionProb P D t j := by
  dsimp only
  classical
  have hsplit := weightedAggMatrix_apply_split P D (personalizedPageRankMatrix ν) i j
  dsimp only at hsplit
  rw [hsplit]
  simp only [personalizedPageRankMatrix_apply, ← Finset.sum_mul,
    sum_classStationary_mem_eq_one hP (D.isClosedClass i), one_mul]

private lemma constRows_unichain_stationary {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} (hM : IsStochasticMatrix M) (w : α → ℝ)
    (hw_prob : IsProbDist w) (hrow : ∀ i j : α, M i j = w j) :
    M.IsUnichain ∧ ∀ h : M.IsUnichain, h.stationary = w := by
  have hpos : ∃ k : α, 0 < w k := by
    by_contra! hle
    have hsum_le : ∑ j : α, w j ≤ 0 := Finset.sum_nonpos fun j _ ↦ hle j
    linarith [hw_prob.sum_eq_one]
  obtain ⟨k₀, hk₀⟩ := hpos
  have hUni : M.IsUnichain := by
    rw [Matrix.isUnichain_iff_exists_forall_pow_pos hM]
    exact ⟨k₀, fun i ↦ ⟨1, by rw [pow_one, hrow i k₀]; exact hk₀⟩⟩
  refine ⟨hUni, fun h ↦ ?_⟩
  have hw_stat : IsStationaryMeasure M w := by
    rw [isStationaryMeasure_iff]
    ext j
    simp only [Matrix.vecMul, dotProduct, hrow _ j, ← Finset.sum_mul, hw_prob.sum_eq_one,
      one_mul]
  exact (h.eq_stationary hw_prob hw_stat).symm

private lemma isProbDist_personalizedPageRankWeight {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (D : ClosedClassDecomposition P)
    [DecidablePred (· ∈ D.transientSet)] [∀ j, DecidablePred (· ∈ D.classes j)]
    {ν : S → ℝ} (hν : IsProbDist ν) :
    IsProbDist fun j : Fin D.m ↦
      (∑ y ∈ univ.filter (· ∈ D.classes j), ν y) +
        ∑ t ∈ univ.filter (· ∈ D.transientSet), ν t * absorptionProb P D t j := by
  refine ⟨fun j ↦ add_nonneg (Finset.sum_nonneg fun y _ ↦ hν.nonneg y)
    (Finset.sum_nonneg fun t _ ↦ mul_nonneg (hν.nonneg t) (absorptionProb_nonneg hP D t j)), ?_⟩
  simp only [Finset.sum_add_distrib]
  have htr : (∑ j : Fin D.m, ∑ t ∈ univ.filter (· ∈ D.transientSet),
      ν t * absorptionProb P D t j) = ∑ t ∈ univ.filter (· ∈ D.transientSet), ν t := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← Finset.mul_sum, sum_absorptionProb_eq_one hP D t, mul_one]
  rw [htr, sum_classes_add_transient D ν, hν.sum_eq_one]

/-- For any probability distribution `ν`, `weightedAggMatrix P D (personalizedPageRankMatrix ν)` is
unichain. -/
theorem isUnichain_weightedAggMatrix_personalizedPageRankMatrix
    {S : Type*} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    (D : ClosedClassDecomposition P) {ν : S → ℝ} (hν : IsProbDist ν) :
    (weightedAggMatrix P D (personalizedPageRankMatrix ν)).IsUnichain := by
  classical
  have hM := isStochasticMatrix_weightedAggMatrix hP D
    (isStochasticMatrix_personalizedPageRankMatrix hν)
  exact (constRows_unichain_stationary hM _ (isProbDist_personalizedPageRankWeight hP D hν)
    fun i j ↦ by
      have h := weightedAggMatrix_personalizedPageRankMatrix hP D ν i j
      dsimp only at h; rw [h]).1

/-- Explicit stationary distribution of `weightedAggMatrix P D (personalizedPageRankMatrix ν)`. -/
theorem stationary_weightedAggMatrix_personalizedPageRankMatrix
    {S : Type*} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    (D : ClosedClassDecomposition P) {ν : S → ℝ} (hν : IsProbDist ν) (j : Fin D.m) :
    let _ := Classical.decPred (· ∈ D.classes j)
    let _ := Classical.decPred (· ∈ D.transientSet)
    (isUnichain_weightedAggMatrix_personalizedPageRankMatrix hP D hν).stationary j =
      (∑ y ∈ univ.filter (· ∈ D.classes j), ν y) +
        ∑ t ∈ univ.filter (· ∈ D.transientSet), ν t * absorptionProb P D t j := by
  dsimp only; classical
  have hM := isStochasticMatrix_weightedAggMatrix hP D
    (isStochasticMatrix_personalizedPageRankMatrix hν)
  have heq := congrFun ((constRows_unichain_stationary hM _
    (isProbDist_personalizedPageRankWeight hP D hν) fun i k ↦ by
      have h := weightedAggMatrix_personalizedPageRankMatrix hP D ν i k
      dsimp only at h; rw [h]).2
    (isUnichain_weightedAggMatrix_personalizedPageRankMatrix hP D hν)) j
  rw [heq]

/-- **Personalized PageRank Zero-Noise Limit**: for any personalization distribution `ν` and
`v ∈ D.classes k`, the perturbed stationary distribution converges as `ε ↓ 0` to
`((∑ y ∈ C_k, ν y) + ∑ t ∈ T, ν t * absorptionProb P D t k) * classStationary P (D.classes k) v`.
-/
theorem tendsto_personalizedPageRank {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (D : ClosedClassDecomposition P)
    {ν : S → ℝ} (hν : IsProbDist ν) {k : Fin D.m} {v : S} (hv : v ∈ D.classes k) :
    let _ := Classical.decPred (· ∈ D.classes k)
    let _ := Classical.decPred (· ∈ D.transientSet)
    Filter.Tendsto
      (fun ε ↦ perturbedStationary hP (isStochasticMatrix_personalizedPageRankMatrix hν)
        (isUnichain_weightedAggMatrix_personalizedPageRankMatrix hP D hν) ε v)
      (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (((∑ y ∈ univ.filter (· ∈ D.classes k), ν y) +
        ∑ t ∈ univ.filter (· ∈ D.transientSet), ν t * absorptionProb P D t k) *
        classStationary P (D.classes k) v)) := by
  dsimp only
  have hlim := tendsto_perturbedStationary_general hP
    (isStochasticMatrix_personalizedPageRankMatrix hν)
    (isUnichain_weightedAggMatrix_personalizedPageRankMatrix hP D hν) hv
  have hst := stationary_weightedAggMatrix_personalizedPageRankMatrix hP D hν k
  dsimp only at hst
  rw [hst, mul_comm] at hlim
  exact hlim

/-- **Personalized PageRank Class-Mass Limit**: for any personalization distribution `ν`, the
stationary mass of `D.classes k` converges as `ε ↓ 0` to
`(∑ y ∈ C_k, ν y) + ∑ t ∈ T, ν t * absorptionProb P D t k`. -/
theorem tendsto_personalizedPageRank_classSum {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (D : ClosedClassDecomposition P)
    {ν : S → ℝ} (hν : IsProbDist ν) (k : Fin D.m) :
    let _ := Classical.decPred (· ∈ D.classes k)
    let _ := Classical.decPred (· ∈ D.transientSet)
    Filter.Tendsto
      (fun ε ↦ ∑ v ∈ univ.filter (· ∈ D.classes k),
        perturbedStationary hP (isStochasticMatrix_personalizedPageRankMatrix hν)
          (isUnichain_weightedAggMatrix_personalizedPageRankMatrix hP D hν) ε v)
      (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 ((∑ y ∈ univ.filter (· ∈ D.classes k), ν y) +
        ∑ t ∈ univ.filter (· ∈ D.transientSet), ν t * absorptionProb P D t k)) := by
  dsimp only
  have hlim := tendsto_perturbedStationary_classSum hP
    (isStochasticMatrix_personalizedPageRankMatrix hν)
    (isUnichain_weightedAggMatrix_personalizedPageRankMatrix hP D hν) k
  have hst := stationary_weightedAggMatrix_personalizedPageRankMatrix hP D hν k
  dsimp only at hlim hst
  rwa [hst] at hlim

/-- **Personalized PageRank Limit when `ν` Vanishes on Transient States**: when
`∀ t ∈ D.transientSet, ν t = 0`, the limit on `v ∈ D.classes k` simplifies to
`(∑ y ∈ C_k, ν y) * classStationary P (D.classes k) v`. -/
theorem tendsto_personalizedPageRank_of_transient_eq_zero
    {S : Type*} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    (D : ClosedClassDecomposition P) {ν : S → ℝ} (hν : IsProbDist ν)
    (hνT : ∀ t ∈ D.transientSet, ν t = 0) {k : Fin D.m} {v : S} (hv : v ∈ D.classes k) :
    let _ := Classical.decPred (· ∈ D.classes k)
    Filter.Tendsto
      (fun ε ↦ perturbedStationary hP (isStochasticMatrix_personalizedPageRankMatrix hν)
        (isUnichain_weightedAggMatrix_personalizedPageRankMatrix hP D hν) ε v)
      (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 ((∑ y ∈ univ.filter (· ∈ D.classes k), ν y) * classStationary P (D.classes k) v)) := by
  dsimp only; classical
  have hlim := tendsto_personalizedPageRank hP D hν hv
  dsimp only at hlim
  rw [sum_transient_mul_eq_zero D hνT, add_zero] at hlim
  simpa only [Finset.filter_congr_decidable] using hlim

end UnweightedAndPersonalized

/-! ### 5. Repaired Uniform PageRank Limit and Equal-Weight Specialization -/

section UniformPageRank

/-- Uniform Google teleportation matrix `(1 / |S|) • J` on a finite state space `S`. -/
noncomputable def uniformPerturbMatrix (S : Type*) [Fintype S] : Matrix S S ℝ :=
  Matrix.of fun _ _ ↦ 1 / (Fintype.card S : ℝ)

/-- Definitional equality for `uniformPerturbMatrix`. -/
theorem uniformPerturbMatrix_def (S : Type*) [Fintype S] :
    uniformPerturbMatrix S = Matrix.of fun _ _ ↦ 1 / (Fintype.card S : ℝ) := by rfl

/-- Entrywise evaluation of `uniformPerturbMatrix`. -/
@[simp, grind =]
theorem uniformPerturbMatrix_apply (S : Type*) [Fintype S] (i j : S) :
    uniformPerturbMatrix S i j = 1 / (Fintype.card S : ℝ) := by rfl

/-- `uniformPerturbMatrix S` is row-stochastic on any nonempty finite state space `S`. -/
theorem isStochasticMatrix_uniformPerturbMatrix (S : Type*) [Fintype S] [Nonempty S] :
    IsStochasticMatrix (uniformPerturbMatrix S) := by
  refine ⟨fun _ _ ↦ div_nonneg zero_le_one (Nat.cast_nonneg _), fun _ ↦ ?_⟩
  simp [Nat.cast_ne_zero.mpr Fintype.card_ne_zero]

/-- For every `ε ∈ (0, 1)`, the uniform PageRank matrix `(1 - ε) P + (ε / |S|) J` is irreducible.
-/
theorem isIrreducible_perturbedMatrix_uniform {S : Type*} [Fintype S] [Nonempty S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    (perturbedMatrix P (uniformPerturbMatrix S) ε).IsIrreducible := by
  classical
  have hst := isStochasticMatrix_perturbedMatrix hP
    (isStochasticMatrix_uniformPerturbMatrix S) (Set.Ioo_subset_Icc_self hε)
  rw [Matrix.isIrreducible_iff_exists_pow_pos hst.nonneg]
  intro i j
  refine ⟨1, Nat.one_pos, ?_⟩
  rw [pow_one, perturbedMatrix_apply, uniformPerturbMatrix_apply]
  have h1 : 0 ≤ (1 - ε) * P i j := mul_nonneg (sub_nonneg.mpr hε.2.le) (hP.nonneg i j)
  have hcard : (0 : ℝ) < Fintype.card S := Nat.cast_pos.mpr Fintype.card_pos
  linarith [mul_pos hε.1 (one_div_pos.mpr hcard)]

/-- Explicit row-constant formula for `weightedAggMatrix P D (uniformPerturbMatrix S)`: every row
equals `j ↦ (|D.classes j| + ∑ t ∈ D.transientSet, absorptionProb P D t j) / |S|`. -/
theorem weightedAggMatrix_uniformPerturbMatrix {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (D : ClosedClassDecomposition P)
    (i j : Fin D.m) :
    let _ := Classical.decPred (· ∈ D.classes j)
    let _ := Classical.decPred (· ∈ D.transientSet)
    weightedAggMatrix P D (uniformPerturbMatrix S) i j =
      (((univ.filter (· ∈ D.classes j)).card : ℝ) +
        ∑ t ∈ univ.filter (· ∈ D.transientSet), absorptionProb P D t j) /
        (Fintype.card S : ℝ) := by
  dsimp only
  change weightedAggMatrix P D
    (personalizedPageRankMatrix fun _ : S ↦ 1 / (Fintype.card S : ℝ)) i j = _
  have hp := weightedAggMatrix_personalizedPageRankMatrix hP D
    (fun _ : S ↦ 1 / (Fintype.card S : ℝ)) i j
  dsimp only at hp
  rw [hp]
  simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  ring

/-- For any stochastic matrix `P` and decomposition `D`, `weightedAggMatrix P D
(uniformPerturbMatrix S)` is irreducible (hence unichain). -/
theorem isIrreducible_weightedAggMatrix_uniform {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (D : ClosedClassDecomposition P) :
    (weightedAggMatrix P D (uniformPerturbMatrix S)).IsIrreducible := by
  classical
  obtain ⟨x₀, _⟩ := (D.isClosedClass ⟨0, D.m_pos⟩).nonempty
  have : Nonempty S := ⟨x₀⟩
  have hst := isStochasticMatrix_weightedAggMatrix hP D
    (isStochasticMatrix_uniformPerturbMatrix S)
  rw [Matrix.isIrreducible_iff_exists_pow_pos hst.nonneg]
  intro i j
  refine ⟨1, Nat.one_pos, ?_⟩
  rw [pow_one, weightedAggMatrix_uniformPerturbMatrix hP D i j]
  obtain ⟨yj, hyj⟩ := (D.isClosedClass j).nonempty
  have hcard : 0 < (univ.filter (· ∈ D.classes j)).card :=
    Finset.card_pos.mpr ⟨yj, mem_filter.mpr ⟨mem_univ yj, hyj⟩⟩
  have htr : 0 ≤ ∑ t ∈ univ.filter (· ∈ D.transientSet), absorptionProb P D t j :=
    Finset.sum_nonneg fun t _ ↦ absorptionProb_nonneg hP D t j
  positivity

/-- For any stochastic matrix `P` and decomposition `D`, `weightedAggMatrix P D
(uniformPerturbMatrix S)` is unichain. -/
theorem isUnichain_weightedAggMatrix_uniform {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (D : ClosedClassDecomposition P) :
    (weightedAggMatrix P D (uniformPerturbMatrix S)).IsUnichain := by
  obtain ⟨x₀, _⟩ := (D.isClosedClass ⟨0, D.m_pos⟩).nonempty
  have : Nonempty S := ⟨x₀⟩
  have : Nonempty (Fin D.m) := ⟨⟨0, D.m_pos⟩⟩
  exact (isIrreducible_weightedAggMatrix_uniform hP D).isUnichain
    (isStochasticMatrix_weightedAggMatrix hP D (isStochasticMatrix_uniformPerturbMatrix S))

/-- Explicit stationary distribution of `weightedAggMatrix P D (uniformPerturbMatrix S)`. -/
theorem stationary_weightedAggMatrix_uniform {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (D : ClosedClassDecomposition P)
    (j : Fin D.m) :
    let _ := Classical.decPred (· ∈ D.classes j)
    let _ := Classical.decPred (· ∈ D.transientSet)
    (isUnichain_weightedAggMatrix_uniform hP D).stationary j =
      (((univ.filter (· ∈ D.classes j)).card : ℝ) +
        ∑ t ∈ univ.filter (· ∈ D.transientSet), absorptionProb P D t j) /
        (Fintype.card S : ℝ) := by
  dsimp only; classical
  obtain ⟨x₀, _⟩ := (D.isClosedClass ⟨0, D.m_pos⟩).nonempty
  have : Nonempty S := ⟨x₀⟩
  let u : S → ℝ := fun _ ↦ 1 / (Fintype.card S : ℝ)
  have hu : IsProbDist u := ⟨fun _ ↦ div_nonneg zero_le_one (Nat.cast_nonneg _), by
    simp [u, Nat.cast_ne_zero.mpr Fintype.card_ne_zero]⟩
  have hstat := stationary_weightedAggMatrix_personalizedPageRankMatrix hP D hu j
  dsimp only at hstat
  have h1 : (∑ y ∈ univ.filter (· ∈ D.classes j), u y) +
      ∑ t ∈ univ.filter (· ∈ D.transientSet), u t * absorptionProb P D t j =
      (((univ.filter (· ∈ D.classes j)).card : ℝ) +
        ∑ t ∈ univ.filter (· ∈ D.transientSet), absorptionProb P D t j) /
        (Fintype.card S : ℝ) := by
    simp only [u, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]; ring
  rw [← h1]; exact hstat

/-- **Repaired Uniform PageRank Zero-Noise Limit (Pointwise Form)**: for `v ∈ D.classes k`,
`π_ε v` converges as `ε ↓ 0` to
`((|C_k| + ∑ t ∈ T, absorptionProb P D t k) / |S|) * classStationary P (D.classes k) v`. -/
theorem tendsto_perturbedStationary_uniform {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (D : ClosedClassDecomposition P)
    {k : Fin D.m} {v : S} (hv : v ∈ D.classes k) :
    let _ := Classical.decPred (· ∈ D.classes k)
    let _ := Classical.decPred (· ∈ D.transientSet)
    Filter.Tendsto
      (fun ε ↦ perturbedStationary hP (isStochasticMatrix_uniformPerturbMatrix S)
        (isUnichain_weightedAggMatrix_uniform hP D) ε v)
      (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (((((univ.filter (· ∈ D.classes k)).card : ℝ) +
        ∑ t ∈ univ.filter (· ∈ D.transientSet), absorptionProb P D t k) /
        (Fintype.card S : ℝ)) * classStationary P (D.classes k) v)) := by
  dsimp only
  have hlim := tendsto_perturbedStationary_general hP
    (isStochasticMatrix_uniformPerturbMatrix S) (isUnichain_weightedAggMatrix_uniform hP D) hv
  have hst := stationary_weightedAggMatrix_uniform hP D k
  dsimp only at hst
  rw [hst, mul_comm] at hlim
  exact hlim

/-- **Repaired Uniform PageRank Zero-Noise Limit (Class-Mass Form)**: for every `k : Fin D.m`,
the stationary mass of `D.classes k` converges as `ε ↓ 0` to
`(|D.classes k| + ∑ t ∈ D.transientSet, absorptionProb P D t k) / |S|`. -/
theorem tendsto_perturbedStationary_uniform_classSum
    {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (D : ClosedClassDecomposition P)
    (k : Fin D.m) :
    let _ := Classical.decPred (· ∈ D.classes k)
    let _ := Classical.decPred (· ∈ D.transientSet)
    Filter.Tendsto
      (fun ε ↦ ∑ v ∈ univ.filter (· ∈ D.classes k),
        perturbedStationary hP (isStochasticMatrix_uniformPerturbMatrix S)
          (isUnichain_weightedAggMatrix_uniform hP D) ε v)
      (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 ((((univ.filter (· ∈ D.classes k)).card : ℝ) +
        ∑ t ∈ univ.filter (· ∈ D.transientSet), absorptionProb P D t k) /
        (Fintype.card S : ℝ))) := by
  dsimp only
  have hlim := tendsto_perturbedStationary_classSum hP
    (isStochasticMatrix_uniformPerturbMatrix S) (isUnichain_weightedAggMatrix_uniform hP D) k
  have hst := stationary_weightedAggMatrix_uniform hP D k
  dsimp only at hlim hst
  rwa [hst] at hlim

/-- **Uniform PageRank Limit without Transient States**: when `D.transientSet = ∅`, for
`v ∈ D.classes k`, `π_ε v` converges as `ε ↓ 0` to
`(|D.classes k| / |S|) * classStationary P (D.classes k) v` and the class mass converges to
`|D.classes k| / |S|`. -/
theorem tendsto_perturbedStationary_uniform_noTransient
    {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (D : ClosedClassDecomposition P)
    (hnoT : D.transientSet = ∅) :
    (∀ {k : Fin D.m} {v : S}, v ∈ D.classes k →
      let _ := Classical.decPred (· ∈ D.classes k)
      Filter.Tendsto
        (fun ε ↦ perturbedStationary hP (isStochasticMatrix_uniformPerturbMatrix S)
          (isUnichain_weightedAggMatrix_uniform hP D) ε v)
        (nhdsWithin 0 (Set.Ioi 0))
        (𝓝 ((((univ.filter (· ∈ D.classes k)).card : ℝ) / (Fintype.card S : ℝ)) *
          classStationary P (D.classes k) v))) ∧
    (∀ k : Fin D.m,
      let _ := Classical.decPred (· ∈ D.classes k)
      Filter.Tendsto
        (fun ε ↦ ∑ v ∈ univ.filter (· ∈ D.classes k),
          perturbedStationary hP (isStochasticMatrix_uniformPerturbMatrix S)
            (isUnichain_weightedAggMatrix_uniform hP D) ε v)
        (nhdsWithin 0 (Set.Ioi 0))
        (𝓝 (((univ.filter (· ∈ D.classes k)).card : ℝ) / (Fintype.card S : ℝ)))) := by
  classical
  refine ⟨fun {k v} hv ↦ ?_, fun k ↦ ?_⟩
  · dsimp only
    have hlim := tendsto_perturbedStationary_uniform hP D hv
    dsimp only at hlim
    rw [sum_filter_transientSet_eq_zero D hnoT, add_zero] at hlim
    simpa only [Finset.filter_congr_decidable] using hlim
  · dsimp only
    have hlim := tendsto_perturbedStationary_uniform_classSum hP D k
    dsimp only at hlim
    rw [sum_filter_transientSet_eq_zero D hnoT, add_zero] at hlim
    simpa only [Finset.filter_congr_decidable] using hlim

/-- **Uniform PageRank Limit under Equal Class-Plus-Absorption Weights**: when all closed
classes have equal class-plus-absorption weights
`|D.classes i| + ∑ t ∈ D.transientSet, absorptionProb P D t i`, `π_ε v` converges to
`classStationary P (D.classes k) v / D.m` and each class mass converges to `1 / D.m`. -/
theorem tendsto_perturbedStationary_uniform_equalWeight
    {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (D : ClosedClassDecomposition P)
    (heq : ∀ i j : Fin D.m,
      let _ := Classical.decPred (· ∈ D.classes i)
      let _ := Classical.decPred (· ∈ D.classes j)
      let _ := Classical.decPred (· ∈ D.transientSet)
      ((univ.filter (· ∈ D.classes i)).card : ℝ) +
          ∑ t ∈ univ.filter (· ∈ D.transientSet), absorptionProb P D t i =
        ((univ.filter (· ∈ D.classes j)).card : ℝ) +
          ∑ t ∈ univ.filter (· ∈ D.transientSet), absorptionProb P D t j) :
    (∀ {k : Fin D.m} {v : S}, v ∈ D.classes k →
      Filter.Tendsto
        (fun ε ↦ perturbedStationary hP (isStochasticMatrix_uniformPerturbMatrix S)
          (isUnichain_weightedAggMatrix_uniform hP D) ε v)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (classStationary P (D.classes k) v / (D.m : ℝ)))) ∧
    (∀ k : Fin D.m,
      let _ := Classical.decPred (· ∈ D.classes k)
      Filter.Tendsto
        (fun ε ↦ ∑ v ∈ univ.filter (· ∈ D.classes k),
          perturbedStationary hP (isStochasticMatrix_uniformPerturbMatrix S)
            (isUnichain_weightedAggMatrix_uniform hP D) ε v)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (1 / (D.m : ℝ)))) := by
  have hw_eq : ∀ k : Fin D.m,
      let _ := Classical.decPred (· ∈ D.classes k)
      let _ := Classical.decPred (· ∈ D.transientSet)
      (((univ.filter (· ∈ D.classes k)).card : ℝ) +
        ∑ t ∈ univ.filter (· ∈ D.transientSet), absorptionProb P D t k) /
        (Fintype.card S : ℝ) = 1 / (D.m : ℝ) := by
    intro k; dsimp only; classical
    have hsum1 := (isUnichain_weightedAggMatrix_uniform hP D).isProbDist_stationary.sum_eq_one
    have hst : ∀ j : Fin D.m,
        (isUnichain_weightedAggMatrix_uniform hP D).stationary j =
          (((univ.filter (· ∈ D.classes j)).card : ℝ) +
            ∑ t ∈ univ.filter (· ∈ D.transientSet), absorptionProb P D t j) /
            (Fintype.card S : ℝ) := fun j ↦ by
      have h := stationary_weightedAggMatrix_uniform hP D j
      dsimp only at h; rw [h]
    simp_rw [hst] at hsum1
    have hconst : ∀ j : Fin D.m,
        (((univ.filter (· ∈ D.classes j)).card : ℝ) +
          ∑ t ∈ univ.filter (· ∈ D.transientSet), absorptionProb P D t j) /
          (Fintype.card S : ℝ) =
        (((univ.filter (· ∈ D.classes k)).card : ℝ) +
          ∑ t ∈ univ.filter (· ∈ D.transientSet), absorptionProb P D t k) /
          (Fintype.card S : ℝ) := fun j ↦ by
      have hj := heq j k; dsimp only at hj; rw [hj]
    rw [Finset.sum_congr rfl fun j _ ↦ hconst j, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul] at hsum1
    have hm_ne : (D.m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr D.m_pos.ne'
    calc (((univ.filter (· ∈ D.classes k)).card : ℝ) +
            ∑ t ∈ univ.filter (· ∈ D.transientSet), absorptionProb P D t k) /
            (Fintype.card S : ℝ)
        = ((D.m : ℝ) * ((((univ.filter (· ∈ D.classes k)).card : ℝ) +
            ∑ t ∈ univ.filter (· ∈ D.transientSet), absorptionProb P D t k) /
            (Fintype.card S : ℝ))) / (D.m : ℝ) := by field_simp [hm_ne]
      _ = 1 / (D.m : ℝ) := by rw [hsum1]
  refine ⟨fun {k v} hv ↦ ?_, fun k ↦ ?_⟩
  · have hlim := tendsto_perturbedStationary_uniform hP D hv
    have hwk := hw_eq k
    dsimp only at hlim hwk
    rw [hwk] at hlim
    simpa [div_eq_inv_mul, mul_comm] using hlim
  · dsimp only
    have hlim := tendsto_perturbedStationary_uniform_classSum hP D k
    have hwk := hw_eq k
    dsimp only at hlim hwk
    rwa [hwk] at hlim

/-- **Uniform PageRank Limit under No Transient States and Equal Class Cardinalities**: when
`D.transientSet = ∅` and all closed classes have equal cardinality, `π_ε v` converges to
`classStationary P (D.classes k) v / D.m` and each class mass converges to `1 / D.m`. -/
theorem tendsto_perturbedStationary_uniform_equalSize
    {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (D : ClosedClassDecomposition P)
    (hnoT : D.transientSet = ∅)
    (heq : ∀ i j : Fin D.m,
      let _ := Classical.decPred (· ∈ D.classes i)
      let _ := Classical.decPred (· ∈ D.classes j)
      (univ.filter (· ∈ D.classes i)).card = (univ.filter (· ∈ D.classes j)).card) :
    (∀ {k : Fin D.m} {v : S}, v ∈ D.classes k →
      Filter.Tendsto
        (fun ε ↦ perturbedStationary hP (isStochasticMatrix_uniformPerturbMatrix S)
          (isUnichain_weightedAggMatrix_uniform hP D) ε v)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (classStationary P (D.classes k) v / (D.m : ℝ)))) ∧
    (∀ k : Fin D.m,
      let _ := Classical.decPred (· ∈ D.classes k)
      Filter.Tendsto
        (fun ε ↦ ∑ v ∈ univ.filter (· ∈ D.classes k),
          perturbedStationary hP (isStochasticMatrix_uniformPerturbMatrix S)
            (isUnichain_weightedAggMatrix_uniform hP D) ε v)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (1 / (D.m : ℝ)))) := by
  refine tendsto_perturbedStationary_uniform_equalWeight hP D fun i j ↦ ?_
  dsimp only; classical
  have hij := heq i j
  dsimp only at hij
  rw [sum_filter_transientSet_eq_zero D hnoT, sum_filter_transientSet_eq_zero D hnoT,
    add_zero, add_zero, hij]

end UniformPageRank

attribute [nolint defsWithUnderscore] perturbedMatrix weightedAggMatrix unweightedAggMatrix
  perturbedStationary personalizedPageRankMatrix uniformPerturbMatrix

end Papers.arxiv_2503_05137
