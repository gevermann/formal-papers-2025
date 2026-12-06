module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Dupre la Tour, Kaito Fujii,
   "Discrepancy And Fair Division For Non-Additive Valuations", arXiv:2509.16802,
   https://arxiv.org/abs/2509.16802. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.GameTheory.FairDivision.Indivisible.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.NNReal.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Non-Additive Discrepancy and Fair Division

Core definitions and basic API lemmas for Max Dupre la Tour and Kaito Fujii,
*Discrepancy And Fair Division For Non-Additive Valuations* (`arXiv:2509.16802`):

- Section 2 (`main.tex:204-242`): valuations, bounded marginals, multilinear extensions,
  `$k$`-colorings, fractional `$k$`-colorings, and multi-color discrepancy.
- Section 3 (`main.tex:368-376`): continuous set functions on disjoint unions of intervals in
  `$[0, 1)$` and `$k$`-bundle interval partitions.
- Section 4 (`main.tex:413-440`): transfer-imbalance and `$k$`-color transfer-discrepancy.
- Section 5 (`main.tex:506-529`): envy-freeness with monetary payments, envy-freeability,
  welfare maximization over bundle reassignments, and the envy graph.

## Main definitions

* `Papers.arxiv_2509_16802.Valuation`
* `Papers.arxiv_2509_16802.HasBoundedMarginals`
* `Papers.arxiv_2509_16802.multilinearExtension`
* `Papers.arxiv_2509_16802.probSimplex`, `Papers.arxiv_2509_16802.IsFractionalColoring`
* `Papers.arxiv_2509_16802.coloringDiscrepancy`, `Papers.arxiv_2509_16802.discrepancy`
* `Papers.arxiv_2509_16802.IntervalPartition`,
  `Papers.arxiv_2509_16802.IsContinuousIntervalSetFn`
* `Papers.arxiv_2509_16802.transferImbalance`,
  `Papers.arxiv_2509_16802.coloringTransferDiscrepancy`,
  `Papers.arxiv_2509_16802.transferDiscrepancy`
* `Papers.arxiv_2509_16802.IsEnvyFreeWithPayments`, `Papers.arxiv_2509_16802.IsEnvyFreeable`,
  `Papers.arxiv_2509_16802.envyWeight`, `Papers.arxiv_2509_16802.HasNoPositiveCycle`,
  `Papers.arxiv_2509_16802.MaximizesWelfareOverPerms`
-/

public section

namespace Papers.arxiv_2509_16802

open scoped BigOperators
open Cslib.GameTheory.FairDivision.Indivisible

/-! ### 1. Valuations and Bounded Marginals -/

/-- A valuation function assigns a real value to every finite subset of items `M`. -/
abbrev Valuation (M : Type*) : Type _ := Finset M → ℝ

/-- A valuation `v` has marginals bounded by `L` if adding any single item changes its value by
at most `L` (`main.tex:210-213`). -/
@[expose]
def HasBoundedMarginals {M : Type*} [DecidableEq M] (v : Valuation M) (L : ℝ) : Prop :=
  ∀ (S : Finset M) (j : M), |v (insert j S) - v S| ≤ L

/-- A valuation is additive if it is the sum of item weights (`main.tex:47, 446`). -/
@[expose]
def IsAdditiveValuation {M : Type*} (v : Valuation M) : Prop :=
  ∃ w : M → ℝ, ∀ S : Finset M, v S = ∑ j ∈ S, w j

/-- A valuation is monotone if larger bundles have weakly greater value (`main.tex:61, 143`). -/
@[expose]
def IsMonotoneValuation {M : Type*} (v : Valuation M) : Prop :=
  Monotone v

/-- If `M` is nonempty, any marginal bound `L` is nonnegative. -/
theorem HasBoundedMarginals.nonneg_of_nonempty {M : Type*} [DecidableEq M] [Nonempty M]
    {v : Valuation M} {L : ℝ} (hv : HasBoundedMarginals v L) : 0 ≤ L := by
  obtain ⟨j⟩ := ‹Nonempty M›
  exact le_trans (abs_nonneg _) (hv ∅ j)

/-- Removing a single item changes a valuation with `L`-bounded marginals by at most `L`. -/
theorem HasBoundedMarginals.abs_erase_sub_le {M : Type*} [DecidableEq M]
    {v : Valuation M} {L : ℝ} (hv : HasBoundedMarginals v L) (S : Finset M) (j : M) :
    |v (S.erase j) - v S| ≤ L := by
  by_cases hj : j ∈ S
  · have h := hv (S.erase j) j
    rw [Finset.insert_erase hj, abs_sub_comm] at h
    exact h
  · rw [Finset.erase_eq_of_notMem hj, sub_self, abs_zero]
    exact le_trans (abs_nonneg _) (hv S j)

/-- Toggling a single item `j` changes a valuation with `L`-bounded marginals by at most `L`. -/
theorem HasBoundedMarginals.abs_symmDiff_singleton_sub_le {M : Type*} [DecidableEq M]
    {v : Valuation M} {L : ℝ} (hv : HasBoundedMarginals v L) (S : Finset M) (j : M) :
    |v (symmDiff S {j}) - v S| ≤ L := by
  by_cases hj : j ∈ S
  · have hsd : symmDiff S {j} = S.erase j := by
      ext x
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
      constructor
      · rintro (⟨hxS, hxj⟩ | ⟨rfl, hxS⟩)
        · exact ⟨hxj, hxS⟩
        · exact absurd hj hxS
      · rintro ⟨hxj, hxS⟩
        exact Or.inl ⟨hxS, hxj⟩
    rw [hsd]
    exact hv.abs_erase_sub_le S j
  · have hsd : symmDiff S {j} = insert j S := by
      ext x
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
      constructor
      · rintro (⟨hxS, _⟩ | ⟨rfl, _⟩)
        · exact Or.inr hxS
        · exact Or.inl rfl
      · rintro (rfl | hxS)
        · exact Or.inr ⟨rfl, hj⟩
        · exact Or.inl ⟨hxS, fun h ↦ hj (h ▸ hxS)⟩
    rw [hsd]
    exact hv S j

/-- Changing a bundle by a finite set of items shifts a valuation with `L`-bounded marginals by at
most `L` times the size of the symmetric difference. -/
theorem HasBoundedMarginals.abs_sub_le_card_symmDiff {M : Type*} [DecidableEq M]
    {v : Valuation M} {L : ℝ} (hv : HasBoundedMarginals v L) (S T : Finset M) :
    |v S - v T| ≤ L * (symmDiff S T).card := by
  suffices h : ∀ (n : ℕ) (A B : Finset M), (symmDiff A B).card = n →
      |v A - v B| ≤ L * (n : ℝ) from h _ S T rfl
  intro n
  induction n with
  | zero =>
    intro A B hcard
    have hAB : A = B := symmDiff_eq_bot.mp (Finset.card_eq_zero.mp hcard)
    simp [hAB]
  | succ k ih =>
    intro A B hcard
    have hne : (symmDiff A B).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x, hx⟩ := hne
    let A' := symmDiff A {x}
    have hsd : symmDiff A' B = (symmDiff A B).erase x := by
      ext y
      simp only [A', Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
      by_cases hyx : y = x
      · subst hyx
        simp only [ne_eq, not_true_eq_false, false_and, iff_false]
        have hx' := Finset.mem_symmDiff.mp hx
        tauto
      · simp only [hyx, and_true, false_and, or_false, not_false_eq_true]
        tauto
    have hcard' : (symmDiff A' B).card = k := by
      rw [hsd, Finset.card_erase_of_mem hx, hcard]
      omega
    have h1 : |v A - v A'| ≤ L := by
      rw [abs_sub_comm]
      exact hv.abs_symmDiff_singleton_sub_le A x
    have h2 : |v A' - v B| ≤ L * (k : ℝ) := ih A' B hcard'
    calc |v A - v B|
        = |(v A - v A') + (v A' - v B)| := by ring_nf
      _ ≤ |v A - v A'| + |v A' - v B| := abs_add_le _ _
      _ ≤ L + L * (k : ℝ) := add_le_add h1 h2
      _ = L * ((k + 1 : ℕ) : ℝ) := by push_cast; ring

/-- Scaling a valuation by `c` scales its marginal bound by `|c|`. -/
theorem HasBoundedMarginals.smul {M : Type*} [DecidableEq M] {v : Valuation M} {L : ℝ}
    (hv : HasBoundedMarginals v L) (c : ℝ) :
    HasBoundedMarginals (fun S ↦ c * v S) (|c| * L) := by
  intro S j
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (hv S j) (abs_nonneg c)

/-- An additive valuation with item weights in `[-L, L]` has marginals bounded by `L`. -/
theorem isAdditiveValuation_hasBoundedMarginals {M : Type*} [DecidableEq M]
    {w : M → ℝ} {L : ℝ} (hL : 0 ≤ L) (hw : ∀ j, |w j| ≤ L) :
    HasBoundedMarginals (fun S : Finset M ↦ ∑ j ∈ S, w j) L := by
  intro S j
  dsimp only
  by_cases hj : j ∈ S
  · rw [Finset.insert_eq_of_mem hj, sub_self, abs_zero]
    exact hL
  · rw [Finset.sum_insert hj, add_sub_cancel_right]
    exact hw j

/-! ### 2. Multilinear Extension -/

/-- Product Bernoulli weight `∏_{j ∈ S} x_j · ∏_{j ∉ S} (1 - x_j)` for a subset `S ⊆ M`. -/
@[expose]
def multilinearWeight {M : Type*} [Fintype M] [DecidableEq M]
    (x : M → ℝ) (S : Finset M) : ℝ :=
  (∏ j ∈ S, x j) * ∏ j ∈ Sᶜ, (1 - x j)

/-- The multilinear extension `F_v(x) = ∑_{S ⊆ M} (∏_{j ∈ S} x_j ∏_{j ∉ S} (1 - x_j)) v(S)`
of a valuation function `v : 2^M → ℝ` (`main.tex:215-219`). -/
@[expose]
def multilinearExtension {M : Type*} [Fintype M] [DecidableEq M]
    (v : Valuation M) (x : M → ℝ) : ℝ :=
  ∑ S : Finset M, multilinearWeight x S * v S

/-- For `x ∈ [0, 1]^M`, every Bernoulli weight `multilinearWeight x S` is nonnegative. -/
theorem multilinearWeight_nonneg {M : Type*} [Fintype M] [DecidableEq M]
    {x : M → ℝ} (hx0 : ∀ j, 0 ≤ x j) (hx1 : ∀ j, x j ≤ 1) (S : Finset M) :
    0 ≤ multilinearWeight x S := by
  unfold multilinearWeight
  apply mul_nonneg
  · exact Finset.prod_nonneg fun j _ ↦ hx0 j
  · exact Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (hx1 j)

/-- The Bernoulli weights sum to `1` over all subsets `S ⊆ M`. -/
theorem sum_multilinearWeight_eq_one {M : Type*} [Fintype M] [DecidableEq M] (x : M → ℝ) :
    ∑ S : Finset M, multilinearWeight x S = 1 := by
  have h := Finset.prod_add (fun j : M ↦ x j) (fun j : M ↦ 1 - x j) Finset.univ
  have hlhs : ∏ j ∈ (Finset.univ : Finset M), (x j + (1 - x j)) = 1 := by
    simp
  rw [hlhs] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro S _
  simp only [multilinearWeight, Finset.compl_eq_univ_sdiff]

/-- Each Bernoulli weight `multilinearWeight · S` is continuous on `M → ℝ`. -/
@[fun_prop]
theorem continuous_multilinearWeight {M : Type*} [Fintype M] [DecidableEq M] (S : Finset M) :
    Continuous (fun x : M → ℝ ↦ multilinearWeight x S) := by
  unfold multilinearWeight
  fun_prop

/-- The multilinear extension `multilinearExtension v` is continuous on `M → ℝ`. -/
@[fun_prop]
theorem continuous_multilinearExtension {M : Type*} [Fintype M] [DecidableEq M]
    (v : Valuation M) :
    Continuous (multilinearExtension v) := by
  unfold multilinearExtension
  fun_prop

/-- On the indicator vector of a bundle `A`, the multilinear extension agrees with `v A`. -/
theorem multilinearExtension_indicator {M : Type*} [Fintype M] [DecidableEq M]
    (v : Valuation M) (A : Finset M) :
    multilinearExtension v (fun j ↦ if j ∈ A then (1 : ℝ) else 0) = v A := by
  unfold multilinearExtension
  rw [Finset.sum_eq_single A]
  · simp only [multilinearWeight]
    have h1 : ∏ j ∈ A, (if j ∈ A then (1 : ℝ) else 0) = 1 :=
      Finset.prod_eq_one fun j hj ↦ ite_eq_left hj
    have h2 : ∏ j ∈ Aᶜ, (1 - if j ∈ A then (1 : ℝ) else 0) = 1 :=
      Finset.prod_eq_one fun j hj ↦ by simp [Finset.mem_compl.mp hj]
    rw [h1, h2, mul_one, one_mul]
  · intro S _ hSA
    have hne : multilinearWeight (fun j ↦ if j ∈ A then (1 : ℝ) else 0) S = 0 := by
      unfold multilinearWeight
      by_cases hsub : S ⊆ A
      · have hnot : ¬ A ⊆ S := fun h ↦ hSA (Finset.Subset.antisymm hsub h)
        obtain ⟨j, hjA, hjS⟩ := Finset.not_subset.mp hnot
        have hzero : ∏ i ∈ Sᶜ, (1 - if i ∈ A then (1 : ℝ) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_compl.mpr hjS) (by simp [hjA])
        rw [hzero, mul_zero]
      · obtain ⟨j, hjS, hjA⟩ := Finset.not_subset.mp hsub
        have hzero : ∏ i ∈ S, (if i ∈ A then (1 : ℝ) else 0) = 0 :=
          Finset.prod_eq_zero hjS (ite_eq_right hjA)
        rw [hzero, zero_mul]
    rw [hne, zero_mul]
  · intro hA
    exact absurd (Finset.mem_univ A) hA

/-- Expresses `multilinearWeight x S` as a single product over all items. -/
theorem multilinearWeight_eq_prod_ite {M : Type*} [Fintype M] [DecidableEq M]
    (x : M → ℝ) (S : Finset M) :
    multilinearWeight x S = ∏ j : M, if j ∈ S then x j else 1 - x j := by
  unfold multilinearWeight
  rw [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter]
  congr 1
  have hcompl : (Finset.univ.filter fun j : M ↦ j ∉ S) = Sᶜ := by
    ext j; simp
  rw [hcompl]

/-- Expresses `multilinearExtension v x` as a sum of per-item Bernoulli products. -/
theorem multilinearExtension_eq_sum_prod_ite {M : Type*} [Fintype M] [DecidableEq M]
    (v : Valuation M) (x : M → ℝ) :
    multilinearExtension v x =
      ∑ S : Finset M, (∏ j : M, if j ∈ S then x j else 1 - x j) * v S := by
  unfold multilinearExtension
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [multilinearWeight_eq_prod_ite]

/-! ### 3. Colorings, Fractional Colorings, and Multi-Color Discrepancy -/

/-- The `(k - 1)`-dimensional probability simplex
`Δ_k = {p ∈ [0, 1]^k | ∑_ℓ p_ℓ = 1}` (`main.tex:224-226`). -/
@[expose]
def probSimplex (k : ℕ) : Set (Fin k → ℝ) :=
  {p | (∀ ℓ, 0 ≤ p ℓ) ∧ ∑ ℓ, p ℓ = 1}

/-- Every coordinate of a point in `probSimplex k` lies in `[0, 1]`. -/
theorem probSimplex_le_one {k : ℕ} {p : Fin k → ℝ} (hp : p ∈ probSimplex k) (ℓ : Fin k) :
    p ℓ ≤ 1 := by
  have hle : p ℓ ≤ ∑ i : Fin k, p i :=
    Finset.single_le_sum (fun i _ ↦ hp.1 i) (Finset.mem_univ ℓ)
  linarith [hp.2]

/-- The probability simplex `probSimplex k` is compact. -/
theorem isCompact_probSimplex (k : ℕ) : IsCompact (probSimplex k) := by
  have hsub : probSimplex k ⊆ Set.pi Set.univ (fun _ : Fin k ↦ Set.Icc (0 : ℝ) 1) := by
    intro p hp ℓ _
    exact ⟨hp.1 ℓ, probSimplex_le_one hp ℓ⟩
  have hclosed : IsClosed (probSimplex k) := by
    have h1 : IsClosed {p : Fin k → ℝ | ∀ ℓ, 0 ≤ p ℓ} := by
      have : {p : Fin k → ℝ | ∀ ℓ, 0 ≤ p ℓ} = ⋂ ℓ : Fin k, {p : Fin k → ℝ | 0 ≤ p ℓ} := by
        ext p; simp
      rw [this]
      exact isClosed_iInter fun ℓ ↦ isClosed_le continuous_const (continuous_apply ℓ)
    have h2 : IsClosed {p : Fin k → ℝ | ∑ ℓ, p ℓ = 1} :=
      isClosed_eq (by fun_prop) continuous_const
    exact h1.inter h2
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hclosed hsub

/-- The color class `χ⁻¹(ℓ)` of items assigned to color `ℓ` (`main.tex:221`). -/
@[expose]
def colorClass {M : Type*} [Fintype M] {k : ℕ} (χ : M → Fin k) (ℓ : Fin k) : Finset M :=
  Finset.univ.filter fun j ↦ χ j = ℓ

/-- Membership characterization for `colorClass`. -/
theorem mem_colorClass {M : Type*} [Fintype M] {k : ℕ} {χ : M → Fin k} {ℓ : Fin k} {j : M} :
    j ∈ colorClass χ ℓ ↔ χ j = ℓ := by
  simp [colorClass]

/-- Distinct color classes of a coloring are disjoint. -/
theorem disjoint_colorClass {M : Type*} [Fintype M] {k : ℕ} (χ : M → Fin k) {ℓ ℓ' : Fin k}
    (h : ℓ ≠ ℓ') : Disjoint (colorClass χ ℓ) (colorClass χ ℓ') := by
  rw [Finset.disjoint_left]
  intro j hj1 hj2
  exact h ((mem_colorClass.mp hj1).symm.trans (mem_colorClass.mp hj2))

/-- A fractional `k`-coloring assigns each item a probability vector in `probSimplex k`
(`main.tex:223-227`). -/
@[expose]
def IsFractionalColoring {M : Type*} {k : ℕ} (χ : M → Fin k → ℝ) : Prop :=
  ∀ j : M, χ j ∈ probSimplex k

/-- The fractional inclusion vector `χ_ℓ : M → ℝ` of items in color `ℓ` (`main.tex:283`). -/
@[expose]
def fracColorVec {M : Type*} {k : ℕ} (χ : M → Fin k → ℝ) (ℓ : Fin k) : M → ℝ :=
  fun j ↦ χ j ℓ

/-- The set of coordinates of `x : M → ℝ` strictly inside `(0, 1)` (`main.tex:290, 311`). -/
noncomputable def nonIntegralCoords {M : Type*} [Fintype M] (x : M → ℝ) : Finset M :=
  Finset.univ.filter fun j ↦ 0 < x j ∧ x j < 1

/-- Membership characterization for `nonIntegralCoords`. -/
theorem mem_nonIntegralCoords {M : Type*} [Fintype M] {x : M → ℝ} {j : M} :
    j ∈ nonIntegralCoords x ↔ 0 < x j ∧ x j < 1 := by
  simp [nonIntegralCoords]

/-- Membership characterization for `nonIntegralCoords (fracColorVec χ ℓ)`. -/
theorem mem_nonIntegralCoords_fracColorVec {M : Type*} [Fintype M] {k : ℕ}
    {χ : M → Fin k → ℝ} {ℓ : Fin k} {j : M} :
    j ∈ nonIntegralCoords (fracColorVec χ ℓ) ↔ 0 < χ j ℓ ∧ χ j ℓ < 1 :=
  mem_nonIntegralCoords

/-- Expresses `multilinearExtension v (fracColorVec χ ℓ)` as a sum of Bernoulli products. -/
theorem multilinearExtension_fracColorVec_eq_sum_prod_ite {M : Type*} [Fintype M] [DecidableEq M]
    {k : ℕ} (v : Valuation M) (χ : M → Fin k → ℝ) (ℓ : Fin k) :
    multilinearExtension v (fracColorVec χ ℓ) =
      ∑ S : Finset M, (∏ j : M, if j ∈ S then χ j ℓ else 1 - χ j ℓ) * v S :=
  multilinearExtension_eq_sum_prod_ite v (fracColorVec χ ℓ)

/-- If a fractional coloring puts mass `1` on `φ j` for every item `j`, then `fracColorVec χ ℓ` is
the indicator vector of `colorClass φ ℓ`. -/
theorem IsFractionalColoring.fracColorVec_eq_indicator {M : Type*} [Fintype M] [DecidableEq M]
    {k : ℕ} {χ : M → Fin k → ℝ} (hχ : IsFractionalColoring χ) {φ : M → Fin k}
    (hφ : ∀ j : M, χ j (φ j) = 1) (ℓ : Fin k) :
    fracColorVec χ ℓ = fun j ↦ if j ∈ colorClass φ ℓ then (1 : ℝ) else 0 := by
  funext j
  unfold fracColorVec
  by_cases heq : φ j = ℓ
  · rw [ite_eq_left (mem_colorClass.mpr heq), ← heq, hφ j]
  · rw [ite_eq_right (fun h ↦ heq (mem_colorClass.mp h))]
    have hsum : χ j (φ j) + χ j ℓ ≤ ∑ c : Fin k, χ j c :=
      Finset.add_le_sum (fun c _ ↦ (hχ j).1 c) (Finset.mem_univ (φ j)) (Finset.mem_univ ℓ) heq
    linarith [(hχ j).1 ℓ, hφ j, (hχ j).2]

/-- The discrepancy `disc(V, k, χ)` of a collection of valuations `V` with respect to a
`k`-coloring `χ` (`main.tex:232-235`). -/
noncomputable def coloringDiscrepancy {M : Type*} [Fintype M] {n k : ℕ}
    (V : Fin n → Valuation M) (χ : M → Fin k) : ℝ :=
  ((Finset.univ : Finset (Fin n × Fin k × Fin k)).sup
    fun p ↦ Real.toNNReal |V p.1 (colorClass χ p.2.1) - V p.1 (colorClass χ p.2.2)| : NNReal)

/-- Every coloring discrepancy is nonnegative. -/
theorem coloringDiscrepancy_nonneg {M : Type*} [Fintype M] {n k : ℕ}
    (V : Fin n → Valuation M) (χ : M → Fin k) :
    0 ≤ coloringDiscrepancy V χ :=
  NNReal.coe_nonneg _

/-- Every per-agent, per-color-pair gap is bounded by `coloringDiscrepancy`. -/
theorem abs_sub_le_coloringDiscrepancy {M : Type*} [Fintype M] {n k : ℕ}
    (V : Fin n → Valuation M) (χ : M → Fin k) (i : Fin n) (ℓ ℓ' : Fin k) :
    |V i (colorClass χ ℓ) - V i (colorClass χ ℓ')| ≤ coloringDiscrepancy V χ := by
  unfold coloringDiscrepancy
  have hle : Real.toNNReal |V i (colorClass χ ℓ) - V i (colorClass χ ℓ')| ≤
      (Finset.univ : Finset (Fin n × Fin k × Fin k)).sup
        fun p ↦ Real.toNNReal |V p.1 (colorClass χ p.2.1) - V p.1 (colorClass χ p.2.2)| :=
    Finset.le_sup (f := fun p : Fin n × Fin k × Fin k ↦
      Real.toNNReal |V p.1 (colorClass χ p.2.1) - V p.1 (colorClass χ p.2.2)|)
      (Finset.mem_univ (i, ℓ, ℓ'))
  have hcast : ((Real.toNNReal |V i (colorClass χ ℓ) - V i (colorClass χ ℓ')| : NNReal) : ℝ) ≤
      _ := NNReal.coe_le_coe.mpr hle
  rwa [Real.coe_toNNReal _ (abs_nonneg _)] at hcast

/-- Upper bound characterization for `coloringDiscrepancy`. -/
theorem coloringDiscrepancy_le_iff {M : Type*} [Fintype M] {n k : ℕ}
    (V : Fin n → Valuation M) (χ : M → Fin k) {B : ℝ} (hB : 0 ≤ B) :
    coloringDiscrepancy V χ ≤ B ↔
      ∀ (i : Fin n) (ℓ ℓ' : Fin k), |V i (colorClass χ ℓ) - V i (colorClass χ ℓ')| ≤ B := by
  constructor
  · intro h i ℓ ℓ'
    exact le_trans (abs_sub_le_coloringDiscrepancy V χ i ℓ ℓ') h
  · intro h
    unfold coloringDiscrepancy
    have hnn : (Finset.univ : Finset (Fin n × Fin k × Fin k)).sup
        (fun p ↦ Real.toNNReal |V p.1 (colorClass χ p.2.1) - V p.1 (colorClass χ p.2.2)|) ≤
        Real.toNNReal B := by
      refine Finset.sup_le fun p _ ↦ Real.toNNReal_le_toNNReal (h p.1 p.2.1 p.2.2)
    have hcast := NNReal.coe_le_coe.mpr hnn
    rwa [Real.coe_toNNReal B hB] at hcast

/-- The `k`-color discrepancy `disc(V, k) = min_{χ : M → [k]} disc(V, k, χ)` (`main.tex:236-239`).
Requires `0 < k` so that the set of `k`-colorings is nonempty. -/
noncomputable def discrepancy {M : Type*} [Fintype M] [DecidableEq M] {n k : ℕ} (hk : 0 < k)
    (V : Fin n → Valuation M) : ℝ :=
  (Finset.univ : Finset (M → Fin k)).inf'
    ⟨fun _ ↦ ⟨0, hk⟩, Finset.mem_univ _⟩ (coloringDiscrepancy V)

/-- The `k`-color discrepancy is at most the discrepancy of any single `k`-coloring. -/
theorem discrepancy_le_coloringDiscrepancy {M : Type*} [Fintype M] [DecidableEq M] {n k : ℕ}
    (hk : 0 < k) (V : Fin n → Valuation M) (χ : M → Fin k) :
    discrepancy hk V ≤ coloringDiscrepancy V χ :=
  Finset.inf'_le _ (Finset.mem_univ χ)

/-- There exists an optimal `k`-coloring achieving `discrepancy hk V`. -/
theorem exists_coloring_discrepancy_eq {M : Type*} [Fintype M] [DecidableEq M] {n k : ℕ}
    (hk : 0 < k) (V : Fin n → Valuation M) :
    ∃ χ : M → Fin k, coloringDiscrepancy V χ = discrepancy hk V := by
  obtain ⟨χ, _, hχ⟩ := Finset.exists_mem_eq_inf'
    (s := (Finset.univ : Finset (M → Fin k))) ⟨fun _ ↦ ⟨0, hk⟩, Finset.mem_univ _⟩
    (coloringDiscrepancy V)
  exact ⟨χ, hχ.symm⟩

/-- Every `k`-color discrepancy is nonnegative. -/
theorem discrepancy_nonneg {M : Type*} [Fintype M] [DecidableEq M] {n k : ℕ} (hk : 0 < k)
    (V : Fin n → Valuation M) :
    0 ≤ discrepancy hk V := by
  obtain ⟨χ, hχ⟩ := exists_coloring_discrepancy_eq hk V
  rw [← hχ]
  exact coloringDiscrepancy_nonneg V χ

/-- Characterization of `discrepancy hk V ≤ B` by existence of a coloring. -/
theorem discrepancy_le_iff {M : Type*} [Fintype M] [DecidableEq M] {n k : ℕ} (hk : 0 < k)
    (V : Fin n → Valuation M) {B : ℝ} :
    discrepancy hk V ≤ B ↔ ∃ χ : M → Fin k, coloringDiscrepancy V χ ≤ B := by
  constructor
  · intro h
    obtain ⟨χ, hχ⟩ := exists_coloring_discrepancy_eq hk V
    exact ⟨χ, hχ.symm ▸ h⟩
  · rintro ⟨χ, hχ⟩
    exact le_trans (discrepancy_le_coloringDiscrepancy hk V χ) hχ

/-! ### 4. Interval Partitions and Continuous Set Functions -/

/-- A partition of `[0, 1)` into `numCuts + 1` consecutive half-open intervals assigned to `k`
bundles (`main.tex:368-376`). -/
@[ext]
structure IntervalPartition (k : ℕ) where
  /-- Number of cuts (producing `numCuts + 1` intervals). -/
  numCuts : ℕ
  /-- Nondecreasing cut positions from `0` to `1`. -/
  cuts : Fin (numCuts + 2) → ℝ
  /-- First endpoint is `0`. -/
  cuts_zero : cuts 0 = 0
  /-- Last endpoint is `1`. -/
  cuts_last : cuts (Fin.last (numCuts + 1)) = 1
  /-- Cut positions are nondecreasing. -/
  cuts_mono : Monotone cuts
  /-- Bundle assigned to each interval. -/
  assign : Fin (numCuts + 1) → Fin k

namespace IntervalPartition

/-- The `j`-th half-open interval `[cuts j, cuts (j + 1))` of `P`. -/
@[expose]
def piece {k : ℕ} (P : IntervalPartition k) (j : Fin (P.numCuts + 1)) : Set ℝ :=
  Set.Ico (P.cuts j.castSucc) (P.cuts j.succ)

/-- Characterization of a piece as the half-open interval `[cuts j, cuts (j + 1))`. -/
theorem piece_eq_Ico {k : ℕ} (P : IntervalPartition k) (j : Fin (P.numCuts + 1)) :
    P.piece j = Set.Ico (P.cuts j.castSucc) (P.cuts j.succ) :=
  rfl

/-- Membership characterization for `IntervalPartition.piece`. -/
theorem mem_piece {k : ℕ} (P : IntervalPartition k) {j : Fin (P.numCuts + 1)} {x : ℝ} :
    x ∈ P.piece j ↔ P.cuts j.castSucc ≤ x ∧ x < P.cuts j.succ := by
  rw [P.piece_eq_Ico]
  exact Set.mem_Ico

/-- The bundle assigned to color `ℓ : Fin k`, as a disjoint union of half-open intervals. -/
@[expose]
def bundle {k : ℕ} (P : IntervalPartition k) (ℓ : Fin k) : Set ℝ :=
  ⋃ j ∈ Finset.univ.filter (fun j ↦ P.assign j = ℓ), P.piece j

/-- Characterization of a bundle as the indexed union of pieces assigned to `ℓ`. -/
theorem bundle_eq_biUnion {k : ℕ} (P : IntervalPartition k) (ℓ : Fin k) :
    P.bundle ℓ = ⋃ j ∈ Finset.univ.filter (fun j ↦ P.assign j = ℓ), P.piece j :=
  rfl

/-- Membership characterization for `IntervalPartition.bundle`. -/
theorem mem_bundle {k : ℕ} (P : IntervalPartition k) {ℓ : Fin k} {x : ℝ} :
    x ∈ P.bundle ℓ ↔ ∃ j : Fin (P.numCuts + 1), P.assign j = ℓ ∧ x ∈ P.piece j := by
  rw [P.bundle_eq_biUnion]
  simp

/-- The number of intervals (including possibly degenerate ones) assigned to bundle `ℓ`. -/
@[expose]
def bundleIntervalCount {k : ℕ} (P : IntervalPartition k) (ℓ : Fin k) : ℕ :=
  (Finset.univ.filter fun j ↦ P.assign j = ℓ).card

/-- The interval count of any bundle is at most `numCuts + 1`. -/
theorem bundleIntervalCount_le_numCuts_add_one {k : ℕ} (P : IntervalPartition k) (ℓ : Fin k) :
    P.bundleIntervalCount ℓ ≤ P.numCuts + 1 := by
  unfold bundleIntervalCount
  simpa using Finset.card_filter_le (Finset.univ : Finset (Fin (P.numCuts + 1)))
    (fun j ↦ P.assign j = ℓ)

/-- Rewriting `bundleIntervalCount` via an equivalent predicate on interval indices. -/
theorem bundleIntervalCount_eq_card_of_iff {k : ℕ} (P : IntervalPartition k) (ℓ : Fin k)
    (q : Fin (P.numCuts + 1) → Prop) [DecidablePred q] (hq : ∀ j, P.assign j = ℓ ↔ q j) :
    P.bundleIntervalCount ℓ = (Finset.univ.filter q).card := by
  change (Finset.univ.filter fun j ↦ P.assign j = ℓ).card = (Finset.univ.filter q).card
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact hq j

/-- The number of non-degenerate (positive-length) intervals assigned to bundle `ℓ`. -/
noncomputable def bundleNonDegenCount {k : ℕ} (P : IntervalPartition k) (ℓ : Fin k) : ℕ :=
  (Finset.univ.filter fun j ↦ P.assign j = ℓ ∧ P.cuts j.castSucc < P.cuts j.succ).card

/-- The non-degenerate interval count of a bundle never exceeds its total interval count. -/
theorem bundleNonDegenCount_le_bundleIntervalCount {k : ℕ} (P : IntervalPartition k) (ℓ : Fin k) :
    P.bundleNonDegenCount ℓ ≤ P.bundleIntervalCount ℓ := by
  change (Finset.univ.filter fun j ↦ P.assign j = ℓ ∧ P.cuts j.castSucc < P.cuts j.succ).card ≤
    (Finset.univ.filter fun j ↦ P.assign j = ℓ).card
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact hj.1

/-- If a bundle has at most one non-degenerate interval, any two non-degenerate intervals assigned
to that bundle coincide. -/
theorem eq_of_bundleNonDegenCount_le_one {k : ℕ} (P : IntervalPartition k) {ℓ : Fin k}
    (hcnt : P.bundleNonDegenCount ℓ ≤ 1) {j₁ j₂ : Fin (P.numCuts + 1)}
    (hj₁ : P.assign j₁ = ℓ ∧ P.cuts j₁.castSucc < P.cuts j₁.succ)
    (hj₂ : P.assign j₂ = ℓ ∧ P.cuts j₂.castSucc < P.cuts j₂.succ) :
    j₁ = j₂ := by
  unfold bundleNonDegenCount at hcnt
  exact Finset.card_le_one.mp hcnt j₁
    (Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, hj₁⟩) j₂
    (Finset.mem_filter.mpr ⟨Finset.mem_univ j₂, hj₂⟩)

/-- Distinct pieces of an interval partition are pairwise disjoint. -/
theorem pairwiseDisjoint_piece {k : ℕ} (P : IntervalPartition k) :
    Pairwise fun j₁ j₂ : Fin (P.numCuts + 1) ↦ Disjoint (P.piece j₁) (P.piece j₂) := by
  intro j₁ j₂ hne
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : j₁.succ ≤ j₂.castSucc := hlt
    have hcut : P.cuts j₁.succ ≤ P.cuts j₂.castSucc := P.cuts_mono hle
    linarith [hx₁.2, hx₂.1]
  · have hle : j₂.succ ≤ j₁.castSucc := hgt
    have hcut : P.cuts j₂.succ ≤ P.cuts j₁.castSucc := P.cuts_mono hle
    linarith [hx₂.2, hx₁.1]

/-- Distinct bundles of an interval partition are pairwise disjoint. -/
theorem pairwiseDisjoint_bundle {k : ℕ} (P : IntervalPartition k) :
    Pairwise fun ℓ₁ ℓ₂ : Fin k ↦ Disjoint (P.bundle ℓ₁) (P.bundle ℓ₂) := by
  intro ℓ₁ ℓ₂ hne
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  simp only [bundle, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
  obtain ⟨j₁, hj₁, hx₁⟩ := hx₁
  obtain ⟨j₂, hj₂, hx₂⟩ := hx₂
  have hjne : j₁ ≠ j₂ := fun h ↦ hne (hj₁.symm.trans (h ▸ hj₂))
  exact Set.disjoint_left.mp (P.pairwiseDisjoint_piece hjne) hx₁ hx₂

/-- The pieces of an interval partition cover `[0, 1)`. -/
theorem iUnion_piece_eq_Ico {k : ℕ} (P : IntervalPartition k) :
    (⋃ j : Fin (P.numCuts + 1), P.piece j) = Set.Ico (0 : ℝ) 1 := by
  ext x
  simp only [Set.mem_iUnion, piece, Set.mem_Ico]
  constructor
  · rintro ⟨j, hlo, hhi⟩
    exact ⟨le_trans (P.cuts_zero ▸ P.cuts_mono (Fin.zero_le j.castSucc)) hlo,
      lt_of_lt_of_le hhi (P.cuts_last ▸ P.cuts_mono (Fin.le_last j.succ))⟩
  · rintro ⟨hx0, hx1⟩
    let S : Finset (Fin (P.numCuts + 2)) := Finset.univ.filter fun i ↦ P.cuts i ≤ x
    have hS0 : (0 : Fin (P.numCuts + 2)) ∈ S := by
      simp [S, P.cuts_zero, hx0]
    let m := S.max' ⟨0, hS0⟩
    have hm_mem : m ∈ S := Finset.max'_mem S ⟨0, hS0⟩
    have hm_le : P.cuts m ≤ x := (Finset.mem_filter.mp hm_mem).2
    have hm_lt : m.val < P.numCuts + 1 := by
      by_contra hge
      have hlast : m = Fin.last (P.numCuts + 1) := by
        apply Fin.ext
        rw [Fin.val_last]
        omega
      rw [hlast, P.cuts_last] at hm_le
      linarith
    refine ⟨⟨m.val, hm_lt⟩, hm_le, ?_⟩
    by_contra hle
    push Not at hle
    have hsucc_mem : (⟨m.val, hm_lt⟩ : Fin (P.numCuts + 1)).succ ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hle
    have hmax := Finset.le_max' S _ hsucc_mem
    have : m.val + 1 ≤ m.val := hmax
    omega

/-- The bundles of an interval partition cover `[0, 1)`. -/
theorem iUnion_bundle_eq_Ico {k : ℕ} (P : IntervalPartition k) :
    (⋃ ℓ : Fin k, P.bundle ℓ) = Set.Ico (0 : ℝ) 1 := by
  rw [← P.iUnion_piece_eq_Ico]
  ext x
  simp only [bundle, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨_, j, _, hx⟩ ↦ ⟨j, hx⟩, fun ⟨j, hx⟩ ↦ ⟨P.assign j, j, rfl, hx⟩⟩

end IntervalPartition

/-- Prefix sum of a length vector `t : Fin (d + 1) → ℝ` up to cut index `i : Fin (d + 2)`. -/
@[expose]
def prefixCut {d : ℕ} (t : Fin (d + 1) → ℝ) (i : Fin (d + 2)) : ℝ :=
  ∑ a : Fin (d + 1) with a.val < i.val, t a

/-- The initial prefix cut at index `0` is `0`. -/
@[simp]
theorem prefixCut_zero {d : ℕ} (t : Fin (d + 1) → ℝ) : prefixCut t 0 = 0 := by
  unfold prefixCut
  apply Finset.sum_eq_zero
  intro a ha
  have hlt : a.val < (0 : Fin (d + 2)).val := (Finset.mem_filter.mp ha).2
  simp only [Fin.val_zero] at hlt
  omega

/-- The final prefix cut of a probability-simplex vector equals `1`. -/
theorem prefixCut_last {d : ℕ} {t : Fin (d + 1) → ℝ} (ht : t ∈ probSimplex (d + 1)) :
    prefixCut t (Fin.last (d + 1)) = 1 := by
  unfold prefixCut
  have hfilt : (Finset.univ.filter fun a : Fin (d + 1) ↦ a.val < (Fin.last (d + 1)).val) =
      Finset.univ := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.val_last]
    exact a.isLt
  rw [hfilt]
  exact ht.2

/-- Prefix cuts of a nonnegative length vector are monotone. -/
theorem prefixCut_mono {d : ℕ} {t : Fin (d + 1) → ℝ} (ht : ∀ a, 0 ≤ t a) :
    Monotone (prefixCut t) := by
  intro i j hij
  unfold prefixCut
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact lt_of_lt_of_le ha hij
  · intro a _ _; exact ht a

/-- Advancing a prefix cut by one index adds the corresponding interval length. -/
theorem prefixCut_succ {d : ℕ} (t : Fin (d + 1) → ℝ) (j : Fin (d + 1)) :
    prefixCut t j.succ = prefixCut t j.castSucc + t j := by
  unfold prefixCut
  have hsub : (Finset.univ.filter fun a : Fin (d + 1) ↦ a.val < j.succ.val) =
      insert j (Finset.univ.filter fun a : Fin (d + 1) ↦ a.val < j.castSucc.val) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.val_succ, Fin.val_castSucc]
    constructor
    · intro h
      by_cases heq : a = j
      · left; exact heq
      · right
        have hne : a.val ≠ j.val := fun hv ↦ heq (Fin.ext hv)
        omega
    · rintro (rfl | h) <;> omega
  have hnotmem : j ∉ Finset.univ.filter (fun a : Fin (d + 1) ↦ a.val < j.castSucc.val) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc, lt_irrefl,
      not_false_eq_true]
  rw [hsub, Finset.sum_insert hnotmem, add_comm]

/-- Each prefix cut varies continuously with the length vector. -/
@[fun_prop]
theorem continuous_prefixCut {d : ℕ} (i : Fin (d + 2)) :
    Continuous fun t : Fin (d + 1) → ℝ ↦ prefixCut t i := by
  unfold prefixCut
  fun_prop

/-- A set function `μ : Set ℝ → ℝ` is continuous on disjoint unions of intervals in `[0, 1)`
(and automatically insensitive to degenerate intervals since `[a, a) = ∅`) if for every `d` and
subset `J ⊆ Fin (d + 1)`, evaluating `μ` on the union of the `J`-pieces varies continuously with
the simplex of interval lengths (`main.tex:370-371`). -/
@[expose]
def IsContinuousIntervalSetFn (μ : Set ℝ → ℝ) : Prop :=
  ∀ (d : ℕ) (J : Finset (Fin (d + 1))),
    Continuous fun (t : probSimplex (d + 1)) ↦
      μ (⋃ j ∈ J, Set.Ico (prefixCut t.1 j.castSucc) (prefixCut t.1 j.succ))

/-! ### 5. Transfer-Imbalance and Transfer-Discrepancy -/

/-- Finset of valid transfer pairs `(S, S')` reversing `v B ≤ v A`. -/
noncomputable def validTransfers {M : Type*} [DecidableEq M]
    (v : Valuation M) (A B : Finset M) : Finset (Finset M × Finset M) :=
  (A.powerset ×ˢ B.powerset).filter fun p ↦ v ((A \ p.1) ∪ p.2) ≤ v ((B \ p.2) ∪ p.1)

/-- `validTransfers v A B` is nonempty whenever `v B ≤ v A`, witnessed by swapping `A` and `B`. -/
theorem validTransfers_nonempty {M : Type*} [DecidableEq M]
    (v : Valuation M) {A B : Finset M} (hBA : v B ≤ v A) :
    (validTransfers v A B).Nonempty := by
  refine ⟨(A, B), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_powerset_self A, Finset.mem_powerset_self B⟩, ?_⟩⟩
  simpa [sdiff_self] using hBA

/-- Auxiliary minimum transfer count when `v B ≤ v A`. -/
noncomputable def transferCostAux {M : Type*} [DecidableEq M]
    (v : Valuation M) (A B : Finset M) (hBA : v B ≤ v A) : ℕ :=
  (validTransfers v A B).inf' (validTransfers_nonempty v hBA) fun p ↦ p.1.card + p.2.card

/-- The transfer-imbalance `T_v(A, B)` between two subsets `A, B ⊆ M` (`main.tex:413-429`): the
minimum number of items transferred between `A` and `B` to reverse the valuation inequality. -/
noncomputable def transferImbalance {M : Type*} [DecidableEq M]
    (v : Valuation M) (A B : Finset M) : ℕ :=
  if h : v B ≤ v A then transferCostAux v A B h
  else transferCostAux v B A (le_of_not_ge h)

/-- Upper bound characterization for `transferCostAux`. -/
theorem transferCostAux_le_iff {M : Type*} [DecidableEq M]
    (v : Valuation M) (A B : Finset M) (hBA : v B ≤ v A) (t : ℕ) :
    transferCostAux v A B hBA ≤ t ↔
      ∃ S ⊆ A, ∃ S' ⊆ B, S.card + S'.card ≤ t ∧ v ((A \ S) ∪ S') ≤ v ((B \ S') ∪ S) := by
  unfold transferCostAux
  rw [Finset.inf'_le_iff]
  constructor
  · rintro ⟨⟨S, S'⟩, hmem, hle⟩
    simp only [validTransfers, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hmem
    exact ⟨S, hmem.1.1, S', hmem.1.2, hle, hmem.2⟩
  · rintro ⟨S, hSA, S', hS'B, hcard, hval⟩
    exact ⟨(S, S'), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_powerset.mpr hSA, Finset.mem_powerset.mpr hS'B⟩, hval⟩, hcard⟩

/-- Upper bound characterization for `transferImbalance` when `v B ≤ v A`. -/
theorem transferImbalance_le_iff_of_le {M : Type*} [DecidableEq M]
    (v : Valuation M) {A B : Finset M} (hBA : v B ≤ v A) (t : ℕ) :
    transferImbalance v A B ≤ t ↔
      ∃ S ⊆ A, ∃ S' ⊆ B, S.card + S'.card ≤ t ∧ v ((A \ S) ∪ S') ≤ v ((B \ S') ∪ S) := by
  unfold transferImbalance
  rw [dite_eq_left hBA]
  exact transferCostAux_le_iff v A B hBA t

/-- Equal valuations yield zero transfer-imbalance. -/
theorem transferImbalance_eq_zero_of_eq {M : Type*} [DecidableEq M]
    (v : Valuation M) {A B : Finset M} (hEq : v A = v B) :
    transferImbalance v A B = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [transferImbalance_le_iff_of_le v hEq.symm.le]
  exact ⟨∅, Finset.empty_subset A, ∅, Finset.empty_subset B, by simp, by simp [hEq]⟩

/-- Transfer-imbalance is symmetric in its two bundle arguments. -/
theorem transferImbalance_symm {M : Type*} [DecidableEq M]
    (v : Valuation M) (A B : Finset M) :
    transferImbalance v A B = transferImbalance v B A := by
  by_cases h1 : v B ≤ v A
  · by_cases h2 : v A ≤ v B
    · have hEq : v A = v B := le_antisymm h2 h1
      rw [transferImbalance_eq_zero_of_eq v hEq, transferImbalance_eq_zero_of_eq v hEq.symm]
    · unfold transferImbalance
      rw [dite_eq_left h1, dite_eq_right h2]
  · have h2 : v A ≤ v B := le_of_not_ge h1
    unfold transferImbalance
    rw [dite_eq_right h1, dite_eq_left h2]

/-- Existence of an optimal transfer witness realizing `transferImbalance v A B`. -/
theorem exists_transfer_witness_of_le {M : Type*} [DecidableEq M]
    (v : Valuation M) {A B : Finset M} (hBA : v B ≤ v A) :
    ∃ S ⊆ A, ∃ S' ⊆ B,
      S.card + S'.card = transferImbalance v A B ∧ v ((A \ S) ∪ S') ≤ v ((B \ S') ∪ S) := by
  have hle := (transferImbalance_le_iff_of_le v hBA (transferImbalance v A B)).mp le_rfl
  obtain ⟨S, hSA, S', hS'B, hcard, hval⟩ := hle
  have hge : transferImbalance v A B ≤ S.card + S'.card :=
    (transferImbalance_le_iff_of_le v hBA _).mpr ⟨S, hSA, S', hS'B, le_rfl, hval⟩
  exact ⟨S, hSA, S', hS'B, le_antisymm hcard hge, hval⟩

/-- The `k`-color transfer-discrepancy of `V` with respect to a `k`-coloring `χ`
(`main.tex:433-436`). -/
noncomputable def coloringTransferDiscrepancy {M : Type*} [Fintype M] [DecidableEq M] {n k : ℕ}
    (V : Fin n → Valuation M) (χ : M → Fin k) : ℕ :=
  (Finset.univ : Finset (Fin n × Fin k × Fin k)).sup
    fun p ↦ transferImbalance (V p.1) (colorClass χ p.2.1) (colorClass χ p.2.2)

/-- Each per-agent, per-color-pair transfer-imbalance is at most `coloringTransferDiscrepancy`. -/
theorem transferImbalance_le_coloringTransferDiscrepancy {M : Type*} [Fintype M] [DecidableEq M]
    {n k : ℕ} (V : Fin n → Valuation M) (χ : M → Fin k) (i : Fin n) (ℓ ℓ' : Fin k) :
    transferImbalance (V i) (colorClass χ ℓ) (colorClass χ ℓ') ≤
      coloringTransferDiscrepancy V χ :=
  Finset.le_sup (f := fun p : Fin n × Fin k × Fin k ↦
    transferImbalance (V p.1) (colorClass χ p.2.1) (colorClass χ p.2.2))
    (Finset.mem_univ (i, ℓ, ℓ'))

/-- Upper bound characterization for `coloringTransferDiscrepancy`. -/
theorem coloringTransferDiscrepancy_le_iff {M : Type*} [Fintype M] [DecidableEq M] {n k : ℕ}
    (V : Fin n → Valuation M) (χ : M → Fin k) (B : ℕ) :
    coloringTransferDiscrepancy V χ ≤ B ↔
      ∀ (i : Fin n) (ℓ ℓ' : Fin k),
        transferImbalance (V i) (colorClass χ ℓ) (colorClass χ ℓ') ≤ B := by
  unfold coloringTransferDiscrepancy
  simp only [Finset.sup_le_iff, Finset.mem_univ, forall_const, Prod.forall]

/-- The `k`-color transfer-discrepancy `disc^T(V, k) = min_{χ : M → [k]} disc^T(V, k, χ)`
(`main.tex:437-440`). -/
noncomputable def transferDiscrepancy {M : Type*} [Fintype M] [DecidableEq M] {n k : ℕ}
    (hk : 0 < k) (V : Fin n → Valuation M) : ℕ :=
  (Finset.univ : Finset (M → Fin k)).inf'
    ⟨fun _ ↦ ⟨0, hk⟩, Finset.mem_univ _⟩ (coloringTransferDiscrepancy V)

/-- Transfer-discrepancy is at most the transfer-discrepancy of any single `k`-coloring. -/
theorem transferDiscrepancy_le_coloringTransferDiscrepancy {M : Type*} [Fintype M] [DecidableEq M]
    {n k : ℕ} (hk : 0 < k) (V : Fin n → Valuation M) (χ : M → Fin k) :
    transferDiscrepancy hk V ≤ coloringTransferDiscrepancy V χ :=
  Finset.inf'_le _ (Finset.mem_univ χ)

/-- There exists an optimal `k`-coloring attaining `transferDiscrepancy hk V`. -/
theorem exists_coloring_transferDiscrepancy_eq {M : Type*} [Fintype M] [DecidableEq M]
    {n k : ℕ} (hk : 0 < k) (V : Fin n → Valuation M) :
    ∃ χ : M → Fin k, coloringTransferDiscrepancy V χ = transferDiscrepancy hk V := by
  obtain ⟨χ, _, hχ⟩ := Finset.exists_mem_eq_inf'
    (s := (Finset.univ : Finset (M → Fin k))) ⟨fun _ ↦ ⟨0, hk⟩, Finset.mem_univ _⟩
    (coloringTransferDiscrepancy V)
  exact ⟨χ, hχ.symm⟩

/-! ### 6. Envy-Freeness With Subsidies and Envy Graph -/

/-- A pair `(A, p)` of an allocation and a nonnegative payment vector is envy-free if
`v_i(A_i) + p_i ≥ v_i(A_j) + p_j` for all agents `i, j` (`main.tex:509`). -/
@[expose]
def IsEnvyFreeWithPayments {n m : ℕ} (V : Fin n → Valuation (Fin m))
    (A : BundleAllocation n m) (p : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∀ i j : Fin n, V i (A.bundle j) + p j ≤ V i (A.bundle i) + p i

/-- An allocation `A` is envy-freeable if there exists a nonnegative payment vector `p` making
`(A, p)` envy-free (`main.tex:511`). -/
@[expose]
def IsEnvyFreeable {n m : ℕ} (V : Fin n → Valuation (Fin m))
    (A : BundleAllocation n m) : Prop :=
  ∃ p : Fin n → ℝ, IsEnvyFreeWithPayments V A p

/-- An allocation `A` maximizes total welfare over all permutations of its bundles
(`main.tex:521-524`). -/
@[expose]
def MaximizesWelfareOverPerms {n m : ℕ} (V : Fin n → Valuation (Fin m))
    (A : BundleAllocation n m) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), ∑ i : Fin n, V i (A.bundle (σ i)) ≤ ∑ i : Fin n, V i (A.bundle i)

/-- Arc weight `w_A(i, j) = v_i(A_j) - v_i(A_i)` in the envy graph `G_A` (`main.tex:512`). -/
@[expose]
def envyWeight {n m : ℕ} (V : Fin n → Valuation (Fin m))
    (A : BundleAllocation n m) (i j : Fin n) : ℝ :=
  V i (A.bundle j) - V i (A.bundle i)

/-- Weight of a directed walk given as a list of vertices (`main.tex:513`). -/
@[expose]
def walkWeight {α : Type*} (w : α → α → ℝ) : List α → ℝ
  | [] => 0
  | [_] => 0
  | u :: v :: rest => w u v + walkWeight w (v :: rest)

/-- Weight of a directed cycle `u_0 → u_1 → ⋯ → u_{r-1} → u_0` (`main.tex:513`). -/
@[expose]
def cycleWeight {α : Type*} (w : α → α → ℝ) : List α → ℝ
  | [] => 0
  | u :: rest => walkWeight w (u :: rest ++ [u])

/-- The envy graph `G_A` contains no positive-weight cycle (`main.tex:525`). -/
@[expose]
def HasNoPositiveCycle {n m : ℕ} (V : Fin n → Valuation (Fin m))
    (A : BundleAllocation n m) : Prop :=
  ∀ c : List (Fin n), c ≠ [] → cycleWeight (envyWeight V A) c ≤ 0

@[simp]
theorem walkWeight_nil {α : Type*} (w : α → α → ℝ) : walkWeight w [] = 0 := rfl

@[simp]
theorem walkWeight_singleton {α : Type*} (w : α → α → ℝ) (u : α) : walkWeight w [u] = 0 := rfl

@[simp]
theorem walkWeight_cons_cons {α : Type*} (w : α → α → ℝ) (u v : α) (rest : List α) :
    walkWeight w (u :: v :: rest) = w u v + walkWeight w (v :: rest) := rfl

/-- Splitting a walk at an intermediate vertex `x` adds the weights of the two subwalks. -/
theorem walkWeight_append_cons {α : Type*} (w : α → α → ℝ) :
    ∀ (l₁ : List α) (x : α) (l₂ : List α),
      walkWeight w (l₁ ++ x :: l₂) = walkWeight w (l₁ ++ [x]) + walkWeight w (x :: l₂)
  | [], x, l₂ => by simp
  | [u], x, l₂ => by simp
  | u :: v :: rest, x, l₂ => by
    have ih := walkWeight_append_cons w (v :: rest) x l₂
    simp only [List.cons_append, walkWeight_cons_cons] at ih ⊢
    linarith

@[simp]
theorem cycleWeight_nil {α : Type*} (w : α → α → ℝ) : cycleWeight w [] = 0 := rfl

@[simp]
theorem cycleWeight_cons {α : Type*} (w : α → α → ℝ) (u : α) (rest : List α) :
    cycleWeight w (u :: rest) = walkWeight w (u :: rest ++ [u]) := rfl

@[simp]
theorem envyWeight_self {n m : ℕ} (V : Fin n → Valuation (Fin m))
    (A : BundleAllocation n m) (i : Fin n) :
    envyWeight V A i i = 0 := by
  simp [envyWeight]

/-- Adding agent `i`'s current bundle value to `envyWeight V A i j` yields `V i (A.bundle j)`. -/
theorem envyWeight_add_val {n m : ℕ} (V : Fin n → Valuation (Fin m))
    (A : BundleAllocation n m) (i j : Fin n) :
    envyWeight V A i j + V i (A.bundle i) = V i (A.bundle j) := by
  unfold envyWeight
  ring

/-- Upper bound characterization for `envyWeight`. -/
theorem envyWeight_le_iff {n m : ℕ} (V : Fin n → Valuation (Fin m))
    (A : BundleAllocation n m) (i j : Fin n) (c : ℝ) :
    envyWeight V A i j ≤ c ↔ V i (A.bundle j) ≤ V i (A.bundle i) + c := by
  unfold envyWeight
  constructor <;> intro h <;> linarith

/-- Sum of `envyWeight` along a permutation `σ` equals the welfare gain of `σ`. -/
theorem sum_envyWeight_eq_sub {n m : ℕ} (V : Fin n → Valuation (Fin m))
    (A : BundleAllocation n m) (σ : Equiv.Perm (Fin n)) :
    ∑ i : Fin n, envyWeight V A i (σ i) =
      (∑ i : Fin n, V i (A.bundle (σ i))) - ∑ i : Fin n, V i (A.bundle i) := by
  unfold envyWeight
  rw [Finset.sum_sub_distrib]

end Papers.arxiv_2509_16802
