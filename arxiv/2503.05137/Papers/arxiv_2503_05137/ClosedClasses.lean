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

public import PaperLib.Probability.MarkovChain.OcinneidePerturbation
public import PaperLib.Probability.MarkovChain.Unichain

import PaperLib.Probability.MarkovChain.FundamentalMatrix
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Data.Nat.Find

/-!
# Closed Communicating Classes, Markov Chain Tree Theorem, and Absorption Probabilities

This module formalizes finite-state Markov chain preliminaries for zero-noise PageRank limits:

1. **Markov Chain Tree Theorem**: explicit rooted in-arborescence weight formulas for the
   stationary distribution of irreducible and unichain finite row-stochastic matrices.
2. **Communication and closed communicating classes**: the communication equivalence relation,
   closed communicating classes, class restriction matrices, irreducibility of restrictions,
   and unique class-supported stationary distributions.
3. **Closed class decomposition and absorption probabilities**: existence and disjointness of
   the closed communicating class decomposition, the transient state space, absorption
   probabilities via the collapsed unichain linear system, harmonicity, vanishing of
   stationary measures on transient states, and convex decomposition of stationary measures
   across closed classes.

## Main declarations

* `markovChainTree_stationary_eq`, `unichain_treeWeightSum_pos_of_mem_uniqueClosedClass`,
  `unichain_stationary_eq_treeWeightSum_div`.
* `Communicates`, `commClass`, `IsClosedClass`, `classRestriction`, `classStationary`,
  `isProbDist_classStationary`, `isStationaryMeasure_classStationary`,
  `eq_classStationary_of_isStationaryMeasure`, `classStationary_eq_treeWeightSum_div`.
* `ClosedClassDecomposition`, `exists_closedClassDecomposition`, `absorbedTransientMatrix`,
  `absorptionProb`, `absorptionProb_harmonic`, `absorptionProb_transient_eq`,
  `eq_zero_of_mem_transientSet_of_isStationaryMeasure`, `stationary_decomposition`.

## Source correspondence

Corresponds to `main-2.tex`:
* Markov chain tree theorem: `markovChainTree_stationary_eq`,
  `unichain_treeWeightSum_pos_of_mem_uniqueClosedClass`,
  `unichain_stationary_eq_treeWeightSum_div`.
* Communicating classes and class stationary distributions: `Communicates`, `commClass`,
  `IsClosedClass`, `classRestriction`, `classStationary`.
* Closed class decomposition, absorption probabilities, and stationary measure decomposition:
  `ClosedClassDecomposition`, `exists_closedClassDecomposition`, `absorptionProb`,
  `eq_zero_of_mem_transientSet_of_isStationaryMeasure`, `stationary_decomposition`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix
open Finset ProbabilityTheory

namespace Papers.arxiv_2503_05137

private lemma sum_subtype_eq_sum_filter {S : Type*} [Fintype S]
    (p : S → Prop) [DecidablePred p] [Fintype {x : S // p x}] (g : S → ℝ) :
    (∑ x : {x : S // p x}, g x.1) = ∑ x ∈ univ.filter p, g x := by
  symm
  exact Finset.sum_subtype (univ.filter p) (p := p) (fun x ↦ by simp) g

/-! ### 1. Markov Chain Tree Theorem -/

section MarkovChainTree

/-- **Markov Chain Tree Theorem** for irreducible finite row-stochastic matrices: the unique
stationary distribution is proportional to the total weight of rooted in-arborescences. -/
theorem markovChainTree_stationary_eq {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hstat : IsStationaryMeasure P π) (hprob : IsProbDist π) :
    ∀ i : S, π i = P.treeWeightSum i / ∑ j : S, P.treeWeightSum j :=
  Matrix.stationary_eq_treeWeightSum_div hP hIrr hstat hprob

/-- For a finite unichain matrix, every state in its unique closed communicating class has
strictly positive total rooted in-arborescence weight. -/
theorem unichain_treeWeightSum_pos_of_mem_uniqueClosedClass
    {S : Type*} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ}
    (hP : P.IsUnichain) {r : S} (hr : r ∈ hP.uniqueClosedClass) :
    0 < P.treeWeightSum r := by
  classical
  have hnn : ∀ i j : S, 0 ≤ P i j := hP.isStochasticMatrix.nonneg
  have hreach : ∀ x : S, ∃ k : ℕ, 0 < (P ^ k) x r :=
    fun x ↦ hP.forall_pow_pos_of_mem_uniqueClosedClass x hr
  let dist : S → ℕ := fun x ↦ Nat.find (hreach x)
  have hdist_spec (x : S) : 0 < (P ^ dist x) x r := Nat.find_spec (hreach x)
  have hstep : ∀ x : S, x ≠ r → ∃ y : S, 0 < P x y ∧ dist y < dist x := by
    intro x hxr
    have hdpos : 0 < dist x := by
      by_contra h0
      have hd0 : dist x = 0 := by omega
      have hpos0 := hdist_spec x
      rw [hd0, pow_zero, Matrix.one_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hxr] at hpos0
      exact lt_irrefl 0 hpos0
    set m := dist x - 1
    have hdm : dist x = m + 1 := by omega
    have hmul : 0 < (P ^ (m + 1)) x r := hdm ▸ hdist_spec x
    rw [pow_succ', Matrix.mul_apply] at hmul
    obtain ⟨y, _, hypos⟩ := (Finset.sum_pos_iff_of_nonneg fun z _ ↦
      mul_nonneg (hnn x z) (Matrix.pow_apply_nonneg hnn m z r)).mp hmul
    have hPxy : 0 < P x y := by
      by_contra! hle
      have h0 : P x y = 0 := le_antisymm hle (hnn x y)
      simp [h0] at hypos
    have hPmy : 0 < (P ^ m) y r := by
      by_contra! hle
      have h0 : (P ^ m) y r = 0 := le_antisymm hle (Matrix.pow_apply_nonneg hnn m y r)
      simp [h0] at hypos
    have hdy : dist y ≤ m := Nat.find_min' (hreach y) hPmy
    exact ⟨y, hPxy, by omega⟩
  let f : S → S := fun x ↦ if h : x = r then r else (hstep x h).choose
  have hf_r : f r = r := by simp [f]
  have hf_step {x : S} (hxr : x ≠ r) : 0 < P x (f x) ∧ dist (f x) < dist x := by
    simpa [f, hxr] using (hstep x hxr).choose_spec
  have hf_reach : ∀ n : ℕ, ∀ x : S, dist x ≤ n → ∃ k : ℕ, f^[k] x = r := by
    intro n
    induction n with
    | zero =>
      intro x hx
      have h0 : dist x = 0 := Nat.eq_zero_of_le_zero hx
      have hpos0 := hdist_spec x
      rw [h0, pow_zero, Matrix.one_apply] at hpos0
      by_cases hxr : x = r
      · exact ⟨0, hxr⟩
      · simp [hxr] at hpos0
    | succ n ih =>
      intro x hx
      by_cases hxr : x = r
      · exact ⟨0, hxr⟩
      · have hlt : dist (f x) ≤ n := by have := (hf_step hxr).2; omega
        obtain ⟨k, hk⟩ := ih (f x) hlt
        exact ⟨k + 1, by rw [Function.iterate_succ_apply, hk]⟩
  have hf_arb : Matrix.IsInArborescence r f := ⟨hf_r, fun x ↦ hf_reach (dist x) x le_rfl⟩
  have hf_wt : 0 < Matrix.arborescenceWeight P r f :=
    prod_pos fun x hx ↦ (hf_step (ne_of_mem_erase hx)).1
  rw [Matrix.treeWeightSum_def]
  exact Finset.sum_pos'
    (fun g _ ↦ Matrix.arborescenceWeight_nonneg hnn r g.1)
    ⟨⟨f, hf_arb⟩, mem_univ _, hf_wt⟩

/-- **Markov Chain Tree Theorem** for finite unichain matrices: the unique stationary distribution
equals `P.treeWeightSum r / ∑ s, P.treeWeightSum s`. -/
theorem unichain_stationary_eq_treeWeightSum_div
    {S : Type*} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ} (hP : P.IsUnichain) :
    ∀ r : S, hP.stationary r = P.treeWeightSum r / ∑ s : S, P.treeWeightSum s := by
  obtain ⟨y, hy⟩ := hP.uniqueClosedClass_spec.1
  have hy_mem : y ∈ hP.uniqueClosedClass := by
    rw [hy]
    exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
  have hy_pos : 0 < P.treeWeightSum y :=
    unichain_treeWeightSum_pos_of_mem_uniqueClosedClass hP hy_mem
  set Z : ℝ := ∑ s : S, P.treeWeightSum s
  have hZpos : 0 < Z :=
    Finset.sum_pos' (fun s _ ↦ Matrix.treeWeightSum_nonneg hP.isStochasticMatrix.nonneg s)
      ⟨y, mem_univ y, hy_pos⟩
  let τ : S → ℝ := fun s ↦ P.treeWeightSum s / Z
  have hτprob : IsProbDist τ := by
    refine ⟨fun s ↦ div_nonneg (Matrix.treeWeightSum_nonneg hP.isStochasticMatrix.nonneg s)
      hZpos.le, ?_⟩
    simp only [τ, ← sum_div]
    exact div_self hZpos.ne'
  have hτstat : IsStationaryMeasure P τ := by
    have hsmul : τ = Z⁻¹ • P.treeWeightSum := by
      ext s
      simp [τ, div_eq_inv_mul]
    rw [isStationaryMeasure_iff, hsmul, Matrix.smul_vecMul,
      (isStationaryMeasure_iff P P.treeWeightSum).mp
        (Matrix.isStationaryMeasure_treeWeightSum hP.isStochasticMatrix)]
  have heq : τ = hP.stationary := hP.eq_stationary hτprob hτstat
  intro r
  exact congrFun heq.symm r

end MarkovChainTree

/-! ### 2. Communication, Closed Communicating Classes, and Class Stationary Distributions -/

section CommunicatingClasses

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Two states `x` and `y` communicate under `P` if each can reach the other in finitely many
steps with positive transition weight. -/
def Communicates (P : Matrix S S ℝ) (x y : S) : Prop :=
  (∃ m : ℕ, 0 < (P ^ m) x y) ∧ (∃ n : ℕ, 0 < (P ^ n) y x)

/-- Definitional equality for `Communicates`. -/
theorem communicates_def (P : Matrix S S ℝ) (x y : S) :
    Communicates P x y = ((∃ m : ℕ, 0 < (P ^ m) x y) ∧ (∃ n : ℕ, 0 < (P ^ n) y x)) := by
  rfl

/-- Unfolding equivalence for `Communicates`. -/
@[simp, grind =]
theorem communicates_iff (P : Matrix S S ℝ) (x y : S) :
    Communicates P x y ↔ (∃ m : ℕ, 0 < (P ^ m) x y) ∧ (∃ n : ℕ, 0 < (P ^ n) y x) := by
  rfl

/-- Communication is reflexive (in zero steps). -/
theorem communicates_refl (P : Matrix S S ℝ) (x : S) : Communicates P x x :=
  ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩

/-- Communication is symmetric. -/
theorem communicates_symm {P : Matrix S S ℝ} {x y : S} (h : Communicates P x y) :
    Communicates P y x :=
  ⟨h.2, h.1⟩

/-- Communication is transitive for entrywise nonnegative matrices. -/
theorem communicates_trans {P : Matrix S S ℝ} (hP : ∀ i j, 0 ≤ P i j) {x y z : S}
    (hxy : Communicates P x y) (hyz : Communicates P y z) :
    Communicates P x z := by
  obtain ⟨⟨m₁, hm₁⟩, ⟨n₁, hn₁⟩⟩ := hxy
  obtain ⟨⟨m₂, hm₂⟩, ⟨n₂, hn₂⟩⟩ := hyz
  exact ⟨⟨m₁ + m₂, Matrix.pow_apply_add_pos_of_pos hP hm₁ hm₂⟩,
    ⟨n₂ + n₁, Matrix.pow_apply_add_pos_of_pos hP hn₂ hn₁⟩⟩

/-- Communication under an entrywise nonnegative matrix is an equivalence relation. -/
theorem equivalence_communicates {P : Matrix S S ℝ} (hP : ∀ i j, 0 ≤ P i j) :
    Equivalence (Communicates P) :=
  ⟨communicates_refl P, communicates_symm, communicates_trans hP⟩

/-- The communicating class of state `x` under `P`. -/
def commClass (P : Matrix S S ℝ) (x : S) : Set S :=
  {y : S | Communicates P x y}

/-- Definitional equality for `commClass`. -/
theorem commClass_def (P : Matrix S S ℝ) (x : S) :
    commClass P x = {y : S | Communicates P x y} := by
  rfl

/-- Membership characterization for `commClass`. -/
@[simp, grind =]
theorem mem_commClass_iff (P : Matrix S S ℝ) (x y : S) :
    y ∈ commClass P x ↔ Communicates P x y := by
  rfl

/-- A subset `C : Set S` is a closed communicating class of `P` if it is the communicating class
of some state and no transition leaves `C`. -/
def IsClosedClass (P : Matrix S S ℝ) (C : Set S) : Prop :=
  (∃ y : S, C = commClass P y) ∧ ∀ x ∈ C, ∀ z ∉ C, P x z = 0

/-- Definitional equality for `IsClosedClass`. -/
theorem isClosedClass_def (P : Matrix S S ℝ) (C : Set S) :
    IsClosedClass P C =
      ((∃ y : S, C = commClass P y) ∧ ∀ x ∈ C, ∀ z ∉ C, P x z = 0) := by
  rfl

/-- Unfolding equivalence for `IsClosedClass`. -/
@[simp, grind =]
theorem isClosedClass_iff (P : Matrix S S ℝ) (C : Set S) :
    IsClosedClass P C ↔
      (∃ y : S, C = commClass P y) ∧ ∀ x ∈ C, ∀ z ∉ C, P x z = 0 := by
  rfl

/-- Every closed communicating class is nonempty. -/
theorem IsClosedClass.nonempty {P : Matrix S S ℝ} {C : Set S} (hC : IsClosedClass P C) :
    C.Nonempty := by
  obtain ⟨⟨y, rfl⟩, _⟩ := hC
  exact ⟨y, communicates_refl P y⟩

/-- No multi-step transition from a closed class can exit that class. -/
theorem IsClosedClass.pow_eq_zero_of_mem_of_notMem {P : Matrix S S ℝ} {C : Set S}
    (hC : IsClosedClass P C) {x z : S} (hx : x ∈ C) (hz : z ∉ C) (n : ℕ) :
    (P ^ n) x z = 0 := by
  induction n generalizing x with
  | zero =>
    have hxz : x ≠ z := fun h ↦ hz (h ▸ hx)
    simp [hxz]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    by_cases hw : w ∈ C
    · rw [ih hw, mul_zero]
    · rw [hC.2 x hx w hw, zero_mul]

private lemma isClosedClass_subset_of_mem {P : Matrix S S ℝ} {A B : Set S}
    (hA : IsClosedClass P A) (hB : IsClosedClass P B) {x : S} (hxA : x ∈ A) (hxB : x ∈ B) :
    A ⊆ B := by
  obtain ⟨y, rfl⟩ := hA.1
  obtain ⟨n, hn⟩ := ((mem_commClass_iff P y x).mp hxA).2
  have hyB : y ∈ B := by
    by_contra hy
    linarith [hB.pow_eq_zero_of_mem_of_notMem hxB hy n]
  intro z hz
  obtain ⟨m, hm⟩ := ((mem_commClass_iff P y z).mp hz).1
  by_contra hzB
  linarith [hB.pow_eq_zero_of_mem_of_notMem hyB hzB m]

/-- Distinct closed communicating classes are disjoint. -/
theorem IsClosedClass.disjoint_of_ne {P : Matrix S S ℝ} {C₁ C₂ : Set S}
    (hC₁ : IsClosedClass P C₁) (hC₂ : IsClosedClass P C₂) (hne : C₁ ≠ C₂) :
    Disjoint C₁ C₂ := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  exact hne (Set.Subset.antisymm
    (isClosedClass_subset_of_mem hC₁ hC₂ hx₁ hx₂)
    (isClosedClass_subset_of_mem hC₂ hC₁ hx₂ hx₁))

/-- Restriction of a transition matrix `P` to a subset `C : Set S` of states. -/
def classRestriction {S : Type*} (P : Matrix S S ℝ) (C : Set S) : Matrix C C ℝ :=
  P.submatrix Subtype.val Subtype.val

/-- Definitional equality for `classRestriction`. -/
theorem classRestriction_def {S : Type*} (P : Matrix S S ℝ) (C : Set S) :
    classRestriction P C = P.submatrix Subtype.val Subtype.val := by
  rfl

/-- Entrywise evaluation of `classRestriction`. -/
@[simp, grind =]
theorem classRestriction_apply {S : Type*} (P : Matrix S S ℝ) (C : Set S) (x y : C) :
    classRestriction P C x y = P x.1 y.1 := by
  rfl

/-- Restricting a row-stochastic matrix to a closed class preserves row-stochasticity. -/
theorem IsClosedClass.isStochasticMatrix_classRestriction {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) {C : Set S} [Fintype C] (hC : IsClosedClass P C) :
    IsStochasticMatrix (classRestriction P C) := by
  classical
  refine ⟨fun x y ↦ hP.nonneg x.1 y.1, fun x ↦ ?_⟩
  have hsub : ∑ y : C, classRestriction P C x y = ∑ y ∈ univ.filter (· ∈ C), P x.1 y :=
    sum_subtype_eq_sum_filter (fun y ↦ y ∈ C) (fun y ↦ P x.1 y)
  have hcompl : ∑ y ∈ univ.filter (fun y ↦ y ∉ C), P x.1 y = 0 :=
    Finset.sum_eq_zero fun y hy ↦ hC.2 x.1 x.2 y (Finset.mem_filter.mp hy).2
  rw [hsub, ← add_zero (∑ y ∈ univ.filter (· ∈ C), P x.1 y), ← hcompl,
    Finset.sum_filter_add_sum_filter_not univ (· ∈ C) (fun y ↦ P x.1 y), hP.row_sum x.1]

/-- Matrix powers commute with restriction to a closed class. -/
theorem IsClosedClass.pow_classRestriction_apply {P : Matrix S S ℝ}
    {C : Set S} [Fintype C] (hC : IsClosedClass P C)
    (n : ℕ) {x y : S} (hx : x ∈ C) (hy : y ∈ C) :
    (classRestriction P C ^ n) ⟨x, hx⟩ ⟨y, hy⟩ = (P ^ n) x y := by
  classical
  induction n generalizing x with
  | zero =>
    simp [Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply]
    have hsub : ∑ z : C, classRestriction P C ⟨x, hx⟩ z *
        (classRestriction P C ^ n) z ⟨y, hy⟩ =
        ∑ z ∈ univ.filter (· ∈ C), P x z * (P ^ n) z y := by
      rw [← sum_subtype_eq_sum_filter (fun z ↦ z ∈ C) (fun z ↦ P x z * (P ^ n) z y)]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [classRestriction_apply, ih z.2]
    have hcompl : ∑ z ∈ univ.filter (fun z ↦ z ∉ C), P x z * (P ^ n) z y = 0 :=
      Finset.sum_eq_zero fun z hz ↦ by
        rw [hC.2 x hx z (Finset.mem_filter.mp hz).2, zero_mul]
    rw [hsub, ← add_zero (∑ z ∈ univ.filter (· ∈ C), P x z * (P ^ n) z y), ← hcompl,
      Finset.sum_filter_add_sum_filter_not univ (· ∈ C) (fun z ↦ P x z * (P ^ n) z y)]

/-- The restriction of a row-stochastic matrix to a closed communicating class is irreducible. -/
theorem IsClosedClass.isIrreducible_classRestriction {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) {C : Set S} (hC : IsClosedClass P C) :
    (classRestriction P C).IsIrreducible := by
  classical
  have hStoch : IsStochasticMatrix (classRestriction P C) :=
    hC.isStochasticMatrix_classRestriction hP
  rw [Matrix.isIrreducible_iff_exists_pow_pos hStoch.nonneg]
  rintro ⟨i, hi⟩ ⟨j, hj⟩
  have hrow : 0 < ∑ z : C, classRestriction P C ⟨i, hi⟩ z := by
    rw [hStoch.row_sum ⟨i, hi⟩]
    exact zero_lt_one
  obtain ⟨⟨z, hz⟩, _, hiz⟩ := (Finset.sum_pos_iff_of_nonneg
    fun w _ ↦ hStoch.nonneg ⟨i, hi⟩ w).mp hrow
  obtain ⟨y, hy⟩ := hC.1
  have hyz : Communicates P y z := (mem_commClass_iff P y z).mp (hy ▸ hz)
  have hyj : Communicates P y j := (mem_commClass_iff P y j).mp (hy ▸ hj)
  obtain ⟨m, hm⟩ := (communicates_trans hP.nonneg (communicates_symm hyz) hyj).1
  have hmC : 0 < (classRestriction P C ^ m) ⟨z, hz⟩ ⟨j, hj⟩ := by
    rwa [hC.pow_classRestriction_apply m hz hj]
  have h1 : 0 < (classRestriction P C ^ 1) ⟨i, hi⟩ ⟨z, hz⟩ := by simpa using hiz
  exact ⟨1 + m, Nat.add_pos_left Nat.one_pos m,
    Matrix.pow_apply_add_pos_of_pos hStoch.nonneg h1 hmC⟩

/-- The unique stationary probability distribution supported on a closed communicating class `C`,
extended by zero outside `C`. -/
noncomputable def classStationary (P : Matrix S S ℝ) (C : Set S) : S → ℝ := by
  classical
  exact if h : IsStochasticMatrix P ∧ IsClosedClass P C then
    have : Nonempty C := h.2.nonempty.to_subtype
    let hUni := (h.2.isIrreducible_classRestriction h.1).isUnichain
      (h.2.isStochasticMatrix_classRestriction h.1)
    fun x ↦ if hx : x ∈ C then hUni.stationary ⟨x, hx⟩ else 0
  else
    fun _ ↦ 0

/-- Outside `C`, `classStationary P C` vanishes identically. -/
@[simp, grind =]
theorem classStationary_eq_zero_of_notMem (P : Matrix S S ℝ) (C : Set S)
    {x : S} (hx : x ∉ C) : classStationary P C x = 0 := by
  classical
  unfold classStationary
  split_ifs <;> simp [hx]

private lemma classStationary_eq_stationary {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {C : Set S} (hC : IsClosedClass P C) :
    let _ := Classical.decPred (· ∈ C)
    ∀ {x : S} (hx : x ∈ C),
      have : Nonempty C := hC.nonempty.to_subtype
      classStationary P C x =
        ((hC.isIrreducible_classRestriction hP).isUnichain
          (hC.isStochasticMatrix_classRestriction hP)).stationary ⟨x, hx⟩ := by
  dsimp only
  classical
  intro x hx
  unfold classStationary
  split_ifs with h1
  · dsimp only
    split_ifs
    rfl
  · exact absurd ⟨hP, hC⟩ h1

/-- `classStationary P C` is a probability distribution on `S`. -/
theorem isProbDist_classStationary {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {C : Set S} (hC : IsClosedClass P C) : IsProbDist (classStationary P C) := by
  classical
  have : Nonempty C := hC.nonempty.to_subtype
  let hUni := (hC.isIrreducible_classRestriction hP).isUnichain
    (hC.isStochasticMatrix_classRestriction hP)
  refine ⟨fun x ↦ ?_, ?_⟩
  · by_cases hx : x ∈ C
    · rw [classStationary_eq_stationary hP hC hx]
      exact hUni.isProbDist_stationary.nonneg ⟨x, hx⟩
    · simp [hx]
  · have hsub : ∑ x : C, classStationary P C x.1 = ∑ x ∈ univ.filter (· ∈ C),
        classStationary P C x :=
      sum_subtype_eq_sum_filter (fun x ↦ x ∈ C) (fun x ↦ classStationary P C x)
    have hcompl : ∑ x ∈ univ.filter (fun x ↦ x ∉ C), classStationary P C x = 0 :=
      Finset.sum_eq_zero fun x hx ↦
        classStationary_eq_zero_of_notMem P C (Finset.mem_filter.mp hx).2
    rw [← Finset.sum_filter_add_sum_filter_not univ (· ∈ C) (classStationary P C),
      hcompl, add_zero, ← hsub]
    have hsumC : ∑ x : C, classStationary P C x.1 = ∑ x : C, hUni.stationary x :=
      Finset.sum_congr rfl fun x _ ↦ classStationary_eq_stationary hP hC x.2
    rw [hsumC, hUni.isProbDist_stationary.sum_eq_one]

/-- `classStationary P C` is stationary for `P`. -/
theorem isStationaryMeasure_classStationary {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {C : Set S} (hC : IsClosedClass P C) : IsStationaryMeasure P (classStationary P C) := by
  classical
  have : Nonempty C := hC.nonempty.to_subtype
  let hUni := (hC.isIrreducible_classRestriction hP).isUnichain
    (hC.isStochasticMatrix_classRestriction hP)
  rw [isStationaryMeasure_iff]
  ext y
  simp only [Matrix.vecMul, dotProduct]
  have hcompl : ∑ x ∈ univ.filter (fun x ↦ x ∉ C), classStationary P C x * P x y = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      rw [classStationary_eq_zero_of_notMem P C (Finset.mem_filter.mp hx).2, zero_mul]
  have hsub : ∑ x : C, classStationary P C x.1 * P x.1 y =
      ∑ x ∈ univ.filter (· ∈ C), classStationary P C x * P x y :=
    sum_subtype_eq_sum_filter (fun x ↦ x ∈ C) (fun x ↦ classStationary P C x * P x y)
  rw [← Finset.sum_filter_add_sum_filter_not univ (· ∈ C) (fun x ↦ classStationary P C x * P x y),
    hcompl, add_zero, ← hsub]
  by_cases hy : y ∈ C
  · have hstatC := congrFun
      ((isStationaryMeasure_iff (classRestriction P C) hUni.stationary).mp
        hUni.isStationaryMeasure_stationary) ⟨y, hy⟩
    simp only [Matrix.vecMul, dotProduct, classRestriction_apply] at hstatC
    have hterm : ∑ x : C, classStationary P C x.1 * P x.1 y =
        ∑ x : C, hUni.stationary x * P x.1 y :=
      Finset.sum_congr rfl fun x _ ↦ by rw [classStationary_eq_stationary hP hC x.2]
    rw [hterm, hstatC, classStationary_eq_stationary hP hC hy]
  · rw [classStationary_eq_zero_of_notMem P C hy]
    exact Finset.sum_eq_zero fun x _ ↦ by rw [hC.2 x.1 x.2 y hy, mul_zero]

/-- `classStationary P C` is strictly positive on every state in `C`. -/
theorem classStationary_pos_of_mem {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {C : Set S} (hC : IsClosedClass P C) {x : S} (hx : x ∈ C) :
    0 < classStationary P C x := by
  classical
  have : Nonempty C := hC.nonempty.to_subtype
  let hIrr := hC.isIrreducible_classRestriction hP
  let hStoch := hC.isStochasticMatrix_classRestriction hP
  let hUni := hIrr.isUnichain hStoch
  rw [classStationary_eq_stationary hP hC hx]
  exact Matrix.pos_of_isIrreducible_isStationaryMeasure_isProbDist hIrr
    hUni.isStationaryMeasure_stationary hUni.isProbDist_stationary ⟨x, hx⟩

/-- The total mass of `classStationary P C` over `C` equals `1`. -/
theorem sum_classStationary_mem_eq_one {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {C : Set S} (hC : IsClosedClass P C) :
    let _ := Classical.decPred (· ∈ C)
    ∑ x ∈ univ.filter (· ∈ C), classStationary P C x = 1 := by
  dsimp only
  classical
  have hcompl : ∑ x ∈ univ.filter (fun x ↦ x ∉ C), classStationary P C x = 0 :=
    Finset.sum_eq_zero fun x hx ↦
      classStationary_eq_zero_of_notMem P C (Finset.mem_filter.mp hx).2
  have htot := (isProbDist_classStationary hP hC).sum_eq_one
  rw [← Finset.sum_filter_add_sum_filter_not univ (· ∈ C) (classStationary P C),
    hcompl, add_zero] at htot
  exact htot

/-- Any nonnegative stationary measure supported on a closed communicating class `C` is a scalar
multiple of `classStationary P C`. -/
theorem eq_classStationary_of_isStationaryMeasure {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {C : Set S} (hC : IsClosedClass P C) {π : S → ℝ} (hπ_nn : ∀ x, 0 ≤ π x)
    (hπ_out : ∀ x ∉ C, π x = 0) (hstat : IsStationaryMeasure P π) (x : S) :
    let _ := Classical.decPred (· ∈ C)
    π x = (∑ u ∈ univ.filter (· ∈ C), π u) * classStationary P C x := by
  dsimp only
  classical
  set c : ℝ := ∑ u ∈ univ.filter (· ∈ C), π u
  have hc_nonneg : 0 ≤ c := Finset.sum_nonneg fun u _ ↦ hπ_nn u
  have hsum_all : ∑ u : S, π u = c := by
    have hcompl : ∑ u ∈ univ.filter (fun u ↦ u ∉ C), π u = 0 :=
      Finset.sum_eq_zero fun u hu ↦ hπ_out u (Finset.mem_filter.mp hu).2
    rw [← Finset.sum_filter_add_sum_filter_not univ (· ∈ C) π, hcompl, add_zero]
  rcases eq_or_lt_of_le hc_nonneg with hc0 | hcpos
  · have hzero : ∀ u : S, π u = 0 := fun u ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦ hπ_nn v).mp
        (hsum_all.trans hc0.symm) u (mem_univ u)
    rw [hzero x, ← hc0, zero_mul]
  · by_cases hx : x ∈ C
    · have : Nonempty C := hC.nonempty.to_subtype
      let hIrr := hC.isIrreducible_classRestriction hP
      let hStoch := hC.isStochasticMatrix_classRestriction hP
      let hUni := hIrr.isUnichain hStoch
      let νC : C → ℝ := fun u ↦ c⁻¹ * π u.1
      have hνC_prob : IsProbDist νC := by
        refine ⟨fun u ↦ mul_nonneg (inv_nonneg.mpr hc_nonneg) (hπ_nn u.1), ?_⟩
        simp only [νC, ← Finset.mul_sum]
        have hsub : ∑ u : C, π u.1 = c := sum_subtype_eq_sum_filter (fun u ↦ u ∈ C) π
        rw [hsub, inv_mul_cancel₀ hcpos.ne']
      have hνC_stat : IsStationaryMeasure (classRestriction P C) νC := by
        rw [isStationaryMeasure_iff]
        ext v
        simp only [Matrix.vecMul, dotProduct, classRestriction_apply, νC]
        have hsub : ∑ u : C, c⁻¹ * π u.1 * P u.1 v.1 =
            ∑ u ∈ univ.filter (· ∈ C), c⁻¹ * π u * P u v.1 :=
          sum_subtype_eq_sum_filter (fun u ↦ u ∈ C) (fun u ↦ c⁻¹ * π u * P u v.1)
        have hcompl : ∑ u ∈ univ.filter (fun u ↦ u ∉ C), c⁻¹ * π u * P u v.1 = 0 :=
          Finset.sum_eq_zero fun u hu ↦ by
            rw [hπ_out u (Finset.mem_filter.mp hu).2, mul_zero, zero_mul]
        rw [hsub, ← add_zero (∑ u ∈ univ.filter (· ∈ C), c⁻¹ * π u * P u v.1), ← hcompl,
          Finset.sum_filter_add_sum_filter_not univ (· ∈ C) (fun u ↦ c⁻¹ * π u * P u v.1)]
        have hmul : ∑ u : S, c⁻¹ * π u * P u v.1 = c⁻¹ * (π ᵥ* P) v.1 := by
          simp only [Matrix.vecMul, dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun u _ ↦ by ring
        rw [hmul, (isStationaryMeasure_iff P π).mp hstat]
      have hνC_eq : νC = hUni.stationary :=
        Matrix.eq_of_isIrreducible_isStationaryMeasure_isProbDist hIrr hνC_stat hνC_prob
          hUni.isStationaryMeasure_stationary hUni.isProbDist_stationary
      have hpt := congrFun hνC_eq ⟨x, hx⟩
      simp only [νC] at hpt
      rw [classStationary_eq_stationary hP hC hx, ← hpt]
      field_simp [hcpos.ne']
    · rw [hπ_out x hx, classStationary_eq_zero_of_notMem P C hx, mul_zero]

/-- Markov Chain Tree formula for the class stationary distribution `classStationary P C`. -/
theorem classStationary_eq_treeWeightSum_div {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {C : Set S} [Fintype C] (hC : IsClosedClass P C) (x : C) :
    classStationary P C x.1 =
      (classRestriction P C).treeWeightSum x / ∑ u : C, (classRestriction P C).treeWeightSum u := by
  classical
  let P_C := classRestriction P C
  have hStoch : IsStochasticMatrix P_C := hC.isStochasticMatrix_classRestriction hP
  have hIrr : P_C.IsIrreducible := hC.isIrreducible_classRestriction hP
  let π_C : C → ℝ := fun u ↦ classStationary P C u.1
  have hprob : IsProbDist π_C := by
    refine ⟨fun u ↦ (isProbDist_classStationary hP hC).nonneg u.1, ?_⟩
    have hsub : ∑ u : C, classStationary P C u.1 =
        ∑ u ∈ univ.filter (· ∈ C), classStationary P C u :=
      sum_subtype_eq_sum_filter (fun u ↦ u ∈ C) (fun u ↦ classStationary P C u)
    change ∑ u : C, classStationary P C u.1 = 1
    rw [hsub, sum_classStationary_mem_eq_one hP hC]
  have hstat : IsStationaryMeasure P_C π_C := by
    rw [isStationaryMeasure_iff]
    ext v
    simp only [Matrix.vecMul, dotProduct, P_C, classRestriction_apply, π_C]
    have hsub : ∑ u : C, classStationary P C u.1 * P u.1 v.1 =
        ∑ u ∈ univ.filter (· ∈ C), classStationary P C u * P u v.1 :=
      sum_subtype_eq_sum_filter (fun u ↦ u ∈ C) (fun u ↦ classStationary P C u * P u v.1)
    have hcompl : ∑ u ∈ univ.filter (fun u ↦ u ∉ C), classStationary P C u * P u v.1 = 0 :=
      Finset.sum_eq_zero fun u hu ↦ by
        rw [classStationary_eq_zero_of_notMem P C (Finset.mem_filter.mp hu).2, zero_mul]
    rw [hsub, ← add_zero (∑ u ∈ univ.filter (· ∈ C), classStationary P C u * P u v.1), ← hcompl,
      Finset.sum_filter_add_sum_filter_not univ (· ∈ C) (fun u ↦ classStationary P C u * P u v.1)]
    exact congrFun ((isStationaryMeasure_iff P (classStationary P C)).mp
      (isStationaryMeasure_classStationary hP hC)) v.1
  exact Matrix.stationary_eq_treeWeightSum_div hStoch hIrr hstat hprob x

end CommunicatingClasses

/-! ### 3. Closed Class Decomposition and Absorption Probabilities -/

section AbsorptionAndDecomposition

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- A finite decomposition of the closed communicating classes of `P`: an indexed family of
`m ≥ 1` pairwise distinct closed communicating classes such that every state in `S` can reach
the union of these classes in finitely many steps. -/
@[ext]
structure ClosedClassDecomposition (P : Matrix S S ℝ) where
  /-- Number of closed communicating classes in the decomposition. -/
  m : ℕ
  m_pos : 0 < m
  /-- Indexed family of closed communicating classes. -/
  classes : Fin m → Set S
  isClosedClass : ∀ k, IsClosedClass P (classes k)
  injective : Function.Injective classes
  reaches_union : ∀ x : S, ∃ k : Fin m, ∃ y ∈ classes k, ∃ n : ℕ, 0 < (P ^ n) x y

/-- Distinct classes in a `ClosedClassDecomposition` are disjoint. -/
theorem ClosedClassDecomposition.disjoint {P : Matrix S S ℝ} (D : ClosedClassDecomposition P)
    {i j : Fin D.m} (hij : i ≠ j) : Disjoint (D.classes i) (D.classes j) :=
  (D.isClosedClass i).disjoint_of_ne (D.isClosedClass j) (D.injective.ne hij)

/-- Every state belongs to at most one closed communicating class in a decomposition. -/
theorem ClosedClassDecomposition.mem_unique {P : Matrix S S ℝ} (D : ClosedClassDecomposition P)
    {x : S} {i j : Fin D.m} (hi : x ∈ D.classes i) (hj : x ∈ D.classes j) : i = j := by
  by_contra hij
  exact Set.disjoint_left.mp (D.disjoint hij) hi hj

/-- The transient state set associated with a `ClosedClassDecomposition`: the complement of the
union of all closed communicating classes. -/
def ClosedClassDecomposition.transientSet {P : Matrix S S ℝ} (D : ClosedClassDecomposition P) :
    Set S :=
  (⋃ k, D.classes k)ᶜ

/-- Definitional equality for `ClosedClassDecomposition.transientSet`. -/
theorem ClosedClassDecomposition.transientSet_def {P : Matrix S S ℝ}
    (D : ClosedClassDecomposition P) :
    D.transientSet = (⋃ k, D.classes k)ᶜ := by rfl

/-- Membership characterization for `ClosedClassDecomposition.transientSet`. -/
@[simp, grind =]
theorem ClosedClassDecomposition.mem_transientSet_iff {P : Matrix S S ℝ}
    (D : ClosedClassDecomposition P) (x : S) :
    x ∈ D.transientSet ↔ ∀ k, x ∉ D.classes k := by
  simp [ClosedClassDecomposition.transientSet]

private lemma toKernel_pow_pos_iff [MeasurableSpace S] [MeasurableSingletonClass S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (n : ℕ) (x y : S) :
    0 < ((Matrix.rowStochastic.toKernel (IsStochasticMatrix.toRowStochastic hP)) ^ n) x {y} ↔
      0 < (P ^ n) x y := by
  rw [← Matrix.rowStochastic.toKernel_pow, Matrix.rowStochastic.toKernel_apply_singleton,
    SubmonoidClass.coe_pow, ENNReal.coe_pos, ← NNReal.coe_pos,
    IsStochasticMatrix.coe_toRowStochastic_pow_apply hP]

private lemma toKernel_communicatingClass_eq [MeasurableSpace S] [MeasurableSingletonClass S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (y : S) :
    (Matrix.rowStochastic.toKernel
      (IsStochasticMatrix.toRowStochastic hP)).communicatingClass y = commClass P y := by
  ext z
  simp [Kernel.mem_communicatingClass_iff, Kernel.communicates_def, Kernel.reaches_def,
    toKernel_pow_pos_iff hP, mem_commClass_iff, communicates_iff]

private lemma toKernel_isClosedSet_iff [MeasurableSpace S] [MeasurableSingletonClass S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (C : Set S) :
    (Matrix.rowStochastic.toKernel (IsStochasticMatrix.toRowStochastic hP)).IsClosedSet C ↔
      ∀ x ∈ C, ∀ z ∉ C, P x z = 0 := by
  classical
  rw [Kernel.isClosedSet_def]
  refine forall₂_congr fun x _ ↦ ?_
  constructor
  · intro hx z hz
    have hle : ((Matrix.rowStochastic.toKernel (IsStochasticMatrix.toRowStochastic hP)) x) {z} ≤
        0 := hx ▸ MeasureTheory.measure_mono (Set.singleton_subset_iff.mpr hz)
    have h0 : ((Matrix.rowStochastic.toKernel (IsStochasticMatrix.toRowStochastic hP)) x) {z} =
        0 := le_antisymm hle bot_le
    rwa [Matrix.rowStochastic.toKernel_apply_singleton, ENNReal.coe_eq_zero, ← NNReal.coe_eq_zero,
      IsStochasticMatrix.coe_toRowStochastic_apply hP] at h0
  · intro hx
    let s : Finset S := univ.filter (· ∉ C)
    have hs : (⋃ z ∈ s, ({z} : Set S)) = Cᶜ := by
      ext z
      simp [s]
    rw [← hs, MeasureTheory.measure_biUnion_finset
      (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab) (fun a _ ↦ measurableSet_singleton a)]
    refine Finset.sum_eq_zero fun z hz ↦ ?_
    rw [Matrix.rowStochastic.toKernel_apply_singleton, ENNReal.coe_eq_zero, ← NNReal.coe_eq_zero,
      IsStochasticMatrix.coe_toRowStochastic_apply hP]
    exact hx z (by simpa [s] using hz)

/-- Every finite-state row-stochastic matrix on a nonempty state space admits a
`ClosedClassDecomposition`. -/
theorem exists_closedClassDecomposition [Nonempty S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) : Nonempty (ClosedClassDecomposition P) := by
  classical
  let _ : MeasurableSpace S := ⊤
  have _ : DiscreteMeasurableSpace S := ⟨fun _ ↦ trivial⟩
  let κ := Matrix.rowStochastic.toKernel (IsStochasticMatrix.toRowStochastic hP)
  have hreach : ∀ x : S, ∃ y : S, (∃ n : ℕ, 0 < (P ^ n) x y) ∧
      IsClosedClass P (commClass P y) := by
    intro x
    obtain ⟨y, hxy, hy_closed⟩ := κ.exists_reaches_isClosedSet_communicatingClass x
    obtain ⟨n, hn⟩ := (Kernel.reaches_def x y).mp hxy
    rw [toKernel_pow_pos_iff hP] at hn
    rw [toKernel_communicatingClass_eq hP, toKernel_isClosedSet_iff hP] at hy_closed
    exact ⟨y, ⟨n, hn⟩, ⟨y, rfl⟩, hy_closed⟩
  let ℱ : Finset (Set S) := univ.filter (fun C : Set S ↦ IsClosedClass P C)
  obtain ⟨x₀⟩ := ‹Nonempty S›
  obtain ⟨y₀, _, hy₀⟩ := hreach x₀
  have hℱ_nonempty : ℱ.Nonempty := ⟨commClass P y₀, mem_filter.mpr ⟨mem_univ _, hy₀⟩⟩
  let e : Fin ℱ.card ≃ ℱ := (Finset.equivFin ℱ).symm
  refine ⟨⟨ℱ.card, Finset.card_pos.mpr hℱ_nonempty, fun k ↦ (e k).1,
    fun k ↦ (mem_filter.mp (e k).2).2,
    fun i j hij ↦ e.injective (Subtype.ext hij), fun x ↦ ?_⟩⟩
  obtain ⟨y, ⟨n, hn⟩, hy⟩ := hreach x
  let k : Fin ℱ.card := e.symm ⟨commClass P y, mem_filter.mpr ⟨mem_univ _, hy⟩⟩
  have hk : (e k).1 = commClass P y := congrArg Subtype.val (e.apply_symm_apply _)
  exact ⟨k, y, hk ▸ communicates_refl P y, n, hn⟩

/-- The collapsed Markov chain obtained by merging all closed communicating classes of `D` into a
single absorbing state `none` while retaining transient states `some t`. -/
noncomputable def absorbedTransientMatrix (P : Matrix S S ℝ)
    (D : ClosedClassDecomposition P) :
    Matrix (Option {x : S // x ∈ D.transientSet})
      (Option {x : S // x ∈ D.transientSet}) ℝ := by
  classical
  exact Matrix.of fun u v ↦ match u, v with
    | none, none => 1
    | none, some _ => 0
    | some t, none => ∑ y ∈ univ.filter (· ∈ ⋃ k, D.classes k), P t.1 y
    | some t, some t' => P t.1 t'.1

@[simp]
private lemma absorbedTransientMatrix_none_none (P : Matrix S S ℝ)
    (D : ClosedClassDecomposition P) :
    absorbedTransientMatrix P D none none = 1 := by
  unfold absorbedTransientMatrix
  rfl

@[simp]
private lemma absorbedTransientMatrix_none_some (P : Matrix S S ℝ)
    (D : ClosedClassDecomposition P) (t' : {x : S // x ∈ D.transientSet}) :
    absorbedTransientMatrix P D none (some t') = 0 := by
  unfold absorbedTransientMatrix
  rfl

private lemma absorbedTransientMatrix_some_none (P : Matrix S S ℝ)
    (D : ClosedClassDecomposition P) (t : {x : S // x ∈ D.transientSet}) :
    absorbedTransientMatrix P D (some t) none =
      let _ := Classical.decPred (· ∈ ⋃ k, D.classes k)
      ∑ y ∈ univ.filter (· ∈ ⋃ k, D.classes k), P t.1 y := by
  unfold absorbedTransientMatrix
  rfl

@[simp]
private lemma absorbedTransientMatrix_some_some (P : Matrix S S ℝ)
    (D : ClosedClassDecomposition P) (t t' : {x : S // x ∈ D.transientSet}) :
    absorbedTransientMatrix P D (some t) (some t') = P t.1 t'.1 := by
  unfold absorbedTransientMatrix
  rfl

private lemma isStochasticMatrix_absorbedTransientMatrix {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (D : ClosedClassDecomposition P) :
    let _ := Classical.decPred (· ∈ D.transientSet)
    IsStochasticMatrix (absorbedTransientMatrix P D) := by
  dsimp only
  classical
  refine ⟨fun u v ↦ ?_, fun u ↦ ?_⟩
  · cases u with
    | none =>
      cases v with
      | none => simp
      | some t' => simp
    | some t =>
      cases v with
      | none =>
        rw [absorbedTransientMatrix_some_none]
        exact Finset.sum_nonneg fun y _ ↦ hP.nonneg t.1 y
      | some t' =>
        simp [hP.nonneg t.1 t'.1]
  · cases u with
    | none =>
      rw [Fintype.sum_option]
      simp
    | some t =>
      rw [Fintype.sum_option, absorbedTransientMatrix_some_none]
      simp_rw [absorbedTransientMatrix_some_some]
      have hsub : ∑ t' : {x : S // x ∈ D.transientSet}, P t.1 t'.1 =
          ∑ y ∈ univ.filter (· ∈ D.transientSet), P t.1 y :=
        sum_subtype_eq_sum_filter (fun y ↦ y ∈ D.transientSet) (fun y ↦ P t.1 y)
      have hfilter : univ.filter (· ∈ D.transientSet) =
          univ.filter (fun y ↦ y ∉ ⋃ k, D.classes k) := by
        ext y
        simp [ClosedClassDecomposition.transientSet]
      rw [hsub, hfilter,
        Finset.sum_filter_add_sum_filter_not univ (· ∈ ⋃ k, D.classes k) (fun y ↦ P t.1 y),
        hP.row_sum t.1]

private lemma pow_absorbedTransientMatrix_none (P : Matrix S S ℝ)
    (D : ClosedClassDecomposition P) (n : ℕ) :
    let _ := Classical.decPred (· ∈ D.transientSet)
    (absorbedTransientMatrix P D ^ n) none none = 1 ∧
      ∀ t : {x : S // x ∈ D.transientSet}, (absorbedTransientMatrix P D ^ n) none (some t) = 0 := by
  dsimp only
  classical
  induction n with
  | zero =>
    simp
  | succ n ih =>
    refine ⟨?_, fun t ↦ ?_⟩
    · rw [pow_succ, Matrix.mul_apply, Fintype.sum_option]
      simp [ih.1, ih.2]
    · rw [pow_succ, Matrix.mul_apply, Fintype.sum_option]
      simp [ih.1, ih.2]

private lemma isUnichain_absorbedTransientMatrix {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (D : ClosedClassDecomposition P) :
    let _ := Classical.decPred (· ∈ D.transientSet)
    (absorbedTransientMatrix P D).IsUnichain := by
  dsimp only
  classical
  let T := {x : S // x ∈ D.transientSet}
  let Q := absorbedTransientMatrix P D
  have hQ : IsStochasticMatrix Q := isStochasticMatrix_absorbedTransientMatrix hP D
  rw [Matrix.isUnichain_iff_exists_forall_pow_pos hQ]
  refine ⟨none, fun u ↦ ?_⟩
  have hreach_none : ∀ (n : ℕ) (t : T) (z : S),
      z ∈ (⋃ k, D.classes k) → 0 < (P ^ n) t.1 z → 0 < (Q ^ n) (some t) none := by
    intro n
    induction n with
    | zero =>
      intro t z hz hpos
      have htz : t.1 = z := by
        by_contra hne
        simp [hne] at hpos
      exact absurd (htz ▸ hz) t.2
    | succ n ih =>
      intro t z hz hpos
      rw [pow_succ', Matrix.mul_apply] at hpos
      obtain ⟨w, _, hw⟩ := (Finset.sum_pos_iff_of_nonneg fun y _ ↦
        mul_nonneg (hP.nonneg t.1 y) (Matrix.pow_apply_nonneg hP.nonneg n y z)).mp hpos
      have htw : 0 < P t.1 w := by
        by_contra! hle
        have h0 : P t.1 w = 0 := le_antisymm hle (hP.nonneg t.1 w)
        simp [h0] at hw
      have hwz : 0 < (P ^ n) w z := by
        by_contra! hle
        have h0 : (P ^ n) w z = 0 := le_antisymm hle (Matrix.pow_apply_nonneg hP.nonneg n w z)
        simp [h0] at hw
      rw [pow_succ', Matrix.mul_apply]
      refine Finset.sum_pos' (fun v _ ↦
        mul_nonneg (hQ.nonneg (some t) v) (Matrix.pow_apply_nonneg hQ.nonneg n v none)) ?_
      by_cases hwC : w ∈ ⋃ k, D.classes k
      · refine ⟨none, mem_univ none, ?_⟩
        have hQn : 0 < absorbedTransientMatrix P D (some t) none := by
          rw [absorbedTransientMatrix_some_none]
          exact Finset.sum_pos' (fun y _ ↦ hP.nonneg t.1 y)
            ⟨w, mem_filter.mpr ⟨mem_univ w, hwC⟩, htw⟩
        rw [(pow_absorbedTransientMatrix_none P D n).1, mul_one]
        exact hQn
      · have hwT : w ∈ D.transientSet := hwC
        let w' : T := ⟨w, hwT⟩
        refine ⟨some w', mem_univ (some w'), mul_pos ?_ (ih w' z hz hwz)⟩
        simpa [Q] using htw
  cases u with
  | none =>
    exact ⟨0, by simp⟩
  | some t =>
    obtain ⟨k, z, hzk, n, hn⟩ := D.reaches_union t.1
    exact ⟨n, hreach_none n t z (Set.mem_iUnion.mpr ⟨k, hzk⟩) hn⟩

private noncomputable def absorptionSystemMatrix (P : Matrix S S ℝ)
    (D : ClosedClassDecomposition P) :
    Matrix (Option {x : S // x ∈ D.transientSet})
      (Option {x : S // x ∈ D.transientSet}) ℝ := by
  classical
  exact 1 - absorbedTransientMatrix P D + Matrix.of fun _ v ↦ if v = none then 1 else 0

private lemma isUnit_absorptionSystemMatrix {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (D : ClosedClassDecomposition P) :
    let _ := Classical.decPred (· ∈ D.transientSet)
    IsUnit (absorptionSystemMatrix P D) := by
  dsimp only
  classical
  let T := {x : S // x ∈ D.transientSet}
  have hUni := isUnichain_absorbedTransientMatrix hP D
  have hsum : ∑ v : Option T, (if v = none then (1 : ℝ) else 0) ≠ 0 := by
    rw [Fintype.sum_option]
    simp
  exact hUni.isUnit_one_sub_add_constRow hsum

private noncomputable def absorptionSystemVec (P : Matrix S S ℝ)
    (D : ClosedClassDecomposition P) (k : Fin D.m) :
    Option {x : S // x ∈ D.transientSet} → ℝ := by
  classical
  exact (absorptionSystemMatrix P D)⁻¹ *ᵥ fun v ↦ match v with
    | none => 0
    | some t => ∑ y ∈ univ.filter (· ∈ D.classes k), P t.1 y

private lemma absorptionSystemMatrix_mulVec_absorptionSystemVec {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (D : ClosedClassDecomposition P) (k : Fin D.m) :
    let _ := Classical.decPred (· ∈ D.transientSet)
    absorptionSystemMatrix P D *ᵥ absorptionSystemVec P D k = fun v ↦ match v with
      | none => 0
      | some t =>
        let _ := Classical.decPred (· ∈ D.classes k)
        ∑ y ∈ univ.filter (· ∈ D.classes k), P t.1 y := by
  dsimp only
  classical
  unfold absorptionSystemVec
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_absorptionSystemMatrix hP D)),
    Matrix.one_mulVec]

private lemma absorptionSystemVec_none {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (D : ClosedClassDecomposition P) (k : Fin D.m) :
    absorptionSystemVec P D k none = 0 := by
  classical
  have h := congrFun (absorptionSystemMatrix_mulVec_absorptionSystemVec hP D k) none
  rw [Matrix.mulVec, dotProduct, Fintype.sum_option] at h
  have h0 : absorptionSystemMatrix P D none none = 1 := by
    simp [absorptionSystemMatrix]
  have h1 : ∀ t' : {x : S // x ∈ D.transientSet},
      absorptionSystemMatrix P D none (some t') = 0 := fun t' ↦ by
    simp [absorptionSystemMatrix]
  simpa [h0, h1] using h

private lemma absorptionSystemVec_some {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (D : ClosedClassDecomposition P) (k : Fin D.m)
    (t : {x : S // x ∈ D.transientSet}) :
    let _ := Classical.decPred (· ∈ D.transientSet)
    absorptionSystemVec P D k (some t) =
      (let _ := Classical.decPred (· ∈ D.classes k)
       ∑ y ∈ univ.filter (· ∈ D.classes k), P t.1 y) +
        ∑ t' : {x : S // x ∈ D.transientSet},
          P t.1 t'.1 * absorptionSystemVec P D k (some t') := by
  dsimp only
  classical
  have h := congrFun (absorptionSystemMatrix_mulVec_absorptionSystemVec hP D k) (some t)
  rw [Matrix.mulVec, dotProduct, Fintype.sum_option] at h
  rw [absorptionSystemVec_none hP D k, mul_zero, zero_add] at h
  have hentry (t' : {x : S // x ∈ D.transientSet}) :
      absorptionSystemMatrix P D (some t) (some t') =
        (if t = t' then 1 else 0) - P t.1 t'.1 := by
    simp [absorptionSystemMatrix, Matrix.one_apply]
  simp_rw [hentry, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, mem_univ, ite_true] at h
  linarith

private lemma absorptionSystemVec_some_nonneg {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (D : ClosedClassDecomposition P) (k : Fin D.m)
    (t : {x : S // x ∈ D.transientSet}) :
    0 ≤ absorptionSystemVec P D k (some t) := by
  classical
  let T := {x : S // x ∈ D.transientSet}
  let f : T → ℝ := fun u ↦ absorptionSystemVec P D k (some u)
  change 0 ≤ f t
  by_contra! hneg
  have hT_nonempty : (univ : Finset T).Nonempty := ⟨t, mem_univ t⟩
  obtain ⟨t₀, _, ht₀_min⟩ := Finset.exists_min_image univ f hT_nonempty
  set m : ℝ := f t₀
  have hm_neg : m < 0 := (ht₀_min t (mem_univ t)).trans_lt hneg
  have hstep_min : ∀ u : T, f u ≤ m →
      (∀ y : S, 0 < P u.1 y → ∃ hy : y ∈ D.transientSet, f ⟨y, hy⟩ ≤ m) := by
    intro u hu
    let r : ℝ := ∑ y ∈ univ.filter (· ∈ D.classes k), P u.1 y
    let q : ℝ := ∑ y ∈ univ.filter (· ∈ ⋃ j, D.classes j), P u.1 y
    have hr_nn : 0 ≤ r := Finset.sum_nonneg fun y _ ↦ hP.nonneg u.1 y
    have hq_nn : 0 ≤ q := Finset.sum_nonneg fun y _ ↦ hP.nonneg u.1 y
    have hqm_nn : 0 ≤ q * (-m) := mul_nonneg hq_nn (neg_pos.mpr hm_neg).le
    have hsum_T : ∑ u' : T, P u.1 u'.1 = 1 - q := by
      have hsub : ∑ u' : T, P u.1 u'.1 =
          ∑ y ∈ univ.filter (· ∈ D.transientSet), P u.1 y :=
        sum_subtype_eq_sum_filter (fun y ↦ y ∈ D.transientSet) (fun y ↦ P u.1 y)
      have hfilter : univ.filter (· ∈ D.transientSet) =
          univ.filter (fun y ↦ y ∉ ⋃ j, D.classes j) := by
        ext y
        simp [ClosedClassDecomposition.transientSet]
      have hrow := hP.row_sum u.1
      rw [← Finset.sum_filter_add_sum_filter_not univ (· ∈ ⋃ j, D.classes j) (fun y ↦ P u.1 y)]
        at hrow
      change q + ∑ y ∈ univ.filter (fun y ↦ y ∉ ⋃ j, D.classes j), P u.1 y = 1 at hrow
      rw [hsub, hfilter]
      linarith
    have hid : r + q * (-m) + ∑ u' : T, P u.1 u'.1 * (f u' - m) = f u - m := by
      have h1 : ∑ u' : T, P u.1 u'.1 * (f u' - m) =
          (∑ u' : T, P u.1 u'.1 * f u') - (∑ u' : T, P u.1 u'.1) * m := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      have hfu := absorptionSystemVec_some hP D k u
      change f u = r + ∑ u' : T, P u.1 u'.1 * f u' at hfu
      rw [h1, hsum_T]
      linarith
    have hterm_nn : ∀ u' ∈ (univ : Finset T), 0 ≤ P u.1 u'.1 * (f u' - m) := fun u' _ ↦
      mul_nonneg (hP.nonneg u.1 u'.1) (sub_nonneg.mpr (ht₀_min u' (mem_univ u')))
    have hsum_nn : 0 ≤ ∑ u' : T, P u.1 u'.1 * (f u' - m) := Finset.sum_nonneg hterm_nn
    have hq_zero : q = 0 := by
      have hqm0 : q * (-m) = 0 := by linarith
      exact (mul_eq_zero.mp hqm0).resolve_right (neg_pos.mpr hm_neg).ne'
    have hprod_zero : ∀ u' : T, P u.1 u'.1 * (f u' - m) = 0 := fun u' ↦ by
      have hle : ∑ v : T, P u.1 v.1 * (f v - m) ≤ 0 := by linarith
      exact (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp
        (le_antisymm hle hsum_nn) u' (mem_univ u')
    intro y hy_pos
    have hyT : y ∈ D.transientSet := by
      by_contra hy_not
      have hyU : y ∈ ⋃ j, D.classes j := by
        simpa [ClosedClassDecomposition.transientSet] using hy_not
      have hy_zero := (Finset.sum_eq_zero_iff_of_nonneg
        fun w _ ↦ hP.nonneg u.1 w).mp hq_zero y (mem_filter.mpr ⟨mem_univ y, hyU⟩)
      linarith
    refine ⟨hyT, ?_⟩
    have hmul0 := hprod_zero ⟨y, hyT⟩
    have hsub0 : f ⟨y, hyT⟩ - m = 0 := (mul_eq_zero.mp hmul0).resolve_left hy_pos.ne'
    linarith
  have hpow_min : ∀ (n : ℕ) (u : T), f u ≤ m →
      ∀ y : S, 0 < (P ^ n) u.1 y → ∃ hy : y ∈ D.transientSet, f ⟨y, hy⟩ ≤ m := by
    intro n
    induction n with
    | zero =>
      intro u hu y hy
      have huy : u.1 = y := by
        by_contra hne
        simp [hne] at hy
      subst huy
      exact ⟨u.2, hu⟩
    | succ n ih =>
      intro u hu y hy
      rw [pow_succ', Matrix.mul_apply] at hy
      obtain ⟨w, _, hw⟩ := (Finset.sum_pos_iff_of_nonneg fun z _ ↦
        mul_nonneg (hP.nonneg u.1 z) (Matrix.pow_apply_nonneg hP.nonneg n z y)).mp hy
      have huw : 0 < P u.1 w := by
        by_contra! hle
        have h0 : P u.1 w = 0 := le_antisymm hle (hP.nonneg u.1 w)
        simp [h0] at hw
      have hwy : 0 < (P ^ n) w y := by
        by_contra! hle
        have h0 : (P ^ n) w y = 0 := le_antisymm hle (Matrix.pow_apply_nonneg hP.nonneg n w y)
        simp [h0] at hw
      obtain ⟨hwT, hfw⟩ := hstep_min u hu w huw
      exact ih ⟨w, hwT⟩ hfw y hwy
  obtain ⟨j, z, hzj, n, hn⟩ := D.reaches_union t₀.1
  obtain ⟨hzT, _⟩ := hpow_min n t₀ le_rfl z hn
  exact hzT (Set.mem_iUnion.mpr ⟨j, hzj⟩)

private lemma sum_classes_filter_eq_iUnion {P : Matrix S S ℝ} (D : ClosedClassDecomposition P)
    (f : S → ℝ) :
    let _ := Classical.decPred (· ∈ ⋃ k, D.classes k)
    (∑ k : Fin D.m, let _ := Classical.decPred (· ∈ D.classes k)
      ∑ y ∈ univ.filter (· ∈ D.classes k), f y) =
      ∑ y ∈ univ.filter (· ∈ ⋃ k, D.classes k), f y := by
  dsimp only
  classical
  have hdisj : Set.PairwiseDisjoint (univ : Finset (Fin D.m))
      (fun k ↦ univ.filter (· ∈ D.classes k)) := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro y hyi hyj
    exact hij (D.mem_unique (mem_filter.mp hyi).2 (mem_filter.mp hyj).2)
  have hunion : (univ : Finset (Fin D.m)).biUnion (fun k ↦ univ.filter (· ∈ D.classes k)) =
      univ.filter (· ∈ ⋃ k, D.classes k) := by
    ext y
    simp [Set.mem_iUnion]
  rw [← hunion]
  exact (Finset.sum_biUnion hdisj).symm

private lemma sum_absorptionSystemVec_some_eq_one {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (D : ClosedClassDecomposition P)
    (t : {x : S // x ∈ D.transientSet}) :
    ∑ k : Fin D.m, absorptionSystemVec P D k (some t) = 1 := by
  classical
  let T := {x : S // x ∈ D.transientSet}
  let eT : Option T → ℝ := fun v ↦ match v with
    | none => 0
    | some _ => 1
  have heq_mul : absorptionSystemMatrix P D *ᵥ eT =
      absorptionSystemMatrix P D *ᵥ (fun v ↦ ∑ k : Fin D.m, absorptionSystemVec P D k v) := by
    ext v
    have hsum_vec : (absorptionSystemMatrix P D *ᵥ
        (fun w ↦ ∑ k : Fin D.m, absorptionSystemVec P D k w)) v =
        ∑ k : Fin D.m, (absorptionSystemMatrix P D *ᵥ absorptionSystemVec P D k) v := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hsum_vec]
    simp_rw [absorptionSystemMatrix_mulVec_absorptionSystemVec hP D]
    cases v with
    | none =>
      rw [Matrix.mulVec, dotProduct, Fintype.sum_option]
      have h0 : absorptionSystemMatrix P D none none = 1 := by
        simp [absorptionSystemMatrix]
      have h1 : ∀ t' : T, absorptionSystemMatrix P D none (some t') = 0 := fun t' ↦ by
        simp [absorptionSystemMatrix]
      dsimp only [eT]
      simp only [h0, h1, mul_zero, mul_one, zero_add, Finset.sum_const_zero]
    | some u =>
      rw [Matrix.mulVec, dotProduct, Fintype.sum_option]
      simp only [eT, mul_zero, zero_add, mul_one]
      have hentry (t' : T) : absorptionSystemMatrix P D (some u) (some t') =
          (if u = t' then 1 else 0) - P u.1 t'.1 := by
        simp [absorptionSystemMatrix, Matrix.one_apply]
      simp_rw [hentry, Finset.sum_sub_distrib, Finset.sum_ite_eq, mem_univ, ite_true]
      have hsub : ∑ t' : T, P u.1 t'.1 =
          ∑ y ∈ univ.filter (· ∈ D.transientSet), P u.1 y :=
        sum_subtype_eq_sum_filter (fun y ↦ y ∈ D.transientSet) (fun y ↦ P u.1 y)
      have hfilter : univ.filter (· ∈ D.transientSet) =
          univ.filter (fun y ↦ y ∉ ⋃ k, D.classes k) := by
        ext y
        simp [ClosedClassDecomposition.transientSet]
      rw [hsub, hfilter, sum_classes_filter_eq_iUnion D (fun y ↦ P u.1 y)]
      have hrow := hP.row_sum u.1
      rw [← Finset.sum_filter_add_sum_filter_not univ (· ∈ ⋃ k, D.classes k) (fun y ↦ P u.1 y)]
        at hrow
      linarith
  have hinj := Matrix.mulVec_injective_iff_isUnit.mpr (isUnit_absorptionSystemMatrix hP D) heq_mul
  exact (congrFun hinj (some t)).symm

/-- Absorption probability `absorptionProb P D x k`: starting from state `x : S`, the probability
that the chain is absorbed into the `k`-th closed communicating class `D.classes k`. -/
noncomputable def absorptionProb (P : Matrix S S ℝ) (D : ClosedClassDecomposition P) :
    S → Fin D.m → ℝ := by
  classical
  let T := {x : S // x ∈ D.transientSet}
  let A : Matrix (Option T) (Option T) ℝ :=
    1 - absorbedTransientMatrix P D + Matrix.of fun _ v ↦ if v = none then 1 else 0
  exact fun x k ↦
    if hx : x ∈ D.transientSet then
      (A⁻¹ *ᵥ fun v : Option T ↦ match v with
        | none => 0
        | some t => ∑ y ∈ univ.filter (· ∈ D.classes k), P t.1 y) (some ⟨x, hx⟩)
    else
      if x ∈ D.classes k then 1 else 0

private lemma absorptionProb_of_transient {P : Matrix S S ℝ} (D : ClosedClassDecomposition P)
    {t : S} (ht : t ∈ D.transientSet) (k : Fin D.m) :
    absorptionProb P D t k = absorptionSystemVec P D k (some ⟨t, ht⟩) := by
  classical
  unfold absorptionProb absorptionSystemVec absorptionSystemMatrix
  split_ifs
  convert rfl
  rename_i v
  cases v <;> rfl

private lemma absorptionProb_of_not_transient {P : Matrix S S ℝ} (D : ClosedClassDecomposition P)
    {x : S} (hx : x ∉ D.transientSet) (k : Fin D.m) :
    absorptionProb P D x k =
      let _ := Classical.decPred (· ∈ D.classes k)
      if x ∈ D.classes k then 1 else 0 := by
  dsimp only
  classical
  unfold absorptionProb
  exact dite_eq_right_iff.mpr fun h ↦ absurd h hx

/-- Absorption probabilities are nonnegative. -/
theorem absorptionProb_nonneg {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    (D : ClosedClassDecomposition P) (x : S) (k : Fin D.m) :
    0 ≤ absorptionProb P D x k := by
  classical
  by_cases hx : x ∈ D.transientSet
  · rw [absorptionProb_of_transient D hx k]
    exact absorptionSystemVec_some_nonneg hP D k ⟨x, hx⟩
  · rw [absorptionProb_of_not_transient D hx k]
    split_ifs
    · exact zero_le_one
    · exact le_rfl

/-- Absorption probabilities out of any state sum to `1` across all closed classes. -/
theorem sum_absorptionProb_eq_one {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    (D : ClosedClassDecomposition P) (x : S) :
    ∑ k : Fin D.m, absorptionProb P D x k = 1 := by
  classical
  by_cases hx : x ∈ D.transientSet
  · simp_rw [absorptionProb_of_transient D hx]
    exact sum_absorptionSystemVec_some_eq_one hP D ⟨x, hx⟩
  · simp_rw [absorptionProb_of_not_transient D hx]
    have hxU : x ∈ ⋃ j, D.classes j := by
      simpa [ClosedClassDecomposition.transientSet] using hx
    obtain ⟨j₀, hj₀⟩ := Set.mem_iUnion.mp hxU
    have hterm (k : Fin D.m) :
        (if x ∈ D.classes k then (1 : ℝ) else 0) = if k = j₀ then 1 else 0 := by
      by_cases hk : k = j₀
      · subst hk
        simp [hj₀]
      · have hnot : x ∉ D.classes k := fun hxk ↦ hk (D.mem_unique hxk hj₀)
        simp [hk, hnot]
    simp_rw [hterm, Finset.sum_ite_eq', mem_univ, ite_true]

/-- Absorption probabilities are bounded above by `1`. -/
theorem absorptionProb_le_one {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    (D : ClosedClassDecomposition P) (x : S) (k : Fin D.m) :
    absorptionProb P D x k ≤ 1 := by
  rw [← sum_absorptionProb_eq_one hP D x]
  exact Finset.single_le_sum (fun j _ ↦ absorptionProb_nonneg hP D x j) (mem_univ k)

/-- Starting in `D.classes k`, absorption into `D.classes k` occurs with probability `1`. -/
theorem absorptionProb_of_mem {P : Matrix S S ℝ} (D : ClosedClassDecomposition P)
    {x : S} {k : Fin D.m} (hx : x ∈ D.classes k) :
    absorptionProb P D x k = 1 := by
  classical
  have hxT : x ∉ D.transientSet := fun h ↦ (D.mem_transientSet_iff x).mp h k hx
  rw [absorptionProb_of_not_transient D hxT k]
  simp [hx]

/-- Starting in `D.classes j` with `j ≠ k`, absorption into `D.classes k` has probability `0`. -/
theorem absorptionProb_of_mem_ne {P : Matrix S S ℝ} (D : ClosedClassDecomposition P)
    {x : S} {j k : Fin D.m} (hjk : j ≠ k) (hx : x ∈ D.classes j) :
    absorptionProb P D x k = 0 := by
  classical
  have hxT : x ∉ D.transientSet := fun h ↦ (D.mem_transientSet_iff x).mp h j hx
  have hxk : x ∉ D.classes k := fun h ↦ hjk (D.mem_unique hx h)
  rw [absorptionProb_of_not_transient D hxT k]
  simp [hxk]

/-- One-step Markov recurrence for absorption probabilities from a transient state. -/
theorem absorptionProb_transient_eq {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    (D : ClosedClassDecomposition P) {t : S} (ht : t ∈ D.transientSet) (k : Fin D.m) :
    let _ := Classical.decPred (· ∈ D.classes k)
    let _ := Classical.decPred (· ∈ D.transientSet)
    absorptionProb P D t k =
      (∑ y ∈ univ.filter (· ∈ D.classes k), P t y) +
        ∑ t' ∈ univ.filter (· ∈ D.transientSet), P t t' * absorptionProb P D t' k := by
  dsimp only
  classical
  rw [absorptionProb_of_transient D ht k, absorptionSystemVec_some hP D k ⟨t, ht⟩]
  congr 1
  rw [← sum_subtype_eq_sum_filter (fun y ↦ y ∈ D.transientSet)
    (fun y ↦ P t y * absorptionProb P D y k)]
  refine Finset.sum_congr rfl fun t' _ ↦ ?_
  rw [absorptionProb_of_transient D t'.2 k]

/-- For every closed class `k`, the absorption probability vector `x ↦ absorptionProb P D x k`
is `P`-harmonic on `S`. -/
theorem absorptionProb_harmonic {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    (D : ClosedClassDecomposition P) (k : Fin D.m) :
    ∀ x : S, (P *ᵥ fun y ↦ absorptionProb P D y k) x = absorptionProb P D x k := by
  classical
  intro x
  rw [Matrix.mulVec, dotProduct]
  by_cases hx : x ∈ D.transientSet
  · rw [absorptionProb_transient_eq hP D hx k]
    have hsplit : ∑ y : S, P x y * absorptionProb P D y k =
        (∑ y ∈ univ.filter (fun y ↦ y ∉ D.transientSet), P x y * absorptionProb P D y k) +
          ∑ y ∈ univ.filter (· ∈ D.transientSet), P x y * absorptionProb P D y k := by
      rw [add_comm]
      exact (Finset.sum_filter_add_sum_filter_not univ (· ∈ D.transientSet)
        (fun y ↦ P x y * absorptionProb P D y k)).symm
    rw [hsplit]
    congr 1
    have hterm (y : S) :
        (if y ∉ D.transientSet then P x y * absorptionProb P D y k else 0) =
          if y ∈ D.classes k then P x y else 0 := by
      by_cases hyT : y ∈ D.transientSet
      · have hyk : y ∉ D.classes k := (D.mem_transientSet_iff y).mp hyT k
        simp [hyT, hyk]
      · simp only [hyT, not_false_eq_true, ite_true]
        by_cases hyk : y ∈ D.classes k
        · simp [hyk, absorptionProb_of_mem D hyk]
        · have hyU : y ∈ ⋃ j, D.classes j := by
            simpa [ClosedClassDecomposition.transientSet] using hyT
          obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hyU
          have hjk : j ≠ k := fun h ↦ hyk (h ▸ hj)
          simp [hyk, absorptionProb_of_mem_ne D hjk hj]
    simp_rw [Finset.sum_filter, hterm]
  · have hxU : x ∈ ⋃ j, D.classes j := by
      simpa [ClosedClassDecomposition.transientSet] using hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hxU
    have hcompl : ∑ y ∈ univ.filter (fun y ↦ y ∉ D.classes j),
        P x y * absorptionProb P D y k = 0 :=
      Finset.sum_eq_zero fun y hy ↦ by
        rw [(D.isClosedClass j).2 x hj y (Finset.mem_filter.mp hy).2, zero_mul]
    rw [← Finset.sum_filter_add_sum_filter_not univ (· ∈ D.classes j)
      (fun y ↦ P x y * absorptionProb P D y k), hcompl, add_zero]
    by_cases hjk : j = k
    · subst hjk
      rw [absorptionProb_of_mem D hj]
      have hterm : ∑ y ∈ univ.filter (· ∈ D.classes j), P x y * absorptionProb P D y j =
          ∑ y ∈ univ.filter (· ∈ D.classes j), P x y :=
        Finset.sum_congr rfl fun y hy ↦ by
          rw [absorptionProb_of_mem D (Finset.mem_filter.mp hy).2, mul_one]
      have hcomplP : ∑ y ∈ univ.filter (fun y ↦ y ∉ D.classes j), P x y = 0 :=
        Finset.sum_eq_zero fun y hy ↦ (D.isClosedClass j).2 x hj y (Finset.mem_filter.mp hy).2
      rw [hterm, ← add_zero (∑ y ∈ univ.filter (· ∈ D.classes j), P x y), ← hcomplP,
        Finset.sum_filter_add_sum_filter_not univ (· ∈ D.classes j) (fun y ↦ P x y),
        hP.row_sum x]
    · rw [absorptionProb_of_mem_ne D hjk hj]
      exact Finset.sum_eq_zero fun y hy ↦ by
        rw [absorptionProb_of_mem_ne D hjk (Finset.mem_filter.mp hy).2, mul_zero]

/-- Every nonnegative stationary measure of `P` assigns zero mass to every transient state. -/
theorem eq_zero_of_mem_transientSet_of_isStationaryMeasure {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (D : ClosedClassDecomposition P)
    {π : S → ℝ} (hstat : IsStationaryMeasure P π) (hπ : ∀ x, 0 ≤ π x) :
    ∀ t ∈ D.transientSet, π t = 0 := by
  classical
  intro t ht
  obtain ⟨k, y, hyk, n, hn⟩ := D.reaches_union t
  let C_all : Set S := ⋃ j, D.classes j
  have hyC : y ∈ C_all := Set.mem_iUnion.mpr ⟨k, hyk⟩
  have hpow_closed : ∀ x ∈ C_all, ∀ z ∉ C_all, (P ^ n) x z = 0 := by
    intro x hx z hz
    obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hx
    have hzj : z ∉ D.classes j := fun h ↦ hz (Set.mem_iUnion.mpr ⟨j, h⟩)
    exact (D.isClosedClass j).pow_eq_zero_of_mem_of_notMem hxj hzj n
  have hpow_row : ∀ x ∈ C_all, ∑ w ∈ univ.filter (· ∈ C_all), (P ^ n) x w = 1 := by
    intro x hx
    have hcompl : ∑ w ∈ univ.filter (fun w ↦ w ∉ C_all), (P ^ n) x w = 0 :=
      Finset.sum_eq_zero fun w hw ↦ hpow_closed x hx w (Finset.mem_filter.mp hw).2
    rw [← add_zero (∑ w ∈ univ.filter (· ∈ C_all), (P ^ n) x w), ← hcompl,
      Finset.sum_filter_add_sum_filter_not univ (· ∈ C_all) (fun w ↦ (P ^ n) x w),
      (hP.pow n).row_sum x]
  have hstat_n : π ᵥ* (P ^ n) = π := (isStationaryMeasure_iff (P ^ n) π).mp (hstat.pow n)
  have hsum_eq : ∑ w ∈ univ.filter (· ∈ C_all), π w =
      ∑ x : S, π x * ∑ w ∈ univ.filter (· ∈ C_all), (P ^ n) x w := by
    calc ∑ w ∈ univ.filter (· ∈ C_all), π w
        = ∑ w ∈ univ.filter (· ∈ C_all), (π ᵥ* (P ^ n)) w := by
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            rw [hstat_n]
      _ = ∑ w ∈ univ.filter (· ∈ C_all), ∑ x : S, π x * (P ^ n) x w := by
            simp [Matrix.vecMul, dotProduct]
      _ = ∑ x : S, ∑ w ∈ univ.filter (· ∈ C_all), π x * (P ^ n) x w := Finset.sum_comm
      _ = ∑ x : S, π x * ∑ w ∈ univ.filter (· ∈ C_all), (P ^ n) x w := by
            refine Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum ..).symm
  rw [← Finset.sum_filter_add_sum_filter_not univ (· ∈ C_all)
    (fun x ↦ π x * ∑ w ∈ univ.filter (· ∈ C_all), (P ^ n) x w)] at hsum_eq
  have hfirst : ∑ x ∈ univ.filter (· ∈ C_all),
      π x * ∑ w ∈ univ.filter (· ∈ C_all), (P ^ n) x w =
      ∑ x ∈ univ.filter (· ∈ C_all), π x :=
    Finset.sum_congr rfl fun x hx ↦ by rw [hpow_row x (Finset.mem_filter.mp hx).2, mul_one]
  rw [hfirst] at hsum_eq
  have hrem_zero : ∑ x ∈ univ.filter (fun x ↦ x ∉ C_all),
      π x * ∑ w ∈ univ.filter (· ∈ C_all), (P ^ n) x w = 0 := by
    linarith
  have hterm_nn : ∀ x ∈ univ.filter (fun x ↦ x ∉ C_all),
      0 ≤ π x * ∑ w ∈ univ.filter (· ∈ C_all), (P ^ n) x w := fun x _ ↦
    mul_nonneg (hπ x) (Finset.sum_nonneg fun w _ ↦ Matrix.pow_apply_nonneg hP.nonneg n x w)
  have ht_not : t ∉ C_all := ht
  have ht_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hrem_zero t
    (mem_filter.mpr ⟨mem_univ t, ht_not⟩)
  have hsum_pos : 0 < ∑ w ∈ univ.filter (· ∈ C_all), (P ^ n) t w :=
    Finset.sum_pos' (fun w _ ↦ Matrix.pow_apply_nonneg hP.nonneg n t w)
      ⟨y, mem_filter.mpr ⟨mem_univ y, hyC⟩, hn⟩
  exact (mul_eq_zero.mp ht_zero).resolve_right hsum_pos.ne'

/-- **Stationary measure decomposition**: on each closed communicating class `D.classes k`, any
nonnegative stationary measure `π` restricts to a scalar multiple of `classStationary P
(D.classes k)`. -/
theorem stationary_decomposition {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    (D : ClosedClassDecomposition P) {π : S → ℝ}
    (hstat : IsStationaryMeasure P π) (hπ : ∀ x, 0 ≤ π x) :
    ∀ k x, x ∈ D.classes k →
      let _ := Classical.decPred (· ∈ D.classes k)
      π x = (∑ u ∈ univ.filter (· ∈ D.classes k), π u) * classStationary P (D.classes k) x := by
  intro k x hx
  dsimp only
  classical
  let C := D.classes k
  let π_k : S → ℝ := fun u ↦ if u ∈ C then π u else 0
  have hπk_nn : ∀ u, 0 ≤ π_k u := fun u ↦ by
    by_cases hu : u ∈ C
    · simp [π_k, hu, hπ u]
    · simp [π_k, hu]
  have hπk_out : ∀ u ∉ C, π_k u = 0 := fun u hu ↦ by simp [π_k, hu]
  have hπk_stat : IsStationaryMeasure P π_k := by
    rw [isStationaryMeasure_iff]
    ext y
    simp only [Matrix.vecMul, dotProduct]
    by_cases hy : y ∈ C
    · have hterm (u : S) : π_k u * P u y = π u * P u y := by
        by_cases hu : u ∈ C
        · simp [π_k, hu]
        · have hzero : π u * P u y = 0 := by
            by_cases huT : u ∈ D.transientSet
            · rw [eq_zero_of_mem_transientSet_of_isStationaryMeasure hP D hstat hπ u huT, zero_mul]
            · have huU : u ∈ ⋃ j, D.classes j := by
                simpa [ClosedClassDecomposition.transientSet] using huT
              obtain ⟨j, hj⟩ := Set.mem_iUnion.mp huU
              have hyj : y ∉ D.classes j := fun h ↦ by
                rw [← D.mem_unique hy h] at hj
                exact hu hj
              rw [(D.isClosedClass j).2 u hj y hyj, mul_zero]
          simp [π_k, hu, hzero]
      simp_rw [hterm]
      have hst := congrFun ((isStationaryMeasure_iff P π).mp hstat) y
      simp only [Matrix.vecMul, dotProduct] at hst
      rw [hst]
      simp [π_k, hy]
    · have hterm (u : S) : π_k u * P u y = 0 := by
        by_cases hu : u ∈ C
        · rw [(D.isClosedClass k).2 u hu y hy, mul_zero]
        · simp [π_k, hu]
      simp [π_k, hy, hterm]
  have heq := eq_classStationary_of_isStationaryMeasure hP (D.isClosedClass k)
    hπk_nn hπk_out hπk_stat x
  have hsum : ∑ u ∈ univ.filter (· ∈ C), π_k u = ∑ u ∈ univ.filter (· ∈ C), π u :=
    Finset.sum_congr rfl fun u hu ↦ by simp [π_k, (mem_filter.mp hu).2]
  have hpx : π_k x = π x := by
    dsimp only [π_k, C]
    exact ite_eq_left_iff.mpr fun h ↦ absurd hx h
  rw [← hpx, heq, hsum]

end AbsorptionAndDecomposition

attribute [nolint defsWithUnderscore] Communicates commClass IsClosedClass classRestriction
  classStationary ClosedClassDecomposition.m ClosedClassDecomposition.classes
  ClosedClassDecomposition.transientSet absorbedTransientMatrix absorptionProb

end Papers.arxiv_2503_05137
