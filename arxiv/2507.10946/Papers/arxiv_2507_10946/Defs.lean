module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alina Ene, Huy Le Nguyen, Ta Duy Nguyen,
   Adrian Vladu, "Solving Linear Programs with Differential Privacy", arXiv:2507.10946,
   https://arxiv.org/abs/2507.10946. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-!
# Core Definitions for Differentially Private Linear Programming

This module defines the fundamental mathematical objects used in the formalization of
Alina Ene, Huy Le Nguyen, Ta Duy Nguyen, and Adrian Vladu,
*Solving Linear Programs with Differential Privacy* (`arXiv:2507.10946`):

* Row normalization `normalizeVec`, homogeneous and general linear programs (`HomogeneousLP`,
  `GeneralLP`, `IntLP`), and the add/remove-one-constraint neighboring relation `ListNeighbor`.
* Feasible cones `feasibleCone`, unit balls `unitBall`, margin parameter `lpMargin` / `HasMargin`,
  violated constraint counts, and Dunagan–Vempala homogenization (`homogenizeLP`).
* Measure-theoretic `(ε, δ)`-differential privacy `MeasDifferentiallyPrivate` on continuous
  measurable output spaces, together with post-processing, monotonicity, and basic composition.
* Rescaling linear maps `rescaleMap` (`I - (1/2) c̄ c̄ᵀ`) and their inverses `stretchMap`
  (`x ↦ x + ⟪x, c̄⟫ c̄`), plus a counterexample showing that left-multiplication of the
  accumulated transformation matrix `B` (as printed in Algorithm 1, Line 8) does not preserve
  feasibility whereas right-multiplication does.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace ProbabilityTheory

public section

namespace Papers.arxiv_2507_10946

/-! ### Vector Normalization and Linear Programs -/

/-- Normalize a vector `a` in `ℝᵈ` to unit `ℓ₂`-norm, mapping `0` to `0`. -/
noncomputable def normalizeVec {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ‖a‖⁻¹ • a

/-- Normalizing a nonzero vector produces a unit vector. -/
theorem norm_normalizeVec_of_ne_zero {d : ℕ} {a : EuclideanSpace ℝ (Fin d)} (ha : a ≠ 0) :
    ‖normalizeVec a‖ = 1 := by
  rw [normalizeVec, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha)]

/-- The `ℓ₂`-norm of any normalized vector is at most `1`. -/
theorem norm_normalizeVec_le_one {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) :
    ‖normalizeVec a‖ ≤ 1 := by
  by_cases ha : a = 0
  · simp [normalizeVec, ha]
  · exact (norm_normalizeVec_of_ne_zero ha).le

/-- Normalization of `0` is `0`. -/
@[simp]
theorem normalizeVec_zero {d : ℕ} : normalizeVec (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [normalizeVec]

/-- Inner product with `normalizeVec a` scales the inner product with `a` by `‖a‖⁻¹`. -/
theorem inner_normalizeVec {d : ℕ} (a x : EuclideanSpace ℝ (Fin d)) :
    ⟪normalizeVec a, x⟫ = ‖a‖⁻¹ * ⟪a, x⟫ := by
  rw [normalizeVec, real_inner_smul_left]

/-- Nonnegativity of `⟪normalizeVec a, x⟫` is equivalent to nonnegativity of `⟪a, x⟫`. -/
theorem inner_normalizeVec_nonneg_iff {d : ℕ} (a x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ ⟪normalizeVec a, x⟫ ↔ 0 ≤ ⟪a, x⟫ := by
  by_cases ha : a = 0
  · simp [ha, normalizeVec]
  · rw [inner_normalizeVec]
    have hpos : 0 < ‖a‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr ha)
    exact mul_nonneg_iff_of_pos_left hpos

/-- Nonpositivity of `⟪normalizeVec a, x⟫` is equivalent to nonpositivity of `⟪a, x⟫`. -/
theorem inner_normalizeVec_nonpos_iff {d : ℕ} (a x : EuclideanSpace ℝ (Fin d)) :
    ⟪normalizeVec a, x⟫ ≤ 0 ↔ ⟪a, x⟫ ≤ 0 := by
  by_cases ha : a = 0
  · simp [ha, normalizeVec]
  · rw [inner_normalizeVec]
    have hpos : 0 < ‖a‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr ha)
    constructor
    · intro h
      by_contra hlt
      push Not at hlt
      exact not_lt.mpr h (mul_pos hpos hlt)
    · intro h
      exact mul_nonpos_of_nonneg_of_nonpos hpos.le h

/-- A homogeneous linear program `A x ≥ 0` represented by its list of row vectors in `ℝᵈ`. -/
abbrev HomogeneousLP (d : ℕ) := List (EuclideanSpace ℝ (Fin d))

/-- A general linear program `A x ≤ b, x ≥ 0` represented by constraint pairs `(aᵢ, bᵢ)`. -/
abbrev GeneralLP (d : ℕ) := List (EuclideanSpace ℝ (Fin d) × ℝ)

/-- An integer-coefficient linear program `A x ≤ b, x ≥ 0` with entries in `ℤ`. -/
abbrev IntLP (d : ℕ) := List ((Fin d → ℤ) × ℤ)

/-- Two lists of constraints are neighbors if one is obtained from the other by inserting a single
constraint at some position (Section 2, *Differential privacy*). -/
def ListNeighbor {α : Type*} (xs ys : List α) : Prop :=
  (∃ (pre suf : List α) (r : α), xs = pre ++ suf ∧ ys = pre ++ r :: suf) ∨
  (∃ (pre suf : List α) (r : α), ys = pre ++ suf ∧ xs = pre ++ r :: suf)

/-- Characterization of `ListNeighbor`. -/
theorem listNeighbor_iff {α : Type*} {xs ys : List α} :
    ListNeighbor xs ys ↔
      (∃ (pre suf : List α) (r : α), xs = pre ++ suf ∧ ys = pre ++ r :: suf) ∨
      (∃ (pre suf : List α) (r : α), ys = pre ++ suf ∧ xs = pre ++ r :: suf) :=
  Iff.rfl

/-- The neighboring relation `ListNeighbor` is symmetric. -/
theorem listNeighbor_symm {α : Type*} {xs ys : List α} (h : ListNeighbor xs ys) :
    ListNeighbor ys xs :=
  h.symm

/-- Mapping a function over every constraint preserves `ListNeighbor`. -/
theorem ListNeighbor.map {α β : Type*} (f : α → β) {xs ys : List α} (h : ListNeighbor xs ys) :
    ListNeighbor (xs.map f) (ys.map f) := by
  rcases h with ⟨pre, suf, r, rfl, rfl⟩ | ⟨pre, suf, r, rfl, rfl⟩
  · left
    exact ⟨pre.map f, suf.map f, f r, by simp, by simp⟩
  · right
    exact ⟨pre.map f, suf.map f, f r, by simp, by simp⟩

/-- Filtering constraints by a predicate yields either equal lists or neighboring lists. -/
theorem ListNeighbor.filter_eq_or_neighbor {α : Type*} (p : α → Bool) {xs ys : List α}
    (h : ListNeighbor xs ys) :
    xs.filter p = ys.filter p ∨ ListNeighbor (xs.filter p) (ys.filter p) := by
  rcases h with ⟨pre, suf, r, rfl, rfl⟩ | ⟨pre, suf, r, rfl, rfl⟩
  · by_cases hr : p r = true
    · right; left
      exact ⟨pre.filter p, suf.filter p, r, by simp, by simp [hr]⟩
    · left
      simp [List.filter_append, hr]
  · by_cases hr : p r = true
    · right; right
      exact ⟨pre.filter p, suf.filter p, r, by simp, by simp [hr]⟩
    · left
      simp [List.filter_append, hr]

/-- Appending identical public constraints preserves `ListNeighbor`. -/
theorem ListNeighbor.append_right {α : Type*} (pub : List α) {xs ys : List α}
    (h : ListNeighbor xs ys) : ListNeighbor (xs ++ pub) (ys ++ pub) := by
  rcases h with ⟨pre, suf, r, rfl, rfl⟩ | ⟨pre, suf, r, rfl, rfl⟩
  · left
    exact ⟨pre, suf ++ pub, r, by simp [List.append_assoc], by simp [List.append_assoc]⟩
  · right
    exact ⟨pre, suf ++ pub, r, by simp [List.append_assoc], by simp [List.append_assoc]⟩

/-- The closed Euclidean unit ball `ℬ = {x ∈ ℝᵈ | ‖x‖₂ ≤ 1}`. -/
noncomputable def unitBall (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  Metric.closedBall 0 1

/-- Membership in `unitBall d` is equivalent to `‖x‖ ≤ 1`. -/
theorem mem_unitBall_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitBall d ↔ ‖x‖ ≤ 1 := by
  simp [unitBall, Metric.mem_closedBall, dist_zero_right]

/-- The feasible cone `𝒫(A) = {x ∈ ℝᵈ | ∀ a ∈ A, ⟪a, x⟫ ≥ 0}` of a homogeneous LP. -/
def feasibleCone {d : ℕ} (A : HomogeneousLP d) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ a ∈ A, 0 ≤ ⟪a, x⟫}

/-- Membership in `feasibleCone A` is equivalent to `0 ≤ ⟪a, x⟫` for all `a ∈ A`. -/
theorem mem_feasibleCone_iff {d : ℕ} {A : HomogeneousLP d} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ feasibleCone A ↔ ∀ a ∈ A, 0 ≤ ⟪a, x⟫ :=
  Iff.rfl

/-- The feasible cone is closed under nonnegative scalar multiplication. -/
theorem smul_mem_feasibleCone {d : ℕ} {A : HomogeneousLP d} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ feasibleCone A) {r : ℝ} (hr : 0 ≤ r) : r • x ∈ feasibleCone A := by
  intro a ha
  rw [real_inner_smul_right]
  exact mul_nonneg hr (hx a ha)

/-- A homogeneous LP `A` has margin at least `ρ₀` if there exists `x ∈ ℬ` with
`⟪normalizeVec a, x⟫ ≥ ρ₀` for every constraint `a ∈ A`. -/
def HasMargin {d : ℕ} (A : HomogeneousLP d) (ρ₀ : ℝ) : Prop :=
  ∃ x ∈ unitBall d, ∀ a ∈ A, ρ₀ ≤ ⟪normalizeVec a, x⟫

/-- Characterization of `HasMargin A ρ₀`. -/
theorem hasMargin_iff {d : ℕ} {A : HomogeneousLP d} {ρ₀ : ℝ} :
    HasMargin A ρ₀ ↔ ∃ x ∈ unitBall d, ∀ a ∈ A, ρ₀ ≤ ⟪normalizeVec a, x⟫ :=
  Iff.rfl

/-- The exact margin (roundness) parameter `ρ(A) = max_{‖x‖₂ ≤ 1} min_i ⟪āᵢ, x⟫` for a nonempty
homogeneous LP `A` (Section 2, *Linear programs*). -/
noncomputable def lpMargin {d : ℕ} (A : HomogeneousLP d) : ℝ :=
  sSup ((fun x : EuclideanSpace ℝ (Fin d) ↦
    ⨅ i : Fin A.length, ⟪normalizeVec (A.get i), x⟫) '' unitBall d)

/-- For a nonempty homogeneous LP `A`, `HasMargin A ρ₀` holds if and only if `ρ₀ ≤ lpMargin A`. -/
theorem hasMargin_iff_le_lpMargin {d : ℕ} {A : HomogeneousLP d} (hA : A ≠ []) (ρ₀ : ℝ) :
    HasMargin A ρ₀ ↔ ρ₀ ≤ lpMargin A := by
  have : Nonempty (Fin A.length) := ⟨⟨0, List.length_pos_of_ne_nil hA⟩⟩
  let f : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ ⨅ i : Fin A.length, ⟪normalizeVec (A.get i), x⟫
  have hf_cont : Continuous f := by
    have hfin : f = fun x ↦ (Finset.univ.inf' Finset.univ_nonempty
        fun i : Fin A.length ↦ ⟪normalizeVec (A.get i), x⟫) := by
      ext x
      exact (Finset.inf'_univ_eq_ciInf _).symm
    rw [hfin]
    exact Continuous.finset_inf'_apply Finset.univ_nonempty fun i _ ↦
      continuous_const.inner continuous_id
  have hcomp : IsCompact (unitBall d) := isCompact_closedBall 0 1
  have hne : (unitBall d).Nonempty := ⟨0, by simp [mem_unitBall_iff]⟩
  obtain ⟨xMax, hxMax_mem, hxMax_ge⟩ := hcomp.exists_isMaxOn hne hf_cont.continuousOn
  have hsup : lpMargin A = f xMax := by
    apply le_antisymm
    · refine csSup_le (hne.image f) ?_
      rintro y ⟨x, hx, rfl⟩
      exact hxMax_ge hx
    · exact le_csSup (hcomp.image hf_cont).bddAbove ⟨xMax, hxMax_mem, rfl⟩
  rw [hsup]
  constructor
  · rintro ⟨x, hx, hρ⟩
    have hfx : ρ₀ ≤ f x := by
      refine le_ciInf fun i ↦ hρ (A.get i) (List.get_mem A i)
    exact hfx.trans (hxMax_ge hx)
  · intro hρ
    refine ⟨xMax, hxMax_mem, fun a ha ↦ ?_⟩
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ha
    exact hρ.trans (ciInf_le (Set.finite_range _).bddBelow i)

/-- If `HasMargin A ρ₀` with `0 < ρ₀`, then every row of `A` is nonzero. -/
theorem HasMargin.ne_zero_of_mem {d : ℕ} {A : HomogeneousLP d} {ρ₀ : ℝ}
    (hM : HasMargin A ρ₀) (hρ : 0 < ρ₀) {a : EuclideanSpace ℝ (Fin d)} (ha : a ∈ A) :
    a ≠ 0 := by
  obtain ⟨x, _, hx⟩ := hM
  intro h0
  have := hx a ha
  rw [h0, normalizeVec_zero, inner_zero_left] at this
  linarith

/-- If `A ≠ []` has margin `ρ₀`, then `ρ₀ ≤ 1`. -/
theorem HasMargin.le_one {d : ℕ} {A : HomogeneousLP d} {ρ₀ : ℝ}
    (hM : HasMargin A ρ₀) (hA : A ≠ []) : ρ₀ ≤ 1 := by
  obtain ⟨x, hx, h⟩ := hM
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil A hA
  calc ρ₀ ≤ ⟪normalizeVec a, x⟫ := h a ha
    _ ≤ ‖normalizeVec a‖ * ‖x‖ := real_inner_le_norm _ _
    _ ≤ 1 * 1 := mul_le_mul (norm_normalizeVec_le_one a) (mem_unitBall_iff.mp hx)
        (norm_nonneg x) zero_le_one
    _ = 1 := one_mul 1

/-- Number of constraints in `A` strictly violated by `x` (`⟪a, x⟫ < 0`). -/
noncomputable def violatedCount {d : ℕ} (A : HomogeneousLP d)
    (x : EuclideanSpace ℝ (Fin d)) : ℕ := by
  classical
  exact (A.filter (fun a ↦ decide (⟪a, x⟫ < 0))).length

/-- `violatedCount A x` counts constraints with `⟪a, x⟫ < 0`. -/
theorem violatedCount_eq_countP {d : ℕ} (A : HomogeneousLP d)
    (x : EuclideanSpace ℝ (Fin d)) :
    violatedCount A x = A.countP (fun a ↦ @decide (⟪a, x⟫ < 0) (Classical.propDecidable _)) := by
  classical
  simp [violatedCount, List.countP_eq_length_filter]

/-- `violatedCount` is additive under list concatenation. -/
theorem violatedCount_append {d : ℕ} (A B : HomogeneousLP d)
    (x : EuclideanSpace ℝ (Fin d)) :
    violatedCount (A ++ B) x = violatedCount A x + violatedCount B x := by
  classical
  simp [violatedCount, List.filter_append]

/-- `violatedCount` of a single-row list is `1` if violated and `0` otherwise. -/
theorem violatedCount_singleton {d : ℕ} (a x : EuclideanSpace ℝ (Fin d)) :
    violatedCount [a] x = if ⟪a, x⟫ < 0 then 1 else 0 := by
  classical
  simp only [violatedCount, List.filter_cons, List.filter_nil]
  split_ifs with h <;> simp_all

/-- `violatedCount` changes by at most `1` between neighboring lists. -/
theorem violatedCount_sensitivity {d : ℕ} {A A' : HomogeneousLP d} (h : ListNeighbor A A')
    (x : EuclideanSpace ℝ (Fin d)) :
    |(violatedCount A x : ℝ) - (violatedCount A' x : ℝ)| ≤ 1 := by
  rcases h with ⟨pre, suf, r, rfl, rfl⟩ | ⟨pre, suf, r, rfl, rfl⟩
  · have h1 : pre ++ r :: suf = pre ++ [r] ++ suf := by simp
    rw [h1, violatedCount_append, violatedCount_append, violatedCount_append,
        violatedCount_singleton]
    split_ifs <;> push_cast <;> norm_num
  · have h1 : pre ++ r :: suf = pre ++ [r] ++ suf := by simp
    rw [h1, violatedCount_append, violatedCount_append, violatedCount_append,
        violatedCount_singleton]
    split_ifs <;> push_cast <;> norm_num

/-- `violatedCount A x = 0` if and only if `x ∈ feasibleCone A`. -/
theorem violatedCount_eq_zero_iff {d : ℕ} {A : HomogeneousLP d}
    {x : EuclideanSpace ℝ (Fin d)} :
    violatedCount A x = 0 ↔ x ∈ feasibleCone A := by
  classical
  simp only [violatedCount, List.length_eq_zero_iff, List.filter_eq_nil_iff, decide_eq_true_eq,
    not_lt, mem_feasibleCone_iff]

/-- Number of constraints in `A` with `⟪normalizeVec a, x⟫ ≤ 0` (`|S⁽ᵗ⁾|` in Algorithm 2). -/
noncomputable def nonposCount {d : ℕ} (A : HomogeneousLP d)
    (x : EuclideanSpace ℝ (Fin d)) : ℕ := by
  classical
  exact (A.filter (fun a ↦ decide (⟪normalizeVec a, x⟫ ≤ 0))).length

/-- `nonposCount` is additive under list concatenation. -/
theorem nonposCount_append {d : ℕ} (A B : HomogeneousLP d)
    (x : EuclideanSpace ℝ (Fin d)) :
    nonposCount (A ++ B) x = nonposCount A x + nonposCount B x := by
  classical
  simp [nonposCount, List.filter_append]

/-- `nonposCount` of a single-row list is `1` if nonpositive and `0` otherwise. -/
theorem nonposCount_singleton {d : ℕ} (a x : EuclideanSpace ℝ (Fin d)) :
    nonposCount [a] x = if ⟪normalizeVec a, x⟫ ≤ 0 then 1 else 0 := by
  classical
  simp only [nonposCount, List.filter_cons, List.filter_nil]
  split_ifs with h <;> simp_all

/-- `nonposCount` changes by at most `1` between neighboring lists. -/
theorem nonposCount_sensitivity {d : ℕ} {A A' : HomogeneousLP d} (h : ListNeighbor A A')
    (x : EuclideanSpace ℝ (Fin d)) :
    |(nonposCount A x : ℝ) - (nonposCount A' x : ℝ)| ≤ 1 := by
  rcases h with ⟨pre, suf, r, rfl, rfl⟩ | ⟨pre, suf, r, rfl, rfl⟩
  · have h1 : pre ++ r :: suf = pre ++ [r] ++ suf := by simp
    rw [h1, nonposCount_append, nonposCount_append, nonposCount_append, nonposCount_singleton]
    split_ifs <;> push_cast <;> norm_num
  · have h1 : pre ++ r :: suf = pre ++ [r] ++ suf := by simp
    rw [h1, nonposCount_append, nonposCount_append, nonposCount_append, nonposCount_singleton]
    split_ifs <;> push_cast <;> norm_num

/-- Every strictly violated constraint is also nonpositive. -/
theorem violatedCount_le_nonposCount {d : ℕ} (A : HomogeneousLP d)
    (x : EuclideanSpace ℝ (Fin d)) : violatedCount A x ≤ nonposCount A x := by
  classical
  simp only [violatedCount, nonposCount]
  induction A with
  | nil => simp
  | cons a tl ih =>
    simp only [List.filter_cons]
    split_ifs with h1 h2 h2
    · simp only [List.length_cons]; omega
    · exfalso
      have hlt : ⟪a, x⟫ < 0 := of_decide_eq_true h1
      have hnp : ⟪normalizeVec a, x⟫ ≤ 0 := (inner_normalizeVec_nonpos_iff a x).mpr hlt.le
      exact h2 (decide_eq_true hnp)
    · simp only [List.length_cons]; omega
    · exact ih

/-- Number of constraints in a general LP `(A, b)` violated by `x` (`⟪a, x⟫ > b`). -/
noncomputable def generalViolatedCount {d : ℕ} (P : GeneralLP d)
    (x : EuclideanSpace ℝ (Fin d)) : ℕ := by
  classical
  exact (P.filter (fun ab ↦ decide (ab.2 < ⟪ab.1, x⟫))).length

/-- `generalViolatedCount` is additive under list concatenation. -/
theorem generalViolatedCount_append {d : ℕ} (P Q : GeneralLP d)
    (x : EuclideanSpace ℝ (Fin d)) :
    generalViolatedCount (P ++ Q) x = generalViolatedCount P x + generalViolatedCount Q x := by
  classical
  simp [generalViolatedCount, List.filter_append]

/-- `generalViolatedCount` of a single constraint is `1` if violated and `0` otherwise. -/
theorem generalViolatedCount_singleton {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    generalViolatedCount [(a, b)] x = if b < ⟪a, x⟫ then 1 else 0 := by
  classical
  simp only [generalViolatedCount, List.filter_cons, List.filter_nil]
  split_ifs with h <;> simp_all

/-- `generalViolatedCount` changes by at most `1` between neighboring general LPs. -/
theorem generalViolatedCount_sensitivity {d : ℕ} {P P' : GeneralLP d} (h : ListNeighbor P P')
    (x : EuclideanSpace ℝ (Fin d)) :
    |(generalViolatedCount P x : ℝ) - (generalViolatedCount P' x : ℝ)| ≤ 1 := by
  rcases h with ⟨pre, suf, r, rfl, rfl⟩ | ⟨pre, suf, r, rfl, rfl⟩
  · have h1 : pre ++ r :: suf = pre ++ [r] ++ suf := by simp
    rw [h1, generalViolatedCount_append, generalViolatedCount_append, generalViolatedCount_append,
        generalViolatedCount_singleton]
    split_ifs <;> push_cast <;> norm_num
  · have h1 : pre ++ r :: suf = pre ++ [r] ++ suf := by simp
    rw [h1, generalViolatedCount_append, generalViolatedCount_append, generalViolatedCount_append,
        generalViolatedCount_singleton]
    split_ifs <;> push_cast <;> norm_num

/-- Cast an integer vector `v : Fin d → ℤ` to `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def intVecToEuclidean {d : ℕ} (v : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j ↦ (v j : ℝ))

/-- Coordinate projection of `intVecToEuclidean`. -/
theorem intVecToEuclidean_ofLp {d : ℕ} (v : Fin d → ℤ) (j : Fin d) :
    (intVecToEuclidean v).ofLp j = (v j : ℝ) := by
  rfl

/-- Cast an integer LP to a real `GeneralLP`. -/
noncomputable def intLPToGeneralLP {d : ℕ} (P : IntLP d) : GeneralLP d :=
  P.map fun ab ↦ (intVecToEuclidean ab.1, (ab.2 : ℝ))

/-- `intLPToGeneralLP` maps each integer constraint to its real counterpart. -/
theorem intLPToGeneralLP_eq_map {d : ℕ} (P : IntLP d) :
    intLPToGeneralLP P = P.map (fun ab ↦ (intVecToEuclidean ab.1, (ab.2 : ℝ))) := by
  rfl

/-- Homogenize a constraint `aᵀ x ≤ b` into `(-a, b) ∈ ℝᵈ⁺¹` (Section 2, *Homogenization*). -/
noncomputable def homogenizeRow {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Fin.snoc (fun j ↦ -a.ofLp j) b)

/-- Last coordinate of `homogenizeRow a b` is `b`. -/
theorem homogenizeRow_ofLp_last {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    (homogenizeRow a b).ofLp (Fin.last d) = b := by
  simp [homogenizeRow]

/-- Initial coordinates of `homogenizeRow a b` are `-a.ofLp j`. -/
theorem homogenizeRow_ofLp_castSucc {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (b : ℝ) (j : Fin d) :
    (homogenizeRow a b).ofLp j.castSucc = -a.ofLp j := by
  simp [homogenizeRow]

/-- Lift `x ∈ ℝᵈ` to `(x, 1) ∈ ℝᵈ⁺¹`. -/
noncomputable def homogenizePoint {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Fin.snoc (fun j ↦ x.ofLp j) (1 : ℝ))

/-- Inner product of a homogenized row `(-a, b)` with `(x, x₀)` equals `b * x₀ - ⟪a, x⟫`. -/
theorem inner_homogenizeRow {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (y : EuclideanSpace ℝ (Fin (d + 1))) :
    ⟪homogenizeRow a b, y⟫ = b * y.ofLp (Fin.last d) -
      ⟪a, WithLp.toLp 2 (fun j : Fin d ↦ y.ofLp j.castSucc)⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_castSucc]
  simp only [homogenizeRow, RCLike.inner_apply, conj_trivial, Fin.snoc_last, Fin.snoc_castSucc,
    mul_neg, Finset.sum_neg_distrib]
  ring

/-- Inner product of `homogenizeRow a b` with `homogenizePoint x` equals `b - ⟪a, x⟫`. -/
theorem inner_homogenizeRow_homogenizePoint {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ⟪homogenizeRow a b, homogenizePoint x⟫ = b - ⟪a, x⟫ := by
  rw [inner_homogenizeRow]
  have h1 : (homogenizePoint x).ofLp (Fin.last d) = 1 := by
    simp [homogenizePoint]
  have h2 : WithLp.toLp 2 (fun j : Fin d ↦ (homogenizePoint x).ofLp j.castSucc) = x := by
    ext j
    simp [homogenizePoint]
  rw [h1, h2, mul_one]

/-- Dunagan–Vempala homogenization of a general LP `A x ≤ b, x ≥ 0` into a homogeneous LP in
`ℝᵈ⁺¹`: rows `(-aᵢ, bᵢ)` plus the `d + 1` standard basis vectors `eⱼ` enforcing `(x, x₀) ≥ 0`. -/
noncomputable def homogenizeLP {d : ℕ} (P : GeneralLP d) : HomogeneousLP (d + 1) :=
  (P.map fun ab ↦ homogenizeRow ab.1 ab.2) ++
    (List.finRange (d + 1)).map (EuclideanSpace.single · (1 : ℝ))

/-! ### Measure-Theoretic Differential Privacy -/

/-- A randomized mechanism `M : D → Measure R` is `(ε, δ)`-differentially private with respect to
neighboring relation `Adj` if for all neighbors `x, y` and every measurable outcome set `S`,
`M x S ≤ e^ε · M y S + δ` (Section 2, *Differential privacy*). -/
def MeasDifferentiallyPrivate {D R : Type*} [MeasurableSpace R]
    (Adj : D → D → Prop) (M : D → Measure R) (ε δ : ℝ) : Prop :=
  ∀ ⦃x y : D⦄, Adj x y → ∀ ⦃S : Set R⦄, MeasurableSet S →
    M x S ≤ ENNReal.ofReal (Real.exp ε) * M y S + ENNReal.ofReal δ

/-- Characterization of `MeasDifferentiallyPrivate`. -/
theorem measDifferentiallyPrivate_iff {D R : Type*} [MeasurableSpace R]
    {Adj : D → D → Prop} {M : D → Measure R} {ε δ : ℝ} :
    MeasDifferentiallyPrivate Adj M ε δ ↔
      ∀ ⦃x y : D⦄, Adj x y → ∀ ⦃S : Set R⦄, MeasurableSet S →
        M x S ≤ ENNReal.ofReal (Real.exp ε) * M y S + ENNReal.ofReal δ :=
  Iff.rfl

/-- Elimination rule for `MeasDifferentiallyPrivate`. -/
theorem MeasDifferentiallyPrivate.measure_le {D R : Type*} [MeasurableSpace R]
    {Adj : D → D → Prop} {M : D → Measure R} {ε δ : ℝ}
    (h : MeasDifferentiallyPrivate Adj M ε δ) {x y : D} (hxy : Adj x y)
    {S : Set R} (hS : MeasurableSet S) :
    M x S ≤ ENNReal.ofReal (Real.exp ε) * M y S + ENNReal.ofReal δ :=
  h hxy hS

/-- Monotonicity of `(ε, δ)`-differential privacy in `ε` and `δ`. -/
theorem MeasDifferentiallyPrivate.mono {D R : Type*} [MeasurableSpace R]
    {Adj : D → D → Prop} {M : D → Measure R} {ε₁ ε₂ δ₁ δ₂ : ℝ}
    (h : MeasDifferentiallyPrivate Adj M ε₁ δ₁) (hε : ε₁ ≤ ε₂) (hδ : δ₁ ≤ δ₂) :
    MeasDifferentiallyPrivate Adj M ε₂ δ₂ := by
  intro x y hxy S hS
  refine (h hxy hS).trans ?_
  gcongr

/-- Post-processing invariance of `(ε, δ)`-DP under any measurable map `f`. -/
theorem MeasDifferentiallyPrivate.map {D R R' : Type*} [MeasurableSpace R] [MeasurableSpace R']
    {Adj : D → D → Prop} {M : D → Measure R} {ε δ : ℝ}
    (h : MeasDifferentiallyPrivate Adj M ε δ) {f : R → R'} (hf : Measurable f) :
    MeasDifferentiallyPrivate Adj (fun x ↦ (M x).map f) ε δ := by
  intro x y hxy S hS
  rw [Measure.map_apply hf hS, Measure.map_apply hf hS]
  exact h hxy (hf hS)

/-- Integral comparison for `[0, 1]`-valued measurable functions under `(c, d)`-indistinguishable
measures. -/
theorem lintegral_le_of_measure_le {R : Type*} [MeasurableSpace R]
    {μ ν : Measure R} {c d : ℝ≥0∞} {g : R → ℝ≥0∞}
    (hg_meas : Measurable g) (hg_le : ∀ r, g r ≤ 1)
    (hμν : ∀ ⦃T : Set R⦄, MeasurableSet T → μ T ≤ c * ν T + d) :
    ∫⁻ r, g r ∂μ ≤ c * ∫⁻ r, g r ∂ν + d := by
  rw [lintegral_eq_lintegral_measure_ofReal_le μ hg_meas.aemeasurable,
      lintegral_eq_lintegral_measure_ofReal_le ν hg_meas.aemeasurable]
  have hzero : ∀ (m : Measure R),
      ∫⁻ t in Set.Ioi (0 : ℝ), m {r | ENNReal.ofReal t ≤ g r} =
      ∫⁻ t in Set.Ioc (0 : ℝ) 1, m {r | ENNReal.ofReal t ≤ g r} := by
    intro m
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
    congr 1
    ext t
    by_cases ht1 : t ≤ 1
    · by_cases ht0 : 0 < t
      · simp [Set.mem_Ioi, Set.mem_Ioc, ht0, ht1]
      · simp [Set.mem_Ioi, Set.mem_Ioc, ht0]
    · push Not at ht1
      have hemp : {r | ENNReal.ofReal t ≤ g r} = ∅ := by
        ext r
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        exact (hg_le r).trans_lt (by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_lt_ofReal_iff (by linarith) |>.mpr ht1)
      simp [Set.mem_Ioi, Set.mem_Ioc, not_le.mpr ht1, hemp]
  have hanti : Antitone fun t : ℝ ↦ ν {r | ENNReal.ofReal t ≤ g r} := by
    intro a b hab
    exact measure_mono fun r hr ↦ (ENNReal.ofReal_le_ofReal hab).trans hr
  rw [hzero μ, hzero ν, ← lintegral_const_mul c hanti.measurable]
  calc ∫⁻ t in Set.Ioc (0 : ℝ) 1, μ {r | ENNReal.ofReal t ≤ g r}
      ≤ ∫⁻ t in Set.Ioc (0 : ℝ) 1, (c * ν {r | ENNReal.ofReal t ≤ g r} + d) := by
        refine setLIntegral_mono' measurableSet_Ioc fun t _ ↦ ?_
        exact hμν (measurableSet_le measurable_const hg_meas)
    _ = (∫⁻ t in Set.Ioc (0 : ℝ) 1, c * ν {r | ENNReal.ofReal t ≤ g r}) +
        ∫⁻ _ in Set.Ioc (0 : ℝ) 1, d := lintegral_add_right _ measurable_const
    _ = (∫⁻ t in Set.Ioc (0 : ℝ) 1, c * ν {r | ENNReal.ofReal t ≤ g r}) + d := by
        simp [Real.volume_Ioc]

/-- Post-processing invariance under a measurable Markov kernel `K : R → Measure R'`. -/
theorem MeasDifferentiallyPrivate.bind {D R R' : Type*} [MeasurableSpace R] [MeasurableSpace R']
    {Adj : D → D → Prop} {M : D → Measure R} {ε δ : ℝ}
    (h : MeasDifferentiallyPrivate Adj M ε δ)
    {K : R → Measure R'} (hK_meas : Measurable K) (hK_prob : ∀ r, IsProbabilityMeasure (K r)) :
    MeasDifferentiallyPrivate Adj (fun x ↦ (M x).bind K) ε δ := by
  intro x y hxy S hS
  rw [Measure.bind_apply hS hK_meas.aemeasurable, Measure.bind_apply hS hK_meas.aemeasurable]
  exact lintegral_le_of_measure_le ((Measure.measurable_coe hS).comp hK_meas)
    (fun r ↦ by have := hK_prob r; exact prob_le_one) (h hxy)

/-- Pre-composition with an adjacency-preserving map preserves `(ε, δ)`-DP. -/
theorem MeasDifferentiallyPrivate.comp {D D' R : Type*} [MeasurableSpace R]
    {Adj : D → D → Prop} {Adj' : D' → D' → Prop} {M : D → Measure R} {ε δ : ℝ}
    (h : MeasDifferentiallyPrivate Adj M ε δ) (f : D' → D)
    (hf : ∀ ⦃x y⦄, Adj' x y → Adj (f x) (f y)) :
    MeasDifferentiallyPrivate Adj' (M ∘ f) ε δ :=
  fun _ _ hxy _ hS ↦ h (hf hxy) hS

/-- Adaptive two-stage basic composition of `(ε₁, δ₁)`-DP and `(ε₂, δ₂)`-DP mechanisms using
`Kernel.compProd` gives `(ε₁ + ε₂, δ₁ + δ₂)`-DP. -/
theorem MeasDifferentiallyPrivate.compProd {D R₁ R₂ : Type*}
    [MeasurableSpace R₁] [MeasurableSpace R₂]
    {Adj : D → D → Prop} {M₁ : D → Measure R₁} {K₂ : D → Kernel R₁ R₂}
    {ε₁ ε₂ δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (hM₁_prob : ∀ x, IsProbabilityMeasure (M₁ x))
    (hK₂_markov : ∀ x, IsMarkovKernel (K₂ x))
    (h₁ : MeasDifferentiallyPrivate Adj M₁ ε₁ δ₁)
    (h₂ : ∀ r₁, MeasDifferentiallyPrivate Adj (fun x ↦ K₂ x r₁) ε₂ δ₂) :
    MeasDifferentiallyPrivate Adj
      (fun x ↦ (M₁ x).compProd (K₂ x)) (ε₁ + ε₂) (δ₁ + δ₂) := by
  intro x y hxy S hS
  have := hM₁_prob x
  have := hM₁_prob y
  have := hK₂_markov x
  have := hK₂_markov y
  rw [Measure.compProd_apply hS, Measure.compProd_apply hS]
  set A : R₁ → ℝ≥0∞ := fun r₁ ↦ K₂ x r₁ (Prod.mk r₁ ⁻¹' S)
  set B : R₁ → ℝ≥0∞ := fun r₁ ↦ K₂ y r₁ (Prod.mk r₁ ⁻¹' S)
  have hB_meas : Measurable B := Kernel.measurable_kernel_prodMk_left hS
  set c₁ := ENNReal.ofReal (Real.exp ε₁)
  set c₂ := ENNReal.ofReal (Real.exp ε₂)
  have hpt : ∀ r₁, A r₁ ≤ min 1 (c₂ * B r₁) + ENNReal.ofReal δ₂ := by
    intro r₁
    have hA1 : A r₁ ≤ 1 := prob_le_one
    have hAB : A r₁ ≤ c₂ * B r₁ + ENNReal.ofReal δ₂ :=
      h₂ r₁ hxy (measurable_prodMk_left hS)
    rw [← min_add_add_right]
    exact le_min (hA1.trans le_self_add) hAB
  have hmin_meas : Measurable (fun r₁ ↦ min (1 : ℝ≥0∞) (c₂ * B r₁)) :=
    measurable_const.min (hB_meas.const_mul c₂)
  have hstep1 : ∫⁻ r₁, min (1 : ℝ≥0∞) (c₂ * B r₁) ∂(M₁ x) ≤
      c₁ * ∫⁻ r₁, min (1 : ℝ≥0∞) (c₂ * B r₁) ∂(M₁ y) + ENNReal.ofReal δ₁ :=
    lintegral_le_of_measure_le hmin_meas (fun _ ↦ min_le_left _ _) (h₁ hxy)
  calc ∫⁻ r₁, A r₁ ∂(M₁ x)
      ≤ ∫⁻ r₁, (min 1 (c₂ * B r₁) + ENNReal.ofReal δ₂) ∂(M₁ x) := lintegral_mono hpt
    _ = (∫⁻ r₁, min 1 (c₂ * B r₁) ∂(M₁ x)) + ENNReal.ofReal δ₂ := by
        rw [lintegral_add_right _ measurable_const]; simp
    _ ≤ (c₁ * ∫⁻ r₁, min 1 (c₂ * B r₁) ∂(M₁ y) + ENNReal.ofReal δ₁) + ENNReal.ofReal δ₂ := by
        gcongr
    _ ≤ (c₁ * ∫⁻ r₁, (c₂ * B r₁) ∂(M₁ y) + ENNReal.ofReal δ₁) + ENNReal.ofReal δ₂ := by
        gcongr; exact min_le_right _ _
    _ = ENNReal.ofReal (Real.exp (ε₁ + ε₂)) * (∫⁻ r₁, B r₁ ∂(M₁ y)) +
          ENNReal.ofReal (δ₁ + δ₂) := by
        rw [lintegral_const_mul c₂ hB_meas, ← mul_assoc, add_assoc,
            ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
            ← ENNReal.ofReal_add hδ₁ hδ₂]

/-! ### Rescaling Maps and Matrix Multiplication Order (Algorithm 1, Line 8) -/

/-- The contraction linear map `M_c(x) = x - (1/2) ⟪normalizeVec c, x⟫ normalizeVec c`,
representing `I - (1/2) c̄ c̄ᵀ` (Algorithm 1, Line 8). -/
noncomputable def rescaleMap {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun x := x - ((2 : ℝ)⁻¹ * ⟪normalizeVec c, x⟫) • normalizeVec c
  map_add' x y := by
    rw [inner_add_right, mul_add, add_smul]
    abel
  map_smul' r x := by
    simp only [RingHom.id_apply, inner_smul_right, smul_sub, smul_smul]
    ring_nf

/-- The stretching linear map `F_c(x) = x + ⟪normalizeVec c, x⟫ normalizeVec c`, satisfying
`F_c(c) = 2 c` and `F_c(x) = x` for `x ⊥ c` (Section 3.3, before Lemma `lem:increase-volume`). -/
noncomputable def stretchMap {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun x := x + ⟪normalizeVec c, x⟫ • normalizeVec c
  map_add' x y := by
    rw [inner_add_right, add_smul]
    abel
  map_smul' r x := by
    simp only [RingHom.id_apply, inner_smul_right, smul_add, smul_smul]

/-- Evaluation of `rescaleMap c` on a vector `x`. -/
theorem rescaleMap_apply {d : ℕ} (c x : EuclideanSpace ℝ (Fin d)) :
    rescaleMap c x = x - ((2 : ℝ)⁻¹ * ⟪normalizeVec c, x⟫) • normalizeVec c := by
  rfl

/-- Evaluation of `stretchMap c` on a vector `x`. -/
theorem stretchMap_apply {d : ℕ} (c x : EuclideanSpace ℝ (Fin d)) :
    stretchMap c x = x + ⟪normalizeVec c, x⟫ • normalizeVec c := by
  rfl

/-- `rescaleMap c` is symmetric with respect to the Euclidean inner product. -/
theorem inner_rescaleMap_left {d : ℕ} (c x y : EuclideanSpace ℝ (Fin d)) :
    ⟪rescaleMap c x, y⟫ = ⟪x, rescaleMap c y⟫ := by
  simp only [rescaleMap, LinearMap.coe_mk, AddHom.coe_mk, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm x (normalizeVec c)]
  ring

/-- `stretchMap c` satisfies `F_c(c) = 2 • c`. -/
theorem stretchMap_self {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) :
    stretchMap c c = (2 : ℝ) • c := by
  by_cases hc : c = 0
  · simp [stretchMap, hc]
  · simp only [stretchMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [inner_normalizeVec, real_inner_self_eq_norm_sq, normalizeVec, smul_smul]
    have hnorm : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
    have hcoeff : ‖c‖⁻¹ * ‖c‖ ^ 2 * ‖c‖⁻¹ = 1 := by field_simp
    rw [hcoeff, one_smul, two_smul]

/-- `stretchMap c` fixes vectors orthogonal to `c`. -/
theorem stretchMap_of_inner_eq_zero {d : ℕ} {c x : EuclideanSpace ℝ (Fin d)} (h : ⟪c, x⟫ = 0) :
    stretchMap c x = x := by
  simp [stretchMap, inner_normalizeVec, h]

/-- For nonzero `c`, `stretchMap c` and `rescaleMap c` are mutual inverses. -/
theorem stretchMap_rescaleMap {d : ℕ} {c : EuclideanSpace ℝ (Fin d)} (hc : c ≠ 0)
    (x : EuclideanSpace ℝ (Fin d)) : stretchMap c (rescaleMap c x) = x := by
  have h1 : ‖normalizeVec c‖ = 1 := norm_normalizeVec_of_ne_zero hc
  have hinner : ⟪normalizeVec c, normalizeVec c⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, h1, one_pow]
  simp only [stretchMap, rescaleMap, LinearMap.coe_mk, AddHom.coe_mk, inner_sub_right,
    real_inner_smul_right, hinner, mul_one]
  rw [sub_add_eq_add_sub, add_sub_assoc, ← sub_smul]
  have hcoeff : (⟪normalizeVec c, x⟫ - 2⁻¹ * ⟪normalizeVec c, x⟫) -
      2⁻¹ * ⟪normalizeVec c, x⟫ = 0 := by ring
  rw [hcoeff, zero_smul, add_zero]

/-- For nonzero `c`, `rescaleMap c (stretchMap c x) = x`. -/
theorem rescaleMap_stretchMap {d : ℕ} {c : EuclideanSpace ℝ (Fin d)} (hc : c ≠ 0)
    (x : EuclideanSpace ℝ (Fin d)) : rescaleMap c (stretchMap c x) = x := by
  have h1 : ‖normalizeVec c‖ = 1 := norm_normalizeVec_of_ne_zero hc
  have hinner : ⟪normalizeVec c, normalizeVec c⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, h1, one_pow]
  simp only [stretchMap, rescaleMap, LinearMap.coe_mk, AddHom.coe_mk, inner_add_right,
    real_inner_smul_right, hinner, mul_one]
  rw [add_sub_assoc, ← sub_smul]
  have hcoeff : ⟪normalizeVec c, x⟫ -
      2⁻¹ * (⟪normalizeVec c, x⟫ + ⟪normalizeVec c, x⟫) = 0 := by ring
  rw [hcoeff, zero_smul, add_zero]

/-- Rescaling all rows of a homogeneous LP `A` by `rescaleMap c` (representing
`A ← A (I - (1/2) c̄ c̄ᵀ)`). -/
noncomputable def rescaleLP {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (A : HomogeneousLP d) :
    HomogeneousLP d :=
  A.map (rescaleMap c)

/-- `rescaleLP c A` equals `A.map (rescaleMap c)`. -/
theorem rescaleLP_eq_map {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (A : HomogeneousLP d) :
    rescaleLP c A = A.map (rescaleMap c) := by
  rfl

/-- The feasible cone of `rescaleLP c A` equals `stretchMap c '' feasibleCone A` for `c ≠ 0`. -/
theorem feasibleCone_rescaleLP {d : ℕ} {c : EuclideanSpace ℝ (Fin d)} (hc : c ≠ 0)
    (A : HomogeneousLP d) :
    feasibleCone (rescaleLP c A) = stretchMap c '' feasibleCone A := by
  ext y
  constructor
  · intro hy
    refine ⟨rescaleMap c y, ?_, stretchMap_rescaleMap hc y⟩
    intro a ha
    have := hy (rescaleMap c a) (List.mem_map_of_mem ha)
    rwa [inner_rescaleMap_left] at this
  · rintro ⟨x, hx, rfl⟩ a' ha'
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha'
    rw [inner_rescaleMap_left, rescaleMap_stretchMap hc x]
    exact hx a ha

/-- Right-multiplying the accumulated transformation `B ← B ∘ M_c` preserves the invariant
`A_k = A_0 B_k`, so `⟪a_k, x⟫ = ⟪a_0, B_k x⟫`. -/
theorem inner_rescaleLP_right_mul {d : ℕ}
    (c₁ c₂ x a : EuclideanSpace ℝ (Fin d)) :
    ⟪rescaleMap c₂ (rescaleMap c₁ a), x⟫ =
      ⟪a, (rescaleMap c₁).comp (rescaleMap c₂) x⟫ := by
  rw [LinearMap.comp_apply, inner_rescaleMap_left, inner_rescaleMap_left]

/-- Counterexample to the left-multiplication order `B ← (I - (1/2) c̄ c̄ᵀ) B` printed in
Algorithm 1, Line 8 (`main.tex:378`): for `d = 2`, `a = e₁`, `c₁ = e₁`, `c₂ = (1, 1)`, and
`x = (1, 3)`, the rescaled constraint `M₂ M₁ a` is satisfied by `x`, yet `a` is strictly
violated by the left-multiplied vector `(M₂ ∘ M₁) x` (whereas the right-multiplied vector
`(M₁ ∘ M₂) x` satisfies it). -/
theorem rescale_left_mul_order_counterexample :
    ∃ (a c₁ c₂ x : EuclideanSpace ℝ (Fin 2)),
      c₁ ≠ 0 ∧ c₂ ≠ 0 ∧
      0 ≤ ⟪rescaleMap c₂ (rescaleMap c₁ a), x⟫ ∧
      ⟪a, (rescaleMap c₂).comp (rescaleMap c₁) x⟫ < 0 := by
  let a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let c₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let c₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 3]
  have hc₁ : c₁ ≠ 0 := by
    intro h
    have := congr_fun (congr_arg WithLp.ofLp h) 0
    simp [c₁] at this
  have hc₂ : c₂ ≠ 0 := by
    intro h
    have := congr_fun (congr_arg WithLp.ofLp h) 0
    simp [c₂] at this
  have hnc₁ : ‖c₁‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [c₁, Fin.sum_univ_two]
  have hnc₂ : ‖c₂‖ = Real.sqrt 2 := by
    rw [EuclideanSpace.norm_eq]
    simp [c₂, Fin.sum_univ_two]
    norm_num
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hinv : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 2⁻¹ := by
    rw [← mul_inv, hsq2]
  refine ⟨a, c₁, c₂, x, hc₁, hc₂, ?_, ?_⟩
  · simp only [rescaleMap, LinearMap.coe_mk, AddHom.coe_mk, normalizeVec, hnc₁, hnc₂,
      PiLp.inner_apply, Fin.sum_univ_two, a, c₁, c₂, x, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [hinv]
  · simp only [LinearMap.comp_apply, rescaleMap, LinearMap.coe_mk, AddHom.coe_mk, normalizeVec,
      hnc₁, hnc₂, PiLp.inner_apply, Fin.sum_univ_two, a, c₁, c₂, x, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    nlinarith [hinv]

end Papers.arxiv_2507_10946
