module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Feldman, Simon Mauras, Divyarthi
   Mohan, Rebecca Reiffenhäuser, "Online Combinatorial Allocation with Interdependent Values",
   arXiv:2507.23500, https://arxiv.org/abs/2507.23500, DOI:
   https://doi.org/10.1145/3736252.3742518. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.GameTheory.Mechanism.CombinatorialAuction.GrossSubstitutes
public import CslibFrontier.GameTheory.Mechanism.CombinatorialAuction.Walrasian
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Model and Preliminaries for Online Combinatorial Allocation with Interdependent Values

This module formalizes Section 2 ("Model and Preliminaries") of Feldman, Mauras, Mohan, and
Reiffenhäuser, *Online Combinatorial Allocation with Interdependent Values* (`arXiv:2507.23500`).

We reuse `Cslib.GameTheory.CombinatorialAuction.Allocation`, `welfare`, and `unitDemandValuation`
from `CslibFrontier` as canonical carriers for combinatorial allocations and unit-demand valuations.

## Main definitions

* `Papers.arxiv_2507_23500.restrictSignal`: zeroing signals outside a subset `A` (`\sigs_A`).
* `Papers.arxiv_2507_23500.IsSubadditiveOverSignals`: Definition 1 (subadditivity over signals).
* `Papers.arxiv_2507_23500.IsXOSOverSignals`: Definition 2 (XOS over signals).
* `Papers.arxiv_2507_23500.IsUnitDemand`: Definition 3 (unit-demand over items).
* `Papers.arxiv_2507_23500.IsXOSOverItems`: Definition 4 (XOS over items).
* `Papers.arxiv_2507_23500.IsFeasibleOn`, `IsMatchingOn`, `IsOptimalAllocation`, `optWelfare`:
  feasible and optimal combinatorial allocations and bipartite matchings on restricted agent/item
  subsets.
* `Papers.arxiv_2507_23500.IsSeparableOverSignals`: separable interdependent valuations (§4.1).

## Main results

* `Papers.arxiv_2507_23500.exists_isOptimalAllocation`: optimal allocations exist on any finite
  agent/item sets.
* `Papers.arxiv_2507_23500.IsUnitDemand.isXOSOverItems`: every unit-demand valuation is XOS over
  items.
* `Papers.arxiv_2507_23500.optWelfare_eq_optMatchingWelfare_of_unitDemand`: for unit-demand
  valuations, optimal combinatorial welfare equals optimal bipartite matching welfare.
-/

public section

namespace Papers.arxiv_2507_23500

open Finset
open Cslib.GameTheory.CombinatorialAuction

section Signals

variable {N M : Type*}

/-- A signal profile is nonnegative when every agent holds a signal in `ℝ≥0`. -/
@[expose] def IsNonnegSignal (s : N → ℝ) : Prop :=
  ∀ i, 0 ≤ s i

/-- The signal profile `s_A` obtained from `s` by replacing `s i` with `0` for `i ∉ A`
(`main.tex`, Section 2, line 311). -/
@[expose] def restrictSignal [DecidableEq N] (s : N → ℝ) (A : Finset N) : N → ℝ :=
  fun i => if i ∈ A then s i else 0

@[simp] theorem restrictSignal_apply_of_mem [DecidableEq N] (s : N → ℝ) {A : Finset N} {i : N}
    (hi : i ∈ A) : restrictSignal s A i = s i := by
  simp [restrictSignal, hi]

@[simp] theorem restrictSignal_apply_of_notMem [DecidableEq N] (s : N → ℝ) {A : Finset N} {i : N}
    (hi : i ∉ A) : restrictSignal s A i = 0 := by
  simp [restrictSignal, hi]

@[simp] theorem restrictSignal_univ [Fintype N] [DecidableEq N] (s : N → ℝ) :
    restrictSignal s Finset.univ = s := by
  funext i
  simp [restrictSignal]

@[simp] theorem restrictSignal_empty [DecidableEq N] (s : N → ℝ) :
    restrictSignal s ∅ = 0 := by
  funext i
  simp [restrictSignal]

theorem restrictSignal_nonneg [DecidableEq N] {s : N → ℝ} (hs : IsNonnegSignal s)
    (A : Finset N) : IsNonnegSignal (restrictSignal s A) := by
  intro i
  by_cases hi : i ∈ A
  · simpa [hi] using hs i
  · simp [hi]

theorem restrictSignal_le_self [DecidableEq N] {s : N → ℝ} (hs : IsNonnegSignal s)
    (A : Finset N) (i : N) : restrictSignal s A i ≤ s i := by
  by_cases hi : i ∈ A
  · simp [hi]
  · simp [hi, hs i]

theorem restrictSignal_mono [DecidableEq N] {s : N → ℝ} (hs : IsNonnegSignal s)
    {A B : Finset N} (hAB : A ⊆ B) (i : N) :
    restrictSignal s A i ≤ restrictSignal s B i := by
  by_cases hi : i ∈ A
  · simp [hi, hAB hi]
  · simp only [restrictSignal_apply_of_notMem _ hi]
    exact restrictSignal_nonneg hs B i

/-- Monotonicity of a valuation function over nonnegative signal profiles (`main.tex`, §2). -/
@[expose] def IsMonotoneOverSignals (v : (N → ℝ) → ℝ) : Prop :=
  ∀ s s', IsNonnegSignal s → (∀ i, s i ≤ s' i) → v s ≤ v s'

/-- Nonnegativity of a valuation function over bundles and nonnegative signal profiles
(`main.tex`, §2, line 308). -/
@[expose] def IsNonnegValuation (v : Finset M → (N → ℝ) → ℝ) : Prop :=
  ∀ X s, IsNonnegSignal s → 0 ≤ v X s

/-- Definition 1 (`main.tex`, lines 321–326): a function `v` over signal profiles is
*subadditive over signals* if `v(s) ≤ v(s_X) + v(s_{[n] \ X})` for every nonnegative signal profile
`s` and every subset `X ⊆ N`. -/
@[expose] def IsSubadditiveOverSignals [Fintype N] [DecidableEq N] (v : (N → ℝ) → ℝ) : Prop :=
  ∀ s, IsNonnegSignal s → ∀ X : Finset N,
    v s ≤ v (restrictSignal s X) + v (restrictSignal s (Finset.univ \ X))

theorem IsSubadditiveOverSignals.le_sum_singleton [Fintype N] [DecidableEq N]
    {v : (N → ℝ) → ℝ} (hsub : IsSubadditiveOverSignals v)
    {s : N → ℝ} (hs : IsNonnegSignal s) (A : Finset N) :
    v (restrictSignal s A) ≤ ∑ j ∈ A, v (restrictSignal s {j}) + v (restrictSignal s ∅) := by
  induction A using Finset.induction with
  | empty => simp
  | insert a B ha ih =>
    have h1 : restrictSignal (restrictSignal s (insert a B)) {a} = restrictSignal s {a} := by
      funext i
      by_cases hia : i = a
      · subst hia; simp [restrictSignal]
      · simp [restrictSignal, hia]
    have h2 : restrictSignal (restrictSignal s (insert a B)) (Finset.univ \ {a}) =
        restrictSignal s B := by
      funext i
      by_cases hia : i = a
      · subst hia; simp [restrictSignal, ha]
      · simp [restrictSignal, hia]
    have hstep := hsub (restrictSignal s (insert a B)) (restrictSignal_nonneg hs _) {a}
    rw [h1, h2] at hstep
    rw [Finset.sum_insert ha]
    linarith

theorem IsSubadditiveOverSignals.le_sum_singleton_of_nonempty [Fintype N] [DecidableEq N]
    {v : (N → ℝ) → ℝ} (hsub : IsSubadditiveOverSignals v)
    {s : N → ℝ} (hs : IsNonnegSignal s) {A : Finset N} (hA : A.Nonempty) :
    v (restrictSignal s A) ≤ ∑ j ∈ A, v (restrictSignal s {j}) := by
  induction hA using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a B ha hB ih =>
    have h1 : restrictSignal (restrictSignal s (Finset.cons a B ha)) {a} =
        restrictSignal s {a} := by
      funext i
      by_cases hia : i = a
      · subst hia; simp [restrictSignal]
      · simp [restrictSignal, hia]
    have h2 : restrictSignal (restrictSignal s (Finset.cons a B ha)) (Finset.univ \ {a}) =
        restrictSignal s B := by
      funext i
      by_cases hia : i = a
      · subst hia; simp [restrictSignal, ha]
      · simp [restrictSignal, hia]
    have hstep := hsub (restrictSignal s (Finset.cons a B ha)) (restrictSignal_nonneg hs _) {a}
    rw [h1, h2] at hstep
    rw [Finset.sum_cons]
    linarith

/-- Definition 2 (`main.tex`, lines 329–334): a function `v` over signal
profiles is *XOS over signals* if for every distribution `μ` over subsets of agents and every
nonnegative signal profile `s`,
`v(s) · min_{i ∈ N} Pr_{X ~ μ}[i ∈ X] ≤ E_{X ~ μ}[v(s_X)]`. -/
@[expose] def IsXOSOverSignals [Fintype N] [Nonempty N] [DecidableEq N]
    (v : (N → ℝ) → ℝ) : Prop :=
  ∀ (μ : PMF (Finset N)) (s : N → ℝ), IsNonnegSignal s →
    v s * (Finset.univ.inf' Finset.univ_nonempty
      fun i => ∑ X : Finset N with i ∈ X, (μ X).toReal) ≤
    ∑ X : Finset N, (μ X).toReal * v (restrictSignal s X)

theorem IsXOSOverSignals.mul_le_expect [Fintype N] [Nonempty N] [DecidableEq N]
    {v : (N → ℝ) → ℝ} (hxos : IsXOSOverSignals v) {s : N → ℝ} (hs : IsNonnegSignal s)
    (hvs : 0 ≤ v s) (μ : PMF (Finset N)) {p : ℝ}
    (hp : ∀ i : N, p ≤ ∑ X : Finset N with i ∈ X, (μ X).toReal) :
    v s * p ≤ ∑ X : Finset N, (μ X).toReal * v (restrictSignal s X) := by
  have hmin : p ≤ Finset.univ.inf' Finset.univ_nonempty
      (fun i => ∑ X : Finset N with i ∈ X, (μ X).toReal) :=
    (Finset.le_inf'_iff Finset.univ_nonempty _).2 (fun i _ => hp i)
  exact (mul_le_mul_of_nonneg_left hmin hvs).trans (hxos μ s hs)

/-- Separable valuation over signals (`main.tex`, Section 4.1, lines 569–572):
`v_i(X, s) = f_i(X, s_i) + g_i(X, s_{-i})`, where `g_i` does not depend on coordinate `i`. -/
@[expose] def IsSeparableOverSignals (i : N) (v : Finset M → (N → ℝ) → ℝ) : Prop :=
  ∃ (f : Finset M → ℝ → ℝ) (g : Finset M → (N → ℝ) → ℝ),
    (∀ X x, 0 ≤ x → 0 ≤ f X x) ∧
    (∀ X s, IsNonnegSignal s → 0 ≤ g X s) ∧
    (∀ X s s', (∀ j ≠ i, s j = s' j) → g X s = g X s') ∧
    (∀ X s, IsNonnegSignal s → v X s = f X (s i) + g X s)

end Signals

section Items

variable {M : Type*}

/-- Definition 3 (`main.tex`, lines 341–346): a valuation function `v : Finset M → ℝ` is
*unit-demand* over items if there exists a nonnegative weight vector `w : M → ℝ` such that
`v(X) = max_{j ∈ X} w_j` (with `v(∅) = 0`), reusing
`Cslib.GameTheory.CombinatorialAuction.unitDemandValuation`. -/
@[expose] def IsUnitDemand (v : Finset M → ℝ) : Prop :=
  ∃ w : M → ℝ, (∀ j, 0 ≤ w j) ∧ ∀ X : Finset M, v X = unitDemandValuation w X

/-- Definition 4 (`main.tex`, lines 348–352): a valuation function
`v : Finset M → ℝ` is *XOS over items* if for every nonempty bundle `S` and every distribution `μ`
supported on subsets of `S`,
`v(S) · min_{j ∈ S} Pr_{X ~ μ}[j ∈ X] ≤ E_{X ~ μ}[v(X)]`. -/
@[expose] def IsXOSOverItems [Fintype M] [DecidableEq M] (v : Finset M → ℝ) : Prop :=
  ∀ (S : Finset M) (hS : S.Nonempty) (μ : PMF (Finset M)),
    (∀ X, X ∈ μ.support → X ⊆ S) →
    v S * (S.inf' hS fun j => ∑ X : Finset M with j ∈ X, (μ X).toReal) ≤
      ∑ X : Finset M, (μ X).toReal * v X

private theorem pmf_sum_toReal_eq_one {α : Type*} [Fintype α] (μ : PMF α) :
    ∑ a : α, (μ a).toReal = 1 := by
  have htsum : ∑' a : α, μ a = 1 := μ.tsum_coe
  rw [tsum_fintype] at htsum
  have hne : ∀ a : α, μ a ≠ ⊤ := fun a => μ.apply_ne_top a
  have h1 : (∑ a : α, μ a).toReal = 1 := by rw [htsum]; simp
  rw [ENNReal.toReal_sum (fun a _ => hne a)] at h1
  exact h1

theorem IsXOSOverItems.mul_le_expect [Fintype M] [DecidableEq M]
    {v : Finset M → ℝ} (hxos : IsXOSOverItems v) (hv0 : 0 ≤ v ∅)
    {S : Finset M} (hvS : 0 ≤ v S) (μ : PMF (Finset M))
    (hsupp : ∀ X, X ∈ μ.support → X ⊆ S)
    {p : ℝ} (hp1 : p ≤ 1)
    (hp : ∀ j ∈ S, p ≤ ∑ X : Finset M with j ∈ X, (μ X).toReal) :
    v S * p ≤ ∑ X : Finset M, (μ X).toReal * v X := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · have hEq : ∑ X : Finset M, (μ X).toReal * v X = v ∅ := by
      have hterm : ∀ X : Finset M, (μ X).toReal * v X = (μ X).toReal * v ∅ := by
        intro X
        by_cases hX : X = ∅
        · subst hX; rfl
        · have hnot : X ∉ μ.support := fun hmem => hX (Finset.subset_empty.1 (hsupp X hmem))
          rw [PMF.mem_support_iff, not_not] at hnot
          simp [hnot]
      simp_rw [hterm]
      rw [← Finset.sum_mul, pmf_sum_toReal_eq_one, one_mul]
    rw [hEq]
    nlinarith
  · have hmin : p ≤ S.inf' hS (fun j => ∑ X : Finset M with j ∈ X, (μ X).toReal) :=
      (Finset.le_inf'_iff hS _).2 hp
    exact (mul_le_mul_of_nonneg_left hmin hvS).trans (hxos S hS μ hsupp)

/-- Every unit-demand valuation is XOS over items. -/
theorem IsUnitDemand.isXOSOverItems [Fintype M] [DecidableEq M]
    {v : Finset M → ℝ} (hud : IsUnitDemand v) : IsXOSOverItems v := by
  rcases hud with ⟨w, hw, hv⟩
  intro S hS μ _
  obtain ⟨j₀, hj₀S, hj₀eq⟩ := exists_mem_unitDemandValuation_eq hw hS
  rw [hv S, hj₀eq]
  have hinf_le : S.inf' hS (fun j => ∑ X : Finset M with j ∈ X, (μ X).toReal) ≤
      ∑ X : Finset M with j₀ ∈ X, (μ X).toReal :=
    Finset.inf'_le _ hj₀S
  have h1 : w j₀ * (S.inf' hS fun j => ∑ X : Finset M with j ∈ X, (μ X).toReal) ≤
      w j₀ * ∑ X : Finset M with j₀ ∈ X, (μ X).toReal :=
    mul_le_mul_of_nonneg_left hinf_le (hw j₀)
  refine h1.trans ?_
  rw [Finset.mul_sum]
  have h2 : ∑ X : Finset M with j₀ ∈ X, w j₀ * (μ X).toReal ≤
      ∑ X : Finset M with j₀ ∈ X, (μ X).toReal * v X := by
    refine Finset.sum_le_sum fun X hX => ?_
    rw [Finset.mem_filter] at hX
    rw [mul_comm (w j₀), hv X]
    exact mul_le_mul_of_nonneg_left (le_unitDemandValuation w hX.2) ENNReal.toReal_nonneg
  refine h2.trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun X _ _ =>
    mul_nonneg ENNReal.toReal_nonneg (by rw [hv X]; exact unitDemandValuation_nonneg w X)

end Items

section OptimalAllocation

variable {N M : Type*}

/-- An allocation `a : Allocation N M` is feasible on agent subset `A` and item subset `J`
when every agent `i ∈ A` receives a bundle inside `J` and every agent `i ∉ A` receives `∅`. -/
@[expose] def IsFeasibleOn (A : Finset N) (J : Finset M) (a : Allocation N M) : Prop :=
  (∀ i ∈ A, a.bundle i ⊆ J) ∧ (∀ i ∉ A, a.bundle i = ∅)

/-- An allocation `a : Allocation N M` is a bipartite matching on `(A, J)` when it is feasible on
`(A, J)` and every agent receives at most one item. -/
@[expose] def IsMatchingOn (A : Finset N) (J : Finset M) (a : Allocation N M) : Prop :=
  IsFeasibleOn A J a ∧ ∀ i, (a.bundle i).card ≤ 1

/-- The empty allocation, assigning `∅` to every agent. -/
@[expose] def emptyAllocation : Allocation N M where
  bundle := fun _ => ∅
  disjoint := fun _ _ _ => Finset.disjoint_empty_left ∅

@[simp] theorem emptyAllocation_bundle (i : N) :
    (emptyAllocation (N := N) (M := M)).bundle i = ∅ :=
  rfl

theorem emptyAllocation_isFeasibleOn (A : Finset N) (J : Finset M) :
    IsFeasibleOn A J (emptyAllocation (N := N) (M := M)) :=
  ⟨fun _ _ => Finset.empty_subset J, fun _ _ => rfl⟩

theorem emptyAllocation_isMatchingOn (A : Finset N) (J : Finset M) :
    IsMatchingOn A J (emptyAllocation (N := N) (M := M)) :=
  ⟨emptyAllocation_isFeasibleOn A J, fun _ => by simp [emptyAllocation]⟩

/-- Restrict an allocation `a` to agents in `A'` and items in `J'`. -/
@[expose] def restrictAllocation [DecidableEq N] [DecidableEq M]
    (a : Allocation N M) (A' : Finset N) (J' : Finset M) : Allocation N M where
  bundle := fun i => if i ∈ A' then a.bundle i ∩ J' else ∅
  disjoint := by
    intro i₁ i₂ hne
    dsimp only [Function.onFun]
    split_ifs with h1 h2
    · exact (a.disjoint hne).mono Finset.inter_subset_left Finset.inter_subset_left
    · exact Finset.disjoint_empty_right _
    · exact Finset.disjoint_empty_left _
    · exact Finset.disjoint_empty_left _

@[simp] theorem restrictAllocation_bundle_of_mem [DecidableEq N] [DecidableEq M]
    (a : Allocation N M) {A' : Finset N} (J' : Finset M) {i : N} (hi : i ∈ A') :
    (restrictAllocation a A' J').bundle i = a.bundle i ∩ J' := by
  simp [restrictAllocation, hi]

@[simp] theorem restrictAllocation_bundle_of_notMem [DecidableEq N] [DecidableEq M]
    (a : Allocation N M) {A' : Finset N} (J' : Finset M) {i : N} (hi : i ∉ A') :
    (restrictAllocation a A' J').bundle i = ∅ := by
  simp [restrictAllocation, hi]

theorem restrictAllocation_isFeasibleOn [DecidableEq N] [DecidableEq M]
    (a : Allocation N M) (A' : Finset N) (J' : Finset M) :
    IsFeasibleOn A' J' (restrictAllocation a A' J') := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · simp [restrictAllocation, hi]
  · simp [restrictAllocation, hi]

theorem restrictAllocation_isMatchingOn [DecidableEq N] [DecidableEq M]
    {A : Finset N} {J : Finset M} {a : Allocation N M} (ha : IsMatchingOn A J a)
    (A' : Finset N) (J' : Finset M) :
    IsMatchingOn A' J' (restrictAllocation a A' J') := by
  refine ⟨restrictAllocation_isFeasibleOn a A' J', fun i => ?_⟩
  dsimp only [restrictAllocation]
  split_ifs
  · exact (Finset.card_le_card Finset.inter_subset_left).trans (ha.2 i)
  · simp

/-- Social welfare of allocation `a` restricted to agent set `A` under valuations `w`. -/
@[expose] def welfareOn (A : Finset N) (w : N → Finset M → ℝ) (a : Allocation N M) : ℝ :=
  ∑ i ∈ A, w i (a.bundle i)

theorem welfareOn_eq_sum (A : Finset N) (w : N → Finset M → ℝ) (a : Allocation N M) :
    welfareOn A w a = ∑ i ∈ A, w i (a.bundle i) :=
  rfl

theorem welfareOn_univ [Fintype N] (w : N → Finset M → ℝ) (a : Allocation N M) :
    welfareOn Finset.univ w a = welfare w a :=
  rfl

/-- An allocation `a` is optimal for `(A, w, J)` if it is feasible on `(A, J)` and maximizes
`welfareOn A w`. -/
@[expose] def IsOptimalAllocation (A : Finset N) (w : N → Finset M → ℝ) (J : Finset M)
    (a : Allocation N M) : Prop :=
  IsFeasibleOn A J a ∧ ∀ b : Allocation N M, IsFeasibleOn A J b →
    welfareOn A w b ≤ welfareOn A w a

/-- An allocation `a` is an optimal bipartite matching for `(A, w, J)` if it is a matching on
`(A, J)` and maximizes `welfareOn A w` over all matchings on `(A, J)`. -/
@[expose] def IsOptimalMatching (A : Finset N) (w : N → Finset M → ℝ) (J : Finset M)
    (a : Allocation N M) : Prop :=
  IsMatchingOn A J a ∧ ∀ b : Allocation N M, IsMatchingOn A J b →
    welfareOn A w b ≤ welfareOn A w a

private theorem finite_allocation [Finite N] [Finite M] : Finite (Allocation N M) := by
  have : Fintype N := Fintype.ofFinite N
  have : Fintype M := Fintype.ofFinite M
  have hinj : Function.Injective (fun a : Allocation N M => a.bundle) := by
    intro a b hab
    exact Allocation.ext hab
  exact Finite.of_injective _ hinj

/-- On finite agent and item sets, an optimal combinatorial allocation always exists. -/
theorem exists_isOptimalAllocation [Finite N] [Finite M]
    (A : Finset N) (w : N → Finset M → ℝ) (J : Finset M) :
    ∃ a : Allocation N M, IsOptimalAllocation A w J a := by
  have : Finite (Allocation N M) := finite_allocation
  let S : Set (Allocation N M) := { a | IsFeasibleOn A J a }
  have hfin : S.Finite := Set.toFinite S
  have hne : hfin.toFinset.Nonempty :=
    ⟨emptyAllocation, hfin.mem_toFinset.2 (emptyAllocation_isFeasibleOn A J)⟩
  obtain ⟨a, haS, hmax⟩ := Finset.exists_max_image hfin.toFinset (welfareOn A w) hne
  exact ⟨a, hfin.mem_toFinset.1 haS, fun b hb => hmax b (hfin.mem_toFinset.2 hb)⟩

/-- On finite agent and item sets, an optimal bipartite matching always exists. -/
theorem exists_isOptimalMatching [Finite N] [Finite M]
    (A : Finset N) (w : N → Finset M → ℝ) (J : Finset M) :
    ∃ a : Allocation N M, IsOptimalMatching A w J a := by
  have : Finite (Allocation N M) := finite_allocation
  let S : Set (Allocation N M) := { a | IsMatchingOn A J a }
  have hfin : S.Finite := Set.toFinite S
  have hne : hfin.toFinset.Nonempty :=
    ⟨emptyAllocation, hfin.mem_toFinset.2 (emptyAllocation_isMatchingOn A J)⟩
  obtain ⟨a, haS, hmax⟩ := Finset.exists_max_image hfin.toFinset (welfareOn A w) hne
  exact ⟨a, hfin.mem_toFinset.1 haS, fun b hb => hmax b (hfin.mem_toFinset.2 hb)⟩

/-- Optimal welfare `OPT(A, w; J)` over combinatorial allocations of items `J` to agents `A`
(`main.tex`, Section 2.3, line 358). -/
noncomputable def optWelfare [Finite N] [Finite M]
    (A : Finset N) (w : N → Finset M → ℝ) (J : Finset M) : ℝ :=
  welfareOn A w (exists_isOptimalAllocation A w J).choose

/-- Optimal welfare over bipartite matchings (at most one item per agent) on `(A, w, J)`. -/
noncomputable def optMatchingWelfare [Finite N] [Finite M]
    (A : Finset N) (w : N → Finset M → ℝ) (J : Finset M) : ℝ :=
  welfareOn A w (exists_isOptimalMatching A w J).choose

theorem welfareOn_le_optWelfare [Finite N] [Finite M]
    {A : Finset N} {w : N → Finset M → ℝ} {J : Finset M} {a : Allocation N M}
    (ha : IsFeasibleOn A J a) :
    welfareOn A w a ≤ optWelfare A w J :=
  (exists_isOptimalAllocation A w J).choose_spec.2 a ha

theorem optWelfare_eq_of_isOptimal [Finite N] [Finite M]
    {A : Finset N} {w : N → Finset M → ℝ} {J : Finset M} {a : Allocation N M}
    (ha : IsOptimalAllocation A w J a) :
    optWelfare A w J = welfareOn A w a :=
  le_antisymm (ha.2 _ (exists_isOptimalAllocation A w J).choose_spec.1)
    (welfareOn_le_optWelfare ha.1)

theorem welfareOn_le_optMatchingWelfare [Finite N] [Finite M]
    {A : Finset N} {w : N → Finset M → ℝ} {J : Finset M} {a : Allocation N M}
    (ha : IsMatchingOn A J a) :
    welfareOn A w a ≤ optMatchingWelfare A w J :=
  (exists_isOptimalMatching A w J).choose_spec.2 a ha

theorem optMatchingWelfare_eq_of_isOptimal [Finite N] [Finite M]
    {A : Finset N} {w : N → Finset M → ℝ} {J : Finset M} {a : Allocation N M}
    (ha : IsOptimalMatching A w J a) :
    optMatchingWelfare A w J = welfareOn A w a :=
  le_antisymm (ha.2 _ (exists_isOptimalMatching A w J).choose_spec.1)
    (welfareOn_le_optMatchingWelfare ha.1)

theorem optMatchingWelfare_le_optWelfare [Finite N] [Finite M]
    (A : Finset N) (w : N → Finset M → ℝ) (J : Finset M) :
    optMatchingWelfare A w J ≤ optWelfare A w J :=
  welfareOn_le_optWelfare (exists_isOptimalMatching A w J).choose_spec.1.1

/-- For unit-demand valuations, optimal combinatorial welfare equals optimal bipartite matching
welfare (`main.tex`, Section 4.1, line 573). -/
theorem optWelfare_eq_optMatchingWelfare_of_unitDemand [Finite N] [Finite M]
    (A : Finset N) {w : N → Finset M → ℝ} (J : Finset M)
    (hud : ∀ i ∈ A, IsUnitDemand (w i)) :
    optWelfare A w J = optMatchingWelfare A w J := by
  classical
  refine le_antisymm ?_ (optMatchingWelfare_le_optWelfare A w J)
  let a := (exists_isOptimalAllocation A w J).choose
  have ha : IsFeasibleOn A J a := (exists_isOptimalAllocation A w J).choose_spec.1
  have hpick : ∀ i : N, ∃ B : Finset M, B ⊆ a.bundle i ∧ B.card ≤ 1 ∧
      (i ∉ A → B = ∅) ∧ (i ∈ A → w i (a.bundle i) ≤ w i B) := by
    intro i
    by_cases hi : i ∈ A
    · rcases (a.bundle i).eq_empty_or_nonempty with hemp | hne
      · exact ⟨∅, by simp [hemp], by simp, fun _ => rfl, fun _ => by rw [hemp]⟩
      · rcases hud i hi with ⟨wt, hwt, hweq⟩
        obtain ⟨j, hj, hjeq⟩ := exists_mem_unitDemandValuation_eq hwt hne
        refine ⟨{j}, Finset.singleton_subset_iff.2 hj, by simp, fun h => (h hi).elim, fun _ => ?_⟩
        rw [hweq (a.bundle i), hweq {j}, hjeq, unitDemandValuation_singleton,
          max_eq_left (hwt j)]
    · exact ⟨∅, Finset.empty_subset _, by simp, fun _ => rfl, fun h => (hi h).elim⟩
  let b : Allocation N M :=
    { bundle := fun i => (hpick i).choose
      disjoint := fun i₁ i₂ hne =>
        (a.disjoint hne).mono (hpick i₁).choose_spec.1 (hpick i₂).choose_spec.1 }
  have hb : IsMatchingOn A J b := by
    refine ⟨⟨fun i hi => (hpick i).choose_spec.1.trans (ha.1 i hi),
      fun i hi => (hpick i).choose_spec.2.2.1 hi⟩,
      fun i => (hpick i).choose_spec.2.1⟩
  have hle : welfareOn A w a ≤ welfareOn A w b :=
    Finset.sum_le_sum fun i hi => (hpick i).choose_spec.2.2.2 hi
  exact hle.trans (welfareOn_le_optMatchingWelfare hb)

theorem optWelfare_mono_items [Finite N] [Finite M]
    (A : Finset N) (w : N → Finset M → ℝ) {J₁ J₂ : Finset M} (hJ : J₁ ⊆ J₂) :
    optWelfare A w J₁ ≤ optWelfare A w J₂ := by
  have ha := (exists_isOptimalAllocation A w J₁).choose_spec.1
  exact welfareOn_le_optWelfare ⟨fun i hi => (ha.1 i hi).trans hJ, ha.2⟩

theorem optWelfare_mono_agents [Finite N] [Finite M]
    {A₁ A₂ : Finset N} (hA : A₁ ⊆ A₂) {w : N → Finset M → ℝ}
    (hw0 : ∀ i ∈ A₂, 0 ≤ w i ∅) (J : Finset M) :
    optWelfare A₁ w J ≤ optWelfare A₂ w J := by
  classical
  have ha := (exists_isOptimalAllocation A₁ w J).choose_spec.1
  let a := (exists_isOptimalAllocation A₁ w J).choose
  have hfeas : IsFeasibleOn A₂ J a := by
    refine ⟨fun i hi => ?_, fun i hi => ha.2 i (fun h => hi (hA h))⟩
    by_cases hi1 : i ∈ A₁
    · exact ha.1 i hi1
    · rw [ha.2 i hi1]; exact Finset.empty_subset J
  have hsum : welfareOn A₁ w a ≤ welfareOn A₂ w a := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hA fun i hi2 hi1 => ?_
    rw [ha.2 i hi1]
    exact hw0 i hi2
  exact hsum.trans (welfareOn_le_optWelfare hfeas)

theorem optWelfare_congr_weights [Finite N] [Finite M]
    (A : Finset N) (J : Finset M) {w₁ w₂ : N → Finset M → ℝ}
    (h : ∀ i ∈ A, ∀ B ⊆ J, w₁ i B = w₂ i B) :
    optWelfare A w₁ J = optWelfare A w₂ J := by
  have hle : ∀ (u₁ u₂ : N → Finset M → ℝ),
      (∀ i ∈ A, ∀ B ⊆ J, u₁ i B = u₂ i B) → optWelfare A u₁ J ≤ optWelfare A u₂ J := by
    intro u₁ u₂ hu
    let a := (exists_isOptimalAllocation A u₁ J).choose
    have ha : IsFeasibleOn A J a := (exists_isOptimalAllocation A u₁ J).choose_spec.1
    have heq : welfareOn A u₁ a = welfareOn A u₂ a :=
      Finset.sum_congr rfl fun i hi => hu i hi (a.bundle i) (ha.1 i hi)
    change welfareOn A u₁ a ≤ optWelfare A u₂ J
    rw [heq]
    exact welfareOn_le_optWelfare ha
  exact le_antisymm (hle w₁ w₂ h) (hle w₂ w₁ fun i hi B hB => (h i hi B hB).symm)

theorem optMatchingWelfare_congr_weights [Finite N] [Finite M]
    (A : Finset N) (J : Finset M) {w₁ w₂ : N → Finset M → ℝ}
    (h : ∀ i ∈ A, ∀ B ⊆ J, w₁ i B = w₂ i B) :
    optMatchingWelfare A w₁ J = optMatchingWelfare A w₂ J := by
  have hle : ∀ (u₁ u₂ : N → Finset M → ℝ),
      (∀ i ∈ A, ∀ B ⊆ J, u₁ i B = u₂ i B) →
      optMatchingWelfare A u₁ J ≤ optMatchingWelfare A u₂ J := by
    intro u₁ u₂ hu
    let a := (exists_isOptimalMatching A u₁ J).choose
    have ha : IsMatchingOn A J a := (exists_isOptimalMatching A u₁ J).choose_spec.1
    have heq : welfareOn A u₁ a = welfareOn A u₂ a :=
      Finset.sum_congr rfl fun i hi => hu i hi (a.bundle i) (ha.1.1 i hi)
    change welfareOn A u₁ a ≤ optMatchingWelfare A u₂ J
    rw [heq]
    exact welfareOn_le_optMatchingWelfare ha
  exact le_antisymm (hle w₁ w₂ h) (hle w₂ w₁ fun i hi B hB => (h i hi B hB).symm)

/-- A deterministic optimal-allocation oracle selects an optimal allocation on `(A, J)`
given agent valuations `w` (`main.tex`, Algorithms 1 and 2). -/
abbrev IsOptimalOracle (N M : Type*) :=
  (A : Finset N) → (w : N → Finset M → ℝ) → (J : Finset M) → Allocation N M

/-- Soundness predicate for a deterministic optimal-allocation oracle: for every `(A, w, J)` it
returns an optimal allocation depending only on `w` on `A` and `J`. -/
@[expose] def IsValidOptOracle {N M : Type*} (oracle : IsOptimalOracle N M) : Prop :=
  ∀ (A : Finset N) (w : N → Finset M → ℝ) (J : Finset M),
    IsOptimalAllocation A w J (oracle A w J)

/-- Soundness predicate for a deterministic optimal-matching oracle (unit-demand bipartite
matching, `main.tex`, Section 4.2). -/
@[expose] def IsValidMatchingOracle {N M : Type*} (oracle : IsOptimalOracle N M) : Prop :=
  ∀ (A : Finset N) (w : N → Finset M → ℝ) (J : Finset M),
    IsOptimalMatching A w J (oracle A w J)

/-- Canonical noncomputable optimal-allocation oracle on finite sets. -/
noncomputable def canonicalOptOracle [Finite N] [Finite M] : IsOptimalOracle N M :=
  fun A w J => (exists_isOptimalAllocation A w J).choose

theorem canonicalOptOracle_valid [Finite N] [Finite M] :
    IsValidOptOracle (canonicalOptOracle (N := N) (M := M)) :=
  fun A w J => (exists_isOptimalAllocation A w J).choose_spec

/-- Canonical noncomputable optimal-matching oracle on finite sets. -/
noncomputable def canonicalMatchingOracle [Finite N] [Finite M] : IsOptimalOracle N M :=
  fun A w J => (exists_isOptimalMatching A w J).choose

theorem canonicalMatchingOracle_valid [Finite N] [Finite M] :
    IsValidMatchingOracle (canonicalMatchingOracle (N := N) (M := M)) :=
  fun A w J => (exists_isOptimalMatching A w J).choose_spec

/-- Interdependent valuation profile on `n` agents and `m` items (`main.tex`, Section 2):
each agent `i` has a valuation `v i X s` over bundles `X` and signal profiles `s`, together with
the standing monotonicity and nonnegativity assumptions from Section 2. -/
structure InterdependentInstance (N M : Type*) [Fintype N] [Fintype M] [DecidableEq N] where
  /-- Interdependent valuation function `v_i(X, s)` for each agent `i`. -/
  val : N → Finset M → (N → ℝ) → ℝ
  /-- True private signal profile `s`. -/
  signal : N → ℝ
  /-- All signals are nonnegative (`s_i ∈ ℝ≥0`). -/
  signal_nonneg : IsNonnegSignal signal
  /-- Every valuation is nonnegative on nonnegative signal profiles. -/
  val_nonneg : ∀ i, IsNonnegValuation (val i)
  /-- Every valuation is monotone over bundles of items. -/
  val_mono_bundle : ∀ i s, IsNonnegSignal s → Monotone (fun X => val i X s)
  /-- Every valuation is monotone over nonnegative signal profiles. -/
  val_mono_signal : ∀ i X, IsMonotoneOverSignals (val i X)

/-- Valuation profile evaluated using only signals from agent subset `A` (`v_i(·, s_A)`). -/
@[expose] def InterdependentInstance.valOn [Fintype N] [Fintype M] [DecidableEq N]
    (inst : InterdependentInstance N M) (A : Finset N) : N → Finset M → ℝ :=
  fun i X => inst.val i X (restrictSignal inst.signal A)

theorem InterdependentInstance.valOn_apply [Fintype N] [Fintype M] [DecidableEq N]
    (inst : InterdependentInstance N M) (A : Finset N) (i : N) (X : Finset M) :
    inst.valOn A i X = inst.val i X (restrictSignal inst.signal A) :=
  rfl

/-- Overall offline optimal social welfare `OPT := OPT([n])` (`main.tex`, line 360). -/
noncomputable def InterdependentInstance.opt [Fintype N] [Fintype M] [DecidableEq N]
    (inst : InterdependentInstance N M) : ℝ :=
  optWelfare Finset.univ (fun i X => inst.val i X inst.signal) Finset.univ

theorem InterdependentInstance.opt_eq [Fintype N] [Fintype M] [DecidableEq N]
    (inst : InterdependentInstance N M) :
    inst.opt = optWelfare Finset.univ (fun i X => inst.val i X inst.signal) Finset.univ := by
  rfl

theorem InterdependentInstance.valOn_univ [Fintype N] [Fintype M] [DecidableEq N]
    (inst : InterdependentInstance N M) :
    inst.valOn Finset.univ = fun i X => inst.val i X inst.signal := by
  funext i X
  simp [InterdependentInstance.valOn]

theorem InterdependentInstance.opt_nonneg [Fintype N] [Fintype M] [DecidableEq N]
    (inst : InterdependentInstance N M) : 0 ≤ inst.opt := by
  have h0 : 0 ≤ welfareOn Finset.univ (fun i X => inst.val i X inst.signal)
      (emptyAllocation (N := N) (M := M)) :=
    Finset.sum_nonneg fun i _ => inst.val_nonneg i ∅ inst.signal inst.signal_nonneg
  exact h0.trans (welfareOn_le_optWelfare (emptyAllocation_isFeasibleOn _ _))

end OptimalAllocation

end Papers.arxiv_2507_23500
