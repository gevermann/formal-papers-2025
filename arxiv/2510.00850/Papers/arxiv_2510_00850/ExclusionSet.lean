module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassaan Khalid, Bradley Sturt, "Assortment
   Optimization and the Sample Average Approximation", arXiv:2510.00850 (v1),
   https://arxiv.org/abs/2510.00850v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_00850.BendersPreliminaries

/-!
# The Exclusion Set Formulation

This module formalizes Section 3 and Appendix B of Hassaan Khalid and Bradley Sturt, *Assortment
Optimization and the Sample Average Approximation* (`arXiv:2510.00850v1`), under standard Lean
axioms:
1. **Step 1**: `extendAssortment`, `BinaryRealAssortment`, `RelaxedRealAssortment`,
   `prefRealProduct`, `IsReducedMisicYFeasible`, `misicYEquivReducedMisicY`.
2. **Step 2**: `prefixProductSet`, `prefixRealSet`, `IsPrefixInequalityConsistent`,
   `IsPrefixEqualityConsistent`, their equivalence, integer validity, `IsExtraMisicFeasibleOn`, and
   the `N = 3, K = 2` strict LP-tightness example (`100 < 225 / 2`).
3. **Step 3**: `exclusionSets`, `continuationPairs`, `pairProb`, `IsExclusionSetZFeasible`,
   `exclusionSetObjective`, `extraMisicYEquivExclusionSetZ`, `extraMisicEquivExclusionSet`, binary
   `max` characterization, and cardinality compactness bounds.
4. **Unit budget**: closed-form fiber optima, LP relaxation equivalence, and LP integrality.

## Main declarations
* `Papers.arxiv_2510_00850.IsReducedMisicYFeasible`,
  `Papers.arxiv_2510_00850.misicYEquivReducedMisicY`.
* `Papers.arxiv_2510_00850.isPrefixInequalityConsistent_iff_isPrefixEqualityConsistent`,
  `Papers.arxiv_2510_00850.tightnessExample_mip_optimal`,
  `Papers.arxiv_2510_00850.tightnessExample_lp_optimal`,
  `Papers.arxiv_2510_00850.tightnessExample_extra_lp_strictly_tighter`.
* `Papers.arxiv_2510_00850.IsExclusionSetZFeasible`,
  `Papers.arxiv_2510_00850.exclusionSetObjective`,
  `Papers.arxiv_2510_00850.extraMisicEquivExclusionSet`.
* `Papers.arxiv_2510_00850.unitBudget_lp_equivalence_and_integrality`.

## Source correspondence
* `\label{sec:exclusionset:step1}`, `\label{prob:misic_no_extra}`: `extendAssortment`,
  `prefRealProduct`, `IsReducedMisicYFeasible`, `reducedMisicObjective`,
  `misicY_eq_zero_of_gt_numPreferred`, `misicYEquivReducedMisicY`,
  `misicObjective_eq_reducedMisicObjective`.
* `\label{sec:exclusionset:step2}`, `\label{appx:proof:lem:inequality_to_equality}`:
  `prefixProductSet`,
  `prefixRealSet`, `isPrefixInequalityConsistent_iff_isPrefixEqualityConsistent`,
  `isPrefixEqualityConsistent_of_binary`, `IsExtraMisicFeasibleOn`, `extraMisic_mip_equiv`.
* `\label{appx:example:tighter_relaxation}`, `\label{claim:tightness_example:2}`:
  `tightnessExample_mip_optimal`, `tightnessExample_lp_optimal`,
  `tightnessExample_extra_lp_strictly_tighter`.
* `\label{sec:derivation:xset}`, `\label{sec:exclusion_set:comparison}`: `exclusionSets`,
  `continuationPairs`, `pairProb`, `IsExclusionSetZFeasible`, `exclusionSetObjective`,
  `extraMisicYEquivExclusionSetZ`, `extraMisicEquivExclusionSet`, `exclusionSetZ_eq_ite_of_binary`,
  `exclusionSetZ_diff_eq_one_iff_of_binary`, `card_exclusionSets_sub_one_le_card_continuationPairs`,
  `card_continuationPairs_le_sum_numPreferred`, `card_exclusionSets_le_two_pow`,
  `card_continuationPairs_le_mul_two_pow`.
* `\label{prop:integrality_budget_one}`,
  `\label{prob:misic_no_extra:cardinality_one_reform}`: `UnitBudgetAssortmentFamily`,
  `unitBudget_assortmentIndicator_iff`, `unitBudget_reducedMisic_fiber_max`,
  `unitBudget_exclusionSet_fiber_max`, `unitBudget_lp_equivalence_and_integrality`.

## Formalization Notes
None.
-/

@[expose] public section
namespace Papers.arxiv_2510_00850
open Finset

/-! ### 1. Step 1: Reduced MIP Formulation Without Post-Cutoff Variables -/

/-- Extends `x : Fin N → ℝ` to `Fin (N + 1) → ℝ` with `1` at `Fin.last N`. -/
def extendAssortment {N : ℕ} (x : Fin N → ℝ) : Fin (N + 1) → ℝ := Fin.snoc x 1
lemma extendAssortment_def {N : ℕ} (x : Fin N → ℝ) : extendAssortment x = Fin.snoc x 1 := rfl
@[simp, grind =] lemma extendAssortment_castSucc {N : ℕ} (x : Fin N → ℝ) (i : Fin N) :
    extendAssortment x i.castSucc = x i := by simp [extendAssortment_def]
@[simp, grind =] lemma extendAssortment_last {N : ℕ} (x : Fin N → ℝ) :
    extendAssortment x (Fin.last N) = 1 := by simp [extendAssortment_def]

/-- Set of binary decision vectors `{0, 1}^N` on the `N` real products. -/
def BinaryRealAssortment (N : ℕ) : Set (Fin N → ℝ) := {x | ∀ i : Fin N, x i = 0 ∨ x i = 1}
lemma binaryRealAssortment_def (N : ℕ) :
    BinaryRealAssortment N = {x | ∀ i : Fin N, x i = 0 ∨ x i = 1} := rfl
@[simp, grind =] lemma mem_binaryRealAssortment_iff {N : ℕ} {x : Fin N → ℝ} :
    x ∈ BinaryRealAssortment N ↔ ∀ i : Fin N, x i = 0 ∨ x i = 1 := .rfl

/-- Set of relaxed decision vectors `[0, 1]^N` on the `N` real products. -/
def RelaxedRealAssortment (N : ℕ) : Set (Fin N → ℝ) := {x | ∀ i : Fin N, 0 ≤ x i ∧ x i ≤ 1}
lemma relaxedRealAssortment_def (N : ℕ) :
    RelaxedRealAssortment N = {x | ∀ i : Fin N, 0 ≤ x i ∧ x i ≤ 1} := rfl
@[simp, grind =] lemma mem_relaxedRealAssortment_iff {N : ℕ} {x : Fin N → ℝ} :
    x ∈ RelaxedRealAssortment N ↔ ∀ i : Fin N, 0 ≤ x i ∧ x i ≤ 1 := .rfl

/-- Every binary real-product assortment vector lies in `RelaxedRealAssortment N`. -/
theorem binaryRealAssortment_subset_relaxedRealAssortment (N : ℕ) :
    BinaryRealAssortment N ⊆ RelaxedRealAssortment N :=
  fun x hx i ↦ by rcases hx i with h | h <;> simp [h]

/-- `extendAssortment x` lies in `BinaryAssortment N` iff `x ∈ BinaryRealAssortment N`. -/
@[grind =] theorem extendAssortment_mem_binaryAssortment_iff {N : ℕ} {x : Fin N → ℝ} :
    extendAssortment x ∈ BinaryAssortment N ↔ ∀ i : Fin N, x i = 0 ∨ x i = 1 := by
  rw [mem_binaryAssortment_iff]
  refine ⟨fun ⟨h, _⟩ i ↦ by simpa using h i.castSucc, fun h ↦ ⟨fun j ↦ ?_, by simp⟩⟩
  exact Fin.lastCases (Or.inr (by simp)) (fun i ↦ by simpa using h i) j

/-- `extendAssortment x` lies in `RelaxedAssortment N` iff `x ∈ RelaxedRealAssortment N`. -/
@[grind =] theorem extendAssortment_mem_relaxedAssortment_iff {N : ℕ} {x : Fin N → ℝ} :
    extendAssortment x ∈ RelaxedAssortment N ↔ ∀ i : Fin N, 0 ≤ x i ∧ x i ≤ 1 := by
  rw [mem_relaxedAssortment_iff]
  refine ⟨fun ⟨h, _⟩ i ↦ by simpa using h i.castSucc, fun h ↦ ⟨fun j ↦ ?_, by simp⟩⟩
  exact Fin.lastCases (by simp) (fun i ↦ by simpa using h i) j

/-- The `ℓ`-th preferred real product in `Fin N` for ranking `σk` (`ℓ : Fin (numPreferred σk)`). -/
def prefRealProduct {N : ℕ} (σk : Equiv.Perm (Fin (N + 1))) (ℓ : Fin (numPreferred σk)) : Fin N :=
  ⟨(prefProduct σk ℓ.castSucc).val,
    Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (prefProduct σk ℓ.castSucc).isLt)
      (Fin.val_ne_of_ne (prefProduct_castSucc_ne_last σk ℓ))⟩
lemma prefRealProduct_def {N : ℕ} (σk : Equiv.Perm (Fin (N + 1))) (ℓ : Fin (numPreferred σk)) :
    prefRealProduct σk ℓ = ⟨(prefProduct σk ℓ.castSucc).val,
      Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (prefProduct σk ℓ.castSucc).isLt)
        (Fin.val_ne_of_ne (prefProduct_castSucc_ne_last σk ℓ))⟩ := rfl
@[simp, grind =] lemma castSucc_prefRealProduct {N : ℕ} (σk : Equiv.Perm (Fin (N + 1)))
    (ℓ : Fin (numPreferred σk)) :
    (prefRealProduct σk ℓ).castSucc = prefProduct σk ℓ.castSucc := Fin.ext rfl
@[simp, grind =] lemma extendAssortment_prefProduct_castSucc {N : ℕ}
    (σk : Equiv.Perm (Fin (N + 1))) (x : Fin N → ℝ) (ℓ : Fin (numPreferred σk)) :
    extendAssortment x (prefProduct σk ℓ.castSucc) = x (prefRealProduct σk ℓ) := by
  rw [← castSucc_prefRealProduct, extendAssortment_castSucc]

/-- `prefRealProduct σk` is injective on `Fin (numPreferred σk)`. -/
theorem prefRealProduct_injective {N : ℕ} (σk : Equiv.Perm (Fin (N + 1))) :
    Function.Injective (prefRealProduct σk) := fun a b hab ↦ by
  have h := congrArg Fin.castSucc hab
  rw [castSucc_prefRealProduct, castSucc_prefRealProduct] at h
  exact Fin.castSucc_injective _ (prefProduct_injective σk h)

/-- Per-ranking reduced MIP/LP feasibility after eliminating post-cutoff variables. -/
def IsReducedMisicYFeasible {N : ℕ} (σk : Equiv.Perm (Fin (N + 1))) (x : Fin N → ℝ)
    (yk : Fin (numPreferred σk) → ℝ) : Prop :=
  (∑ ℓ, yk ℓ ≤ 1) ∧ (∀ ℓ, x (prefRealProduct σk ℓ) ≤ ∑ ℓ' ∈ Iic ℓ, yk ℓ') ∧
    (∀ ℓ, 0 ≤ yk ℓ ∧ yk ℓ ≤ x (prefRealProduct σk ℓ))
lemma isReducedMisicYFeasible_def {N : ℕ} (σk : Equiv.Perm (Fin (N + 1))) (x : Fin N → ℝ)
    (yk : Fin (numPreferred σk) → ℝ) : IsReducedMisicYFeasible σk x yk =
      ((∑ ℓ, yk ℓ ≤ 1) ∧ (∀ ℓ, x (prefRealProduct σk ℓ) ≤ ∑ ℓ' ∈ Iic ℓ, yk ℓ') ∧
        (∀ ℓ, 0 ≤ yk ℓ ∧ yk ℓ ≤ x (prefRealProduct σk ℓ))) := rfl
@[simp, grind =] lemma isReducedMisicYFeasible_iff {N : ℕ} {σk : Equiv.Perm (Fin (N + 1))}
    {x : Fin N → ℝ} {yk : Fin (numPreferred σk) → ℝ} : IsReducedMisicYFeasible σk x yk ↔
      (∑ ℓ, yk ℓ ≤ 1) ∧ (∀ ℓ, x (prefRealProduct σk ℓ) ≤ ∑ ℓ' ∈ Iic ℓ, yk ℓ') ∧
        (∀ ℓ, 0 ≤ yk ℓ ∧ yk ℓ ≤ x (prefRealProduct σk ℓ)) := .rfl

/-- Reformulation of `IsReducedMisicYFeasible` via `extendAssortment x` and `prefProduct`. -/
theorem isReducedMisicYFeasible_iff_extendAssortment {N : ℕ} (σk : Equiv.Perm (Fin (N + 1)))
    (x : Fin N → ℝ) (yk : Fin (numPreferred σk) → ℝ) : IsReducedMisicYFeasible σk x yk ↔
      (∑ ℓ, yk ℓ ≤ 1) ∧
        (∀ ℓ, extendAssortment x (prefProduct σk ℓ.castSucc) ≤ ∑ ℓ' ∈ Iic ℓ, yk ℓ') ∧
        (∀ ℓ, 0 ≤ yk ℓ ∧ yk ℓ ≤ extendAssortment x (prefProduct σk ℓ.castSucc)) := by
  simp [isReducedMisicYFeasible_iff]

/-- Reduced Mišić feasibility parameterized over an assortment domain `X : Set (Fin N → ℝ)`. -/
def IsReducedMisicFeasibleOn {N K : ℕ} (σ : Fin K → Equiv.Perm (Fin (N + 1)))
    (X : Set (Fin N → ℝ)) (x : Fin N → ℝ) (y : ∀ k, Fin (numPreferred (σ k)) → ℝ) : Prop :=
  x ∈ X ∧ ∀ k, IsReducedMisicYFeasible (σ k) x (y k)
lemma isReducedMisicFeasibleOn_def {N K : ℕ} (σ : Fin K → Equiv.Perm (Fin (N + 1)))
    (X : Set (Fin N → ℝ)) (x : Fin N → ℝ) (y : ∀ k, Fin (numPreferred (σ k)) → ℝ) :
    IsReducedMisicFeasibleOn σ X x y = (x ∈ X ∧ ∀ k, IsReducedMisicYFeasible (σ k) x (y k)) := rfl
@[simp, grind =] lemma isReducedMisicFeasibleOn_iff {N K : ℕ} {σ : Fin K → Equiv.Perm (Fin (N + 1))}
    {X : Set (Fin N → ℝ)} {x : Fin N → ℝ} {y : ∀ k, Fin (numPreferred (σ k)) → ℝ} :
    IsReducedMisicFeasibleOn σ X x y ↔ x ∈ X ∧ ∀ k, IsReducedMisicYFeasible (σ k) x (y k) := .rfl

/-- Reduced Mišić MIP feasibility over `BinaryRealAssortment N`. -/
def IsReducedMisicFeasible {N K : ℕ} (σ : Fin K → Equiv.Perm (Fin (N + 1)))
    (x : Fin N → ℝ) (y : ∀ k, Fin (numPreferred (σ k)) → ℝ) : Prop :=
  IsReducedMisicFeasibleOn σ (BinaryRealAssortment N) x y
lemma isReducedMisicFeasible_def {N K : ℕ} (σ : Fin K → Equiv.Perm (Fin (N + 1)))
    (x : Fin N → ℝ) (y : ∀ k, Fin (numPreferred (σ k)) → ℝ) :
    IsReducedMisicFeasible σ x y = IsReducedMisicFeasibleOn σ (BinaryRealAssortment N) x y := rfl
@[simp, grind =] lemma isReducedMisicFeasible_iff {N K : ℕ} {σ : Fin K → Equiv.Perm (Fin (N + 1))}
    {x : Fin N → ℝ} {y : ∀ k, Fin (numPreferred (σ k)) → ℝ} : IsReducedMisicFeasible σ x y ↔
      (∀ i, x i = 0 ∨ x i = 1) ∧ ∀ k, IsReducedMisicYFeasible (σ k) x (y k) := .rfl

/-- Reduced Mišić LP relaxation feasibility over `RelaxedRealAssortment N`. -/
def IsReducedMisicLPFeasible {N K : ℕ} (σ : Fin K → Equiv.Perm (Fin (N + 1)))
    (x : Fin N → ℝ) (y : ∀ k, Fin (numPreferred (σ k)) → ℝ) : Prop :=
  IsReducedMisicFeasibleOn σ (RelaxedRealAssortment N) x y
lemma isReducedMisicLPFeasible_def {N K : ℕ} (σ : Fin K → Equiv.Perm (Fin (N + 1)))
    (x : Fin N → ℝ) (y : ∀ k, Fin (numPreferred (σ k)) → ℝ) :
    IsReducedMisicLPFeasible σ x y = IsReducedMisicFeasibleOn σ (RelaxedRealAssortment N) x y := rfl
@[simp, grind =] lemma isReducedMisicLPFeasible_iff {N K : ℕ} {σ : Fin K → Equiv.Perm (Fin (N + 1))}
    {x : Fin N → ℝ} {y : ∀ k, Fin (numPreferred (σ k)) → ℝ} : IsReducedMisicLPFeasible σ x y ↔
      (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ ∀ k, IsReducedMisicYFeasible (σ k) x (y k) := .rfl

/-- Objective function of the reduced Mišić formulation summing over preferred real products. -/
def reducedMisicObjective {N K : ℕ} (r : Fin (N + 1) → ℝ)
    (σ : Fin K → Equiv.Perm (Fin (N + 1))) (lam : Fin K → ℝ)
    (y : ∀ k, Fin (numPreferred (σ k)) → ℝ) : ℝ :=
  ∑ k, ∑ ℓ, r (prefProduct (σ k) ℓ.castSucc) * y k ℓ * lam k
lemma reducedMisicObjective_def {N K : ℕ} (r : Fin (N + 1) → ℝ)
    (σ : Fin K → Equiv.Perm (Fin (N + 1))) (lam : Fin K → ℝ)
    (y : ∀ k, Fin (numPreferred (σ k)) → ℝ) : reducedMisicObjective r σ lam y =
      ∑ k, ∑ ℓ, r (prefProduct (σ k) ℓ.castSucc) * y k ℓ * lam k := rfl
@[simp, grind =] lemma reducedMisicObjective_apply {N K : ℕ} (r : Fin (N + 1) → ℝ)
    (σ : Fin K → Equiv.Perm (Fin (N + 1))) (lam : Fin K → ℝ)
    (y : ∀ k, Fin (numPreferred (σ k)) → ℝ) : reducedMisicObjective r σ lam y =
      ∑ k, ∑ ℓ, r (prefProduct (σ k) ℓ.castSucc) * y k ℓ * lam k := rfl

private def prefIndexEmb {N : ℕ} (σk : Equiv.Perm (Fin (N + 1))) :
    Fin (numPreferred σk) ↪ Fin (N + 1) :=
  ⟨fun m ↦ ⟨m.val, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le m.isLt (numPreferred_le σk))⟩,
    fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
@[simp] private lemma prefIndexEmb_apply {N : ℕ} (σk : Equiv.Perm (Fin (N + 1)))
    (m : Fin (numPreferred σk)) : prefIndexEmb σk m =
      ⟨m.val, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le m.isLt (numPreferred_le σk))⟩ := rfl
private lemma map_prefIndexEmb_univ {N : ℕ} (σk : Equiv.Perm (Fin (N + 1))) :
    univ.map (prefIndexEmb σk) =
      Iio ⟨numPreferred σk, Nat.lt_succ_of_le (numPreferred_le σk)⟩ := by
  ext m; simp only [mem_map, mem_univ, true_and, mem_Iio, Fin.lt_def, prefIndexEmb_apply]
  exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ a.isLt, fun hm ↦ ⟨⟨m.val, hm⟩, Fin.ext rfl⟩⟩
private lemma map_prefIndexEmb_Iic {N : ℕ} (σk : Equiv.Perm (Fin (N + 1)))
    (ℓ : Fin (numPreferred σk)) :
    (Iic ℓ).map (prefIndexEmb σk) = Iic (prefIndexEmb σk ℓ) := by
  ext m; simp only [mem_map, mem_Iic, Fin.le_def, prefIndexEmb_apply]
  exact ⟨fun ⟨a, ha, hEq⟩ ↦ hEq ▸ ha,
    fun hm ↦ ⟨⟨m.val, Nat.lt_of_le_of_lt hm ℓ.isLt⟩, hm, Fin.ext rfl⟩⟩

private lemma sum_univ_split_at {N : ℕ} (ℓ₀ : Fin (N + 1)) (f : Fin (N + 1) → ℝ) :
    ∑ ℓ : Fin (N + 1), f ℓ = (∑ ℓ ∈ Iio ℓ₀, f ℓ) + f ℓ₀ + ∑ ℓ ∈ Ioi ℓ₀, f ℓ := by
  have h1 : (univ : Finset (Fin (N + 1))) = Iic ℓ₀ ∪ Ioi ℓ₀ := by ext m; simp [le_or_gt]
  have hd : Disjoint (Iic ℓ₀) (Ioi ℓ₀) :=
    disjoint_left.mpr fun m a b ↦ not_lt_of_ge (mem_Iic.mp a) (mem_Ioi.mp b)
  have h2 : Iic ℓ₀ = insert ℓ₀ (Iio ℓ₀) := by ext m; simp [le_iff_eq_or_lt]
  rw [h1, sum_union hd, h2, sum_insert (by simp)]; ring

/-- Restricts a full Mišić vector `yk : Fin (N + 1) → ℝ` to the `numPreferred σk` preferred
positions. -/
def restrictMisicY {N : ℕ} (σk : Equiv.Perm (Fin (N + 1))) (yk : Fin (N + 1) → ℝ)
    (ℓ : Fin (numPreferred σk)) : ℝ :=
  yk ⟨ℓ.val, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le ℓ.isLt (numPreferred_le σk))⟩
lemma restrictMisicY_def {N : ℕ} (σk : Equiv.Perm (Fin (N + 1))) (yk : Fin (N + 1) → ℝ)
    (ℓ : Fin (numPreferred σk)) :
    restrictMisicY σk yk ℓ =
      yk ⟨ℓ.val, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le ℓ.isLt (numPreferred_le σk))⟩ := rfl
@[simp, grind =] lemma restrictMisicY_apply {N : ℕ} (σk : Equiv.Perm (Fin (N + 1)))
    (yk : Fin (N + 1) → ℝ) (ℓ : Fin (numPreferred σk)) :
    restrictMisicY σk yk ℓ =
      yk ⟨ℓ.val, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le ℓ.isLt (numPreferred_le σk))⟩ := rfl

/-- Lifts `yk : Fin (numPreferred σk) → ℝ` to `Fin (N + 1) → ℝ` with residual weight at
`numPreferred σk` and `0` beyond `numPreferred σk`. -/
def liftReducedMisicY {N : ℕ} (σk : Equiv.Perm (Fin (N + 1)))
    (yk : Fin (numPreferred σk) → ℝ) (ℓ : Fin (N + 1)) : ℝ :=
  if hlt : ℓ.val < numPreferred σk then yk ⟨ℓ.val, hlt⟩
  else if ℓ.val = numPreferred σk then 1 - ∑ m : Fin (numPreferred σk), yk m else 0
lemma liftReducedMisicY_def {N : ℕ} (σk : Equiv.Perm (Fin (N + 1)))
    (yk : Fin (numPreferred σk) → ℝ) (ℓ : Fin (N + 1)) :
    liftReducedMisicY σk yk ℓ =
      if hlt : ℓ.val < numPreferred σk then yk ⟨ℓ.val, hlt⟩
      else if ℓ.val = numPreferred σk then 1 - ∑ m : Fin (numPreferred σk), yk m else 0 := rfl

@[simp] lemma restrictMisicY_liftReducedMisicY {N : ℕ} (σk : Equiv.Perm (Fin (N + 1)))
    (yk : Fin (numPreferred σk) → ℝ) :
    restrictMisicY σk (liftReducedMisicY σk yk) = yk := by
  ext ℓ; simp [liftReducedMisicY_def, ℓ.isLt]

/-- Whenever `x (Fin.last N) = 1`, any `yk` satisfying `IsMisicYFeasible σk x yk` vanishes at
every sorted index strictly after the no-purchase option (`numPreferred σk + 1 ≤ ℓ.val`). -/
theorem misicY_eq_zero_of_gt_numPreferred {N : ℕ} {σk : Equiv.Perm (Fin (N + 1))}
    {x yk : Fin (N + 1) → ℝ} (hx_last : x (Fin.last N) = 1) (hyk : IsMisicYFeasible σk x yk)
    {ℓ : Fin (N + 1)} (hℓ : numPreferred σk + 1 ≤ ℓ.val) :
    yk ℓ = 0 := by
  obtain ⟨hsum, hpush, hbd⟩ := isMisicYFeasible_iff.mp hyk
  let ℓ₀ : Fin (N + 1) := ⟨numPreferred σk, Nat.lt_succ_of_le (numPreferred_le σk)⟩
  have htail := (pushup_iff_tail_le_one_sub_of_sum_eq_one σk x hsum).mp hpush ℓ₀
  rw [show sortedProduct σk ℓ₀ = Fin.last N from sortedProduct_numPreferred σk,
    hx_last, sub_self] at htail
  have hnonneg : ∀ m ∈ Ioi ℓ₀, 0 ≤ yk m := fun m _ ↦ (hbd m).1
  exact (sum_eq_zero_iff_of_nonneg hnonneg).mp (le_antisymm htail (sum_nonneg hnonneg)) ℓ
    (mem_Ioi.mpr hℓ)

/-- Whenever `x (Fin.last N) = 1`, any `yk` satisfying `IsMisicYFeasible σk x yk` assigns
`1 - ∑ m, restrictMisicY σk yk m` to `numPreferred σk`. -/
theorem misicY_numPreferred_eq {N : ℕ} {σk : Equiv.Perm (Fin (N + 1))}
    {x yk : Fin (N + 1) → ℝ} (hx_last : x (Fin.last N) = 1) (hyk : IsMisicYFeasible σk x yk) :
    yk ⟨numPreferred σk, Nat.lt_succ_of_le (numPreferred_le σk)⟩ =
      1 - ∑ m : Fin (numPreferred σk), restrictMisicY σk yk m := by
  have hsum := (isMisicYFeasible_iff.mp hyk).1
  let ℓ₀ : Fin (N + 1) := ⟨numPreferred σk, Nat.lt_succ_of_le (numPreferred_le σk)⟩
  have hIio : ∑ ℓ ∈ Iio ℓ₀, yk ℓ = ∑ m : Fin (numPreferred σk), restrictMisicY σk yk m := by
    rw [← map_prefIndexEmb_univ σk, sum_map]; rfl
  have hIoi : ∑ ℓ ∈ Ioi ℓ₀, yk ℓ = 0 :=
    sum_eq_zero fun ℓ hℓ ↦ misicY_eq_zero_of_gt_numPreferred hx_last hyk (mem_Ioi.mp hℓ)
  rw [sum_univ_split_at ℓ₀, hIio, hIoi, add_zero] at hsum; linarith

/-- Reconstructs `yk` from `restrictMisicY σk yk` when `x (Fin.last N) = 1`. -/
theorem liftReducedMisicY_restrictMisicY {N : ℕ} {σk : Equiv.Perm (Fin (N + 1))}
    {x yk : Fin (N + 1) → ℝ} (hx_last : x (Fin.last N) = 1) (hyk : IsMisicYFeasible σk x yk) :
    liftReducedMisicY σk (restrictMisicY σk yk) = yk := by
  ext ℓ; rw [liftReducedMisicY_def]; split_ifs with hlt hEq
  · rfl
  · rw [show ℓ = ⟨numPreferred σk, Nat.lt_succ_of_le (numPreferred_le σk)⟩ from Fin.ext hEq,
      misicY_numPreferred_eq hx_last hyk]
  · exact (misicY_eq_zero_of_gt_numPreferred hx_last hyk (by omega)).symm

private lemma sum_Iic_restrictMisicY {N : ℕ} (σk : Equiv.Perm (Fin (N + 1)))
    (yk : Fin (N + 1) → ℝ) (ℓ : Fin (numPreferred σk)) :
    ∑ ℓ' ∈ Iic ℓ, restrictMisicY σk yk ℓ' = ∑ m ∈ Iic (prefIndexEmb σk ℓ), yk m := by
  rw [← map_prefIndexEmb_Iic σk ℓ, sum_map]; rfl

/-- Restricting any full Mišić feasible `yk` over `extendAssortment x` is reduced-feasible. -/
theorem isReducedMisicYFeasible_restrictMisicY {N : ℕ} (σk : Equiv.Perm (Fin (N + 1)))
    (x : Fin N → ℝ) {yk : Fin (N + 1) → ℝ} (hyk : IsMisicYFeasible σk (extendAssortment x) yk) :
    IsReducedMisicYFeasible σk x (restrictMisicY σk yk) := by
  have hlast_eq := misicY_numPreferred_eq (extendAssortment_last x) hyk
  obtain ⟨_, hpush, hbd⟩ := isMisicYFeasible_iff.mp hyk
  rw [isReducedMisicYFeasible_iff_extendAssortment]
  refine ⟨by have := (hbd ⟨numPreferred σk, Nat.lt_succ_of_le (numPreferred_le σk)⟩).1; linarith,
    fun ℓ ↦ ?_, fun ℓ ↦ by simpa [prefProduct_def] using hbd (prefIndexEmb σk ℓ)⟩
  rw [sum_Iic_restrictMisicY]; simpa [prefProduct_def] using hpush (prefIndexEmb σk ℓ)

/-- Lifting any feasible reduced vector `yk` over `x ∈ RelaxedRealAssortment N` is full-feasible. -/
theorem isMisicYFeasible_liftReducedMisicY {N : ℕ} (σk : Equiv.Perm (Fin (N + 1)))
    {x : Fin N → ℝ} (hx : x ∈ RelaxedRealAssortment N)
    {yk : Fin (numPreferred σk) → ℝ} (hyk : IsReducedMisicYFeasible σk x yk) :
    IsMisicYFeasible σk (extendAssortment x) (liftReducedMisicY σk yk) := by
  obtain ⟨hsum_le, hpush, hbd⟩ := (isReducedMisicYFeasible_iff_extendAssortment σk x yk).mp hyk
  let ℓ₀ : Fin (N + 1) := ⟨numPreferred σk, Nat.lt_succ_of_le (numPreferred_le σk)⟩
  have hIio_sum : ∑ m ∈ Iio ℓ₀, liftReducedMisicY σk yk m = ∑ m : Fin (numPreferred σk), yk m := by
    rw [← map_prefIndexEmb_univ σk, sum_map]
    exact sum_congr rfl fun m _ ↦ by simp [liftReducedMisicY_def, m.isLt]
  have hIic_ge : ∀ (ℓ : Fin (N + 1)), ℓ₀ ≤ ℓ → ∑ m ∈ Iic ℓ, liftReducedMisicY σk yk m = 1 :=
    fun ℓ hge ↦ by
      have hp1 : Iic ℓ = Iic ℓ₀ ∪ (Iic ℓ).filter (fun m ↦ ℓ₀ < m) := by
        ext m; simp only [mem_Iic, mem_union, mem_filter]
        exact ⟨fun hm ↦ (le_or_gt m ℓ₀).imp id (fun hgt ↦ ⟨hm, hgt⟩),
          fun h ↦ h.elim (fun hle ↦ hle.trans hge) And.left⟩
      have hd1 : Disjoint (Iic ℓ₀) ((Iic ℓ).filter (fun m ↦ ℓ₀ < m)) :=
        disjoint_left.mpr fun m a b ↦ not_lt_of_ge (mem_Iic.mp a) (mem_filter.mp b).2
      have hp2 : Iic ℓ₀ = insert ℓ₀ (Iio ℓ₀) := by ext m; simp [le_iff_eq_or_lt]
      have hz : ∑ m ∈ (Iic ℓ).filter (fun m ↦ ℓ₀ < m), liftReducedMisicY σk yk m = 0 :=
        sum_eq_zero fun m hm ↦ by
          have hgt : numPreferred σk < m.val := (mem_filter.mp hm).2
          simp [liftReducedMisicY_def, Nat.not_lt.mpr hgt.le, hgt.ne']
      rw [hp1, sum_union hd1, hp2, sum_insert (by simp), hIio_sum, hz]
      simp [liftReducedMisicY_def, ℓ₀]
  rw [isMisicYFeasible_iff]
  refine ⟨?_, fun ℓ ↦ ?_, fun ℓ ↦ ?_⟩
  · rw [show (univ : Finset (Fin (N + 1))) = Iic (Fin.last N) by ext m; simp [Fin.le_last],
      hIic_ge (Fin.last N) (Fin.le_last ℓ₀)]
  · by_cases hlt : ℓ.val < numPreferred σk
    · let ℓ' : Fin (numPreferred σk) := ⟨ℓ.val, hlt⟩
      have h1 := hpush ℓ'
      have h2 := sum_Iic_restrictMisicY σk (liftReducedMisicY σk yk) ℓ'
      rw [restrictMisicY_liftReducedMisicY, show prefIndexEmb σk ℓ' = ℓ from Fin.ext rfl] at h2
      rwa [show prefProduct σk ℓ'.castSucc = sortedProduct σk ℓ by simp [prefProduct_def, ℓ'],
        h2] at h1
    · rw [hIic_ge ℓ (Nat.not_lt.mp hlt)]
      exact ((extendAssortment_mem_relaxedAssortment_iff.mpr hx).1 (sortedProduct σk ℓ)).2
  · rw [liftReducedMisicY_def]; split_ifs with hlt hEq
    · rw [← show prefProduct σk (⟨ℓ.val, hlt⟩ : Fin (numPreferred σk)).castSucc =
        sortedProduct σk ℓ by simp [prefProduct_def]]
      exact hbd ⟨ℓ.val, hlt⟩
    · rw [show ℓ = ℓ₀ from Fin.ext hEq,
        show sortedProduct σk ℓ₀ = Fin.last N from sortedProduct_numPreferred σk,
        extendAssortment_last]
      have := sum_nonneg fun m (_ : m ∈ univ) ↦ (hbd m).1
      exact ⟨by linarith, by linarith⟩
    · exact ⟨le_rfl,
        ((extendAssortment_mem_relaxedAssortment_iff.mpr hx).1 (sortedProduct σk ℓ)).1⟩

/-- **Step 1 fiber equivalence**: explicit bijection between full Mišić feasible `yk` (over
`extendAssortment x`) and reduced Mišić feasible `yk` (over `x ∈ RelaxedRealAssortment N`). -/
def misicYEquivReducedMisicY {N : ℕ} (σk : Equiv.Perm (Fin (N + 1)))
    {x : Fin N → ℝ} (hx : x ∈ RelaxedRealAssortment N) :
    {yk : Fin (N + 1) → ℝ // IsMisicYFeasible σk (extendAssortment x) yk} ≃
      {yk : Fin (numPreferred σk) → ℝ // IsReducedMisicYFeasible σk x yk} where
  toFun yk := ⟨restrictMisicY σk yk.1, isReducedMisicYFeasible_restrictMisicY σk x yk.2⟩
  invFun yk := ⟨liftReducedMisicY σk yk.1, isMisicYFeasible_liftReducedMisicY σk hx yk.2⟩
  left_inv yk := Subtype.ext (liftReducedMisicY_restrictMisicY (extendAssortment_last x) yk.2)
  right_inv yk := Subtype.ext (restrictMisicY_liftReducedMisicY σk yk.1)

/-- When `r (Fin.last N) = 0`, the full Mišić objective equals the reduced objective on
`restrictMisicY`. -/
theorem misicObjective_eq_reducedMisicObjective {N K : ℕ} {r : Fin (N + 1) → ℝ}
    (hr0 : r (Fin.last N) = 0) (σ : Fin K → Equiv.Perm (Fin (N + 1))) (lam : Fin K → ℝ)
    {x : Fin N → ℝ} {y : Fin K → Fin (N + 1) → ℝ}
    (hy : ∀ k : Fin K, IsMisicYFeasible (σ k) (extendAssortment x) (y k)) :
    misicObjective r σ lam y =
      reducedMisicObjective r σ lam (fun k ↦ restrictMisicY (σ k) (y k)) := by
  rw [misicObjective_def, reducedMisicObjective_def]
  refine sum_congr rfl fun k _ ↦ ?_
  let ℓ₀ : Fin (N + 1) := ⟨numPreferred (σ k), Nat.lt_succ_of_le (numPreferred_le (σ k))⟩
  rw [sum_univ_split_at ℓ₀]
  have h0 : r (sortedProduct (σ k) ℓ₀) * y k ℓ₀ * lam k = 0 := by
    rw [show sortedProduct (σ k) ℓ₀ = Fin.last N from sortedProduct_numPreferred (σ k), hr0]; ring
  have hIoi : ∑ ℓ ∈ Ioi ℓ₀, r (sortedProduct (σ k) ℓ) * y k ℓ * lam k = 0 :=
    sum_eq_zero fun ℓ hℓ ↦ by
      rw [misicY_eq_zero_of_gt_numPreferred (extendAssortment_last x) (hy k) (mem_Ioi.mp hℓ)]; ring
  rw [h0, add_zero, hIoi, add_zero, ← map_prefIndexEmb_univ (σ k), sum_map]
  exact sum_congr rfl fun ℓ _ ↦ by simp [prefProduct_def]

/-- Lifting reduced-feasible `y` via `liftReducedMisicY` preserves the objective when
`r (Fin.last N) = 0`. -/
theorem misicObjective_liftReducedMisicY {N K : ℕ} {r : Fin (N + 1) → ℝ}
    (hr0 : r (Fin.last N) = 0) (σ : Fin K → Equiv.Perm (Fin (N + 1))) (lam : Fin K → ℝ)
    {x : Fin N → ℝ} (hx : x ∈ RelaxedRealAssortment N)
    {y : ∀ k : Fin K, Fin (numPreferred (σ k)) → ℝ}
    (hy : ∀ k : Fin K, IsReducedMisicYFeasible (σ k) x (y k)) :
    misicObjective r σ lam (fun k ↦ liftReducedMisicY (σ k) (y k)) =
      reducedMisicObjective r σ lam y := by
  rw [misicObjective_eq_reducedMisicObjective hr0 σ lam
    (fun k ↦ isMisicYFeasible_liftReducedMisicY (σ k) hx (hy k))]
  simp only [restrictMisicY_liftReducedMisicY]

/-- Prefix-sum closed form on binary assortments `x ∈ BinaryRealAssortment N`. -/
theorem sum_filter_lt_eq_ite_of_binary {N : ℕ} {σk : Equiv.Perm (Fin (N + 1))}
    {x : Fin N → ℝ} (hx : x ∈ BinaryRealAssortment N)
    {yk : Fin (numPreferred σk) → ℝ} (hyk : IsReducedMisicYFeasible σk x yk)
    (L : ℕ) [Decidable (∃ ℓ : Fin (numPreferred σk), ℓ.val < L ∧ x (prefRealProduct σk ℓ) = 1)] :
    (∑ ℓ ∈ univ.filter (fun ℓ : Fin (numPreferred σk) ↦ ℓ.val < L), yk ℓ) =
      if ∃ ℓ : Fin (numPreferred σk), ℓ.val < L ∧ x (prefRealProduct σk ℓ) = 1 then 1 else 0 := by
  obtain ⟨hsum_le, hpush, hbd⟩ := isReducedMisicYFeasible_iff.mp hyk
  split_ifs with hex
  · obtain ⟨ℓ₀, hℓ₀_lt, hx1⟩ := hex
    have hsub : Iic ℓ₀ ⊆ univ.filter (fun ℓ : Fin (numPreferred σk) ↦ ℓ.val < L) :=
      fun m hm ↦ mem_filter.mpr ⟨mem_univ m,
        Nat.lt_of_le_of_lt (Fin.le_def.mp (mem_Iic.mp hm)) hℓ₀_lt⟩
    have hge1 : 1 ≤ ∑ ℓ ∈ univ.filter (fun ℓ : Fin (numPreferred σk) ↦ ℓ.val < L), yk ℓ :=
      (hx1.symm.trans_le (hpush ℓ₀)).trans
        (sum_le_sum_of_subset_of_nonneg hsub fun m _ _ ↦ (hbd m).1)
    have hle1 : ∑ ℓ ∈ univ.filter (fun ℓ : Fin (numPreferred σk) ↦ ℓ.val < L), yk ℓ ≤ 1 :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun m _ _ ↦ (hbd m).1).trans hsum_le
    linarith
  · push Not at hex
    refine sum_eq_zero fun ℓ hℓ ↦ ?_
    have hx0 := (hx (prefRealProduct σk ℓ)).resolve_right (hex ℓ (mem_filter.mp hℓ).2)
    exact le_antisymm ((hbd ℓ).2.trans_eq hx0) (hbd ℓ).1

/-! ### 2. Step 2: Prefix-Collision Inequalities and Equalities -/

/-- Set of the `L` most preferred products in `Fin (N + 1)` under ranking `σk`. -/
def prefixProductSet {N : ℕ} (σk : Equiv.Perm (Fin (N + 1))) (L : ℕ) : Finset (Fin (N + 1)) :=
  (univ.filter fun ℓ : Fin (N + 1) ↦ ℓ.val < L).image (sortedProduct σk)
lemma prefixProductSet_def {N : ℕ} (σk : Equiv.Perm (Fin (N + 1))) (L : ℕ) :
    prefixProductSet σk L =
      (univ.filter fun ℓ : Fin (N + 1) ↦ ℓ.val < L).image (sortedProduct σk) := rfl
@[simp, grind =] lemma mem_prefixProductSet_iff {N : ℕ} {σk : Equiv.Perm (Fin (N + 1))} {L : ℕ}
    {j : Fin (N + 1)} : j ∈ prefixProductSet σk L ↔ (σk j).val < L := by
  rw [prefixProductSet_def, mem_image]
  exact ⟨fun ⟨ℓ, hℓ, hEq⟩ ↦ by rw [← hEq, apply_sortedProduct]; exact (mem_filter.mp hℓ).2,
    fun hj ↦ ⟨σk j, mem_filter.mpr ⟨mem_univ _, hj⟩, sortedProduct_apply σk j⟩⟩

/-- Set of the `L` most preferred real products in `Fin N` under ranking `σk`. -/
def prefixRealSet {N : ℕ} (σk : Equiv.Perm (Fin (N + 1))) (L : ℕ) : Finset (Fin N) :=
  (univ.filter fun ℓ : Fin (numPreferred σk) ↦ ℓ.val < L).image (prefRealProduct σk)
lemma prefixRealSet_def {N : ℕ} (σk : Equiv.Perm (Fin (N + 1))) (L : ℕ) :
    prefixRealSet σk L =
      (univ.filter fun ℓ : Fin (numPreferred σk) ↦ ℓ.val < L).image (prefRealProduct σk) := rfl
@[simp] lemma prefixRealSet_zero {N : ℕ} (σk : Equiv.Perm (Fin (N + 1))) :
    prefixRealSet σk 0 = ∅ := by simp [prefixRealSet_def]

/-- For `L ≤ numPreferred σk`, `prefixRealSet σk L` has cardinality `L`. -/
theorem card_prefixRealSet {N : ℕ} (σk : Equiv.Perm (Fin (N + 1))) {L : ℕ}
    (hL : L ≤ numPreferred σk) : #(prefixRealSet σk L) = L := by
  rw [prefixRealSet_def, card_image_of_injective _ (prefRealProduct_injective σk)]
  let emb : Fin L ↪ Fin (numPreferred σk) :=
    ⟨fun m ↦ ⟨m.val, Nat.lt_of_lt_of_le m.isLt hL⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
  have himg : univ.map emb = univ.filter (fun ℓ : Fin (numPreferred σk) ↦ ℓ.val < L) := by
    ext m; simp only [mem_map, mem_univ, true_and, mem_filter, emb]
    exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ a.isLt, fun hm ↦ ⟨⟨m.val, hm⟩, Fin.ext rfl⟩⟩
  rw [← himg, card_map, card_fin]

/-- For `L ≤ numPreferred σk`, `(prefixRealSet σk L).image Fin.castSucc = prefixProductSet σk L`. -/
theorem image_castSucc_prefixRealSet {N : ℕ} (σk : Equiv.Perm (Fin (N + 1))) {L : ℕ}
    (hL : L ≤ numPreferred σk) :
    (prefixRealSet σk L).image Fin.castSucc = prefixProductSet σk L := by
  ext j; rw [mem_image, mem_prefixProductSet_iff]
  refine ⟨fun ⟨i, hi, hEq⟩ ↦ ?_, fun hj ↦ ?_⟩
  · rw [prefixRealSet_def, mem_image] at hi; obtain ⟨ℓ, hℓ, rfl⟩ := hi
    rw [← hEq, castSucc_prefRealProduct, apply_prefProduct_val]; exact (mem_filter.mp hℓ).2
  · let ℓ : Fin (numPreferred σk) := ⟨(σk j).val, Nat.lt_of_lt_of_le hj hL⟩
    exact ⟨prefRealProduct σk ℓ,
      prefixRealSet_def σk L ▸ mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ ℓ, hj⟩),
      by rw [castSucc_prefRealProduct, prefProduct_def]; simp [ℓ]⟩

/-- Membership characterization of `prefixRealSet σk L` when `L ≤ numPreferred σk`. -/
theorem mem_prefixRealSet_iff_of_le {N : ℕ} {σk : Equiv.Perm (Fin (N + 1))} {L : ℕ}
    (hL : L ≤ numPreferred σk) {i : Fin N} :
    i ∈ prefixRealSet σk L ↔ (σk i.castSucc).val < L := by
  simpa using congrArg (i.castSucc ∈ ·) (image_castSucc_prefixRealSet σk hL)

/-- `L ≤ numPreferred σk` and `prefixProductSet σk L = prefixProductSet σk' L` imply
`L ≤ numPreferred σk'`. -/
theorem le_numPreferred_of_prefixProductSet_eq {N : ℕ}
    {σk σk' : Equiv.Perm (Fin (N + 1))} {L : ℕ}
    (hL : L ≤ numPreferred σk) (hEq : prefixProductSet σk L = prefixProductSet σk' L) :
    L ≤ numPreferred σk' := by
  have hnot : Fin.last N ∉ prefixProductSet σk L := by
    rw [mem_prefixProductSet_iff, ← numPreferred_def]; exact Nat.not_lt.mpr hL
  rwa [hEq, mem_prefixProductSet_iff, ← numPreferred_def, not_lt] at hnot

/-- Prefix sum of `yk` over the `L` most preferred positions (`0 ≤ ℓ.val < L`). -/
def prefixYSum {N : ℕ} {σk : Equiv.Perm (Fin (N + 1))}
    (yk : Fin (numPreferred σk) → ℝ) (L : ℕ) : ℝ :=
  ∑ ℓ ∈ univ.filter (fun ℓ : Fin (numPreferred σk) ↦ ℓ.val < L), yk ℓ
lemma prefixYSum_def {N : ℕ} {σk : Equiv.Perm (Fin (N + 1))}
    (yk : Fin (numPreferred σk) → ℝ) (L : ℕ) :
    prefixYSum yk L = ∑ ℓ ∈ univ.filter (fun ℓ : Fin (numPreferred σk) ↦ ℓ.val < L), yk ℓ := rfl
@[simp, grind =] lemma prefixYSum_zero {N : ℕ} {σk : Equiv.Perm (Fin (N + 1))}
    (yk : Fin (numPreferred σk) → ℝ) : prefixYSum yk 0 = 0 := by simp [prefixYSum_def]
@[simp] lemma prefixYSum_numPreferred {N : ℕ} {σk : Equiv.Perm (Fin (N + 1))}
    (yk : Fin (numPreferred σk) → ℝ) :
    prefixYSum yk (numPreferred σk) = ∑ ℓ : Fin (numPreferred σk), yk ℓ := by
  rw [prefixYSum_def, filter_true_of_mem fun ℓ _ ↦ ℓ.isLt]

/-- Stepping relation `prefixYSum yk (ℓ.val + 1) - prefixYSum yk ℓ.val = yk ℓ`. -/
theorem prefixYSum_succ_sub {N : ℕ} {σk : Equiv.Perm (Fin (N + 1))}
    (yk : Fin (numPreferred σk) → ℝ) (ℓ : Fin (numPreferred σk)) :
    prefixYSum yk (ℓ.val + 1) - prefixYSum yk ℓ.val = yk ℓ := by
  simp only [prefixYSum_def]
  have hpart : univ.filter (fun m : Fin (numPreferred σk) ↦ m.val < ℓ.val + 1) =
      insert ℓ (univ.filter (fun m : Fin (numPreferred σk) ↦ m.val < ℓ.val)) := by
    ext m; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
  rw [hpart, sum_insert (by simp)]; ring

/-- Valid inequality consistency across rankings sharing the unordered top-`L` product set. -/
def IsPrefixInequalityConsistent {N K : ℕ} (σ : Fin K → Equiv.Perm (Fin (N + 1)))
    (y : ∀ k : Fin K, Fin (numPreferred (σ k)) → ℝ) : Prop :=
  ∀ (k k' : Fin K) (L : ℕ), 1 ≤ L → L ≤ numPreferred (σ k) →
    prefixProductSet (σ k) L = prefixProductSet (σ k') L → prefixYSum (y k') L ≤ prefixYSum (y k) L
lemma isPrefixInequalityConsistent_def {N K : ℕ} (σ : Fin K → Equiv.Perm (Fin (N + 1)))
    (y : ∀ k : Fin K, Fin (numPreferred (σ k)) → ℝ) :
    IsPrefixInequalityConsistent σ y =
      (∀ (k k' : Fin K) (L : ℕ), 1 ≤ L → L ≤ numPreferred (σ k) →
        prefixProductSet (σ k) L = prefixProductSet (σ k') L →
        prefixYSum (y k') L ≤ prefixYSum (y k) L) := rfl
@[simp, grind =] lemma isPrefixInequalityConsistent_iff {N K : ℕ}
    {σ : Fin K → Equiv.Perm (Fin (N + 1))} {y : ∀ k : Fin K, Fin (numPreferred (σ k)) → ℝ} :
    IsPrefixInequalityConsistent σ y ↔
      ∀ (k k' : Fin K) (L : ℕ), 1 ≤ L → L ≤ numPreferred (σ k) →
        prefixProductSet (σ k) L = prefixProductSet (σ k') L →
        prefixYSum (y k') L ≤ prefixYSum (y k) L := .rfl

/-- Prefix-collision equality consistency across rankings sharing the top-`L` product set. -/
def IsPrefixEqualityConsistent {N K : ℕ} (σ : Fin K → Equiv.Perm (Fin (N + 1)))
    (y : ∀ k : Fin K, Fin (numPreferred (σ k)) → ℝ) : Prop :=
  ∀ (k k' : Fin K) (L : ℕ), 1 ≤ L → L ≤ numPreferred (σ k) →
    prefixProductSet (σ k) L = prefixProductSet (σ k') L → prefixYSum (y k) L = prefixYSum (y k') L
lemma isPrefixEqualityConsistent_def {N K : ℕ} (σ : Fin K → Equiv.Perm (Fin (N + 1)))
    (y : ∀ k : Fin K, Fin (numPreferred (σ k)) → ℝ) :
    IsPrefixEqualityConsistent σ y =
      (∀ (k k' : Fin K) (L : ℕ), 1 ≤ L → L ≤ numPreferred (σ k) →
        prefixProductSet (σ k) L = prefixProductSet (σ k') L →
        prefixYSum (y k) L = prefixYSum (y k') L) := rfl
@[simp, grind =] lemma isPrefixEqualityConsistent_iff {N K : ℕ}
    {σ : Fin K → Equiv.Perm (Fin (N + 1))} {y : ∀ k : Fin K, Fin (numPreferred (σ k)) → ℝ} :
    IsPrefixEqualityConsistent σ y ↔
      ∀ (k k' : Fin K) (L : ℕ), 1 ≤ L → L ≤ numPreferred (σ k) →
        prefixProductSet (σ k) L = prefixProductSet (σ k') L →
        prefixYSum (y k) L = prefixYSum (y k') L := .rfl

/-- **Equivalence of prefix-collision inequalities and equalities**. -/
theorem isPrefixInequalityConsistent_iff_isPrefixEqualityConsistent {N K : ℕ}
    (σ : Fin K → Equiv.Perm (Fin (N + 1))) (y : ∀ k : Fin K, Fin (numPreferred (σ k)) → ℝ) :
    IsPrefixInequalityConsistent σ y ↔ IsPrefixEqualityConsistent σ y :=
  ⟨fun hineq k k' L h1 hLk hset ↦ le_antisymm
      (hineq k' k L h1 (le_numPreferred_of_prefixProductSet_eq hLk hset) hset.symm)
      (hineq k k' L h1 hLk hset),
    fun heq k k' L h1 hLk hset ↦ (heq k k' L h1 hLk hset).ge⟩

/-- Prefix-collision equalities hold automatically for every binary feasible solution. -/
theorem isPrefixEqualityConsistent_of_binary {N K : ℕ}
    (σ : Fin K → Equiv.Perm (Fin (N + 1))) {x : Fin N → ℝ} (hx : x ∈ BinaryRealAssortment N)
    {y : ∀ k : Fin K, Fin (numPreferred (σ k)) → ℝ}
    (hy : ∀ k : Fin K, IsReducedMisicYFeasible (σ k) x (y k)) :
    IsPrefixEqualityConsistent σ y := by
  classical
  intro k k' L _ hLk hset
  have hLk' := le_numPreferred_of_prefixProductSet_eq hLk hset
  rw [prefixYSum_def, prefixYSum_def, sum_filter_lt_eq_ite_of_binary hx (hy k) L,
    sum_filter_lt_eq_ite_of_binary hx (hy k') L]
  refine if_congr ?_ rfl rfl
  have hex : ∀ k₀, L ≤ numPreferred (σ k₀) →
      ((∃ ℓ : Fin (numPreferred (σ k₀)), ℓ.val < L ∧ x (prefRealProduct (σ k₀) ℓ) = 1) ↔
        ∃ j ∈ prefixProductSet (σ k₀) L, extendAssortment x j = 1) := fun k₀ h ↦ by
    rw [← image_castSucc_prefixRealSet (σ k₀) h]; simp [prefixRealSet_def]
  rw [hex k hLk, hex k' hLk', hset]

/-- Strengthened Mišić feasibility (with prefix-collision equalities) over domain `X`. -/
def IsExtraMisicFeasibleOn {N K : ℕ} (σ : Fin K → Equiv.Perm (Fin (N + 1)))
    (X : Set (Fin N → ℝ)) (x : Fin N → ℝ)
    (y : ∀ k : Fin K, Fin (numPreferred (σ k)) → ℝ) : Prop :=
  x ∈ X ∧ IsPrefixEqualityConsistent σ y ∧ ∀ k : Fin K, IsReducedMisicYFeasible (σ k) x (y k)
lemma isExtraMisicFeasibleOn_def {N K : ℕ} (σ : Fin K → Equiv.Perm (Fin (N + 1)))
    (X : Set (Fin N → ℝ)) (x : Fin N → ℝ) (y : ∀ k : Fin K, Fin (numPreferred (σ k)) → ℝ) :
    IsExtraMisicFeasibleOn σ X x y =
      (x ∈ X ∧ IsPrefixEqualityConsistent σ y ∧
        ∀ k : Fin K, IsReducedMisicYFeasible (σ k) x (y k)) := rfl
@[simp, grind =] lemma isExtraMisicFeasibleOn_iff {N K : ℕ} {σ : Fin K → Equiv.Perm (Fin (N + 1))}
    {X : Set (Fin N → ℝ)} {x : Fin N → ℝ} {y : ∀ k : Fin K, Fin (numPreferred (σ k)) → ℝ} :
    IsExtraMisicFeasibleOn σ X x y ↔
      x ∈ X ∧ IsPrefixEqualityConsistent σ y ∧
        ∀ k : Fin K, IsReducedMisicYFeasible (σ k) x (y k) := .rfl

/-- Strengthened Mišić MIP feasibility over `BinaryRealAssortment N`. -/
def IsExtraMisicFeasible {N K : ℕ} (σ : Fin K → Equiv.Perm (Fin (N + 1)))
    (x : Fin N → ℝ) (y : ∀ k : Fin K, Fin (numPreferred (σ k)) → ℝ) : Prop :=
  IsExtraMisicFeasibleOn σ (BinaryRealAssortment N) x y
lemma isExtraMisicFeasible_def {N K : ℕ} (σ : Fin K → Equiv.Perm (Fin (N + 1)))
    (x : Fin N → ℝ) (y : ∀ k : Fin K, Fin (numPreferred (σ k)) → ℝ) :
    IsExtraMisicFeasible σ x y = IsExtraMisicFeasibleOn σ (BinaryRealAssortment N) x y := rfl

/-- Strengthened Mišić LP relaxation feasibility over `RelaxedRealAssortment N`. -/
def IsExtraMisicLPFeasible {N K : ℕ} (σ : Fin K → Equiv.Perm (Fin (N + 1)))
    (x : Fin N → ℝ) (y : ∀ k : Fin K, Fin (numPreferred (σ k)) → ℝ) : Prop :=
  IsExtraMisicFeasibleOn σ (RelaxedRealAssortment N) x y
lemma isExtraMisicLPFeasible_def {N K : ℕ} (σ : Fin K → Equiv.Perm (Fin (N + 1)))
    (x : Fin N → ℝ) (y : ∀ k : Fin K, Fin (numPreferred (σ k)) → ℝ) :
    IsExtraMisicLPFeasible σ x y = IsExtraMisicFeasibleOn σ (RelaxedRealAssortment N) x y := rfl

/-- Every feasible solution of `IsExtraMisicFeasibleOn σ X` is feasible for
`IsReducedMisicFeasibleOn σ X`. -/
theorem IsExtraMisicFeasibleOn.to_isReducedMisicFeasibleOn {N K : ℕ}
    {σ : Fin K → Equiv.Perm (Fin (N + 1))} {X : Set (Fin N → ℝ)} {x : Fin N → ℝ}
    {y : ∀ k : Fin K, Fin (numPreferred (σ k)) → ℝ} (h : IsExtraMisicFeasibleOn σ X x y) :
    IsReducedMisicFeasibleOn σ X x y := ⟨h.1, h.2.2⟩

/-- On any binary subset `X ⊆ BinaryRealAssortment N`, the strengthened and reduced Mišić MIPs
have identical feasible sets. -/
theorem extraMisic_mip_equiv {N K : ℕ} (σ : Fin K → Equiv.Perm (Fin (N + 1)))
    {X : Set (Fin N → ℝ)} (hX : X ⊆ BinaryRealAssortment N)
    (x : Fin N → ℝ) (y : ∀ k : Fin K, Fin (numPreferred (σ k)) → ℝ) :
    IsExtraMisicFeasibleOn σ X x y ↔ IsReducedMisicFeasibleOn σ X x y :=
  ⟨fun h ↦ h.to_isReducedMisicFeasibleOn,
    fun ⟨hx, hy⟩ ↦ ⟨hx, isPrefixEqualityConsistent_of_binary σ (hX hx) hy, hy⟩⟩

/-! ### 2.2. Strict LP Relaxation Tightness Example (`N = 3, K = 2`) -/

/-- Product revenue vector `![100, 100, 150, 0]` for the `N = 3, K = 2` LP-tightness instance. -/
def tightnessExampleRev : Fin 4 → ℝ := ![100, 100, 150, 0]

/-- Two-ranking profile for the `N = 3, K = 2` LP-tightness instance. -/
def tightnessExampleSigma : Fin 2 → Equiv.Perm (Fin 4)
  | 0 => Equiv.refl (Fin 4)
  | 1 => Equiv.swap (0 : Fin 4) 1 * Equiv.swap (2 : Fin 4) 3

/-- Equal ranking weights `![1 / 2, 1 / 2]` for the `N = 3, K = 2` LP-tightness instance. -/
noncomputable def tightnessExampleLam : Fin 2 → ℝ := ![1 / 2, 1 / 2]

/-- `tightnessExampleRev` satisfies `IsAssortmentRevenue`. -/
theorem isAssortmentRevenue_tightnessExampleRev : IsAssortmentRevenue tightnessExampleRev :=
  isAssortmentRevenue_iff.mpr ⟨fun i ↦ by fin_cases i <;> simp [tightnessExampleRev],
    by simp [tightnessExampleRev, Fin.last]⟩

private lemma tightnessExample_eval_objective
    (y : ∀ k : Fin 2, Fin (numPreferred (tightnessExampleSigma k)) → ℝ) :
    reducedMisicObjective tightnessExampleRev tightnessExampleSigma tightnessExampleLam y =
      50 * y 0 ⟨0, by decide⟩ + 50 * y 0 ⟨1, by decide⟩ + 75 * y 0 ⟨2, by decide⟩ +
        50 * y 1 ⟨0, by decide⟩ + 50 * y 1 ⟨1, by decide⟩ := by
  simp_rw [reducedMisicObjective_def, ← castSucc_prefRealProduct]
  have hu0 : (univ : Finset (Fin (numPreferred (tightnessExampleSigma 0)))) =
      {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
  have hu1 : (univ : Finset (Fin (numPreferred (tightnessExampleSigma 1)))) =
      {⟨0, by decide⟩, ⟨1, by decide⟩} := by decide
  rw [Fin.sum_univ_two, hu0, sum_insert (by decide), sum_insert (by decide), sum_singleton,
    hu1, sum_insert (by decide), sum_singleton]
  simp only [show prefRealProduct (tightnessExampleSigma 0) ⟨0, by decide⟩ = 0 by decide,
    show prefRealProduct (tightnessExampleSigma 0) ⟨1, by decide⟩ = 1 by decide,
    show prefRealProduct (tightnessExampleSigma 0) ⟨2, by decide⟩ = 2 by decide,
    show prefRealProduct (tightnessExampleSigma 1) ⟨0, by decide⟩ = 1 by decide,
    show prefRealProduct (tightnessExampleSigma 1) ⟨1, by decide⟩ = 0 by decide]
  norm_num [tightnessExampleRev, tightnessExampleLam]; ring

private lemma te0_forall {P : Fin (numPreferred (tightnessExampleSigma 0)) → Prop} :
    (∀ ℓ, P ℓ) ↔ P ⟨0, by decide⟩ ∧ P ⟨1, by decide⟩ ∧ P ⟨2, by decide⟩ :=
  ⟨fun h ↦ ⟨h _, h _, h _⟩, fun ⟨h0, h1, h2⟩ ℓ ↦ by fin_cases ℓ <;> assumption⟩
private lemma te1_forall {P : Fin (numPreferred (tightnessExampleSigma 1)) → Prop} :
    (∀ ℓ, P ℓ) ↔ P ⟨0, by decide⟩ ∧ P ⟨1, by decide⟩ :=
  ⟨fun h ↦ ⟨h _, h _⟩, fun ⟨h0, h1⟩ ℓ ↦ by fin_cases ℓ <;> assumption⟩

private lemma tightnessExample_y_iff
    {x : Fin 3 → ℝ} {y : ∀ k : Fin 2, Fin (numPreferred (tightnessExampleSigma k)) → ℝ} :
    (∀ k : Fin 2, IsReducedMisicYFeasible (tightnessExampleSigma k) x (y k)) ↔
      (y 0 ⟨0, by decide⟩ + y 0 ⟨1, by decide⟩ + y 0 ⟨2, by decide⟩ ≤ 1) ∧
      (x 0 ≤ y 0 ⟨0, by decide⟩) ∧ (x 1 ≤ y 0 ⟨0, by decide⟩ + y 0 ⟨1, by decide⟩) ∧
      (x 2 ≤ y 0 ⟨0, by decide⟩ + y 0 ⟨1, by decide⟩ + y 0 ⟨2, by decide⟩) ∧
      (0 ≤ y 0 ⟨0, by decide⟩ ∧ y 0 ⟨0, by decide⟩ ≤ x 0) ∧
      (0 ≤ y 0 ⟨1, by decide⟩ ∧ y 0 ⟨1, by decide⟩ ≤ x 1) ∧
      (0 ≤ y 0 ⟨2, by decide⟩ ∧ y 0 ⟨2, by decide⟩ ≤ x 2) ∧
      (y 1 ⟨0, by decide⟩ + y 1 ⟨1, by decide⟩ ≤ 1) ∧
      (x 1 ≤ y 1 ⟨0, by decide⟩) ∧ (x 0 ≤ y 1 ⟨0, by decide⟩ + y 1 ⟨1, by decide⟩) ∧
      (0 ≤ y 1 ⟨0, by decide⟩ ∧ y 1 ⟨0, by decide⟩ ≤ x 1) ∧
      (0 ≤ y 1 ⟨1, by decide⟩ ∧ y 1 ⟨1, by decide⟩ ≤ x 0) := by
  have hu0 : (univ : Finset (Fin (numPreferred (tightnessExampleSigma 0)))) =
      {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
  have hu1 : (univ : Finset (Fin (numPreferred (tightnessExampleSigma 1)))) =
      {⟨0, by decide⟩, ⟨1, by decide⟩} := by decide
  have hi00 : Iic (⟨0, by decide⟩ : Fin (numPreferred (tightnessExampleSigma 0))) =
      {⟨0, by decide⟩} := by decide
  have hi01 : Iic (⟨1, by decide⟩ : Fin (numPreferred (tightnessExampleSigma 0))) =
      {⟨0, by decide⟩, ⟨1, by decide⟩} := by decide
  have hi02 : Iic (⟨2, by decide⟩ : Fin (numPreferred (tightnessExampleSigma 0))) =
      {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
  have hi10 : Iic (⟨0, by decide⟩ : Fin (numPreferred (tightnessExampleSigma 1))) =
      {⟨0, by decide⟩} := by decide
  have hi11 : Iic (⟨1, by decide⟩ : Fin (numPreferred (tightnessExampleSigma 1))) =
      {⟨0, by decide⟩, ⟨1, by decide⟩} := by decide
  have hs02 : ∑ m ∈ ({⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩} :
      Finset (Fin (numPreferred (tightnessExampleSigma 0)))), y 0 m =
      y 0 ⟨0, by decide⟩ + y 0 ⟨1, by decide⟩ + y 0 ⟨2, by decide⟩ := by
    rw [sum_insert (by decide), sum_insert (by decide), sum_singleton, add_assoc]
  have hs01 : ∑ m ∈ ({⟨0, by decide⟩, ⟨1, by decide⟩} :
      Finset (Fin (numPreferred (tightnessExampleSigma 0)))), y 0 m =
      y 0 ⟨0, by decide⟩ + y 0 ⟨1, by decide⟩ := by rw [sum_insert (by decide), sum_singleton]
  have hs11 : ∑ m ∈ ({⟨0, by decide⟩, ⟨1, by decide⟩} :
      Finset (Fin (numPreferred (tightnessExampleSigma 1)))), y 1 m =
      y 1 ⟨0, by decide⟩ + y 1 ⟨1, by decide⟩ := by rw [sum_insert (by decide), sum_singleton]
  rw [Fin.forall_fin_two, isReducedMisicYFeasible_iff, isReducedMisicYFeasible_iff,
    te0_forall, te0_forall, te1_forall, te1_forall, hu0, hu1, hi00, hi01, hi02, hi10, hi11,
    show prefRealProduct (tightnessExampleSigma 0) ⟨0, by decide⟩ = 0 by decide,
    show prefRealProduct (tightnessExampleSigma 0) ⟨1, by decide⟩ = 1 by decide,
    show prefRealProduct (tightnessExampleSigma 0) ⟨2, by decide⟩ = 2 by decide,
    show prefRealProduct (tightnessExampleSigma 1) ⟨0, by decide⟩ = 1 by decide,
    show prefRealProduct (tightnessExampleSigma 1) ⟨1, by decide⟩ = 0 by decide,
    hs02, hs01, hs11, sum_singleton, sum_singleton]
  tauto

/-- **MIP optimal value and optimal assortment characterization on the `N = 3, K = 2` example**:
the MIP optimal value is `100`, attained on `BinaryRealAssortment 3` iff `x 0 = 1 ∨ x 1 = 1`. -/
theorem tightnessExample_mip_optimal :
    (∀ (x : Fin 3 → ℝ) (y : ∀ k : Fin 2, Fin (numPreferred (tightnessExampleSigma k)) → ℝ),
      IsReducedMisicFeasible tightnessExampleSigma x y →
      reducedMisicObjective tightnessExampleRev tightnessExampleSigma tightnessExampleLam y ≤
        100) ∧
    (∀ x ∈ BinaryRealAssortment 3,
      (∃ y, IsReducedMisicFeasible tightnessExampleSigma x y ∧
        reducedMisicObjective tightnessExampleRev tightnessExampleSigma tightnessExampleLam y =
          100) ↔ (x 0 = 1 ∨ x 1 = 1)) := by
  refine ⟨fun x y ⟨hx, hy⟩ ↦ ?_, fun x hx ↦ ⟨fun ⟨y, ⟨_, hy⟩, hobj⟩ ↦ ?_, fun hor ↦ ?_⟩⟩
  · obtain ⟨hs0, _, _, _, hb00, hb01, hb02, hs1, _, _, hb10, hb11⟩ := tightnessExample_y_iff.mp hy
    rw [tightnessExample_eval_objective]
    have hx2 : x 2 ≤ 1 := by rcases hx 2 with h | h <;> linarith
    rcases hx 0 with hx0 | hx0 <;> rcases hx 1 with hx1 | hx1 <;> linarith
  · obtain ⟨hs0, _, _, _, hb00, hb01, hb02, _, _, _, hb10, hb11⟩ := tightnessExample_y_iff.mp hy
    rw [tightnessExample_eval_objective] at hobj
    by_contra hnot; push Not at hnot
    have hx0 := (hx 0).resolve_right hnot.1
    have hx1 := (hx 1).resolve_right hnot.2
    have hx2 : x 2 ≤ 1 := by rcases hx 2 with h | h <;> linarith
    linarith
  · have hx_rel := extendAssortment_mem_relaxedAssortment_iff.mpr
      (binaryRealAssortment_subset_relaxedRealAssortment 3 hx)
    let y := fun k ↦ restrictMisicY (tightnessExampleSigma k)
      (prefixCapY (tightnessExampleSigma k) (extendAssortment x))
    have hy : ∀ k, IsReducedMisicYFeasible (tightnessExampleSigma k) x (y k) :=
      fun k ↦ isReducedMisicYFeasible_restrictMisicY _ x (isMisicYFeasible_prefixCapY _ hx_rel)
    refine ⟨y, ⟨hx, hy⟩, ?_⟩
    obtain ⟨hs0, hp00, hp01, _, hb00, hb01, hb02, hs1, hp10, hp11, hb10, hb11⟩ :=
      tightnessExample_y_iff.mp hy
    rw [tightnessExample_eval_objective]; rcases hor with hx0 | hx1 <;> linarith

/-- **LP relaxation optimal value and optimal solution characterization on the `N = 3, K = 2`
example**: optimal value `225 / 2`, attained iff `x 0 = 1 / 2 ∧ x 1 = 1 / 2 ∧ 1 / 2 ≤ x 2`. -/
theorem tightnessExample_lp_optimal :
    (∀ (x : Fin 3 → ℝ) (y : ∀ k : Fin 2, Fin (numPreferred (tightnessExampleSigma k)) → ℝ),
      IsReducedMisicLPFeasible tightnessExampleSigma x y →
      reducedMisicObjective tightnessExampleRev tightnessExampleSigma tightnessExampleLam y ≤
        225 / 2) ∧
    (∀ x ∈ RelaxedRealAssortment 3,
      (∃ y, IsReducedMisicLPFeasible tightnessExampleSigma x y ∧
        reducedMisicObjective tightnessExampleRev tightnessExampleSigma tightnessExampleLam y =
          225 / 2) ↔ (x 0 = 1 / 2 ∧ x 1 = 1 / 2 ∧ 1 / 2 ≤ x 2)) := by
  refine ⟨fun x y ⟨_, hy⟩ ↦ ?_,
    fun x hx ↦ ⟨fun ⟨y, ⟨_, hy⟩, hobj⟩ ↦ ?_, fun ⟨hx0, hx1, hx2⟩ ↦ ?_⟩⟩
  · obtain ⟨hs0, hp00, hp01, _, hb00, hb01, hb02, hs1, _, _, hb10, hb11⟩ :=
      tightnessExample_y_iff.mp hy
    rw [tightnessExample_eval_objective]; linarith
  · obtain ⟨hs0, hp00, hp01, _, hb00, hb01, hb02, hs1, _, _, hb10, hb11⟩ :=
      tightnessExample_y_iff.mp hy
    rw [tightnessExample_eval_objective] at hobj
    exact ⟨by linarith, by linarith, by linarith⟩
  · let y : ∀ k : Fin 2, Fin (numPreferred (tightnessExampleSigma k)) → ℝ := fun k ↦
      match k with
      | 0 => fun ℓ ↦ if ℓ.val = 0 then 1 / 2 else if ℓ.val = 1 then 0 else 1 / 2
      | 1 => fun _ ↦ 1 / 2
    have hy : ∀ k, IsReducedMisicYFeasible (tightnessExampleSigma k) x (y k) := by
      rw [tightnessExample_y_iff]; norm_num [y, hx0, hx1]; exact ⟨(hx 2).2, hx2⟩
    exact ⟨y, ⟨hx, hy⟩, by rw [tightnessExample_eval_objective]; norm_num [y]⟩

/-- **Strict LP relaxation tightness**: the strengthened LP has optimal value `100 < 225 / 2`, and
every reduced-LP optimal solution violates prefix equality at `L = 2`. -/
theorem tightnessExample_extra_lp_strictly_tighter :
    (∀ (x : Fin 3 → ℝ) (y : ∀ k : Fin 2, Fin (numPreferred (tightnessExampleSigma k)) → ℝ),
      IsExtraMisicLPFeasible tightnessExampleSigma x y →
      reducedMisicObjective tightnessExampleRev tightnessExampleSigma tightnessExampleLam y ≤
        100) ∧
    (∃ (x : Fin 3 → ℝ) (y : ∀ k : Fin 2, Fin (numPreferred (tightnessExampleSigma k)) → ℝ),
      IsExtraMisicLPFeasible tightnessExampleSigma x y ∧
      reducedMisicObjective tightnessExampleRev tightnessExampleSigma tightnessExampleLam y =
        100) ∧ ((100 : ℝ) < 225 / 2) ∧
    (∀ (x : Fin 3 → ℝ) (y : ∀ k : Fin 2, Fin (numPreferred (tightnessExampleSigma k)) → ℝ),
      IsReducedMisicLPFeasible tightnessExampleSigma x y →
      reducedMisicObjective tightnessExampleRev tightnessExampleSigma tightnessExampleLam y =
        225 / 2 → ¬ IsPrefixEqualityConsistent tightnessExampleSigma y) := by
  have hcol : prefixProductSet (tightnessExampleSigma 0) 2 =
      prefixProductSet (tightnessExampleSigma 1) 2 := by decide
  have hsum_eq : ∀ y : ∀ k : Fin 2, Fin (numPreferred (tightnessExampleSigma k)) → ℝ,
      IsPrefixEqualityConsistent tightnessExampleSigma y →
      y 0 ⟨0, by decide⟩ + y 0 ⟨1, by decide⟩ = y 1 ⟨0, by decide⟩ + y 1 ⟨1, by decide⟩ :=
    fun y hcons ↦ by
      have h := hcons 0 1 2 (by decide) (by decide) hcol
      have hf0 : univ.filter (fun ℓ : Fin (numPreferred (tightnessExampleSigma 0)) ↦ ℓ.val < 2) =
          {⟨0, by decide⟩, ⟨1, by decide⟩} := by decide
      have hf1 : univ.filter (fun ℓ : Fin (numPreferred (tightnessExampleSigma 1)) ↦ ℓ.val < 2) =
          {⟨0, by decide⟩, ⟨1, by decide⟩} := by decide
      rwa [prefixYSum_def, prefixYSum_def, hf0, hf1,
        sum_insert (by decide), sum_singleton, sum_insert (by decide), sum_singleton] at h
  refine ⟨fun x y ⟨_, hcons, hy⟩ ↦ ?_, ?_, by norm_num, fun x y hfeas hobj hcons ↦ ?_⟩
  · obtain ⟨hs0, _, _, _, _, _, hb02, _, _, _, _, _⟩ := tightnessExample_y_iff.mp hy
    have := hsum_eq y hcons; rw [tightnessExample_eval_objective]; linarith
  · have hx_bin : (![1, 0, 0] : Fin 3 → ℝ) ∈ BinaryRealAssortment 3 :=
      fun i ↦ by fin_cases i <;> simp
    obtain ⟨y, hfeas, hobj⟩ :=
      (tightnessExample_mip_optimal.2 ![1, 0, 0] hx_bin).mpr (Or.inl (by simp))
    have hextra :=
      (extraMisic_mip_equiv tightnessExampleSigma Set.Subset.rfl ![1, 0, 0] y).mpr hfeas
    exact ⟨![1, 0, 0], y, ⟨binaryRealAssortment_subset_relaxedRealAssortment 3 hx_bin,
      hextra.2.1, hextra.2.2⟩, hobj⟩
  · obtain ⟨hs0, _, _, _, _, _, hb02, _, _, _, _, _⟩ := tightnessExample_y_iff.mp hfeas.2
    have := hsum_eq y hcons; rw [tightnessExample_eval_objective] at hobj; linarith

/-! ### 3. Step 3: Exclusion Set Formulation, Equivalence, and Compactness -/

/-- Stepping identity for `prefixRealSet`: at `ℓ : Fin (numPreferred σk)`,
`prefixRealSet σk (ℓ.val + 1) = insert (prefRealProduct σk ℓ) (prefixRealSet σk ℓ.val)`. -/
theorem prefixRealSet_succ {N : ℕ} (σk : Equiv.Perm (Fin (N + 1)))
    (ℓ : Fin (numPreferred σk)) :
    prefixRealSet σk (ℓ.val + 1) = insert (prefRealProduct σk ℓ) (prefixRealSet σk ℓ.val) := by
  simp only [prefixRealSet_def]
  have hpart : univ.filter (fun m : Fin (numPreferred σk) ↦ m.val < ℓ.val + 1) =
      insert ℓ (univ.filter (fun m : Fin (numPreferred σk) ↦ m.val < ℓ.val)) := by
    ext m; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
  rw [hpart, image_insert]

private lemma sum_Iic_eq_prefixYSum_succ {N : ℕ} {σk : Equiv.Perm (Fin (N + 1))}
    (yk : Fin (numPreferred σk) → ℝ) (ℓ : Fin (numPreferred σk)) :
    ∑ ℓ' ∈ Iic ℓ, yk ℓ' = prefixYSum yk (ℓ.val + 1) := by
  rw [prefixYSum_def]; congr 1; ext m
  simp only [mem_Iic, mem_filter, mem_univ, true_and, Fin.le_def, Nat.lt_succ_iff]

/-- Collection $\mathscr{E}$ of exclusion sets `prefixRealSet (σ k) L`. -/
def exclusionSets {N K : ℕ} (σ : Fin K → Equiv.Perm (Fin (N + 1))) : Finset (Finset (Fin N)) :=
  univ.biUnion fun k : Fin K ↦ (range (numPreferred (σ k) + 1)).image (prefixRealSet (σ k))
lemma exclusionSets_def {N K : ℕ} (σ : Fin K → Equiv.Perm (Fin (N + 1))) :
    exclusionSets σ = univ.biUnion fun k : Fin K ↦
      (range (numPreferred (σ k) + 1)).image (prefixRealSet (σ k)) := rfl
@[simp, grind =] lemma mem_exclusionSets_iff {N K : ℕ} {σ : Fin K → Equiv.Perm (Fin (N + 1))}
    {E : Finset (Fin N)} :
    E ∈ exclusionSets σ ↔ ∃ k : Fin K, ∃ L ≤ numPreferred (σ k), E = prefixRealSet (σ k) L := by
  simp only [exclusionSets_def, mem_biUnion, mem_univ, true_and, mem_image, mem_range,
    Nat.lt_succ_iff]
  exact ⟨fun ⟨k, L, hL, h⟩ ↦ ⟨k, L, hL, h.symm⟩, fun ⟨k, L, hL, h⟩ ↦ ⟨k, L, hL, h.symm⟩⟩

/-- Every prefix `prefixRealSet (σ k) L` (`L ≤ numPreferred (σ k)`) lies in `exclusionSets σ`. -/
theorem prefixRealSet_mem_exclusionSets {N K : ℕ} {σ : Fin K → Equiv.Perm (Fin (N + 1))}
    (k : Fin K) {L : ℕ} (hL : L ≤ numPreferred (σ k)) :
    prefixRealSet (σ k) L ∈ exclusionSets σ := mem_exclusionSets_iff.mpr ⟨k, L, hL, rfl⟩

/-- When `0 < K`, the empty product set `∅` belongs to `exclusionSets σ`. -/
theorem empty_mem_exclusionSets {N K : ℕ} {σ : Fin K → Equiv.Perm (Fin (N + 1))} (hK : 0 < K) :
    ∅ ∈ exclusionSets σ :=
  mem_exclusionSets_iff.mpr ⟨⟨0, hK⟩, 0, Nat.zero_le _, (prefixRealSet_zero _).symm⟩

/-- Collection $\mathscr{P}$ of exclusion set and continuation product pairs `(E, i)`. -/
def continuationPairs {N K : ℕ} (σ : Fin K → Equiv.Perm (Fin (N + 1))) :
    Finset (Finset (Fin N) × Fin N) :=
  univ.biUnion fun k : Fin K ↦
    univ.image fun ℓ : Fin (numPreferred (σ k)) ↦
      (prefixRealSet (σ k) ℓ.val, prefRealProduct (σ k) ℓ)
lemma continuationPairs_def {N K : ℕ} (σ : Fin K → Equiv.Perm (Fin (N + 1))) :
    continuationPairs σ = univ.biUnion fun k : Fin K ↦
      univ.image fun ℓ : Fin (numPreferred (σ k)) ↦
        (prefixRealSet (σ k) ℓ.val, prefRealProduct (σ k) ℓ) := rfl
@[simp, grind =] lemma mem_continuationPairs_iff {N K : ℕ} {σ : Fin K → Equiv.Perm (Fin (N + 1))}
    {p : Finset (Fin N) × Fin N} :
    p ∈ continuationPairs σ ↔ ∃ (k : Fin K) (ℓ : Fin (numPreferred (σ k))),
      p = (prefixRealSet (σ k) ℓ.val, prefRealProduct (σ k) ℓ) := by
  simp only [continuationPairs_def, mem_biUnion, mem_univ, true_and, mem_image]
  exact ⟨fun ⟨k, ℓ, h⟩ ↦ ⟨k, ℓ, h.symm⟩, fun ⟨k, ℓ, h⟩ ↦ ⟨k, ℓ, h.symm⟩⟩

/-- First component `E` of `(E, i) ∈ continuationPairs σ` belongs to `exclusionSets σ`. -/
theorem fst_mem_exclusionSets {N K : ℕ} {σ : Fin K → Equiv.Perm (Fin (N + 1))}
    {E : Finset (Fin N)} {i : Fin N} (hp : (E, i) ∈ continuationPairs σ) : E ∈ exclusionSets σ := by
  obtain ⟨k, ℓ, hEq⟩ := mem_continuationPairs_iff.mp hp
  exact (Prod.mk.inj hEq).1 ▸ prefixRealSet_mem_exclusionSets k ℓ.isLt.le

/-- Continuation product `i` does not belong to `E` for `(E, i) ∈ continuationPairs σ`. -/
theorem snd_notMem_fst {N K : ℕ} {σ : Fin K → Equiv.Perm (Fin (N + 1))}
    {E : Finset (Fin N)} {i : Fin N} (hp : (E, i) ∈ continuationPairs σ) : i ∉ E := by
  obtain ⟨k, ℓ, hEq⟩ := mem_continuationPairs_iff.mp hp; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
  rw [mem_prefixRealSet_iff_of_le ℓ.isLt.le, castSucc_prefRealProduct, apply_prefProduct_val]
  exact lt_irrefl _

/-- Extended set `insert i E` belongs to `exclusionSets σ` for `(E, i) ∈ continuationPairs σ`. -/
theorem insert_mem_exclusionSets {N K : ℕ} {σ : Fin K → Equiv.Perm (Fin (N + 1))}
    {E : Finset (Fin N)} {i : Fin N} (hp : (E, i) ∈ continuationPairs σ) :
    insert i E ∈ exclusionSets σ := by
  obtain ⟨k, ℓ, hEq⟩ := mem_continuationPairs_iff.mp hp; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
  exact prefixRealSet_succ (σ k) ℓ ▸ prefixRealSet_mem_exclusionSets k ℓ.isLt

/-- Predicate that ranking `σk` has top-`#E` product set `E` and `(#E + 1)`-th product `i`. -/
def IsRankingContinuation {N : ℕ} (σk : Equiv.Perm (Fin (N + 1)))
    (E : Finset (Fin N)) (i : Fin N) : Prop :=
  prefixProductSet σk #E = E.image Fin.castSucc ∧
    sortedProduct σk ⟨#E, Nat.lt_succ_of_le (by simpa using card_le_univ E)⟩ = i.castSucc

/-- `IsRankingContinuation σk E i` implies `#E + 1 ≤ numPreferred σk`. -/
theorem card_add_one_le_numPreferred_of_isRankingContinuation {N : ℕ}
    {σk : Equiv.Perm (Fin (N + 1))} {E : Finset (Fin N)} {i : Fin N}
    (h : IsRankingContinuation σk E i) : #E + 1 ≤ numPreferred σk := by
  have hnot : Fin.last N ∉ prefixProductSet σk #E := by rw [h.1]; simp
  rw [mem_prefixProductSet_iff, ← numPreferred_def, not_lt] at hnot
  refine Nat.lt_of_le_of_ne hnot fun hEq ↦ ?_
  have hfin : (⟨#E, Nat.lt_succ_of_le (by simpa using card_le_univ E)⟩ : Fin (N + 1)) =
      ⟨numPreferred σk, (σk (Fin.last N)).isLt⟩ := Fin.ext hEq
  have hlast := sortedProduct_numPreferred σk
  rw [← hfin, h.2] at hlast; exact Fin.castSucc_ne_last i hlast

/-- `IsRankingContinuation σk E i` holds iff `(E, i)` arises from `σk` at preferred position `ℓ`. -/
theorem isRankingContinuation_iff {N : ℕ} {σk : Equiv.Perm (Fin (N + 1))}
    {E : Finset (Fin N)} {i : Fin N} :
    IsRankingContinuation σk E i ↔
      ∃ ℓ : Fin (numPreferred σk), E = prefixRealSet σk ℓ.val ∧ i = prefRealProduct σk ℓ := by
  refine ⟨fun h ↦ ?_, fun ⟨ℓ, hE, hi⟩ ↦ ?_⟩
  · let ℓ : Fin (numPreferred σk) := ⟨#E, card_add_one_le_numPreferred_of_isRankingContinuation h⟩
    refine ⟨ℓ, ?_, Fin.castSucc_injective N ?_⟩
    · have himg : E.image Fin.castSucc = (prefixRealSet σk ℓ.val).image Fin.castSucc := by
        rw [← h.1, image_castSucc_prefixRealSet σk ℓ.isLt.le]
      ext j; simpa using congrArg (j.castSucc ∈ ·) himg
    · rw [castSucc_prefRealProduct, prefProduct_def, ← h.2]; rfl
  · subst hE hi; have hcard := card_prefixRealSet σk ℓ.isLt.le
    exact ⟨by rw [hcard, image_castSucc_prefixRealSet σk ℓ.isLt.le],
      by rw [castSucc_prefRealProduct, prefProduct_def]; exact congrArg _ (Fin.ext hcard)⟩

/-- Probability weight $\lambda_{E,i}$ of an exclusion set and continuation pair `p = (E, i)`. -/
noncomputable def pairProb {N K : ℕ} (σ : Fin K → Equiv.Perm (Fin (N + 1))) (lam : Fin K → ℝ)
    (p : Finset (Fin N) × Fin N) : ℝ :=
  by classical exact ∑ k : Fin K, if IsRankingContinuation (σ k) p.1 p.2 then lam k else 0
lemma pairProb_def {N K : ℕ} (σ : Fin K → Equiv.Perm (Fin (N + 1))) (lam : Fin K → ℝ)
    (p : Finset (Fin N) × Fin N) : pairProb σ lam p =
      (by classical exact ∑ k, if IsRankingContinuation (σ k) p.1 p.2 then lam k else 0) := rfl
@[simp, grind =] lemma pairProb_apply {N K : ℕ} (σ : Fin K → Equiv.Perm (Fin (N + 1)))
    (lam : Fin K → ℝ) (p : Finset (Fin N) × Fin N)
    [DecidablePred fun k : Fin K ↦ IsRankingContinuation (σ k) p.1 p.2] :
    pairProb σ lam p = ∑ k : Fin K, if IsRankingContinuation (σ k) p.1 p.2 then lam k else 0 := by
  classical simp only [pairProb_def]; congr! 2

/-- Per-assortment feasibility `IsExclusionSetZFeasible σ x z` for `z : exclusionSets σ → ℝ`. -/
def IsExclusionSetZFeasible {N K : ℕ} (σ : Fin K → Equiv.Perm (Fin (N + 1)))
    (x : Fin N → ℝ) (z : exclusionSets σ → ℝ) : Prop :=
  (∀ (E : Finset (Fin N)) (i : Fin N) (hp : (E, i) ∈ continuationPairs σ),
    0 ≤ z ⟨insert i E, insert_mem_exclusionSets hp⟩ - z ⟨E, fst_mem_exclusionSets hp⟩ ∧
      z ⟨insert i E, insert_mem_exclusionSets hp⟩ - z ⟨E, fst_mem_exclusionSets hp⟩ ≤ x i) ∧
    (∀ (E : Finset (Fin N)) (i : Fin N) (hp : (E, i) ∈ continuationPairs σ),
      x i ≤ z ⟨insert i E, insert_mem_exclusionSets hp⟩) ∧
    (∀ E : exclusionSets σ, z E ≤ 1) ∧ (∀ h0 : ∅ ∈ exclusionSets σ, z ⟨∅, h0⟩ = 0)
lemma isExclusionSetZFeasible_def {N K : ℕ} (σ : Fin K → Equiv.Perm (Fin (N + 1)))
    (x : Fin N → ℝ) (z : exclusionSets σ → ℝ) :
    IsExclusionSetZFeasible σ x z =
      ((∀ (E : Finset (Fin N)) (i : Fin N) (hp : (E, i) ∈ continuationPairs σ),
        0 ≤ z ⟨insert i E, insert_mem_exclusionSets hp⟩ - z ⟨E, fst_mem_exclusionSets hp⟩ ∧
          z ⟨insert i E, insert_mem_exclusionSets hp⟩ - z ⟨E, fst_mem_exclusionSets hp⟩ ≤ x i) ∧
        (∀ (E : Finset (Fin N)) (i : Fin N) (hp : (E, i) ∈ continuationPairs σ),
          x i ≤ z ⟨insert i E, insert_mem_exclusionSets hp⟩) ∧
        (∀ E : exclusionSets σ, z E ≤ 1) ∧ (∀ h0 : ∅ ∈ exclusionSets σ, z ⟨∅, h0⟩ = 0)) := rfl
@[simp, grind =] lemma isExclusionSetZFeasible_iff {N K : ℕ} {σ : Fin K → Equiv.Perm (Fin (N + 1))}
    {x : Fin N → ℝ} {z : exclusionSets σ → ℝ} :
    IsExclusionSetZFeasible σ x z ↔
      (∀ (E : Finset (Fin N)) (i : Fin N) (hp : (E, i) ∈ continuationPairs σ),
        0 ≤ z ⟨insert i E, insert_mem_exclusionSets hp⟩ - z ⟨E, fst_mem_exclusionSets hp⟩ ∧
          z ⟨insert i E, insert_mem_exclusionSets hp⟩ - z ⟨E, fst_mem_exclusionSets hp⟩ ≤ x i) ∧
        (∀ (E : Finset (Fin N)) (i : Fin N) (hp : (E, i) ∈ continuationPairs σ),
          x i ≤ z ⟨insert i E, insert_mem_exclusionSets hp⟩) ∧
        (∀ E : exclusionSets σ, z E ≤ 1) ∧ (∀ h0 : ∅ ∈ exclusionSets σ, z ⟨∅, h0⟩ = 0) := .rfl

/-- Exclusion set formulation feasibility parameterized over assortment domain `X`. -/
def IsExclusionSetFeasibleOn {N K : ℕ} (σ : Fin K → Equiv.Perm (Fin (N + 1)))
    (X : Set (Fin N → ℝ)) (x : Fin N → ℝ) (z : exclusionSets σ → ℝ) : Prop :=
  x ∈ X ∧ IsExclusionSetZFeasible σ x z
lemma isExclusionSetFeasibleOn_def {N K : ℕ} (σ : Fin K → Equiv.Perm (Fin (N + 1)))
    (X : Set (Fin N → ℝ)) (x : Fin N → ℝ) (z : exclusionSets σ → ℝ) :
    IsExclusionSetFeasibleOn σ X x z = (x ∈ X ∧ IsExclusionSetZFeasible σ x z) := rfl

/-- Exclusion set MIP feasibility over `BinaryRealAssortment N`. -/
def IsExclusionSetFeasible {N K : ℕ} (σ : Fin K → Equiv.Perm (Fin (N + 1)))
    (x : Fin N → ℝ) (z : exclusionSets σ → ℝ) : Prop :=
  IsExclusionSetFeasibleOn σ (BinaryRealAssortment N) x z

/-- Exclusion set LP relaxation feasibility over `RelaxedRealAssortment N`. -/
def IsExclusionSetLPFeasible {N K : ℕ} (σ : Fin K → Equiv.Perm (Fin (N + 1)))
    (x : Fin N → ℝ) (z : exclusionSets σ → ℝ) : Prop :=
  IsExclusionSetFeasibleOn σ (RelaxedRealAssortment N) x z

/-- Objective function of the exclusion set formulation. -/
noncomputable def exclusionSetObjective {N K : ℕ} (r : Fin (N + 1) → ℝ)
    (σ : Fin K → Equiv.Perm (Fin (N + 1))) (lam : Fin K → ℝ) (z : exclusionSets σ → ℝ) : ℝ :=
  ∑ p ∈ (continuationPairs σ).attach, r p.1.2.castSucc * pairProb σ lam p.1 *
    (z ⟨insert p.1.2 p.1.1, insert_mem_exclusionSets p.2⟩ - z ⟨p.1.1, fst_mem_exclusionSets p.2⟩)
lemma exclusionSetObjective_def {N K : ℕ} (r : Fin (N + 1) → ℝ)
    (σ : Fin K → Equiv.Perm (Fin (N + 1))) (lam : Fin K → ℝ) (z : exclusionSets σ → ℝ) :
    exclusionSetObjective r σ lam z =
      ∑ p ∈ (continuationPairs σ).attach, r p.1.2.castSucc * pairProb σ lam p.1 *
        (z ⟨insert p.1.2 p.1.1, insert_mem_exclusionSets p.2⟩ -
          z ⟨p.1.1, fst_mem_exclusionSets p.2⟩) := rfl

/-- Maps a prefix-consistent `y` to the aggregated exclusion set vector `z`. -/
noncomputable def yToExclusionSetZ {N K : ℕ} (σ : Fin K → Equiv.Perm (Fin (N + 1)))
    (y : ∀ k : Fin K, Fin (numPreferred (σ k)) → ℝ) (E : exclusionSets σ) : ℝ :=
  prefixYSum (y (mem_exclusionSets_iff.mp E.2).choose) #E.1

/-- Maps an exclusion set vector `z` back to per-ranking increments `y`. -/
def exclusionSetZToY {N K : ℕ} (σ : Fin K → Equiv.Perm (Fin (N + 1)))
    (z : exclusionSets σ → ℝ) (k : Fin K) (ℓ : Fin (numPreferred (σ k))) : ℝ :=
  z ⟨prefixRealSet (σ k) (ℓ.val + 1), prefixRealSet_mem_exclusionSets k ℓ.isLt⟩ -
    z ⟨prefixRealSet (σ k) ℓ.val, prefixRealSet_mem_exclusionSets k ℓ.isLt.le⟩

/-- Under `IsPrefixEqualityConsistent σ y`, `yToExclusionSetZ σ y` evaluates to `prefixYSum (y k) L`
at every `prefixRealSet (σ k) L` (`L ≤ numPreferred (σ k)`), independent of representative. -/
theorem yToExclusionSetZ_prefixRealSet {N K : ℕ} {σ : Fin K → Equiv.Perm (Fin (N + 1))}
    {y : ∀ k : Fin K, Fin (numPreferred (σ k)) → ℝ} (hcons : IsPrefixEqualityConsistent σ y)
    (k : Fin K) {L : ℕ} (hL : L ≤ numPreferred (σ k))
    (hmem : prefixRealSet (σ k) L ∈ exclusionSets σ) :
    yToExclusionSetZ σ y ⟨prefixRealSet (σ k) L, hmem⟩ = prefixYSum (y k) L := by
  let k₀ := (mem_exclusionSets_iff.mp hmem).choose
  obtain ⟨L₀, hL₀, hEq⟩ := (mem_exclusionSets_iff.mp hmem).choose_spec
  have hcard := card_prefixRealSet (σ k) hL
  have hLL₀ : L = L₀ := by rw [← hcard, hEq, card_prefixRealSet (σ k₀) hL₀]
  change prefixYSum (y k₀) #(prefixRealSet (σ k) L) = prefixYSum (y k) L; rw [hcard]
  rcases Nat.eq_zero_or_pos L with rfl | hpos
  · simp
  · have hEq' := hEq.trans (congrArg (prefixRealSet (σ k₀)) hLL₀.symm)
    refine hcons k₀ k L hpos (hLL₀ ▸ hL₀) ?_
    rw [← image_castSucc_prefixRealSet (σ k₀) (hLL₀ ▸ hL₀), ← hEq',
      image_castSucc_prefixRealSet (σ k) hL]

private lemma prefixYSum_exclusionSetZToY {N K : ℕ} {σ : Fin K → Equiv.Perm (Fin (N + 1))}
    {z : exclusionSets σ → ℝ} (hz0 : ∀ h0 : ∅ ∈ exclusionSets σ, z ⟨∅, h0⟩ = 0) (k : Fin K) :
    ∀ {L : ℕ} (hL : L ≤ numPreferred (σ k)),
      prefixYSum (exclusionSetZToY σ z k) L =
        z ⟨prefixRealSet (σ k) L, prefixRealSet_mem_exclusionSets k hL⟩
  | 0, _ => by
    simp only [prefixYSum_zero]
    have h0 := empty_mem_exclusionSets (σ := σ) (Nat.pos_of_ne_zero fun hK ↦ Fin.elim0 (hK ▸ k))
    rw [show (⟨prefixRealSet (σ k) 0, prefixRealSet_mem_exclusionSets k (Nat.zero_le _)⟩ :
      exclusionSets σ) = ⟨∅, h0⟩ from Subtype.ext (prefixRealSet_zero _), hz0 h0]
  | L + 1, hL => by
    let ℓ : Fin (numPreferred (σ k)) := ⟨L, hL⟩
    have hstep := prefixYSum_succ_sub (exclusionSetZToY σ z k) ℓ
    have ih := prefixYSum_exclusionSetZToY hz0 k ℓ.isLt.le
    change prefixYSum (exclusionSetZToY σ z k) (ℓ.val + 1) = _
    have hdef : exclusionSetZToY σ z k ℓ =
        z ⟨prefixRealSet (σ k) (L + 1), prefixRealSet_mem_exclusionSets k hL⟩ -
          z ⟨prefixRealSet (σ k) L, prefixRealSet_mem_exclusionSets k ℓ.isLt.le⟩ := rfl
    linarith

/-- Forward feasibility preservation from strengthened Mišić `y` to exclusion set `z`. -/
theorem isExclusionSetZFeasible_yToExclusionSetZ {N K : ℕ}
    {σ : Fin K → Equiv.Perm (Fin (N + 1))} {x : Fin N → ℝ}
    {y : ∀ k : Fin K, Fin (numPreferred (σ k)) → ℝ}
    (hcons : IsPrefixEqualityConsistent σ y)
    (hy : ∀ k : Fin K, IsReducedMisicYFeasible (σ k) x (y k)) :
    IsExclusionSetZFeasible σ x (yToExclusionSetZ σ y) := by
  refine ⟨fun E i hp ↦ ?_, fun E i hp ↦ ?_, fun ⟨E, hE⟩ ↦ ?_, fun h0 ↦ ?_⟩
  · obtain ⟨k, ℓ, hEq⟩ := mem_continuationPairs_iff.mp hp; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    rw [show (⟨insert (prefRealProduct (σ k) ℓ) (prefixRealSet (σ k) ℓ.val),
        insert_mem_exclusionSets hp⟩ : exclusionSets σ) =
        ⟨prefixRealSet (σ k) (ℓ.val + 1), prefixRealSet_mem_exclusionSets k ℓ.isLt⟩ from
      Subtype.ext (prefixRealSet_succ (σ k) ℓ).symm,
      yToExclusionSetZ_prefixRealSet hcons k ℓ.isLt,
      yToExclusionSetZ_prefixRealSet hcons k ℓ.isLt.le, prefixYSum_succ_sub]
    exact (isReducedMisicYFeasible_iff.mp (hy k)).2.2 ℓ
  · obtain ⟨k, ℓ, hEq⟩ := mem_continuationPairs_iff.mp hp; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    rw [show (⟨insert (prefRealProduct (σ k) ℓ) (prefixRealSet (σ k) ℓ.val),
        insert_mem_exclusionSets hp⟩ : exclusionSets σ) =
        ⟨prefixRealSet (σ k) (ℓ.val + 1), prefixRealSet_mem_exclusionSets k ℓ.isLt⟩ from
      Subtype.ext (prefixRealSet_succ (σ k) ℓ).symm,
      yToExclusionSetZ_prefixRealSet hcons k ℓ.isLt, ← sum_Iic_eq_prefixYSum_succ]
    exact (isReducedMisicYFeasible_iff.mp (hy k)).2.1 ℓ
  · obtain ⟨k, L, hL, rfl⟩ := mem_exclusionSets_iff.mp hE
    rw [yToExclusionSetZ_prefixRealSet hcons k hL, prefixYSum_def]
    obtain ⟨hsum, _, hbd⟩ := isReducedMisicYFeasible_iff.mp (hy k)
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun m _ _ ↦ (hbd m).1).trans hsum
  · change prefixYSum _ #(∅ : Finset (Fin N)) = 0; simp

/-- Backward feasibility preservation from exclusion set `z` to strengthened Mišić `y`. -/
theorem isExtraMisicY_exclusionSetZToY {N K : ℕ}
    {σ : Fin K → Equiv.Perm (Fin (N + 1))} {x : Fin N → ℝ}
    {z : exclusionSets σ → ℝ} (hz : IsExclusionSetZFeasible σ x z) :
    IsPrefixEqualityConsistent σ (exclusionSetZToY σ z) ∧
      ∀ k : Fin K, IsReducedMisicYFeasible (σ k) x (exclusionSetZToY σ z k) := by
  obtain ⟨hdiff, hpush, hle1, hz0⟩ := isExclusionSetZFeasible_iff.mp hz
  refine ⟨fun k k' L _ hLk hset ↦ ?_, fun k ↦ ?_⟩
  · have hLk' := le_numPreferred_of_prefixProductSet_eq hLk hset
    rw [prefixYSum_exclusionSetZToY hz0 k hLk, prefixYSum_exclusionSetZToY hz0 k' hLk']
    congr 1; apply Subtype.ext
    have himg : (prefixRealSet (σ k) L).image Fin.castSucc =
        (prefixRealSet (σ k') L).image Fin.castSucc := by
      rw [image_castSucc_prefixRealSet (σ k) hLk, hset, image_castSucc_prefixRealSet (σ k') hLk']
    ext j; simpa using congrArg (j.castSucc ∈ ·) himg
  · rw [isReducedMisicYFeasible_iff]
    refine ⟨?_, fun ℓ ↦ ?_, fun ℓ ↦ ?_⟩
    · rw [← prefixYSum_numPreferred, prefixYSum_exclusionSetZToY hz0 k le_rfl]; exact hle1 _
    · have hp := mem_continuationPairs_iff.mpr ⟨k, ℓ, rfl⟩
      rw [sum_Iic_eq_prefixYSum_succ, prefixYSum_exclusionSetZToY hz0 k ℓ.isLt,
        show (⟨prefixRealSet (σ k) (ℓ.val + 1), prefixRealSet_mem_exclusionSets k ℓ.isLt⟩ :
          exclusionSets σ) = ⟨insert (prefRealProduct (σ k) ℓ) (prefixRealSet (σ k) ℓ.val),
            insert_mem_exclusionSets hp⟩ from Subtype.ext (prefixRealSet_succ (σ k) ℓ)]
      exact hpush _ _ hp
    · have hp := mem_continuationPairs_iff.mpr ⟨k, ℓ, rfl⟩
      change 0 ≤ z ⟨prefixRealSet (σ k) (ℓ.val + 1), _⟩ - z ⟨prefixRealSet (σ k) ℓ.val, _⟩ ∧
        z ⟨prefixRealSet (σ k) (ℓ.val + 1), _⟩ - z ⟨prefixRealSet (σ k) ℓ.val, _⟩ ≤ _
      rw [show (⟨prefixRealSet (σ k) (ℓ.val + 1), prefixRealSet_mem_exclusionSets k ℓ.isLt⟩ :
          exclusionSets σ) = ⟨insert (prefRealProduct (σ k) ℓ) (prefixRealSet (σ k) ℓ.val),
            insert_mem_exclusionSets hp⟩ from Subtype.ext (prefixRealSet_succ (σ k) ℓ)]
      exact hdiff _ _ hp

/-- **Fiber equivalence between the strengthened Mišić formulation and the exclusion set
formulation** for any `x : Fin N → ℝ`. -/
noncomputable def extraMisicYEquivExclusionSetZ {N K : ℕ}
    (σ : Fin K → Equiv.Perm (Fin (N + 1))) (x : Fin N → ℝ) :
    {y : ∀ k : Fin K, Fin (numPreferred (σ k)) → ℝ //
      IsPrefixEqualityConsistent σ y ∧ ∀ k : Fin K, IsReducedMisicYFeasible (σ k) x (y k)} ≃
    {z : exclusionSets σ → ℝ // IsExclusionSetZFeasible σ x z} where
  toFun y := ⟨yToExclusionSetZ σ y.1, isExclusionSetZFeasible_yToExclusionSetZ y.2.1 y.2.2⟩
  invFun z := ⟨exclusionSetZToY σ z.1, isExtraMisicY_exclusionSetZToY z.2⟩
  left_inv y := by
    ext k ℓ
    change yToExclusionSetZ σ y.1 ⟨prefixRealSet (σ k) (ℓ.val + 1), _⟩ -
      yToExclusionSetZ σ y.1 ⟨prefixRealSet (σ k) ℓ.val, _⟩ = y.1 k ℓ
    rw [yToExclusionSetZ_prefixRealSet y.2.1 k ℓ.isLt,
      yToExclusionSetZ_prefixRealSet y.2.1 k ℓ.isLt.le, prefixYSum_succ_sub]
  right_inv z := by
    ext ⟨E, hE⟩
    change yToExclusionSetZ σ (exclusionSetZToY σ z.1) ⟨E, hE⟩ = z.1 ⟨E, hE⟩
    obtain ⟨k, L, hL, hE_eq⟩ := mem_exclusionSets_iff.mp hE
    rw [show (⟨E, hE⟩ : exclusionSets σ) =
        ⟨prefixRealSet (σ k) L, prefixRealSet_mem_exclusionSets k hL⟩ from Subtype.ext hE_eq,
      yToExclusionSetZ_prefixRealSet (isExtraMisicY_exclusionSetZToY z.2).1 k hL,
      prefixYSum_exclusionSetZToY (isExclusionSetZFeasible_iff.mp z.2).2.2.2 k hL]

/-- Objective preservation from `exclusionSetObjective` to `reducedMisicObjective`. -/
theorem exclusionSetObjective_eq_reducedMisicObjective {N K : ℕ} (r : Fin (N + 1) → ℝ)
    (σ : Fin K → Equiv.Perm (Fin (N + 1))) (lam : Fin K → ℝ) (z : exclusionSets σ → ℝ) :
    exclusionSetObjective r σ lam z =
      reducedMisicObjective r σ lam (exclusionSetZToY σ z) := by
  classical
  rw [exclusionSetObjective_def, reducedMisicObjective_def]
  have hinner : ∀ p : {p // p ∈ continuationPairs σ},
      r p.1.2.castSucc * pairProb σ lam p.1 *
          (z ⟨insert p.1.2 p.1.1, insert_mem_exclusionSets p.2⟩ -
            z ⟨p.1.1, fst_mem_exclusionSets p.2⟩) =
        ∑ k : Fin K, ∑ ℓ : Fin (numPreferred (σ k)),
          if p.1 = (prefixRealSet (σ k) ℓ.val, prefRealProduct (σ k) ℓ) then
            r (prefProduct (σ k) ℓ.castSucc) * exclusionSetZToY σ z k ℓ * lam k
          else 0 := fun p ↦ by
    rw [pairProb_apply, mul_sum, sum_mul]; refine sum_congr rfl fun k _ ↦ ?_
    split_ifs with hcont
    · obtain ⟨ℓ₀, hE, hi⟩ := isRankingContinuation_iff.mp hcont
      rw [sum_eq_single ℓ₀]
      · rw [ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (Prod.ext hE hi))]
        have hs1 : (⟨insert p.1.2 p.1.1, insert_mem_exclusionSets p.2⟩ : exclusionSets σ) =
            ⟨prefixRealSet (σ k) (ℓ₀.val + 1), prefixRealSet_mem_exclusionSets k ℓ₀.isLt⟩ := by
          apply Subtype.ext; simp [hE, hi, prefixRealSet_succ]
        have hs2 : (⟨p.1.1, fst_mem_exclusionSets p.2⟩ : exclusionSets σ) =
            ⟨prefixRealSet (σ k) ℓ₀.val, prefixRealSet_mem_exclusionSets k ℓ₀.isLt.le⟩ :=
          Subtype.ext hE
        have hexcl : z ⟨insert p.1.2 p.1.1, insert_mem_exclusionSets p.2⟩ -
            z ⟨p.1.1, fst_mem_exclusionSets p.2⟩ = exclusionSetZToY σ z k ℓ₀ := by
          rw [hs1, hs2]; rfl
        rw [hexcl, hi, castSucc_prefRealProduct]; ring
      · intro ℓ _ hne; rw [ite_eq_right_iff]; intro hp_eq
        have h1 := hE.symm.trans (congrArg Prod.fst hp_eq)
        have hv : ℓ₀.val = ℓ.val := by
          rw [← card_prefixRealSet (σ k) ℓ₀.isLt.le, h1, card_prefixRealSet (σ k) ℓ.isLt.le]
        exact False.elim (hne (Fin.ext hv).symm)
      · exact fun hnot ↦ False.elim (hnot (mem_univ ℓ₀))
    · rw [mul_zero, zero_mul]
      exact (sum_eq_zero fun ℓ _ ↦ ite_eq_right_iff.mpr fun hp_eq ↦ False.elim (hcont
        (isRankingContinuation_iff.mpr ⟨ℓ, congrArg Prod.fst hp_eq, congrArg Prod.snd hp_eq⟩))).symm
  simp_rw [hinner]; rw [sum_comm]; refine sum_congr rfl fun k _ ↦ ?_
  rw [sum_comm]; refine sum_congr rfl fun ℓ _ ↦ ?_
  let q : {p // p ∈ continuationPairs σ} :=
    ⟨(prefixRealSet (σ k) ℓ.val, prefRealProduct (σ k) ℓ),
      mem_continuationPairs_iff.mpr ⟨k, ℓ, rfl⟩⟩
  rw [sum_eq_single q]
  · simp [q]
  · intro p _ hne; exact ite_eq_right_iff.mpr fun hEq ↦ False.elim (hne (Subtype.ext hEq))
  · exact fun hnot ↦ False.elim (hnot (mem_attach _ q))

/-- Objective identity on `yToExclusionSetZ` for prefix-consistent `y`. -/
theorem exclusionSetObjective_yToExclusionSetZ {N K : ℕ} (r : Fin (N + 1) → ℝ)
    (σ : Fin K → Equiv.Perm (Fin (N + 1))) (lam : Fin K → ℝ)
    {y : ∀ k : Fin K, Fin (numPreferred (σ k)) → ℝ} (hcons : IsPrefixEqualityConsistent σ y) :
    exclusionSetObjective r σ lam (yToExclusionSetZ σ y) = reducedMisicObjective r σ lam y := by
  rw [exclusionSetObjective_eq_reducedMisicObjective]
  congr 1; ext k ℓ
  change yToExclusionSetZ σ y ⟨prefixRealSet (σ k) (ℓ.val + 1), _⟩ -
    yToExclusionSetZ σ y ⟨prefixRealSet (σ k) ℓ.val, _⟩ = y k ℓ
  rw [yToExclusionSetZ_prefixRealSet hcons k ℓ.isLt,
    yToExclusionSetZ_prefixRealSet hcons k ℓ.isLt.le, prefixYSum_succ_sub]

/-- **Equivalence of the strengthened Mišić formulation and the exclusion set formulation** over
any assortment domain `X : Set (Fin N → ℝ)`, preserving `x` and objective values. -/
noncomputable def extraMisicEquivExclusionSet {N K : ℕ}
    (σ : Fin K → Equiv.Perm (Fin (N + 1))) (X : Set (Fin N → ℝ)) :
    {xy : (Fin N → ℝ) × (∀ k : Fin K, Fin (numPreferred (σ k)) → ℝ) //
      IsExtraMisicFeasibleOn σ X xy.1 xy.2} ≃
    {xz : (Fin N → ℝ) × (exclusionSets σ → ℝ) //
      IsExclusionSetFeasibleOn σ X xz.1 xz.2} where
  toFun xy := ⟨(xy.1.1, (extraMisicYEquivExclusionSetZ σ xy.1.1 ⟨xy.1.2, xy.2.2⟩).1),
    xy.2.1, (extraMisicYEquivExclusionSetZ σ xy.1.1 ⟨xy.1.2, xy.2.2⟩).2⟩
  invFun xz := ⟨(xz.1.1, (extraMisicYEquivExclusionSetZ σ xz.1.1).symm ⟨xz.1.2, xz.2.2⟩),
    xz.2.1, ((extraMisicYEquivExclusionSetZ σ xz.1.1).symm ⟨xz.1.2, xz.2.2⟩).2⟩
  left_inv xy := Subtype.ext (Prod.ext rfl (congrArg Subtype.val
    ((extraMisicYEquivExclusionSetZ σ xy.1.1).left_inv ⟨xy.1.2, xy.2.2⟩)))
  right_inv xz := Subtype.ext (Prod.ext rfl (congrArg Subtype.val
    ((extraMisicYEquivExclusionSetZ σ xz.1.1).right_inv ⟨xz.1.2, xz.2.2⟩)))

/-- **Binary `max` interpretation of exclusion set variables**. -/
theorem exclusionSetZ_eq_ite_of_binary {N K : ℕ} {σ : Fin K → Equiv.Perm (Fin (N + 1))}
    {x : Fin N → ℝ} (hx : x ∈ BinaryRealAssortment N)
    {z : exclusionSets σ → ℝ} (hz : IsExclusionSetZFeasible σ x z)
    (E : exclusionSets σ) [Decidable (∃ j ∈ E.1, x j = 1)] :
    z E = if ∃ j ∈ E.1, x j = 1 then 1 else 0 := by
  classical
  obtain ⟨_, hy⟩ := isExtraMisicY_exclusionSetZToY hz
  obtain ⟨k, L, hL, hE⟩ := mem_exclusionSets_iff.mp E.2
  have hz_eq : z E = prefixYSum (exclusionSetZToY σ z k) L := by
    rw [show E = ⟨prefixRealSet (σ k) L, prefixRealSet_mem_exclusionSets k hL⟩ from Subtype.ext hE,
      prefixYSum_exclusionSetZToY (isExclusionSetZFeasible_iff.mp hz).2.2.2 k hL]
  rw [hz_eq, prefixYSum_def, sum_filter_lt_eq_ite_of_binary hx (hy k) L]
  exact if_congr (by simp [hE, prefixRealSet_def]) rfl rfl

/-- **Exclusion-set increment interpretation on binary assortments**. -/
theorem exclusionSetZ_diff_eq_one_iff_of_binary {N K : ℕ} {σ : Fin K → Equiv.Perm (Fin (N + 1))}
    {x : Fin N → ℝ} (hx : x ∈ BinaryRealAssortment N)
    {z : exclusionSets σ → ℝ} (hz : IsExclusionSetZFeasible σ x z)
    {E : Finset (Fin N)} {i : Fin N} (hp : (E, i) ∈ continuationPairs σ) :
    (z ⟨insert i E, insert_mem_exclusionSets hp⟩ - z ⟨E, fst_mem_exclusionSets hp⟩ = 0 ∨
      z ⟨insert i E, insert_mem_exclusionSets hp⟩ - z ⟨E, fst_mem_exclusionSets hp⟩ = 1) ∧
    (z ⟨insert i E, insert_mem_exclusionSets hp⟩ - z ⟨E, fst_mem_exclusionSets hp⟩ = 1 ↔
      (∀ j ∈ E, x j = 0) ∧ x i = 1) := by
  classical
  rw [exclusionSetZ_eq_ite_of_binary hx hz, exclusionSetZ_eq_ite_of_binary hx hz]
  by_cases hexIns : ∃ j' ∈ insert i E, x j' = 1 <;>
    by_cases hexE : ∃ j ∈ E, x j = 1 <;> simp only [hexIns, hexE, ↓reduceIte]
  · obtain ⟨j, hj, hxj⟩ := hexE
    refine ⟨Or.inl (by ring), ?_⟩; rw [sub_self]; simp only [zero_ne_one, false_iff, not_and]
    intro hall; linarith [hall j hj]
  · rw [sub_zero]; obtain ⟨j', hj', hxj'⟩ := hexIns
    have hxi1 : x i = 1 :=
      (mem_insert.mp hj').elim (· ▸ hxj') fun hjE ↦ False.elim (hexE ⟨j', hjE, hxj'⟩)
    have hall0 : ∀ j ∈ E, x j = 0 := fun j hj ↦ by
      push Not at hexE; exact (hx j).resolve_right (hexE j hj)
    exact ⟨Or.inr rfl, iff_of_true rfl ⟨hall0, hxi1⟩⟩
  · obtain ⟨j, hj, hxj⟩ := hexE; exact False.elim (hexIns ⟨j, mem_insert_of_mem hj, hxj⟩)
  · rw [sub_zero]; refine ⟨Or.inl rfl, ?_⟩; simp only [zero_ne_one, false_iff, not_and]
    exact fun _ hxi1 ↦ hexIns ⟨i, mem_insert_self i E, hxi1⟩

/-- Lower bound `#(exclusionSets σ) - 1 ≤ #(continuationPairs σ)`. -/
theorem card_exclusionSets_sub_one_le_card_continuationPairs {N K : ℕ}
    (σ : Fin K → Equiv.Perm (Fin (N + 1))) : #(exclusionSets σ) - 1 ≤ #(continuationPairs σ) := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp [exclusionSets_def]
  · have hsub : (exclusionSets σ).erase ∅ ⊆
        (continuationPairs σ).image (fun p ↦ insert p.2 p.1) := fun F hF ↦ by
      obtain ⟨hF_ne, hF_mem⟩ := mem_erase.mp hF
      obtain ⟨k, L, hL, rfl⟩ := mem_exclusionSets_iff.mp hF_mem
      have hL_pos : 0 < L := Nat.pos_of_ne_zero fun h0 ↦ hF_ne (h0 ▸ prefixRealSet_zero _)
      let ℓ : Fin (numPreferred (σ k)) := ⟨L - 1, by omega⟩
      refine mem_image.mpr ⟨(prefixRealSet (σ k) ℓ.val, prefRealProduct (σ k) ℓ),
        mem_continuationPairs_iff.mpr ⟨k, ℓ, rfl⟩, ?_⟩
      change insert (prefRealProduct (σ k) ℓ) (prefixRealSet (σ k) ℓ.val) = _
      rw [← prefixRealSet_succ]; exact congrArg (prefixRealSet (σ k)) (Nat.sub_add_cancel hL_pos)
    calc #(exclusionSets σ) - 1
      _ = #((exclusionSets σ).erase ∅) := (card_erase_of_mem (empty_mem_exclusionSets hK)).symm
      _ ≤ #((continuationPairs σ).image (fun p ↦ insert p.2 p.1)) := card_le_card hsub
      _ ≤ #(continuationPairs σ) := card_image_le

/-- Upper bound `#(continuationPairs σ) ≤ ∑ k : Fin K, numPreferred (σ k)`. -/
theorem card_continuationPairs_le_sum_numPreferred {N K : ℕ}
    (σ : Fin K → Equiv.Perm (Fin (N + 1))) :
    #(continuationPairs σ) ≤ ∑ k : Fin K, numPreferred (σ k) := by
  rw [continuationPairs_def]
  exact card_biUnion_le.trans (sum_le_sum fun k _ ↦ card_image_le.trans (by simp))

/-- Asymptotic variable bound `#(exclusionSets σ) ≤ 2 ^ N`. -/
theorem card_exclusionSets_le_two_pow {N K : ℕ} (σ : Fin K → Equiv.Perm (Fin (N + 1))) :
    #(exclusionSets σ) ≤ 2 ^ N := (card_le_univ _).trans_eq (by simp)

/-- Asymptotic pair bound `#(continuationPairs σ) ≤ N * 2 ^ N`. -/
theorem card_continuationPairs_le_mul_two_pow {N K : ℕ} (σ : Fin K → Equiv.Perm (Fin (N + 1))) :
    #(continuationPairs σ) ≤ N * 2 ^ N := (card_le_univ _).trans_eq (by simp [Nat.mul_comm])

/-! ### 4. Comparison Under Unit Cardinality Budget -/

/-- Family of assortments offering at most one real product (`Fin.last N ∈ S ∧ #S ≤ 2`). -/
def UnitBudgetAssortmentFamily (N : ℕ) : Set (Finset (Fin (N + 1))) := {S | Fin.last N ∈ S ∧ #S ≤ 2}
/-- Binary real-product vectors satisfying the unit cardinality budget `∑ i, x i ≤ 1`. -/
def UnitBudgetBinaryAssortment (N : ℕ) : Set (Fin N → ℝ) :=
  {x | (∀ i : Fin N, x i = 0 ∨ x i = 1) ∧ ∑ i : Fin N, x i ≤ 1}
/-- Relaxed real-product vectors in `[0, 1]^N` satisfying the unit cardinality budget. -/
def UnitBudgetRelaxedAssortment (N : ℕ) : Set (Fin N → ℝ) :=
  {x | (∀ i : Fin N, 0 ≤ x i ∧ x i ≤ 1) ∧ ∑ i : Fin N, x i ≤ 1}

/-- Correspondence between `UnitBudgetAssortmentFamily N` and `UnitBudgetBinaryAssortment N`. -/
theorem unitBudget_assortmentIndicator_iff {N : ℕ} {S : Finset (Fin (N + 1))} :
    S ∈ UnitBudgetAssortmentFamily N ↔
      Fin.last N ∈ S ∧
      (fun i : Fin N ↦ assortmentIndicator S i.castSucc) ∈ UnitBudgetBinaryAssortment N := by
  have hrew : (∑ i : Fin N, assortmentIndicator S i.castSucc) =
      (#(univ.filter fun i : Fin N ↦ i.castSucc ∈ S) : ℝ) := by
    simp [assortmentIndicator_apply, sum_boole]
  refine ⟨fun ⟨hlast, hcard⟩ ↦ ⟨hlast, fun i ↦ by by_cases hi : i.castSucc ∈ S <;> simp [hi], ?_⟩,
    fun ⟨hlast, _, hsum⟩ ↦ ⟨hlast, ?_⟩⟩
  · have hsub : (univ.filter fun i : Fin N ↦ i.castSucc ∈ S).image Fin.castSucc ⊆
        S.erase (Fin.last N) := fun j hj ↦ by
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
      exact mem_erase.mpr ⟨Fin.castSucc_ne_last i, (mem_filter.mp hi).2⟩
    have h1 := card_le_card hsub
    rw [card_image_of_injective _ (Fin.castSucc_injective N), card_erase_of_mem hlast] at h1
    rw [hrew]; exact_mod_cast (by omega : #(univ.filter fun i : Fin N ↦ i.castSucc ∈ S) ≤ 1)
  · rw [hrew] at hsum
    have hc : #(univ.filter fun i : Fin N ↦ i.castSucc ∈ S) ≤ 1 := by exact_mod_cast hsum
    have hS : S ⊆ insert (Fin.last N)
        ((univ.filter fun i : Fin N ↦ i.castSucc ∈ S).image Fin.castSucc) := fun j ↦
      Fin.lastCases (fun _ ↦ mem_insert_self _ _)
        (fun i hi ↦ mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ i, hi⟩))) j
    have h1 := (card_le_card hS).trans (card_insert_le _ _)
    rw [card_image_of_injective _ (Fin.castSucc_injective N)] at h1; omega

/-- Closed-form linear objective for a single-product budget on `x : Fin N → ℝ`. -/
def unitBudgetLinearObj {N K : ℕ} (r : Fin (N + 1) → ℝ)
    (σ : Fin K → Equiv.Perm (Fin (N + 1))) (lam : Fin K → ℝ) (x : Fin N → ℝ) : ℝ :=
  ∑ k : Fin K, ∑ ℓ : Fin (numPreferred (σ k)),
    r (prefProduct (σ k) ℓ.castSucc) * x (prefRealProduct (σ k) ℓ) * lam k

/-- Under `x ∈ UnitBudgetRelaxedAssortment N`, `y k ℓ = x (prefRealProduct (σ k) ℓ)` is feasible
for the strengthened (and reduced) Mišić LP and attains `unitBudgetLinearObj r σ lam x`. -/
theorem unitBudget_reducedMisic_fiber_max {N K : ℕ} {r : Fin (N + 1) → ℝ}
    (hr : IsAssortmentRevenue r) (σ : Fin K → Equiv.Perm (Fin (N + 1)))
    {lam : Fin K → ℝ} (hlam : ∀ k, 0 ≤ lam k) {x : Fin N → ℝ}
    (hx : x ∈ UnitBudgetRelaxedAssortment N) :
    IsExtraMisicFeasibleOn σ (UnitBudgetRelaxedAssortment N) x
      (fun k ℓ ↦ x (prefRealProduct (σ k) ℓ)) ∧
    reducedMisicObjective r σ lam (fun k ℓ ↦ x (prefRealProduct (σ k) ℓ)) =
      unitBudgetLinearObj r σ lam x ∧
    (∀ y, IsReducedMisicFeasibleOn σ (UnitBudgetRelaxedAssortment N) x y →
      reducedMisicObjective r σ lam y ≤ unitBudgetLinearObj r σ lam x) := by
  have hcons : IsPrefixEqualityConsistent σ (fun k ℓ ↦ x (prefRealProduct (σ k) ℓ)) := by
    intro k k' L _ hLk hset
    have hLk' := le_numPreferred_of_prefixProductSet_eq hLk hset
    have hsum_eq : ∀ k₀, prefixYSum (fun ℓ ↦ x (prefRealProduct (σ k₀) ℓ)) L =
        ∑ j ∈ prefixRealSet (σ k₀) L, x j := fun k₀ ↦ by
      rw [prefixYSum_def, prefixRealSet_def,
        sum_image fun a _ b _ hab ↦ prefRealProduct_injective (σ k₀) hab]
    have himg : (prefixRealSet (σ k) L).image Fin.castSucc =
        (prefixRealSet (σ k') L).image Fin.castSucc := by
      rw [image_castSucc_prefixRealSet (σ k) hLk, hset, image_castSucc_prefixRealSet (σ k') hLk']
    have hreal : prefixRealSet (σ k) L = prefixRealSet (σ k') L := by
      ext j; simpa using congrArg (j.castSucc ∈ ·) himg
    rw [hsum_eq k, hsum_eq k', hreal]
  have hy : ∀ k, IsReducedMisicYFeasible (σ k) x (fun ℓ ↦ x (prefRealProduct (σ k) ℓ)) :=
    fun k ↦ isReducedMisicYFeasible_iff.mpr
      ⟨(sum_image fun a _ b _ hab ↦ prefRealProduct_injective (σ k) hab).symm.le.trans
        ((sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ ↦ (hx.1 j).1).trans hx.2),
       fun ℓ ↦ single_le_sum (fun m _ ↦ (hx.1 _).1) (mem_Iic.mpr le_rfl),
       fun ℓ ↦ ⟨(hx.1 _).1, le_rfl⟩⟩
  refine ⟨⟨hx, hcons, hy⟩, rfl, fun y ⟨_, hy'⟩ ↦ sum_le_sum fun k _ ↦ sum_le_sum fun ℓ _ ↦ ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (((isReducedMisicYFeasible_iff.mp (hy' k)).2.2 ℓ).2) (hr.nonneg _)) (hlam k)

/-- Under `x ∈ UnitBudgetRelaxedAssortment N`, `z E = ∑ j ∈ E.1, x j` is feasible for the exclusion
set LP and attains `unitBudgetLinearObj r σ lam x`. -/
theorem unitBudget_exclusionSet_fiber_max {N K : ℕ} {r : Fin (N + 1) → ℝ}
    (hr : IsAssortmentRevenue r) (σ : Fin K → Equiv.Perm (Fin (N + 1)))
    {lam : Fin K → ℝ} (hlam : ∀ k, 0 ≤ lam k) {x : Fin N → ℝ}
    (hx : x ∈ UnitBudgetRelaxedAssortment N) :
    IsExclusionSetFeasibleOn σ (UnitBudgetRelaxedAssortment N) x (fun E ↦ ∑ j ∈ E.1, x j) ∧
    exclusionSetObjective r σ lam (fun E ↦ ∑ j ∈ E.1, x j) = unitBudgetLinearObj r σ lam x ∧
    (∀ z, IsExclusionSetFeasibleOn σ (UnitBudgetRelaxedAssortment N) x z →
      exclusionSetObjective r σ lam z ≤ unitBudgetLinearObj r σ lam x) := by
  obtain ⟨⟨_, hcons, hy⟩, hobj, hmax⟩ := unitBudget_reducedMisic_fiber_max hr σ hlam hx
  have hz_eq : yToExclusionSetZ σ (fun k ℓ ↦ x (prefRealProduct (σ k) ℓ)) =
      fun E ↦ ∑ j ∈ E.1, x j := by
    ext ⟨E, hE⟩; obtain ⟨k, L, hL, hE_eq⟩ := mem_exclusionSets_iff.mp hE
    change yToExclusionSetZ σ _ ⟨E, hE⟩ = ∑ j ∈ E, x j
    rw [show (⟨E, hE⟩ : exclusionSets σ) =
        ⟨prefixRealSet (σ k) L, prefixRealSet_mem_exclusionSets k hL⟩ from Subtype.ext hE_eq,
      yToExclusionSetZ_prefixRealSet hcons k hL, hE_eq, prefixYSum_def, prefixRealSet_def,
      sum_image fun a _ b _ hab ↦ prefRealProduct_injective (σ k) hab]
  refine ⟨⟨hx, hz_eq ▸ isExclusionSetZFeasible_yToExclusionSetZ hcons hy⟩,
    by rw [← hz_eq, exclusionSetObjective_yToExclusionSetZ r σ lam hcons, hobj], fun z ⟨_, hz⟩ ↦ ?_⟩
  rw [exclusionSetObjective_eq_reducedMisicObjective]
  exact hmax _ ⟨hx, (isExtraMisicY_exclusionSetZToY hz).2⟩

/-- **Equivalence and integrality of the LP relaxations under a unit cardinality budget**. -/
theorem unitBudget_lp_equivalence_and_integrality {N K : ℕ} {r : Fin (N + 1) → ℝ}
    (hr : IsAssortmentRevenue r) (σ : Fin K → Equiv.Perm (Fin (N + 1)))
    {lam : Fin K → ℝ} (hlam : ∀ k, 0 ≤ lam k) :
    (∀ x ∈ UnitBudgetRelaxedAssortment N,
      (∀ x' y', IsReducedMisicFeasibleOn σ (UnitBudgetRelaxedAssortment N) x' y' →
        reducedMisicObjective r σ lam y' ≤ unitBudgetLinearObj r σ lam x) ↔
      (∀ x' z', IsExclusionSetFeasibleOn σ (UnitBudgetRelaxedAssortment N) x' z' →
        exclusionSetObjective r σ lam z' ≤ unitBudgetLinearObj r σ lam x)) ∧
    ∃ (xStar : Fin N → ℝ) (yStar : ∀ k : Fin K, Fin (numPreferred (σ k)) → ℝ)
      (zStar : exclusionSets σ → ℝ),
      xStar ∈ UnitBudgetBinaryAssortment N ∧
      (∀ k ℓ, yStar k ℓ = 0 ∨ yStar k ℓ = 1) ∧ (∀ E, zStar E = 0 ∨ zStar E = 1) ∧
      IsReducedMisicFeasibleOn σ (UnitBudgetBinaryAssortment N) xStar yStar ∧
      IsExclusionSetFeasibleOn σ (UnitBudgetBinaryAssortment N) xStar zStar ∧
      reducedMisicObjective r σ lam yStar = exclusionSetObjective r σ lam zStar ∧
      (∀ x y, IsReducedMisicFeasibleOn σ (UnitBudgetRelaxedAssortment N) x y →
        reducedMisicObjective r σ lam y ≤ reducedMisicObjective r σ lam yStar) ∧
      (∀ x z, IsExclusionSetFeasibleOn σ (UnitBudgetRelaxedAssortment N) x z →
        exclusionSetObjective r σ lam z ≤ exclusionSetObjective r σ lam zStar) := by
  refine ⟨fun x _ ↦ ⟨fun h x' z' hxz ↦ ?_, fun h x' y' hxy ↦ ?_⟩, ?_⟩
  · obtain ⟨hex, hval, _⟩ := unitBudget_reducedMisic_fiber_max hr σ hlam hxz.1
    exact ((unitBudget_exclusionSet_fiber_max hr σ hlam hxz.1).2.2 z' hxz).trans
      (hval.symm.trans_le (h x' _ hex.to_isReducedMisicFeasibleOn))
  · obtain ⟨hzf, hval, _⟩ := unitBudget_exclusionSet_fiber_max hr σ hlam hxy.1
    exact ((unitBudget_reducedMisic_fiber_max hr σ hlam hxy.1).2.2 y' hxy).trans
      (hval.symm.trans_le (h x' _ hzf))
  · classical
    have hex_opt : ∃ xStar ∈ UnitBudgetBinaryAssortment N,
        (∀ E : exclusionSets σ, (∑ j ∈ E.1, xStar j) = 0 ∨ (∑ j ∈ E.1, xStar j) = 1) ∧
        ∀ x ∈ UnitBudgetRelaxedAssortment N,
          unitBudgetLinearObj r σ lam x ≤ unitBudgetLinearObj r σ lam xStar := by
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · exact ⟨0, ⟨fun i ↦ i.elim0, by simp⟩, fun E ↦ Or.inl (sum_eq_zero fun j _ ↦ j.elim0),
          fun x _ ↦ (congrArg _ (funext fun i ↦ i.elim0)).le⟩
      · let w : Fin N → ℝ := fun i ↦ unitBudgetLinearObj r σ lam (Pi.single i 1)
        have hw0 : ∀ i, 0 ≤ w i := fun i ↦ sum_nonneg fun k _ ↦ sum_nonneg fun ℓ _ ↦
          mul_nonneg (mul_nonneg (hr.nonneg _) (by simp [Pi.single_apply]; split_ifs <;> norm_num))
            (hlam k)
        have hlin : ∀ x : Fin N → ℝ, unitBudgetLinearObj r σ lam x = ∑ i, x i * w i := fun x ↦ by
          have hxs : ∀ j : Fin N, x j = ∑ i, x i * (Pi.single i (1 : ℝ) : Fin N → ℝ) j :=
            fun j ↦ by simp [Pi.single_apply]
          simp only [unitBudgetLinearObj, w]
          conv_lhs => enter [2, k, 2, ℓ]; rw [hxs (prefRealProduct (σ k) ℓ)]
          simp only [mul_sum, sum_mul]; rw [sum_comm]; refine sum_congr rfl fun i _ ↦ ?_
          rw [sum_comm]; exact sum_congr rfl fun k _ ↦ sum_congr rfl fun ℓ _ ↦ by ring
        obtain ⟨iStar, _, hiMax⟩ := exists_max_image univ w ⟨⟨0, hN⟩, mem_univ _⟩
        refine ⟨Pi.single iStar 1, ⟨fun i ↦ by by_cases h : i = iStar <;> simp [h], by simp⟩,
          fun E ↦ by by_cases hm : iStar ∈ E.1 <;> simp [Pi.single_apply, hm], fun x hx ↦ ?_⟩
        rw [hlin x, hlin (Pi.single iStar 1), show ∑ i, (Pi.single iStar (1 : ℝ) : Fin N → ℝ) i *
          w i = w iStar by simp [Pi.single_apply]]
        calc ∑ i, x i * w i ≤ ∑ i, x i * w iStar :=
              sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hiMax i (mem_univ i)) (hx.1 i).1
          _ = (∑ i, x i) * w iStar := (sum_mul _ _ _).symm
          _ ≤ 1 * w iStar := mul_le_mul_of_nonneg_right hx.2 (hw0 iStar)
          _ = w iStar := one_mul _
    obtain ⟨xStar, hx_bin, hz_bin, hdom⟩ := hex_opt
    have hx_rel : xStar ∈ UnitBudgetRelaxedAssortment N :=
      ⟨binaryRealAssortment_subset_relaxedRealAssortment N hx_bin.1, hx_bin.2⟩
    obtain ⟨hextra, hy_obj, _⟩ := unitBudget_reducedMisic_fiber_max hr σ hlam hx_rel
    obtain ⟨hz_feas, hz_obj, _⟩ := unitBudget_exclusionSet_fiber_max hr σ hlam hx_rel
    exact ⟨xStar, _, _, hx_bin, fun k ℓ ↦ hx_bin.1 _, hz_bin,
      ⟨hx_bin, hextra.2.2⟩, ⟨hx_bin, hz_feas.2⟩, hy_obj.trans hz_obj.symm,
      fun x y hxy ↦ ((unitBudget_reducedMisic_fiber_max hr σ hlam hxy.1).2.2 y hxy).trans
        ((hdom x hxy.1).trans_eq hy_obj.symm),
      fun x z hxz ↦ ((unitBudget_exclusionSet_fiber_max hr σ hlam hxz.1).2.2 z hxz).trans
        ((hdom x hxz.1).trans_eq hz_obj.symm)⟩
end Papers.arxiv_2510_00850
