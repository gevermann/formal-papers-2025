module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jugal Garg, Aniket Murhekar, "Existence of
   2-EFX Allocations of Chores", arXiv:2507.19461, https://arxiv.org/abs/2507.19461. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.GameTheory.FairDivision.Indivisible.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for 2-EFX Allocations of Chores

This module formalizes the core mathematical model and definitions from Section 2 and Section 3
of Jugal Garg and Aniket Murhekar, *"Existence of 2-EFX Allocations of Chores"*
(`arXiv:2507.19461`), reusing `Cslib.GameTheory.FairDivision.Indivisible.BundleAllocation` as
the canonical carrier for integral indivisible-item allocations.

## Main definitions

* `ChoreInstance`: an additive chore division instance with `n` agents, `m` chores, and strictly
  positive disutilities `d_{ij} > 0` (Section 2).
* `ChoreInstance.bundleDisutility`, `ChoreInstance.exclMinDisutility`: additive bundle disutility
  `d_i(S)` and least-chore-excluded disutility `\hat{d}_i(S)`.
* `ChoreInstance.IsLambdaEFk`, `ChoreInstance.IsLambdaEFX`, `ChoreInstance.IsEFX`,
  `ChoreInstance.IsEF1`, `ChoreInstance.IsPO`, `ChoreInstance.IsFPO`: fairness and efficiency
  notions for chores (Section 2).
* `ChoreInstance.IsMPBFrac`, `ChoreInstance.IsMPB`, `ChoreInstance.IsCE`,
  `ChoreInstance.IsEREquilibrium`, `IsAlphaPEFk`, `IsAlphaPEFX`, `IsPEF1`: Fisher market MPB
  conditions, competitive equilibria, earning-restricted equilibria, and price-envy-freeness
  (Section 2, Definition 1 `def:pef1`).
* `ChoreInstance.IsEFXFriendlyWith`, `ChoreInstance.IsEFXFriendly`,
  `ChoreInstance.IsWeaklyEFXFriendlyWith`, `ChoreInstance.IsWeaklyEFXFriendly`, `choreSwap`:
  (weakly) `λ`-EFX-friendly allocations and chore swaps (Section 3, Definitions 2–4
  `def:efx-friendly`, `def:chore-swap`, `def:weak-efx-friendly`).
-/

public section

namespace Papers.arxiv_2507_19461

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Chore division instances and bundle disutilities -/

/-- A chore division instance with `n` agents (`Fin n`) and `m` indivisible chores (`Fin m`),
where each agent `i` has strictly positive additive disutility `disutility i j > 0` for chore `j`
(Section 2, `main.tex:199`). -/
@[ext]
structure ChoreInstance (n m : ℕ) where
  /-- Disutility `d_{ij}` incurred by agent `i` for performing chore `j`. -/
  disutility : Fin n → Fin m → ℝ
  /-- Every chore has strictly positive disutility for every agent (`d_{ij} > 0`). -/
  disutility_pos : ∀ (i : Fin n) (j : Fin m), 0 < disutility i j

namespace ChoreInstance

variable {n m : ℕ} (I : ChoreInstance n m)

/-- Additive bundle disutility `d_i(S) = ∑ j ∈ S, d_{ij}` (`main.tex:199`). -/
def bundleDisutility (i : Fin n) (S : Finset (Fin m)) : ℝ :=
  ∑ j ∈ S, I.disutility i j

theorem bundleDisutility_eq_sum (i : Fin n) (S : Finset (Fin m)) :
    I.bundleDisutility i S = ∑ j ∈ S, I.disutility i j := by rfl

@[simp]
theorem bundleDisutility_empty (i : Fin n) : I.bundleDisutility i ∅ = 0 :=
  Finset.sum_empty

@[simp]
theorem bundleDisutility_singleton (i : Fin n) (j : Fin m) :
    I.bundleDisutility i {j} = I.disutility i j :=
  Finset.sum_singleton _ _

theorem bundleDisutility_nonneg (i : Fin n) (S : Finset (Fin m)) :
    0 ≤ I.bundleDisutility i S :=
  Finset.sum_nonneg fun j _ ↦ (I.disutility_pos i j).le

theorem bundleDisutility_pos_of_nonempty {i : Fin n} {S : Finset (Fin m)} (hS : S.Nonempty) :
    0 < I.bundleDisutility i S :=
  Finset.sum_pos (fun j _ ↦ I.disutility_pos i j) hS

@[gcongr]
theorem bundleDisutility_mono (i : Fin n) {S T : Finset (Fin m)} (hST : S ⊆ T) :
    I.bundleDisutility i S ≤ I.bundleDisutility i T :=
  Finset.sum_le_sum_of_subset_of_nonneg hST fun j _ _ ↦ (I.disutility_pos i j).le

theorem bundleDisutility_union_of_disjoint (i : Fin n) {S T : Finset (Fin m)}
    (h : Disjoint S T) :
    I.bundleDisutility i (S ∪ T) = I.bundleDisutility i S + I.bundleDisutility i T :=
  Finset.sum_union h

theorem bundleDisutility_insert {i : Fin n} {j : Fin m} {S : Finset (Fin m)} (hj : j ∉ S) :
    I.bundleDisutility i (insert j S) = I.disutility i j + I.bundleDisutility i S :=
  Finset.sum_insert hj

theorem bundleDisutility_sdiff_singleton_add {i : Fin n} {j : Fin m} {S : Finset (Fin m)}
    (hj : j ∈ S) :
    I.bundleDisutility i (S \ {j}) + I.disutility i j = I.bundleDisutility i S := by
  rw [Finset.sdiff_singleton_eq_erase]
  exact Finset.sum_erase_add S (I.disutility i) hj

theorem bundleDisutility_sdiff_singleton_eq {i : Fin n} {j : Fin m} {S : Finset (Fin m)}
    (hj : j ∈ S) :
    I.bundleDisutility i (S \ {j}) = I.bundleDisutility i S - I.disutility i j := by
  linarith [I.bundleDisutility_sdiff_singleton_add (i := i) hj]

theorem bundleDisutility_sdiff_add {i : Fin n} {S T : Finset (Fin m)} (hST : S ⊆ T) :
    I.bundleDisutility i (T \ S) + I.bundleDisutility i S = I.bundleDisutility i T :=
  Finset.sum_sdiff hST

/-- Disutility of bundle `S` for agent `i` excluding agent `i`'s lowest-disutility chore in `S`,
denoted `\hat{d}_i(S) = max_{j ∈ S} d_i(S \ {j})` (`main.tex:278,446`), and `0` when `S = ∅`. -/
noncomputable def exclMinDisutility (i : Fin n) (S : Finset (Fin m)) : ℝ :=
  if h : S.Nonempty then
    I.bundleDisutility i S - (S.image (I.disutility i)).min' (h.image _)
  else 0

@[simp]
theorem exclMinDisutility_empty (i : Fin n) : I.exclMinDisutility i ∅ = 0 := by
  simp [exclMinDisutility]

@[simp]
theorem exclMinDisutility_singleton (i : Fin n) (j : Fin m) :
    I.exclMinDisutility i {j} = 0 := by
  simp [exclMinDisutility]

theorem exclMinDisutility_nonneg (i : Fin n) (S : Finset (Fin m)) :
    0 ≤ I.exclMinDisutility i S := by
  unfold exclMinDisutility
  split_ifs with h
  · obtain ⟨j, hjS, hjmin⟩ := Finset.mem_image.1 ((S.image (I.disutility i)).min'_mem (h.image _))
    rw [← hjmin, ← I.bundleDisutility_sdiff_singleton_eq hjS]
    exact I.bundleDisutility_nonneg i _
  · exact le_rfl

theorem exclMinDisutility_le_bundleDisutility (i : Fin n) (S : Finset (Fin m)) :
    I.exclMinDisutility i S ≤ I.bundleDisutility i S := by
  unfold exclMinDisutility
  split_ifs with h
  · obtain ⟨j, _, hjmin⟩ := Finset.mem_image.1 ((S.image (I.disutility i)).min'_mem (h.image _))
    linarith [I.disutility_pos i j]
  · exact I.bundleDisutility_nonneg i S

theorem bundleDisutility_sdiff_singleton_le_exclMinDisutility {i : Fin n} {S : Finset (Fin m)}
    {j : Fin m} (hj : j ∈ S) :
    I.bundleDisutility i (S \ {j}) ≤ I.exclMinDisutility i S := by
  have hS : S.Nonempty := ⟨j, hj⟩
  rw [exclMinDisutility, dite_eq_left hS, I.bundleDisutility_sdiff_singleton_eq hj]
  have hle : (S.image (I.disutility i)).min' (hS.image _) ≤ I.disutility i j :=
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ hj)
  linarith

theorem exists_eq_exclMinDisutility {i : Fin n} {S : Finset (Fin m)} (hS : S.Nonempty) :
    ∃ j ∈ S, I.bundleDisutility i (S \ {j}) = I.exclMinDisutility i S := by
  obtain ⟨j, hjS, hjmin⟩ := Finset.mem_image.1 ((S.image (I.disutility i)).min'_mem (hS.image _))
  refine ⟨j, hjS, ?_⟩
  rw [exclMinDisutility, dite_eq_left hS, ← hjmin, I.bundleDisutility_sdiff_singleton_eq hjS]

theorem exclMinDisutility_le_iff {i : Fin n} {S : Finset (Fin m)} {B : ℝ} (hB : 0 ≤ B) :
    I.exclMinDisutility i S ≤ B ↔ ∀ j ∈ S, I.bundleDisutility i (S \ {j}) ≤ B := by
  refine ⟨fun h j hj ↦ (I.bundleDisutility_sdiff_singleton_le_exclMinDisutility hj).trans h,
    fun h ↦ ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simpa using hB
  · obtain ⟨j, hjS, hjEq⟩ := I.exists_eq_exclMinDisutility hS
    exact hjEq ▸ h j hjS

/-- If `S` contains a chore of minimum disutility for `i` across `S ∪ T` (`Disjoint S T`),
then `\hat{d}_i(S ∪ T) = \hat{d}_i(S) + d_i(T)` (`main.tex:458`). -/
theorem exclMinDisutility_union_of_min_in_left {i : Fin n} {S T : Finset (Fin m)}
    (hdisj : Disjoint S T) {c₀ : Fin m} (hc₀S : c₀ ∈ S)
    (hmin : ∀ c ∈ S ∪ T, I.disutility i c₀ ≤ I.disutility i c) :
    I.exclMinDisutility i (S ∪ T) =
      I.exclMinDisutility i S + I.bundleDisutility i T := by
  have hS : S.Nonempty := ⟨c₀, hc₀S⟩
  have hST : (S ∪ T).Nonempty := ⟨c₀, Finset.mem_union_left T hc₀S⟩
  have hminS : (S.image (I.disutility i)).min' (hS.image _) = I.disutility i c₀ := by
    apply le_antisymm
    · exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hc₀S)
    · refine Finset.le_min' _ _ _ fun y hy ↦ ?_
      obtain ⟨c, hcS, rfl⟩ := Finset.mem_image.1 hy
      exact hmin c (Finset.mem_union_left T hcS)
  have hminST : ((S ∪ T).image (I.disutility i)).min' (hST.image _) = I.disutility i c₀ := by
    apply le_antisymm
    · exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_union_left T hc₀S))
    · refine Finset.le_min' _ _ _ fun y hy ↦ ?_
      obtain ⟨c, hcST, rfl⟩ := Finset.mem_image.1 hy
      exact hmin c hcST
  rw [exclMinDisutility, dite_eq_left hST, exclMinDisutility, dite_eq_left hS, hminST, hminS,
    I.bundleDisutility_union_of_disjoint i hdisj]
  linarith

/-! ### Fractional allocations, fairness, and efficiency -/

/-- Disutility incurred by agent `i` under a fractional allocation `x : Fin n → Fin m → ℝ`
(`main.tex:202`). -/
def fracDisutility (x : Fin n → Fin m → ℝ) (i : Fin n) : ℝ :=
  ∑ j : Fin m, I.disutility i j * x i j

theorem fracDisutility_eq_sum (x : Fin n → Fin m → ℝ) (i : Fin n) :
    I.fracDisutility x i = ∑ j : Fin m, I.disutility i j * x i j := by rfl

/-- A (complete) fractional allocation `x ∈ [0, 1]^{n × m}` assigns every chore completely:
`x i j ≥ 0` and `∑ i, x i j = 1` (`main.tex:202,217`). -/
def IsFractionalAllocation (x : Fin n → Fin m → ℝ) : Prop :=
  (∀ i j, 0 ≤ x i j) ∧ ∀ j : Fin m, ∑ i : Fin n, x i j = 1

theorem isFractionalAllocation_iff {x : Fin n → Fin m → ℝ} :
    IsFractionalAllocation x ↔ (∀ i j, 0 ≤ x i j) ∧ ∀ j : Fin m, ∑ i : Fin n, x i j = 1 :=
  Iff.rfl

/-- A partial fractional allocation satisfies `x i j ≥ 0` and `∑ i, x i j ≤ 1`
(`main.tex:264`). -/
def IsPartialFractionalAllocation (x : Fin n → Fin m → ℝ) : Prop :=
  (∀ i j, 0 ≤ x i j) ∧ ∀ j : Fin m, ∑ i : Fin n, x i j ≤ 1

theorem isPartialFractionalAllocation_iff {x : Fin n → Fin m → ℝ} :
    IsPartialFractionalAllocation x ↔
      (∀ i j, 0 ≤ x i j) ∧ ∀ j : Fin m, ∑ i : Fin n, x i j ≤ 1 :=
  Iff.rfl

/-- The canonical indicator fractional allocation associated with an integral `BundleAllocation`. -/
def toFractional (X : BundleAllocation n m) : Fin n → Fin m → ℝ :=
  fun i j ↦ if j ∈ X.bundle i then 1 else 0

theorem toFractional_apply_of_mem {X : BundleAllocation n m} {i : Fin n} {j : Fin m}
    (hj : j ∈ X.bundle i) : toFractional X i j = 1 :=
  ite_eq_left hj

theorem toFractional_apply_of_notMem {X : BundleAllocation n m} {i : Fin n} {j : Fin m}
    (hj : j ∉ X.bundle i) : toFractional X i j = 0 :=
  ite_eq_right hj

theorem isFractionalAllocation_toFractional {X : BundleAllocation n m} (hX : X.IsComplete) :
    IsFractionalAllocation (toFractional X) := by
  refine ⟨fun i j ↦ by unfold toFractional; split_ifs <;> norm_num, fun j ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ := hX j
  rw [Finset.sum_eq_single i₀]
  · simp [toFractional, hi₀]
  · intro i _ hii₀
    have hnot : j ∉ X.bundle i := fun hi ↦ hii₀ (X.eq_of_mem_bundle hi hi₀)
    simp [toFractional, hnot]
  · intro h; exact absurd (Finset.mem_univ i₀) h

theorem fracDisutility_toFractional (X : BundleAllocation n m) (i : Fin n) :
    I.fracDisutility (toFractional X) i = I.bundleDisutility i (X.bundle i) := by
  simp only [fracDisutility, toFractional, bundleDisutility, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_mem, Finset.univ_inter]

/-- Agent `i` is `λ`-EFX in allocation `X`: removing any chore `j ∈ X_i` yields disutility at
most `λ · d_i(X_h)` for every agent `h` (`main.tex:208`). -/
def IsLambdaEFXFor (lam : ℝ) (X : BundleAllocation n m) (i : Fin n) : Prop :=
  ∀ h : Fin n, ∀ j ∈ X.bundle i,
    I.bundleDisutility i (X.bundle i \ {j}) ≤ lam * I.bundleDisutility i (X.bundle h)

theorem isLambdaEFXFor_iff {lam : ℝ} {X : BundleAllocation n m} {i : Fin n} :
    I.IsLambdaEFXFor lam X i ↔
      ∀ h : Fin n, ∀ j ∈ X.bundle i,
        I.bundleDisutility i (X.bundle i \ {j}) ≤ lam * I.bundleDisutility i (X.bundle h) :=
  Iff.rfl

/-- An allocation `X` is `λ`-EFX if every agent `i` is `λ`-EFX (`main.tex:208`). -/
def IsLambdaEFX (lam : ℝ) (X : BundleAllocation n m) : Prop :=
  ∀ i : Fin n, I.IsLambdaEFXFor lam X i

theorem isLambdaEFX_iff {lam : ℝ} {X : BundleAllocation n m} :
    I.IsLambdaEFX lam X ↔ ∀ i : Fin n, I.IsLambdaEFXFor lam X i :=
  Iff.rfl

/-- An allocation `X` is exact EFX if it is `1`-EFX (`main.tex:208`). -/
def IsEFX (X : BundleAllocation n m) : Prop :=
  I.IsLambdaEFX 1 X

theorem isEFX_iff {X : BundleAllocation n m} : I.IsEFX X ↔ I.IsLambdaEFX 1 X := Iff.rfl

/-- An allocation `X` is `λ`-EF`k` if for all agents `i, h`, there exists `S ⊆ X_i` with
`|S| ≤ k` such that `d_i(X_i \ S) ≤ λ · d_i(X_h)` (`main.tex:207`). -/
def IsLambdaEFk (lam : ℝ) (k : ℕ) (X : BundleAllocation n m) : Prop :=
  ∀ i h : Fin n, ∃ S : Finset (Fin m), S ⊆ X.bundle i ∧ S.card ≤ k ∧
    I.bundleDisutility i (X.bundle i \ S) ≤ lam * I.bundleDisutility i (X.bundle h)

theorem isLambdaEFk_iff {lam : ℝ} {k : ℕ} {X : BundleAllocation n m} :
    I.IsLambdaEFk lam k X ↔
      ∀ i h : Fin n, ∃ S : Finset (Fin m), S ⊆ X.bundle i ∧ S.card ≤ k ∧
        I.bundleDisutility i (X.bundle i \ S) ≤ lam * I.bundleDisutility i (X.bundle h) :=
  Iff.rfl

/-- An allocation `X` is EF1 if it is `1`-EF1 (`main.tex:207`). -/
def IsEF1 (X : BundleAllocation n m) : Prop :=
  I.IsLambdaEFk 1 1 X

theorem isEF1_iff {X : BundleAllocation n m} : I.IsEF1 X ↔ I.IsLambdaEFk 1 1 X := Iff.rfl

theorem isLambdaEFXFor_iff_exclMin {lam : ℝ} (hlam : 0 ≤ lam) {X : BundleAllocation n m}
    {i : Fin n} :
    I.IsLambdaEFXFor lam X i ↔
      ∀ h : Fin n, I.exclMinDisutility i (X.bundle i) ≤ lam * I.bundleDisutility i (X.bundle h) :=
  forall_congr' fun _ ↦
    (I.exclMinDisutility_le_iff (mul_nonneg hlam (I.bundleDisutility_nonneg i _))).symm

theorem isLambdaEFXFor_of_card_le_one {lam : ℝ} (hlam : 0 ≤ lam) {X : BundleAllocation n m}
    {i : Fin n} (hcard : (X.bundle i).card ≤ 1) :
    I.IsLambdaEFXFor lam X i := by
  intro _ j hj
  have hsub : X.bundle i \ {j} = ∅ := by
    rw [Finset.sdiff_eq_empty_iff_subset]
    intro c hc
    have h1 : (X.bundle i).card = 1 := le_antisymm hcard (Finset.card_pos.2 ⟨j, hj⟩)
    obtain ⟨x, hx⟩ := Finset.card_eq_one.1 h1
    rw [hx] at hj hc
    rw [Finset.mem_singleton.1 hc, Finset.mem_singleton.1 hj]
    exact Finset.mem_singleton_self _
  rw [hsub, I.bundleDisutility_empty]
  exact mul_nonneg hlam (I.bundleDisutility_nonneg i _)

theorem isLambdaEFXFor_of_bundleDisutility_le {lam : ℝ} {X : BundleAllocation n m} {i : Fin n}
    (h : ∀ h' : Fin n, I.bundleDisutility i (X.bundle i) ≤
      lam * I.bundleDisutility i (X.bundle h')) :
    I.IsLambdaEFXFor lam X i :=
  fun h' _ _ ↦ (I.bundleDisutility_mono i Finset.sdiff_subset).trans (h h')

theorem isLambdaEFX_mono {lam₁ lam₂ : ℝ} (hle : lam₁ ≤ lam₂) {X : BundleAllocation n m}
    (h : I.IsLambdaEFX lam₁ X) : I.IsLambdaEFX lam₂ X :=
  fun i h' j hj ↦ (h i h' j hj).trans
    (mul_le_mul_of_nonneg_right hle (I.bundleDisutility_nonneg i _))

/-- Pareto optimality (PO) among complete integral allocations (`main.tex:209`). -/
def IsPO (X : BundleAllocation n m) : Prop :=
  X.IsComplete ∧
    ¬ ∃ Y : BundleAllocation n m, Y.IsComplete ∧
      (∀ i : Fin n, I.bundleDisutility i (Y.bundle i) ≤ I.bundleDisutility i (X.bundle i)) ∧
      ∃ h : Fin n, I.bundleDisutility h (Y.bundle h) < I.bundleDisutility h (X.bundle h)

theorem isPO_iff {X : BundleAllocation n m} :
    I.IsPO X ↔
      X.IsComplete ∧
        ¬ ∃ Y : BundleAllocation n m, Y.IsComplete ∧
          (∀ i : Fin n, I.bundleDisutility i (Y.bundle i) ≤ I.bundleDisutility i (X.bundle i)) ∧
          ∃ h : Fin n, I.bundleDisutility h (Y.bundle h) < I.bundleDisutility h (X.bundle h) :=
  Iff.rfl

/-- Fractional Pareto optimality (fPO) for a fractional allocation `x` (`main.tex:210`). -/
def IsFPOFrac (x : Fin n → Fin m → ℝ) : Prop :=
  IsFractionalAllocation x ∧
    ¬ ∃ y : Fin n → Fin m → ℝ, IsFractionalAllocation y ∧
      (∀ i : Fin n, I.fracDisutility y i ≤ I.fracDisutility x i) ∧
      ∃ h : Fin n, I.fracDisutility y h < I.fracDisutility x h

theorem isFPOFrac_iff {x : Fin n → Fin m → ℝ} :
    I.IsFPOFrac x ↔
      IsFractionalAllocation x ∧
        ¬ ∃ y : Fin n → Fin m → ℝ, IsFractionalAllocation y ∧
          (∀ i : Fin n, I.fracDisutility y i ≤ I.fracDisutility x i) ∧
          ∃ h : Fin n, I.fracDisutility y h < I.fracDisutility x h :=
  Iff.rfl

/-- Fractional Pareto optimality (fPO) for an integral allocation `X` (`main.tex:210`). -/
def IsFPO (X : BundleAllocation n m) : Prop :=
  X.IsComplete ∧ I.IsFPOFrac (toFractional X)

theorem isFPO_iff {X : BundleAllocation n m} :
    I.IsFPO X ↔ X.IsComplete ∧ I.IsFPOFrac (toFractional X) :=
  Iff.rfl

/-- A chore division instance is bivalued if all disutilities belong to `{a, b}` for some
`a, b > 0` (`main.tex:199,550`). -/
def IsBivalued : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ (i : Fin n) (j : Fin m),
    I.disutility i j = a ∨ I.disutility i j = b

theorem isBivalued_iff :
    I.IsBivalued ↔
      ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ (i : Fin n) (j : Fin m),
        I.disutility i j = a ∨ I.disutility i j = b :=
  Iff.rfl

/-- A chore division instance is `{1, k}`-bivalued (`k ≥ 1`) if `d_{ij} ∈ {1, k}` for all
`i, j` (`main.tex:550`). -/
def IsOneKBivalued (k : ℝ) : Prop :=
  1 ≤ k ∧ ∀ (i : Fin n) (j : Fin m), I.disutility i j = 1 ∨ I.disutility i j = k

theorem isOneKBivalued_iff {k : ℝ} :
    I.IsOneKBivalued k ↔
      1 ≤ k ∧ ∀ (i : Fin n) (j : Fin m), I.disutility i j = 1 ∨ I.disutility i j = k :=
  Iff.rfl

/-! ### Prices, MPB, Competitive Equilibrium, ER Equilibrium, and Price Envy-Freeness -/

/-- Total price (earning) `p(S) = ∑ j ∈ S, p_j` of a bundle `S` (`main.tex:213`). -/
def priceSum (p : Fin m → ℝ) (S : Finset (Fin m)) : ℝ :=
  ∑ j ∈ S, p j

theorem priceSum_eq_sum (p : Fin m → ℝ) (S : Finset (Fin m)) :
    priceSum p S = ∑ j ∈ S, p j := by rfl

@[simp]
theorem priceSum_empty (p : Fin m → ℝ) : priceSum p ∅ = 0 :=
  Finset.sum_empty

@[simp]
theorem priceSum_singleton (p : Fin m → ℝ) (j : Fin m) : priceSum p {j} = p j :=
  Finset.sum_singleton _ _

theorem priceSum_nonneg {p : Fin m → ℝ} (hp : ∀ j, 0 ≤ p j) (S : Finset (Fin m)) :
    0 ≤ priceSum p S :=
  Finset.sum_nonneg fun j _ ↦ hp j

theorem priceSum_mono {p : Fin m → ℝ} (hp : ∀ j, 0 ≤ p j) {S T : Finset (Fin m)} (hST : S ⊆ T) :
    priceSum p S ≤ priceSum p T :=
  Finset.sum_le_sum_of_subset_of_nonneg hST fun j _ _ ↦ hp j

theorem priceSum_sdiff_singleton_add (p : Fin m → ℝ) {j : Fin m} {S : Finset (Fin m)}
    (hj : j ∈ S) :
    priceSum p (S \ {j}) + p j = priceSum p S := by
  rw [Finset.sdiff_singleton_eq_erase]
  exact Finset.sum_erase_add S p hj

theorem priceSum_sdiff_singleton_eq (p : Fin m → ℝ) {j : Fin m} {S : Finset (Fin m)}
    (hj : j ∈ S) :
    priceSum p (S \ {j}) = priceSum p S - p j := by
  linarith [priceSum_sdiff_singleton_add p hj]

/-- Earning from `S` excluding its highest-priced chore, `p_{-1}(S)` (`main.tex:226`), and `0`
when `S = ∅`. -/
noncomputable def priceExclMax (p : Fin m → ℝ) (S : Finset (Fin m)) : ℝ :=
  if h : S.Nonempty then
    priceSum p S - (S.image p).max' (h.image _)
  else 0

@[simp]
theorem priceExclMax_empty (p : Fin m → ℝ) : priceExclMax p ∅ = 0 := by
  simp [priceExclMax]

@[simp]
theorem priceExclMax_singleton (p : Fin m → ℝ) (j : Fin m) : priceExclMax p {j} = 0 := by
  simp [priceExclMax]

theorem priceExclMax_nonneg {p : Fin m → ℝ} (hp : ∀ j, 0 ≤ p j) (S : Finset (Fin m)) :
    0 ≤ priceExclMax p S := by
  unfold priceExclMax
  split_ifs with h
  · obtain ⟨j, hjS, hjmax⟩ := Finset.mem_image.1 ((S.image p).max'_mem (h.image _))
    rw [← hjmax, ← priceSum_sdiff_singleton_eq p hjS]
    exact priceSum_nonneg hp _
  · exact le_rfl

theorem priceExclMax_le_priceSum {p : Fin m → ℝ} (hp : ∀ j, 0 ≤ p j) (S : Finset (Fin m)) :
    priceExclMax p S ≤ priceSum p S := by
  unfold priceExclMax
  split_ifs with h
  · obtain ⟨j, _, hjmax⟩ := Finset.mem_image.1 ((S.image p).max'_mem (h.image _))
    linarith [hp j]
  · exact priceSum_nonneg hp S

theorem priceExclMax_le_sdiff_singleton (p : Fin m → ℝ) {S : Finset (Fin m)} {j : Fin m}
    (hj : j ∈ S) :
    priceExclMax p S ≤ priceSum p (S \ {j}) := by
  have hS : S.Nonempty := ⟨j, hj⟩
  rw [priceExclMax, dite_eq_left hS, priceSum_sdiff_singleton_eq p hj]
  have hle : p j ≤ (S.image p).max' (hS.image _) :=
    Finset.le_max' _ _ (Finset.mem_image_of_mem _ hj)
  linarith

theorem exists_eq_priceExclMax (p : Fin m → ℝ) {S : Finset (Fin m)} (hS : S.Nonempty) :
    ∃ j ∈ S, priceSum p (S \ {j}) = priceExclMax p S := by
  obtain ⟨j, hjS, hjmax⟩ := Finset.mem_image.1 ((S.image p).max'_mem (hS.image _))
  refine ⟨j, hjS, ?_⟩
  rw [priceExclMax, dite_eq_left hS, ← hjmax, priceSum_sdiff_singleton_eq p hjS]

theorem priceExclMax_mono {p : Fin m → ℝ} (hp : ∀ j, 0 ≤ p j) {S T : Finset (Fin m)}
    (hST : S ⊆ T) : priceExclMax p S ≤ priceExclMax p T := by
  rcases T.eq_empty_or_nonempty with rfl | hT
  · rw [Finset.subset_empty.1 hST]
  · obtain ⟨j, hjT, hjEq⟩ := exists_eq_priceExclMax p hT
    rw [← hjEq]
    by_cases hjS : j ∈ S
    · exact (priceExclMax_le_sdiff_singleton p hjS).trans
        (priceSum_mono hp (Finset.sdiff_subset_sdiff hST Finset.Subset.rfl))
    · have hsub : S ⊆ T \ {j} := fun c hc ↦
        Finset.mem_sdiff.2 ⟨hST hc, Finset.notMem_singleton.2 fun hEq ↦ hjS (hEq ▸ hc)⟩
      exact (priceExclMax_le_priceSum hp S).trans (priceSum_mono hp hsub)

/-- Earning from `S` excluding its lowest-priced chore, `\hat{p}(S)` (`main.tex:226`), and `0`
when `S = ∅`. -/
noncomputable def priceExclMin (p : Fin m → ℝ) (S : Finset (Fin m)) : ℝ :=
  if h : S.Nonempty then
    priceSum p S - (S.image p).min' (h.image _)
  else 0

@[simp]
theorem priceExclMin_empty (p : Fin m → ℝ) : priceExclMin p ∅ = 0 := by
  simp [priceExclMin]

@[simp]
theorem priceExclMin_singleton (p : Fin m → ℝ) (j : Fin m) : priceExclMin p {j} = 0 := by
  simp [priceExclMin]

theorem priceSum_sdiff_singleton_le_priceExclMin (p : Fin m → ℝ) {S : Finset (Fin m)} {j : Fin m}
    (hj : j ∈ S) :
    priceSum p (S \ {j}) ≤ priceExclMin p S := by
  have hS : S.Nonempty := ⟨j, hj⟩
  rw [priceExclMin, dite_eq_left hS, priceSum_sdiff_singleton_eq p hj]
  have hle : (S.image p).min' (hS.image _) ≤ p j :=
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ hj)
  linarith

theorem exists_eq_priceExclMin (p : Fin m → ℝ) {S : Finset (Fin m)} (hS : S.Nonempty) :
    ∃ j ∈ S, priceSum p (S \ {j}) = priceExclMin p S := by
  obtain ⟨j, hjS, hjmin⟩ := Finset.mem_image.1 ((S.image p).min'_mem (hS.image _))
  refine ⟨j, hjS, ?_⟩
  rw [priceExclMin, dite_eq_left hS, ← hjmin, priceSum_sdiff_singleton_eq p hjS]

/-- Minimum-pain-per-buck (MPB) condition for a fractional allocation `(x, p)`: prices are
strictly positive and whenever `x i j > 0`, chore `j` minimizes `d_{ij} / p_j` over all chores
(`main.tex:215`). -/
def IsMPBFrac (x : Fin n → Fin m → ℝ) (p : Fin m → ℝ) : Prop :=
  (∀ j : Fin m, 0 < p j) ∧
    ∀ (i : Fin n) (j k : Fin m), 0 < x i j → I.disutility i j / p j ≤ I.disutility i k / p k

theorem isMPBFrac_iff {x : Fin n → Fin m → ℝ} {p : Fin m → ℝ} :
    I.IsMPBFrac x p ↔
      (∀ j : Fin m, 0 < p j) ∧
        ∀ (i : Fin n) (j k : Fin m), 0 < x i j → I.disutility i j / p j ≤ I.disutility i k / p k :=
  Iff.rfl

/-- Minimum-pain-per-buck (MPB) condition for an integral allocation `(X, p)` (`main.tex:215`). -/
def IsMPB (X : BundleAllocation n m) (p : Fin m → ℝ) : Prop :=
  (∀ j : Fin m, 0 < p j) ∧
    ∀ (i : Fin n), ∀ j ∈ X.bundle i, ∀ k : Fin m,
      I.disutility i j / p j ≤ I.disutility i k / p k

theorem isMPB_iff {X : BundleAllocation n m} {p : Fin m → ℝ} :
    I.IsMPB X p ↔
      (∀ j : Fin m, 0 < p j) ∧
        ∀ (i : Fin n), ∀ j ∈ X.bundle i, ∀ k : Fin m,
          I.disutility i j / p j ≤ I.disutility i k / p k :=
  Iff.rfl

theorem isMPB_iff_isMPBFrac {X : BundleAllocation n m} {p : Fin m → ℝ} :
    I.IsMPB X p ↔ I.IsMPBFrac (toFractional X) p := by
  constructor
  · rintro ⟨hp, hmpb⟩
    refine ⟨hp, fun i j k hx ↦ ?_⟩
    have hj : j ∈ X.bundle i := by
      by_contra hnot
      simp [toFractional, hnot] at hx
    exact hmpb i j hj k
  · rintro ⟨hp, hmpb⟩
    refine ⟨hp, fun i j hj k ↦ hmpb i j k ?_⟩
    simp [toFractional, hj]

/-- Competitive equilibrium (CE) for chores with earning requirements `e` (`main.tex:217`). -/
def IsCE (e : Fin n → ℝ) (x : Fin n → Fin m → ℝ) (p : Fin m → ℝ) : Prop :=
  IsFractionalAllocation x ∧ I.IsMPBFrac x p ∧ ∀ i : Fin n, ∑ j : Fin m, p j * x i j = e i

theorem isCE_iff {e : Fin n → ℝ} {x : Fin n → Fin m → ℝ} {p : Fin m → ℝ} :
    I.IsCE e x p ↔
      IsFractionalAllocation x ∧ I.IsMPBFrac x p ∧ ∀ i : Fin n, ∑ j : Fin m, p j * x i j = e i :=
  Iff.rfl

/-- Earning-restricted (ER) competitive equilibrium with earning requirements `e` and chore
payment caps `c` (`main.tex:264`). -/
def IsEREquilibrium (e : Fin n → ℝ) (c : Fin m → ℝ)
    (x : Fin n → Fin m → ℝ) (p : Fin m → ℝ) : Prop :=
  IsPartialFractionalAllocation x ∧ I.IsMPBFrac x p ∧
    (∀ i : Fin n, ∑ j : Fin m, p j * x i j = e i) ∧
    (∀ j : Fin m, ∑ i : Fin n, p j * x i j = min (p j) (c j))

theorem isEREquilibrium_iff {e : Fin n → ℝ} {c : Fin m → ℝ}
    {x : Fin n → Fin m → ℝ} {p : Fin m → ℝ} :
    I.IsEREquilibrium e c x p ↔
      IsPartialFractionalAllocation x ∧ I.IsMPBFrac x p ∧
        (∀ i : Fin n, ∑ j : Fin m, p j * x i j = e i) ∧
        (∀ j : Fin m, ∑ i : Fin n, p j * x i j = min (p j) (c j)) :=
  Iff.rfl

/-- Price envy-freeness up to `k` chores (`α`-pEF`k`, Definition 1 `def:pef1`, `main.tex:229`). -/
def IsAlphaPEFk (p : Fin m → ℝ) (alpha : ℝ) (k : ℕ) (X : BundleAllocation n m) : Prop :=
  ∀ i h : Fin n, ∃ S : Finset (Fin m), S ⊆ X.bundle i ∧ S.card ≤ k ∧
    priceSum p (X.bundle i \ S) ≤ alpha * priceSum p (X.bundle h)

theorem isAlphaPEFk_iff {p : Fin m → ℝ} {alpha : ℝ} {k : ℕ} {X : BundleAllocation n m} :
    IsAlphaPEFk p alpha k X ↔
      ∀ i h : Fin n, ∃ S : Finset (Fin m), S ⊆ X.bundle i ∧ S.card ≤ k ∧
        priceSum p (X.bundle i \ S) ≤ alpha * priceSum p (X.bundle h) :=
  Iff.rfl

/-- Price envy-freeness up to any chore (`α`-pEFX, Definition 1 `def:pef1`, `main.tex:231`). -/
def IsAlphaPEFX (p : Fin m → ℝ) (alpha : ℝ) (X : BundleAllocation n m) : Prop :=
  ∀ i h : Fin n, ∀ j ∈ X.bundle i,
    priceSum p (X.bundle i \ {j}) ≤ alpha * priceSum p (X.bundle h)

theorem isAlphaPEFX_iff {p : Fin m → ℝ} {alpha : ℝ} {X : BundleAllocation n m} :
    IsAlphaPEFX p alpha X ↔
      ∀ i h : Fin n, ∀ j ∈ X.bundle i,
        priceSum p (X.bundle i \ {j}) ≤ alpha * priceSum p (X.bundle h) :=
  Iff.rfl

/-- Price envy-freeness up to one chore (`pEF1` = `1`-pEF1, `main.tex:226-229`). -/
def IsPEF1 (p : Fin m → ℝ) (X : BundleAllocation n m) : Prop :=
  IsAlphaPEFk p 1 1 X

theorem isPEF1_iff {p : Fin m → ℝ} {X : BundleAllocation n m} :
    IsPEF1 p X ↔ IsAlphaPEFk p 1 1 X := Iff.rfl

theorem isPEF1_iff_priceExclMax {p : Fin m → ℝ} (hp : ∀ j, 0 ≤ p j) {X : BundleAllocation n m} :
    IsPEF1 p X ↔ ∀ i h : Fin n, priceExclMax p (X.bundle i) ≤ priceSum p (X.bundle h) := by
  constructor
  · intro hpef i h
    obtain ⟨S, hSsub, hScard, hSle⟩ := hpef i h
    rw [one_mul] at hSle
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hScard with h0 | h1
    · rw [Finset.card_eq_zero.1 h0, Finset.sdiff_empty] at hSle
      exact (priceExclMax_le_priceSum hp _).trans hSle
    · obtain ⟨j, rfl⟩ := Finset.card_eq_one.1 h1
      have hj : j ∈ X.bundle i := hSsub (Finset.mem_singleton_self j)
      exact (priceExclMax_le_sdiff_singleton p hj).trans hSle
  · intro hpef i h
    rcases (X.bundle i).eq_empty_or_nonempty with hEmp | hNe
    · refine ⟨∅, Finset.empty_subset _, by simp, ?_⟩
      simpa [hEmp] using priceSum_nonneg hp (X.bundle h)
    · obtain ⟨j, hj, hjEq⟩ := exists_eq_priceExclMax p hNe
      refine ⟨{j}, Finset.singleton_subset_iff.2 hj, by simp, ?_⟩
      rw [hjEq, one_mul]
      exact hpef i h

theorem isAlphaPEFX_iff_priceExclMin {p : Fin m → ℝ} (hp : ∀ j, 0 ≤ p j) {alpha : ℝ}
    (halpha : 0 ≤ alpha) {X : BundleAllocation n m} :
    IsAlphaPEFX p alpha X ↔
      ∀ i h : Fin n, priceExclMin p (X.bundle i) ≤ alpha * priceSum p (X.bundle h) := by
  constructor
  · intro hpefx i h
    rcases (X.bundle i).eq_empty_or_nonempty with hEmp | hNe
    · simp only [hEmp, priceExclMin_empty]
      exact mul_nonneg halpha (priceSum_nonneg hp _)
    · obtain ⟨j, hj, hjEq⟩ := exists_eq_priceExclMin p hNe
      exact hjEq ▸ hpefx i h j hj
  · intro hpefx i h j hj
    exact (priceSum_sdiff_singleton_le_priceExclMin p hj).trans (hpefx i h)

/-! ### Framework definitions: `λ`-EFX-friendly, weakly `λ`-EFX-friendly, and chore swap -/

/-- `λ`-EFX-friendly allocation witnessed by the agent set `NH` (so `N_0 = NHᶜ`) and top chores
`topChore i ∈ argmax_{j ∈ X_i} d_{ij}` (Definition 2 `def:efx-friendly`, `main.tex:280-288`). -/
def IsEFXFriendlyWith (lam : ℝ) (X : BundleAllocation n m) (NH : Finset (Fin n))
    (topChore : Fin n → Fin m) : Prop :=
  X.IsComplete ∧
    (∀ i : Fin n, (X.bundle i).Nonempty) ∧
    (∀ i : Fin n, topChore i ∈ X.bundle i ∧
      ∀ j ∈ X.bundle i, I.disutility i j ≤ I.disutility i (topChore i)) ∧
    (∀ i ∉ NH, ∀ k ∉ NH,
      I.bundleDisutility i (X.bundle i) ≤ lam * I.bundleDisutility i (X.bundle k)) ∧
    (∀ i ∉ NH, ∀ h ∈ NH,
      I.bundleDisutility i (X.bundle i) ≤ lam * I.disutility i (topChore h)) ∧
    (∀ i ∈ NH, ∀ k ∉ NH,
      I.bundleDisutility i (X.bundle i \ {topChore i}) ≤
        (lam - 1) * I.bundleDisutility i (X.bundle k)) ∧
    (∀ i ∈ NH, ∀ h ∈ NH,
      I.bundleDisutility i (X.bundle i \ {topChore i}) ≤
        (lam - 1) * I.disutility i (topChore h))

/-- An allocation `X` is `λ`-EFX-friendly (Definition 2 `def:efx-friendly`, `main.tex:280-288`). -/
def IsEFXFriendly (lam : ℝ) (X : BundleAllocation n m) : Prop :=
  ∃ (NH : Finset (Fin n)) (topChore : Fin n → Fin m), I.IsEFXFriendlyWith lam X NH topChore

theorem isEFXFriendlyWith_iff {lam : ℝ} {X : BundleAllocation n m} {NH : Finset (Fin n)}
    {topChore : Fin n → Fin m} :
    I.IsEFXFriendlyWith lam X NH topChore ↔
      X.IsComplete ∧
        (∀ i : Fin n, (X.bundle i).Nonempty) ∧
        (∀ i : Fin n, topChore i ∈ X.bundle i ∧
          ∀ j ∈ X.bundle i, I.disutility i j ≤ I.disutility i (topChore i)) ∧
        (∀ i ∉ NH, ∀ k ∉ NH,
          I.bundleDisutility i (X.bundle i) ≤ lam * I.bundleDisutility i (X.bundle k)) ∧
        (∀ i ∉ NH, ∀ h ∈ NH,
          I.bundleDisutility i (X.bundle i) ≤ lam * I.disutility i (topChore h)) ∧
        (∀ i ∈ NH, ∀ k ∉ NH,
          I.bundleDisutility i (X.bundle i \ {topChore i}) ≤
            (lam - 1) * I.bundleDisutility i (X.bundle k)) ∧
        (∀ i ∈ NH, ∀ h ∈ NH,
          I.bundleDisutility i (X.bundle i \ {topChore i}) ≤
            (lam - 1) * I.disutility i (topChore h)) :=
  Iff.rfl

theorem isEFXFriendly_iff {lam : ℝ} {X : BundleAllocation n m} :
    I.IsEFXFriendly lam X ↔
      ∃ (NH : Finset (Fin n)) (topChore : Fin n → Fin m), I.IsEFXFriendlyWith lam X NH topChore :=
  Iff.rfl

/-- Chore `j` is in agent `i`'s set `L_i = {j ∈ M : d_{ij} = min_{k ∈ M} d_{ik}}` of lowest
disutility chores (`main.tex:441`). -/
def IsLowestChore (i : Fin n) (j : Fin m) : Prop :=
  ∀ c : Fin m, I.disutility i j ≤ I.disutility i c

theorem isLowestChore_iff {i : Fin n} {j : Fin m} :
    I.IsLowestChore i j ↔ ∀ c : Fin m, I.disutility i j ≤ I.disutility i c :=
  Iff.rfl

/-- Weakly `λ`-EFX-friendly allocation witnessed by `NH` and `topChore`
(Definition 4 `def:weak-efx-friendly`, `main.tex:443-451`). -/
def IsWeaklyEFXFriendlyWith (lam : ℝ) (X : BundleAllocation n m) (NH : Finset (Fin n))
    (topChore : Fin n → Fin m) : Prop :=
  X.IsComplete ∧
    (∀ i : Fin n, (X.bundle i).Nonempty) ∧
    (∀ i : Fin n, topChore i ∈ X.bundle i ∧
      ∀ j ∈ X.bundle i, I.disutility i j ≤ I.disutility i (topChore i)) ∧
    (∀ i ∈ NH, ∃ c ∈ X.bundle i \ {topChore i}, I.IsLowestChore i c) ∧
    (∀ i ∉ NH, ∀ k ∉ NH,
      I.exclMinDisutility i (X.bundle i) ≤ lam * I.bundleDisutility i (X.bundle k)) ∧
    (∀ i ∉ NH, ∀ h ∈ NH,
      I.exclMinDisutility i (X.bundle i) ≤ lam * I.disutility i (topChore h)) ∧
    (∀ i ∈ NH, ∀ k ∉ NH,
      I.exclMinDisutility i (X.bundle i \ {topChore i}) ≤
        (lam - 1) * I.bundleDisutility i (X.bundle k)) ∧
    (∀ i ∈ NH, ∀ h ∈ NH,
      I.exclMinDisutility i (X.bundle i \ {topChore i}) ≤
        (lam - 1) * I.disutility i (topChore h))

theorem isWeaklyEFXFriendlyWith_iff {lam : ℝ} {X : BundleAllocation n m} {NH : Finset (Fin n)}
    {topChore : Fin n → Fin m} :
    I.IsWeaklyEFXFriendlyWith lam X NH topChore ↔
      X.IsComplete ∧
        (∀ i : Fin n, (X.bundle i).Nonempty) ∧
        (∀ i : Fin n, topChore i ∈ X.bundle i ∧
          ∀ j ∈ X.bundle i, I.disutility i j ≤ I.disutility i (topChore i)) ∧
        (∀ i ∈ NH, ∃ c ∈ X.bundle i \ {topChore i}, I.IsLowestChore i c) ∧
        (∀ i ∉ NH, ∀ k ∉ NH,
          I.exclMinDisutility i (X.bundle i) ≤ lam * I.bundleDisutility i (X.bundle k)) ∧
        (∀ i ∉ NH, ∀ h ∈ NH,
          I.exclMinDisutility i (X.bundle i) ≤ lam * I.disutility i (topChore h)) ∧
        (∀ i ∈ NH, ∀ k ∉ NH,
          I.exclMinDisutility i (X.bundle i \ {topChore i}) ≤
            (lam - 1) * I.bundleDisutility i (X.bundle k)) ∧
        (∀ i ∈ NH, ∀ h ∈ NH,
          I.exclMinDisutility i (X.bundle i \ {topChore i}) ≤
            (lam - 1) * I.disutility i (topChore h)) :=
  Iff.rfl

/-- An allocation `X` is weakly `λ`-EFX-friendly
(Definition 4 `def:weak-efx-friendly`, `main.tex:443-451`). -/
def IsWeaklyEFXFriendly (lam : ℝ) (X : BundleAllocation n m) : Prop :=
  ∃ (NH : Finset (Fin n)) (topChore : Fin n → Fin m),
    I.IsWeaklyEFXFriendlyWith lam X NH topChore

theorem isWeaklyEFXFriendly_iff {lam : ℝ} {X : BundleAllocation n m} :
    I.IsWeaklyEFXFriendly lam X ↔
      ∃ (NH : Finset (Fin n)) (topChore : Fin n → Fin m),
        I.IsWeaklyEFXFriendlyWith lam X NH topChore :=
  Iff.rfl

/-- An `(i, l)` chore swap on `X` transferring `j ∈ X_i` to agent `l` (`l ≠ i`) and moving
`X_l` to agent `i`: `X'_i = (X_i ∪ X_l) \ {j}`, `X'_l = {j}`, and `X'_k = X_k` for `k ∉ {i, l}`
(Definition 3 `def:chore-swap`, `main.tex:294-298`). -/
def choreSwap (X : BundleAllocation n m) (i l : Fin n) (j : Fin m)
    (hj : j ∈ X.bundle i) (hil : i ≠ l) : BundleAllocation n m where
  bundle k :=
    if k = i then (X.bundle i ∪ X.bundle l) \ {j}
    else if k = l then {j}
    else X.bundle k
  pairwiseDisjoint a b hab := by
    dsimp only
    have hj_not : ∀ k : Fin n, k ≠ i → j ∉ X.bundle k := fun k hki hjk ↦
      hki (X.eq_of_mem_bundle hjk hj)
    by_cases hai : a = i
    · subst hai
      rw [ite_eq_left rfl, ite_eq_right (Ne.symm hab)]
      by_cases hbl : b = l
      · subst hbl
        rw [ite_eq_left rfl]
        exact Finset.disjoint_right.2 fun x hx ↦ by
          rw [Finset.mem_singleton.1 hx]; simp
      · rw [ite_eq_right hbl]
        refine Finset.disjoint_left.2 fun x hxa hxb ↦ ?_
        rcases Finset.mem_union.1 (Finset.mem_sdiff.1 hxa).1 with hxi | hxl
        · exact Finset.disjoint_left.1 (X.pairwiseDisjoint hab) hxi hxb
        · exact Finset.disjoint_left.1 (X.pairwiseDisjoint (Ne.symm hbl)) hxl hxb
    · rw [ite_eq_right hai]
      by_cases hbi : b = i
      · subst hbi
        rw [ite_eq_left rfl]
        by_cases hal : a = l
        · subst hal
          rw [ite_eq_left rfl]
          exact Finset.disjoint_left.2 fun x hx ↦ by
            rw [Finset.mem_singleton.1 hx]; simp
        · rw [ite_eq_right hal]
          refine Finset.disjoint_right.2 fun x hxb hxa ↦ ?_
          rcases Finset.mem_union.1 (Finset.mem_sdiff.1 hxb).1 with hxi | hxl
          · exact Finset.disjoint_left.1 (X.pairwiseDisjoint hab) hxa hxi
          · exact Finset.disjoint_left.1 (X.pairwiseDisjoint hal) hxa hxl
      · rw [ite_eq_right hbi]
        by_cases hal : a = l
        · subst hal
          rw [ite_eq_left rfl, ite_eq_right (Ne.symm hab)]
          exact Finset.disjoint_left.2 fun x hx ↦ by
            rw [Finset.mem_singleton.1 hx]; exact hj_not b hbi
        · rw [ite_eq_right hal]
          by_cases hbl : b = l
          · subst hbl
            rw [ite_eq_left rfl]
            exact Finset.disjoint_right.2 fun x hx ↦ by
              rw [Finset.mem_singleton.1 hx]; exact hj_not a hai
          · rw [ite_eq_right hbl]
            exact X.pairwiseDisjoint hab

@[simp]
theorem choreSwap_bundle_left (X : BundleAllocation n m) (i l : Fin n) (j : Fin m)
    (hj : j ∈ X.bundle i) (hil : i ≠ l) :
    (choreSwap X i l j hj hil).bundle i = (X.bundle i ∪ X.bundle l) \ {j} :=
  ite_eq_left rfl

@[simp]
theorem choreSwap_bundle_right (X : BundleAllocation n m) (i l : Fin n) (j : Fin m)
    (hj : j ∈ X.bundle i) (hil : i ≠ l) :
    (choreSwap X i l j hj hil).bundle l = {j} := by
  simp only [choreSwap, ite_eq_right hil.symm, ↓reduceIte]

theorem choreSwap_bundle_other (X : BundleAllocation n m) {i l k : Fin n} (j : Fin m)
    (hj : j ∈ X.bundle i) (hil : i ≠ l) (hki : k ≠ i) (hkl : k ≠ l) :
    (choreSwap X i l j hj hil).bundle k = X.bundle k := by
  simp only [choreSwap, ite_eq_right hki, ite_eq_right hkl]

theorem choreSwap_bundle_left_eq_union (X : BundleAllocation n m) (i l : Fin n) (j : Fin m)
    (hj : j ∈ X.bundle i) (hil : i ≠ l) :
    (choreSwap X i l j hj hil).bundle i = (X.bundle i \ {j}) ∪ X.bundle l := by
  rw [choreSwap_bundle_left]
  ext c
  have hjl : j ∉ X.bundle l := fun h ↦ hil (X.eq_of_mem_bundle hj h)
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
  constructor
  · rintro ⟨hc | hc, hcj⟩
    · exact Or.inl ⟨hc, hcj⟩
    · exact Or.inr hc
  · rintro (⟨hc, hcj⟩ | hc)
    · exact ⟨Or.inl hc, hcj⟩
    · exact ⟨Or.inr hc, fun hEq ↦ hjl (hEq ▸ hc)⟩

theorem isComplete_choreSwap {X : BundleAllocation n m} {i l : Fin n} {j : Fin m}
    (hj : j ∈ X.bundle i) (hil : i ≠ l) (hX : X.IsComplete) :
    (choreSwap X i l j hj hil).IsComplete := by
  intro c
  rcases eq_or_ne c j with rfl | hcj
  · exact ⟨l, by simp⟩
  · obtain ⟨k, hkc⟩ := hX c
    by_cases hki : k = i
    · subst hki
      refine ⟨k, ?_⟩
      rw [choreSwap_bundle_left]
      exact Finset.mem_sdiff.2 ⟨Finset.mem_union_left _ hkc, Finset.notMem_singleton.2 hcj⟩
    · by_cases hkl : k = l
      · subst hkl
        refine ⟨i, ?_⟩
        rw [choreSwap_bundle_left]
        exact Finset.mem_sdiff.2 ⟨Finset.mem_union_right _ hkc, Finset.notMem_singleton.2 hcj⟩
      · exact ⟨k, by rw [choreSwap_bundle_other X j hj hil hki hkl]; exact hkc⟩

end ChoreInstance

end Papers.arxiv_2507_19461
