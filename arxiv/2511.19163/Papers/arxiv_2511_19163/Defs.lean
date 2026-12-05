module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanqin Nie, Kai Tu, Minglu Ye, Shuqin Sun,
   "A double iteratively reweighted algorithm for solving group sparse nonconvex optimization
   models", arXiv:2511.19163 (v1), https://arxiv.org/abs/2511.19163. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.Analysis.Real.DiniDeriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv

/-!
# Group Partitions and Concave Penalty/Loss Profiles

This module formalizes the group-partition block geometry and the concave penalty and loss
regularity theory from Sections 1 and 2 of Wanqin Nie, Kai Tu, Minglu Ye, and Shuqin Sun,
*"A double iteratively reweighted algorithm for solving group sparse nonconvex optimization
models"*, `arXiv:2511.19163v1`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2511_19163.IsGroupPartition`, `groupBlock`, `toGroupPiLp`, `groupNormVec`:
  disjoint group partitions of `Fin n`, block extraction into `EuclideanSpace ℝ (𝒢 i)`, the
  linear isometric equivalence with `PiLp 2 (fun i ↦ EuclideanSpace ℝ (𝒢 i))`, and the group
  norm vector `G(x) = x_𝒢` with norm preservation and reverse-triangle Lipschitzness.
- `Papers.arxiv_2511_19163.IsPenaltyPsi`, `IsLossPhi`, `IsModelAssumption`:
  concave penalty and loss assumptions over `[0, ∞)` together with deduced right-derivative
  positivity, antitonicity, Darboux continuity on `[0, ∞)`, concave tangent bounds, maximizer
  characterizations, and quadratic chain rule `r ↦ φ(r^2)`.

## Source correspondence

- Problem (3) (`\label{Problem}`, `main.tex:293-300`) and Section 2 norm properties
  (`main.tex:326`): `IsGroupPartition`, `groupBlock`, `toGroupPiLp`, `groupNormVec`,
  `norm_groupNormVec_eq`, `norm_groupNormVec_sub_le_groupNormVec_sub`, `norm_groupNormVec_sub_le`.
- Assumption 1 (`\label{assum}`, `main.tex:302-310`): `IsPenaltyPsi`, `IsLossPhi`,
  `IsModelAssumption`, `IsPenaltyPsi.continuousOn_derivWithin`,
  `IsLossPhi.continuousOn_derivWithin`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_19163

open Filter Set InnerProductSpace
open scoped Topology RealInnerProductSpace

noncomputable section

/-! ### Group partitions and isometric block decomposition -/

/-- A family of finite subsets `𝒢 : Fin q → Finset (Fin n)` is a group partition of `Fin n` if
distinct groups are disjoint and every coordinate index belongs to some group. -/
def IsGroupPartition {n q : ℕ} (𝒢 : Fin q → Finset (Fin n)) : Prop :=
  (∀ i j, i ≠ j → Disjoint (𝒢 i) (𝒢 j)) ∧ ∀ idx : Fin n, ∃ i : Fin q, idx ∈ 𝒢 i

theorem isGroupPartition_def {n q : ℕ} (𝒢 : Fin q → Finset (Fin n)) :
    IsGroupPartition 𝒢 =
      ((∀ i j, i ≠ j → Disjoint (𝒢 i) (𝒢 j)) ∧ ∀ idx : Fin n, ∃ i : Fin q, idx ∈ 𝒢 i) :=
  rfl

@[simp, grind =]
theorem isGroupPartition_iff {n q : ℕ} {𝒢 : Fin q → Finset (Fin n)} :
    IsGroupPartition 𝒢 ↔
      (∀ i j, i ≠ j → Disjoint (𝒢 i) (𝒢 j)) ∧ ∀ idx : Fin n, ∃ i : Fin q, idx ∈ 𝒢 i :=
  Iff.rfl

/-- Distinct blocks of a group partition are disjoint. -/
theorem IsGroupPartition.disjoint {n q : ℕ} {𝒢 : Fin q → Finset (Fin n)}
    (h𝒢 : IsGroupPartition 𝒢) {i j : Fin q} (hij : i ≠ j) :
    Disjoint (𝒢 i) (𝒢 j) :=
  h𝒢.1 i j hij

/-- Every coordinate in `Fin n` belongs to a unique group of a group partition. -/
theorem IsGroupPartition.existsUnique_mem {n q : ℕ} {𝒢 : Fin q → Finset (Fin n)}
    (h𝒢 : IsGroupPartition 𝒢) (idx : Fin n) :
    ∃! i : Fin q, idx ∈ 𝒢 i := by
  obtain ⟨i, hi⟩ := h𝒢.2 idx
  refine ⟨i, hi, fun j hj ↦ by_contra fun hji ↦ ?_⟩
  exact Finset.disjoint_left.mp (h𝒢.disjoint (Ne.symm hji)) hi hj

/-- Two group indices sharing a common coordinate in a group partition must coincide. -/
theorem IsGroupPartition.eq_of_mem {n q : ℕ} {𝒢 : Fin q → Finset (Fin n)}
    (h𝒢 : IsGroupPartition 𝒢) {i j : Fin q} {idx : Fin n}
    (hi : idx ∈ 𝒢 i) (hj : idx ∈ 𝒢 j) : i = j := by
  by_contra hij
  exact Finset.disjoint_left.mp (h𝒢.disjoint hij) hi hj

/-- The disjoint union of all groups in a group partition covers `Finset.univ`. -/
theorem IsGroupPartition.biUnion_eq_univ {n q : ℕ} {𝒢 : Fin q → Finset (Fin n)}
    (h𝒢 : IsGroupPartition 𝒢) :
    Finset.univ.biUnion 𝒢 = Finset.univ := by
  ext idx
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
  exact h𝒢.2 idx

/-- Summing a function over the subtypes `𝒢 i` across all groups equals summing over `Fin n`. -/
theorem IsGroupPartition.sum_blocks_eq {n q : ℕ} {𝒢 : Fin q → Finset (Fin n)}
    (h𝒢 : IsGroupPartition 𝒢) {M : Type*} [AddCommMonoid M] (g : Fin n → M) :
    ∑ i : Fin q, ∑ idx : 𝒢 i, g idx.1 = ∑ idx : Fin n, g idx := by
  calc
    ∑ i : Fin q, ∑ idx : 𝒢 i, g idx.1
      = ∑ i ∈ (Finset.univ : Finset (Fin q)), ∑ idx ∈ 𝒢 i, g idx := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact Finset.sum_coe_sort (𝒢 i) g
    _ = ∑ idx ∈ Finset.univ.biUnion 𝒢, g idx := by
          symm
          refine Finset.sum_biUnion ?_
          intro i _ j _ hij
          exact h𝒢.disjoint hij
    _ = ∑ idx : Fin n, g idx := by rw [h𝒢.biUnion_eq_univ]

/-- Any group partition of a nonempty index set `Fin n` (`0 < n`) has at least one group. -/
theorem IsGroupPartition.q_pos_of_n_pos {n q : ℕ} {𝒢 : Fin q → Finset (Fin n)}
    (h𝒢 : IsGroupPartition 𝒢) (hn : 0 < n) : 0 < q := by
  obtain ⟨i, _⟩ := h𝒢.2 ⟨0, hn⟩
  exact Fin.pos i

/-- Extraction of the `i`-th coordinate block `x_{𝒢_i} ∈ ℝ^{|𝒢_i|}` of a vector
`x : EuclideanSpace ℝ (Fin n)`. -/
def groupBlock {n q : ℕ} (𝒢 : Fin q → Finset (Fin n)) (i : Fin q)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (𝒢 i) :=
  WithLp.toLp 2 (fun idx : 𝒢 i ↦ x idx.1)

theorem groupBlock_def {n q : ℕ} (𝒢 : Fin q → Finset (Fin n)) (i : Fin q)
    (x : EuclideanSpace ℝ (Fin n)) :
    groupBlock 𝒢 i x = WithLp.toLp 2 (fun idx : 𝒢 i ↦ x idx.1) :=
  rfl

@[simp, grind =]
theorem groupBlock_apply {n q : ℕ} (𝒢 : Fin q → Finset (Fin n)) (i : Fin q)
    (x : EuclideanSpace ℝ (Fin n)) (idx : 𝒢 i) :
    groupBlock 𝒢 i x idx = x idx.1 :=
  rfl

@[simp]
theorem groupBlock_zero {n q : ℕ} (𝒢 : Fin q → Finset (Fin n)) (i : Fin q) :
    groupBlock 𝒢 i 0 = 0 := by ext idx; simp

@[simp]
theorem groupBlock_add {n q : ℕ} (𝒢 : Fin q → Finset (Fin n)) (i : Fin q)
    (x y : EuclideanSpace ℝ (Fin n)) :
    groupBlock 𝒢 i (x + y) = groupBlock 𝒢 i x + groupBlock 𝒢 i y := by ext idx; simp

@[simp]
theorem groupBlock_sub {n q : ℕ} (𝒢 : Fin q → Finset (Fin n)) (i : Fin q)
    (x y : EuclideanSpace ℝ (Fin n)) :
    groupBlock 𝒢 i (x - y) = groupBlock 𝒢 i x - groupBlock 𝒢 i y := by ext idx; simp

@[simp]
theorem groupBlock_neg {n q : ℕ} (𝒢 : Fin q → Finset (Fin n)) (i : Fin q)
    (x : EuclideanSpace ℝ (Fin n)) :
    groupBlock 𝒢 i (-x) = -groupBlock 𝒢 i x := by ext idx; simp

@[simp]
theorem groupBlock_smul {n q : ℕ} (𝒢 : Fin q → Finset (Fin n)) (i : Fin q)
    (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    groupBlock 𝒢 i (c • x) = c • groupBlock 𝒢 i x := by ext idx; simp

/-- The squared Euclidean norm of a single group block does not exceed the squared norm of `x`. -/
theorem norm_groupBlock_sq_le {n q : ℕ} (𝒢 : Fin q → Finset (Fin n)) (i : Fin q)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖groupBlock 𝒢 i x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp_rw [groupBlock_apply]
  calc
    ∑ idx : 𝒢 i, ‖x idx.1‖ ^ 2
      = ∑ idx ∈ 𝒢 i, ‖x idx‖ ^ 2 := Finset.sum_coe_sort (𝒢 i) (fun k : Fin n ↦ ‖x k‖ ^ 2)
    _ ≤ ∑ idx ∈ (Finset.univ : Finset (Fin n)), ‖x idx‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _

/-- The Euclidean norm of a single group block does not exceed the Euclidean norm of `x`. -/
theorem norm_groupBlock_le {n q : ℕ} (𝒢 : Fin q → Finset (Fin n)) (i : Fin q)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖groupBlock 𝒢 i x‖ ≤ ‖x‖ := by
  nlinarith [norm_groupBlock_sq_le 𝒢 i x, norm_nonneg (groupBlock 𝒢 i x), norm_nonneg x]

/-- Extraction of the `i`-th group block bundled as a continuous linear map. -/
def groupBlockCLM {n q : ℕ} (𝒢 : Fin q → Finset (Fin n)) (i : Fin q) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (𝒢 i) :=
  LinearMap.mkContinuous
    { toFun := groupBlock 𝒢 i
      map_add' := groupBlock_add 𝒢 i
      map_smul' := groupBlock_smul 𝒢 i }
    1
    (fun x ↦ by simpa using norm_groupBlock_le 𝒢 i x)

@[simp]
theorem groupBlockCLM_apply {n q : ℕ} (𝒢 : Fin q → Finset (Fin n)) (i : Fin q)
    (x : EuclideanSpace ℝ (Fin n)) :
    groupBlockCLM 𝒢 i x = groupBlock 𝒢 i x :=
  rfl

/-- Continuity of the `i`-th group block extraction map. -/
theorem continuous_groupBlock {n q : ℕ} (𝒢 : Fin q → Finset (Fin n)) (i : Fin q) :
    Continuous (groupBlock 𝒢 i) :=
  (groupBlockCLM 𝒢 i).continuous

/-- Inner products decompose additively across the blocks of a group partition. -/
theorem sum_inner_groupBlock_eq {n q : ℕ} {𝒢 : Fin q → Finset (Fin n)}
    (h𝒢 : IsGroupPartition 𝒢) (x y : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin q, ⟪groupBlock 𝒢 i x, groupBlock 𝒢 i y⟫_ℝ = ⟪x, y⟫_ℝ := by
  simp_rw [PiLp.inner_apply, groupBlock_apply]
  exact h𝒢.sum_blocks_eq fun idx ↦ ⟪x idx, y idx⟫_ℝ

/-- Squared Euclidean norms decompose additively across the blocks of a group partition. -/
theorem sum_norm_groupBlock_sq_eq {n q : ℕ} {𝒢 : Fin q → Finset (Fin n)}
    (h𝒢 : IsGroupPartition 𝒢) (x : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin q, ‖groupBlock 𝒢 i x‖ ^ 2 = ‖x‖ ^ 2 := by
  simp_rw [EuclideanSpace.norm_sq_eq, groupBlock_apply]
  exact h𝒢.sum_blocks_eq fun idx ↦ ‖x idx‖ ^ 2

/-- Two vectors in `EuclideanSpace ℝ (Fin n)` are equal if and only if all of their group blocks
under a group partition coincide. -/
theorem eq_iff_forall_groupBlock_eq {n q : ℕ} {𝒢 : Fin q → Finset (Fin n)}
    (h𝒢 : IsGroupPartition 𝒢) {x y : EuclideanSpace ℝ (Fin n)} :
    x = y ↔ ∀ i : Fin q, groupBlock 𝒢 i x = groupBlock 𝒢 i y := by
  constructor
  · rintro rfl _
    rfl
  · intro h
    ext idx
    obtain ⟨i, hi⟩ := h𝒢.2 idx
    exact congrArg (fun b : EuclideanSpace ℝ (𝒢 i) ↦ b ⟨idx, hi⟩) (h i)

/-- A vector vanishes if and only if every group block under a group partition vanishes. -/
theorem eq_zero_iff_forall_groupBlock_eq_zero {n q : ℕ} {𝒢 : Fin q → Finset (Fin n)}
    (h𝒢 : IsGroupPartition 𝒢) {x : EuclideanSpace ℝ (Fin n)} :
    x = 0 ↔ ∀ i : Fin q, groupBlock 𝒢 i x = 0 := by
  simpa [groupBlock_zero] using eq_iff_forall_groupBlock_eq h𝒢 (x := x) (y := 0)

/-- Canonical linear isometric equivalence between `EuclideanSpace ℝ (Fin n)` and the `ℓ₂` direct
sum `PiLp 2 (fun i ↦ EuclideanSpace ℝ (𝒢 i))` induced by a group partition `𝒢`. -/
def toGroupPiLp {n q : ℕ} {𝒢 : Fin q → Finset (Fin n)} (h𝒢 : IsGroupPartition 𝒢) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] PiLp 2 (fun i : Fin q ↦ EuclideanSpace ℝ (𝒢 i)) where
  toFun x := WithLp.toLp 2 (fun i : Fin q ↦ groupBlock 𝒢 i x)
  invFun z := WithLp.toLp 2 (fun idx : Fin n ↦ z (h𝒢.2 idx).choose ⟨idx, (h𝒢.2 idx).choose_spec⟩)
  map_add' x y := by ext i idx; simp
  map_smul' c x := by ext i idx; simp
  left_inv x := by ext idx; rfl
  right_inv z := by
    ext i ⟨idx, hmem⟩
    have hi : (h𝒢.2 idx).choose = i := h𝒢.eq_of_mem (h𝒢.2 idx).choose_spec hmem
    subst hi; rfl
  norm_map' x := by
    change ‖WithLp.toLp 2 (fun i : Fin q ↦ groupBlock 𝒢 i x)‖ = ‖x‖
    have hsq : ‖WithLp.toLp 2 (fun i : Fin q ↦ groupBlock 𝒢 i x)‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      exact sum_norm_groupBlock_sq_eq h𝒢 x
    nlinarith [hsq, norm_nonneg (WithLp.toLp 2 (fun i : Fin q ↦ groupBlock 𝒢 i x)),
      norm_nonneg x]

@[simp, grind =]
theorem toGroupPiLp_apply {n q : ℕ} {𝒢 : Fin q → Finset (Fin n)}
    (h𝒢 : IsGroupPartition 𝒢) (x : EuclideanSpace ℝ (Fin n)) (i : Fin q) :
    toGroupPiLp h𝒢 x i = groupBlock 𝒢 i x :=
  rfl

@[simp]
theorem groupBlock_toGroupPiLp_symm {n q : ℕ} {𝒢 : Fin q → Finset (Fin n)}
    (h𝒢 : IsGroupPartition 𝒢)
    (z : PiLp 2 (fun i : Fin q ↦ EuclideanSpace ℝ (𝒢 i))) (i : Fin q) :
    groupBlock 𝒢 i ((toGroupPiLp h𝒢).symm z) = z i := by
  rw [← toGroupPiLp_apply h𝒢]
  simp

@[simp]
theorem toGroupPiLp_symm_apply_of_mem {n q : ℕ} {𝒢 : Fin q → Finset (Fin n)}
    (h𝒢 : IsGroupPartition 𝒢)
    (z : PiLp 2 (fun i : Fin q ↦ EuclideanSpace ℝ (𝒢 i)))
    {idx : Fin n} {i : Fin q} (hmem : idx ∈ 𝒢 i) :
    (toGroupPiLp h𝒢).symm z idx = z i ⟨idx, hmem⟩ := by
  change groupBlock 𝒢 i ((toGroupPiLp h𝒢).symm z) ⟨idx, hmem⟩ = z i ⟨idx, hmem⟩
  rw [groupBlock_toGroupPiLp_symm]

theorem inner_toGroupPiLp {n q : ℕ} {𝒢 : Fin q → Finset (Fin n)}
    (h𝒢 : IsGroupPartition 𝒢) (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪toGroupPiLp h𝒢 x, toGroupPiLp h𝒢 y⟫_ℝ = ⟪x, y⟫_ℝ :=
  (toGroupPiLp h𝒢).inner_map_map x y

/-- The vector `G(x) = x_𝒢 = (‖x_{𝒢_1}‖, …, ‖x_{𝒢_q}‖)^T ∈ ℝ^q` of Euclidean group block norms. -/
def groupNormVec {n q : ℕ} (𝒢 : Fin q → Finset (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin q) :=
  WithLp.toLp 2 (fun i : Fin q ↦ ‖groupBlock 𝒢 i x‖)

theorem groupNormVec_def {n q : ℕ} (𝒢 : Fin q → Finset (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    groupNormVec 𝒢 x = WithLp.toLp 2 (fun i : Fin q ↦ ‖groupBlock 𝒢 i x‖) :=
  rfl

@[simp]
theorem groupNormVec_apply {n q : ℕ} (𝒢 : Fin q → Finset (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin q) :
    groupNormVec 𝒢 x i = ‖groupBlock 𝒢 i x‖ := by
  change (WithLp.toLp 2 (fun j : Fin q ↦ ‖groupBlock 𝒢 j x‖)) i = ‖groupBlock 𝒢 i x‖
  rfl

@[simp]
theorem groupNormVec_zero {n q : ℕ} (𝒢 : Fin q → Finset (Fin n)) :
    groupNormVec 𝒢 0 = 0 := by ext i; simp

@[simp]
theorem groupNormVec_neg {n q : ℕ} (𝒢 : Fin q → Finset (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    groupNormVec 𝒢 (-x) = groupNormVec 𝒢 x := by ext i; simp

/-- Every entry of `groupNormVec 𝒢 x` is nonnegative. -/
theorem groupNormVec_nonneg {n q : ℕ} (𝒢 : Fin q → Finset (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin q) :
    0 ≤ groupNormVec 𝒢 x i :=
  norm_nonneg _

/-- Under a group partition `𝒢`, the Euclidean norm of `groupNormVec 𝒢 x` equals `‖x‖`. -/
theorem norm_groupNormVec_eq {n q : ℕ} {𝒢 : Fin q → Finset (Fin n)}
    (h𝒢 : IsGroupPartition 𝒢) (x : EuclideanSpace ℝ (Fin n)) :
    ‖groupNormVec 𝒢 x‖ = ‖x‖ := by
  have hsq : ‖groupNormVec 𝒢 x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [groupNormVec_apply, Real.norm_eq_abs, sq_abs]
    exact sum_norm_groupBlock_sq_eq h𝒢 x
  nlinarith [hsq, norm_nonneg (groupNormVec 𝒢 x), norm_nonneg x]

/-- Under a group partition `𝒢`, `groupNormVec 𝒢 x = 0` if and only if `x = 0`. -/
theorem groupNormVec_eq_zero_iff {n q : ℕ} {𝒢 : Fin q → Finset (Fin n)}
    (h𝒢 : IsGroupPartition 𝒢) {x : EuclideanSpace ℝ (Fin n)} :
    groupNormVec 𝒢 x = 0 ↔ x = 0 := by
  rw [← norm_eq_zero, norm_groupNormVec_eq h𝒢, norm_eq_zero]

/-- Reverse-triangle inequality in block norm coordinates:
`‖groupNormVec 𝒢 x - groupNormVec 𝒢 y‖ ≤ ‖groupNormVec 𝒢 (x - y)‖`. -/
theorem norm_groupNormVec_sub_le_groupNormVec_sub {n q : ℕ} (𝒢 : Fin q → Finset (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) :
    ‖groupNormVec 𝒢 x - groupNormVec 𝒢 y‖ ≤ ‖groupNormVec 𝒢 (x - y)‖ := by
  have hsq : ‖groupNormVec 𝒢 x - groupNormVec 𝒢 y‖ ^ 2 ≤ ‖groupNormVec 𝒢 (x - y)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [PiLp.sub_apply, groupNormVec_apply, Real.norm_eq_abs, sq_abs, groupBlock_sub]
    have habs : |‖groupBlock 𝒢 i x‖ - ‖groupBlock 𝒢 i y‖| ≤ ‖groupBlock 𝒢 i x - groupBlock 𝒢 i y‖ :=
      abs_norm_sub_norm_le _ _
    nlinarith [habs, abs_nonneg (‖groupBlock 𝒢 i x‖ - ‖groupBlock 𝒢 i y‖),
      sq_abs (‖groupBlock 𝒢 i x‖ - ‖groupBlock 𝒢 i y‖)]
  nlinarith [hsq, norm_nonneg (groupNormVec 𝒢 x - groupNormVec 𝒢 y),
    norm_nonneg (groupNormVec 𝒢 (x - y))]

/-- Under a group partition `𝒢`, `groupNormVec 𝒢` is `1`-Lipschitz:
`‖groupNormVec 𝒢 x - groupNormVec 𝒢 y‖ ≤ ‖x - y‖`. -/
theorem norm_groupNormVec_sub_le {n q : ℕ} {𝒢 : Fin q → Finset (Fin n)}
    (h𝒢 : IsGroupPartition 𝒢) (x y : EuclideanSpace ℝ (Fin n)) :
    ‖groupNormVec 𝒢 x - groupNormVec 𝒢 y‖ ≤ ‖x - y‖ :=
  (norm_groupNormVec_sub_le_groupNormVec_sub 𝒢 x y).trans_eq (norm_groupNormVec_eq h𝒢 (x - y))

/-- Continuity of `groupNormVec 𝒢` on `EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_groupNormVec {n q : ℕ} (𝒢 : Fin q → Finset (Fin n)) :
    Continuous (groupNormVec 𝒢) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  exact (continuous_groupBlock 𝒢 i).norm

/-! ### Concave penalty/loss assumptions and right-derivative calculus -/

/-- Standing regularity and concavity hypothesis on the group-sparsity penalty `ψ : ℝ → ℝ` over
`[0, ∞)`: `ψ` is continuous and strictly concave on `[0, ∞)` with `ψ(0) = 0` and
`lim_{t → ∞} ψ(t) = ∞`, differentiable with strictly positive derivative on `(0, ∞)`, and admits a
finite strictly positive right-hand derivative limit as `t → 0⁺`. -/
def IsPenaltyPsi (ψ : ℝ → ℝ) : Prop :=
  ContinuousOn ψ (Set.Ici 0) ∧
    StrictConcaveOn ℝ (Set.Ici 0) ψ ∧
    ψ 0 = 0 ∧
    Tendsto ψ atTop atTop ∧
    (∀ t > 0, DifferentiableAt ℝ ψ t) ∧
    (∀ t > 0, 0 < deriv ψ t) ∧
    ∃ l > 0, Tendsto (deriv ψ) (𝓝[>] 0) (𝓝 l)

theorem isPenaltyPsi_def (ψ : ℝ → ℝ) :
    IsPenaltyPsi ψ =
      (ContinuousOn ψ (Set.Ici 0) ∧
        StrictConcaveOn ℝ (Set.Ici 0) ψ ∧
        ψ 0 = 0 ∧
        Tendsto ψ atTop atTop ∧
        (∀ t > 0, DifferentiableAt ℝ ψ t) ∧
        (∀ t > 0, 0 < deriv ψ t) ∧
        ∃ l > 0, Tendsto (deriv ψ) (𝓝[>] 0) (𝓝 l)) :=
  rfl

@[simp, grind =]
theorem isPenaltyPsi_iff {ψ : ℝ → ℝ} :
    IsPenaltyPsi ψ ↔
      ContinuousOn ψ (Set.Ici 0) ∧
        StrictConcaveOn ℝ (Set.Ici 0) ψ ∧
        ψ 0 = 0 ∧
        Tendsto ψ atTop atTop ∧
        (∀ t > 0, DifferentiableAt ℝ ψ t) ∧
        (∀ t > 0, 0 < deriv ψ t) ∧
        ∃ l > 0, Tendsto (deriv ψ) (𝓝[>] 0) (𝓝 l) :=
  Iff.rfl

/-- Standing regularity and concavity hypothesis on the residual loss `φ : ℝ → ℝ` over `[0, ∞)`:
`φ` is continuous and concave on `[0, ∞)` with `φ(0) = 0`, differentiable with nonnegative
derivative on `(0, ∞)`, and admits a finite strictly positive right-hand derivative limit as
`t → 0⁺`. -/
def IsLossPhi (φ : ℝ → ℝ) : Prop :=
  ContinuousOn φ (Set.Ici 0) ∧
    ConcaveOn ℝ (Set.Ici 0) φ ∧
    φ 0 = 0 ∧
    (∀ t > 0, DifferentiableAt ℝ φ t) ∧
    (∀ t > 0, 0 ≤ deriv φ t) ∧
    ∃ l > 0, Tendsto (deriv φ) (𝓝[>] 0) (𝓝 l)

theorem isLossPhi_def (φ : ℝ → ℝ) :
    IsLossPhi φ =
      (ContinuousOn φ (Set.Ici 0) ∧
        ConcaveOn ℝ (Set.Ici 0) φ ∧
        φ 0 = 0 ∧
        (∀ t > 0, DifferentiableAt ℝ φ t) ∧
        (∀ t > 0, 0 ≤ deriv φ t) ∧
        ∃ l > 0, Tendsto (deriv φ) (𝓝[>] 0) (𝓝 l)) :=
  rfl

@[simp, grind =]
theorem isLossPhi_iff {φ : ℝ → ℝ} :
    IsLossPhi φ ↔
      ContinuousOn φ (Set.Ici 0) ∧
        ConcaveOn ℝ (Set.Ici 0) φ ∧
        φ 0 = 0 ∧
        (∀ t > 0, DifferentiableAt ℝ φ t) ∧
        (∀ t > 0, 0 ≤ deriv φ t) ∧
        ∃ l > 0, Tendsto (deriv φ) (𝓝[>] 0) (𝓝 l) :=
  Iff.rfl

/-- Joint model assumption on `(ψ, φ, A, b, σ)` for the constrained group-sparse optimization
problem: `ψ` satisfies `IsPenaltyPsi`, `φ` satisfies `IsLossPhi`, `A` has full row rank `m`, and
`0 < σ < ∑ i, φ ((b i)^2)`. -/
def IsModelAssumption {m n : ℕ} (ψ φ : ℝ → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ) : Prop :=
  IsPenaltyPsi ψ ∧ IsLossPhi φ ∧ A.rank = m ∧ 0 < σ ∧ σ < ∑ i : Fin m, φ ((b i) ^ 2)

theorem isModelAssumption_def {m n : ℕ} (ψ φ : ℝ → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ) :
    IsModelAssumption ψ φ A b σ =
      (IsPenaltyPsi ψ ∧ IsLossPhi φ ∧ A.rank = m ∧ 0 < σ ∧ σ < ∑ i : Fin m, φ ((b i) ^ 2)) :=
  rfl

@[simp, grind =]
theorem isModelAssumption_iff {m n : ℕ} {ψ φ : ℝ → ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {σ : ℝ} :
    IsModelAssumption ψ φ A b σ ↔
      IsPenaltyPsi ψ ∧ IsLossPhi φ ∧ A.rank = m ∧ 0 < σ ∧ σ < ∑ i : Fin m, φ ((b i) ^ 2) :=
  Iff.rfl

/-- Every penalty function satisfying `IsPenaltyPsi` also satisfies `IsLossPhi`. -/
theorem IsPenaltyPsi.isLossPhi {ψ : ℝ → ℝ} (hψ : IsPenaltyPsi ψ) : IsLossPhi ψ :=
  ⟨hψ.1, hψ.2.1.concaveOn, hψ.2.2.1, hψ.2.2.2.2.1,
    fun t ht ↦ (hψ.2.2.2.2.2.1 t ht).le, hψ.2.2.2.2.2.2⟩

/-- Under `IsModelAssumption`, the row dimension `m` is strictly positive. -/
theorem IsModelAssumption.m_pos {m n : ℕ} {ψ φ : ℝ → ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {σ : ℝ} (h : IsModelAssumption ψ φ A b σ) :
    0 < m := by
  by_contra hm
  have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm
  subst hm0
  have hlt : σ < 0 := by simpa using h.2.2.2.2
  linarith [h.2.2.2.1]

/-- Under `IsModelAssumption`, `m ≤ n` follows from full row rank `A.rank = m`. -/
theorem IsModelAssumption.m_le_n {m n : ℕ} {ψ φ : ℝ → ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {σ : ℝ} (h : IsModelAssumption ψ φ A b σ) :
    m ≤ n := by
  have hrank : A.rank ≤ Fintype.card (Fin n) := Matrix.rank_le_card_width A
  simpa [h.2.2.1] using hrank

/-- Under `IsModelAssumption`, the ambient dimension `n` is strictly positive. -/
theorem IsModelAssumption.n_pos {m n : ℕ} {ψ φ : ℝ → ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {σ : ℝ} (h : IsModelAssumption ψ φ A b σ) :
    0 < n :=
  lt_of_lt_of_le h.m_pos h.m_le_n

/-- Under `IsModelAssumption` and `IsGroupPartition 𝒢`, the number of groups `q` is positive. -/
theorem IsModelAssumption.q_pos {m n q : ℕ} {ψ φ : ℝ → ℝ} {𝒢 : Fin q → Finset (Fin n)}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {σ : ℝ}
    (h : IsModelAssumption ψ φ A b σ) (h𝒢 : IsGroupPartition 𝒢) :
    0 < q :=
  h𝒢.q_pos_of_n_pos h.n_pos

/-- Under `IsModelAssumption`, the observation vector `b` is nonzero. -/
theorem IsModelAssumption.b_ne_zero {m n : ℕ} {ψ φ : ℝ → ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {σ : ℝ} (h : IsModelAssumption ψ φ A b σ) :
    b ≠ 0 := by
  rintro rfl
  have hlt : σ < 0 := by simpa [h.2.1.2.2.1] using h.2.2.2.2
  linarith [h.2.2.2.1]

/-- Any loss function satisfying `IsLossPhi` is monotone nondecreasing on `[0, ∞)`. -/
theorem IsLossPhi.monotoneOn {φ : ℝ → ℝ} (hφ : IsLossPhi φ) : MonotoneOn φ (Set.Ici 0) := by
  intro s hs t ht hst
  rcases eq_or_lt_of_le hst with rfl | hlt
  · exact le_rfl
  · have hcont : ContinuousOn φ (Set.Icc s t) :=
      hφ.1.mono fun u hu ↦ le_trans hs hu.1
    have hdiff : ∀ u ∈ Set.Ioo s t, HasDerivAt φ (deriv φ u) u :=
      fun u hu ↦ (hφ.2.2.2.1 u (lt_of_le_of_lt hs hu.1)).hasDerivAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ (deriv φ) hlt hcont hdiff
    have hc_pos : 0 < c := lt_of_le_of_lt hs hc.1
    have hderiv_nonneg : 0 ≤ deriv φ c := hφ.2.2.2.2.1 c hc_pos
    rw [hslope, div_nonneg_iff] at hderiv_nonneg
    rcases hderiv_nonneg with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith

/-- Any loss function satisfying `IsLossPhi` takes nonnegative values on `[0, ∞)`. -/
theorem IsLossPhi.nonneg {φ : ℝ → ℝ} (hφ : IsLossPhi φ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ φ t := by
  simpa [hφ.2.2.1] using hφ.monotoneOn (Set.mem_Ici.mpr le_rfl) ht ht

/-- If `φ` satisfies `IsLossPhi` and `deriv φ` tends to `l` as `t → 0⁺`, then `φ` has right
derivative `l` within `[0, ∞)` at `0`. -/
theorem IsLossPhi.hasDerivWithinAt_zero_of_tendsto {φ : ℝ → ℝ} (hφ : IsLossPhi φ) {l : ℝ}
    (hl : Tendsto (deriv φ) (𝓝[>] 0) (𝓝 l)) :
    HasDerivWithinAt φ l (Set.Ici 0) 0 := by
  have hdiff_set : Set.Ici (0 : ℝ) \ {0} = Set.Ioi 0 := by
    ext u
    simp [lt_iff_le_and_ne, eq_comm]
  rw [hasDerivWithinAt_iff_tendsto_slope, hdiff_set]
  rw [Metric.tendsto_nhdsWithin_nhds] at hl ⊢
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := hl ε hε
  refine ⟨δ, hδ, fun t ht htdist ↦ ?_⟩
  have ht_pos : 0 < t := ht
  have hcont : ContinuousOn φ (Set.Icc 0 t) :=
    hφ.1.mono Set.Icc_subset_Ici_self
  have hdiff : ∀ u ∈ Set.Ioo 0 t, HasDerivAt φ (deriv φ u) u :=
    fun u hu ↦ (hφ.2.2.2.1 u hu.1).hasDerivAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ (deriv φ) ht_pos hcont hdiff
  have hcdist : dist c 0 < δ := by
    rw [Real.dist_0_eq_abs, abs_of_pos hc.1]
    rw [Real.dist_0_eq_abs, abs_of_pos ht_pos] at htdist
    exact lt_trans hc.2 htdist
  have hslope_eq : slope φ 0 t = deriv φ c := by
    rw [slope_def_field, hslope]
  rw [hslope_eq]
  exact hball hc.1 hcdist

/-- At `0`, `φ` is differentiable within `[0, ∞)` with strictly positive right derivative equal to
the right-hand limit of `deriv φ`. -/
theorem IsLossPhi.hasDerivWithinAt_zero {φ : ℝ → ℝ} (hφ : IsLossPhi φ) :
    HasDerivWithinAt φ (derivWithin φ (Set.Ici 0) 0) (Set.Ici 0) 0 ∧
      0 < derivWithin φ (Set.Ici 0) 0 ∧
      Tendsto (deriv φ) (𝓝[>] 0) (𝓝 (derivWithin φ (Set.Ici 0) 0)) := by
  obtain ⟨l, hl_pos, hl_lim⟩ := hφ.2.2.2.2.2
  have hd : HasDerivWithinAt φ l (Set.Ici 0) 0 := hφ.hasDerivWithinAt_zero_of_tendsto hl_lim
  have heq : derivWithin φ (Set.Ici 0) 0 = l := hd.derivWithin (uniqueDiffWithinAt_Ici 0)
  rw [heq]
  exact ⟨hd, hl_pos, hl_lim⟩

/-- The right derivative of `φ` at `0` is strictly positive. -/
theorem IsLossPhi.derivWithin_zero_pos {φ : ℝ → ℝ} (hφ : IsLossPhi φ) :
    0 < derivWithin φ (Set.Ici 0) 0 :=
  hφ.hasDerivWithinAt_zero.2.1

/-- On `(0, ∞)`, `derivWithin φ (Set.Ici 0) t` agrees with the ordinary derivative `deriv φ t`. -/
theorem IsLossPhi.derivWithin_eq_deriv {φ : ℝ → ℝ} (_hφ : IsLossPhi φ) {t : ℝ} (ht : 0 < t) :
    derivWithin φ (Set.Ici 0) t = deriv φ t :=
  derivWithin_of_mem_nhds (Ici_mem_nhds ht)

/-- At every `t ≥ 0`, `φ` has derivative `derivWithin φ (Set.Ici 0) t` within `[0, ∞)`. -/
theorem IsLossPhi.hasDerivWithinAt {φ : ℝ → ℝ} (hφ : IsLossPhi φ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt φ (derivWithin φ (Set.Ici 0) t) (Set.Ici 0) t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · exact hφ.hasDerivWithinAt_zero.1
  · rw [hφ.derivWithin_eq_deriv ht_pos]
    exact (hφ.2.2.2.1 t ht_pos).hasDerivAt.hasDerivWithinAt

/-- Every `φ` satisfying `IsLossPhi` is differentiable within `[0, ∞)` on `[0, ∞)`. -/
theorem IsLossPhi.differentiableOn {φ : ℝ → ℝ} (hφ : IsLossPhi φ) :
    DifferentiableOn ℝ φ (Set.Ici 0) :=
  fun _ ht ↦ (hφ.hasDerivWithinAt ht).differentiableWithinAt

/-- The right derivative `derivWithin φ (Set.Ici 0) t` is nonnegative for all `t ≥ 0`. -/
theorem IsLossPhi.derivWithin_nonneg {φ : ℝ → ℝ} (hφ : IsLossPhi φ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ derivWithin φ (Set.Ici 0) t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · exact hφ.derivWithin_zero_pos.le
  · rw [hφ.derivWithin_eq_deriv ht_pos]
    exact hφ.2.2.2.2.1 t ht_pos

/-- Concavity of `φ` makes `derivWithin φ (Set.Ici 0)` antitone on `[0, ∞)`. -/
theorem IsLossPhi.antitoneOn_derivWithin {φ : ℝ → ℝ} (hφ : IsLossPhi φ) :
    AntitoneOn (derivWithin φ (Set.Ici 0)) (Set.Ici 0) :=
  hφ.2.1.antitoneOn_derivWithin hφ.differentiableOn

/-- By antitonicity and Darboux's theorem on `[0, ∞)`, the right derivative
`derivWithin φ (Set.Ici 0)` is continuous on `[0, ∞)`. -/
theorem IsLossPhi.continuousOn_derivWithin {φ : ℝ → ℝ} (hφ : IsLossPhi φ) :
    ContinuousOn (derivWithin φ (Set.Ici 0)) (Set.Ici 0) :=
  (AntitoneOn.continuousOn_iff_isDarbouxOn (convex_Ici 0) hφ.antitoneOn_derivWithin).mpr
    (Real.isDarbouxOn_of_hasDerivWithinAt (convex_Ici 0) fun _ hx ↦ hφ.hasDerivWithinAt hx)

/-- First-order concave tangent majorization for `φ` on `[0, ∞)`:
`φ s ≤ φ t + derivWithin φ (Set.Ici 0) t * (s - t)`. -/
theorem IsLossPhi.apply_le_add_derivWithin_mul {φ : ℝ → ℝ} (hφ : IsLossPhi φ) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    φ s ≤ φ t + derivWithin φ (Set.Ici 0) t * (s - t) := by
  rcases lt_trichotomy s t with hst | rfl | hts
  · have hsl : derivWithin φ (Set.Ici 0) t ≤ slope φ s t :=
      hφ.2.1.le_slope_of_hasDerivWithinAt hs ht hst (hφ.hasDerivWithinAt ht)
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hst)] at hsl
    linarith
  · simp
  · have hsl : slope φ t s ≤ derivWithin φ (Set.Ici 0) t :=
      hφ.2.1.slope_le_of_hasDerivWithinAt ht hs hts (hφ.hasDerivWithinAt ht)
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hts)] at hsl
    linarith

/-- On `[0, ∞)`, `derivWithin φ (Set.Ici 0) t = 0` if and only if `t` maximizes `φ` on `[0, ∞)`. -/
theorem IsLossPhi.derivWithin_eq_zero_iff_forall_le {φ : ℝ → ℝ} (hφ : IsLossPhi φ) {t : ℝ}
    (ht : 0 ≤ t) :
    derivWithin φ (Set.Ici 0) t = 0 ↔ ∀ s ≥ 0, φ s ≤ φ t := by
  constructor
  · intro h0 s hs
    have htan := hφ.apply_le_add_derivWithin_mul hs ht
    rw [h0] at htan
    linarith
  · intro hmax
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · exfalso
      have hd := hφ.hasDerivWithinAt_zero.1
      have hl := hφ.derivWithin_zero_pos
      rw [hasDerivWithinAt_iff_tendsto_slope] at hd
      have hev : ∀ᶠ s in 𝓝[Set.Ici 0 \ {0}] (0 : ℝ), 0 < slope φ 0 s :=
        hd.eventually (Ioi_mem_nhds hl)
      have hnhds : 𝓝[>] (0 : ℝ) ≤ 𝓝[Set.Ici 0 \ {0}] (0 : ℝ) := by
        refine nhdsWithin_mono 0 ?_
        intro s hs
        exact ⟨le_of_lt hs, ne_of_gt hs⟩
      obtain ⟨s, hslope_pos, hs_pos⟩ := ((hev.filter_mono hnhds).and self_mem_nhdsWithin).exists
      rw [slope_def_field, sub_zero, div_pos_iff_of_pos_right hs_pos] at hslope_pos
      linarith [hmax s (le_of_lt hs_pos)]
    · have hloc : IsLocalMax φ t :=
        IsMaxOn.isLocalMax (fun s hs ↦ hmax s hs) (Ici_mem_nhds ht_pos)
      rw [hφ.derivWithin_eq_deriv ht_pos]
      exact hloc.deriv_eq_zero

/-- If `derivWithin φ (Set.Ici 0) s > 0` and `derivWithin φ (Set.Ici 0) t = 0` on `[0, ∞)`, then
`φ s < φ t`. -/
theorem IsLossPhi.lt_of_derivWithin_pos_of_derivWithin_eq_zero {φ : ℝ → ℝ} (hφ : IsLossPhi φ)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hs_pos : 0 < derivWithin φ (Set.Ici 0) s) (ht_zero : derivWithin φ (Set.Ici 0) t = 0) :
    φ s < φ t := by
  have hst : s < t := by
    by_contra hnot
    have hts : t ≤ s := not_lt.mp hnot
    have hle := hφ.antitoneOn_derivWithin ht hs hts
    linarith
  have hcont_at : ContinuousWithinAt (derivWithin φ (Set.Ici 0)) (Set.Ici 0) s :=
    hφ.continuousOn_derivWithin s hs
  have hev : ∀ᶠ u in 𝓝[Set.Ici 0] s, 0 < derivWithin φ (Set.Ici 0) u :=
    hcont_at.eventually (Ioi_mem_nhds hs_pos)
  have hIoo : Set.Ioo s t ∈ 𝓝[>] s := Ioo_mem_nhdsGT hst
  have hmono : 𝓝[>] s ≤ 𝓝[Set.Ici 0] s :=
    nhdsWithin_mono s fun u hu ↦ le_trans hs (le_of_lt hu)
  obtain ⟨u, hu_pos, hu_mem⟩ := ((hev.filter_mono hmono).and hIoo).exists
  have hu_nonneg : 0 ≤ u := le_trans hs (le_of_lt hu_mem.1)
  have htan := hφ.apply_le_add_derivWithin_mul hs hu_nonneg
  have hsu_neg : s - u < 0 := sub_neg.mpr hu_mem.1
  have hprod_neg : derivWithin φ (Set.Ici 0) u * (s - u) < 0 :=
    mul_neg_of_pos_of_neg hu_pos hsu_neg
  have hlt_u : φ s < φ u := by linarith
  exact lt_of_lt_of_le hlt_u (hφ.monotoneOn hu_nonneg ht (le_of_lt hu_mem.2))

/-- Global chain rule for `x ↦ φ (x^2)` on all of `ℝ` (including `x = 0`). -/
theorem IsLossPhi.hasDerivAt_comp_sq {φ : ℝ → ℝ} (hφ : IsLossPhi φ) (r : ℝ) :
    HasDerivAt (fun x : ℝ ↦ φ (x ^ 2)) (2 * r * derivWithin φ (Set.Ici 0) (r ^ 2)) r := by
  have hsq : HasDerivWithinAt (fun x : ℝ ↦ x ^ 2) (2 * r) Set.univ r := by
    have hd : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * r) r := by
      simpa using (hasDerivAt_pow 2 r)
    exact hd.hasDerivWithinAt
  have hmaps : Set.MapsTo (fun x : ℝ ↦ x ^ 2) Set.univ (Set.Ici 0) :=
    fun x _ ↦ sq_nonneg x
  have hcomp : HasDerivWithinAt (φ ∘ fun x : ℝ ↦ x ^ 2)
      (derivWithin φ (Set.Ici 0) (r ^ 2) * (2 * r)) Set.univ r :=
    HasDerivWithinAt.comp r (hφ.hasDerivWithinAt (sq_nonneg r)) hsq hmaps
  rw [hasDerivWithinAt_univ] at hcomp
  simpa [Function.comp_def, mul_comm] using hcomp

/-- Strict monotonicity of `ψ` on `[0, ∞)` under `IsPenaltyPsi`. -/
theorem IsPenaltyPsi.strictMonoOn {ψ : ℝ → ℝ} (hψ : IsPenaltyPsi ψ) :
    StrictMonoOn ψ (Set.Ici 0) := by
  intro s hs t _ hlt
  have hcont : ContinuousOn ψ (Set.Icc s t) :=
    hψ.1.mono fun u hu ↦ le_trans hs hu.1
  have hdiff : ∀ u ∈ Set.Ioo s t, HasDerivAt ψ (deriv ψ u) u :=
    fun u hu ↦ (hψ.2.2.2.2.1 u (lt_of_le_of_lt hs hu.1)).hasDerivAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope ψ (deriv ψ) hlt hcont hdiff
  have hc_pos : 0 < c := lt_of_le_of_lt hs hc.1
  have hderiv_pos : 0 < deriv ψ c := hψ.2.2.2.2.2.1 c hc_pos
  rw [hslope, div_pos_iff_of_pos_right (sub_pos.mpr hlt)] at hderiv_pos
  linarith

/-- Nonnegativity of `ψ` on `[0, ∞)` under `IsPenaltyPsi`. -/
theorem IsPenaltyPsi.nonneg {ψ : ℝ → ℝ} (hψ : IsPenaltyPsi ψ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ ψ t :=
  hψ.isLossPhi.nonneg ht

/-- Strict positivity of `ψ` on `(0, ∞)` under `IsPenaltyPsi`. -/
theorem IsPenaltyPsi.pos {ψ : ℝ → ℝ} (hψ : IsPenaltyPsi ψ) {t : ℝ} (ht : 0 < t) :
    0 < ψ t := by
  simpa [hψ.2.2.1] using hψ.strictMonoOn (Set.mem_Ici.mpr le_rfl) ht.le ht

/-- On `[0, ∞)`, `ψ t = 0` if and only if `t = 0`. -/
theorem IsPenaltyPsi.eq_zero_iff_of_nonneg {ψ : ℝ → ℝ} (hψ : IsPenaltyPsi ψ) {t : ℝ}
    (ht : 0 ≤ t) :
    ψ t = 0 ↔ t = 0 := by
  constructor
  · intro h0
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · rfl
    · linarith [hψ.pos ht_pos]
  · rintro rfl
    exact hψ.2.2.1

/-- The right derivative of `ψ` at `0` is strictly positive. -/
theorem IsPenaltyPsi.derivWithin_zero_pos {ψ : ℝ → ℝ} (hψ : IsPenaltyPsi ψ) :
    0 < derivWithin ψ (Set.Ici 0) 0 :=
  hψ.isLossPhi.derivWithin_zero_pos

/-- On `(0, ∞)`, `derivWithin ψ (Set.Ici 0) t = deriv ψ t`. -/
theorem IsPenaltyPsi.derivWithin_eq_deriv {ψ : ℝ → ℝ} (hψ : IsPenaltyPsi ψ) {t : ℝ} (ht : 0 < t) :
    derivWithin ψ (Set.Ici 0) t = deriv ψ t :=
  hψ.isLossPhi.derivWithin_eq_deriv ht

/-- At every `t ≥ 0`, `ψ` has right derivative `derivWithin ψ (Set.Ici 0) t` within `[0, ∞)`. -/
theorem IsPenaltyPsi.hasDerivWithinAt {ψ : ℝ → ℝ} (hψ : IsPenaltyPsi ψ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt ψ (derivWithin ψ (Set.Ici 0) t) (Set.Ici 0) t :=
  hψ.isLossPhi.hasDerivWithinAt ht

/-- Strict positivity of the right derivative `derivWithin ψ (Set.Ici 0) t` for all `t ≥ 0`. -/
theorem IsPenaltyPsi.derivWithin_pos {ψ : ℝ → ℝ} (hψ : IsPenaltyPsi ψ) {t : ℝ} (ht : 0 ≤ t) :
    0 < derivWithin ψ (Set.Ici 0) t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · exact hψ.derivWithin_zero_pos
  · rw [hψ.derivWithin_eq_deriv ht_pos]
    exact hψ.2.2.2.2.2.1 t ht_pos

/-- Strict concavity of `ψ` makes `derivWithin ψ (Set.Ici 0)` strictly antitone on `[0, ∞)`. -/
theorem IsPenaltyPsi.strictAntiOn_derivWithin {ψ : ℝ → ℝ} (hψ : IsPenaltyPsi ψ) :
    StrictAntiOn (derivWithin ψ (Set.Ici 0)) (Set.Ici 0) :=
  hψ.2.1.strictAntiOn_derivWithin hψ.isLossPhi.differentiableOn

/-- Antitonicity of `derivWithin ψ (Set.Ici 0)` on `[0, ∞)`. -/
theorem IsPenaltyPsi.antitoneOn_derivWithin {ψ : ℝ → ℝ} (hψ : IsPenaltyPsi ψ) :
    AntitoneOn (derivWithin ψ (Set.Ici 0)) (Set.Ici 0) :=
  hψ.isLossPhi.antitoneOn_derivWithin

/-- Continuity of the right derivative `derivWithin ψ (Set.Ici 0)` on `[0, ∞)`. -/
theorem IsPenaltyPsi.continuousOn_derivWithin {ψ : ℝ → ℝ} (hψ : IsPenaltyPsi ψ) :
    ContinuousOn (derivWithin ψ (Set.Ici 0)) (Set.Ici 0) :=
  hψ.isLossPhi.continuousOn_derivWithin

/-- First-order concave tangent majorization for `ψ` on `[0, ∞)`. -/
theorem IsPenaltyPsi.apply_le_add_derivWithin_mul {ψ : ℝ → ℝ} (hψ : IsPenaltyPsi ψ) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ψ s ≤ ψ t + derivWithin ψ (Set.Ici 0) t * (s - t) :=
  hψ.isLossPhi.apply_le_add_derivWithin_mul hs ht

/-- Strict first-order concave tangent inequality for `ψ` on `[0, ∞)` when `s ≠ t`. -/
theorem IsPenaltyPsi.apply_lt_add_derivWithin_mul {ψ : ℝ → ℝ} (hψ : IsPenaltyPsi ψ) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s ≠ t) :
    ψ s < ψ t + derivWithin ψ (Set.Ici 0) t * (s - t) := by
  rcases lt_or_gt_of_ne hst with hlt | hgt
  · have hsl : derivWithin ψ (Set.Ici 0) t < slope ψ s t :=
      hψ.2.1.lt_slope_of_hasDerivWithinAt hs ht hlt (hψ.hasDerivWithinAt ht)
    rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hlt)] at hsl
    linarith
  · have hsl : slope ψ t s < derivWithin ψ (Set.Ici 0) t :=
      hψ.2.1.slope_lt_of_hasDerivWithinAt ht hs hgt (hψ.hasDerivWithinAt ht)
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hgt)] at hsl
    linarith

end

end Papers.arxiv_2511_19163
