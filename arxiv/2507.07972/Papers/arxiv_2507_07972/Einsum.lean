module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Garimella, Austin Ebel, Brandon
   Reagen, "EinHops: Einsum Notation for Expressive Homomorphic Operations on RNS-CKKS Tensors",
   arXiv:2507.07972, https://arxiv.org/abs/2507.07972. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.Dedup
public import Mathlib.Data.Nat.Log

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.FinRange

/-!
# Einsum Notation, 3-Step Decomposition, Zero-Padding, and Tree Multiplication
(Sections 2.2, 3, and 4.2 of `arXiv:2507.07972`)

This module formalizes the conceptual einsum semantics and FHE-friendly decomposition introduced
in Sections 2.2, 3, and 4.2 (`main.tex`, lines 248–405, 452–454):

- `EinsumSpec α k`: an explicit `k`-operand einsum equation labeling each operand's dimensions
  (`opAxes`) and the output dimensions (`outAxes`), together with the EinHops canonical broadcast
  axis ordering `broadcastAxes = contractAxes ++ outAxes` (`main.tex:462`), placing all
  contraction dimensions outer and desired output dimensions inner.
- Multi-indexed tensors `Tensor dim axes R := AxisVal dim axes → R` and direct einsum semantics
  `evalEinsum`.
- The 3-step conceptual decomposition (`broadcastTensor` → `hadamardProd` → `reduceTensor`) and
  its exact equivalence to `evalEinsum` (`einsum_eq_three_step_decomp`, `main.tex:357`), plus
  invariance under arbitrary permutation of the contraction axis ordering.
- Zero-padding to larger (in particular power-of-two) dimensions (`zeroPadTensor`) and exact
  preservation of einsum semantics (`evalEinsum_zeroPad`, `main.tex:418, 484`).
- Balanced binary tree-based SIMD multiplication (`treeMul`) of `k` operand vectors, proving
  exact equivalence to pointwise `k`-ary products and exact multiplicative depth
  `treeMulDepth k = Nat.clog 2 k` (`main.tex:452–454`).

All theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2507_07972

/-! ### Einsum Specifications and Canonical Axis Orderings (`main.tex:251–264, 462`) -/

/-- An explicit `k`-operand einsum specification with axis labels in `α` (`main.tex:255`). -/
@[ext]
public structure EinsumSpec (α : Type*) (k : ℕ) where
  /-- Ordered distinct axis labels for each operand `r : Fin k`. -/
  opAxes : Fin k → List α
  /-- Ordered distinct axis labels for the output tensor. -/
  outAxes : List α
  /-- Each operand's dimensions have distinct axis labels. -/
  opAxes_nodup : ∀ r, (opAxes r).Nodup
  /-- Output dimensions have distinct axis labels. -/
  outAxes_nodup : outAxes.Nodup
  /-- Every output axis label appears in at least one input operand. -/
  outAxes_subset : ∀ a ∈ outAxes, ∃ r, a ∈ opAxes r

/-- Deduplicated list of all axis labels appearing across the input operands (`main.tex:364`). -/
public def allAxes {α : Type*} [DecidableEq α] {k : ℕ} (spec : EinsumSpec α k) : List α :=
  ((List.finRange k).flatMap spec.opAxes).dedup

/-- Computational formula for `allAxes`. -/
public theorem allAxes_eq {α : Type*} [DecidableEq α] {k : ℕ} (spec : EinsumSpec α k) :
    allAxes spec = ((List.finRange k).flatMap spec.opAxes).dedup := by
  rfl

/-- Contraction axes: input axes omitted from `outAxes` (`main.tex:263, 321, 462`). -/
public def contractAxes {α : Type*} [DecidableEq α] {k : ℕ} (spec : EinsumSpec α k) : List α :=
  (allAxes spec).filter (fun a ↦ decide (a ∉ spec.outAxes))

/-- Computational formula for `contractAxes`. -/
public theorem contractAxes_eq {α : Type*} [DecidableEq α] {k : ℕ} (spec : EinsumSpec α k) :
    contractAxes spec = (allAxes spec).filter (fun a ↦ decide (a ∉ spec.outAxes)) := by
  rfl

/-- EinHops canonical broadcast axis ordering `contractAxes ++ outAxes`: contraction dimensions are
placed as outer dimensions and output dimensions as inner dimensions (`main.tex:462`). -/
@[expose]
public def broadcastAxes {α : Type*} [DecidableEq α] {k : ℕ} (spec : EinsumSpec α k) : List α :=
  contractAxes spec ++ spec.outAxes

/-- Computational formula for `broadcastAxes`. -/
public theorem broadcastAxes_eq {α : Type*} [DecidableEq α] {k : ℕ} (spec : EinsumSpec α k) :
    broadcastAxes spec = contractAxes spec ++ spec.outAxes := by
  rfl

/-- Dimensions present in `broadcastAxes` that must be inserted and broadcast for operand `r`
(`main.tex:367, 450`). -/
public def missingAxes {α : Type*} [DecidableEq α] {k : ℕ}
    (spec : EinsumSpec α k) (r : Fin k) : List α :=
  (broadcastAxes spec).filter (fun a ↦ decide (a ∉ spec.opAxes r))

/-- Membership characterization of `allAxes`. -/
public theorem mem_allAxes_iff {α : Type*} [DecidableEq α] {k : ℕ}
    (spec : EinsumSpec α k) (a : α) :
    a ∈ allAxes spec ↔ ∃ r : Fin k, a ∈ spec.opAxes r := by
  unfold allAxes
  simp only [List.mem_dedup, List.mem_flatMap, List.mem_finRange, true_and]

/-- `allAxes` has no duplicate labels. -/
public theorem allAxes_nodup {α : Type*} [DecidableEq α] {k : ℕ} (spec : EinsumSpec α k) :
    (allAxes spec).Nodup :=
  List.nodup_dedup _

/-- Membership characterization of `contractAxes`. -/
public theorem mem_contractAxes_iff {α : Type*} [DecidableEq α] {k : ℕ}
    (spec : EinsumSpec α k) (a : α) :
    a ∈ contractAxes spec ↔ (∃ r : Fin k, a ∈ spec.opAxes r) ∧ a ∉ spec.outAxes := by
  unfold contractAxes
  simp only [List.mem_filter, mem_allAxes_iff, decide_eq_true_eq]

/-- `contractAxes` has no duplicate labels. -/
public theorem contractAxes_nodup {α : Type*} [DecidableEq α] {k : ℕ} (spec : EinsumSpec α k) :
    (contractAxes spec).Nodup :=
  (allAxes_nodup spec).filter _

/-- `contractAxes` and `outAxes` are disjoint. -/
public theorem disjoint_contractAxes_outAxes {α : Type*} [DecidableEq α] {k : ℕ}
    (spec : EinsumSpec α k) :
    (contractAxes spec).Disjoint spec.outAxes := by
  intro a haC haO
  exact ((mem_contractAxes_iff spec a).mp haC).2 haO

/-- `broadcastAxes` has no duplicate labels. -/
public theorem broadcastAxes_nodup {α : Type*} [DecidableEq α] {k : ℕ} (spec : EinsumSpec α k) :
    (broadcastAxes spec).Nodup :=
  List.nodup_append.mpr
    ⟨contractAxes_nodup spec, spec.outAxes_nodup,
      fun _ ha _ hb h ↦ disjoint_contractAxes_outAxes spec ha (h ▸ hb)⟩

/-- Membership characterization of `broadcastAxes`: it contains every input axis label. -/
public theorem mem_broadcastAxes_iff {α : Type*} [DecidableEq α] {k : ℕ}
    (spec : EinsumSpec α k) (a : α) :
    a ∈ broadcastAxes spec ↔ ∃ r : Fin k, a ∈ spec.opAxes r := by
  unfold broadcastAxes
  rw [List.mem_append, mem_contractAxes_iff]
  constructor
  · rintro (⟨h, _⟩ | ho)
    · exact h
    · exact spec.outAxes_subset a ho
  · intro h
    by_cases ho : a ∈ spec.outAxes
    · exact Or.inr ho
    · exact Or.inl ⟨h, ho⟩

/-- Every operand's axis list is contained in `broadcastAxes`. -/
public theorem opAxes_subset_broadcast {α : Type*} [DecidableEq α] {k : ℕ}
    (spec : EinsumSpec α k) (r : Fin k) :
    ∀ a ∈ spec.opAxes r, a ∈ broadcastAxes spec :=
  fun a ha ↦ (mem_broadcastAxes_iff spec a).mpr ⟨r, ha⟩

/-- `missingAxes` has no duplicate labels. -/
public theorem missingAxes_nodup {α : Type*} [DecidableEq α] {k : ℕ}
    (spec : EinsumSpec α k) (r : Fin k) :
    (missingAxes spec r).Nodup :=
  (broadcastAxes_nodup spec).filter _

/-- Membership characterization of `missingAxes`. -/
public theorem mem_missingAxes_iff {α : Type*} [DecidableEq α] {k : ℕ}
    (spec : EinsumSpec α k) (r : Fin k) (a : α) :
    a ∈ missingAxes spec r ↔ a ∈ broadcastAxes spec ∧ a ∉ spec.opAxes r := by
  unfold missingAxes
  simp only [List.mem_filter, decide_eq_true_eq]

/-! ### Multi-Indexed Tensors and Einsum Semantics (`main.tex:251–322`) -/

/-- A multi-index assigning to each axis `a ∈ axes` a coordinate in `Fin (dim a)`. -/
public abbrev AxisVal {α : Type*} [DecidableEq α] (dim : α → ℕ) (axes : List α) : Type _ :=
  (a : axes.toFinset) → Fin (dim a.1)

/-- An `R`-valued multi-dimensional tensor indexed by `axes` with axis sizes `dim`. -/
public abbrev Tensor {α : Type*} [DecidableEq α] (dim : α → ℕ) (axes : List α)
    (R : Type*) : Type _ :=
  AxisVal dim axes → R

/-- Restrict a multi-index on `axes₂` to a subset of axes `axes₁`. -/
public def restrictVal {α : Type*} [DecidableEq α] {dim : α → ℕ} {axes₁ axes₂ : List α}
    (h : ∀ a ∈ axes₁, a ∈ axes₂) (x : AxisVal dim axes₂) : AxisVal dim axes₁ :=
  fun a ↦ x ⟨a.1, List.mem_toFinset.mpr (h a.1 (List.mem_toFinset.mp a.2))⟩

/-- Evaluation formula for `restrictVal`. -/
public theorem restrictVal_apply {α : Type*} [DecidableEq α] {dim : α → ℕ} {axes₁ axes₂ : List α}
    (h : ∀ a ∈ axes₁, a ∈ axes₂) (x : AxisVal dim axes₂) (a : axes₁.toFinset) :
    restrictVal h x a = x ⟨a.1, List.mem_toFinset.mpr (h a.1 (List.mem_toFinset.mp a.2))⟩ := by
  rfl

/-- Join multi-indices on `l₁` and `l₂` into a multi-index on `l₁ ++ l₂` (preferring `l₁` on any
overlap, and giving a bijection when `l₁.Disjoint l₂`). -/
public def joinVal {α : Type*} [DecidableEq α] {dim : α → ℕ} {l₁ l₂ : List α}
    (x₁ : AxisVal dim l₁) (x₂ : AxisVal dim l₂) : AxisVal dim (l₁ ++ l₂) :=
  fun a ↦
    if h : a.1 ∈ l₁ then x₁ ⟨a.1, List.mem_toFinset.mpr h⟩
    else x₂ ⟨a.1, List.mem_toFinset.mpr
      ((List.mem_append.mp (List.mem_toFinset.mp a.2)).resolve_left h)⟩

/-- Evaluating `joinVal x₁ x₂` on an axis in `l₁` returns the coordinate from `x₁`. -/
public theorem joinVal_apply_left {α : Type*} [DecidableEq α] {dim : α → ℕ} {l₁ l₂ : List α}
    (x₁ : AxisVal dim l₁) (x₂ : AxisVal dim l₂) (a : (l₁ ++ l₂).toFinset) (ha : a.1 ∈ l₁) :
    joinVal x₁ x₂ a = x₁ ⟨a.1, List.mem_toFinset.mpr ha⟩ := by
  unfold joinVal
  simp only [ha, ↓reduceDIte]

/-- Evaluating `joinVal x₁ x₂` on an axis not in `l₁` returns the coordinate from `x₂`. -/
public theorem joinVal_apply_right {α : Type*} [DecidableEq α] {dim : α → ℕ} {l₁ l₂ : List α}
    (x₁ : AxisVal dim l₁) (x₂ : AxisVal dim l₂) (a : (l₁ ++ l₂).toFinset) (ha : a.1 ∉ l₁) :
    joinVal x₁ x₂ a = x₂ ⟨a.1, List.mem_toFinset.mpr
      ((List.mem_append.mp (List.mem_toFinset.mp a.2)).resolve_left ha)⟩ := by
  unfold joinVal
  simp only [ha, ↓reduceDIte]

/-- Restricting `joinVal x₁ x₂` to the left block `l₁` recovers `x₁`. -/
public theorem restrictVal_joinVal_left {α : Type*} [DecidableEq α] {dim : α → ℕ}
    {l₁ l₂ : List α} (x₁ : AxisVal dim l₁) (x₂ : AxisVal dim l₂) :
    restrictVal (fun _ ha ↦ List.mem_append_left l₂ ha) (joinVal x₁ x₂) = x₁ := by
  ext a
  have ha : a.1 ∈ l₁ := List.mem_toFinset.mp a.2
  simp only [restrictVal, joinVal, ha, ↓reduceDIte]

/-- Restricting `joinVal x₁ x₂` to the right block `l₂` recovers `x₂` when `l₁` and `l₂` are
disjoint. -/
public theorem restrictVal_joinVal_right {α : Type*} [DecidableEq α] {dim : α → ℕ}
    {l₁ l₂ : List α} (hd : l₁.Disjoint l₂) (x₁ : AxisVal dim l₁) (x₂ : AxisVal dim l₂) :
    restrictVal (fun _ ha ↦ List.mem_append_right l₁ ha) (joinVal x₁ x₂) = x₂ := by
  ext a
  have ha₂ : a.1 ∈ l₂ := List.mem_toFinset.mp a.2
  have hna₁ : a.1 ∉ l₁ := fun ha₁ ↦ hd ha₁ ha₂
  simp only [restrictVal, joinVal, hna₁, ↓reduceDIte]

/-- Rejoining the left and right restrictions of `x : AxisVal dim (l₁ ++ l₂)` recovers `x`. -/
public theorem joinVal_restrictVal {α : Type*} [DecidableEq α] {dim : α → ℕ}
    {l₁ l₂ : List α} (x : AxisVal dim (l₁ ++ l₂)) :
    joinVal (restrictVal (fun _ ha ↦ List.mem_append_left l₂ ha) x)
      (restrictVal (fun _ ha ↦ List.mem_append_right l₁ ha) x) = x := by
  ext a
  simp only [joinVal, restrictVal]
  split_ifs <;> rfl

/-- Bijection `AxisVal dim l₁ × AxisVal dim l₂ ≃ AxisVal dim (l₁ ++ l₂)` for disjoint lists. -/
public def joinValEquiv {α : Type*} [DecidableEq α] {dim : α → ℕ}
    {l₁ l₂ : List α} (hd : l₁.Disjoint l₂) :
    AxisVal dim l₁ × AxisVal dim l₂ ≃ AxisVal dim (l₁ ++ l₂) where
  toFun p := joinVal p.1 p.2
  invFun x :=
    (restrictVal (fun _ ha ↦ List.mem_append_left l₂ ha) x,
     restrictVal (fun _ ha ↦ List.mem_append_right l₁ ha) x)
  left_inv p := Prod.ext (restrictVal_joinVal_left p.1 p.2) (restrictVal_joinVal_right hd p.1 p.2)
  right_inv x := joinVal_restrictVal x

/-- Direct mathematical semantics of an einsum contraction (`main.tex:251–322`):
at output multi-index `y`, sum over all contraction-axis valuations `c` the product of all `k`
operands evaluated at the induced coordinates. -/
public def evalEinsum {α R : Type*} [DecidableEq α] [CommSemiring R] {k : ℕ}
    (spec : EinsumSpec α k) (dim : α → ℕ)
    (ops : (r : Fin k) → Tensor dim (spec.opAxes r) R) :
    Tensor dim spec.outAxes R :=
  fun y ↦ ∑ c : AxisVal dim (contractAxes spec),
    ∏ r : Fin k, ops r (restrictVal (opAxes_subset_broadcast spec r) (joinVal c y))

/-- Evaluation formula for `evalEinsum`. -/
public theorem evalEinsum_apply {α R : Type*} [DecidableEq α] [CommSemiring R] {k : ℕ}
    (spec : EinsumSpec α k) (dim : α → ℕ)
    (ops : (r : Fin k) → Tensor dim (spec.opAxes r) R) (y : AxisVal dim spec.outAxes) :
    evalEinsum spec dim ops y =
      ∑ c : AxisVal dim (contractAxes spec),
        ∏ r : Fin k, ops r (restrictVal (opAxes_subset_broadcast spec r) (joinVal c y)) := by
  rfl

/-! ### Section 3 Conceptual 3-Step Decomposition (`main.tex:353–405`) -/

/-- Step 1 (Matching dimensions = Expanding + Broadcasting, `main.tex:363–379`): inflate an
operand tensor `T` of shape `axes₁` to the unified broadcast shape `axes₂ ⊇ axes₁`. -/
public def broadcastTensor {α R : Type*} [DecidableEq α] {dim : α → ℕ} {axes₁ axes₂ : List α}
    (h : ∀ a ∈ axes₁, a ∈ axes₂) (T : Tensor dim axes₁ R) : Tensor dim axes₂ R :=
  fun x ↦ T (restrictVal h x)

/-- Evaluation formula for `broadcastTensor`. -/
public theorem broadcastTensor_apply {α R : Type*} [DecidableEq α] {dim : α → ℕ}
    {axes₁ axes₂ : List α} (h : ∀ a ∈ axes₁, a ∈ axes₂) (T : Tensor dim axes₁ R)
    (x : AxisVal dim axes₂) :
    broadcastTensor h T x = T (restrictVal h x) := by
  rfl

/-- Step 2 (Element-wise / Hadamard multiplication, `main.tex:380–381`): multiply all `k`
shape-matched tensors pointwise. -/
public def hadamardProd {α R : Type*} [DecidableEq α] [CommSemiring R] {dim : α → ℕ}
    {axes : List α} {k : ℕ} (Ts : Fin k → Tensor dim axes R) : Tensor dim axes R :=
  fun x ↦ ∏ r : Fin k, Ts r x

/-- Evaluation formula for `hadamardProd`. -/
public theorem hadamardProd_apply {α R : Type*} [DecidableEq α] [CommSemiring R] {dim : α → ℕ}
    {axes : List α} {k : ℕ} (Ts : Fin k → Tensor dim axes R) (x : AxisVal dim axes) :
    hadamardProd Ts x = ∏ r : Fin k, Ts r x := by
  rfl

/-- Step 3 (Reduction along contraction dimensions, `main.tex:403–405`): sum out the outer
contraction axes `C` from a tensor of shape `C ++ O`. -/
public def reduceTensor {α R : Type*} [DecidableEq α] [AddCommMonoid R] {dim : α → ℕ}
    {C O : List α} (T : Tensor dim (C ++ O) R) : Tensor dim O R :=
  fun y ↦ ∑ c : AxisVal dim C, T (joinVal c y)

/-- Evaluation formula for `reduceTensor`. -/
public theorem reduceTensor_apply {α R : Type*} [DecidableEq α] [AddCommMonoid R] {dim : α → ℕ}
    {C O : List α} (T : Tensor dim (C ++ O) R) (y : AxisVal dim O) :
    reduceTensor T y = ∑ c : AxisVal dim C, T (joinVal c y) := by
  rfl

/-- Conceptual 3-step decomposition equivalence (Section 3, `main.tex:357, 363–405`):
broadcasting each operand to `broadcastAxes`, multiplying element-wise, and reducing across
`contractAxes` computes `evalEinsum` identically for every `k`-ary einsum expression. -/
public theorem einsum_eq_three_step_decomp {α R : Type*} [DecidableEq α] [CommSemiring R] {k : ℕ}
    (spec : EinsumSpec α k) (dim : α → ℕ)
    (ops : (r : Fin k) → Tensor dim (spec.opAxes r) R) :
    reduceTensor (C := contractAxes spec) (O := spec.outAxes)
      (hadamardProd (fun r ↦ broadcastTensor (opAxes_subset_broadcast spec r) (ops r))) =
      evalEinsum spec dim ops := by
  rfl

/-- Contraction-order invariance (`main.tex:364, 462, 484`): evaluating the 3-step einsum pipeline
using any other unified broadcast axis list `B` containing the same axis set produces the exact
same output tensor as EinHops's canonical `contractAxes ++ outAxes` ordering. -/
public theorem evalEinsum_eq_of_broadcast_perm {α R : Type*} [DecidableEq α] [CommSemiring R]
    {k : ℕ} (spec : EinsumSpec α k) (dim : α → ℕ)
    (ops : (r : Fin k) → Tensor dim (spec.opAxes r) R)
    {C' : List α} (hC' : ∀ a, a ∈ C' ↔ a ∈ contractAxes spec) :
    (fun y : AxisVal dim spec.outAxes ↦
      ∑ c : AxisVal dim C',
        ∏ r : Fin k, ops r (restrictVal
          (fun a ha ↦ by
            have hb := opAxes_subset_broadcast spec r a ha
            rw [broadcastAxes, List.mem_append] at hb
            rcases hb with hc | ho
            · exact List.mem_append_left _ ((hC' a).mpr hc)
            · exact List.mem_append_right _ ho)
          (joinVal c y))) = evalEinsum spec dim ops := by
  ext y
  unfold evalEinsum
  let eqv : AxisVal dim C' ≃ AxisVal dim (contractAxes spec) :=
    { toFun := fun c a ↦ c ⟨a.1, List.mem_toFinset.mpr ((hC' a.1).mpr (List.mem_toFinset.mp a.2))⟩
      invFun := fun c a ↦ c ⟨a.1, List.mem_toFinset.mpr ((hC' a.1).mp (List.mem_toFinset.mp a.2))⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  refine (Finset.sum_congr rfl fun c _ ↦ Finset.prod_congr rfl fun r _ ↦ ?_).trans
    (Equiv.sum_comp eqv (fun c ↦ ∏ r : Fin k,
      ops r (restrictVal (opAxes_subset_broadcast spec r) (joinVal c y))))
  congr 1
  ext a
  simp only [restrictVal, joinVal, eqv, Equiv.coe_fn_mk]
  by_cases ha : a.1 ∈ C'
  · have haC : a.1 ∈ contractAxes spec := (hC' a.1).mp ha
    simp only [ha, haC, ↓reduceDIte]
  · have hnaC : a.1 ∉ contractAxes spec := fun h ↦ ha ((hC' a.1).mpr h)
    simp only [ha, hnaC, ↓reduceDIte]

/-! ### Zero-Padding to Power-of-Two Dimensions (`main.tex:418, 450, 484`) -/

/-- Zero-pad a tensor of logical dimensions `dim` into a larger tensor of dimensions `padDim`
(e.g., power-of-two padded dimensions, `main.tex:418, 484`): logical indices retain their original
entries and padded indices are set to `0`. -/
public def zeroPadTensor {α R : Type*} [DecidableEq α] [Zero R] {dim padDim : α → ℕ}
    {axes : List α} (T : Tensor dim axes R) : Tensor padDim axes R :=
  fun x ↦
    if h : ∀ a : axes.toFinset, (x a).val < dim a.1 then
      T (fun a ↦ ⟨(x a).val, h a⟩)
    else 0

/-- Restrict a logical multi-index into a padded multi-index when `dim ≤ padDim`. -/
public def embedVal {α : Type*} [DecidableEq α] {dim padDim : α → ℕ} {axes : List α}
    (hle : ∀ a, dim a ≤ padDim a) (x : AxisVal dim axes) : AxisVal padDim axes :=
  fun a ↦ ⟨(x a).val, lt_of_lt_of_le (x a).isLt (hle a.1)⟩

/-- Zero-padding preserves every logical entry exactly. -/
public theorem zeroPadTensor_embedVal {α R : Type*} [DecidableEq α] [Zero R] {dim padDim : α → ℕ}
    {axes : List α} (hle : ∀ a, dim a ≤ padDim a) (T : Tensor dim axes R) (x : AxisVal dim axes) :
    zeroPadTensor (padDim := padDim) T (embedVal hle x) = T x := by
  unfold zeroPadTensor embedVal
  have h : ∀ a : axes.toFinset, (x a).val < dim a.1 := fun a ↦ (x a).isLt
  simp only [h, implies_true, ↓reduceDIte, Fin.eta]

/-- Zero-padding vanishes whenever any coordinate lies in the padded region `≥ dim a`. -/
public theorem zeroPadTensor_eq_zero_of_ge {α R : Type*} [DecidableEq α] [Zero R]
    {dim padDim : α → ℕ} {axes : List α} (T : Tensor dim axes R) (x : AxisVal padDim axes)
    (a : axes.toFinset) (hge : dim a.1 ≤ (x a).val) :
    zeroPadTensor T x = 0 := by
  unfold zeroPadTensor
  have hnot : ¬ ∀ b : axes.toFinset, (x b).val < dim b.1 := fun hall ↦
    not_lt_of_ge hge (hall a)
  simp only [hnot, ↓reduceDIte]

/-- Zero-padding invariance of einsum (`main.tex:418, 484`): evaluating any `k`-ary einsum on
zero-padded operands yields the exact zero-padded logical einsum output (every logical index is
exact and every padded output index is automatically zero). -/
public theorem evalEinsum_zeroPad {α R : Type*} [DecidableEq α] [CommSemiring R] {k : ℕ}
    (spec : EinsumSpec α k) {dim padDim : α → ℕ} (hle : ∀ a, dim a ≤ padDim a)
    (ops : (r : Fin k) → Tensor dim (spec.opAxes r) R) :
    evalEinsum spec padDim (fun r ↦ zeroPadTensor (ops r)) =
      zeroPadTensor (evalEinsum spec dim ops) := by
  ext y
  unfold evalEinsum
  by_cases hy : ∀ a : spec.outAxes.toFinset, (y a).val < dim a.1
  · have hrhs : zeroPadTensor (padDim := padDim)
        (fun y₀ : AxisVal dim spec.outAxes ↦
          ∑ c : AxisVal dim (contractAxes spec),
            ∏ r : Fin k, ops r (restrictVal (opAxes_subset_broadcast spec r) (joinVal c y₀))) y =
        ∑ c : AxisVal dim (contractAxes spec),
          ∏ r : Fin k, ops r (restrictVal (opAxes_subset_broadcast spec r)
            (joinVal c (fun a ↦ ⟨(y a).val, hy a⟩))) := by
      unfold zeroPadTensor
      simp only [hy, implies_true, ↓reduceDIte]
    rw [hrhs]
    let inBounds : AxisVal padDim (contractAxes spec) → Prop :=
      fun c ↦ ∀ a : (contractAxes spec).toFinset, (c a).val < dim a.1
    have hsplit :
        (∑ c : AxisVal padDim (contractAxes spec),
          ∏ r : Fin k, zeroPadTensor (ops r)
            (restrictVal (opAxes_subset_broadcast spec r) (joinVal c y))) =
        ∑ c ∈ Finset.univ.filter (fun c ↦ decide (inBounds c)),
          ∏ r : Fin k, zeroPadTensor (ops r)
            (restrictVal (opAxes_subset_broadcast spec r) (joinVal c y)) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun c _ hcnot ↦ ?_
      have hnot : ¬ inBounds c := by
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] using hcnot
      have hex : ∃ a : (contractAxes spec).toFinset, dim a.1 ≤ (c a).val := by
        by_contra hall
        push Not at hall
        exact hnot hall
      rcases hex with ⟨a, hge⟩
      have haC : a.1 ∈ contractAxes spec := List.mem_toFinset.mp a.2
      obtain ⟨r, har⟩ := ((mem_contractAxes_iff spec a.1).mp haC).1
      refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
      apply zeroPadTensor_eq_zero_of_ge (ops r) _ ⟨a.1, List.mem_toFinset.mpr har⟩
      simp only [restrictVal, joinVal, haC, ↓reduceDIte]
      exact hge
    rw [hsplit]
    symm
    refine Finset.sum_bij (fun c _ ↦ embedVal hle c) ?_ ?_ ?_ ?_
    · intro c _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true ?_⟩
      intro a
      exact (c a).isLt
    · intro c₁ _ c₂ _ heq
      ext a
      exact congr_arg (fun f ↦ (f a).val) heq
    · intro c hc
      have hcin : inBounds c := by
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] using hc
      refine ⟨fun a ↦ ⟨(c a).val, hcin a⟩, Finset.mem_univ _, ?_⟩
      ext a
      rfl
    · intro c _
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      have hsub : ∀ b : (spec.opAxes r).toFinset,
          (restrictVal (opAxes_subset_broadcast spec r) (joinVal (embedVal hle c) y) b).val <
            dim b.1 := by
        intro b
        simp only [restrictVal, joinVal]
        split_ifs with hbC
        · exact (c ⟨b.1, List.mem_toFinset.mpr hbC⟩).isLt
        · exact hy ⟨b.1, List.mem_toFinset.mpr
            ((List.mem_append.mp (opAxes_subset_broadcast spec r b.1
              (List.mem_toFinset.mp b.2))).resolve_left hbC)⟩
      unfold zeroPadTensor
      simp only [hsub, implies_true, ↓reduceDIte]
      congr 1
      ext b
      simp only [restrictVal, joinVal, embedVal]
      split_ifs <;> rfl
  · have hrhs : zeroPadTensor (padDim := padDim)
        (fun y₀ : AxisVal dim spec.outAxes ↦
          ∑ c : AxisVal dim (contractAxes spec),
            ∏ r : Fin k, ops r (restrictVal (opAxes_subset_broadcast spec r) (joinVal c y₀))) y =
        0 := by
      unfold zeroPadTensor
      simp only [hy, ↓reduceDIte]
    rw [hrhs]
    have hex : ∃ a : spec.outAxes.toFinset, dim a.1 ≤ (y a).val := by
      by_contra hall
      push Not at hall
      exact hy hall
    rcases hex with ⟨a, hge⟩
    have haO : a.1 ∈ spec.outAxes := List.mem_toFinset.mp a.2
    have hnaC : a.1 ∉ contractAxes spec := fun hC ↦
      disjoint_contractAxes_outAxes spec hC haO
    obtain ⟨r, har⟩ := spec.outAxes_subset a.1 haO
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
    apply zeroPadTensor_eq_zero_of_ge (ops r) _ ⟨a.1, List.mem_toFinset.mpr har⟩
    simp only [restrictVal, joinVal, hnaC, ↓reduceDIte]
    exact hge

/-! ### Tree-Based SIMD Multiplication and Logarithmic Depth (`main.tex:452–454`) -/

/-- Balanced binary tree multiplication of a list of slot vectors (`main.tex:453`). -/
public def treeMul {R : Type*} [CommSemiring R] {S : ℕ} : List (Fin S → R) → (Fin S → R)
  | [] => 1
  | [v] => v
  | v₁ :: v₂ :: rest =>
      let l := v₁ :: v₂ :: rest
      let half := l.length / 2
      have h1 : (l.take half).length < l.length := by
        rw [List.length_take]
        have : l.length ≥ 2 := by simp only [l, List.length_cons]; omega
        omega
      have h2 : (l.drop half).length < l.length := by
        rw [List.length_drop]
        have : l.length ≥ 2 := by simp only [l, List.length_cons]; omega
        omega
      treeMul (l.take half) * treeMul (l.drop half)
termination_by l => l.length

/-- Multiplicative depth of `treeMul` on `k` operands (`main.tex:453, 590`). -/
public def treeMulDepth : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | n + 2 =>
      let k := n + 2
      have _h1 : k / 2 < k := by omega
      have _h2 : k - k / 2 < k := by omega
      1 + max (treeMulDepth (k / 2)) (treeMulDepth (k - k / 2))
termination_by n => n

/-- `treeMul` computes the exact list product (hence pointwise Hadamard product) of all input
vectors (`main.tex:453`). -/
public theorem treeMul_eq_list_prod {R : Type*} [CommSemiring R] {S : ℕ} :
    ∀ l : List (Fin S → R), treeMul l = l.prod := by
  intro l
  induction hlen : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    match l with
    | [] =>
        simp only [treeMul, List.prod_nil]
    | [v] =>
        simp only [treeMul, List.prod_singleton]
    | v₁ :: v₂ :: rest =>
        set L := v₁ :: v₂ :: rest with hL
        have hlenL : L.length = n := hlen
        have hge2 : 2 ≤ n := by
          rw [← hlenL, hL]
          simp only [List.length_cons]
          omega
        unfold treeMul
        dsimp only
        have hlt1 : (L.take (L.length / 2)).length < n := by
          rw [List.length_take, hlenL]
          omega
        have hlt2 : (L.drop (L.length / 2)).length < n := by
          rw [List.length_drop, hlenL]
          omega
        rw [ih _ hlt1 _ rfl, ih _ hlt2 _ rfl, ← List.prod_append, List.take_append_drop]

/-- Evaluating `treeMul` on `k` slot vectors `vs : Fin k → (Fin S → R)` computes their exact
element-wise Hadamard product `∏ r : Fin k, vs r i` (`main.tex:453`). -/
public theorem treeMul_ofFn {R : Type*} [CommSemiring R] {S k : ℕ}
    (vs : Fin k → (Fin S → R)) (i : Fin S) :
    treeMul (List.ofFn vs) i = ∏ r : Fin k, vs r i := by
  rw [treeMul_eq_list_prod]
  have hfn : (List.ofFn vs).prod i = (List.ofFn (fun r : Fin k ↦ vs r i)).prod := by
    have h1 : ∀ l : List (Fin S → R), l.prod i = (l.map (fun f ↦ f i)).prod := by
      intro l
      induction l with
      | nil => rfl
      | cons hd tl ih => simp only [List.prod_cons, Pi.mul_apply, List.map_cons, ih]
    rw [h1, List.map_ofFn]
    rfl
  rw [hfn, List.prod_ofFn]

/-- Exact multiplicative depth of tree-based multiplication (`main.tex:453, 590`):
for every `k ≥ 1`, `treeMulDepth k = Nat.clog 2 k` (`O(log k)` multiplicative levels). -/
public theorem treeMulDepth_eq_clog : ∀ {k : ℕ}, 1 ≤ k → treeMulDepth k = Nat.clog 2 k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    match k with
    | 0 => omega
    | 1 =>
        simp only [treeMulDepth, Nat.clog_one_right]
    | n + 2 =>
        unfold treeMulDepth
        dsimp only
        have h1 : 1 ≤ (n + 2) / 2 := by omega
        have h2 : 1 ≤ n + 2 - (n + 2) / 2 := by omega
        have hlt1 : (n + 2) / 2 < n + 2 := by omega
        have hlt2 : n + 2 - (n + 2) / 2 < n + 2 := by omega
        rw [ih _ hlt1 h1, ih _ hlt2 h2]
        have hle : (n + 2) / 2 ≤ n + 2 - (n + 2) / 2 := by omega
        have hmono : Nat.clog 2 ((n + 2) / 2) ≤ Nat.clog 2 (n + 2 - (n + 2) / 2) :=
          Nat.clog_mono_right 2 hle
        rw [max_eq_right hmono]
        symm
        rw [Nat.clog_of_one_lt (by omega) (by omega)]
        have hceil : (n + 2 + 2 - 1) / 2 = n + 2 - (n + 2) / 2 := by omega
        rw [hceil, Nat.add_comm]

end Papers.arxiv_2507_07972
