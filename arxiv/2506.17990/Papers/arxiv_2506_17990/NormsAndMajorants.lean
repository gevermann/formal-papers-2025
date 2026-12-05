module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Deplano, Sergio Grammatico, Mauro
   Franceschelli, "Non-Euclidean Enriched Contraction Theory for Monotone Operators and Monotone
   Dynamical Systems", arXiv:2506.17990 (v1), https://arxiv.org/abs/2506.17990v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FixedPoint.KrasnoselskiiAveraging
public import PaperLib.Analysis.Matrix.PlanarDetPerturbation
public import PaperLib.Analysis.Matrix.WeightedNorm
public import PaperLib.LinearAlgebra.Matrix.Metzler

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Norms, Matrix Majorants, Enriched Weak Contractivity, and Pseudocontractivity

This module formalizes Section 2.A (Notation and preliminaries) and Section 2.B (Relationship with
pseudocontractivity) of Deplano, Grammatico, and Franceschelli, *Non-Euclidean Enriched Contraction
Theory for Monotone Operators and Monotone Dynamical Systems* (`arXiv:2506.17990v1`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), reusing canonical carriers
`Matrix.weightedInfNorm`, `Matrix.weightedNorm`, `IsNonexpansiveOn`,
`IsStrictlyPseudocontractiveOn`, `Matrix.IsEntrywiseNonneg`, and `Matrix.IsMetzler`.

## Main declarations

- **Matrix majorants, zero sets, and weighted norms**:
  `absMajorant`, `metzlerMajorant`, `zerSet`, `mem_zerSet_iff_mem_fixedPoints_sub`,
  `IsPositiveVec`, `weightedInfNorm_sub_rev`, `weightedInfNorm_eta`, `weightedInfNorm_le_iff_mul`,
  `weightedInfNorm_eq_pi_norm_inv_mul`, `weightedNorm_transpose_mul_self_eq_sq`,
  `weightedNorm_transpose_mul_self_sq_eq_dotProduct`.
- **Lipschitz, contractive, weakly contractive, and $(b, c)$-enriched weakly contractive
  operators**:
  `IsOpLipschitz`, `opLipConst`, `isOpLipschitz_opLipConst`, `opLipConst_le_iff_isOpLipschitz`,
  `IsOpContractive`, `isOpContractive_iff_opLipConst_lt_one`, `IsOpWeaklyContractive`,
  `isOpWeaklyContractive_iff_isNonexpansiveOn`, `isOpWeaklyContractive_iff_opLipConst_le_one`,
  `IsEnrichedWeaklyContractive`, `IsEnrichedNonexpansive`, `IsWeightedInfLipschitz`,
  `weightedInfLipConst`, `isWeightedInfLipschitz_weightedInfLipConst`,
  `weightedInfLipConst_le_iff_isWeightedInfLipschitz`, `IsWeightedInfContractive`,
  `isWeightedInfContractive_iff_weightedInfLipConst_lt_one`, `IsWeightedInfWeaklyContractive`,
  `isWeightedInfWeaklyContractive_iff_weightedInfLipConst_le_one`,
  `IsWeightedInfEnrichedWeaklyContractive`, `IsWeightedL2EnrichedWeaklyContractive`.
- **Strict pseudocontractivity in Hilbert spaces**:
  `IsStrictlyPseudocontractive`, `IsWeightedL2StrictlyPseudocontractive`,
  `isStrictlyPseudocontractive_iff_isEnrichedWeaklyContractive_of_eq`,
  `isStrictlyPseudocontractive_iff_isEnrichedWeaklyContractive_div`,
  `isWeightedL2StrictlyPseudocontractive_iff_isWeightedL2EnrichedWeaklyContractive_of_eq`.

## Source correspondence

- Section 2.A:
  - Eq. (3): `absMajorant`, `metzlerMajorant`
  - Fixed points, zeros, weighted norms: `Function.fixedPoints`, `zerSet`, `IsPositiveVec`,
    `Matrix.weightedInfNorm`, `Matrix.weightedNorm`
  - Definition 1 and Eq. (5): `IsOpLipschitz`, `opLipConst`,
    `IsOpContractive`, `IsOpWeaklyContractive`, `IsWeightedInfLipschitz`, `weightedInfLipConst`,
    `IsWeightedInfContractive`, `IsWeightedInfWeaklyContractive`
  - Definition 2 and Eq. (6):
    `IsEnrichedWeaklyContractive`, `IsWeightedInfEnrichedWeaklyContractive`,
    `IsWeightedL2EnrichedWeaklyContractive`
  - Remark 2: `isEnrichedWeaklyContractive_zero_iff_isOpLipschitz`,
    `isEnrichedWeaklyContractive_zero_of_mem_Ioc`, `isEnrichedWeaklyContractive_zero_zero_iff`,
    `IsEnrichedNonexpansive`
- Section 2.B:
  - Definition 3: `IsStrictlyPseudocontractive`,
    `IsWeightedL2StrictlyPseudocontractive`
  - Proposition 1:
    `isStrictlyPseudocontractive_iff_isEnrichedWeaklyContractive_of_eq`,
    `isStrictlyPseudocontractive_iff_isEnrichedWeaklyContractive_div`,
    `isWeightedL2StrictlyPseudocontractive_iff_isWeightedL2EnrichedWeaklyContractive_of_eq`
-/

public section

noncomputable section

open Matrix Set
open scoped Matrix NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2506_17990

/-! ### 1. Matrix Majorants, Zero Sets, and Weighted Norm Helpers -/

/-- The entrywise nonnegative majorant $|M|$ of a real square matrix $M$, defined by
$(|M|)_{ij} = |M_{ij}|$. -/
def absMajorant {n : Type*} (M : Matrix n n ℝ) : Matrix n n ℝ := fun i j ↦ |M i j|

/-- Definitional expansion of `absMajorant`. -/
theorem absMajorant_def {n : Type*} (M : Matrix n n ℝ) :
    absMajorant M = fun i j ↦ |M i j| := by rfl

/-- Entrywise evaluation of `absMajorant`. -/
@[simp, grind =]
theorem absMajorant_apply {n : Type*} (M : Matrix n n ℝ) (i j : n) :
    absMajorant M i j = |M i j| := by rfl

/-- Every entry of `absMajorant M` is nonnegative. -/
theorem absMajorant_apply_nonneg {n : Type*} (M : Matrix n n ℝ) (i j : n) :
    0 ≤ absMajorant M i j := abs_nonneg (M i j)

/-- The majorant `absMajorant M` is entrywise nonnegative. -/
theorem isEntrywiseNonneg_absMajorant {n : Type*} (M : Matrix n n ℝ) :
    (absMajorant M).IsEntrywiseNonneg := fun i j ↦ abs_nonneg (M i j)

/-- Every entry of `M` is bounded above by the corresponding entry of `absMajorant M`. -/
theorem le_absMajorant_apply {n : Type*} (M : Matrix n n ℝ) (i j : n) :
    M i j ≤ absMajorant M i j := le_abs_self (M i j)

/-- The entrywise absolute majorant is invariant under negation. -/
@[simp]
theorem absMajorant_neg {n : Type*} (M : Matrix n n ℝ) :
    absMajorant (-M) = absMajorant M := by
  ext i j; simp

/-- The Metzler majorant $\lceil M \rceil_{\mathrm{M}}$ of a real square matrix $M$, preserving
the diagonal entries $M_{ii}$ and taking absolute values $|M_{ij}|$ off the diagonal. -/
def metzlerMajorant {n : Type*} [DecidableEq n] (M : Matrix n n ℝ) : Matrix n n ℝ :=
  fun i j ↦ if i = j then M i i else |M i j|

/-- Definitional expansion of `metzlerMajorant`. -/
theorem metzlerMajorant_def {n : Type*} [DecidableEq n] (M : Matrix n n ℝ) :
    metzlerMajorant M = fun i j ↦ if i = j then M i i else |M i j| := by rfl

/-- Entrywise evaluation of `metzlerMajorant`. -/
@[simp, grind =]
theorem metzlerMajorant_apply {n : Type*} [DecidableEq n] (M : Matrix n n ℝ) (i j : n) :
    metzlerMajorant M i j = if i = j then M i i else |M i j| := by rfl

/-- The diagonal entries of `metzlerMajorant M` coincide with those of `M`. -/
theorem metzlerMajorant_diag {n : Type*} [DecidableEq n] (M : Matrix n n ℝ) (i : n) :
    metzlerMajorant M i i = M i i := by simp

/-- The off-diagonal entries of `metzlerMajorant M` are `|M i j|`. -/
theorem metzlerMajorant_offDiag {n : Type*} [DecidableEq n] (M : Matrix n n ℝ) {i j : n}
    (hij : i ≠ j) : metzlerMajorant M i j = |M i j| := by simp [hij]

/-- The Metzler majorant of any square matrix is a Metzler matrix. -/
theorem isMetzler_metzlerMajorant {n : Type*} [DecidableEq n] (M : Matrix n n ℝ) :
    (metzlerMajorant M).IsMetzler := fun _ _ hij ↦ by simp [hij]

/-- Every entry of `metzlerMajorant M` is bounded above by the corresponding entry of
`absMajorant M`. -/
theorem metzlerMajorant_le_absMajorant {n : Type*} [DecidableEq n] (M : Matrix n n ℝ)
    (i j : n) : metzlerMajorant M i j ≤ absMajorant M i j := by
  by_cases hij : i = j
  · subst hij; simp [le_abs_self]
  · simp [hij]

/-- For a nonnegative vector `v`, multiplying by `metzlerMajorant M` is bounded entrywise by
multiplying by `absMajorant M`. -/
theorem metzlerMajorant_mulVec_le_absMajorant_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) {v : n → ℝ} (hv : ∀ i, 0 ≤ v i) :
    metzlerMajorant M *ᵥ v ≤ absMajorant M *ᵥ v := fun i ↦
  Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_right (metzlerMajorant_le_absMajorant M i j) (hv j)

/-- Shifting a matrix by a scalar multiple of the identity commutes with `metzlerMajorant`. -/
@[simp]
theorem metzlerMajorant_add_smul_one {n : Type*} [DecidableEq n] (c : ℝ) (M : Matrix n n ℝ) :
    metzlerMajorant (c • (1 : Matrix n n ℝ) + M) =
      c • (1 : Matrix n n ℝ) + metzlerMajorant M := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Matrix.one_apply_ne hij]

/-- Shifting a matrix on the right by a scalar multiple of the identity commutes with
`metzlerMajorant`. -/
@[simp]
theorem metzlerMajorant_add_smul_one_right {n : Type*} [DecidableEq n] (M : Matrix n n ℝ)
    (c : ℝ) :
    metzlerMajorant (M + c • (1 : Matrix n n ℝ)) =
      metzlerMajorant M + c • (1 : Matrix n n ℝ) := by
  rw [add_comm M, metzlerMajorant_add_smul_one, add_comm]

/-- If all diagonal entries of `M` are nonnegative, its entrywise absolute majorant and its
Metzler majorant coincide. -/
theorem absMajorant_eq_metzlerMajorant_of_diag_nonneg {n : Type*} [DecidableEq n]
    {M : Matrix n n ℝ} (hM : ∀ i, 0 ≤ M i i) : absMajorant M = metzlerMajorant M := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [abs_of_nonneg (hM i)]
  · simp [hij]

/-- The set $\mathrm{zer}(\mathsf{T}) = \{x \mid \mathsf{T}(x) = 0\}$ of zeros of an operator
$\mathsf{T}$. -/
def zerSet {X : Type*} [Zero X] (T : X → X) : Set X := {x | T x = 0}

/-- Definitional expansion of `zerSet`. -/
theorem zerSet_def {X : Type*} [Zero X] (T : X → X) : zerSet T = {x | T x = 0} := by rfl

/-- Membership characterization for `zerSet`. -/
@[simp, grind =]
theorem mem_zerSet_iff {X : Type*} [Zero X] {T : X → X} {x : X} : x ∈ zerSet T ↔ T x = 0 :=
  Iff.rfl

/-- A point is a zero of $\mathsf{F}$ iff it is a fixed point of $\mathsf{I} - \mathsf{F}$. -/
theorem mem_zerSet_iff_mem_fixedPoints_sub {X : Type*} [AddGroup X] (F : X → X) (x : X) :
    x ∈ zerSet F ↔ x ∈ Function.fixedPoints (fun y ↦ y - F y) := by
  simp [Function.IsFixedPt, sub_eq_self]

/-- Set equality between the zeros of $\mathsf{F}$ and the fixed points of
$\mathsf{I} - \mathsf{F}$. -/
theorem zerSet_eq_fixedPoints_sub {X : Type*} [AddGroup X] (F : X → X) :
    zerSet F = Function.fixedPoints (fun y ↦ y - F y) :=
  Set.ext (mem_zerSet_iff_mem_fixedPoints_sub F)

/-- A vector $\boldsymbol{\eta} \in \mathbb{R}^n$ belongs to the positive orthant
$\mathbb{R}^n_+$ if all its components are strictly positive. -/
def IsPositiveVec {n : Type*} (η : n → ℝ) : Prop := ∀ i, 0 < η i

/-- Definitional expansion of `IsPositiveVec`. -/
theorem isPositiveVec_def {n : Type*} (η : n → ℝ) : IsPositiveVec η ↔ ∀ i, 0 < η i := Iff.rfl

/-- Simp characterization of `IsPositiveVec`. -/
@[simp, grind =]
theorem isPositiveVec_iff {n : Type*} {η : n → ℝ} : IsPositiveVec η ↔ ∀ i, 0 < η i := Iff.rfl

/-- Every component of a positive vector is strictly positive. -/
theorem IsPositiveVec.pos {n : Type*} {η : n → ℝ} (hη : IsPositiveVec η) (i : n) : 0 < η i := hη i

/-- Every component of a positive vector is nonnegative. -/
theorem IsPositiveVec.nonneg {n : Type*} {η : n → ℝ} (hη : IsPositiveVec η) (i : n) :
    0 ≤ η i := (hη i).le

/-- Every component of a positive vector is nonzero. -/
theorem IsPositiveVec.ne_zero {n : Type*} {η : n → ℝ} (hη : IsPositiveVec η) (i : n) :
    η i ≠ 0 := (hη i).ne'

/-- `Matrix.weightedInfNorm` is symmetric in differences. -/
theorem weightedInfNorm_sub_rev {n : Type*} [Fintype n] (η x y : n → ℝ) :
    Matrix.weightedInfNorm η (x - y) = Matrix.weightedInfNorm η (y - x) := by
  rw [← neg_sub, Matrix.weightedInfNorm_neg]

/-- On a nonempty index type, a positive weight vector $\boldsymbol{\eta} \in \mathbb{R}^n_+$ has
unit weighted $\ell_\infty$ norm $\|\boldsymbol{\eta}\|_{\infty, [\boldsymbol{\eta}]^{-1}} = 1$. -/
theorem weightedInfNorm_eta {n : Type*} [Fintype n] [Nonempty n] {η : n → ℝ}
    (hη : IsPositiveVec η) : Matrix.weightedInfNorm η η = 1 := by
  apply le_antisymm
  · rw [Matrix.weightedInfNorm_le_iff zero_le_one]
    intro i; rw [div_self (hη i).ne', abs_one]
  · obtain ⟨i₀⟩ := ‹Nonempty n›
    have h := Matrix.abs_div_le_weightedInfNorm η η i₀
    rwa [div_self (hη i₀).ne', abs_one] at h

/-- For $r \ge 0$ and $\boldsymbol{\eta} \in \mathbb{R}^n_+$, `Matrix.weightedInfNorm η x ≤ r`
if and only if `|x i| ≤ r * η i` for all $i$. -/
theorem weightedInfNorm_le_iff_mul {n : Type*} [Fintype n] {η : n → ℝ} (hη : IsPositiveVec η)
    {x : n → ℝ} {r : ℝ} (hr : 0 ≤ r) :
    Matrix.weightedInfNorm η x ≤ r ↔ ∀ i, |x i| ≤ r * η i := by
  rw [Matrix.weightedInfNorm_le_iff hr]
  refine forall_congr' fun i ↦ ?_
  rw [abs_div, abs_of_pos (hη i), div_le_iff₀ (hη i)]

/-- Identification of `Matrix.weightedInfNorm η x` with `‖fun i ↦ (η i)⁻¹ * x i‖`. -/
theorem weightedInfNorm_eq_pi_norm_inv_mul {n : Type*} [Fintype n] (η x : n → ℝ) :
    Matrix.weightedInfNorm η x = ‖fun i ↦ (η i)⁻¹ * x i‖ := by
  rw [Matrix.weightedInfNorm_def, Pi.norm_def]
  congr 1
  refine Finset.sup_congr rfl fun i _ ↦ ?_
  rw [div_eq_inv_mul]

/-- For symmetric matrices $P$, `Matrix.weightedNorm (Pᵀ * P)` equals
`Matrix.weightedNorm (P ^ 2)`. -/
theorem weightedNorm_transpose_mul_self_eq_sq {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℝ} (hP : P.IsSymm) (x : EuclideanSpace ℝ n) :
    Matrix.weightedNorm (Pᵀ * P) x = Matrix.weightedNorm (P ^ 2) x := by
  rw [hP.eq, sq]

/-- When $P$ is symmetric, `Matrix.weightedNorm (Pᵀ * P) x ^ 2 = xᵀ P² x`. -/
theorem weightedNorm_transpose_mul_self_sq_eq_dotProduct {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℝ} (hP : P.IsSymm) (x : EuclideanSpace ℝ n) :
    Matrix.weightedNorm (Pᵀ * P) x ^ 2 = x.ofLp ⬝ᵥ (P ^ 2) *ᵥ x.ofLp := by
  rw [Matrix.weightedNorm_eq_norm_toEuclideanLin rfl x, ← real_inner_self_eq_norm_sq,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  change (P *ᵥ x.ofLp) ⬝ᵥ (P *ᵥ x.ofLp) = x.ofLp ⬝ᵥ (P ^ 2) *ᵥ x.ofLp
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hP.eq, Matrix.mulVec_mulVec, ← sq,
    dotProduct_comm]

/-! ### 2. Lipschitz, Contractive, Weakly Contractive, and Enriched Weakly Contractive Operators -/

/-- An operator $\mathsf{T} : E \to E$ on a real normed space is $\ell$-Lipschitz if $\ell \ge 0$
and $\|\mathsf{T}(x) - \mathsf{T}(y)\| \le \ell \|x - y\|$ for all $x, y \in E$. -/
def IsOpLipschitz {E : Type*} [NormedAddCommGroup E] (ℓ : ℝ) (T : E → E) : Prop :=
  0 ≤ ℓ ∧ ∀ x y : E, ‖T x - T y‖ ≤ ℓ * ‖x - y‖

/-- Definitional expansion of `IsOpLipschitz`. -/
theorem isOpLipschitz_def {E : Type*} [NormedAddCommGroup E] (ℓ : ℝ) (T : E → E) :
    IsOpLipschitz ℓ T ↔ 0 ≤ ℓ ∧ ∀ x y : E, ‖T x - T y‖ ≤ ℓ * ‖x - y‖ := Iff.rfl

/-- The minimal Lipschitz constant $\mathsf{Lip}(\mathsf{T}) = \sup_{x \ne y} \|\mathsf{T}(x) -
\mathsf{T}(y)\| / \|x - y\|$. -/
def opLipConst {E : Type*} [NormedAddCommGroup E] (T : E → E) : ℝ :=
  sSup {r : ℝ | ∃ x y : E, x ≠ y ∧ r = ‖T x - T y‖ / ‖x - y‖}

/-- Definitional expansion of `opLipConst`. -/
theorem opLipConst_def {E : Type*} [NormedAddCommGroup E] (T : E → E) :
    opLipConst T = sSup {r : ℝ | ∃ x y : E, x ≠ y ∧ r = ‖T x - T y‖ / ‖x - y‖} := by rfl

/-- `opLipConst T` is always nonnegative. -/
theorem opLipConst_nonneg {E : Type*} [NormedAddCommGroup E] (T : E → E) :
    0 ≤ opLipConst T := by
  rw [opLipConst_def]
  refine Real.sSup_nonneg ?_
  rintro r ⟨x, y, _, rfl⟩
  exact div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- For a Lipschitz operator $\mathsf{T}$, `opLipConst T ≤ ℓ` holds if and only if
`IsOpLipschitz ℓ T`. -/
theorem opLipConst_le_iff_isOpLipschitz {E : Type*} [NormedAddCommGroup E] {T : E → E}
    (hLip : ∃ K, IsOpLipschitz K T) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    opLipConst T ≤ ℓ ↔ IsOpLipschitz ℓ T := by
  obtain ⟨K, hK⟩ := hLip
  let S : Set ℝ := {r : ℝ | ∃ x y : E, x ≠ y ∧ r = ‖T x - T y‖ / ‖x - y‖}
  have hS_bdd : BddAbove S := by
    refine ⟨K, ?_⟩
    rintro r ⟨x, y, hxy, rfl⟩
    have hnorm : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hxy
    exact (div_le_iff₀ hnorm).mpr (hK.2 x y)
  constructor
  · intro hle
    refine ⟨hℓ, fun x y ↦ ?_⟩
    by_cases hxy : x = y
    · subst hxy; simp
    · have hnorm : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hxy
      have hmem : ‖T x - T y‖ / ‖x - y‖ ∈ S := ⟨x, y, hxy, rfl⟩
      exact (div_le_iff₀ hnorm).mp ((le_csSup hS_bdd hmem).trans hle)
  · intro hT
    rw [opLipConst_def]
    refine Real.sSup_le ?_ hℓ
    rintro r ⟨x, y, hxy, rfl⟩
    exact (div_le_iff₀ (norm_sub_pos_iff.mpr hxy)).mpr (hT.2 x y)

/-- A Lipschitz operator satisfies `IsOpLipschitz (opLipConst T) T`. -/
theorem isOpLipschitz_opLipConst {E : Type*} [NormedAddCommGroup E] {T : E → E}
    (hLip : ∃ K, IsOpLipschitz K T) : IsOpLipschitz (opLipConst T) T :=
  (opLipConst_le_iff_isOpLipschitz hLip (opLipConst_nonneg T)).mp le_rfl

/-- An operator $\mathsf{T} : E \to E$ is contractive if it is $\ell$-Lipschitz for some
$\ell \in [0, 1)$. (Including $\ell = 0$ covers constant maps; see module notes on the paper's
$\mathsf{Lip}(\mathsf{T}) \in (0, 1)$ convention.) -/
def IsOpContractive {E : Type*} [NormedAddCommGroup E] (T : E → E) : Prop :=
  ∃ ℓ ∈ Set.Ico (0 : ℝ) 1, IsOpLipschitz ℓ T

/-- Definitional expansion of `IsOpContractive`. -/
theorem isOpContractive_def {E : Type*} [NormedAddCommGroup E] (T : E → E) :
    IsOpContractive T ↔ ∃ ℓ ∈ Set.Ico (0 : ℝ) 1, IsOpLipschitz ℓ T := Iff.rfl

/-- A Lipschitz operator is contractive if and only if `opLipConst T < 1`. -/
theorem isOpContractive_iff_opLipConst_lt_one {E : Type*} [NormedAddCommGroup E] {T : E → E}
    (hLip : ∃ K, IsOpLipschitz K T) : IsOpContractive T ↔ opLipConst T < 1 := by
  constructor
  · rintro ⟨ℓ, ⟨hℓ0, hℓ1⟩, hT⟩
    exact ((opLipConst_le_iff_isOpLipschitz hLip hℓ0).mpr hT).trans_lt hℓ1
  · intro hlt
    exact ⟨opLipConst T, ⟨opLipConst_nonneg T, hlt⟩, isOpLipschitz_opLipConst hLip⟩

/-- An operator $\mathsf{T} : E \to E$ is weakly contractive (nonexpansive) if it is
$1$-Lipschitz (`IsOpLipschitz 1 T`, including contractions and constant maps where
$\mathsf{Lip}(\mathsf{T}) < 1$). -/
def IsOpWeaklyContractive {E : Type*} [NormedAddCommGroup E] (T : E → E) : Prop :=
  IsOpLipschitz 1 T

/-- Definitional expansion of `IsOpWeaklyContractive`. -/
theorem isOpWeaklyContractive_def {E : Type*} [NormedAddCommGroup E] (T : E → E) :
    IsOpWeaklyContractive T ↔ IsOpLipschitz 1 T := Iff.rfl

/-- Equivalence between `IsOpWeaklyContractive T` and the canonical
`IsNonexpansiveOn Set.univ T`. -/
theorem isOpWeaklyContractive_iff_isNonexpansiveOn {E : Type*} [NormedAddCommGroup E]
    (T : E → E) : IsOpWeaklyContractive T ↔ IsNonexpansiveOn Set.univ T := by
  simp only [isOpWeaklyContractive_def, isOpLipschitz_def, zero_le_one, one_mul, true_and,
    isNonexpansiveOn_iff, Set.mem_univ, forall_true_left]

/-- A Lipschitz operator is weakly contractive if and only if `opLipConst T ≤ 1`. -/
theorem isOpWeaklyContractive_iff_opLipConst_le_one {E : Type*} [NormedAddCommGroup E]
    {T : E → E} (hLip : ∃ K, IsOpLipschitz K T) : IsOpWeaklyContractive T ↔ opLipConst T ≤ 1 :=
  (opLipConst_le_iff_isOpLipschitz hLip zero_le_one).symm

/-- An operator $\mathsf{T} : E \to E$ is $(b, c)$-enriched weakly contractive if $b \ge 0$,
$c \in [0, b + 1]$, and $\|b(x - y) + \mathsf{T}(x) - \mathsf{T}(y)\| \le (b - c + 1)\|x - y\|$
for all $x, y \in E$. -/
def IsEnrichedWeaklyContractive {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (b c : ℝ) (T : E → E) : Prop :=
  0 ≤ b ∧ c ∈ Set.Icc 0 (b + 1) ∧
    ∀ x y : E, ‖b • (x - y) + (T x - T y)‖ ≤ (b - c + 1) * ‖x - y‖

/-- Definitional expansion of `IsEnrichedWeaklyContractive`. -/
theorem isEnrichedWeaklyContractive_def {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (b c : ℝ) (T : E → E) : IsEnrichedWeaklyContractive b c T ↔
      0 ≤ b ∧ c ∈ Set.Icc 0 (b + 1) ∧
        ∀ x y : E, ‖b • (x - y) + (T x - T y)‖ ≤ (b - c + 1) * ‖x - y‖ := Iff.rfl

/-- An operator $\mathsf{T} : E \to E$ is $b$-enriched nonexpansive if it is $(b, 0)$-enriched
weakly contractive. -/
def IsEnrichedNonexpansive {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (b : ℝ) (T : E → E) : Prop := IsEnrichedWeaklyContractive b 0 T

/-- Definitional expansion of `IsEnrichedNonexpansive`. -/
theorem isEnrichedNonexpansive_def {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (b : ℝ) (T : E → E) :
    IsEnrichedNonexpansive b T ↔ IsEnrichedWeaklyContractive b 0 T := Iff.rfl

/-- For $c \in [0, 1]$, $(0, c)$-enriched weak contractivity is equivalent to $(1 - c)$-Lipschitz
continuity. -/
theorem isEnrichedWeaklyContractive_zero_iff_isOpLipschitz {E : Type*}
    [NormedAddCommGroup E] [Module ℝ E] {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) (T : E → E) :
    IsEnrichedWeaklyContractive 0 c T ↔ IsOpLipschitz (1 - c) T := by
  have h1c : 0 ≤ 1 - c := sub_nonneg.mpr hc.2
  have h_eq : (-c + 1 : ℝ) = 1 - c := by ring
  simp [isEnrichedWeaklyContractive_def, isOpLipschitz_def, hc.1, hc.2, h1c, h_eq]

/-- If $\mathsf{T}$ is $(0, c)$-enriched weakly contractive with $c \in (0, 1]$, then
$\mathsf{T}$ is contractive. -/
theorem isEnrichedWeaklyContractive_zero_of_mem_Ioc {E : Type*}
    [NormedAddCommGroup E] [Module ℝ E] {c : ℝ} (hc : c ∈ Set.Ioc (0 : ℝ) 1) {T : E → E}
    (hT : IsEnrichedWeaklyContractive 0 c T) : IsOpContractive T :=
  ⟨1 - c, ⟨sub_nonneg.mpr hc.2, sub_lt_self 1 hc.1⟩,
    (isEnrichedWeaklyContractive_zero_iff_isOpLipschitz ⟨hc.1.le, hc.2⟩ T).mp hT⟩

/-- $(0, 0)$-enriched weak contractivity is equivalent to weak contractivity. -/
@[simp]
theorem isEnrichedWeaklyContractive_zero_zero_iff {E : Type*}
    [NormedAddCommGroup E] [Module ℝ E] (T : E → E) :
    IsEnrichedWeaklyContractive 0 0 T ↔ IsOpWeaklyContractive T := by
  simpa [isOpWeaklyContractive_def] using
    isEnrichedWeaklyContractive_zero_iff_isOpLipschitz ⟨le_refl 0, zero_le_one⟩ T

/-- An operator $\mathsf{T} : \mathbb{R}^n \to \mathbb{R}^n$ is $\ell$-Lipschitz with respect to
`Matrix.weightedInfNorm η`. -/
def IsWeightedInfLipschitz {n : Type*} [Fintype n] (η : n → ℝ) (ℓ : ℝ)
    (T : (n → ℝ) → (n → ℝ)) : Prop :=
  0 ≤ ℓ ∧ ∀ x y : n → ℝ, Matrix.weightedInfNorm η (T x - T y) ≤ ℓ * Matrix.weightedInfNorm η (x - y)

/-- Definitional expansion of `IsWeightedInfLipschitz`. -/
theorem isWeightedInfLipschitz_def {n : Type*} [Fintype n] (η : n → ℝ) (ℓ : ℝ)
    (T : (n → ℝ) → (n → ℝ)) : IsWeightedInfLipschitz η ℓ T ↔
      0 ≤ ℓ ∧ ∀ x y : n → ℝ,
        Matrix.weightedInfNorm η (T x - T y) ≤ ℓ * Matrix.weightedInfNorm η (x - y) := Iff.rfl

/-- The minimal Lipschitz constant of $\mathsf{T}$ with respect to `Matrix.weightedInfNorm η`. -/
def weightedInfLipConst {n : Type*} [Fintype n] (η : n → ℝ) (T : (n → ℝ) → (n → ℝ)) : ℝ :=
  sSup {r : ℝ | ∃ x y : n → ℝ, x ≠ y ∧
    r = Matrix.weightedInfNorm η (T x - T y) / Matrix.weightedInfNorm η (x - y)}

/-- Definitional expansion of `weightedInfLipConst`. -/
theorem weightedInfLipConst_def {n : Type*} [Fintype n] (η : n → ℝ) (T : (n → ℝ) → (n → ℝ)) :
    weightedInfLipConst η T = sSup {r : ℝ | ∃ x y : n → ℝ, x ≠ y ∧
      r = Matrix.weightedInfNorm η (T x - T y) / Matrix.weightedInfNorm η (x - y)} := by rfl

/-- `weightedInfLipConst η T` is always nonnegative. -/
theorem weightedInfLipConst_nonneg {n : Type*} [Fintype n] (η : n → ℝ)
    (T : (n → ℝ) → (n → ℝ)) : 0 ≤ weightedInfLipConst η T := by
  rw [weightedInfLipConst_def]
  refine Real.sSup_nonneg ?_
  rintro r ⟨x, y, _, rfl⟩
  exact div_nonneg (Matrix.weightedInfNorm_nonneg _ _) (Matrix.weightedInfNorm_nonneg _ _)

/-- For a weighted-$\ell_\infty$ Lipschitz operator $\mathsf{T}$ with positive weights
$\boldsymbol{\eta} \in \mathbb{R}^n_+$, `weightedInfLipConst η T ≤ ℓ` iff
`IsWeightedInfLipschitz η ℓ T`. -/
theorem weightedInfLipConst_le_iff_isWeightedInfLipschitz {n : Type*} [Fintype n] {η : n → ℝ}
    (hη : IsPositiveVec η) {T : (n → ℝ) → (n → ℝ)} (hLip : ∃ K, IsWeightedInfLipschitz η K T)
    {ℓ : ℝ} (hℓ : 0 ≤ ℓ) : weightedInfLipConst η T ≤ ℓ ↔ IsWeightedInfLipschitz η ℓ T := by
  obtain ⟨K, hK⟩ := hLip
  let S : Set ℝ := {r : ℝ | ∃ x y : n → ℝ, x ≠ y ∧
    r = Matrix.weightedInfNorm η (T x - T y) / Matrix.weightedInfNorm η (x - y)}
  have hnorm_pos : ∀ {x y : n → ℝ}, x ≠ y → 0 < Matrix.weightedInfNorm η (x - y) := by
    intro x y hxy
    refine lt_of_le_of_ne (Matrix.weightedInfNorm_nonneg _ _) (Ne.symm ?_)
    intro h0
    exact hxy (sub_eq_zero.mp ((Matrix.weightedInfNorm_eq_zero_iff hη.ne_zero).mp h0))
  have hS_bdd : BddAbove S := by
    refine ⟨K, ?_⟩
    rintro r ⟨x, y, hxy, rfl⟩
    exact (div_le_iff₀ (hnorm_pos hxy)).mpr (hK.2 x y)
  constructor
  · intro hle
    refine ⟨hℓ, fun x y ↦ ?_⟩
    by_cases hxy : x = y
    · subst hxy; simp
    · have hmem : Matrix.weightedInfNorm η (T x - T y) / Matrix.weightedInfNorm η (x - y) ∈ S :=
        ⟨x, y, hxy, rfl⟩
      exact (div_le_iff₀ (hnorm_pos hxy)).mp ((le_csSup hS_bdd hmem).trans hle)
  · intro hT
    rw [weightedInfLipConst_def]
    refine Real.sSup_le ?_ hℓ
    rintro r ⟨x, y, hxy, rfl⟩
    exact (div_le_iff₀ (hnorm_pos hxy)).mpr (hT.2 x y)

/-- A weighted-$\ell_\infty$ Lipschitz operator satisfies
`IsWeightedInfLipschitz η (weightedInfLipConst η T) T`. -/
theorem isWeightedInfLipschitz_weightedInfLipConst {n : Type*} [Fintype n] {η : n → ℝ}
    (hη : IsPositiveVec η) {T : (n → ℝ) → (n → ℝ)} (hLip : ∃ K, IsWeightedInfLipschitz η K T) :
    IsWeightedInfLipschitz η (weightedInfLipConst η T) T :=
  (weightedInfLipConst_le_iff_isWeightedInfLipschitz hη hLip
    (weightedInfLipConst_nonneg η T)).mp le_rfl

/-- Contractivity of $\mathsf{T} : \mathbb{R}^n \to \mathbb{R}^n$ with respect to
`Matrix.weightedInfNorm η`. -/
def IsWeightedInfContractive {n : Type*} [Fintype n] (η : n → ℝ) (T : (n → ℝ) → (n → ℝ)) :
    Prop := ∃ ℓ ∈ Set.Ico (0 : ℝ) 1, IsWeightedInfLipschitz η ℓ T

/-- Definitional expansion of `IsWeightedInfContractive`. -/
theorem isWeightedInfContractive_def {n : Type*} [Fintype n] (η : n → ℝ)
    (T : (n → ℝ) → (n → ℝ)) :
    IsWeightedInfContractive η T ↔ ∃ ℓ ∈ Set.Ico (0 : ℝ) 1, IsWeightedInfLipschitz η ℓ T :=
  Iff.rfl

/-- A weighted-$\ell_\infty$ Lipschitz operator is contractive iff
`weightedInfLipConst η T < 1`. -/
theorem isWeightedInfContractive_iff_weightedInfLipConst_lt_one {n : Type*} [Fintype n]
    {η : n → ℝ} (hη : IsPositiveVec η) {T : (n → ℝ) → (n → ℝ)}
    (hLip : ∃ K, IsWeightedInfLipschitz η K T) :
    IsWeightedInfContractive η T ↔ weightedInfLipConst η T < 1 := by
  constructor
  · rintro ⟨ℓ, ⟨hℓ0, hℓ1⟩, hT⟩
    exact ((weightedInfLipConst_le_iff_isWeightedInfLipschitz hη hLip hℓ0).mpr hT).trans_lt hℓ1
  · intro hlt
    exact ⟨weightedInfLipConst η T, ⟨weightedInfLipConst_nonneg η T, hlt⟩,
      isWeightedInfLipschitz_weightedInfLipConst hη hLip⟩

/-- Weak contractivity ($1$-Lipschitz continuity) of $\mathsf{T} : \mathbb{R}^n \to \mathbb{R}^n$
with respect to `Matrix.weightedInfNorm η`. -/
def IsWeightedInfWeaklyContractive {n : Type*} [Fintype n] (η : n → ℝ)
    (T : (n → ℝ) → (n → ℝ)) : Prop := IsWeightedInfLipschitz η 1 T

/-- Definitional expansion of `IsWeightedInfWeaklyContractive`. -/
theorem isWeightedInfWeaklyContractive_def {n : Type*} [Fintype n] (η : n → ℝ)
    (T : (n → ℝ) → (n → ℝ)) :
    IsWeightedInfWeaklyContractive η T ↔ IsWeightedInfLipschitz η 1 T := Iff.rfl

/-- A weighted-$\ell_\infty$ Lipschitz operator is weakly contractive iff
`weightedInfLipConst η T ≤ 1`. -/
theorem isWeightedInfWeaklyContractive_iff_weightedInfLipConst_le_one {n : Type*} [Fintype n]
    {η : n → ℝ} (hη : IsPositiveVec η) {T : (n → ℝ) → (n → ℝ)}
    (hLip : ∃ K, IsWeightedInfLipschitz η K T) :
    IsWeightedInfWeaklyContractive η T ↔ weightedInfLipConst η T ≤ 1 :=
  (weightedInfLipConst_le_iff_isWeightedInfLipschitz hη hLip zero_le_one).symm

/-- $(b, c)$-enriched weak contractivity of $\mathsf{T} : \mathbb{R}^n \to \mathbb{R}^n$ with
respect to `Matrix.weightedInfNorm η`. -/
def IsWeightedInfEnrichedWeaklyContractive {n : Type*} [Fintype n] (η : n → ℝ) (b c : ℝ)
    (T : (n → ℝ) → (n → ℝ)) : Prop :=
  0 ≤ b ∧ c ∈ Set.Icc 0 (b + 1) ∧
    ∀ x y : n → ℝ,
      Matrix.weightedInfNorm η (b • (x - y) + (T x - T y)) ≤
        (b - c + 1) * Matrix.weightedInfNorm η (x - y)

/-- Definitional expansion of `IsWeightedInfEnrichedWeaklyContractive`. -/
theorem isWeightedInfEnrichedWeaklyContractive_def {n : Type*} [Fintype n] (η : n → ℝ)
    (b c : ℝ) (T : (n → ℝ) → (n → ℝ)) :
    IsWeightedInfEnrichedWeaklyContractive η b c T ↔ 0 ≤ b ∧ c ∈ Set.Icc 0 (b + 1) ∧
      ∀ x y : n → ℝ, Matrix.weightedInfNorm η (b • (x - y) + (T x - T y)) ≤
        (b - c + 1) * Matrix.weightedInfNorm η (x - y) := Iff.rfl

/-- For $b \ge 0$ and $c \in [0, b + 1]$, $(b, c)$-enriched weak contractivity with respect to
`Matrix.weightedInfNorm η` is equivalent to $(b - c + 1)$-Lipschitz continuity of
$b\mathsf{I} + \mathsf{T}$. -/
theorem isWeightedInfEnrichedWeaklyContractive_iff_isWeightedInfLipschitz {n : Type*} [Fintype n]
    (η : n → ℝ) {b c : ℝ} (hb : 0 ≤ b) (hc : c ∈ Set.Icc 0 (b + 1)) (T : (n → ℝ) → (n → ℝ)) :
    IsWeightedInfEnrichedWeaklyContractive η b c T ↔
      IsWeightedInfLipschitz η (b - c + 1) (fun x ↦ b • x + T x) := by
  have hbc : 0 ≤ b - c + 1 := by linarith [hc.2]
  simp only [isWeightedInfEnrichedWeaklyContractive_def, isWeightedInfLipschitz_def,
    hb, hc, hbc, true_and]
  refine forall₂_congr fun x y ↦ ?_
  have hsub : (b • x + T x) - (b • y + T y) = b • (x - y) + (T x - T y) := by rw [smul_sub]; abel
  rw [hsub]

/-- $(0, 0)$-enriched weak contractivity with respect to `Matrix.weightedInfNorm η` is equivalent to
weak contractivity. -/
@[simp]
theorem isWeightedInfEnrichedWeaklyContractive_zero_zero_iff {n : Type*} [Fintype n]
    (η : n → ℝ) (T : (n → ℝ) → (n → ℝ)) :
    IsWeightedInfEnrichedWeaklyContractive η 0 0 T ↔ IsWeightedInfWeaklyContractive η T := by
  rw [isWeightedInfEnrichedWeaklyContractive_iff_isWeightedInfLipschitz η (le_refl 0)
    ⟨le_refl 0, by norm_num⟩]
  simp [isWeightedInfWeaklyContractive_def]

/-- For $c \in (0, 1]$, $(0, c)$-enriched weak contractivity with respect to
`Matrix.weightedInfNorm η` implies contractivity. -/
theorem isWeightedInfEnrichedWeaklyContractive_zero_of_mem_Ioc {n : Type*} [Fintype n]
    (η : n → ℝ) {c : ℝ} (hc : c ∈ Set.Ioc (0 : ℝ) 1) {T : (n → ℝ) → (n → ℝ)}
    (hT : IsWeightedInfEnrichedWeaklyContractive η 0 c T) : IsWeightedInfContractive η T := by
  refine ⟨1 - c, ⟨sub_nonneg.mpr hc.2, sub_lt_self 1 hc.1⟩, ?_⟩
  have h := (isWeightedInfEnrichedWeaklyContractive_iff_isWeightedInfLipschitz η (le_refl 0)
    ⟨hc.1.le, by linarith [hc.2]⟩ T).mp hT
  have h_eq : (-c + 1 : ℝ) = 1 - c := by ring
  simpa [h_eq] using h

/-- $(b, c)$-enriched weak contractivity on $\mathbb{R}^n$ with respect to the weighted $\ell_2$
norm $\|\boldsymbol{x}\|_{2, P} = \|P\boldsymbol{x}\|_2 = \mathrm{Matrix.weightedNorm}\ (P^\top P)\
\boldsymbol{x}$. -/
def IsWeightedL2EnrichedWeaklyContractive {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix n n ℝ) (b c : ℝ) (T : EuclideanSpace ℝ n → EuclideanSpace ℝ n) : Prop :=
  0 ≤ b ∧ c ∈ Set.Icc 0 (b + 1) ∧
    ∀ x y : EuclideanSpace ℝ n,
      Matrix.weightedNorm (Pᵀ * P) (b • (x - y) + (T x - T y)) ≤
        (b - c + 1) * Matrix.weightedNorm (Pᵀ * P) (x - y)

/-- Definitional expansion of `IsWeightedL2EnrichedWeaklyContractive`. -/
theorem isWeightedL2EnrichedWeaklyContractive_def {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix n n ℝ) (b c : ℝ) (T : EuclideanSpace ℝ n → EuclideanSpace ℝ n) :
    IsWeightedL2EnrichedWeaklyContractive P b c T ↔ 0 ≤ b ∧ c ∈ Set.Icc 0 (b + 1) ∧
      ∀ x y : EuclideanSpace ℝ n,
        Matrix.weightedNorm (Pᵀ * P) (b • (x - y) + (T x - T y)) ≤
          (b - c + 1) * Matrix.weightedNorm (Pᵀ * P) (x - y) := Iff.rfl

/-! ### 3. Relationship with Strict Pseudocontractivity (Section 2.B) -/

/-- An operator $\mathsf{T} : E \to E$ is $\kappa$-strictly pseudocontractive if $\kappa \in [0,
1)$ and $\|\mathsf{T}(x) - \mathsf{T}(y)\|^2 \le \|x - y\|^2 + \kappa \|(x - y) - (\mathsf{T}(x)
- \mathsf{T}(y))\|^2$ for all $x, y \in E$, backed by `IsStrictlyPseudocontractiveOn Set.univ`.
(Including $\kappa = 0$ corresponds to $b = 0$ in Proposition 1.) -/
def IsStrictlyPseudocontractive {E : Type*} [NormedAddCommGroup E] (κ : ℝ) (T : E → E) : Prop :=
  0 ≤ κ ∧ IsStrictlyPseudocontractiveOn Set.univ κ T

/-- Definitional expansion of `IsStrictlyPseudocontractive`. -/
theorem isStrictlyPseudocontractive_def {E : Type*} [NormedAddCommGroup E] (κ : ℝ) (T : E → E) :
    IsStrictlyPseudocontractive κ T ↔ 0 ≤ κ ∧ IsStrictlyPseudocontractiveOn Set.univ κ T :=
  Iff.rfl

/-- Elementwise characterization of `IsStrictlyPseudocontractive`. -/
theorem isStrictlyPseudocontractive_iff {E : Type*} [NormedAddCommGroup E] (κ : ℝ) (T : E → E) :
    IsStrictlyPseudocontractive κ T ↔ κ ∈ Set.Ico 0 1 ∧
      ∀ x y : E, ‖T x - T y‖ ^ 2 ≤ ‖x - y‖ ^ 2 + κ * ‖(x - y) - (T x - T y)‖ ^ 2 := by
  simp only [isStrictlyPseudocontractive_def, isStrictlyPseudocontractiveOn_iff, Set.mem_Ico,
    Set.mem_univ, forall_true_left, and_assoc]

/-- Core Hilbert-space polarization identity relating $\|b u + v\|^2 - (b + 1)^2 \|u\|^2$ to
$(b + 1)(\|v\|^2 - \|u\|^2) - b \|u - v\|^2$. -/
private theorem norm_smul_add_sq_sub_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : ℝ) (u v : E) : ‖b • u + v‖ ^ 2 - (b + 1) ^ 2 * ‖u‖ ^ 2 =
      (b + 1) * (‖v‖ ^ 2 - ‖u‖ ^ 2) - b * ‖u - v‖ ^ 2 := by
  have h1 : ‖b • u + v‖ ^ 2 = b ^ 2 * ‖u‖ ^ 2 + 2 * b * ⟪u, v⟫ + ‖v‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left]
    ring
  have h2 : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, v⟫ + ‖v‖ ^ 2 := norm_sub_sq_real u v
  rw [h1, h2]; ring

/-- Vector-level equivalence between the strict pseudocontractivity inequality and the $(b,
0)$-enriched weak contractivity inequality for $b \ge 0$ and $\kappa = b / (b + 1)$. -/
private theorem norm_sq_le_add_mul_sub_sq_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {b κ : ℝ} (hb : 0 ≤ b) (hκ : κ = b / (b + 1)) (u v : E) :
    ‖v‖ ^ 2 ≤ ‖u‖ ^ 2 + κ * ‖u - v‖ ^ 2 ↔ ‖b • u + v‖ ≤ (b + 1) * ‖u‖ := by
  have hb1 : 0 < b + 1 := by linarith
  have hpos : 0 ≤ (b + 1) * ‖u‖ := mul_nonneg hb1.le (norm_nonneg u)
  have hrhs : (‖b • u + v‖ ≤ (b + 1) * ‖u‖) ↔
      (b + 1) * (‖v‖ ^ 2 - ‖u‖ ^ 2) ≤ b * ‖u - v‖ ^ 2 := by
    rw [← sq_le_sq₀ (norm_nonneg (b • u + v)) hpos, mul_pow, ← sub_nonpos,
      norm_smul_add_sq_sub_eq b u v, sub_nonpos]
  rw [hrhs, hκ]
  have hdiv : (b + 1) * (b / (b + 1) * ‖u - v‖ ^ 2) = b * ‖u - v‖ ^ 2 := by
    rw [← mul_assoc, mul_div_cancel₀ b hb1.ne']
  constructor
  · intro h
    have hmul := mul_le_mul_of_nonneg_left h hb1.le; linarith
  · intro h
    refine le_of_mul_le_mul_left ?_ hb1; linarith

/-- **Proposition 1**: in any real inner product space, for $b \ge 0$
and $\kappa = b / (b + 1)$, an operator $\mathsf{T}$ is $\kappa$-strictly pseudocontractive if and
only if it is $(b, 0)$-enriched weakly contractive. -/
theorem isStrictlyPseudocontractive_iff_isEnrichedWeaklyContractive_of_eq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {b κ : ℝ} (hb : 0 ≤ b)
    (hκ : κ = b / (b + 1)) (T : E → E) :
    IsStrictlyPseudocontractive κ T ↔ IsEnrichedWeaklyContractive b 0 T := by
  have hb1 : 0 < b + 1 := by linarith
  have hκ_mem : κ ∈ Set.Ico 0 1 := by
    subst hκ; exact ⟨div_nonneg hb hb1.le, (div_lt_one hb1).mpr (by linarith)⟩
  have hc_mem : (0 : ℝ) ∈ Set.Icc 0 (b + 1) := ⟨le_refl 0, hb1.le⟩
  rw [isStrictlyPseudocontractive_iff, isEnrichedWeaklyContractive_def]
  simp only [hκ_mem, hb, hc_mem, sub_zero, true_and]
  exact forall₂_congr fun x y ↦ norm_sq_le_add_mul_sub_sq_iff hb hκ (x - y) (T x - T y)

/-- **Proposition 1** (`\label{prop:eqKPSENE}`, inverse parametrization): for $\kappa \in [0, 1)$
and $b = \kappa / (1 - \kappa)$, an operator $\mathsf{T}$ on a real inner product space is
$\kappa$-strictly pseudocontractive iff it is $(b, 0)$-enriched weakly contractive. -/
theorem isStrictlyPseudocontractive_iff_isEnrichedWeaklyContractive_div {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {κ b : ℝ} (hκ : κ ∈ Set.Ico 0 1)
    (hb : b = κ / (1 - κ)) (T : E → E) :
    IsStrictlyPseudocontractive κ T ↔ IsEnrichedWeaklyContractive b 0 T := by
  have h1κ : 0 < 1 - κ := sub_pos.mpr hκ.2
  have hb_nonneg : 0 ≤ b := hb ▸ div_nonneg hκ.1 h1κ.le
  have hκ_eq : κ = b / (b + 1) := by
    rw [hb, div_add_one h1κ.ne', add_sub_cancel, div_div_div_cancel_right₀ h1κ.ne', div_one]
  exact isStrictlyPseudocontractive_iff_isEnrichedWeaklyContractive_of_eq hb_nonneg hκ_eq T

/-- Weighted $\ell_2$ strict pseudocontractivity with respect to
$\|\boldsymbol{x}\|_{2, P} = \mathrm{Matrix.weightedNorm}\ (P^\top P)\ \boldsymbol{x}$. -/
def IsWeightedL2StrictlyPseudocontractive {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix n n ℝ) (κ : ℝ) (T : EuclideanSpace ℝ n → EuclideanSpace ℝ n) : Prop :=
  κ ∈ Set.Ico 0 1 ∧
    ∀ x y : EuclideanSpace ℝ n,
      Matrix.weightedNorm (Pᵀ * P) (T x - T y) ^ 2 ≤
        Matrix.weightedNorm (Pᵀ * P) (x - y) ^ 2 +
          κ * Matrix.weightedNorm (Pᵀ * P) ((x - y) - (T x - T y)) ^ 2

/-- Definitional expansion of `IsWeightedL2StrictlyPseudocontractive`. -/
theorem isWeightedL2StrictlyPseudocontractive_def {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix n n ℝ) (κ : ℝ) (T : EuclideanSpace ℝ n → EuclideanSpace ℝ n) :
    IsWeightedL2StrictlyPseudocontractive P κ T ↔ κ ∈ Set.Ico 0 1 ∧
      ∀ x y : EuclideanSpace ℝ n,
        Matrix.weightedNorm (Pᵀ * P) (T x - T y) ^ 2 ≤
          Matrix.weightedNorm (Pᵀ * P) (x - y) ^ 2 +
            κ * Matrix.weightedNorm (Pᵀ * P) ((x - y) - (T x - T y)) ^ 2 := Iff.rfl

/-- Equivalence between weighted $\ell_2$ strict pseudocontractivity and $(b, 0)$-enriched weak
contractivity with respect to `Matrix.weightedNorm (Pᵀ * P)` for $b \ge 0$ and
$\kappa = b / (b + 1)$. -/
theorem isWeightedL2StrictlyPseudocontractive_iff_isWeightedL2EnrichedWeaklyContractive_of_eq
    {n : Type*} [Fintype n] [DecidableEq n] (P : Matrix n n ℝ) {b κ : ℝ} (hb : 0 ≤ b)
    (hκ : κ = b / (b + 1)) (T : EuclideanSpace ℝ n → EuclideanSpace ℝ n) :
    IsWeightedL2StrictlyPseudocontractive P κ T ↔
      IsWeightedL2EnrichedWeaklyContractive P b 0 T := by
  have hb1 : 0 < b + 1 := by linarith
  have hκ_mem : κ ∈ Set.Ico 0 1 := by
    subst hκ; exact ⟨div_nonneg hb hb1.le, (div_lt_one hb1).mpr (by linarith)⟩
  have hc_mem : (0 : ℝ) ∈ Set.Icc 0 (b + 1) := ⟨le_refl 0, hb1.le⟩
  rw [isWeightedL2StrictlyPseudocontractive_def, isWeightedL2EnrichedWeaklyContractive_def]
  simp only [hκ_mem, hb, hc_mem, sub_zero, true_and]
  have hP_norm : ∀ z : EuclideanSpace ℝ n,
      Matrix.weightedNorm (Pᵀ * P) z = ‖P.toEuclideanLin z‖ :=
    Matrix.weightedNorm_eq_norm_toEuclideanLin rfl
  simp only [hP_norm, map_add, map_sub, map_smul]
  exact forall₂_congr fun x y ↦
    norm_sq_le_add_mul_sub_sq_iff hb hκ (P.toEuclideanLin x - P.toEuclideanLin y)
      (P.toEuclideanLin (T x) - P.toEuclideanLin (T y))

end Papers.arxiv_2506_17990
