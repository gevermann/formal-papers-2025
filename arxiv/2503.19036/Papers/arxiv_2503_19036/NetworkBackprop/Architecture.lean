module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonah A. Reeger, "Observations on Recurrent
   Loss in the Neural Network Model of a Partial Differential Equation: the Advection-Diffusion
   Equation", arXiv:2503.19036, https://arxiv.org/abs/2503.19036. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2503_19036.MultistepStability
public import Papers.arxiv_2503_19036.SpatialCollocation

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Five-Layer Recurrent PDE Network Architecture and AB-2 Stabilization

This module formalizes the five-layer recurrent neural network representation of a single
multistep step for the semidiscrete advection--diffusion equation and the linear stability
separation theorem at zero diffusion ($\nu = 0$, $s = 2$) from Jonah A. Reeger's paper
*Observations on Recurrent Loss in the Neural Network Model of a Partial Differential Equation:
the Advection-Diffusion Equation* (`arXiv:2503.19036`) under standard Lean axioms.

## Main declarations

* **Assignment layer & block-row indexing**: `assignIdx`, `assignIdxEquiv`, `sum_assignIdx`,
  `assignMatrix`, `zetaAssign`, `zetaAssign_assignIdx`, and the literal-source erratum witness
  `paperLiteralAssignMatrix` / `paperLiteralAssignMatrix_counterexample`.
* **Reshape & convolution layers with adjoint identity**: `reshapeMatrix`, `reshapeMatrix_mulVec`,
  `zetaReshape`, `zetaReshape_zetaAssign`, `sum_reshapeMatrix_transpose_mulVec_assignIdx`,
  `assignMatrix_transpose_sum_reshapeMatrix_transpose_apply`,
  `assignMatrix_transpose_sum_reshapeMatrix_transpose_vecMulVec`, `networkStencilWeight`,
  `zetaConv`, and `zetaConv_zetaReshape_zetaAssign`.
* **Recurrent unrolling, multistep equivalence, and smoothness**: `multistepVectorSeqReal`,
  `multistepVectorSeqReal_map_ofReal`, `networkState`, `zetaAssignAt`, `zetaReshapeAt`,
  `zetaConvAt`, `zetaInput`, `zetaAdd`, `zetaInput_eq_networkState`, `zetaAdd_eq_networkState`,
  `zetaAdd_eq_multistepVectorSeqReal`, `contDiff_networkState`, and `contDiff_zetaAdd`.
* **Centered instability vs. upwind AB-2 stabilization**: `initialCenteredWeights`,
  `forall_real_multistepVectorSeqReal_bounded_iff_complex`, `ab2_centered_network_unbounded`,
  `upwindFirstDerivWeight`, `upwindNetworkWeights`, `upwindNetworkWeights_exact_affine`,
  `upwindNetworkWeights_exact_poly`, `diffMatrixEigenvalue_upwindNetworkWeights_re_neg_iff`,
  `ab2_upwind_network_stabilized`, and `ab2_advection_network_stabilization_separation`.

## Source correspondence

`main.tex` (`arXiv:2503.19036`):
* Section "A Network Representation of a Single Step": five-layer
  decomposition (`zetaInput`, `zetaAssign`, `zetaReshape`, `zetaConv`, `zetaAdd`) and exact
  equivalence with the semidiscrete multistep scheme (`zetaAdd_eq_multistepVectorSeqReal`).
* Section "Key Observation on Recurrent Loss and Stability": pure-advection
  instability of second-order centered differences under AB-2 (`ab2_centered_network_unbounded`)
  contrasted with first-order accurate, linearly stable network weights
  (`ab2_upwind_network_stabilized`, `ab2_advection_network_stabilization_separation`).

## Formalization Notes

* **Section "A Network Representation of a Single Step" (`arXiv:2503.19036`, line 286)**:
  the displayed definition of the assignment matrix $U$ tests only block membership
  $x_j \in \mathcal{N}_{k, n}$ across rows $n(k - 1) + 1 \le i \le n k$ rather than matching the
  ordered local stencil entry $x_{k, r}$, and omits periodic wrap-around images
  $x_j \pm P \in \mathcal{N}_{k, n}$ (`paperLiteralAssignMatrix_counterexample`).
-/

@[expose] public section

open scoped BigOperators Matrix Polynomial

namespace Papers.arxiv_2503_19036

/-! ### 1. Block-Row Stencil Indexing and Assignment Layer -/

section AssignmentLayer

/-- Canonical block-row index `k * n + r` in `Fin ((N + 1) * n)` for grid node `k : Fin (N + 1)`
and local stencil offset `r : Fin n`. -/
def assignIdx (N n : ℕ) (k : Fin (N + 1)) (r : Fin n) : Fin ((N + 1) * n) :=
  ⟨k.1 * n + r.1, by
    have hr : r.1 < n := r.isLt
    have hk : k.1 + 1 ≤ N + 1 := Nat.succ_le_of_lt k.isLt
    calc k.1 * n + r.1
        < k.1 * n + n := Nat.add_lt_add_left hr _
      _ = (k.1 + 1) * n := by ring
      _ ≤ (N + 1) * n := Nat.mul_le_mul_right n hk⟩

/-- Definitional unfolding of `assignIdx`. -/
theorem assignIdx_def (N n : ℕ) (k : Fin (N + 1)) (r : Fin n) :
    (assignIdx N n k r).1 = k.1 * n + r.1 := rfl

@[simp, grind =]
theorem assignIdx_val (N n : ℕ) (k : Fin (N + 1)) (r : Fin n) :
    (assignIdx N n k r).1 = k.1 * n + r.1 := rfl

/-- Injectivity of the block-row indexing map `(k, r) ↦ assignIdx N n k r`. -/
theorem assignIdx_injective (N n : ℕ) :
    Function.Injective (fun p : Fin (N + 1) × Fin n ↦ assignIdx N n p.1 p.2) := by
  rintro ⟨k₁, r₁⟩ ⟨k₂, r₂⟩ h
  have hval : k₁.1 * n + r₁.1 = k₂.1 * n + r₂.1 := congrArg Fin.val h
  have hn : 0 < n := Nat.zero_lt_of_lt r₁.isLt
  have hdiv : (n * k₁.1 + r₁.1) / n = (n * k₂.1 + r₂.1) / n := by
    rw [mul_comm n k₁.1, mul_comm n k₂.1]; exact congrArg (· / n) hval
  have hmod : (n * k₁.1 + r₁.1) % n = (n * k₂.1 + r₂.1) % n := by
    rw [mul_comm n k₁.1, mul_comm n k₂.1]; exact congrArg (· % n) hval
  rw [Nat.mul_add_div hn, Nat.mul_add_div hn, Nat.div_eq_of_lt r₁.isLt,
    Nat.div_eq_of_lt r₂.isLt, add_zero, add_zero] at hdiv
  rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt r₁.isLt,
    Nat.mod_eq_of_lt r₂.isLt] at hmod
  exact Prod.ext (Fin.ext hdiv) (Fin.ext hmod)

@[simp]
theorem assignIdx_eq_iff (N n : ℕ) (k₁ k₂ : Fin (N + 1)) (r₁ r₂ : Fin n) :
    assignIdx N n k₁ r₁ = assignIdx N n k₂ r₂ ↔ k₁ = k₂ ∧ r₁ = r₂ := by
  constructor
  · intro h
    have hp := @assignIdx_injective N n (k₁, r₁) (k₂, r₂) h
    exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- Equivalence between pairs `(k, r)` in `Fin (N + 1) × Fin n` and flat block-row indices
`Fin ((N + 1) * n)`. -/
def assignIdxEquiv (N n : ℕ) : Fin (N + 1) × Fin n ≃ Fin ((N + 1) * n) where
  toFun p := assignIdx N n p.1 p.2
  invFun i :=
    have hmul : 0 < (N + 1) * n := Nat.zero_lt_of_lt i.isLt
    have hn : 0 < n := Nat.pos_of_mul_pos_left hmul
    (⟨i.1 / n, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq i.isLt (mul_comm (N + 1) n))⟩,
     ⟨i.1 % n, Nat.mod_lt i.1 hn⟩)
  left_inv p := by
    rcases p with ⟨k, r⟩
    have hn : 0 < n := Nat.zero_lt_of_lt r.isLt
    ext
    · simp only [assignIdx_val]
      rw [mul_comm k.1 n, Nat.mul_add_div hn, Nat.div_eq_of_lt r.isLt, add_zero]
    · simp only [assignIdx_val]
      rw [mul_comm k.1 n, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
  right_inv i := by
    ext
    simp only [assignIdx_val]
    rw [mul_comm (i.1 / n) n, Nat.div_add_mod]

theorem assignIdxEquiv_apply (N n : ℕ) (p : Fin (N + 1) × Fin n) :
    assignIdxEquiv N n p = assignIdx N n p.1 p.2 := rfl

@[simp]
theorem assignIdxEquiv_symm_assignIdx (N n : ℕ) (k : Fin (N + 1)) (r : Fin n) :
    (assignIdxEquiv N n).symm (assignIdx N n k r) = (k, r) :=
  (assignIdxEquiv N n).left_inv (k, r)

@[simp]
theorem assignIdx_assignIdxEquiv_symm (N n : ℕ) (i : Fin ((N + 1) * n)) :
    assignIdx N n ((assignIdxEquiv N n).symm i).1 ((assignIdxEquiv N n).symm i).2 = i :=
  (assignIdxEquiv N n).right_inv i

theorem assignIdxEquiv_symm_fst (N n : ℕ) (i : Fin ((N + 1) * n)) :
    (((assignIdxEquiv N n).symm i).1 : Fin (N + 1)).1 = i.1 / n := rfl

theorem assignIdxEquiv_symm_snd (N n : ℕ) (i : Fin ((N + 1) * n)) :
    (((assignIdxEquiv N n).symm i).2 : Fin n).1 = i.1 % n := rfl

/-- Decomposition of a flat sum over `Fin ((N + 1) * n)` into a nested block-row double sum. -/
theorem sum_assignIdx {M : Type*} [AddCommMonoid M] (N n : ℕ) (f : Fin ((N + 1) * n) → M) :
    (∑ i : Fin ((N + 1) * n), f i) =
      ∑ k : Fin (N + 1), ∑ r : Fin n, f (assignIdx N n k r) := by
  rw [← (assignIdxEquiv N n).sum_comp, Fintype.sum_prod_type]
  rfl

/-- Sparse assignment matrix `U` of size `(N + 1)(2m + 1) × (N + 1)` routing each periodic stencil
column `periodicStencilCol N m k r` into row `(k, r)`. -/
def assignMatrix (N m : ℕ) : Matrix (Fin ((N + 1) * (2 * m + 1))) (Fin (N + 1)) ℝ :=
  Matrix.of fun i j ↦
    let kr := (assignIdxEquiv N (2 * m + 1)).symm i
    if periodicStencilCol N m kr.1 kr.2 = j then 1 else 0

/-- Definitional unfolding of `assignMatrix`. -/
theorem assignMatrix_def (N m : ℕ) :
    assignMatrix N m = Matrix.of fun i j ↦
      let kr := (assignIdxEquiv N (2 * m + 1)).symm i
      if periodicStencilCol N m kr.1 kr.2 = j then 1 else 0 := rfl

@[grind =]
theorem assignMatrix_apply (N m : ℕ) (i : Fin ((N + 1) * (2 * m + 1))) (j : Fin (N + 1)) :
    assignMatrix N m i j =
      let kr := (assignIdxEquiv N (2 * m + 1)).symm i
      if periodicStencilCol N m kr.1 kr.2 = j then 1 else 0 := rfl

@[simp]
theorem assignMatrix_assignIdx (N m : ℕ) (k : Fin (N + 1)) (r : Fin (2 * m + 1))
    (j : Fin (N + 1)) :
    assignMatrix N m (assignIdx N (2 * m + 1) k r) j =
      if periodicStencilCol N m k r = j then 1 else 0 := by
  simp only [assignMatrix_apply, assignIdxEquiv_symm_assignIdx]

/-- Assignment layer `ζ^A = U *ᵥ ζ^I` arranging local stencil values into `(N + 1)` blocks of
length `2m + 1`. -/
def zetaAssign (N m : ℕ) (zI : Fin (N + 1) → ℝ) : Fin ((N + 1) * (2 * m + 1)) → ℝ :=
  assignMatrix N m *ᵥ zI

/-- Definitional unfolding of `zetaAssign`. -/
theorem zetaAssign_def (N m : ℕ) (zI : Fin (N + 1) → ℝ) :
    zetaAssign N m zI = assignMatrix N m *ᵥ zI := rfl

theorem zetaAssign_apply (N m : ℕ) (zI : Fin (N + 1) → ℝ) (i : Fin ((N + 1) * (2 * m + 1))) :
    zetaAssign N m zI i =
      let kr := (assignIdxEquiv N (2 * m + 1)).symm i
      zI (periodicStencilCol N m kr.1 kr.2) := by
  rw [zetaAssign_def, Matrix.mulVec, dotProduct]
  set kr := (assignIdxEquiv N (2 * m + 1)).symm i
  rw [Finset.sum_eq_single (periodicStencilCol N m kr.1 kr.2)]
  · simp [kr, assignMatrix_apply]
  · intro j _ hj
    simp [kr, assignMatrix_apply, hj.symm]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

@[simp, grind =]
theorem zetaAssign_assignIdx (N m : ℕ) (zI : Fin (N + 1) → ℝ) (k : Fin (N + 1))
    (r : Fin (2 * m + 1)) :
    zetaAssign N m zI (assignIdx N (2 * m + 1) k r) = zI (periodicStencilCol N m k r) := by
  rw [zetaAssign_apply, assignIdxEquiv_symm_assignIdx]

@[simp]
theorem zetaAssign_zero (N m : ℕ) : zetaAssign N m 0 = 0 := by
  rw [zetaAssign_def, Matrix.mulVec_zero]

theorem zetaAssign_add (N m : ℕ) (z₁ z₂ : Fin (N + 1) → ℝ) :
    zetaAssign N m (z₁ + z₂) = zetaAssign N m z₁ + zetaAssign N m z₂ := by
  rw [zetaAssign_def, Matrix.mulVec_add]; rfl

theorem zetaAssign_smul (N m : ℕ) (a : ℝ) (zI : Fin (N + 1) → ℝ) :
    zetaAssign N m (a • zI) = a • zetaAssign N m zI := by
  rw [zetaAssign_def, Matrix.mulVec_smul]; rfl

/-- Unindexed block-membership assignment matrix testing `x_j ∈ \mathcal{N}_{k, n}` across
all rows `r` of block `k`, for discrepancy witnessing. -/
noncomputable def paperLiteralAssignMatrix (P : ℝ) (N m : ℕ) :
    Matrix (Fin ((N + 1) * (2 * m + 1))) (Fin (N + 1)) ℝ :=
  Matrix.of fun i j ↦
    let k := ((assignIdxEquiv N (2 * m + 1)).symm i).1
    if gridNode P N j ∈ Set.range (localStencilNode P N m k) then 1 else 0

/-- Definitional unfolding of `paperLiteralAssignMatrix`. -/
theorem paperLiteralAssignMatrix_def (P : ℝ) (N m : ℕ) :
    paperLiteralAssignMatrix P N m = Matrix.of fun i j ↦
      let k := ((assignIdxEquiv N (2 * m + 1)).symm i).1
      if gridNode P N j ∈ Set.range (localStencilNode P N m k) then 1 else 0 := rfl

theorem paperLiteralAssignMatrix_apply (P : ℝ) (N m : ℕ)
    (i : Fin ((N + 1) * (2 * m + 1))) (j : Fin (N + 1)) :
    paperLiteralAssignMatrix P N m i j =
      let k := ((assignIdxEquiv N (2 * m + 1)).symm i).1
      if gridNode P N j ∈ Set.range (localStencilNode P N m k) then 1 else 0 := rfl

/-- Concrete counterexample at `P = 1`, `N = 2`, `m = 1` (`n = 3`) for
`paperLiteralAssignMatrix`:
(a) all 3 rows of block `k = 1` are identical, summing `zI 0 + zI 1 + zI 2` instead of
separating `(zI 0, zI 1, zI 2)`; and
(b) row `0` of block `k = 0` misses the periodic wrap-around node `x_{0, 1} = -1/3 ∈ S⁻`. -/
theorem paperLiteralAssignMatrix_counterexample :
    (∀ r₁ r₂ : Fin 3,
      paperLiteralAssignMatrix 1 2 1 (assignIdx 2 3 1 r₁) =
        paperLiteralAssignMatrix 1 2 1 (assignIdx 2 3 1 r₂)) ∧
    (∀ zI : Fin 3 → ℝ, ∀ r : Fin 3,
      (paperLiteralAssignMatrix 1 2 1 *ᵥ zI) (assignIdx 2 3 1 r) = zI 0 + zI 1 + zI 2 ∧
      zetaAssign 2 1 zI (assignIdx 2 3 1 r) = zI r) ∧
    ((paperLiteralAssignMatrix 1 2 1 *ᵥ ![1, 2, 3]) (assignIdx 2 3 1 0) ≠
      zetaAssign 2 1 ![1, 2, 3] (assignIdx 2 3 1 0)) ∧
    (localStencilNode 1 2 1 0 0 = -(1 / 3 : ℝ) ∧
      localStencilNode 1 2 1 0 0 ∈ nodeSetMinus 1 2 ∧
      (∀ j : Fin 3, gridNode 1 2 j ≠ -(1 / 3 : ℝ)) ∧
      paperLiteralAssignMatrix 1 2 1 (assignIdx 2 3 0 0) 2 = 0 ∧
      assignMatrix 2 1 (assignIdx 2 3 0 0) 2 = 1 ∧
      ∀ zI : Fin 3 → ℝ,
        (paperLiteralAssignMatrix 1 2 1 *ᵥ zI) (assignIdx 2 3 0 0) = zI 0 + zI 1 ∧
        zetaAssign 2 1 zI (assignIdx 2 3 0 0) = zI 2) := by
  have hsp : gridSpacing 1 2 = 1 / 3 := by norm_num [gridSpacing_def]
  have hx0 : gridNode 1 2 0 = 0 := by norm_num [gridNode_def, hsp]
  have hx1 : gridNode 1 2 1 = 1 / 3 := by norm_num [gridNode_def, hsp]
  have hx2 : gridNode 1 2 2 = 2 / 3 := by norm_num [gridNode_def, hsp]
  have hs10 : localStencilNode 1 2 1 1 0 = 0 := by
    norm_num [localStencilNode_def, hx1, hsp]
  have hs11 : localStencilNode 1 2 1 1 1 = 1 / 3 := by
    norm_num [localStencilNode_def, hx1, hsp]
  have hs12 : localStencilNode 1 2 1 1 2 = 2 / 3 := by
    norm_num [localStencilNode_def, hx1, hsp]
  have hs00 : localStencilNode 1 2 1 0 0 = -(1 / 3 : ℝ) := by
    norm_num [localStencilNode_def, hx0, hsp]
  have hs01 : localStencilNode 1 2 1 0 1 = 0 := by
    norm_num [localStencilNode_def, hx0, hsp]
  have hs02 : localStencilNode 1 2 1 0 2 = 1 / 3 := by
    norm_num [localStencilNode_def, hx0, hsp]
  have hblk1 : ∀ r j : Fin 3,
      paperLiteralAssignMatrix 1 2 1 (assignIdx 2 3 1 r) j = 1 := by
    intro r j
    rw [paperLiteralAssignMatrix_apply, assignIdxEquiv_symm_assignIdx]
    dsimp only
    have hmem : gridNode 1 2 j ∈ Set.range (localStencilNode 1 2 1 1) := by
      fin_cases j
      · exact ⟨0, hs10.trans hx0.symm⟩
      · exact ⟨1, hs11.trans hx1.symm⟩
      · exact ⟨2, hs12.trans hx2.symm⟩
    split_ifs; rfl
  have hcol1 : ∀ r : Fin 3, periodicStencilCol 2 1 1 r = r := by
    intro r; fin_cases r <;> decide
  have hmem00 : gridNode 1 2 0 ∈ Set.range (localStencilNode 1 2 1 0) :=
    ⟨1, hs01.trans hx0.symm⟩
  have hmem01 : gridNode 1 2 1 ∈ Set.range (localStencilNode 1 2 1 0) :=
    ⟨2, hs02.trans hx1.symm⟩
  have hnmem02 : gridNode 1 2 2 ∉ Set.range (localStencilNode 1 2 1 0) := by
    rintro ⟨r, hr⟩
    fin_cases r <;> norm_num [localStencilNode_def, gridNode_def, hsp] at hr
  have hrow0_0 : paperLiteralAssignMatrix 1 2 1 (assignIdx 2 3 0 0) 0 = 1 := by
    rw [paperLiteralAssignMatrix_apply, assignIdxEquiv_symm_assignIdx]; dsimp only
    split_ifs; rfl
  have hrow0_1 : paperLiteralAssignMatrix 1 2 1 (assignIdx 2 3 0 0) 1 = 1 := by
    rw [paperLiteralAssignMatrix_apply, assignIdxEquiv_symm_assignIdx]; dsimp only
    split_ifs; rfl
  have hrow0_2 : paperLiteralAssignMatrix 1 2 1 (assignIdx 2 3 0 0) 2 = 0 := by
    rw [paperLiteralAssignMatrix_apply, assignIdxEquiv_symm_assignIdx]; dsimp only
    split_ifs; rfl
  have hcol00 : periodicStencilCol 2 1 0 0 = 2 := by decide
  refine ⟨fun r₁ r₂ ↦ ?_, fun zI r ↦ ?_, ?_, hs00, ?_, fun j ↦ ?_, hrow0_2, ?_, fun zI ↦ ?_⟩
  · ext j; rw [hblk1 r₁ j, hblk1 r₂ j]
  · refine ⟨?_, ?_⟩
    · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hblk1 r 0, hblk1 r 1, hblk1 r 2]
      ring
    · rw [zetaAssign_assignIdx, hcol1 r]
  · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hblk1 0 0, hblk1 0 1, hblk1 0 2,
      zetaAssign_assignIdx, hcol1 0]
    norm_num
  · rw [mem_nodeSetMinus_iff]
    exact ⟨2, by linarith [hx2, hs00]⟩
  · fin_cases j <;> norm_num [gridNode_def, hsp]
  · rw [assignMatrix_assignIdx, hcol00]; simp
  · refine ⟨?_, ?_⟩
    · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hrow0_0, hrow0_1, hrow0_2]
      ring
    · rw [zetaAssign_assignIdx, hcol00]

end AssignmentLayer

/-! ### 2. Reshape Layer, Adjoint Backpropagation Identity, and Convolution Layer -/

section ReshapeAndConvLayer

/-- Sparse reshape matrix `R_j` of size `(N + 1) × (N + 1)n` extracting column `j` from each
block of `ζ^A`. -/
def reshapeMatrix (N n : ℕ) (j : Fin n) :
    Matrix (Fin (N + 1)) (Fin ((N + 1) * n)) ℝ :=
  Matrix.of fun k l ↦ if l = assignIdx N n k j then 1 else 0

/-- Definitional unfolding of `reshapeMatrix`. -/
theorem reshapeMatrix_def (N n : ℕ) (j : Fin n) :
    reshapeMatrix N n j = Matrix.of fun k l ↦ if l = assignIdx N n k j then 1 else 0 := rfl

@[grind =]
theorem reshapeMatrix_apply (N n : ℕ) (j : Fin n) (k : Fin (N + 1))
    (l : Fin ((N + 1) * n)) :
    reshapeMatrix N n j k l = if l = assignIdx N n k j then 1 else 0 := rfl

@[simp]
theorem reshapeMatrix_assignIdx (N n : ℕ) (j : Fin n) (k k₀ : Fin (N + 1)) (r₀ : Fin n) :
    reshapeMatrix N n j k (assignIdx N n k₀ r₀) =
      if k₀ = k ∧ r₀ = j then 1 else 0 := by
  simp only [reshapeMatrix_apply, assignIdx_eq_iff]

/-- Left multiplication by `reshapeMatrix N n j` extracts the `j`-th entry from each block of
length `n`. -/
theorem reshapeMatrix_mulVec (N n : ℕ) (j : Fin n) (zA : Fin ((N + 1) * n) → ℝ)
    (k : Fin (N + 1)) :
    (reshapeMatrix N n j *ᵥ zA) k = zA (assignIdx N n k j) := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (assignIdx N n k j)]
  · simp [reshapeMatrix_apply]
  · intro l _ hl; simp [reshapeMatrix_apply, hl]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- Transpose multiplication `(reshapeMatrix N n j)ᵀ *ᵥ v` scatters `v k` into entry `(k, j)` and
zero elsewhere. -/
theorem reshapeMatrix_transpose_mulVec_assignIdx (N n : ℕ) (j : Fin n) (v : Fin (N + 1) → ℝ)
    (k : Fin (N + 1)) (r : Fin n) :
    ((reshapeMatrix N n j)ᵀ *ᵥ v) (assignIdx N n k r) = if r = j then v k else 0 := by
  rw [Matrix.mulVec, dotProduct]
  simp only [Matrix.transpose_apply, reshapeMatrix_assignIdx]
  by_cases hr : r = j
  · subst hr
    rw [Finset.sum_eq_single k]
    · simp
    · intro k' _ hk'; simp [hk'.symm]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · simp [hr]

/-- Reshape layer `Z^R = ∑ j, (R_j *ᵥ ζ^A) ⊗ e_j` forming the `(N + 1) × n` stencil matrix. -/
def zetaReshape (N n : ℕ) (zA : Fin ((N + 1) * n) → ℝ) :
    Matrix (Fin (N + 1)) (Fin n) ℝ :=
  ∑ j : Fin n, Matrix.vecMulVec (reshapeMatrix N n j *ᵥ zA) (Pi.single j 1)

/-- Definitional unfolding of `zetaReshape`. -/
theorem zetaReshape_def (N n : ℕ) (zA : Fin ((N + 1) * n) → ℝ) :
    zetaReshape N n zA =
      ∑ j : Fin n, Matrix.vecMulVec (reshapeMatrix N n j *ᵥ zA) (Pi.single j 1) := rfl

@[simp, grind =]
theorem zetaReshape_apply (N n : ℕ) (zA : Fin ((N + 1) * n) → ℝ) (k : Fin (N + 1))
    (j : Fin n) :
    zetaReshape N n zA k j = zA (assignIdx N n k j) := by
  rw [zetaReshape_def, Matrix.sum_apply, Finset.sum_eq_single j]
  · simp [Matrix.vecMulVec_apply, reshapeMatrix_mulVec]
  · intro r _ hr
    simp [Matrix.vecMulVec_apply, Pi.single_eq_of_ne (Ne.symm hr)]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- Composition of `zetaReshape` with `zetaAssign` populates `(k, r)` with `zI` evaluated at the
periodic stencil column `periodicStencilCol N m k r`. -/
theorem zetaReshape_zetaAssign (N m : ℕ) (zI : Fin (N + 1) → ℝ) (k : Fin (N + 1))
    (r : Fin (2 * m + 1)) :
    zetaReshape N (2 * m + 1) (zetaAssign N m zI) k r = zI (periodicStencilCol N m k r) := by
  rw [zetaReshape_apply, zetaAssign_assignIdx]

/-- Coordinatewise identity for the assignment-layer adjoint sensitivity
`∑ j, R_jᵀ *ᵥ (ΔR *ᵥ e_j)`: at `(k, r)` it recovers `ΔR k r`. -/
theorem sum_reshapeMatrix_transpose_mulVec_assignIdx (N n : ℕ)
    (ΔR : Matrix (Fin (N + 1)) (Fin n) ℝ) (k : Fin (N + 1)) (r : Fin n) :
    (∑ j : Fin n, (reshapeMatrix N n j)ᵀ *ᵥ (ΔR *ᵥ Pi.single j 1)) (assignIdx N n k r) =
      ΔR k r := by
  rw [Finset.sum_apply, Finset.sum_eq_single r]
  · rw [reshapeMatrix_transpose_mulVec_assignIdx]; split_ifs
    · rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single r]
      · simp
      · intro l _ hl; simp [Pi.single_eq_of_ne hl]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · contradiction
  · intro j _ hj
    rw [reshapeMatrix_transpose_mulVec_assignIdx]; split_ifs with h
    · exact absurd h.symm hj
    · rfl
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- Exact entrywise backpropagation identity through the transpose of the assignment and reshape
layers: `Uᵀ *ᵥ (∑ j, R_jᵀ *ᵥ (ΔR *ᵥ e_j))` accumulates all `(k, j)` routing to node `l`. -/
theorem assignMatrix_transpose_sum_reshapeMatrix_transpose_apply (N m : ℕ)
    (ΔR : Matrix (Fin (N + 1)) (Fin (2 * m + 1)) ℝ) (l : Fin (N + 1)) :
    ((assignMatrix N m)ᵀ *ᵥ
        (∑ j : Fin (2 * m + 1),
          (reshapeMatrix N (2 * m + 1) j)ᵀ *ᵥ (ΔR *ᵥ Pi.single j 1))) l =
      ∑ k : Fin (N + 1), ∑ j : Fin (2 * m + 1),
        if periodicStencilCol N m k j = l then ΔR k j else 0 := by
  rw [Matrix.mulVec, dotProduct, sum_assignIdx]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.transpose_apply, assignMatrix_assignIdx,
    sum_reshapeMatrix_transpose_mulVec_assignIdx]
  split_ifs <;> ring

/-- Rank-one adjoint specialization: when `ΔR = vecMulVec δC w`, backpropagating through the
reshape and assignment layers coincides with `(diffMatrix N m w)ᵀ *ᵥ δC`. -/
theorem assignMatrix_transpose_sum_reshapeMatrix_transpose_vecMulVec (N m : ℕ)
    (δC : Fin (N + 1) → ℝ) (w : Fin (2 * m + 1) → ℝ) :
    (assignMatrix N m)ᵀ *ᵥ
        (∑ j : Fin (2 * m + 1),
          (reshapeMatrix N (2 * m + 1) j)ᵀ *ᵥ
            (Matrix.vecMulVec δC w *ᵥ Pi.single j 1)) =
      (diffMatrix N m w)ᵀ *ᵥ δC := by
  ext l
  rw [assignMatrix_transpose_sum_reshapeMatrix_transpose_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.transpose_apply, diffMatrix_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.vecMulVec_apply]
  split_ifs <;> ring

/-- Combined spatial stencil weight vector `-(c / h_x) w_1 + (ν / h_x^2) w_2` unpacked from the
parameter vector `ω = [w_1; w_2]`. -/
noncomputable def networkStencilWeight {n : ℕ} (P c ν : ℝ) (N : ℕ) (ω : Fin (2 * n) → ℝ) :
    Fin n → ℝ :=
  combinedStencilWeight c ν (gridSpacing P N) (fstWeights ω) (sndWeights ω)

/-- Definitional unfolding of `networkStencilWeight`. -/
theorem networkStencilWeight_def {n : ℕ} (P c ν : ℝ) (N : ℕ) (ω : Fin (2 * n) → ℝ) :
    networkStencilWeight P c ν N ω =
      combinedStencilWeight c ν (gridSpacing P N) (fstWeights ω) (sndWeights ω) := rfl

@[simp, grind =]
theorem networkStencilWeight_apply {n : ℕ} (P c ν : ℝ) (N : ℕ) (ω : Fin (2 * n) → ℝ)
    (j : Fin n) :
    networkStencilWeight P c ν N ω j =
      -(c / gridSpacing P N) * ω ⟨j.1, by omega⟩ +
        (ν / gridSpacing P N ^ 2) * ω ⟨n + j.1, by omega⟩ := rfl

@[simp]
theorem networkStencilWeight_stackedWeights {n : ℕ} (P c ν : ℝ) (N : ℕ)
    (w₁ w₂ : Fin n → ℝ) :
    networkStencilWeight P c ν N (stackedWeights w₁ w₂) =
      combinedStencilWeight c ν (gridSpacing P N) w₁ w₂ := by
  rw [networkStencilWeight_def, fstWeights_stackedWeights, sndWeights_stackedWeights]

/-- Convolution layer `ζ^C = Z^R *ᵥ (-(c / h_x) w_1 + (ν / h_x^2) w_2)` evaluating the discrete
spatial operator across all grid nodes simultaneously. -/
noncomputable def zetaConv (P c ν : ℝ) (N m : ℕ) (ω : Fin (2 * (2 * m + 1)) → ℝ)
    (ZR : Matrix (Fin (N + 1)) (Fin (2 * m + 1)) ℝ) : Fin (N + 1) → ℝ :=
  ZR *ᵥ networkStencilWeight P c ν N ω

/-- Definitional unfolding of `zetaConv`. -/
theorem zetaConv_def (P c ν : ℝ) (N m : ℕ) (ω : Fin (2 * (2 * m + 1)) → ℝ)
    (ZR : Matrix (Fin (N + 1)) (Fin (2 * m + 1)) ℝ) :
    zetaConv P c ν N m ω ZR = ZR *ᵥ networkStencilWeight P c ν N ω := rfl

@[simp, grind =]
theorem zetaConv_apply (P c ν : ℝ) (N m : ℕ) (ω : Fin (2 * (2 * m + 1)) → ℝ)
    (ZR : Matrix (Fin (N + 1)) (Fin (2 * m + 1)) ℝ) (k : Fin (N + 1)) :
    zetaConv P c ν N m ω ZR k =
      ∑ j : Fin (2 * m + 1), ZR k j * networkStencilWeight P c ν N ω j := rfl

/-- Spatial network-matrix identity: passing `zI` through the assignment, reshape, and convolution
layers matches multiplication by `diffMatrix N m (networkStencilWeight P c ν N ω)`. -/
theorem zetaConv_zetaReshape_zetaAssign (P c ν : ℝ) (N m : ℕ)
    (ω : Fin (2 * (2 * m + 1)) → ℝ) (zI : Fin (N + 1) → ℝ) :
    zetaConv P c ν N m ω (zetaReshape N (2 * m + 1) (zetaAssign N m zI)) =
      diffMatrix N m (networkStencilWeight P c ν N ω) *ᵥ zI := by
  ext k
  rw [zetaConv_apply, diffMatrix_mulVec]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [zetaReshape_zetaAssign, mul_comm]

end ReshapeAndConvLayer

/-! ### 3. Recurrent Unrolling, Exact Multistep Equivalence, and Smoothness -/

section RecurrentNetwork

/-- Real semidiscrete multistep sequence for `u'(t) = D u(t)` with step size `h_t` and initial
history `u₀ : Fin s → Fin (N + 1) → ℝ`. -/
def multistepVectorSeqReal {N : ℕ} (s : ℕ) (α : Fin s → ℝ) (h_t : ℝ)
    (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (u₀ : Fin s → Fin (N + 1) → ℝ) :
    ℕ → Fin (N + 1) → ℝ
  | n =>
    if hn : n < s then u₀ ⟨n, hn⟩
    else if _hs : 0 < s then
      multistepVectorSeqReal s α h_t D u₀ (n - 1) +
        h_t • ∑ l : Fin s,
          α l • (D *ᵥ multistepVectorSeqReal s α h_t D u₀ (n - 1 - l.1))
    else 0
termination_by n => n
decreasing_by all_goals omega

/-- Definitional unfolding of `multistepVectorSeqReal`. -/
theorem multistepVectorSeqReal_def {N : ℕ} (s : ℕ) (α : Fin s → ℝ) (h_t : ℝ)
    (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (u₀ : Fin s → Fin (N + 1) → ℝ) (n : ℕ) :
    multistepVectorSeqReal s α h_t D u₀ n =
      if hn : n < s then u₀ ⟨n, hn⟩
      else if _hs : 0 < s then
        multistepVectorSeqReal s α h_t D u₀ (n - 1) +
          h_t • ∑ l : Fin s,
            α l • (D *ᵥ multistepVectorSeqReal s α h_t D u₀ (n - 1 - l.1))
      else 0 := by rw [multistepVectorSeqReal]

@[simp, grind =]
theorem multistepVectorSeqReal_lt {N : ℕ} {s : ℕ} (α : Fin s → ℝ) (h_t : ℝ)
    (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (u₀ : Fin s → Fin (N + 1) → ℝ)
    {n : ℕ} (hn : n < s) :
    multistepVectorSeqReal s α h_t D u₀ n = u₀ ⟨n, hn⟩ := by
  rw [multistepVectorSeqReal_def]; split_ifs; rfl

/-- One-step recurrence relation satisfied by `multistepVectorSeqReal` for `m ≥ s - 1`. -/
theorem multistepVectorSeqReal_succ_of_le {N : ℕ} {s : ℕ} (hs : 1 ≤ s) (α : Fin s → ℝ)
    (h_t : ℝ) (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (u₀ : Fin s → Fin (N + 1) → ℝ)
    {m : ℕ} (hm : s - 1 ≤ m) :
    multistepVectorSeqReal s α h_t D u₀ (m + 1) =
      multistepVectorSeqReal s α h_t D u₀ m +
        h_t • ∑ l : Fin s, α l • (D *ᵥ multistepVectorSeqReal s α h_t D u₀ (m - l.1)) := by
  rw [multistepVectorSeqReal_def]; split_ifs with h1 h2
  · omega
  · rfl
  · omega

/-- Complexification of `multistepVectorSeqReal` coincides with `multistepVectorSeq` on the
complexified matrix `D.map Complex.ofReal` and initial history. -/
theorem multistepVectorSeqReal_map_ofReal {N : ℕ} (s : ℕ) (α : Fin s → ℝ) (h_t : ℝ)
    (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (u₀ : Fin s → Fin (N + 1) → ℝ) (r : ℕ) :
    (fun k ↦ (multistepVectorSeqReal s α h_t D u₀ r k : ℂ)) =
      multistepVectorSeq s α h_t (D.map Complex.ofReal) (fun j k ↦ (u₀ j k : ℂ)) r := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    rw [multistepVectorSeqReal_def, multistepVectorSeq_def]
    split_ifs with hr hs
    · rfl
    · ext k
      have hprev := ih (r - 1) (by omega)
      have hmv : ∀ l : Fin s,
          (((D *ᵥ multistepVectorSeqReal s α h_t D u₀ (r - 1 - l.1)) k : ℝ) : ℂ) =
            ((D.map Complex.ofReal) *ᵥ
              multistepVectorSeq s α h_t (D.map Complex.ofReal)
                (fun j k ↦ (u₀ j k : ℂ)) (r - 1 - l.1)) k := fun l ↦ by
        rw [← ih (r - 1 - l.1) (by omega)]
        simp [Matrix.mulVec, dotProduct]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Complex.ofReal_add,
        Complex.ofReal_mul, Complex.ofReal_sum]
      rw [congrFun hprev k]
      congr 2
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [hmv l]
    · rfl

/-- Full recurrent network state trajectory `\tilde{u}(r h_t; ω)` generated by unrolling the
five-layer spatial network from kickstart values `u₀ : Fin s → Fin (N + 1) → ℝ`. -/
noncomputable def networkState (P c ν : ℝ) (N m s : ℕ) (α : Fin s → ℝ) (h_t : ℝ)
    (u₀ : Fin s → Fin (N + 1) → ℝ) (ω : Fin (2 * (2 * m + 1)) → ℝ) :
    ℕ → Fin (N + 1) → ℝ
  | r =>
    if hr : r < s then u₀ ⟨r, hr⟩
    else if _hs : 0 < s then
      networkState P c ν N m s α h_t u₀ ω (r - 1) +
        h_t • ∑ j : Fin s,
          α j • zetaConv P c ν N m ω (zetaReshape N (2 * m + 1)
            (zetaAssign N m (networkState P c ν N m s α h_t u₀ ω (r - 1 - j.1))))
    else 0
termination_by r => r
decreasing_by all_goals omega

/-- Definitional unfolding of `networkState`. -/
theorem networkState_def (P c ν : ℝ) (N m s : ℕ) (α : Fin s → ℝ) (h_t : ℝ)
    (u₀ : Fin s → Fin (N + 1) → ℝ) (ω : Fin (2 * (2 * m + 1)) → ℝ) (r : ℕ) :
    networkState P c ν N m s α h_t u₀ ω r =
      if hr : r < s then u₀ ⟨r, hr⟩
      else if _hs : 0 < s then
        networkState P c ν N m s α h_t u₀ ω (r - 1) +
          h_t • ∑ j : Fin s,
            α j • zetaConv P c ν N m ω (zetaReshape N (2 * m + 1)
              (zetaAssign N m (networkState P c ν N m s α h_t u₀ ω (r - 1 - j.1))))
      else 0 := by rw [networkState]

@[simp, grind =]
theorem networkState_lt (P c ν : ℝ) (N m : ℕ) {s : ℕ} (α : Fin s → ℝ) (h_t : ℝ)
    (u₀ : Fin s → Fin (N + 1) → ℝ) (ω : Fin (2 * (2 * m + 1)) → ℝ) {r : ℕ} (hr : r < s) :
    networkState P c ν N m s α h_t u₀ ω r = u₀ ⟨r, hr⟩ := by
  rw [networkState_def]; split_ifs; rfl

/-- One-step recurrence of `networkState` for `k ≥ s - 1` (`1 ≤ s`). -/
theorem networkState_succ_of_le (P c ν : ℝ) (N m : ℕ) {s : ℕ} (hs : 1 ≤ s) (α : Fin s → ℝ)
    (h_t : ℝ) (u₀ : Fin s → Fin (N + 1) → ℝ) (ω : Fin (2 * (2 * m + 1)) → ℝ)
    {k : ℕ} (hk : s - 1 ≤ k) :
    networkState P c ν N m s α h_t u₀ ω (k + 1) =
      networkState P c ν N m s α h_t u₀ ω k +
        h_t • ∑ j : Fin s,
          α j • zetaConv P c ν N m ω (zetaReshape N (2 * m + 1)
            (zetaAssign N m (networkState P c ν N m s α h_t u₀ ω (k - j.1)))) := by
  rw [networkState_def]; split_ifs with h1 h2
  · omega
  · rfl
  · omega

/-- Exact identification of `networkState` with `multistepVectorSeqReal` at the network-weight
differentiation matrix `diffMatrix N m (networkStencilWeight P c ν N ω)`. -/
theorem networkState_eq_multistepVectorSeqReal (P c ν : ℝ) (N m s : ℕ) (α : Fin s → ℝ)
    (h_t : ℝ) (u₀ : Fin s → Fin (N + 1) → ℝ) (ω : Fin (2 * (2 * m + 1)) → ℝ) (r : ℕ) :
    networkState P c ν N m s α h_t u₀ ω r =
      multistepVectorSeqReal s α h_t
        (diffMatrix N m (networkStencilWeight P c ν N ω)) u₀ r := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    rw [networkState_def, multistepVectorSeqReal_def]
    split_ifs with hr hs
    · rfl
    · rw [ih (r - 1) (by omega)]
      congr 2
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [zetaConv_zetaReshape_zetaAssign, ih (r - 1 - j.1) (by omega)]
    · rfl

/-- Assignment-layer readout `ζ^A(r h_t; ω)` along the recurrent trajectory. -/
noncomputable def zetaAssignAt (P c ν : ℝ) (N m s : ℕ) (α : Fin s → ℝ) (h_t : ℝ)
    (u₀ : Fin s → Fin (N + 1) → ℝ) (r : ℕ) (ω : Fin (2 * (2 * m + 1)) → ℝ) :
    Fin ((N + 1) * (2 * m + 1)) → ℝ :=
  zetaAssign N m (networkState P c ν N m s α h_t u₀ ω r)

/-- Definitional unfolding of `zetaAssignAt`. -/
theorem zetaAssignAt_def (P c ν : ℝ) (N m s : ℕ) (α : Fin s → ℝ) (h_t : ℝ)
    (u₀ : Fin s → Fin (N + 1) → ℝ) (r : ℕ) (ω : Fin (2 * (2 * m + 1)) → ℝ) :
    zetaAssignAt P c ν N m s α h_t u₀ r ω =
      zetaAssign N m (networkState P c ν N m s α h_t u₀ ω r) := rfl

/-- Reshape-layer readout `Z^R(r h_t; ω)` along the recurrent trajectory. -/
noncomputable def zetaReshapeAt (P c ν : ℝ) (N m s : ℕ) (α : Fin s → ℝ) (h_t : ℝ)
    (u₀ : Fin s → Fin (N + 1) → ℝ) (r : ℕ) (ω : Fin (2 * (2 * m + 1)) → ℝ) :
    Matrix (Fin (N + 1)) (Fin (2 * m + 1)) ℝ :=
  zetaReshape N (2 * m + 1) (zetaAssignAt P c ν N m s α h_t u₀ r ω)

/-- Definitional unfolding of `zetaReshapeAt`. -/
theorem zetaReshapeAt_def (P c ν : ℝ) (N m s : ℕ) (α : Fin s → ℝ) (h_t : ℝ)
    (u₀ : Fin s → Fin (N + 1) → ℝ) (r : ℕ) (ω : Fin (2 * (2 * m + 1)) → ℝ) :
    zetaReshapeAt P c ν N m s α h_t u₀ r ω =
      zetaReshape N (2 * m + 1) (zetaAssignAt P c ν N m s α h_t u₀ r ω) := rfl

/-- Convolution-layer readout `ζ^C(r h_t; ω)` along the recurrent trajectory. -/
noncomputable def zetaConvAt (P c ν : ℝ) (N m s : ℕ) (α : Fin s → ℝ) (h_t : ℝ)
    (u₀ : Fin s → Fin (N + 1) → ℝ) (r : ℕ) (ω : Fin (2 * (2 * m + 1)) → ℝ) :
    Fin (N + 1) → ℝ :=
  zetaConv P c ν N m ω (zetaReshapeAt P c ν N m s α h_t u₀ r ω)

/-- Definitional unfolding of `zetaConvAt`. -/
theorem zetaConvAt_def (P c ν : ℝ) (N m s : ℕ) (α : Fin s → ℝ) (h_t : ℝ)
    (u₀ : Fin s → Fin (N + 1) → ℝ) (r : ℕ) (ω : Fin (2 * (2 * m + 1)) → ℝ) :
    zetaConvAt P c ν N m s α h_t u₀ r ω =
      zetaConv P c ν N m ω (zetaReshapeAt P c ν N m s α h_t u₀ r ω) := rfl

/-- Matrix form of `zetaConvAt`: evaluating `diffMatrix N m (networkStencilWeight P c ν N ω)`
on the recurrent state `networkState ... ω r`. -/
theorem zetaConvAt_eq_diffMatrix_mulVec (P c ν : ℝ) (N m s : ℕ) (α : Fin s → ℝ) (h_t : ℝ)
    (u₀ : Fin s → Fin (N + 1) → ℝ) (r : ℕ) (ω : Fin (2 * (2 * m + 1)) → ℝ) :
    zetaConvAt P c ν N m s α h_t u₀ r ω =
      diffMatrix N m (networkStencilWeight P c ν N ω) *ᵥ
        networkState P c ν N m s α h_t u₀ ω r := by
  rw [zetaConvAt_def, zetaReshapeAt_def, zetaAssignAt_def, zetaConv_zetaReshape_zetaAssign]

/-- Input-layer readout `ζ^I((s - 1 + l) h_t; ω)`: equals `u₀ ⟨s - 1, _⟩` at `l = 0` and feeds
back the previous additive output `ζ^+((s - 1 + l - 1) h_t; ω)` for `l > 0`. -/
noncomputable def zetaInput (P c ν : ℝ) (N m s : ℕ) (α : Fin s → ℝ) (h_t : ℝ)
    (u₀ : Fin s → Fin (N + 1) → ℝ) :
    ℕ → (Fin (2 * (2 * m + 1)) → ℝ) → Fin (N + 1) → ℝ
  | 0, _ => if hs : 0 < s then u₀ ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩ else 0
  | l + 1, ω =>
      zetaInput P c ν N m s α h_t u₀ l ω +
        h_t • ∑ j : Fin s,
          α j • zetaConvAt P c ν N m s α h_t u₀ (s - 1 + l - j.1) ω

/-- Additive-layer readout `ζ^+((s - 1 + l) h_t; ω)` completing step `l` of the recurrent
multistep network. -/
noncomputable def zetaAdd (P c ν : ℝ) (N m s : ℕ) (α : Fin s → ℝ) (h_t : ℝ)
    (u₀ : Fin s → Fin (N + 1) → ℝ) (l : ℕ) (ω : Fin (2 * (2 * m + 1)) → ℝ) :
    Fin (N + 1) → ℝ :=
  zetaInput P c ν N m s α h_t u₀ l ω +
    h_t • ∑ j : Fin s, α j • zetaConvAt P c ν N m s α h_t u₀ (s - 1 + l - j.1) ω

/-- Definitional unfolding of `zetaAdd`. -/
theorem zetaAdd_def (P c ν : ℝ) (N m s : ℕ) (α : Fin s → ℝ) (h_t : ℝ)
    (u₀ : Fin s → Fin (N + 1) → ℝ) (l : ℕ) (ω : Fin (2 * (2 * m + 1)) → ℝ) :
    zetaAdd P c ν N m s α h_t u₀ l ω =
      zetaInput P c ν N m s α h_t u₀ l ω +
        h_t • ∑ j : Fin s, α j • zetaConvAt P c ν N m s α h_t u₀ (s - 1 + l - j.1) ω := rfl

@[simp]
theorem zetaInput_zero (P c ν : ℝ) (N m : ℕ) {s : ℕ} (hs : 1 ≤ s) (α : Fin s → ℝ) (h_t : ℝ)
    (u₀ : Fin s → Fin (N + 1) → ℝ) (ω : Fin (2 * (2 * m + 1)) → ℝ) :
    zetaInput P c ν N m s α h_t u₀ 0 ω = u₀ ⟨s - 1, by omega⟩ := by
  rw [zetaInput]
  split_ifs
  · rfl
  · omega

@[simp]
theorem zetaInput_succ (P c ν : ℝ) (N m s : ℕ) (α : Fin s → ℝ) (h_t : ℝ)
    (u₀ : Fin s → Fin (N + 1) → ℝ) (l : ℕ) (ω : Fin (2 * (2 * m + 1)) → ℝ) :
    zetaInput P c ν N m s α h_t u₀ (l + 1) ω = zetaAdd P c ν N m s α h_t u₀ l ω := rfl

theorem zetaInput_pos (P c ν : ℝ) (N m s : ℕ) (α : Fin s → ℝ) (h_t : ℝ)
    (u₀ : Fin s → Fin (N + 1) → ℝ) {l : ℕ} (hl : 0 < l) (ω : Fin (2 * (2 * m + 1)) → ℝ) :
    zetaInput P c ν N m s α h_t u₀ l ω = zetaAdd P c ν N m s α h_t u₀ (l - 1) ω := by
  obtain ⟨l', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  rfl

/-- Compatibility between `zetaInput` and `networkState`: for `1 ≤ s`, `zetaInput` at step `l`
matches `networkState` at index `s - 1 + l`. -/
theorem zetaInput_eq_networkState (P c ν : ℝ) (N m : ℕ) {s : ℕ} (hs : 1 ≤ s) (α : Fin s → ℝ)
    (h_t : ℝ) (u₀ : Fin s → Fin (N + 1) → ℝ) (l : ℕ) (ω : Fin (2 * (2 * m + 1)) → ℝ) :
    zetaInput P c ν N m s α h_t u₀ l ω = networkState P c ν N m s α h_t u₀ ω (s - 1 + l) := by
  induction l with
  | zero =>
    rw [zetaInput_zero P c ν N m hs, add_zero, networkState_lt P c ν N m α h_t u₀ ω (by omega)]
  | succ l ih =>
    rw [zetaInput_succ, zetaAdd_def, ih, show s - 1 + (l + 1) = (s - 1 + l) + 1 by omega,
      networkState_succ_of_le P c ν N m hs α h_t u₀ ω (by omega)]
    rfl

/-- Compatibility between `zetaAdd` and `networkState`: for `1 ≤ s`, `zetaAdd` at step `l`
matches `networkState` at index `s + l`. -/
theorem zetaAdd_eq_networkState (P c ν : ℝ) (N m : ℕ) {s : ℕ} (hs : 1 ≤ s) (α : Fin s → ℝ)
    (h_t : ℝ) (u₀ : Fin s → Fin (N + 1) → ℝ) (l : ℕ) (ω : Fin (2 * (2 * m + 1)) → ℝ) :
    zetaAdd P c ν N m s α h_t u₀ l ω = networkState P c ν N m s α h_t u₀ ω (s + l) := by
  rw [← zetaInput_succ, zetaInput_eq_networkState P c ν N m hs]
  congr 1; omega

/-- Exact network--multistep equivalence theorem: for `1 ≤ s` and every step `l : ℕ`, the output
`zetaAdd ... l ω` of the five-layer recurrent network matches the `s`-step multistep PDE rollout
`multistepVectorSeqReal` with spatial operator `diffMatrix N m (networkStencilWeight P c ν N ω)`.
-/
theorem zetaAdd_eq_multistepVectorSeqReal (P c ν : ℝ) (N m : ℕ) {s : ℕ} (hs : 1 ≤ s)
    (α : Fin s → ℝ) (h_t : ℝ) (u₀ : Fin s → Fin (N + 1) → ℝ) (l : ℕ)
    (ω : Fin (2 * (2 * m + 1)) → ℝ) :
    zetaAdd P c ν N m s α h_t u₀ l ω =
      multistepVectorSeqReal s α h_t
        (diffMatrix N m (networkStencilWeight P c ν N ω)) u₀ (s + l) := by
  rw [zetaAdd_eq_networkState P c ν N m hs, networkState_eq_multistepVectorSeqReal]

private lemma contDiff_finset_sum {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*} (S : Finset ι)
    (f : ι → E → F) (hf : ∀ i ∈ S, ContDiff ℝ (⊤ : ℕ∞) (f i)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ ∑ i ∈ S, f i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using contDiff_const
  | insert a S ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Smoothness (`C^∞`) of the stencil-weight extraction map `ω ↦ networkStencilWeight P c ν N ω`.
-/
theorem contDiff_networkStencilWeight (P c ν : ℝ) (N n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun ω : Fin (2 * n) → ℝ ↦ networkStencilWeight P c ν N ω) := by
  rw [contDiff_pi]
  intro j
  simp only [networkStencilWeight_apply]
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun ω : Fin (2 * n) → ℝ ↦ ω ⟨j.1, by omega⟩) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * n) ↦ ℝ) ⟨j.1, by omega⟩).contDiff
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun ω : Fin (2 * n) → ℝ ↦ ω ⟨n + j.1, by omega⟩) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * n) ↦ ℝ)
      ⟨n + j.1, by omega⟩).contDiff
  exact (contDiff_const.mul h1).add (contDiff_const.mul h2)

/-- Smoothness (`C^∞`) of one pass through the assignment, reshape, and convolution layers on any
`C^∞` vector-valued map `g`. -/
theorem contDiff_zetaConv_zetaReshape_zetaAssign (P c ν : ℝ) (N m : ℕ)
    {g : (Fin (2 * (2 * m + 1)) → ℝ) → Fin (N + 1) → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (fun ω ↦
      zetaConv P c ν N m ω (zetaReshape N (2 * m + 1) (zetaAssign N m (g ω)))) := by
  simp_rw [zetaConv_zetaReshape_zetaAssign]
  rw [contDiff_pi]
  intro k
  simp_rw [diffMatrix_mulVec]
  refine contDiff_finset_sum Finset.univ _ fun j _ ↦ ?_
  have hw : ContDiff ℝ (⊤ : ℕ∞) (fun ω ↦ networkStencilWeight P c ν N ω j) :=
    (contDiff_pi.mp (contDiff_networkStencilWeight P c ν N (2 * m + 1))) j
  have hgk : ContDiff ℝ (⊤ : ℕ∞) (fun ω ↦ g ω (periodicStencilCol N m k j)) :=
    (contDiff_pi.mp hg) (periodicStencilCol N m k j)
  exact hw.mul hgk

/-- Smoothness (`C^∞`) of `ω ↦ networkState P c ν N m s α h_t u₀ ω r` for every time index `r`. -/
theorem contDiff_networkState (P c ν : ℝ) (N m s : ℕ) (α : Fin s → ℝ) (h_t : ℝ)
    (u₀ : Fin s → Fin (N + 1) → ℝ) (r : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun ω ↦ networkState P c ν N m s α h_t u₀ ω r) := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    have hfun : (fun ω ↦ networkState P c ν N m s α h_t u₀ ω r) =
        if hr : r < s then fun _ ↦ u₀ ⟨r, hr⟩
        else if _hs : 0 < s then fun ω ↦
          networkState P c ν N m s α h_t u₀ ω (r - 1) +
            h_t • ∑ j : Fin s,
              α j • zetaConv P c ν N m ω (zetaReshape N (2 * m + 1)
                (zetaAssign N m (networkState P c ν N m s α h_t u₀ ω (r - 1 - j.1))))
        else fun _ ↦ 0 := by
      funext ω
      rw [networkState_def]
      split_ifs <;> rfl
    rw [hfun]
    split_ifs with hr hs
    · exact contDiff_const
    · refine (ih (r - 1) (by omega)).add (ContDiff.const_smul h_t ?_)
      refine contDiff_finset_sum Finset.univ _ fun j _ ↦ ?_
      exact ContDiff.const_smul (α j)
        (contDiff_zetaConv_zetaReshape_zetaAssign P c ν N m (ih (r - 1 - j.1) (by omega)))
    · exact contDiff_const

/-- Smoothness (`C^∞`) of the convolution-layer readout `ω ↦ zetaConvAt ... r ω`. -/
theorem contDiff_zetaConvAt (P c ν : ℝ) (N m s : ℕ) (α : Fin s → ℝ) (h_t : ℝ)
    (u₀ : Fin s → Fin (N + 1) → ℝ) (r : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun ω ↦ zetaConvAt P c ν N m s α h_t u₀ r ω) := by
  simp only [zetaConvAt_def, zetaReshapeAt_def, zetaAssignAt_def]
  exact contDiff_zetaConv_zetaReshape_zetaAssign P c ν N m
    (contDiff_networkState P c ν N m s α h_t u₀ r)

/-- Smoothness (`C^∞`) of the input-layer readout `ω ↦ zetaInput ... l ω`. -/
theorem contDiff_zetaInput (P c ν : ℝ) (N m s : ℕ) (α : Fin s → ℝ) (h_t : ℝ)
    (u₀ : Fin s → Fin (N + 1) → ℝ) (l : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun ω ↦ zetaInput P c ν N m s α h_t u₀ l ω) := by
  induction l with
  | zero =>
    have h0 : (fun ω ↦ zetaInput P c ν N m s α h_t u₀ 0 ω) =
        fun _ ↦ if hs : 0 < s then u₀ ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩ else 0 := rfl
    rw [h0]
    exact contDiff_const
  | succ l ih =>
    have hsuc : (fun ω ↦ zetaInput P c ν N m s α h_t u₀ (l + 1) ω) =
        fun ω ↦ zetaInput P c ν N m s α h_t u₀ l ω +
          h_t • ∑ j : Fin s, α j • zetaConvAt P c ν N m s α h_t u₀ (s - 1 + l - j.1) ω := rfl
    rw [hsuc]
    refine ih.add (ContDiff.const_smul h_t (contDiff_finset_sum Finset.univ _ fun j _ ↦ ?_))
    exact ContDiff.const_smul (α j) (contDiff_zetaConvAt P c ν N m s α h_t u₀ (s - 1 + l - j.1))

/-- Smoothness (`C^∞`) of the additive-layer readout `ω ↦ zetaAdd ... l ω` for every step `l`. -/
theorem contDiff_zetaAdd (P c ν : ℝ) (N m s : ℕ) (α : Fin s → ℝ) (h_t : ℝ)
    (u₀ : Fin s → Fin (N + 1) → ℝ) (l : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun ω ↦ zetaAdd P c ν N m s α h_t u₀ l ω) := by
  simpa only [← zetaInput_succ] using contDiff_zetaInput P c ν N m s α h_t u₀ (l + 1)

end RecurrentNetwork

/-! ### 4. Centered-Difference Instability vs. Upwind Stabilization at `ν = 0`, `s = 2` -/

section StabilitySeparation

/-- Initial centered-difference parameter vector `ω^{(0)} = [(w_1')ᵀ, (w_2')ᵀ]ᵀ` built from
the padded three-node centered stencil weights. -/
noncomputable def initialCenteredWeights (m : ℕ) : Fin (2 * (2 * m + 1)) → ℝ :=
  stackedWeights (centeredFirstDerivWeight m) (centeredSecondDerivWeight m)

/-- Definitional unfolding of `initialCenteredWeights`. -/
theorem initialCenteredWeights_def (m : ℕ) :
    initialCenteredWeights m =
      stackedWeights (centeredFirstDerivWeight m) (centeredSecondDerivWeight m) := rfl

@[simp]
theorem networkStencilWeight_initialCenteredWeights (P c ν : ℝ) (N m : ℕ) :
    networkStencilWeight P c ν N (initialCenteredWeights m) = centeredDiffWeight P c ν N m := by
  rw [initialCenteredWeights_def, networkStencilWeight_stackedWeights, centeredDiffWeight_def]

/-- Differentiation matrix at `initialCenteredWeights m` coincides with `centeredDiffMatrix`. -/
theorem diffMatrix_initialCenteredWeights (P c ν : ℝ) (N m : ℕ) :
    diffMatrix N m (networkStencilWeight P c ν N (initialCenteredWeights m)) =
      centeredDiffMatrix P c ν N m := by
  rw [networkStencilWeight_initialCenteredWeights, centeredDiffMatrix_def]

/-- Additivity of `multistepVectorSeq` in the initial history vector. -/
theorem multistepVectorSeq_add {ι : Type*} [Fintype ι] (s : ℕ) (α : Fin s → ℝ) (h_t : ℝ)
    (D : Matrix ι ι ℂ) (u₁ u₂ : Fin s → ι → ℂ) (n : ℕ) :
    multistepVectorSeq s α h_t D (u₁ + u₂) n =
      multistepVectorSeq s α h_t D u₁ n + multistepVectorSeq s α h_t D u₂ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < s
    · rw [multistepVectorSeq_lt α h_t D (u₁ + u₂) hn, multistepVectorSeq_lt α h_t D u₁ hn,
        multistepVectorSeq_lt α h_t D u₂ hn]
      rfl
    · rcases eq_or_ne s 0 with rfl | hs0
      · have hz : ∀ u : Fin 0 → ι → ℂ, multistepVectorSeq 0 α h_t D u n = 0 := fun u ↦ by
          rw [multistepVectorSeq_def]; simp
        rw [hz (u₁ + u₂), hz u₁, hz u₂, add_zero]
      · have hs : 1 ≤ s := Nat.pos_of_ne_zero hs0
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        have hm : s - 1 ≤ m := by omega
        rw [multistepVectorSeq_succ_of_le hs α h_t D (u₁ + u₂) hm,
          multistepVectorSeq_succ_of_le hs α h_t D u₁ hm,
          multistepVectorSeq_succ_of_le hs α h_t D u₂ hm, ih m (by omega)]
        have hsum : (∑ l : Fin s,
            (α l : ℂ) • (D *ᵥ multistepVectorSeq s α h_t D (u₁ + u₂) (m - l.1))) =
            (∑ l : Fin s, (α l : ℂ) • (D *ᵥ multistepVectorSeq s α h_t D u₁ (m - l.1))) +
              ∑ l : Fin s, (α l : ℂ) • (D *ᵥ multistepVectorSeq s α h_t D u₂ (m - l.1)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [ih (m - l.1) (by omega), Matrix.mulVec_add, smul_add]
        rw [hsum, smul_add]; abel

/-- Scalar homogeneity of `multistepVectorSeq` in the initial history vector. -/
theorem multistepVectorSeq_smul {ι : Type*} [Fintype ι] (s : ℕ) (α : Fin s → ℝ) (h_t : ℝ)
    (D : Matrix ι ι ℂ) (a : ℂ) (u₀ : Fin s → ι → ℂ) (n : ℕ) :
    multistepVectorSeq s α h_t D (fun j ↦ a • u₀ j) n =
      a • multistepVectorSeq s α h_t D u₀ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < s
    · rw [multistepVectorSeq_lt α h_t D (fun j ↦ a • u₀ j) hn,
        multistepVectorSeq_lt α h_t D u₀ hn]
    · rcases eq_or_ne s 0 with rfl | hs0
      · have hz : ∀ u : Fin 0 → ι → ℂ, multistepVectorSeq 0 α h_t D u n = 0 := fun u ↦ by
          rw [multistepVectorSeq_def]; simp
        rw [hz (fun j ↦ a • u₀ j), hz u₀, smul_zero]
      · have hs : 1 ≤ s := Nat.pos_of_ne_zero hs0
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        have hm : s - 1 ≤ m := by omega
        rw [multistepVectorSeq_succ_of_le hs α h_t D (fun j ↦ a • u₀ j) hm,
          multistepVectorSeq_succ_of_le hs α h_t D u₀ hm, ih m (by omega)]
        have hsum : (∑ l : Fin s,
            (α l : ℂ) • (D *ᵥ multistepVectorSeq s α h_t D (fun j ↦ a • u₀ j) (m - l.1))) =
            a • ∑ l : Fin s, (α l : ℂ) • (D *ᵥ multistepVectorSeq s α h_t D u₀ (m - l.1)) := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [ih (m - l.1) (by omega), Matrix.mulVec_smul, smul_comm]
        rw [hsum, smul_comm (h_t : ℂ) a, smul_add]

/-- Real-and-imaginary decomposition of a complex multistep trajectory generated by a real matrix
`D.map Complex.ofReal`. -/
theorem multistepVectorSeq_eq_real_add_I_smul_im {N : ℕ} (s : ℕ) (α : Fin s → ℝ) (h_t : ℝ)
    (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (u₀ : Fin s → Fin (N + 1) → ℂ) (n : ℕ) :
    let uRe : Fin s → Fin (N + 1) → ℝ := fun j k ↦ (u₀ j k).re
    let uIm : Fin s → Fin (N + 1) → ℝ := fun j k ↦ (u₀ j k).im
    multistepVectorSeq s α h_t (D.map Complex.ofReal) u₀ n =
      (fun k ↦ (multistepVectorSeqReal s α h_t D uRe n k : ℂ)) +
        Complex.I • (fun k ↦ (multistepVectorSeqReal s α h_t D uIm n k : ℂ)) := by
  intro uRe uIm
  have hu : u₀ = (fun j k ↦ (uRe j k : ℂ)) + (fun j ↦ Complex.I • fun k ↦ (uIm j k : ℂ)) := by
    ext j k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, uRe, uIm]
    exact (Complex.re_add_im (u₀ j k)).symm.trans (by ring)
  conv_lhs => rw [hu]
  rw [multistepVectorSeq_add, multistepVectorSeq_smul,
    ← multistepVectorSeqReal_map_ofReal s α h_t D uRe n,
    ← multistepVectorSeqReal_map_ofReal s α h_t D uIm n]

/-- Real-from-complex boundedness equivalence for real-matrix semidiscrete multistep rollouts:
boundedness for all real initial histories implies boundedness for all complex initial histories.
-/
theorem forall_real_multistepVectorSeqReal_bounded_iff_complex {N : ℕ} (s : ℕ) (α : Fin s → ℝ)
    (h_t : ℝ) (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    (∀ u₀ : Fin s → Fin (N + 1) → ℝ, ∃ C : ℝ, ∀ n : ℕ,
        ‖multistepVectorSeqReal s α h_t D u₀ n‖ ≤ C) ↔
      ∀ u₀ : Fin s → Fin (N + 1) → ℂ, ∃ C : ℝ, ∀ n : ℕ,
        ‖multistepVectorSeq s α h_t (D.map Complex.ofReal) u₀ n‖ ≤ C := by
  have hnorm_ofReal : ∀ v : Fin (N + 1) → ℝ, ‖fun k ↦ (v k : ℂ)‖ = ‖v‖ := fun v ↦ by
    simp only [Pi.norm_def, Complex.nnNorm_real]
  constructor
  · intro hreal u₀
    obtain ⟨C₁, hC₁⟩ := hreal (fun j k ↦ (u₀ j k).re)
    obtain ⟨C₂, hC₂⟩ := hreal (fun j k ↦ (u₀ j k).im)
    refine ⟨C₁ + C₂, fun n ↦ ?_⟩
    rw [multistepVectorSeq_eq_real_add_I_smul_im]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Complex.norm_I, one_mul, hnorm_ofReal, hnorm_ofReal]
    exact add_le_add (hC₁ n) (hC₂ n)
  · intro hcomp u₀
    obtain ⟨C, hC⟩ := hcomp (fun j k ↦ (u₀ j k : ℂ))
    refine ⟨C, fun n ↦ ?_⟩
    rw [← hnorm_ofReal (multistepVectorSeqReal s α h_t D u₀ n),
      multistepVectorSeqReal_map_ofReal]
    exact hC n

/-- Pure-advection AB-2 instability of the centered-difference initialization
`initialCenteredWeights m`: for every `P > 0`, `c > 0`, `N ≥ 2`, `m ≥ 1`, and every positive step
size `h_t > 0`, there exists a real kickstart history `u₀ : Fin 2 → Fin (N + 1) → ℝ` whose
recurrent network rollout `l ↦ zetaAdd P c 0 N m 2 (adamsBashforthWeight 2) h_t u₀ l
(initialCenteredWeights m)` is unbounded. -/
theorem ab2_centered_network_unbounded {P c : ℝ} (hP : 0 < P) (hc : 0 < c) {N m : ℕ}
    (hN : 2 ≤ N) (hm : 1 ≤ m) {h_t : ℝ} (hh : 0 < h_t) :
    ∃ u₀ : Fin 2 → Fin (N + 1) → ℝ, ∀ C : ℝ, ∃ l : ℕ,
      C < ‖zetaAdd P c 0 N m 2 (adamsBashforthWeight 2) h_t u₀ l
        (initialCenteredWeights m)‖ := by
  by_contra! hbd
  have hreal : ∀ u₀ : Fin 2 → Fin (N + 1) → ℝ, ∃ C : ℝ, ∀ n : ℕ,
      ‖multistepVectorSeqReal 2 (adamsBashforthWeight 2) h_t
        (centeredDiffMatrix P c 0 N m) u₀ n‖ ≤ C := by
    intro u₀
    obtain ⟨C, hC⟩ := hbd u₀
    refine ⟨max C ‖u₀‖, fun n ↦ ?_⟩
    by_cases hn : n < 2
    · rw [multistepVectorSeqReal_lt _ _ _ _ hn]
      exact (norm_le_pi_norm u₀ ⟨n, hn⟩).trans (le_max_right _ _)
    · obtain ⟨l, rfl⟩ : ∃ l, n = 2 + l := ⟨n - 2, by omega⟩
      have heq := zetaAdd_eq_multistepVectorSeqReal P c 0 N m (by decide)
        (adamsBashforthWeight 2) h_t u₀ l (initialCenteredWeights m)
      rw [diffMatrix_initialCenteredWeights] at heq
      rw [← heq]
      exact (hC l).trans (le_max_left _ _)
  have hcomp := (forall_real_multistepVectorSeqReal_bounded_iff_complex 2
    (adamsBashforthWeight 2) h_t (centeredDiffMatrix P c 0 N m)).mp hreal
  let V : Matrix.unitaryGroup (Fin (N + 1)) ℂ :=
    ⟨dftUnitaryMatrix N, dftUnitaryMatrix_mem_unitaryGroup N⟩
  have hdiag : (star (V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)) *
        (centeredDiffMatrix P c 0 N m).map Complex.ofReal *
        (V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) =
      Matrix.diagonal (fun r ↦ centeredDiffEigenvalue P c 0 N (centeredFreqRep N r)) := by
    change (dftUnitaryMatrix N)ᴴ * (centeredDiffMatrix P c 0 N m).map Complex.ofReal *
      dftUnitaryMatrix N = _
    exact centeredDiffMatrix_diagonalize P c 0 N hm
  have hstab := (multistepVectorSeq_bounded_iff_forall_mem_stabilityRegion (by decide)
    (adamsBashforthWeight 2) h_t ((centeredDiffMatrix P c 0 N m).map Complex.ofReal)
    V (fun r ↦ centeredDiffEigenvalue P c 0 N (centeredFreqRep N r)) hdiag).mp hcomp
  let r₀ : Fin (N + 1) := ⟨N / 2 + 1, by omega⟩
  have hr₀ : centeredFreqRep N r₀ = 1 := by
    simp only [centeredFreqRep_apply, r₀]
    omega
  have hmem := hstab r₀
  rw [hr₀] at hmem
  have him := (centeredDiffEigenvalue_im_pos_witness hP hc hN).2
  have hprod : (h_t : ℂ) * centeredDiffEigenvalue P c 0 N 1 =
      Complex.I * ((h_t * (centeredDiffEigenvalue P c 0 N 1).im : ℝ) : ℂ) := by
    apply Complex.ext <;> simp
  rw [hprod] at hmem
  exact not_mem_ab2_stabilityRegion_pure_imag (mul_ne_zero hh.ne' him) hmem

/-- First-order backward-difference (upwind) spatial weight vector of width `2m + 1`: `-1` at the
left neighbor `m - 1`, `+1` at the center `m`, and `0` elsewhere (`1 ≤ m`). -/
def upwindFirstDerivWeight (m : ℕ) (j : Fin (2 * m + 1)) : ℝ :=
  if m = 0 then 0 else if j.1 + 1 = m then -1 else if j.1 = m then 1 else 0

/-- Definitional unfolding of `upwindFirstDerivWeight`. -/
theorem upwindFirstDerivWeight_def (m : ℕ) (j : Fin (2 * m + 1)) :
    upwindFirstDerivWeight m j =
      if m = 0 then 0 else if j.1 + 1 = m then -1 else if j.1 = m then 1 else 0 := rfl

@[simp, grind =]
theorem upwindFirstDerivWeight_apply (m : ℕ) (j : Fin (2 * m + 1)) :
    upwindFirstDerivWeight m j =
      if m = 0 then 0 else if j.1 + 1 = m then -1 else if j.1 = m then 1 else 0 := rfl

/-- Stacked first-order upwind network parameter vector `[upwindFirstDerivWeight m; 0]`. -/
def upwindNetworkWeights (m : ℕ) : Fin (2 * (2 * m + 1)) → ℝ :=
  stackedWeights (upwindFirstDerivWeight m) 0

/-- Definitional unfolding of `upwindNetworkWeights`. -/
theorem upwindNetworkWeights_def (m : ℕ) :
    upwindNetworkWeights m = stackedWeights (upwindFirstDerivWeight m) 0 := rfl

@[simp]
theorem networkStencilWeight_upwindNetworkWeights (P c ν : ℝ) (N m : ℕ) :
    networkStencilWeight P c ν N (upwindNetworkWeights m) =
      -(c / gridSpacing P N) • upwindFirstDerivWeight m := by
  rw [upwindNetworkWeights_def, networkStencilWeight_stackedWeights, combinedStencilWeight_def]
  simp

private lemma sum_fin_upwind2 {M : Type*} [AddCommMonoid M] {m : ℕ} (hm : 1 ≤ m)
    (f : Fin (2 * m + 1) → M)
    (hf : ∀ j : Fin (2 * m + 1), j.1 + 1 ≠ m → j.1 ≠ m → f j = 0) :
    (∑ j : Fin (2 * m + 1), f j) = f ⟨m - 1, by omega⟩ + f ⟨m, by omega⟩ := by
  let leftIdx : Fin (2 * m + 1) := ⟨m - 1, by omega⟩
  let midIdx : Fin (2 * m + 1) := ⟨m, by omega⟩
  have hlm : leftIdx ≠ midIdx := by simp [Fin.ext_iff, leftIdx, midIdx]; omega
  rw [← Finset.sum_subset (Finset.subset_univ {leftIdx, midIdx}) ?_]
  · rw [Finset.sum_insert (by simp [hlm]), Finset.sum_singleton]
  · intro j _ hj
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, leftIdx, midIdx] at hj
    push Not at hj
    exact hf j (by omega) (by omega)

/-- Exact first-order consistency of `upwindNetworkWeights m` (`1 ≤ m`) on all affine functions
`p(x) = a + b x`: the local upwind convolution reproduces `-c p'(x_k) = -c b` at every node `x_k`.
-/
theorem upwindNetworkWeights_exact_affine {P : ℝ} (hP : 0 < P) (c : ℝ) (N : ℕ)
    {m : ℕ} (hm : 1 ≤ m) (k : Fin (N + 1)) (a b : ℝ) :
    ∑ j : Fin (2 * m + 1),
        networkStencilWeight P c 0 N (upwindNetworkWeights m) j *
          (a + b * localStencilNode P N m k j) = -c * b := by
  rw [networkStencilWeight_upwindNetworkWeights]
  have hm0 : m ≠ 0 := by omega
  have hL : (m - 1) + 1 = m := by omega
  have hM : ¬ m + 1 = m := by omega
  rw [sum_fin_upwind2 hm _ (fun j h1 h2 ↦ by
    simp [Pi.smul_apply, smul_eq_mul, upwindFirstDerivWeight_apply, hm0, h1, h2])]
  simp only [Pi.smul_apply, smul_eq_mul, upwindFirstDerivWeight_apply, hm0, hL, hM,
    ite_true, ite_false, localStencilNode_apply]
  have hleft : (((m - 1 : ℕ) : ℝ) - (m : ℝ)) = -1 := by
    rw [Nat.cast_sub hm, Nat.cast_one]; ring
  rw [hleft]
  have hsp : gridSpacing P N ≠ 0 := gridSpacing_ne_zero hP N
  field_simp [hsp]
  ring

/-- Exact consistency of `upwindNetworkWeights m` (`1 ≤ m`) on every polynomial of degree `≤ 1`:
the local upwind stencil reproduces `-c p'(x_k)` at every node `x_k`. -/
theorem upwindNetworkWeights_exact_poly {P : ℝ} (hP : 0 < P) (c : ℝ) (N : ℕ)
    {m : ℕ} (hm : 1 ≤ m) (k : Fin (N + 1)) {p : ℝ[X]} (hp : p.degree ≤ 1) :
    ∑ j : Fin (2 * m + 1),
        networkStencilWeight P c 0 N (upwindNetworkWeights m) j *
          p.eval (localStencilNode P N m k j) = -c * p.derivative.eval (gridNode P N k) := by
  have hnat : p.natDegree ≤ 1 := Polynomial.natDegree_le_of_degree_le hp
  have hp_eq : p = Polynomial.C (p.coeff 0) + Polynomial.C (p.coeff 1) * Polynomial.X := by
    ext i
    rcases i with _ | _ | i
    · simp
    · simp
    · simp only [Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
        Polynomial.coeff_C_mul_X, show (i + 1 + 1 : ℕ) ≠ 1 by omega, ↓reduceIte]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hderiv : p.derivative = Polynomial.C (p.coeff 1) := by
    conv_lhs => rw [hp_eq]
    simp [Polynomial.derivative_add, Polynomial.derivative_C]
  rw [hderiv, Polynomial.eval_C]
  have heval : ∀ x : ℝ, p.eval x = p.coeff 0 + p.coeff 1 * x := fun x ↦ by
    conv_lhs => rw [hp_eq]
    simp
  simp_rw [heval]
  exact upwindNetworkWeights_exact_affine hP c N hm k (p.coeff 0) (p.coeff 1)

/-- Closed-form DFT eigenvalue of the first-order upwind operator at mode `η : ℤ`. -/
theorem diffMatrixEigenvalue_upwindNetworkWeights (P c : ℝ) (N : ℕ) {m : ℕ} (hm : 1 ≤ m)
    (η : ℤ) :
    diffMatrixEigenvalue N m (networkStencilWeight P c 0 N (upwindNetworkWeights m)) η =
      ((c / gridSpacing P N : ℝ) : ℂ) *
        (Complex.exp (-((2 * Real.pi * (η : ℝ) / (N + 1 : ℝ) : ℝ) : ℂ) * Complex.I) - 1) := by
  rw [networkStencilWeight_upwindNetworkWeights, diffMatrixEigenvalue_smul,
    diffMatrixEigenvalue_def]
  have hm0 : m ≠ 0 := by omega
  have hL : (m - 1) + 1 = m := by omega
  have hM : ¬ m + 1 = m := by omega
  rw [sum_fin_upwind2 hm _ (fun j h1 h2 ↦ by
    simp [upwindFirstDerivWeight_apply, hm0, h1, h2])]
  simp only [upwindFirstDerivWeight_apply, hm0, hL, hM, ite_true, ite_false]
  have hleft : (((m - 1 : ℕ) : ℤ) - (m : ℤ)) = -1 := by omega
  have hmid : ((m : ℤ) - (m : ℤ)) = 0 := sub_self _
  rw [hleft, hmid]
  have hexp0 : Complex.exp
      (2 * Real.pi * Complex.I * ((0 : ℤ) : ℂ) * (η : ℂ) / (N + 1 : ℂ)) = 1 := by simp
  have hexp1 : 2 * Real.pi * Complex.I * ((-1 : ℤ) : ℂ) * (η : ℂ) / (N + 1 : ℂ) =
      -((2 * Real.pi * (η : ℝ) / (N + 1 : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  simp only [Complex.ofReal_neg, Complex.ofReal_one, hexp0, hexp1]
  ring

/-- Real part of the DFT eigenvalue of the first-order upwind operator at mode `η : ℤ`. -/
theorem diffMatrixEigenvalue_upwindNetworkWeights_re (P c : ℝ) (N : ℕ) {m : ℕ} (hm : 1 ≤ m)
    (η : ℤ) :
    (diffMatrixEigenvalue N m (networkStencilWeight P c 0 N (upwindNetworkWeights m)) η).re =
      -(c / gridSpacing P N) * (1 - Real.cos (2 * Real.pi * (η : ℝ) / (N + 1 : ℝ))) := by
  rw [diffMatrixEigenvalue_upwindNetworkWeights P c N hm η]
  set θ : ℝ := 2 * Real.pi * (η : ℝ) / (N + 1 : ℝ)
  have hexp : Complex.exp (-(θ : ℂ) * Complex.I) =
      (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    rw [show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    ring
  rw [hexp]
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.one_re]
  ring

private lemma cos_two_pi_mul_div_eq_one_iff (N : ℕ) (η : ℤ) :
    Real.cos (2 * Real.pi * (η : ℝ) / (N + 1 : ℝ)) = 1 ↔ (η : ZMod (N + 1)) = 0 := by
  rw [Real.cos_eq_one_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hN : (0 : ℝ) < (N + 1 : ℝ) := by positivity
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  constructor
  · rintro ⟨k, hk⟩
    have hmul : (k : ℝ) * (2 * Real.pi) * (N + 1 : ℝ) = 2 * Real.pi * (η : ℝ) := by
      rw [eq_div_iff hN.ne'] at hk; exact hk
    have hreal : (η : ℝ) = ((k * (N + 1 : ℤ) : ℤ) : ℝ) := by
      have h' : (η : ℝ) = (k : ℝ) * (N + 1 : ℝ) :=
        mul_left_cancel₀ h2pi (by linarith)
      push_cast; exact h'
    exact ⟨k, by rw [Int.cast_injective hreal]; push_cast; ring⟩
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hk' : (η : ℝ) = ((N + 1 : ℕ) : ℝ) * (k : ℝ) := by exact_mod_cast hk
    rw [hk']; push_cast; field_simp [hN.ne']

/-- The zeroth (and any `N + 1`-divisible) DFT mode of `upwindNetworkWeights m` vanishes. -/
theorem diffMatrixEigenvalue_upwindNetworkWeights_zero_mod (P c : ℝ) (N : ℕ) {m : ℕ}
    (hm : 1 ≤ m) {η : ℤ} (hη : (η : ZMod (N + 1)) = 0) :
    diffMatrixEigenvalue N m (networkStencilWeight P c 0 N (upwindNetworkWeights m)) η = 0 := by
  rw [diffMatrixEigenvalue_upwindNetworkWeights P c N hm η]
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd η (N + 1)).mp hη
  have hk' : (η : ℝ) = ((N + 1 : ℕ) : ℝ) * (k : ℝ) := by exact_mod_cast hk
  have hN : (0 : ℝ) < (N + 1 : ℝ) := by positivity
  have harg : -((2 * Real.pi * (η : ℝ) / (N + 1 : ℝ) : ℝ) : ℂ) * Complex.I =
      (-k : ℤ) * (2 * Real.pi * Complex.I) := by
    rw [hk']; push_cast; field_simp [hN.ne']
  rw [harg, Complex.exp_int_mul_two_pi_mul_I, sub_self, mul_zero]

/-- Open left half-plane characterization for `upwindNetworkWeights m` (`0 < P`, `0 < c`,
`1 ≤ m`): every nonzero DFT mode has strictly negative real part. -/
theorem diffMatrixEigenvalue_upwindNetworkWeights_re_neg_iff {P c : ℝ} (hP : 0 < P) (hc : 0 < c)
    (N : ℕ) {m : ℕ} (hm : 1 ≤ m) (η : ℤ) :
    (diffMatrixEigenvalue N m (networkStencilWeight P c 0 N (upwindNetworkWeights m)) η).re < 0 ↔
      (η : ZMod (N + 1)) ≠ 0 := by
  rw [diffMatrixEigenvalue_upwindNetworkWeights_re P c N hm η]
  have hc_sp : 0 < c / gridSpacing P N := div_pos hc (gridSpacing_pos hP N)
  constructor
  · intro hlt h0
    have hcos : Real.cos (2 * Real.pi * (η : ℝ) / (N + 1 : ℝ)) = 1 :=
      (cos_two_pi_mul_div_eq_one_iff N η).mpr h0
    rw [hcos, sub_self, mul_zero] at hlt
    exact lt_irrefl 0 hlt
  · intro hne
    have hcos_ne : Real.cos (2 * Real.pi * (η : ℝ) / (N + 1 : ℝ)) ≠ 1 := fun h1 ↦
      hne ((cos_two_pi_mul_div_eq_one_iff N η).mp h1)
    have hcos_lt : Real.cos (2 * Real.pi * (η : ℝ) / (N + 1 : ℝ)) < 1 :=
      lt_of_le_of_ne (Real.cos_le_one _) hcos_ne
    nlinarith

/-- Positive AB-2 stabilization of `upwindNetworkWeights m` at `ν = 0`: for every `P > 0`, `c > 0`,
`N ≥ 1`, and `m ≥ 1`, there exists `h_crit > 0` such that for every `h_t ∈ (0, h_crit)` and every
real kickstart history `u₀ : Fin 2 → Fin (N + 1) → ℝ`, the recurrent network rollout
`l ↦ zetaAdd P c 0 N m 2 (adamsBashforthWeight 2) h_t u₀ l (upwindNetworkWeights m)` is
uniformly bounded. -/
theorem ab2_upwind_network_stabilized {P c : ℝ} (hP : 0 < P) (hc : 0 < c) {N m : ℕ}
    (hN : 1 ≤ N) (hm : 1 ≤ m) :
    ∃ h_crit > 0, ∀ h_t ∈ Set.Ioo (0 : ℝ) h_crit, ∀ u₀ : Fin 2 → Fin (N + 1) → ℝ,
      ∃ C ≥ (0 : ℝ), ∀ l : ℕ,
        ‖zetaAdd P c 0 N m 2 (adamsBashforthWeight 2) h_t u₀ l (upwindNetworkWeights m)‖ ≤
          C := by
  let w := networkStencilWeight P c 0 N (upwindNetworkWeights m)
  let lam : Fin (N + 1) → ℂ := fun r ↦ diffMatrixEigenvalue N m w (centeredFreqRep N r)
  have hlam : ∀ r : Fin (N + 1), lam r = 0 ∨ (lam r).re < 0 := fun r ↦ by
    by_cases hz : (centeredFreqRep N r : ZMod (N + 1)) = 0
    · exact Or.inl (diffMatrixEigenvalue_upwindNetworkWeights_zero_mod P c N hm hz)
    · exact Or.inr ((diffMatrixEigenvalue_upwindNetworkWeights_re_neg_iff hP hc N hm _).mpr hz)
  have hne : ∃ r : Fin (N + 1), lam r ≠ 0 := by
    let r₀ : Fin (N + 1) := ⟨N / 2 + 1, by omega⟩
    have hr₀ : centeredFreqRep N r₀ = 1 := by
      simp only [centeredFreqRep_apply, r₀]; omega
    have hz1 : ((1 : ℤ) : ZMod (N + 1)) ≠ 0 := by
      rw [Int.cast_one, Ne, ZMod.one_eq_zero_iff]
      omega
    have hre : (lam r₀).re < 0 := by
      dsimp only [lam]; rw [hr₀]
      exact (diffMatrixEigenvalue_upwindNetworkWeights_re_neg_iff hP hc N hm 1).mpr hz1
    exact ⟨r₀, fun h0 ↦ by simp [h0] at hre⟩
  obtain ⟨⟨h_crit, hh_crit, hsub⟩, _, _, _⟩ := ab2_admissibleStepSet_critical_pos lam hlam hne
  refine ⟨h_crit, hh_crit, fun h_t hh u₀ ↦ ?_⟩
  let V : Matrix.unitaryGroup (Fin (N + 1)) ℂ :=
    ⟨dftUnitaryMatrix N, dftUnitaryMatrix_mem_unitaryGroup N⟩
  have hdiag : (star (V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)) *
        (diffMatrix N m w).map Complex.ofReal *
        (V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) = Matrix.diagonal lam :=
    dftUnitaryMatrix_diagonalize N m w
  have hreg : ∀ r : Fin (N + 1),
      (h_t : ℂ) * lam r ∈ multistepStabilityRegion 2 (adamsBashforthWeight 2) :=
    (mem_abAdmissibleStepSet_iff _ _ _ _).mp (hsub hh) |>.2
  have hcomp := (multistepVectorSeq_bounded_iff_forall_mem_stabilityRegion (by decide)
    (adamsBashforthWeight 2) h_t ((diffMatrix N m w).map Complex.ofReal) V lam hdiag).mpr hreg
  have hreal := (forall_real_multistepVectorSeqReal_bounded_iff_complex 2
    (adamsBashforthWeight 2) h_t (diffMatrix N m w)).mpr hcomp u₀
  obtain ⟨C, hC⟩ := hreal
  refine ⟨max C 0, le_max_right _ _, fun l ↦ ?_⟩
  rw [zetaAdd_eq_multistepVectorSeqReal P c 0 N m (by decide) (adamsBashforthWeight 2) h_t u₀ l]
  exact (hC (2 + l)).trans (le_max_left _ _)

/-- Headline stability separation theorem at pure advection (`ν = 0`, `s = 2`):
1. The second-order centered-difference network weights `initialCenteredWeights m` fail linear
   stability for every `h_t > 0`, yielding an unbounded real rollout.
2. The first-order upwind network weights `upwindNetworkWeights m` reproduce `-c p'(x_k)`
   exactly on every affine function, place every nonzero DFT mode in the open left half-plane,
   and yield uniformly bounded recurrent rollouts on a non-empty step-size interval `(0, h_crit)`.
-/
theorem ab2_advection_network_stabilization_separation {P c : ℝ} (hP : 0 < P) (hc : 0 < c)
    {N m : ℕ} (hN : 2 ≤ N) (hm : 1 ≤ m) :
    (∀ h_t > 0, ∃ u₀ : Fin 2 → Fin (N + 1) → ℝ, ∀ C : ℝ, ∃ l : ℕ,
      C < ‖zetaAdd P c 0 N m 2 (adamsBashforthWeight 2) h_t u₀ l
        (initialCenteredWeights m)‖) ∧
    (∀ (k : Fin (N + 1)) (a b : ℝ),
      ∑ j : Fin (2 * m + 1),
          networkStencilWeight P c 0 N (upwindNetworkWeights m) j *
            (a + b * localStencilNode P N m k j) = -c * b) ∧
    (∀ η : ℤ,
      ((η : ZMod (N + 1)) = 0 →
        diffMatrixEigenvalue N m (networkStencilWeight P c 0 N (upwindNetworkWeights m)) η = 0) ∧
      ((η : ZMod (N + 1)) ≠ 0 →
        (diffMatrixEigenvalue N m
          (networkStencilWeight P c 0 N (upwindNetworkWeights m)) η).re < 0)) ∧
    (∃ h_crit > 0, ∀ h_t ∈ Set.Ioo (0 : ℝ) h_crit, ∀ u₀ : Fin 2 → Fin (N + 1) → ℝ,
      ∃ C ≥ (0 : ℝ), ∀ l : ℕ,
        ‖zetaAdd P c 0 N m 2 (adamsBashforthWeight 2) h_t u₀ l (upwindNetworkWeights m)‖ ≤
          C) := by
  refine ⟨fun h_t hh ↦ ab2_centered_network_unbounded hP hc hN hm hh, ?_, ?_, ?_⟩
  · intro k a b; exact upwindNetworkWeights_exact_affine hP c N hm k a b
  · intro η
    exact ⟨fun hz ↦ diffMatrixEigenvalue_upwindNetworkWeights_zero_mod P c N hm hz,
      fun hne ↦ (diffMatrixEigenvalue_upwindNetworkWeights_re_neg_iff hP hc N hm η).mpr hne⟩
  · exact ab2_upwind_network_stabilized hP hc (by omega) hm

end StabilitySeparation

end Papers.arxiv_2503_19036
