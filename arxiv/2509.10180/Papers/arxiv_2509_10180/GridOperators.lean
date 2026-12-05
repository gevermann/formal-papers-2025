module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danni Zhang, Dongling Wang, "Convergence to
   equilibrium for fully discretizations of nonlocal Cahn-Hilliard equation", arXiv:2509.10180
   (v1), https://arxiv.org/abs/2509.10180. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Spatial Staggered-Grid Finite Difference Operators and Periodic Convolution

This module formalizes Section 2 of Zhang and Wang (`arXiv:2509.10180`), developing the
two-dimensional staggered periodic finite-difference discretization, discrete inner products and
norms, summation-by-parts identities, the discrete inverse Laplacian $(-\Delta_h)^{-1}$ on the
zero-mean periodic grid space $\mathcal{M}_h^0$, and discrete periodic convolution bounds.

## Main declarations

- `gridStep`, `CellGrid`, `EdgeXGrid`, `EdgeYGrid`, `VertexGrid`, `GhostCellGrid`,
  `IsPeriodicGhostCell`, `periodicGhostEquiv`, `restrictVertex`, `oneCellGrid`: staggered
  periodic grid spaces and the linear equivalence with ghost-padded periodic grids.
- `gradX`, `gradY`, `diffX`, `diffY`, `divH`, `laplacianH`: center-to-edge and edge-to-center
  staggered finite-difference operators.
- `cellInner`, `edgeXInner`, `edgeYInner`, `gradInner`, `summation_by_parts_grad`,
  `summation_by_parts_laplacian`: discrete inner products and Proposition 2.1.
- `l2Norm`, `l4Norm`, `h1SemiNorm`, `zeroMeanSubspace`, `negLaplacianEquiv`, `invNegLaplacian`,
  `hMinus1Norm`: discrete norms, well-posedness of $(-\Delta_h)^{-1}$ on $\mathcal{M}_h^0$, and
  the $H_h^{-1}$ norm.
- `gridConv`, `convOne`, `IsEvenVertex`, `gridConv_inner_symm`, `abs_cellInner_gridConv_le`,
  `neg_two_mul_gridStep_sq_cellInner_gridConv_laplacianH_le`: discrete periodic convolution and
  Lemmas 2.1 and 2.2.

## Source correspondence

- Section 2.1, Eq. (2.1)–(2.5), Figure 1, Proposition 2.1 (`NCHV3.tex`, lines 191–281).
- Section 2.2, Eq. (2.6)–(2.8), Lemma 2.1, Lemma 2.2 (`NCHV3.tex`, lines 284–335).
-/

public section

namespace Papers.arxiv_2509_10180

noncomputable section

open scoped BigOperators ContDiff

/-! ### Section 2.1: Staggered Periodic Grid Spaces -/

/-- Uniform spatial mesh size $h = L / N$ on $\Omega = (0, L) \times (0, L)$. -/
def gridStep (L : ℝ) (N : ℕ) : ℝ := L / (N : ℝ)

theorem gridStep_def (L : ℝ) (N : ℕ) : gridStep L N = L / (N : ℝ) := by delta gridStep; rfl

theorem gridStep_pos {L : ℝ} (hL : 0 < L) (N : ℕ) [NeZero N] : 0 < gridStep L N := by
  rw [gridStep_def]; exact div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))

theorem gridStep_ne_zero {L : ℝ} (hL : 0 < L) (N : ℕ) [NeZero N] : gridStep L N ≠ 0 :=
  (gridStep_pos hL N).ne'

theorem mul_gridStep_sq (L : ℝ) (N : ℕ) [NeZero N] : (N : ℝ) ^ 2 * gridStep L N ^ 2 = L ^ 2 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [gridStep_def]
  field_simp [hN]

/-- Cell-centered periodic grid functions $\mathcal{C}_{N \times N}^{per}$ on
$((i - 1/2)h, (j - 1/2)h)$. -/
abbrev CellGrid (N : ℕ) : Type := ZMod N × ZMod N → ℝ

/-- East-west edge-centered periodic grid functions $\mathcal{E}_{N \times N}^{x, per}$ on
$(i h, (j - 1/2)h)$. -/
abbrev EdgeXGrid (N : ℕ) : Type := ZMod N × ZMod N → ℝ

/-- North-south edge-centered periodic grid functions $\mathcal{E}_{N \times N}^{y, per}$ on
$((i - 1/2)h, j h)$. -/
abbrev EdgeYGrid (N : ℕ) : Type := ZMod N × ZMod N → ℝ

/-- Vertex-centered periodic grid functions $V_{N \times N}^{per}$ on $(i h, j h)$. -/
abbrev VertexGrid (N : ℕ) : Type := ZMod N × ZMod N → ℝ

/-- Ghost-padded cell-centered grid functions $\mathcal{C}_{\bar{N} \times \bar{N}}$ indexed by
$\{0, 1, \dots, N + 1\}^2$. -/
abbrev GhostCellGrid (N : ℕ) : Type := Fin (N + 2) → Fin (N + 2) → ℝ

/-- Periodic boundary conditions Eq. (2.2) defining $\mathcal{C}_{\bar{N} \times \bar{N}}^{per}$. -/
def IsPeriodicGhostCell {N : ℕ} (φ : GhostCellGrid N) : Prop :=
  (∀ j : Fin (N + 2), φ ⟨N, by omega⟩ j = φ ⟨0, by omega⟩ j) ∧
  (∀ j : Fin (N + 2), φ ⟨N + 1, by omega⟩ j = φ ⟨1, by omega⟩ j) ∧
  (∀ i : Fin (N + 2), φ i ⟨N, by omega⟩ = φ i ⟨0, by omega⟩) ∧
  (∀ i : Fin (N + 2), φ i ⟨N + 1, by omega⟩ = φ i ⟨1, by omega⟩)

@[simp]
theorem isPeriodicGhostCell_iff {N : ℕ} (φ : GhostCellGrid N) :
    IsPeriodicGhostCell φ ↔
      (∀ j : Fin (N + 2), φ ⟨N, by omega⟩ j = φ ⟨0, by omega⟩ j) ∧
      (∀ j : Fin (N + 2), φ ⟨N + 1, by omega⟩ j = φ ⟨1, by omega⟩ j) ∧
      (∀ i : Fin (N + 2), φ i ⟨N, by omega⟩ = φ i ⟨0, by omega⟩) ∧
      (∀ i : Fin (N + 2), φ i ⟨N + 1, by omega⟩ = φ i ⟨1, by omega⟩) := by
  delta IsPeriodicGhostCell; exact Iff.rfl

/-- Submodule $\mathcal{C}_{\bar{N} \times \bar{N}}^{per} \subseteq \mathcal{C}_{\bar{N} \times
\bar{N}}$ of ghost-padded periodic cell-centered grid functions. -/
def periodicGhostSubmodule (N : ℕ) : Submodule ℝ (GhostCellGrid N) where
  carrier := {φ | IsPeriodicGhostCell φ}
  add_mem' {φ ψ} hφ hψ := by
    rw [Set.mem_ofPred_eq, isPeriodicGhostCell_iff] at hφ hψ ⊢
    refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩ <;>
      simp [hφ.1, hψ.1, hφ.2.1, hψ.2.1, hφ.2.2.1, hψ.2.2.1, hφ.2.2.2, hψ.2.2.2]
  zero_mem' := by
    rw [Set.mem_ofPred_eq, isPeriodicGhostCell_iff]
    exact ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
  smul_mem' c {φ} hφ := by
    rw [Set.mem_ofPred_eq, isPeriodicGhostCell_iff] at hφ ⊢
    refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩ <;>
      simp [hφ.1, hφ.2.1, hφ.2.2.1, hφ.2.2.2]

@[simp]
theorem mem_periodicGhostSubmodule_iff {N : ℕ} {φ : GhostCellGrid N} :
    φ ∈ periodicGhostSubmodule N ↔ IsPeriodicGhostCell φ := by
  delta periodicGhostSubmodule; exact Iff.rfl

private def ghostToZMod {N : ℕ} (i : Fin (N + 2)) : ZMod N := ((i.val : ℤ) - 1 : ZMod N)

private def zModToGhost {N : ℕ} [NeZero N] (a : ZMod N) : Fin (N + 2) :=
  ⟨a.val + 1, by have := a.val_lt; omega⟩

private lemma zMod_neg_one_val (N : ℕ) [NeZero N] : (-1 : ZMod N).val = N - 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  exact ZMod.val_neg_one n

private lemma ghostToZMod_zero (N : ℕ) :
    ghostToZMod (⟨0, by omega⟩ : Fin (N + 2)) = (-1 : ZMod N) := by
  simp [ghostToZMod]

private lemma ghostToZMod_N (N : ℕ) :
    ghostToZMod (⟨N, by omega⟩ : Fin (N + 2)) = (-1 : ZMod N) := by
  simp [ghostToZMod]

private lemma ghostToZMod_one (N : ℕ) :
    ghostToZMod (⟨1, by omega⟩ : Fin (N + 2)) = 0 := by
  simp [ghostToZMod]

private lemma ghostToZMod_N_add_one (N : ℕ) :
    ghostToZMod (⟨N + 1, by omega⟩ : Fin (N + 2)) = 0 := by
  unfold ghostToZMod
  push_cast
  simp

private lemma ghostToZMod_zModToGhost {N : ℕ} [NeZero N] (a : ZMod N) :
    ghostToZMod (zModToGhost a) = a := by
  simp [ghostToZMod, zModToGhost]

private lemma ghost_idx_eq {N : ℕ} [NeZero N] {φ : GhostCellGrid N}
    (h0 : ∀ j, φ ⟨N, by omega⟩ j = φ ⟨0, by omega⟩ j)
    (h1 : ∀ j, φ ⟨N + 1, by omega⟩ j = φ ⟨1, by omega⟩ j) (i : Fin (N + 2)) :
    φ (zModToGhost (ghostToZMod i)) = φ i := by
  have hN : 0 < N := NeZero.pos N
  have hiLt : i.val < N + 2 := i.isLt
  by_cases hi0 : i.val = 0
  · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
    have hgi : ghostToZMod i = (-1 : ZMod N) := hi_eq ▸ ghostToZMod_zero N
    have hidx : zModToGhost (ghostToZMod i) = ⟨N, by omega⟩ := by
      ext; simp [zModToGhost, hgi, zMod_neg_one_val N]; omega
    funext j
    calc
      φ (zModToGhost (ghostToZMod i)) j = φ ⟨N, by omega⟩ j := congrFun (congrArg φ hidx) j
      _ = φ ⟨0, by omega⟩ j := h0 j
      _ = φ i j := congrFun (congrArg φ hi_eq.symm) j
  · by_cases hiN1 : i.val = N + 1
    · have hi_eq : i = ⟨N + 1, by omega⟩ := Fin.ext hiN1
      have hgi : ghostToZMod i = 0 := hi_eq ▸ ghostToZMod_N_add_one N
      have hidx : zModToGhost (ghostToZMod i) = ⟨1, by omega⟩ := by
        ext; simp [zModToGhost, hgi]
      funext j
      calc
        φ (zModToGhost (ghostToZMod i)) j = φ ⟨1, by omega⟩ j := congrFun (congrArg φ hidx) j
        _ = φ ⟨N + 1, by omega⟩ j := (h1 j).symm
        _ = φ i j := congrFun (congrArg φ hi_eq.symm) j
    · have hgi : ghostToZMod i = ((i.val - 1 : ℕ) : ZMod N) := by
        unfold ghostToZMod
        push_cast [Nat.cast_sub (by omega : 1 ≤ i.val)]
        rfl
      have hidx : zModToGhost (ghostToZMod i) = i := by
        ext; simp [zModToGhost, hgi, ZMod.val_natCast_of_lt (by omega : i.val - 1 < N)]; omega
      rw [hidx]

/-- Linear equivalence between periodic cell-centered grid functions `CellGrid N` and
ghost-padded periodic grid functions `periodicGhostSubmodule N`
corresponding to $\mathcal{C}_{\bar{N} \times \bar{N}}^{per}$ in Eq. (2.2). -/
def periodicGhostEquiv (N : ℕ) [NeZero N] :
    CellGrid N ≃ₗ[ℝ] periodicGhostSubmodule N where
  toFun u :=
    ⟨fun i j ↦ u (ghostToZMod i, ghostToZMod j), by
      rw [mem_periodicGhostSubmodule_iff, isPeriodicGhostCell_iff]
      refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩ <;>
        simp only [ghostToZMod_N, ghostToZMod_zero, ghostToZMod_N_add_one, ghostToZMod_one]⟩
  invFun φ p := φ.1 (zModToGhost p.1) (zModToGhost p.2)
  left_inv u := by funext p; simp [ghostToZMod_zModToGhost]
  right_inv φ := by
    ext i j
    simp only
    have hrow := congrFun (ghost_idx_eq φ.2.1 φ.2.2.1 i) (zModToGhost (ghostToZMod j))
    have hcol := congrFun
      (ghost_idx_eq (φ := fun b a ↦ φ.1 a b) (fun k ↦ φ.2.2.2.1 k) (fun k ↦ φ.2.2.2.2 k) j) i
    exact hrow.trans hcol
  map_add' u v := by ext i j; rfl
  map_smul' c u := by ext i j; rfl

@[simp]
theorem periodicGhostEquiv_apply_val {N : ℕ} [NeZero N] (u : CellGrid N) (i j : Fin (N + 2)) :
    (periodicGhostEquiv N u).1 i j =
      u (((i.val : ℤ) - 1 : ZMod N), ((j.val : ℤ) - 1 : ZMod N)) := by
  delta periodicGhostEquiv ghostToZMod; rfl

@[simp]
theorem periodicGhostEquiv_symm_apply {N : ℕ} [NeZero N]
    (φ : periodicGhostSubmodule N) (p : ZMod N × ZMod N) :
    (periodicGhostEquiv N).symm φ p =
      φ.1 ⟨p.1.val + 1, by have := p.1.val_lt; omega⟩
        ⟨p.2.val + 1, by have := p.2.val_lt; omega⟩ := by
  delta periodicGhostEquiv zModToGhost; rfl

/-- Vertex-centered grid restriction $f_{i+1/2, j+1/2} := \mathrm{f}(i h, j h)$ onto
$V_{N \times N}^{per}$ (Lemma 2.2). -/
def restrictVertex (L : ℝ) (N : ℕ) (f : ℝ × ℝ → ℝ) : VertexGrid N :=
  fun p ↦ f ((p.1.val : ℝ) * gridStep L N, (p.2.val : ℝ) * gridStep L N)

@[simp]
theorem restrictVertex_apply (L : ℝ) (N : ℕ) (f : ℝ × ℝ → ℝ) (p : ZMod N × ZMod N) :
    restrictVertex L N f p = f ((p.1.val : ℝ) * gridStep L N, (p.2.val : ℝ) * gridStep L N) := by
  delta restrictVertex; rfl

theorem restrictVertex_def (L : ℝ) (N : ℕ) (f : ℝ × ℝ → ℝ) :
    restrictVertex L N f =
      fun p ↦ f ((p.1.val : ℝ) * gridStep L N, (p.2.val : ℝ) * gridStep L N) := by
  funext p; exact restrictVertex_apply L N f p

/-- Constant unit cell-centered grid function $\mathbf{1} \in \mathcal{C}_{N \times N}^{per}$. -/
def oneCellGrid (N : ℕ) : CellGrid N := fun _ ↦ 1

@[simp]
theorem oneCellGrid_apply (N : ℕ) (p : ZMod N × ZMod N) : oneCellGrid N p = 1 := by
  delta oneCellGrid; rfl

theorem oneCellGrid_def (N : ℕ) : oneCellGrid N = fun _ ↦ (1 : ℝ) := by
  funext p; exact oneCellGrid_apply N p

/-! ### Section 2.1: Staggered Finite-Difference Operators and Summation by Parts -/

/-- Center-to-edge forward difference operator $D_x$. -/
def gradX (L : ℝ) {N : ℕ} (φ : CellGrid N) : EdgeXGrid N :=
  fun p ↦ (φ (p.1 + 1, p.2) - φ p) / gridStep L N

@[simp]
theorem gradX_apply (L : ℝ) {N : ℕ} (φ : CellGrid N) (p : ZMod N × ZMod N) :
    gradX L φ p = (φ (p.1 + 1, p.2) - φ p) / gridStep L N := by
  delta gradX; rfl

theorem gradX_def (L : ℝ) {N : ℕ} (φ : CellGrid N) :
    gradX L φ = fun p ↦ (φ (p.1 + 1, p.2) - φ p) / gridStep L N := by
  funext p; exact gradX_apply L φ p

/-- Center-to-edge forward difference operator $D_y$. -/
def gradY (L : ℝ) {N : ℕ} (φ : CellGrid N) : EdgeYGrid N :=
  fun p ↦ (φ (p.1, p.2 + 1) - φ p) / gridStep L N

@[simp]
theorem gradY_apply (L : ℝ) {N : ℕ} (φ : CellGrid N) (p : ZMod N × ZMod N) :
    gradY L φ p = (φ (p.1, p.2 + 1) - φ p) / gridStep L N := by
  delta gradY; rfl

theorem gradY_def (L : ℝ) {N : ℕ} (φ : CellGrid N) :
    gradY L φ = fun p ↦ (φ (p.1, p.2 + 1) - φ p) / gridStep L N := by
  funext p; exact gradY_apply L φ p

/-- Edge-to-center backward difference operator $d_x$. -/
def diffX (L : ℝ) {N : ℕ} (f : EdgeXGrid N) : CellGrid N :=
  fun p ↦ (f p - f (p.1 - 1, p.2)) / gridStep L N

@[simp]
theorem diffX_apply (L : ℝ) {N : ℕ} (f : EdgeXGrid N) (p : ZMod N × ZMod N) :
    diffX L f p = (f p - f (p.1 - 1, p.2)) / gridStep L N := by
  delta diffX; rfl

theorem diffX_def (L : ℝ) {N : ℕ} (f : EdgeXGrid N) :
    diffX L f = fun p ↦ (f p - f (p.1 - 1, p.2)) / gridStep L N := by
  funext p; exact diffX_apply L f p

/-- Edge-to-center backward difference operator $d_y$. -/
def diffY (L : ℝ) {N : ℕ} (f : EdgeYGrid N) : CellGrid N :=
  fun p ↦ (f p - f (p.1, p.2 - 1)) / gridStep L N

@[simp]
theorem diffY_apply (L : ℝ) {N : ℕ} (f : EdgeYGrid N) (p : ZMod N × ZMod N) :
    diffY L f p = (f p - f (p.1, p.2 - 1)) / gridStep L N := by
  delta diffY; rfl

theorem diffY_def (L : ℝ) {N : ℕ} (f : EdgeYGrid N) :
    diffY L f = fun p ↦ (f p - f (p.1, p.2 - 1)) / gridStep L N := by
  funext p; exact diffY_apply L f p

/-- Discrete divergence operator $\nabla_h \cdot (f^x, f^y)^T := d_x f^x + d_y f^y$. -/
def divH (L : ℝ) {N : ℕ} (fx : EdgeXGrid N) (fy : EdgeYGrid N) : CellGrid N :=
  fun p ↦ diffX L fx p + diffY L fy p

@[simp]
theorem divH_apply (L : ℝ) {N : ℕ} (fx : EdgeXGrid N) (fy : EdgeYGrid N) (p : ZMod N × ZMod N) :
    divH L fx fy p = diffX L fx p + diffY L fy p := by
  delta divH; rfl

theorem divH_def (L : ℝ) {N : ℕ} (fx : EdgeXGrid N) (fy : EdgeYGrid N) :
    divH L fx fy = fun p ↦ diffX L fx p + diffY L fy p := by
  funext p; exact divH_apply L fx fy p

/-- Discrete five-point Laplacian $\Delta_h \phi := \nabla_h \cdot (\nabla_h \phi)$. -/
def laplacianH (L : ℝ) {N : ℕ} (φ : CellGrid N) : CellGrid N :=
  divH L (gradX L φ) (gradY L φ)

@[simp]
theorem laplacianH_apply (L : ℝ) {N : ℕ} (φ : CellGrid N) (p : ZMod N × ZMod N) :
    laplacianH L φ p = diffX L (gradX L φ) p + diffY L (gradY L φ) p := by
  delta laplacianH; rw [divH_apply]

theorem laplacianH_def (L : ℝ) {N : ℕ} (φ : CellGrid N) :
    laplacianH L φ = divH L (gradX L φ) (gradY L φ) := by
  funext p; exact laplacianH_apply L φ p

theorem laplacianH_apply_eq (L : ℝ) {N : ℕ} (φ : CellGrid N) (p : ZMod N × ZMod N) :
    laplacianH L φ p =
      (φ (p.1 + 1, p.2) + φ (p.1 - 1, p.2) + φ (p.1, p.2 + 1) + φ (p.1, p.2 - 1) - 4 * φ p) /
        gridStep L N ^ 2 := by
  simp only [laplacianH_apply, diffX_apply, diffY_apply, gradX_apply, gradY_apply, sub_add_cancel]
  ring

@[simp]
theorem gradX_zero (L : ℝ) (N : ℕ) : gradX L (0 : CellGrid N) = 0 := by funext p; simp

@[simp]
theorem gradY_zero (L : ℝ) (N : ℕ) : gradY L (0 : CellGrid N) = 0 := by funext p; simp

@[simp]
theorem gradX_oneCellGrid (L : ℝ) (N : ℕ) : gradX L (oneCellGrid N) = 0 := by funext p; simp

@[simp]
theorem gradY_oneCellGrid (L : ℝ) (N : ℕ) : gradY L (oneCellGrid N) = 0 := by funext p; simp

theorem gradX_add (L : ℝ) {N : ℕ} (φ ψ : CellGrid N) :
    gradX L (φ + ψ) = gradX L φ + gradX L ψ := by funext p; simp [sub_div]; ring

theorem gradY_add (L : ℝ) {N : ℕ} (φ ψ : CellGrid N) :
    gradY L (φ + ψ) = gradY L φ + gradY L ψ := by funext p; simp [sub_div]; ring

theorem gradX_smul (L : ℝ) {N : ℕ} (c : ℝ) (φ : CellGrid N) :
    gradX L (c • φ) = c • gradX L φ := by funext p; simp [sub_div]; ring

theorem gradY_smul (L : ℝ) {N : ℕ} (c : ℝ) (φ : CellGrid N) :
    gradY L (c • φ) = c • gradY L φ := by funext p; simp [sub_div]; ring

@[simp]
theorem laplacianH_zero (L : ℝ) (N : ℕ) : laplacianH L (0 : CellGrid N) = 0 := by funext p; simp

theorem laplacianH_add (L : ℝ) {N : ℕ} (φ ψ : CellGrid N) :
    laplacianH L (φ + ψ) = laplacianH L φ + laplacianH L ψ := by funext p; simp [sub_div]; ring

theorem laplacianH_sub (L : ℝ) {N : ℕ} (φ ψ : CellGrid N) :
    laplacianH L (φ - ψ) = laplacianH L φ - laplacianH L ψ := by funext p; simp [sub_div]; ring

theorem laplacianH_neg (L : ℝ) {N : ℕ} (φ : CellGrid N) :
    laplacianH L (-φ) = -laplacianH L φ := by funext p; simp [sub_div]; ring

theorem laplacianH_smul (L : ℝ) {N : ℕ} (c : ℝ) (φ : CellGrid N) :
    laplacianH L (c • φ) = c • laplacianH L φ := by funext p; simp [sub_div]; ring

/-! ### Section 2.1: Discrete Inner Products and Summation by Parts (Proposition 2.1) -/

/-- Cell-centered discrete inner product $(\phi \| \psi) = \sum_{i,j} \phi_{i,j} \psi_{i,j}$. -/
def cellInner {N : ℕ} [NeZero N] (φ ψ : CellGrid N) : ℝ :=
  ∑ p : ZMod N × ZMod N, φ p * ψ p

theorem cellInner_def {N : ℕ} [NeZero N] (φ ψ : CellGrid N) :
    cellInner φ ψ = ∑ p : ZMod N × ZMod N, φ p * ψ p := by delta cellInner; rfl

/-- East-west edge-centered inner product $[f \| g]_x$ in Eq. (2.4). -/
def edgeXInner {N : ℕ} [NeZero N] (f g : EdgeXGrid N) : ℝ :=
  (1 / 2 : ℝ) * ∑ p : ZMod N × ZMod N, (f p * g p + f (p.1 - 1, p.2) * g (p.1 - 1, p.2))

/-- North-south edge-centered inner product $[f \| g]_y$ in Eq. (2.4). -/
def edgeYInner {N : ℕ} [NeZero N] (f g : EdgeYGrid N) : ℝ :=
  (1 / 2 : ℝ) * ∑ p : ZMod N × ZMod N, (f p * g p + f (p.1, p.2 - 1) * g (p.1, p.2 - 1))

/-- Discrete gradient inner product $(\nabla_h \phi \| \nabla_h \psi)$ in Eq. (2.4). -/
def gradInner (L : ℝ) {N : ℕ} [NeZero N] (φ ψ : CellGrid N) : ℝ :=
  edgeXInner (gradX L φ) (gradX L ψ) + edgeYInner (gradY L φ) (gradY L ψ)

theorem gradInner_def (L : ℝ) {N : ℕ} [NeZero N] (φ ψ : CellGrid N) :
    gradInner L φ ψ = edgeXInner (gradX L φ) (gradX L ψ) + edgeYInner (gradY L φ) (gradY L ψ) := by
  delta gradInner; rfl

theorem edgeXInner_eq_sum {N : ℕ} [NeZero N] (f g : EdgeXGrid N) :
    edgeXInner f g = ∑ p : ZMod N × ZMod N, f p * g p := by
  let e : (ZMod N × ZMod N) ≃ (ZMod N × ZMod N) :=
    Equiv.prodCongr (Equiv.subRight (1 : ZMod N)) (Equiv.refl (ZMod N))
  have hshift :
      ∑ p : ZMod N × ZMod N, f (p.1 - 1, p.2) * g (p.1 - 1, p.2) =
        ∑ p : ZMod N × ZMod N, f p * g p :=
    Equiv.sum_comp e (fun p ↦ f p * g p)
  delta edgeXInner
  simp only [Finset.sum_add_distrib, hshift]
  ring

theorem edgeYInner_eq_sum {N : ℕ} [NeZero N] (f g : EdgeYGrid N) :
    edgeYInner f g = ∑ p : ZMod N × ZMod N, f p * g p := by
  let e : (ZMod N × ZMod N) ≃ (ZMod N × ZMod N) :=
    Equiv.prodCongr (Equiv.refl (ZMod N)) (Equiv.subRight (1 : ZMod N))
  have hshift :
      ∑ p : ZMod N × ZMod N, f (p.1, p.2 - 1) * g (p.1, p.2 - 1) =
        ∑ p : ZMod N × ZMod N, f p * g p :=
    Equiv.sum_comp e (fun p ↦ f p * g p)
  delta edgeYInner
  simp only [Finset.sum_add_distrib, hshift]
  ring

theorem cellInner_comm {N : ℕ} [NeZero N] (φ ψ : CellGrid N) : cellInner φ ψ = cellInner ψ φ := by
  simp only [cellInner_def]
  exact Finset.sum_congr rfl fun p _ ↦ mul_comm _ _

theorem cellInner_self_nonneg {N : ℕ} [NeZero N] (φ : CellGrid N) : 0 ≤ cellInner φ φ := by
  rw [cellInner_def]; exact Finset.sum_nonneg fun p _ ↦ mul_self_nonneg (φ p)

theorem cellInner_add_left {N : ℕ} [NeZero N] (φ₁ φ₂ ψ : CellGrid N) :
    cellInner (φ₁ + φ₂) ψ = cellInner φ₁ ψ + cellInner φ₂ ψ := by
  simp only [cellInner_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem cellInner_add_right {N : ℕ} [NeZero N] (φ ψ₁ ψ₂ : CellGrid N) :
    cellInner φ (ψ₁ + ψ₂) = cellInner φ ψ₁ + cellInner φ ψ₂ := by
  simp only [cellInner_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem cellInner_smul_left {N : ℕ} [NeZero N] (c : ℝ) (φ ψ : CellGrid N) :
    cellInner (c • φ) ψ = c * cellInner φ ψ := by
  simp only [cellInner_def, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem cellInner_smul_right {N : ℕ} [NeZero N] (c : ℝ) (φ ψ : CellGrid N) :
    cellInner φ (c • ψ) = c * cellInner φ ψ := by
  rw [cellInner_comm, cellInner_smul_left, cellInner_comm]

theorem cellInner_neg_left {N : ℕ} [NeZero N] (φ ψ : CellGrid N) :
    cellInner (-φ) ψ = -cellInner φ ψ := by
  simp only [cellInner_def, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

theorem cellInner_neg_right {N : ℕ} [NeZero N] (φ ψ : CellGrid N) :
    cellInner φ (-ψ) = -cellInner φ ψ := by
  rw [cellInner_comm, cellInner_neg_left, cellInner_comm]

theorem gradInner_comm (L : ℝ) {N : ℕ} [NeZero N] (φ ψ : CellGrid N) :
    gradInner L φ ψ = gradInner L ψ φ := by
  simp only [gradInner_def, edgeXInner_eq_sum, edgeYInner_eq_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun p _ ↦ mul_comm _ _

theorem gradInner_self_nonneg (L : ℝ) {N : ℕ} [NeZero N] (φ : CellGrid N) :
    0 ≤ gradInner L φ φ := by
  simp only [gradInner_def, edgeXInner_eq_sum, edgeYInner_eq_sum]
  exact add_nonneg (Finset.sum_nonneg fun p _ ↦ mul_self_nonneg _)
    (Finset.sum_nonneg fun p _ ↦ mul_self_nonneg _)

private lemma sum_gradX_mul_eq_neg_sum_diffX (L : ℝ) {N : ℕ} [NeZero N] (φ ψ : CellGrid N) :
    ∑ p : ZMod N × ZMod N, gradX L φ p * gradX L ψ p =
      -∑ p : ZMod N × ZMod N, φ p * diffX L (gradX L ψ) p := by
  let e : (ZMod N × ZMod N) ≃ (ZMod N × ZMod N) :=
    Equiv.prodCongr (Equiv.addRight (1 : ZMod N)) (Equiv.refl (ZMod N))
  have hshift :
      ∑ p : ZMod N × ZMod N, φ (p.1 + 1, p.2) * (gradX L ψ p / gridStep L N) =
        ∑ p : ZMod N × ZMod N, φ p * (gradX L ψ (p.1 - 1, p.2) / gridStep L N) := by
    refine (Finset.sum_congr rfl fun p _ ↦ ?_).trans
      (Equiv.sum_comp e (fun p ↦ φ p * (gradX L ψ (p.1 - 1, p.2) / gridStep L N)))
    simp [e, Prod.map]
  have hsplit :
      ∑ p : ZMod N × ZMod N, gradX L φ p * gradX L ψ p =
        (∑ p : ZMod N × ZMod N, φ (p.1 + 1, p.2) * (gradX L ψ p / gridStep L N)) -
          ∑ p : ZMod N × ZMod N, φ p * (gradX L ψ p / gridStep L N) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [gradX_apply]; ring
  rw [hsplit, hshift, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [diffX_apply]; ring

private lemma sum_gradY_mul_eq_neg_sum_diffY (L : ℝ) {N : ℕ} [NeZero N] (φ ψ : CellGrid N) :
    ∑ p : ZMod N × ZMod N, gradY L φ p * gradY L ψ p =
      -∑ p : ZMod N × ZMod N, φ p * diffY L (gradY L ψ) p := by
  let e : (ZMod N × ZMod N) ≃ (ZMod N × ZMod N) :=
    Equiv.prodCongr (Equiv.refl (ZMod N)) (Equiv.addRight (1 : ZMod N))
  have hshift :
      ∑ p : ZMod N × ZMod N, φ (p.1, p.2 + 1) * (gradY L ψ p / gridStep L N) =
        ∑ p : ZMod N × ZMod N, φ p * (gradY L ψ (p.1, p.2 - 1) / gridStep L N) := by
    refine (Finset.sum_congr rfl fun p _ ↦ ?_).trans
      (Equiv.sum_comp e (fun p ↦ φ p * (gradY L ψ (p.1, p.2 - 1) / gridStep L N)))
    simp [e, Prod.map]
  have hsplit :
      ∑ p : ZMod N × ZMod N, gradY L φ p * gradY L ψ p =
        (∑ p : ZMod N × ZMod N, φ (p.1, p.2 + 1) * (gradY L ψ p / gridStep L N)) -
          ∑ p : ZMod N × ZMod N, φ p * (gradY L ψ p / gridStep L N) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [gradY_apply]; ring
  rw [hsplit, hshift, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [diffY_apply]; ring

theorem gradInner_eq_neg_cellInner_laplacianH (L : ℝ) {N : ℕ} [NeZero N] (φ ψ : CellGrid N) :
    gradInner L φ ψ = -cellInner φ (laplacianH L ψ) := by
  rw [gradInner_def, edgeXInner_eq_sum, edgeYInner_eq_sum, sum_gradX_mul_eq_neg_sum_diffX,
    sum_gradY_mul_eq_neg_sum_diffY]
  simp only [cellInner_def, laplacianH_apply, mul_add, Finset.sum_add_distrib]
  ring

/-- Proposition 2.1 (first identity): $h^2 (\nabla_h \phi \| \nabla_h \psi) =
-h^2 (\phi \| \Delta_h \psi)$ for periodic cell-centered grid functions. -/
theorem summation_by_parts_grad (L : ℝ) {N : ℕ} [NeZero N] (φ ψ : CellGrid N) :
    gridStep L N ^ 2 * gradInner L φ ψ = -(gridStep L N ^ 2 * cellInner φ (laplacianH L ψ)) := by
  rw [gradInner_eq_neg_cellInner_laplacianH]; ring

/-- Proposition 2.1 (second identity): $h^2 (\phi \| \Delta_h \psi) =
h^2 (\Delta_h \phi \| \psi)$ for periodic cell-centered grid functions. -/
theorem summation_by_parts_laplacian (L : ℝ) {N : ℕ} [NeZero N] (φ ψ : CellGrid N) :
    gridStep L N ^ 2 * cellInner φ (laplacianH L ψ) =
      gridStep L N ^ 2 * cellInner (laplacianH L φ) ψ := by
  have h1 := summation_by_parts_grad L φ ψ
  have h2 := summation_by_parts_grad L ψ φ
  rw [gradInner_comm, cellInner_comm ψ (laplacianH L φ)] at h2
  linarith

/-! ### Section 2.1: Discrete Norms, Zero-Mean Subspace, and $(-\Delta_h)^{-1}$ -/

/-- Discrete $L_h^2$ norm $\|\phi\|_2 := \sqrt{h^2 (\phi \| \phi)}$. -/
def l2Norm (L : ℝ) {N : ℕ} [NeZero N] (φ : CellGrid N) : ℝ :=
  Real.sqrt (gridStep L N ^ 2 * cellInner φ φ)

theorem l2Norm_def (L : ℝ) {N : ℕ} [NeZero N] (φ : CellGrid N) :
    l2Norm L φ = Real.sqrt (gridStep L N ^ 2 * cellInner φ φ) := by delta l2Norm; rfl

theorem l2Norm_nonneg (L : ℝ) {N : ℕ} [NeZero N] (φ : CellGrid N) : 0 ≤ l2Norm L φ := by
  rw [l2Norm_def]; exact Real.sqrt_nonneg _

theorem l2Norm_sq (L : ℝ) {N : ℕ} [NeZero N] (φ : CellGrid N) :
    l2Norm L φ ^ 2 = gridStep L N ^ 2 * cellInner φ φ := by
  rw [l2Norm_def]; exact Real.sq_sqrt (mul_nonneg (sq_nonneg _) (cellInner_self_nonneg φ))

/-- Discrete $L_h^4$ norm $\|\phi\|_4 := (h^2 (\phi^4 \| \mathbf{1}))^{1/4}$. -/
def l4Norm (L : ℝ) {N : ℕ} [NeZero N] (φ : CellGrid N) : ℝ :=
  (gridStep L N ^ 2 * ∑ p : ZMod N × ZMod N, φ p ^ 4) ^ ((1 / 4 : ℝ))

theorem l4Norm_def (L : ℝ) {N : ℕ} [NeZero N] (φ : CellGrid N) :
    l4Norm L φ = (gridStep L N ^ 2 * ∑ p : ZMod N × ZMod N, φ p ^ 4) ^ ((1 / 4 : ℝ)) := by
  delta l4Norm; rfl

theorem l4Norm_nonneg (L : ℝ) {N : ℕ} [NeZero N] (φ : CellGrid N) : 0 ≤ l4Norm L φ := by
  rw [l4Norm_def]
  refine Real.rpow_nonneg (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun p _ ↦ ?_)) _
  have : φ p ^ 4 = (φ p ^ 2) ^ 2 := by ring
  rw [this]; exact sq_nonneg _

theorem l4Norm_pow_four (L : ℝ) {N : ℕ} [NeZero N] (φ : CellGrid N) :
    l4Norm L φ ^ 4 = gridStep L N ^ 2 * ∑ p : ZMod N × ZMod N, φ p ^ 4 := by
  have hnn : 0 ≤ gridStep L N ^ 2 * ∑ p : ZMod N × ZMod N, φ p ^ 4 := by
    refine mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun p _ ↦ ?_)
    have : φ p ^ 4 = (φ p ^ 2) ^ 2 := by ring
    rw [this]; exact sq_nonneg _
  rw [l4Norm_def, ← Real.rpow_natCast, ← Real.rpow_mul hnn]
  norm_num

/-- Discrete $H_h^1$ seminorm $\|\nabla_h \phi\|_2 := \sqrt{h^2 (\nabla_h \phi \| \nabla_h \phi)}$.
-/
def h1SemiNorm (L : ℝ) {N : ℕ} [NeZero N] (φ : CellGrid N) : ℝ :=
  Real.sqrt (gridStep L N ^ 2 * gradInner L φ φ)

theorem h1SemiNorm_def (L : ℝ) {N : ℕ} [NeZero N] (φ : CellGrid N) :
    h1SemiNorm L φ = Real.sqrt (gridStep L N ^ 2 * gradInner L φ φ) := by delta h1SemiNorm; rfl

theorem h1SemiNorm_nonneg (L : ℝ) {N : ℕ} [NeZero N] (φ : CellGrid N) : 0 ≤ h1SemiNorm L φ := by
  rw [h1SemiNorm_def]; exact Real.sqrt_nonneg _

theorem h1SemiNorm_sq (L : ℝ) {N : ℕ} [NeZero N] (φ : CellGrid N) :
    h1SemiNorm L φ ^ 2 = gridStep L N ^ 2 * gradInner L φ φ := by
  rw [h1SemiNorm_def]; exact Real.sq_sqrt (mul_nonneg (sq_nonneg _) (gradInner_self_nonneg L φ))

theorem h1SemiNorm_sq_eq_neg_laplacian (L : ℝ) {N : ℕ} [NeZero N] (φ : CellGrid N) :
    h1SemiNorm L φ ^ 2 = gridStep L N ^ 2 * cellInner φ (fun p ↦ -laplacianH L φ p) := by
  have hneg : cellInner φ (fun p ↦ -laplacianH L φ p) = -cellInner φ (laplacianH L φ) :=
    cellInner_neg_right φ (laplacianH L φ)
  rw [h1SemiNorm_sq, summation_by_parts_grad, hneg]
  ring

/-- Zero-mean periodic grid subspace $\mathcal{M}_h^0 := \{u \in \mathcal{C}_{N \times N}^{per}
\mid (u \| \mathbf{1}) = 0\}$. -/
def zeroMeanSubspace (N : ℕ) [NeZero N] : Submodule ℝ (CellGrid N) where
  carrier := {u : CellGrid N | cellInner u (oneCellGrid N) = 0}
  add_mem' {u v} hu hv := by
    change cellInner (u + v) (oneCellGrid N) = 0
    rw [cellInner_add_left, hu, hv, add_zero]
  zero_mem' := by
    change cellInner (0 : CellGrid N) (oneCellGrid N) = 0
    simp [cellInner_def]
  smul_mem' c {u} hu := by
    change cellInner (c • u) (oneCellGrid N) = 0
    rw [cellInner_smul_left, hu, mul_zero]

@[simp]
theorem mem_zeroMeanSubspace_iff {N : ℕ} [NeZero N] {u : CellGrid N} :
    u ∈ zeroMeanSubspace N ↔ cellInner u (oneCellGrid N) = 0 := by
  delta zeroMeanSubspace; exact Iff.rfl

theorem negLaplacian_mem_zeroMeanSubspace (L : ℝ) {N : ℕ} [NeZero N] (u : CellGrid N) :
    (fun p ↦ -laplacianH L u p) ∈ zeroMeanSubspace N := by
  have hneg : cellInner (oneCellGrid N) (fun p ↦ -laplacianH L u p) =
      -cellInner (oneCellGrid N) (laplacianH L u) :=
    cellInner_neg_right (oneCellGrid N) (laplacianH L u)
  rw [mem_zeroMeanSubspace_iff, cellInner_comm, hneg, ← gradInner_eq_neg_cellInner_laplacianH]
  simp [gradInner_def, edgeXInner_eq_sum, edgeYInner_eq_sum]

private lemma const_of_grad_eq_zero {L : ℝ} (hL : 0 < L) {N : ℕ} [NeZero N] {u : CellGrid N}
    (hx : ∀ p : ZMod N × ZMod N, gradX L u p = 0)
    (hy : ∀ p : ZMod N × ZMod N, gradY L u p = 0) :
    ∀ p : ZMod N × ZMod N, u p = u (0, 0) := by
  have hh : gridStep L N ≠ 0 := gridStep_ne_zero hL N
  have hstepX : ∀ i j : ZMod N, u (i + 1, j) = u (i, j) := fun i j ↦
    sub_eq_zero.mp ((div_eq_zero_iff.mp (hx (i, j))).resolve_right hh)
  have hstepY : ∀ i j : ZMod N, u (i, j + 1) = u (i, j) := fun i j ↦
    sub_eq_zero.mp ((div_eq_zero_iff.mp (hy (i, j))).resolve_right hh)
  have hnatX : ∀ (k : ℕ) (j : ZMod N), u ((k : ZMod N), j) = u (0, j) := by
    intro k j; induction k with | zero => simp | succ k ih => rw [Nat.cast_succ, hstepX, ih]
  have hnatY : ∀ (l : ℕ), u (0, (l : ZMod N)) = u (0, 0) := by
    intro l; induction l with | zero => simp | succ l ih => rw [Nat.cast_succ, hstepY, ih]
  rintro ⟨p1, p2⟩
  rw [← ZMod.natCast_zmod_val p1, ← ZMod.natCast_zmod_val p2, hnatX, hnatY]

theorem negLaplacian_eq_zero_iff_of_mem_zeroMeanSubspace {L : ℝ} (hL : 0 < L) {N : ℕ} [NeZero N]
    {u : CellGrid N} (hu : u ∈ zeroMeanSubspace N) :
    (fun p ↦ -laplacianH L u p) = 0 ↔ u = 0 := by
  constructor
  · intro h0
    have hgrad0 : gradInner L u u = 0 := by
      have hneg : cellInner u (fun p ↦ -laplacianH L u p) = -cellInner u (laplacianH L u) :=
        cellInner_neg_right u (laplacianH L u)
      have h0' : cellInner u (fun p ↦ -laplacianH L u p) = 0 := by rw [h0]; simp [cellInner_def]
      rw [gradInner_eq_neg_cellInner_laplacianH]
      linarith
    rw [gradInner_def, edgeXInner_eq_sum, edgeYInner_eq_sum] at hgrad0
    have hx_nonneg : 0 ≤ ∑ p : ZMod N × ZMod N, gradX L u p * gradX L u p :=
      Finset.sum_nonneg fun p _ ↦ mul_self_nonneg _
    have hy_nonneg : 0 ≤ ∑ p : ZMod N × ZMod N, gradY L u p * gradY L u p :=
      Finset.sum_nonneg fun p _ ↦ mul_self_nonneg _
    have hx_sum : ∑ p : ZMod N × ZMod N, gradX L u p * gradX L u p = 0 := by linarith
    have hy_sum : ∑ p : ZMod N × ZMod N, gradY L u p * gradY L u p = 0 := by linarith
    have hx : ∀ p, gradX L u p = 0 := fun p ↦ mul_self_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦ mul_self_nonneg (gradX L u q)).mp
        hx_sum p (Finset.mem_univ p))
    have hy : ∀ p, gradY L u p = 0 := fun p ↦ mul_self_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦ mul_self_nonneg (gradY L u q)).mp
        hy_sum p (Finset.mem_univ p))
    have hconst : ∀ p, u p = u (0, 0) := const_of_grad_eq_zero hL hx hy
    have hsum0 : ∑ p : ZMod N × ZMod N, u (0, 0) = 0 := by
      rw [mem_zeroMeanSubspace_iff, cellInner_def] at hu
      simpa [oneCellGrid_apply, hconst] using hu
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul,
      Nat.cast_mul, mul_eq_zero] at hsum0
    have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have hu0 : u (0, 0) = 0 := hsum0.resolve_left (by simp [hN])
    funext p; rw [hconst p, hu0, Pi.zero_apply]
  · intro hu0; funext p; simp [hu0]

private def negLaplacianEndo (L : ℝ) {N : ℕ} [NeZero N] :
    zeroMeanSubspace N →ₗ[ℝ] zeroMeanSubspace N where
  toFun u := ⟨fun p ↦ -laplacianH L u.1 p, negLaplacian_mem_zeroMeanSubspace L u.1⟩
  map_add' u v := by
    ext p
    change -laplacianH L (u.1 + v.1) p = -laplacianH L u.1 p + -laplacianH L v.1 p
    rw [laplacianH_add]; simp [sub_eq_add_neg, add_comm, add_left_comm]
  map_smul' c u := by
    ext p
    change -laplacianH L (c • u.1) p = c • (-laplacianH L u.1 p)
    rw [laplacianH_smul]; simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Linear isomorphism $(-\Delta_h)|_{\mathcal{M}_h^0} : \mathcal{M}_h^0 \xrightarrow{\sim}
\mathcal{M}_h^0$ on the finite-dimensional zero-mean periodic grid space. -/
def negLaplacianEquiv (L : ℝ) (hL : 0 < L) (N : ℕ) [NeZero N] :
    zeroMeanSubspace N ≃ₗ[ℝ] zeroMeanSubspace N := by
  refine LinearEquiv.ofBijective (negLaplacianEndo L) ?_
  have hinj : Function.Injective (negLaplacianEndo L (N := N)) := by
    rw [injective_iff_map_eq_zero (negLaplacianEndo L (N := N))]
    intro u hu
    ext p
    have hu' : (fun q ↦ -laplacianH L u.1 q) = 0 := congrArg Subtype.val hu
    have h0 := (negLaplacian_eq_zero_iff_of_mem_zeroMeanSubspace hL u.2).mp hu'
    simp [h0]
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

private def projZeroMean {N : ℕ} [NeZero N] (u : CellGrid N) : CellGrid N :=
  fun p ↦ u p - cellInner u (oneCellGrid N) / ((N : ℝ) ^ 2)

private lemma projZeroMean_mem_zeroMeanSubspace {N : ℕ} [NeZero N] (u : CellGrid N) :
    projZeroMean u ∈ zeroMeanSubspace N := by
  rw [mem_zeroMeanSubspace_iff, cellInner_def]
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp only [projZeroMean, oneCellGrid_apply, mul_one, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  have hcard : ((Fintype.card (ZMod N × ZMod N) : ℕ) : ℝ) = (N : ℝ) ^ 2 := by
    simp [Fintype.card_prod, ZMod.card, sq]
  rw [hcard, mul_div_cancel₀ _ (pow_ne_zero 2 hN)]
  simp [cellInner_def]

private lemma projZeroMean_eq_self {N : ℕ} [NeZero N] {u : CellGrid N}
    (hu : u ∈ zeroMeanSubspace N) :
    projZeroMean u = u := by
  funext p; rw [mem_zeroMeanSubspace_iff] at hu; simp [projZeroMean, hu]

/-- Discrete inverse Laplacian $(-\Delta_h)^{-1}$ on $\mathcal{M}_h^0$. -/
def invNegLaplacian (L : ℝ) (hL : 0 < L) {N : ℕ} [NeZero N] (u : CellGrid N) : CellGrid N :=
  ((negLaplacianEquiv L hL N).symm ⟨projZeroMean u, projZeroMean_mem_zeroMeanSubspace u⟩).1

theorem invNegLaplacian_mem_zeroMeanSubspace (L : ℝ) (hL : 0 < L) {N : ℕ} [NeZero N]
    (u : CellGrid N) :
    invNegLaplacian L hL u ∈ zeroMeanSubspace N := by
  delta invNegLaplacian
  exact ((negLaplacianEquiv L hL N).symm ⟨projZeroMean u, projZeroMean_mem_zeroMeanSubspace u⟩).2

theorem negLaplacian_invNegLaplacian_of_mem_zeroMeanSubspace (L : ℝ) (hL : 0 < L) {N : ℕ} [NeZero N]
    {u : CellGrid N} (hu : u ∈ zeroMeanSubspace N) :
    (fun p ↦ -laplacianH L (invNegLaplacian L hL u) p) = u := by
  have hproj : (⟨projZeroMean u, projZeroMean_mem_zeroMeanSubspace u⟩ : zeroMeanSubspace N) =
      ⟨u, hu⟩ := Subtype.ext (projZeroMean_eq_self hu)
  have happly := (negLaplacianEquiv L hL N).apply_symm_apply ⟨u, hu⟩
  have hstep :
      negLaplacianEquiv L hL N
        ⟨invNegLaplacian L hL u, invNegLaplacian_mem_zeroMeanSubspace L hL u⟩ = ⟨u, hu⟩ := by
    change negLaplacianEquiv L hL N
      ((negLaplacianEquiv L hL N).symm ⟨projZeroMean u, projZeroMean_mem_zeroMeanSubspace u⟩) =
      ⟨u, hu⟩
    rw [hproj]; exact happly
  have heq : negLaplacianEndo L
      ⟨invNegLaplacian L hL u, invNegLaplacian_mem_zeroMeanSubspace L hL u⟩ = ⟨u, hu⟩ := by
    delta negLaplacianEquiv at hstep; exact hstep
  exact congrArg Subtype.val heq

theorem invNegLaplacian_negLaplacian_of_mem_zeroMeanSubspace (L : ℝ) (hL : 0 < L) {N : ℕ} [NeZero N]
    {φ : CellGrid N} (hφ : φ ∈ zeroMeanSubspace N) :
    invNegLaplacian L hL (fun p ↦ -laplacianH L φ p) = φ := by
  have hmem := negLaplacian_mem_zeroMeanSubspace L φ
  have hproj :
      (⟨projZeroMean (fun p ↦ -laplacianH L φ p),
        projZeroMean_mem_zeroMeanSubspace _⟩ : zeroMeanSubspace N) =
        negLaplacianEquiv L hL N ⟨φ, hφ⟩ := by
    apply Subtype.ext
    dsimp only
    rw [projZeroMean_eq_self hmem]
    delta negLaplacianEquiv negLaplacianEndo; rfl
  have hsymm := (negLaplacianEquiv L hL N).symm_apply_apply ⟨φ, hφ⟩
  calc
    invNegLaplacian L hL (fun p ↦ -laplacianH L φ p)
      = ((negLaplacianEquiv L hL N).symm
          ⟨projZeroMean (fun p ↦ -laplacianH L φ p), projZeroMean_mem_zeroMeanSubspace _⟩).1 := by
        delta invNegLaplacian; rfl
    _ = ((negLaplacianEquiv L hL N).symm (negLaplacianEquiv L hL N ⟨φ, hφ⟩)).1 := by rw [hproj]
    _ = φ := congrArg Subtype.val hsymm

theorem cellInner_invNegLaplacian_symm (L : ℝ) (hL : 0 < L) {N : ℕ} [NeZero N]
    {u v : CellGrid N} (hu : u ∈ zeroMeanSubspace N) (hv : v ∈ zeroMeanSubspace N) :
    cellInner (invNegLaplacian L hL u) v = cellInner u (invNegLaplacian L hL v) := by
  set φ := invNegLaplacian L hL u
  set ψ := invNegLaplacian L hL v
  have hφ : (fun p ↦ -laplacianH L φ p) = u :=
    negLaplacian_invNegLaplacian_of_mem_zeroMeanSubspace L hL hu
  have hψ : (fun p ↦ -laplacianH L ψ p) = v :=
    negLaplacian_invNegLaplacian_of_mem_zeroMeanSubspace L hL hv
  have hh : gridStep L N ^ 2 ≠ 0 := pow_ne_zero 2 (gridStep_ne_zero hL N)
  have hcell : cellInner φ (laplacianH L ψ) = cellInner (laplacianH L φ) ψ :=
    mul_left_cancel₀ hh (summation_by_parts_laplacian L φ ψ)
  calc
    cellInner φ v = cellInner φ (fun p ↦ -laplacianH L ψ p) := by rw [hψ]
    _ = -cellInner φ (laplacianH L ψ) := cellInner_neg_right φ (laplacianH L ψ)
    _ = -cellInner (laplacianH L φ) ψ := by rw [hcell]
    _ = cellInner (fun p ↦ -laplacianH L φ p) ψ := (cellInner_neg_left (laplacianH L φ) ψ).symm
    _ = cellInner u ψ := by rw [hφ]

theorem gridStep_sq_mul_cellInner_invNegLaplacian_nonneg (L : ℝ) (hL : 0 < L) {N : ℕ} [NeZero N]
    {u : CellGrid N} (hu : u ∈ zeroMeanSubspace N) :
    0 ≤ gridStep L N ^ 2 * cellInner (invNegLaplacian L hL u) u := by
  have hlap : (fun p ↦ -laplacianH L (invNegLaplacian L hL u) p) = u :=
    negLaplacian_invNegLaplacian_of_mem_zeroMeanSubspace L hL hu
  calc
    0 ≤ h1SemiNorm L (invNegLaplacian L hL u) ^ 2 := sq_nonneg _
    _ = gridStep L N ^ 2 *
          cellInner (invNegLaplacian L hL u) (fun p ↦ -laplacianH L (invNegLaplacian L hL u) p) :=
      h1SemiNorm_sq_eq_neg_laplacian L (invNegLaplacian L hL u)
    _ = gridStep L N ^ 2 * cellInner (invNegLaplacian L hL u) u := by rw [hlap]

/-- Discrete $H_h^{-1}$ norm $\|u\|_{-1} := \sqrt{h^2 ((-\Delta_h)^{-1} u \| u)}$ for
$u \in \mathcal{M}_h^0$. -/
def hMinus1Norm (L : ℝ) (hL : 0 < L) {N : ℕ} [NeZero N] (u : CellGrid N) : ℝ :=
  Real.sqrt (gridStep L N ^ 2 * cellInner (invNegLaplacian L hL u) u)

theorem hMinus1Norm_def (L : ℝ) (hL : 0 < L) {N : ℕ} [NeZero N] (u : CellGrid N) :
    hMinus1Norm L hL u = Real.sqrt (gridStep L N ^ 2 * cellInner (invNegLaplacian L hL u) u) := by
  delta hMinus1Norm; rfl

theorem hMinus1Norm_nonneg (L : ℝ) (hL : 0 < L) {N : ℕ} [NeZero N] (u : CellGrid N) :
    0 ≤ hMinus1Norm L hL u := by
  rw [hMinus1Norm_def]; exact Real.sqrt_nonneg _

theorem hMinus1Norm_sq_of_mem_zeroMeanSubspace (L : ℝ) (hL : 0 < L) {N : ℕ} [NeZero N]
    {u : CellGrid N} (hu : u ∈ zeroMeanSubspace N) :
    hMinus1Norm L hL u ^ 2 = gridStep L N ^ 2 * cellInner (invNegLaplacian L hL u) u := by
  rw [hMinus1Norm_def]
  exact Real.sq_sqrt (gridStep_sq_mul_cellInner_invNegLaplacian_nonneg L hL hu)

theorem hMinus1Norm_sq_eq_h1SemiNorm_invNegLaplacian (L : ℝ) (hL : 0 < L) {N : ℕ} [NeZero N]
    {u : CellGrid N} (hu : u ∈ zeroMeanSubspace N) :
    hMinus1Norm L hL u ^ 2 = h1SemiNorm L (invNegLaplacian L hL u) ^ 2 := by
  rw [hMinus1Norm_sq_of_mem_zeroMeanSubspace L hL hu, h1SemiNorm_sq_eq_neg_laplacian,
    negLaplacian_invNegLaplacian_of_mem_zeroMeanSubspace L hL hu]

/-! ### Section 2.2: Discrete Periodic Convolution and Key Inequalities -/

/-- Discrete periodic convolution $[f \circledast \phi]_{i,j} =
h^2 \sum_{k,l} f_{k+1/2, l+1/2} \phi_{i-k, j-l}$ in Eq. (2.6). -/
def gridConv (L : ℝ) {N : ℕ} [NeZero N] (f : VertexGrid N) (φ : CellGrid N) : CellGrid N :=
  fun p ↦ gridStep L N ^ 2 * ∑ q : ZMod N × ZMod N, f q * φ (p.1 - q.1, p.2 - q.2)

@[simp]
theorem gridConv_apply (L : ℝ) {N : ℕ} [NeZero N] (f : VertexGrid N) (φ : CellGrid N)
    (p : ZMod N × ZMod N) :
    gridConv L f φ p =
      gridStep L N ^ 2 * ∑ q : ZMod N × ZMod N, f q * φ (p.1 - q.1, p.2 - q.2) := by
  delta gridConv; rfl

theorem gridConv_def (L : ℝ) {N : ℕ} [NeZero N] (f : VertexGrid N) (φ : CellGrid N) :
    gridConv L f φ =
      fun p ↦ gridStep L N ^ 2 * ∑ q : ZMod N × ZMod N, f q * φ (p.1 - q.1, p.2 - q.2) := by
  funext p; exact gridConv_apply L f φ p

/-- Constant value $[f \circledast \mathbf{1}] = h^2 \sum_{k,l} f_{k+1/2, l+1/2}$. -/
def convOne (L : ℝ) {N : ℕ} [NeZero N] (f : VertexGrid N) : ℝ :=
  gridStep L N ^ 2 * ∑ q : ZMod N × ZMod N, f q

theorem convOne_def (L : ℝ) {N : ℕ} [NeZero N] (f : VertexGrid N) :
    convOne L f = gridStep L N ^ 2 * ∑ q : ZMod N × ZMod N, f q := by
  delta convOne; rfl

theorem gridConv_oneCellGrid (L : ℝ) {N : ℕ} [NeZero N] (f : VertexGrid N) (p : ZMod N × ZMod N) :
    gridConv L f (oneCellGrid N) p = convOne L f := by
  simp [gridConv_apply, convOne_def]

/-- Even symmetry $f(-q_1, -q_2) = f(q_1, q_2)$ for periodic vertex-centered kernels. -/
def IsEvenVertex {N : ℕ} (f : VertexGrid N) : Prop :=
  ∀ q : ZMod N × ZMod N, f (-q.1, -q.2) = f q

@[simp]
theorem isEvenVertex_iff {N : ℕ} (f : VertexGrid N) :
    IsEvenVertex f ↔ ∀ q : ZMod N × ZMod N, f (-q.1, -q.2) = f q := by
  delta IsEvenVertex; exact Iff.rfl

/-- Lemma 2.1 (symmetry, Eq. (2.9)): $(\phi \| [f \circledast \psi]) =
(\psi \| [f \circledast \phi])$ for periodic even vertex-centered kernels. -/
theorem gridConv_inner_symm (L : ℝ) {N : ℕ} [NeZero N] {f : VertexGrid N} (hf : IsEvenVertex f)
    (φ ψ : CellGrid N) :
    cellInner φ (gridConv L f ψ) = cellInner ψ (gridConv L f φ) := by
  let inv : ((ZMod N × ZMod N) × (ZMod N × ZMod N)) ≃ ((ZMod N × ZMod N) × (ZMod N × ZMod N)) :=
    { toFun := fun pq ↦ ((pq.1.1 - pq.2.1, pq.1.2 - pq.2.2), (-pq.2.1, -pq.2.2))
      invFun := fun pq ↦ ((pq.1.1 - pq.2.1, pq.1.2 - pq.2.2), (-pq.2.1, -pq.2.2))
      left_inv := fun pq ↦ by rcases pq with ⟨⟨p1, p2⟩, ⟨q1, q2⟩⟩; ext <;> simp [sub_eq_add_neg]
      right_inv := fun pq ↦ by rcases pq with ⟨⟨p1, p2⟩, ⟨q1, q2⟩⟩; ext <;> simp [sub_eq_add_neg] }
  simp only [cellInner_def, gridConv_apply, Finset.mul_sum]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine (Finset.sum_congr rfl fun pq _ ↦ ?_).trans
    (Equiv.sum_comp inv (fun pq ↦ ψ pq.1 * (gridStep L N ^ 2 *
      (f pq.2 * φ (pq.1.1 - pq.2.1, pq.1.2 - pq.2.2)))))
  have hfeq : f (-pq.2.1, -pq.2.2) = f pq.2 := hf pq.2
  simp only [inv, Equiv.coe_fn_mk, sub_neg_eq_add, sub_add_cancel, hfeq]; ring

/-- Lemma 2.1 (Young-type bound, Eq. (2.10)): for $f \ge 0$ periodic and even and $\alpha > 0$,
$|(\phi \| [f \circledast \psi])| \le [f \circledast \mathbf{1}] \left(\frac{\alpha}{2}
(\phi \| \phi) + \frac{1}{2\alpha}(\psi \| \psi)\right)$. -/
theorem abs_cellInner_gridConv_le (L : ℝ) {N : ℕ} [NeZero N] {f : VertexGrid N}
    (hf_nn : ∀ q, 0 ≤ f q) (φ ψ : CellGrid N) {α : ℝ} (hα : 0 < α) :
    |cellInner φ (gridConv L f ψ)| ≤
      convOne L f * ((α / 2) * cellInner φ φ + (1 / (2 * α)) * cellInner ψ ψ) := by
  have hrewrite :
      cellInner φ (gridConv L f ψ) =
        gridStep L N ^ 2 *
          ∑ p : ZMod N × ZMod N, ∑ q : ZMod N × ZMod N,
            f q * (φ p * ψ (p.1 - q.1, p.2 - q.2)) := by
    simp only [cellInner_def, gridConv_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    ring
  rw [hrewrite, abs_mul, abs_of_nonneg (sq_nonneg _)]
  have habs_sum :
      |∑ p : ZMod N × ZMod N, ∑ q : ZMod N × ZMod N, f q * (φ p * ψ (p.1 - q.1, p.2 - q.2))| ≤
        ∑ p : ZMod N × ZMod N, ∑ q : ZMod N × ZMod N,
          f q * ((α / 2) * φ p ^ 2 + (1 / (2 * α)) * ψ (p.1 - q.1, p.2 - q.2) ^ 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (hf_nn q)]
    refine mul_le_mul_of_nonneg_left ?_ (hf_nn q)
    have hdiv1 : 0 ≤ (α * φ p - ψ (p.1 - q.1, p.2 - q.2)) ^ 2 / (2 * α) :=
      div_nonneg (sq_nonneg _) (by positivity)
    have hdiv2 : 0 ≤ (α * φ p + ψ (p.1 - q.1, p.2 - q.2)) ^ 2 / (2 * α) :=
      div_nonneg (sq_nonneg _) (by positivity)
    have hid1 : (α / 2) * φ p ^ 2 + (1 / (2 * α)) * ψ (p.1 - q.1, p.2 - q.2) ^ 2 -
        φ p * ψ (p.1 - q.1, p.2 - q.2) =
        (α * φ p - ψ (p.1 - q.1, p.2 - q.2)) ^ 2 / (2 * α) := by field_simp [hα.ne']; ring
    have hid2 : (α / 2) * φ p ^ 2 + (1 / (2 * α)) * ψ (p.1 - q.1, p.2 - q.2) ^ 2 +
        φ p * ψ (p.1 - q.1, p.2 - q.2) =
        (α * φ p + ψ (p.1 - q.1, p.2 - q.2)) ^ 2 / (2 * α) := by field_simp [hα.ne']; ring
    rw [abs_le]; constructor <;> linarith
  have hsum_eval :
      ∑ p : ZMod N × ZMod N, ∑ q : ZMod N × ZMod N,
        f q * ((α / 2) * φ p ^ 2 + (1 / (2 * α)) * ψ (p.1 - q.1, p.2 - q.2) ^ 2) =
      (∑ q : ZMod N × ZMod N, f q) *
        ((α / 2) * cellInner φ φ + (1 / (2 * α)) * cellInner ψ ψ) := by
    rw [Finset.sum_comm]
    have hshift :
        ∀ q : ZMod N × ZMod N,
          ∑ p : ZMod N × ZMod N, ψ (p.1 - q.1, p.2 - q.2) ^ 2 = cellInner ψ ψ := fun q ↦ by
      let eqv : (ZMod N × ZMod N) ≃ (ZMod N × ZMod N) :=
        Equiv.prodCongr (Equiv.subRight q.1) (Equiv.subRight q.2)
      refine (Equiv.sum_comp eqv (fun p ↦ ψ p ^ 2)).trans ?_
      simp [cellInner_def, sq]
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, cellInner_def, sq,
      ← Finset.sum_mul]
    have hterm2 :
        ∑ q : ZMod N × ZMod N,
          f q * (1 / (2 * α) *
            ∑ p : ZMod N × ZMod N, ψ (p.1 - q.1, p.2 - q.2) * ψ (p.1 - q.1, p.2 - q.2)) =
        (∑ q : ZMod N × ZMod N, f q) * (1 / (2 * α) * ∑ p : ZMod N × ZMod N, ψ p * ψ p) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hsq : ∑ p : ZMod N × ZMod N, ψ (p.1 - q.1, p.2 - q.2) * ψ (p.1 - q.1, p.2 - q.2) =
          ∑ p : ZMod N × ZMod N, ψ p * ψ p := by
        simpa only [cellInner_def, sq] using hshift q
      rw [hsq]
    rw [hterm2]
  calc
    gridStep L N ^ 2 *
        |∑ p : ZMod N × ZMod N, ∑ q : ZMod N × ZMod N,
          f q * (φ p * ψ (p.1 - q.1, p.2 - q.2))|
      ≤ gridStep L N ^ 2 *
          ∑ p : ZMod N × ZMod N, ∑ q : ZMod N × ZMod N,
            f q * ((α / 2) * φ p ^ 2 + (1 / (2 * α)) * ψ (p.1 - q.1, p.2 - q.2) ^ 2) :=
        mul_le_mul_of_nonneg_left habs_sum (sq_nonneg _)
    _ = convOne L f * ((α / 2) * cellInner φ φ + (1 / (2 * α)) * cellInner ψ ψ) := by
        rw [hsum_eval, convOne_def]; ring

private lemma restrictVertex_add_one_fst {L : ℝ} {N : ℕ} [NeZero N] {f_cont : ℝ × ℝ → ℝ}
    (hf_per_x : ∀ x y, f_cont (x + L, y) = f_cont (x, y)) (q : ZMod N × ZMod N) :
    restrictVertex L N f_cont (q.1 + 1, q.2) =
      f_cont ((q.1.val : ℝ) * gridStep L N + gridStep L N, (q.2.val : ℝ) * gridStep L N) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp only [restrictVertex_apply]
  have hlt : q.1.val < N := q.1.val_lt
  by_cases hwrap : q.1.val + 1 = N
  · have hq1 : q.1 + 1 = 0 := by
      have : ((q.1.val + 1 : ℕ) : ZMod N) = 0 := by rw [hwrap, ZMod.natCast_self]
      simpa [Nat.cast_add] using this
    have hx : (q.1.val : ℝ) * gridStep L N + gridStep L N = 0 + L := by
      have hcast : (q.1.val : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hwrap
      calc
        (q.1.val : ℝ) * gridStep L N + gridStep L N
          = ((q.1.val : ℝ) + 1) * gridStep L N := by ring
        _ = (N : ℝ) * (L / (N : ℝ)) := by rw [hcast, gridStep_def]
        _ = L := by field_simp [hN_ne]
        _ = 0 + L := (zero_add L).symm
    rw [hq1, ZMod.val_zero, Nat.cast_zero, zero_mul, hx, hf_per_x]
  · have hval : (q.1 + 1).val = q.1.val + 1 := by
      have hcast : ((q.1.val + 1 : ℕ) : ZMod N) = q.1 + 1 := by simp [Nat.cast_add]
      rw [← hcast, ZMod.val_natCast_of_lt (by omega : q.1.val + 1 < N)]
    rw [hval, Nat.cast_add, Nat.cast_one]; ring_nf

private lemma restrictVertex_add_one_snd {L : ℝ} {N : ℕ} [NeZero N] {f_cont : ℝ × ℝ → ℝ}
    (hf_per_y : ∀ x y, f_cont (x, y + L) = f_cont (x, y)) (q : ZMod N × ZMod N) :
    restrictVertex L N f_cont (q.1, q.2 + 1) =
      f_cont ((q.1.val : ℝ) * gridStep L N, (q.2.val : ℝ) * gridStep L N + gridStep L N) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp only [restrictVertex_apply]
  have hlt : q.2.val < N := q.2.val_lt
  by_cases hwrap : q.2.val + 1 = N
  · have hq2 : q.2 + 1 = 0 := by
      have : ((q.2.val + 1 : ℕ) : ZMod N) = 0 := by rw [hwrap, ZMod.natCast_self]
      simpa [Nat.cast_add] using this
    have hy : (q.2.val : ℝ) * gridStep L N + gridStep L N = 0 + L := by
      have hcast : (q.2.val : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hwrap
      calc
        (q.2.val : ℝ) * gridStep L N + gridStep L N
          = ((q.2.val : ℝ) + 1) * gridStep L N := by ring
        _ = (N : ℝ) * (L / (N : ℝ)) := by rw [hcast, gridStep_def]
        _ = L := by field_simp [hN_ne]
        _ = 0 + L := (zero_add L).symm
    rw [hq2, ZMod.val_zero, Nat.cast_zero, zero_mul, hy, hf_per_y]
  · have hval : (q.2 + 1).val = q.2.val + 1 := by
      have hcast : ((q.2.val + 1 : ℕ) : ZMod N) = q.2 + 1 := by simp [Nat.cast_add]
      rw [← hcast, ZMod.val_natCast_of_lt (by omega : q.2.val + 1 < N)]
    rw [hval, Nat.cast_add, Nat.cast_one]; ring_nf

private lemma gradX_gridConv_eq (L : ℝ) {N : ℕ} [NeZero N] (f : VertexGrid N) (ψ : CellGrid N)
    (p : ZMod N × ZMod N) :
    gradX L (gridConv L f ψ) p =
      gridStep L N ^ 2 *
        ∑ q : ZMod N × ZMod N,
          ((f (q.1 + 1, q.2) - f q) / gridStep L N) * ψ (p.1 - q.1, p.2 - q.2) := by
  let e : (ZMod N × ZMod N) ≃ (ZMod N × ZMod N) :=
    Equiv.prodCongr (Equiv.addRight (1 : ZMod N)) (Equiv.refl (ZMod N))
  have hshift :
      ∑ q : ZMod N × ZMod N, f q * ψ (p.1 + 1 - q.1, p.2 - q.2) =
        ∑ q : ZMod N × ZMod N, f (q.1 + 1, q.2) * ψ (p.1 - q.1, p.2 - q.2) := by
    refine (Equiv.sum_comp e (fun q ↦ f q * ψ (p.1 + 1 - q.1, p.2 - q.2))).symm.trans
      (Finset.sum_congr rfl fun q _ ↦ ?_)
    simp [e, Prod.map, add_sub_add_right_eq_sub]
  simp only [gradX_apply, gridConv_apply]
  rw [hshift, ← mul_sub, ← Finset.sum_sub_distrib, mul_div_assoc]
  refine congrArg (gridStep L N ^ 2 * ·) ?_
  rw [div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  ring

private lemma gradY_gridConv_eq (L : ℝ) {N : ℕ} [NeZero N] (f : VertexGrid N) (ψ : CellGrid N)
    (p : ZMod N × ZMod N) :
    gradY L (gridConv L f ψ) p =
      gridStep L N ^ 2 *
        ∑ q : ZMod N × ZMod N,
          ((f (q.1, q.2 + 1) - f q) / gridStep L N) * ψ (p.1 - q.1, p.2 - q.2) := by
  let e : (ZMod N × ZMod N) ≃ (ZMod N × ZMod N) :=
    Equiv.prodCongr (Equiv.refl (ZMod N)) (Equiv.addRight (1 : ZMod N))
  have hshift :
      ∑ q : ZMod N × ZMod N, f q * ψ (p.1 - q.1, p.2 + 1 - q.2) =
        ∑ q : ZMod N × ZMod N, f (q.1, q.2 + 1) * ψ (p.1 - q.1, p.2 - q.2) := by
    refine (Equiv.sum_comp e (fun q ↦ f q * ψ (p.1 - q.1, p.2 + 1 - q.2))).symm.trans
      (Finset.sum_congr rfl fun q _ ↦ ?_)
    simp [e, Prod.map, add_sub_add_right_eq_sub]
  simp only [gradY_apply, gridConv_apply]
  rw [hshift, ← mul_sub, ← Finset.sum_sub_distrib, mul_div_assoc]
  refine congrArg (gridStep L N ^ 2 * ·) ?_
  rw [div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  ring

private lemma exists_grad_bound_of_contDiff {L : ℝ} (hL : 0 < L) {f_cont : ℝ × ℝ → ℝ}
    (hf_smooth : ContDiff ℝ ∞ f_cont) (hf_per_x : ∀ x y, f_cont (x + L, y) = f_cont (x, y))
    (hf_per_y : ∀ x y, f_cont (x, y + L) = f_cont (x, y)) :
    ∃ M > (0 : ℝ), ∀ (N : ℕ) [NeZero N] (q : ZMod N × ZMod N),
      |(restrictVertex L N f_cont (q.1 + 1, q.2) - restrictVertex L N f_cont q) /
          gridStep L N| ≤ M ∧
      |(restrictVertex L N f_cont (q.1, q.2 + 1) - restrictVertex L N f_cont q) /
          gridStep L N| ≤ M := by
  have hf1 : ContDiff ℝ 1 f_cont := hf_smooth.of_le (by simp)
  have hf_diff : Differentiable ℝ f_cont := hf1.differentiable one_ne_zero
  have hf_cont_fderiv : Continuous (fderiv ℝ f_cont) := hf1.continuous_fderiv one_ne_zero
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Set.Icc (0 : ℝ) L ×ˢ Set.Icc (0 : ℝ) L)).exists_bound_of_continuousOn
      hf_cont_fderiv.continuousOn
  refine ⟨max M₀ 1, by positivity, fun N _ q ↦ ?_⟩
  have hh : 0 < gridStep L N := gridStep_pos hL N
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  set x₀ := (q.1.val : ℝ) * gridStep L N
  set y₀ := (q.2.val : ℝ) * gridStep L N
  have hx₀_nonneg : 0 ≤ x₀ := mul_nonneg (Nat.cast_nonneg _) hh.le
  have hy₀_nonneg : 0 ≤ y₀ := mul_nonneg (Nat.cast_nonneg _) hh.le
  have hx₀_le : x₀ + gridStep L N ≤ L := by
    have hq1 : (q.1.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast q.1.val_lt
    calc
      x₀ + gridStep L N = ((q.1.val : ℝ) + 1) * gridStep L N := by ring
      _ ≤ (N : ℝ) * gridStep L N := mul_le_mul_of_nonneg_right hq1 hh.le
      _ = L := by rw [gridStep_def]; field_simp [hN_ne]
  have hy₀_le : y₀ + gridStep L N ≤ L := by
    have hq2 : (q.2.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast q.2.val_lt
    calc
      y₀ + gridStep L N = ((q.2.val : ℝ) + 1) * gridStep L N := by ring
      _ ≤ (N : ℝ) * gridStep L N := mul_le_mul_of_nonneg_right hq2 hh.le
      _ = L := by rw [gridStep_def]; field_simp [hN_ne]
  constructor
  · let gx : ℝ → ℝ := fun t ↦ f_cont (t, y₀)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope gx _ (by linarith : x₀ < x₀ + gridStep L N)
      ((hf_diff.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn)
      (fun t _ ↦ (hf_diff (t, y₀)).hasFDerivAt.comp_hasDerivAt t
        (HasDerivAt.prodMk (hasDerivAt_id' t) (hasDerivAt_const t y₀)))
    have hc_mem : (c, y₀) ∈ Set.Icc (0 : ℝ) L ×ˢ Set.Icc (0 : ℝ) L :=
      ⟨⟨by linarith [hc.1], by linarith [hc.2]⟩, ⟨hy₀_nonneg, by linarith⟩⟩
    rw [restrictVertex_add_one_fst hf_per_x q, restrictVertex_apply]
    change |(gx (x₀ + gridStep L N) - gx x₀) / gridStep L N| ≤ max M₀ 1
    have hdx : gridStep L N = x₀ + gridStep L N - x₀ := by ring
    conv_lhs => arg 1; arg 2; rw [hdx]
    rw [← hslope, ← Real.norm_eq_abs]
    calc
      ‖fderiv ℝ f_cont (c, y₀) ((1 : ℝ), (0 : ℝ))‖
        ≤ ‖fderiv ℝ f_cont (c, y₀)‖ * ‖((1 : ℝ), (0 : ℝ))‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ M₀ * 1 := mul_le_mul (hM₀ (c, y₀) hc_mem) (by simp) (norm_nonneg _)
          (le_trans (norm_nonneg _) (hM₀ (c, y₀) hc_mem))
      _ ≤ max M₀ 1 := by linarith [le_max_left M₀ 1]
  · let gy : ℝ → ℝ := fun t ↦ f_cont (x₀, t)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope gy _ (by linarith : y₀ < y₀ + gridStep L N)
      ((hf_diff.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn)
      (fun t _ ↦ (hf_diff (x₀, t)).hasFDerivAt.comp_hasDerivAt t
        (HasDerivAt.prodMk (hasDerivAt_const t x₀) (hasDerivAt_id' t)))
    have hc_mem : (x₀, c) ∈ Set.Icc (0 : ℝ) L ×ˢ Set.Icc (0 : ℝ) L :=
      ⟨⟨hx₀_nonneg, by linarith⟩, ⟨by linarith [hc.1], by linarith [hc.2]⟩⟩
    rw [restrictVertex_add_one_snd hf_per_y q, restrictVertex_apply]
    change |(gy (y₀ + gridStep L N) - gy y₀) / gridStep L N| ≤ max M₀ 1
    have hdy : gridStep L N = y₀ + gridStep L N - y₀ := by ring
    conv_lhs => arg 1; arg 2; rw [hdy]
    rw [← hslope, ← Real.norm_eq_abs]
    calc
      ‖fderiv ℝ f_cont (x₀, c) ((0 : ℝ), (1 : ℝ))‖
        ≤ ‖fderiv ℝ f_cont (x₀, c)‖ * ‖((0 : ℝ), (1 : ℝ))‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ M₀ * 1 := mul_le_mul (hM₀ (x₀, c) hc_mem) (by simp) (norm_nonneg _)
          (le_trans (norm_nonneg _) (hM₀ (x₀, c) hc_mem))
      _ ≤ max M₀ 1 := by linarith [le_max_left M₀ 1]

/-- Lemma 2.2 (Eq. (2.11)): for $\mathrm{f} \in C^\infty(\Omega)$ periodic and even, there exists
$C > 0$ independent of $h$ such that for all $\alpha > 0$,
$-2 h^2 ([f \circledast \psi] \| \Delta_h \phi) \le \frac{C}{\alpha} \|\psi\|_2^2 +
\alpha \|\nabla_h \phi\|_2^2$. -/
theorem neg_two_mul_gridStep_sq_cellInner_gridConv_laplacianH_le {L : ℝ} (hL : 0 < L)
    {f_cont : ℝ × ℝ → ℝ} (hf_smooth : ContDiff ℝ ∞ f_cont)
    (hf_per_x : ∀ x y, f_cont (x + L, y) = f_cont (x, y))
    (hf_per_y : ∀ x y, f_cont (x, y + L) = f_cont (x, y)) :
    ∃ C > (0 : ℝ), ∀ (N : ℕ) [NeZero N] (φ ψ : CellGrid N) (α : ℝ), 0 < α →
      -(2 * gridStep L N ^ 2 *
          cellInner (gridConv L (restrictVertex L N f_cont) ψ) (laplacianH L φ)) ≤
        (C / α) * l2Norm L ψ ^ 2 + α * h1SemiNorm L φ ^ 2 := by
  obtain ⟨M, hM, hbound⟩ := exists_grad_bound_of_contDiff hL hf_smooth hf_per_x hf_per_y
  refine ⟨2 * M ^ 2 * L ^ 4, by positivity, fun N _ φ ψ α hα ↦ ?_⟩
  set w := gridConv L (restrictVertex L N f_cont) ψ
  have hML : (N : ℝ) ^ 2 * gridStep L N ^ 2 = L ^ 2 := mul_gridStep_sq L N
  have hcs_shift :
      ∀ p : ZMod N × ZMod N,
        (∑ q : ZMod N × ZMod N, |ψ (p.1 - q.1, p.2 - q.2)|) ^ 2 ≤
          (N : ℝ) ^ 2 * cellInner ψ ψ := by
    intro p
    let eqv : (ZMod N × ZMod N) ≃ (ZMod N × ZMod N) :=
      { toFun := fun q ↦ (p.1 - q.1, p.2 - q.2)
        invFun := fun q ↦ (p.1 - q.1, p.2 - q.2)
        left_inv := fun q ↦ by ext <;> simp
        right_inv := fun q ↦ by ext <;> simp }
    have hshift :
        ∑ q : ZMod N × ZMod N, |ψ (p.1 - q.1, p.2 - q.2)| =
          ∑ q : ZMod N × ZMod N, (1 : ℝ) * |ψ q| := by
      refine (Equiv.sum_comp eqv (fun q ↦ |ψ q|)).trans ?_; simp
    rw [hshift]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod N × ZMod N))
      (fun _ ↦ (1 : ℝ)) (fun q ↦ |ψ q|)
    simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card,
      nsmul_eq_mul, mul_one, Nat.cast_mul, sq_abs] at hcs
    have hcard : (N : ℝ) * (N : ℝ) = (N : ℝ) ^ 2 := (sq (N : ℝ)).symm
    rw [hcard] at hcs
    simpa [cellInner_def, sq] using hcs
  have hgradX_sq :
      ∀ p : ZMod N × ZMod N, gradX L w p ^ 2 ≤ M ^ 2 * L ^ 2 * l2Norm L ψ ^ 2 := by
    intro p
    have hnonneg :
        0 ≤ gridStep L N ^ 2 * (M * ∑ q : ZMod N × ZMod N, |ψ (p.1 - q.1, p.2 - q.2)|) :=
      mul_nonneg (sq_nonneg _)
        (mul_nonneg hM.le (Finset.sum_nonneg fun q _ ↦ abs_nonneg _))
    have habs :
        |gradX L w p| ≤
          gridStep L N ^ 2 * (M * ∑ q : ZMod N × ZMod N, |ψ (p.1 - q.1, p.2 - q.2)|) := by
      rw [gradX_gridConv_eq, abs_mul, abs_of_nonneg (sq_nonneg _), Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun q _ ↦ ?_)) (sq_nonneg _)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hbound N q).1 (abs_nonneg _)
    have hsq1 :
        gradX L w p ^ 2 ≤
          (gridStep L N ^ 2 * (M * ∑ q : ZMod N × ZMod N, |ψ (p.1 - q.1, p.2 - q.2)|)) ^ 2 :=
      sq_le_sq.mpr (by rwa [abs_of_nonneg hnonneg])
    calc
      gradX L w p ^ 2
        ≤ gridStep L N ^ 4 * M ^ 2 * (∑ q : ZMod N × ZMod N, |ψ (p.1 - q.1, p.2 - q.2)|) ^ 2 := by
            linarith [show (gridStep L N ^ 2 *
              (M * ∑ q : ZMod N × ZMod N, |ψ (p.1 - q.1, p.2 - q.2)|)) ^ 2 =
              gridStep L N ^ 4 * M ^ 2 *
                (∑ q : ZMod N × ZMod N, |ψ (p.1 - q.1, p.2 - q.2)|) ^ 2 by ring]
      _ ≤ gridStep L N ^ 4 * M ^ 2 * ((N : ℝ) ^ 2 * cellInner ψ ψ) :=
            mul_le_mul_of_nonneg_left (hcs_shift p) (by positivity)
      _ = M ^ 2 * ((N : ℝ) ^ 2 * gridStep L N ^ 2) * (gridStep L N ^ 2 * cellInner ψ ψ) := by ring
      _ = M ^ 2 * L ^ 2 * l2Norm L ψ ^ 2 := by rw [hML, l2Norm_sq]
  have hgradY_sq :
      ∀ p : ZMod N × ZMod N, gradY L w p ^ 2 ≤ M ^ 2 * L ^ 2 * l2Norm L ψ ^ 2 := by
    intro p
    have hnonneg :
        0 ≤ gridStep L N ^ 2 * (M * ∑ q : ZMod N × ZMod N, |ψ (p.1 - q.1, p.2 - q.2)|) :=
      mul_nonneg (sq_nonneg _)
        (mul_nonneg hM.le (Finset.sum_nonneg fun q _ ↦ abs_nonneg _))
    have habs :
        |gradY L w p| ≤
          gridStep L N ^ 2 * (M * ∑ q : ZMod N × ZMod N, |ψ (p.1 - q.1, p.2 - q.2)|) := by
      rw [gradY_gridConv_eq, abs_mul, abs_of_nonneg (sq_nonneg _), Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun q _ ↦ ?_)) (sq_nonneg _)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hbound N q).2 (abs_nonneg _)
    have hsq1 :
        gradY L w p ^ 2 ≤
          (gridStep L N ^ 2 * (M * ∑ q : ZMod N × ZMod N, |ψ (p.1 - q.1, p.2 - q.2)|)) ^ 2 :=
      sq_le_sq.mpr (by rwa [abs_of_nonneg hnonneg])
    calc
      gradY L w p ^ 2
        ≤ gridStep L N ^ 4 * M ^ 2 * (∑ q : ZMod N × ZMod N, |ψ (p.1 - q.1, p.2 - q.2)|) ^ 2 := by
            linarith [show (gridStep L N ^ 2 *
              (M * ∑ q : ZMod N × ZMod N, |ψ (p.1 - q.1, p.2 - q.2)|)) ^ 2 =
              gridStep L N ^ 4 * M ^ 2 *
                (∑ q : ZMod N × ZMod N, |ψ (p.1 - q.1, p.2 - q.2)|) ^ 2 by ring]
      _ ≤ gridStep L N ^ 4 * M ^ 2 * ((N : ℝ) ^ 2 * cellInner ψ ψ) :=
            mul_le_mul_of_nonneg_left (hcs_shift p) (by positivity)
      _ = M ^ 2 * ((N : ℝ) ^ 2 * gridStep L N ^ 2) * (gridStep L N ^ 2 * cellInner ψ ψ) := by ring
      _ = M ^ 2 * L ^ 2 * l2Norm L ψ ^ 2 := by rw [hML, l2Norm_sq]
  have hh1_w : h1SemiNorm L w ^ 2 ≤ 2 * M ^ 2 * L ^ 4 * l2Norm L ψ ^ 2 := by
    rw [h1SemiNorm_sq, gradInner_def, edgeXInner_eq_sum, edgeYInner_eq_sum]
    have hsumX : ∑ p : ZMod N × ZMod N, gradX L w p * gradX L w p ≤
        (N : ℝ) ^ 2 * (M ^ 2 * L ^ 2 * l2Norm L ψ ^ 2) := by
      have hle : ∑ p : ZMod N × ZMod N, gradX L w p * gradX L w p ≤
          ∑ _p : ZMod N × ZMod N, M ^ 2 * L ^ 2 * l2Norm L ψ ^ 2 :=
        Finset.sum_le_sum fun p _ ↦ by simpa only [sq] using hgradX_sq p
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul,
        Nat.cast_mul] at hle
      have hcard : (N : ℝ) * (N : ℝ) = (N : ℝ) ^ 2 := (sq (N : ℝ)).symm
      rwa [hcard] at hle
    have hsumY : ∑ p : ZMod N × ZMod N, gradY L w p * gradY L w p ≤
        (N : ℝ) ^ 2 * (M ^ 2 * L ^ 2 * l2Norm L ψ ^ 2) := by
      have hle : ∑ p : ZMod N × ZMod N, gradY L w p * gradY L w p ≤
          ∑ _p : ZMod N × ZMod N, M ^ 2 * L ^ 2 * l2Norm L ψ ^ 2 :=
        Finset.sum_le_sum fun p _ ↦ by simpa only [sq] using hgradY_sq p
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul,
        Nat.cast_mul] at hle
      have hcard : (N : ℝ) * (N : ℝ) = (N : ℝ) ^ 2 := (sq (N : ℝ)).symm
      rwa [hcard] at hle
    calc
      gridStep L N ^ 2 *
          ((∑ p, gradX L w p * gradX L w p) + ∑ p, gradY L w p * gradY L w p)
        ≤ gridStep L N ^ 2 * (2 * ((N : ℝ) ^ 2 * (M ^ 2 * L ^ 2 * l2Norm L ψ ^ 2))) :=
          mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      _ = 2 * M ^ 2 * ((N : ℝ) ^ 2 * gridStep L N ^ 2) * L ^ 2 * l2Norm L ψ ^ 2 := by ring
      _ = 2 * M ^ 2 * L ^ 4 * l2Norm L ψ ^ 2 := by rw [hML]; ring
  have hyoung_grad :
      2 * (gridStep L N ^ 2 * gradInner L w φ) ≤
        (1 / α) * h1SemiNorm L w ^ 2 + α * h1SemiNorm L φ ^ 2 := by
    rw [h1SemiNorm_sq, h1SemiNorm_sq, gradInner_def, gradInner_def, gradInner_def,
      edgeXInner_eq_sum, edgeYInner_eq_sum, edgeXInner_eq_sum, edgeYInner_eq_sum,
      edgeXInner_eq_sum, edgeYInner_eq_sum]
    have hpt : ∀ a b : ℝ, 2 * a * b ≤ (1 / α) * (a * a) + α * (b * b) := fun a b ↦ by
      have hsq : 0 ≤ (a - α * b) ^ 2 / α := div_nonneg (sq_nonneg _) hα.le
      have hid : (1 / α) * (a * a) + α * (b * b) - 2 * a * b = (a - α * b) ^ 2 / α := by
        field_simp [hα.ne']; ring
      linarith
    have hx_le :
        2 * ∑ p, gradX L w p * gradX L φ p ≤
          (1 / α) * ∑ p, gradX L w p * gradX L w p + α * ∑ p, gradX L φ p * gradX L φ p := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun p _ ↦ by linarith [hpt (gradX L w p) (gradX L φ p)]
    have hy_le :
        2 * ∑ p, gradY L w p * gradY L φ p ≤
          (1 / α) * ∑ p, gradY L w p * gradY L w p + α * ∑ p, gradY L φ p * gradY L φ p := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun p _ ↦ by linarith [hpt (gradY L w p) (gradY L φ p)]
    calc
      2 * (gridStep L N ^ 2 *
          ((∑ p, gradX L w p * gradX L φ p) + ∑ p, gradY L w p * gradY L φ p))
        = gridStep L N ^ 2 *
            (2 * ((∑ p, gradX L w p * gradX L φ p) + ∑ p, gradY L w p * gradY L φ p)) := by ring
      _ ≤ gridStep L N ^ 2 *
            ((1 / α) * ((∑ p, gradX L w p * gradX L w p) + ∑ p, gradY L w p * gradY L w p) +
              α * ((∑ p, gradX L φ p * gradX L φ p) + ∑ p, gradY L φ p * gradY L φ p)) :=
          mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      _ = (1 / α) * (gridStep L N ^ 2 *
              ((∑ p, gradX L w p * gradX L w p) + ∑ p, gradY L w p * gradY L w p)) +
            α * (gridStep L N ^ 2 *
              ((∑ p, gradX L φ p * gradX L φ p) + ∑ p, gradY L φ p * gradY L φ p)) := by ring
  have hsbp := summation_by_parts_grad L w φ
  calc
    -(2 * gridStep L N ^ 2 * cellInner w (laplacianH L φ))
      = 2 * (gridStep L N ^ 2 * gradInner L w φ) := by linarith
    _ ≤ (1 / α) * h1SemiNorm L w ^ 2 + α * h1SemiNorm L φ ^ 2 := hyoung_grad
    _ ≤ (1 / α) * (2 * M ^ 2 * L ^ 4 * l2Norm L ψ ^ 2) + α * h1SemiNorm L φ ^ 2 :=
        add_le_add_left (mul_le_mul_of_nonneg_left hh1_w (by positivity)) _
    _ = ((2 * M ^ 2 * L ^ 4) / α) * l2Norm L ψ ^ 2 + α * h1SemiNorm L φ ^ 2 := by ring

end

end Papers.arxiv_2509_10180
