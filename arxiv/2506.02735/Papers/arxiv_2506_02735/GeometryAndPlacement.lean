module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Min Fu, Lipeng Zhu, and Rui Zhang, "Extremely Large-Scale Movable Antenna-Enabled Multiuser
Communications: Modeling and Optimization", arXiv:2506.02735 (v1, 2025-06-03),
https://arxiv.org/abs/2506.02735v1. Original paper copyright (c) 2025 Min Fu, Lipeng Zhu, and
Rui Zhang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic

/-!
# XL-MA Geometry, User Grid Distribution, and Placement Matrix Characterization

This module formalizes Section I notations and Sections II-A and II-B of Min Fu, Lipeng Zhu, and
Rui Zhang, *Extremely Large-Scale Movable Antenna-Enabled Multiuser Communications: Modeling and
Optimization* (`arXiv:2506.02735v1`), including Hadamard vector products, the 2D rectangular
extremely large-scale movable-antenna (XL-MA) region, uniformly sampled candidate positions,
binary antenna placement matrices, and the 3D grid-based user distribution model.

## Main declarations

* `Papers.arxiv_2506_02735.hadamardProd`, `Papers.arxiv_2506_02735.hadamardSq`,
  `Papers.arxiv_2506_02735.onesVec`: element-wise Hadamard vector product $\bm{x} \circ \bm{z}$,
  Hadamard square $\bm{x}^{\circ 2}$, and all-ones vector $\bm{1}_N$.
* `Papers.arxiv_2506_02735.maRegion`, `Papers.arxiv_2506_02735.maCandidatePos2D`,
  `Papers.arxiv_2506_02735.maCandidatePos`: 2D rectangular XL-MA movement region
  $\mathcal{C}_{\mathrm{MA}}$ in the $y$-$O$-$z$ plane and candidate positions
  $\mathbf{r}_{\tilde{n}}$.
* `Papers.arxiv_2506_02735.placementMatrix`, `Papers.arxiv_2506_02735.IsBinaryMatrix`,
  `Papers.arxiv_2506_02735.IsPlacementMatrix`, `Papers.arxiv_2506_02735.selectionVec`:
  antenna placement matrix $\bm{\Phi} \in \{0,1\}^{N \times N_0}$, candidate selection indicator
  vector $\bm{\chi} = \bm{\Phi}^{\sf T}\bm{1}_N$, bijection with injective mappings
  $\mu : \mathcal{N} \to \mathcal{N}_0$, and
  $\bm{\Phi}^{\sf T}\bm{\Phi} = \mathrm{diag}(\bm{\chi})$.
* `Papers.arxiv_2506_02735.ueRegion`, `Papers.arxiv_2506_02735.ueGridCenter3D`,
  `Papers.arxiv_2506_02735.ueGridCenter`, `Papers.arxiv_2506_02735.dist_ma_ue_ge_xMin`,
  `Papers.arxiv_2506_02735.expectedActiveUsers`: 3D user service cuboid
  $\mathcal{C}_{\mathrm{UE}}$, grid centers $\mathbf{t}_k$, minimum separation bound, and
  expected active user count $\bar{K}$.

## Source correspondence

* Section I notations: `hadamardProd`, `hadamardSq`, `onesVec`.
* Section II-A (`\label{subsec:region}`, Eq. (1)) & Appendix A: `maRegion`, `maCandidatePos2D`,
  `maCandidatePos`, `placementMatrix`, `IsPlacementMatrix`, `selectionVec`,
  `transpose_mul_self_eq_diagonal_selectionVec`.
* Section II-B:
  `ueRegion`, `ueGridCenter3D`, `ueGridCenter`, `expectedActiveUsers`.

## Formalization note

* In Section II-A (`MA_Placement.tex`, line 238), the uniform sampling intervals of
  $\mathcal{C}_{\mathrm{MA}}$ are written with denominators $K_y$ and $K_z$
  ($\Delta_{\mathrm{MA}}^y = (y_{\mathrm{MA}}^{\max} - y_{\mathrm{MA}}^{\min})/K_y$ and
  $\Delta_{\mathrm{MA}}^z = (z_{\mathrm{MA}}^{\max} - z_{\mathrm{MA}}^{\min})/K_z$), whereas
  $\mathcal{C}_{\mathrm{MA}}$ is partitioned into $N_0 = N_y \times N_z$ candidate positions;
  `maStepY` and `maStepZ` use the candidate counts $N_y$ and $N_z$, and `maLinearEquiv` uses
  stride $N_y$ (`\tilde{n} = n_y + (n_z - 1)N_y`) rather than $N_z$.
-/

@[expose] public section

namespace Papers.arxiv_2506_02735

open scoped BigOperators Matrix

/-! ### Vector and matrix notation helpers -/

section NotationHelpers

/-- Element-wise Hadamard product $\bm{x} \circ \bm{z}$ of two vectors indexed by `n`, defined by
$[\bm{x} \circ \bm{z}]_i = x_i z_i$ (canonical Mathlib pointwise multiplication `x * z`). -/
def hadamardProd {n : Type*} {R : Type*} [Mul R] (x z : n → R) : n → R := fun (i : n) ↦ x i * z i

theorem hadamardProd_def {n : Type*} {R : Type*} [Mul R] (x z : n → R) :
    hadamardProd x z = fun i ↦ x i * z i := rfl

@[simp, grind =]
theorem hadamardProd_apply {n : Type*} {R : Type*} [Mul R] (x z : n → R) (i : n) :
    hadamardProd x z i = x i * z i := rfl

/-- The Hadamard product is commutative over any commutative magma. -/
theorem hadamardProd_comm {n : Type*} {R : Type*} [CommMagma R] (x z : n → R) :
    hadamardProd x z = hadamardProd z x :=
  mul_comm x z

/-- The Hadamard product is associative over any semigroup. -/
theorem hadamardProd_assoc {n : Type*} {R : Type*} [Semigroup R] (x y z : n → R) :
    hadamardProd (hadamardProd x y) z = hadamardProd x (hadamardProd y z) :=
  mul_assoc x y z

/-- Left distributivity of the Hadamard product over vector addition. -/
theorem hadamardProd_add {n : Type*} {R : Type*} [Distrib R] (x y z : n → R) :
    hadamardProd x (y + z) = hadamardProd x y + hadamardProd x z :=
  mul_add x y z

/-- Right distributivity of the Hadamard product over vector addition. -/
theorem add_hadamardProd {n : Type*} {R : Type*} [Distrib R] (x y z : n → R) :
    hadamardProd (x + y) z = hadamardProd x z + hadamardProd y z :=
  add_mul x y z

/-- Element-wise Hadamard square $\bm{x}^{\circ 2}$ of a vector indexed by `n`, defined by
$[\bm{x}^{\circ 2}]_i = x_i \cdot x_i$. -/
def hadamardSq {n : Type*} {R : Type*} [Mul R] (x : n → R) : n → R := fun (i : n) ↦ x i * x i

theorem hadamardSq_def {n : Type*} {R : Type*} [Mul R] (x : n → R) :
    hadamardSq x = fun i ↦ x i * x i := rfl

@[simp, grind =]
theorem hadamardSq_apply {n : Type*} {R : Type*} [Mul R] (x : n → R) (i : n) :
    hadamardSq x i = x i * x i := rfl

/-- The Hadamard square $\bm{x}^{\circ 2}$ coincides with the Hadamard product $\bm{x} \circ \bm{x}$
of $\bm{x}$ with itself. -/
theorem hadamardSq_eq_hadamardProd {n : Type*} {R : Type*} [Mul R] (x : n → R) :
    hadamardSq x = hadamardProd x x := rfl

/-- The all-ones vector $\bm{1}_n$ indexed by `n` with entries in `R` (`(1 : n → R)`). -/
def onesVec (n : Type*) (R : Type*) [One R] : n → R := fun (_ : n) ↦ (1 : R)

theorem onesVec_def (n : Type*) (R : Type*) [One R] : onesVec n R = fun _ ↦ 1 := rfl

@[simp, grind =]
theorem onesVec_apply (n : Type*) (R : Type*) [One R] (i : n) : onesVec n R i = 1 := rfl

/-- Matrix element-wise Hadamard product recalled from Mathlib's `Matrix.hadamard`. -/
abbrev matrixHadamard {m n : Type*} {R : Type*} [Mul R] (A B : Matrix m n R) : Matrix m n R :=
  Matrix.hadamard A B

end NotationHelpers

/-! ### Section II-A: XL-MA region, candidate positions, and binary placement matrices -/

section XLMAModel

/-- The 2D rectangular movable-antenna region
$\mathcal{C}_{\mathrm{MA}} = \{0\} \times [y_{\mathrm{MA}}^{\min}, y_{\mathrm{MA}}^{\max}] \times
[z_{\mathrm{MA}}^{\min}, z_{\mathrm{MA}}^{\max}]$ embedded in the $y$-$O$-$z$ plane ($x = 0$) of
three-dimensional Euclidean space $\mathbb{R}^3$. -/
def maRegion (yMin yMax zMin zMax : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {r | r 0 = 0 ∧ yMin ≤ r 1 ∧ r 1 ≤ yMax ∧ zMin ≤ r 2 ∧ r 2 ≤ zMax}

theorem maRegion_def (yMin yMax zMin zMax : ℝ) :
    maRegion yMin yMax zMin zMax =
      {r | r 0 = 0 ∧ yMin ≤ r 1 ∧ r 1 ≤ yMax ∧ zMin ≤ r 2 ∧ r 2 ≤ zMax} := rfl

@[simp, grind =]
theorem mem_maRegion_iff (yMin yMax zMin zMax : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    r ∈ maRegion yMin yMax zMin zMax ↔
      r 0 = 0 ∧ yMin ≤ r 1 ∧ r 1 ≤ yMax ∧ zMin ≤ r 2 ∧ r 2 ≤ zMax := Iff.rfl

/-- Uniform sampling step
$\Delta_{\mathrm{MA}}^y = (y_{\mathrm{MA}}^{\max} - y_{\mathrm{MA}}^{\min}) / N_y$
along the horizontal $y$-axis of the XL-MA region. -/
noncomputable def maStepY (yMin yMax : ℝ) (Ny : ℕ) : ℝ := (yMax - yMin) / Ny

theorem maStepY_def (yMin yMax : ℝ) (Ny : ℕ) : maStepY yMin yMax Ny = (yMax - yMin) / Ny := rfl

/-- The horizontal sampling interval $\Delta_{\mathrm{MA}}^y$ is non-negative whenever
$y_{\mathrm{MA}}^{\min} \le y_{\mathrm{MA}}^{\max}$. -/
theorem maStepY_nonneg {yMin yMax : ℝ} (hy : yMin ≤ yMax) (Ny : ℕ) : 0 ≤ maStepY yMin yMax Ny :=
  div_nonneg (sub_nonneg.mpr hy) (Nat.cast_nonneg Ny)

/-- Uniform sampling step
$\Delta_{\mathrm{MA}}^z = (z_{\mathrm{MA}}^{\max} - z_{\mathrm{MA}}^{\min}) / N_z$
along the vertical $z$-axis of the XL-MA region. -/
noncomputable def maStepZ (zMin zMax : ℝ) (Nz : ℕ) : ℝ := (zMax - zMin) / Nz

theorem maStepZ_def (zMin zMax : ℝ) (Nz : ℕ) : maStepZ zMin zMax Nz = (zMax - zMin) / Nz := rfl

/-- The vertical sampling interval $\Delta_{\mathrm{MA}}^z$ is non-negative whenever
$z_{\mathrm{MA}}^{\min} \le z_{\mathrm{MA}}^{\max}$. -/
theorem maStepZ_nonneg {zMin zMax : ℝ} (hz : zMin ≤ zMax) (Nz : ℕ) : 0 ≤ maStepZ zMin zMax Nz :=
  div_nonneg (sub_nonneg.mpr hz) (Nat.cast_nonneg Nz)

/-- Three-dimensional Euclidean coordinates of the candidate movable-antenna position indexed by
the 2D grid pair `(ny, nz) : Fin Ny × Fin Nz`, with 0-indexed coordinates corresponding to the
midpoint offsets $((n_y : \mathbb{R}) + 1/2)\Delta_{\mathrm{MA}}^y$ and
$((n_z : \mathbb{R}) + 1/2)\Delta_{\mathrm{MA}}^z$. -/
noncomputable def maCandidatePos2D (yMin yMax zMin zMax : ℝ) {Ny Nz : ℕ}
    (ny : Fin Ny) (nz : Fin Nz) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![0, yMin + ((ny : ℝ) + 1 / 2) * maStepY yMin yMax Ny,
      zMin + ((nz : ℝ) + 1 / 2) * maStepZ zMin zMax Nz]

theorem maCandidatePos2D_def (yMin yMax zMin zMax : ℝ) {Ny Nz : ℕ}
    (ny : Fin Ny) (nz : Fin Nz) :
    maCandidatePos2D yMin yMax zMin zMax ny nz =
      WithLp.toLp 2
        ![0, yMin + ((ny : ℝ) + 1 / 2) * maStepY yMin yMax Ny,
          zMin + ((nz : ℝ) + 1 / 2) * maStepZ zMin zMax Nz] := rfl

@[simp, grind =]
theorem maCandidatePos2D_zero (yMin yMax zMin zMax : ℝ) {Ny Nz : ℕ} (ny : Fin Ny) (nz : Fin Nz) :
    maCandidatePos2D yMin yMax zMin zMax ny nz 0 = 0 := rfl

@[simp, grind =]
theorem maCandidatePos2D_one (yMin yMax zMin zMax : ℝ) {Ny Nz : ℕ} (ny : Fin Ny) (nz : Fin Nz) :
    maCandidatePos2D yMin yMax zMin zMax ny nz 1 =
      yMin + ((ny : ℝ) + 1 / 2) * maStepY yMin yMax Ny := rfl

@[simp, grind =]
theorem maCandidatePos2D_two (yMin yMax zMin zMax : ℝ) {Ny Nz : ℕ} (ny : Fin Ny) (nz : Fin Nz) :
    maCandidatePos2D yMin yMax zMin zMax ny nz 2 =
      zMin + ((nz : ℝ) + 1 / 2) * maStepZ zMin zMax Nz := rfl

/-- Canonical column-major bijection between the linear candidate index `Fin (Ny * Nz)` and the
2D grid index `Fin Ny × Fin Nz`, matching the repaired Section II-A formula
$\tilde{n} = n_y + (n_z - 1) N_y$ (0-indexed: `ny + nz * Ny`). -/
def maLinearEquiv (Ny Nz : ℕ) : Fin (Ny * Nz) ≃ Fin Ny × Fin Nz :=
  (finCongr (Nat.mul_comm Ny Nz)).trans (finProdFinEquiv.symm.trans (Equiv.prodComm _ _))

theorem maLinearEquiv_def (Ny Nz : ℕ) :
    maLinearEquiv Ny Nz =
      (finCongr (Nat.mul_comm Ny Nz)).trans (finProdFinEquiv.symm.trans (Equiv.prodComm _ _)) :=
  rfl

/-- Column-major linear index formula: the inverse of `maLinearEquiv Ny Nz` sends `(ny, nz)` to
`ny + nz * Ny`. -/
theorem maLinearEquiv_symm_val {Ny Nz : ℕ} (ny : Fin Ny) (nz : Fin Nz) :
    ((maLinearEquiv Ny Nz).symm (ny, nz)).val = ny.val + nz.val * Ny := by
  simp only [maLinearEquiv_def, Equiv.symm_trans_apply, Equiv.prodComm_symm, Equiv.prodComm_apply,
    Prod.swap, Equiv.symm_symm, finCongr_symm, finCongr_apply, Fin.val_cast,
    finProdFinEquiv, Equiv.coe_fn_mk, Nat.mul_comm]

/-- Three-dimensional Euclidean coordinate $\mathbf{r}_{\tilde{n}} \in \mathbb{R}^3$ of the
$\tilde{n}$-th candidate movable-antenna position indexed linearly by `n : Fin (Ny * Nz)`. -/
noncomputable def maCandidatePos (yMin yMax zMin zMax : ℝ) {Ny Nz : ℕ}
    (n : Fin (Ny * Nz)) : EuclideanSpace ℝ (Fin 3) :=
  maCandidatePos2D yMin yMax zMin zMax (maLinearEquiv Ny Nz n).1 (maLinearEquiv Ny Nz n).2

theorem maCandidatePos_def (yMin yMax zMin zMax : ℝ) {Ny Nz : ℕ} (n : Fin (Ny * Nz)) :
    maCandidatePos yMin yMax zMin zMax n =
      maCandidatePos2D yMin yMax zMin zMax
        (maLinearEquiv Ny Nz n).1 (maLinearEquiv Ny Nz n).2 := rfl

@[simp, grind =]
theorem maCandidatePos_zero (yMin yMax zMin zMax : ℝ) {Ny Nz : ℕ} (n : Fin (Ny * Nz)) :
    maCandidatePos yMin yMax zMin zMax n 0 = 0 := rfl

@[simp, grind =]
theorem maCandidatePos_one (yMin yMax zMin zMax : ℝ) {Ny Nz : ℕ} (n : Fin (Ny * Nz)) :
    maCandidatePos yMin yMax zMin zMax n 1 =
      yMin + (((maLinearEquiv Ny Nz n).1 : ℝ) + 1 / 2) * maStepY yMin yMax Ny := rfl

@[simp, grind =]
theorem maCandidatePos_two (yMin yMax zMin zMax : ℝ) {Ny Nz : ℕ} (n : Fin (Ny * Nz)) :
    maCandidatePos yMin yMax zMin zMax n 2 =
      zMin + (((maLinearEquiv Ny Nz n).2 : ℝ) + 1 / 2) * maStepZ zMin zMax Nz := rfl

private lemma grid_coord_bounds {aMin aMax : ℝ} {N : ℕ} (ha : aMin ≤ aMax) (i : Fin N) :
    aMin ≤ aMin + ((i : ℝ) + 1 / 2) * ((aMax - aMin) / N) ∧
      aMin + ((i : ℝ) + 1 / 2) * ((aMax - aMin) / N) ≤ aMax := by
  have hN_pos : (0 : ℝ) < (N : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h0 ↦ Fin.elim0 (h0 ▸ i))
  have hi_nonneg : (0 : ℝ) ≤ (i : ℝ) + 1 / 2 := by positivity
  have hstep_nonneg : 0 ≤ (aMax - aMin) / N :=
    div_nonneg (sub_nonneg.mpr ha) (Nat.cast_nonneg N)
  have hi_le : (i : ℝ) + 1 / 2 ≤ (N : ℝ) := by
    have h1 : (i : ℕ) + 1 ≤ N := i.isLt
    have h2 : ((i : ℝ) + 1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h1
    linarith
  refine ⟨by linarith [mul_nonneg hi_nonneg hstep_nonneg], ?_⟩
  have hmul : ((i : ℝ) + 1 / 2) * ((aMax - aMin) / N) ≤ (N : ℝ) * ((aMax - aMin) / N) :=
    mul_le_mul_of_nonneg_right hi_le hstep_nonneg
  have hcancel : (N : ℝ) * ((aMax - aMin) / N) = aMax - aMin :=
    mul_div_cancel₀ (aMax - aMin) (ne_of_gt hN_pos)
  linarith

/-- Every 2D-indexed candidate movable-antenna position lies in the rectangular region
$\mathcal{C}_{\mathrm{MA}}$ whenever $y_{\mathrm{MA}}^{\min} \le y_{\mathrm{MA}}^{\max}$ and
$z_{\mathrm{MA}}^{\min} \le z_{\mathrm{MA}}^{\max}$. -/
theorem maCandidatePos2D_mem_maRegion {yMin yMax zMin zMax : ℝ} {Ny Nz : ℕ}
    (hy : yMin ≤ yMax) (hz : zMin ≤ zMax) (ny : Fin Ny) (nz : Fin Nz) :
    maCandidatePos2D yMin yMax zMin zMax ny nz ∈ maRegion yMin yMax zMin zMax := by
  simp only [mem_maRegion_iff, maCandidatePos2D_zero, maCandidatePos2D_one, maCandidatePos2D_two,
    maStepY_def, maStepZ_def, true_and]
  exact ⟨(grid_coord_bounds hy ny).1, (grid_coord_bounds hy ny).2,
    (grid_coord_bounds hz nz).1, (grid_coord_bounds hz nz).2⟩

/-- Every linearly indexed candidate movable-antenna position $\mathbf{r}_{\tilde{n}}$ lies in
$\mathcal{C}_{\mathrm{MA}}$ whenever $y_{\mathrm{MA}}^{\min} \le y_{\mathrm{MA}}^{\max}$ and
$z_{\mathrm{MA}}^{\min} \le z_{\mathrm{MA}}^{\max}$. -/
theorem maCandidatePos_mem_maRegion {yMin yMax zMin zMax : ℝ} {Ny Nz : ℕ}
    (hy : yMin ≤ yMax) (hz : zMin ≤ zMax) (n : Fin (Ny * Nz)) :
    maCandidatePos yMin yMax zMin zMax n ∈ maRegion yMin yMax zMin zMax :=
  maCandidatePos2D_mem_maRegion hy hz (maLinearEquiv Ny Nz n).1 (maLinearEquiv Ny Nz n).2

private lemma step_le_abs_sub_of_ne {N : ℕ} {step : ℝ} (hstep : 0 ≤ step)
    {i j : Fin N} (hne : i ≠ j) :
    step ≤ |((i : ℝ) - (j : ℝ)) * step| := by
  rw [abs_mul, abs_of_nonneg hstep]
  have hij_int : (1 : ℝ) ≤ |(i : ℝ) - (j : ℝ)| := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have h1 : (i : ℕ) + 1 ≤ (j : ℕ) := hlt
      have h2 : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast h1
      rw [abs_of_neg (by linarith)]; linarith
    · have h1 : (j : ℕ) + 1 ≤ (i : ℕ) := hgt
      have h2 : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast h1
      rw [abs_of_pos (by linarith)]; linarith
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hij_int hstep

/-- Any two distinct candidate movable-antenna positions are separated by at least
$\Delta_{\mathrm{MA}}^y$ along the $y$-axis or at least $\Delta_{\mathrm{MA}}^z$ along the $z$-axis,
guaranteeing non-overlapping subarray placement when $\Delta_{\mathrm{MA}}^y$ and
$\Delta_{\mathrm{MA}}^z$ exceed the subarray dimensions. -/
theorem maCandidatePos2D_nonoverlap {yMin yMax zMin zMax : ℝ} {Ny Nz : ℕ}
    {ny ny' : Fin Ny} {nz nz' : Fin Nz} (hne : (ny, nz) ≠ (ny', nz'))
    (hy : yMin ≤ yMax) (hz : zMin ≤ zMax) :
    maStepY yMin yMax Ny ≤
        |maCandidatePos2D yMin yMax zMin zMax ny nz 1 -
          maCandidatePos2D yMin yMax zMin zMax ny' nz' 1| ∨
      maStepZ zMin zMax Nz ≤
        |maCandidatePos2D yMin yMax zMin zMax ny nz 2 -
          maCandidatePos2D yMin yMax zMin zMax ny' nz' 2| := by
  by_cases hny : ny = ny'
  · right
    have hnz : nz ≠ nz' := fun h ↦ hne (Prod.ext hny h)
    simp only [maCandidatePos2D_two]
    have hring :
        zMin + ((nz : ℝ) + 1 / 2) * maStepZ zMin zMax Nz -
          (zMin + ((nz' : ℝ) + 1 / 2) * maStepZ zMin zMax Nz) =
        ((nz : ℝ) - (nz' : ℝ)) * maStepZ zMin zMax Nz := by ring
    rw [hring]
    exact step_le_abs_sub_of_ne (maStepZ_nonneg hz Nz) hnz
  · left
    simp only [maCandidatePos2D_one]
    have hring :
        yMin + ((ny : ℝ) + 1 / 2) * maStepY yMin yMax Ny -
          (yMin + ((ny' : ℝ) + 1 / 2) * maStepY yMin yMax Ny) =
        ((ny : ℝ) - (ny' : ℝ)) * maStepY yMin yMax Ny := by ring
    rw [hring]
    exact step_le_abs_sub_of_ne (maStepY_nonneg hy Ny) hny

/-- Any two distinct linearly indexed candidate movable-antenna positions $\mathbf{r}_{\tilde{n}}$
and $\mathbf{r}_{\tilde{n}'}$ are separated by at least $\Delta_{\mathrm{MA}}^y$ along the
$y$-axis or at least $\Delta_{\mathrm{MA}}^z$ along the $z$-axis. -/
theorem maCandidatePos_nonoverlap {yMin yMax zMin zMax : ℝ} {Ny Nz : ℕ}
    {n n' : Fin (Ny * Nz)} (hne : n ≠ n') (hy : yMin ≤ yMax) (hz : zMin ≤ zMax) :
    maStepY yMin yMax Ny ≤
        |maCandidatePos yMin yMax zMin zMax n 1 -
          maCandidatePos yMin yMax zMin zMax n' 1| ∨
      maStepZ zMin zMax Nz ≤
        |maCandidatePos yMin yMax zMin zMax n 2 -
          maCandidatePos yMin yMax zMin zMax n' 2| :=
  maCandidatePos2D_nonoverlap
    (fun h ↦ hne ((maLinearEquiv Ny Nz).injective (Prod.ext (congrArg Prod.fst h)
      (congrArg Prod.snd h)))) hy hz

/-- Binary antenna placement matrix $\bm{\Phi} \in \{0,1\}^{N \times N_0}$ associated with a
position selection mapping $\mu : \mathrm{Fin}\, N \to \mathrm{Fin}\, N_0$, defined by
$[\bm{\Phi}]_{n, \tilde{n}} = 1$ if $\tilde{n} = \mu(n)$ and $0$ otherwise. -/
def placementMatrix {N N₀ : ℕ} (R : Type*) [Zero R] [One R] (μ : Fin N → Fin N₀) :
    Matrix (Fin N) (Fin N₀) R :=
  Matrix.of fun n n₀ ↦ if n₀ = μ n then (1 : R) else (0 : R)

theorem placementMatrix_def {N N₀ : ℕ} (R : Type*) [Zero R] [One R] (μ : Fin N → Fin N₀) :
    placementMatrix R μ = Matrix.of fun n n₀ ↦ if n₀ = μ n then 1 else 0 := rfl

@[simp, grind =]
theorem placementMatrix_apply {N N₀ : ℕ} (R : Type*) [Zero R] [One R]
    (μ : Fin N → Fin N₀) (n : Fin N) (n₀ : Fin N₀) :
    placementMatrix R μ n n₀ = if n₀ = μ n then 1 else 0 := rfl

/-- Predicate stating that every entry of a matrix $\bm{\Phi}$ belongs to $\{0, 1\}$. -/
def IsBinaryMatrix {m n : Type*} {R : Type*} [Zero R] [One R] (Φ : Matrix m n R) : Prop :=
  ∀ i j, Φ i j = 0 ∨ Φ i j = 1

theorem isBinaryMatrix_def {m n : Type*} {R : Type*} [Zero R] [One R] (Φ : Matrix m n R) :
    IsBinaryMatrix Φ = ∀ i j, Φ i j = 0 ∨ Φ i j = 1 := rfl

@[simp, grind =]
theorem isBinaryMatrix_iff {m n : Type*} {R : Type*} [Zero R] [One R] (Φ : Matrix m n R) :
    IsBinaryMatrix Φ ↔ ∀ i j, Φ i j = 0 ∨ Φ i j = 1 := Iff.rfl

/-- Any placement matrix constructed from a selection mapping $\mu$ is a binary matrix. -/
theorem isBinaryMatrix_placementMatrix {N N₀ : ℕ} (R : Type*) [Zero R] [One R]
    (μ : Fin N → Fin N₀) : IsBinaryMatrix (placementMatrix R μ) := by
  intro n n₀
  simp only [placementMatrix_apply]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Predicate characterizing a valid binary antenna placement matrix
$\bm{\Phi} \in \{0, 1\}^{N \times N_0}$:
1. every entry is in $\{0, 1\}$,
2. every column sum satisfies $[\bm{1}_N^{\sf T} \bm{\Phi}]_{\tilde{n}} \le 1$ (at most one subarray
   per candidate position), and
3. every row sum satisfies $[\bm{\Phi} \bm{1}_{N_0}]_n = 1$ (each subarray is placed at exactly one
   candidate position). -/
def IsPlacementMatrix {N N₀ : ℕ} (Φ : Matrix (Fin N) (Fin N₀) ℝ) : Prop :=
  IsBinaryMatrix Φ ∧
    (∀ n₀ : Fin N₀, ∑ n : Fin N, Φ n n₀ ≤ 1) ∧
    (∀ n : Fin N, ∑ n₀ : Fin N₀, Φ n n₀ = 1)

theorem isPlacementMatrix_def {N N₀ : ℕ} (Φ : Matrix (Fin N) (Fin N₀) ℝ) :
    IsPlacementMatrix Φ =
      (IsBinaryMatrix Φ ∧
        (∀ n₀ : Fin N₀, ∑ n : Fin N, Φ n n₀ ≤ 1) ∧
        (∀ n : Fin N, ∑ n₀ : Fin N₀, Φ n n₀ = 1)) := rfl

theorem isPlacementMatrix_iff {N N₀ : ℕ} (Φ : Matrix (Fin N) (Fin N₀) ℝ) :
    IsPlacementMatrix Φ ↔
      IsBinaryMatrix Φ ∧
        (∀ n₀ : Fin N₀, ∑ n : Fin N, Φ n n₀ ≤ 1) ∧
        (∀ n : Fin N, ∑ n₀ : Fin N₀, Φ n n₀ = 1) := Iff.rfl

/-- Candidate position selection indicator vector $\bm{\chi} = \bm{\Phi}^{\sf T} \bm{1}_N$
(equivalently $\bm{\chi}^{\sf T} = \bm{1}_N^{\sf T} \bm{\Phi}$), whose $\tilde{n}$-th entry is the
column sum $\sum_{n=1}^N [\bm{\Phi}]_{n, \tilde{n}}$. -/
def selectionVec {N N₀ : ℕ} (Φ : Matrix (Fin N) (Fin N₀) ℝ) : Fin N₀ → ℝ :=
  fun n₀ ↦ ∑ n : Fin N, Φ n n₀

theorem selectionVec_def {N N₀ : ℕ} (Φ : Matrix (Fin N) (Fin N₀) ℝ) :
    selectionVec Φ = fun n₀ ↦ ∑ n : Fin N, Φ n n₀ := rfl

@[simp, grind =]
theorem selectionVec_apply {N N₀ : ℕ} (Φ : Matrix (Fin N) (Fin N₀) ℝ) (n₀ : Fin N₀) :
    selectionVec Φ n₀ = ∑ n : Fin N, Φ n n₀ := rfl

/-- Every entry of a binary matrix over $\mathbb{R}$ is non-negative. -/
theorem IsBinaryMatrix.entry_nonneg {m n : Type*} {Φ : Matrix m n ℝ}
    (hbin : IsBinaryMatrix Φ) (i : m) (j : n) : 0 ≤ Φ i j := by
  rcases hbin i j with h0 | h1 <;> linarith

/-- Every entry of a binary matrix over $\mathbb{R}$ is idempotent:
$([\bm{\Phi}]_{i,j})^2 = [\bm{\Phi}]_{i,j}$. -/
theorem IsBinaryMatrix.entry_mul_self {m n : Type*} {Φ : Matrix m n ℝ}
    (hbin : IsBinaryMatrix Φ) (i : m) (j : n) : Φ i j * Φ i j = Φ i j := by
  rcases hbin i j with h0 | h1
  · simp [h0]
  · simp [h1]

/-- For any selection mapping $\mu : \mathrm{Fin}\, N \to \mathrm{Fin}\, N_0$, each row of
`placementMatrix R μ` sums to $1$. -/
theorem placementMatrix_row_sum {N N₀ : ℕ} (R : Type*) [AddCommMonoid R] [One R]
    (μ : Fin N → Fin N₀) (n : Fin N) :
    ∑ n₀ : Fin N₀, placementMatrix R μ n n₀ = 1 := by
  simp [placementMatrix_apply]

/-- For an injective selection mapping $\mu : \mathrm{Fin}\, N \to \mathrm{Fin}\, N_0$, each column
sum of `placementMatrix ℝ μ` is at most $1$. -/
theorem placementMatrix_col_sum_le_one_of_injective {N N₀ : ℕ} {μ : Fin N → Fin N₀}
    (hinj : Function.Injective μ) (n₀ : Fin N₀) :
    ∑ n : Fin N, placementMatrix ℝ μ n n₀ ≤ 1 := by
  by_cases hex : ∃ n : Fin N, μ n = n₀
  · rcases hex with ⟨n, rfl⟩
    rw [Finset.sum_eq_single n]
    · simp [placementMatrix_apply]
    · intro m _ hmn
      have hne : μ n ≠ μ m := fun h ↦ hmn (hinj h).symm
      simp [placementMatrix_apply, hne]
    · intro hn; exact False.elim (hn (Finset.mem_univ n))
  · push Not at hex
    have hzero : ∑ n : Fin N, placementMatrix ℝ μ n n₀ = 0 := by
      apply Finset.sum_eq_zero
      intro n _
      simp [placementMatrix_apply, Ne.symm (hex n)]
    linarith

/-- The placement matrix `placementMatrix ℝ μ` satisfies `IsPlacementMatrix` if and only if the
selection mapping $\mu$ is injective. -/
theorem isPlacementMatrix_placementMatrix_iff_injective {N N₀ : ℕ} (μ : Fin N → Fin N₀) :
    IsPlacementMatrix (placementMatrix ℝ μ) ↔ Function.Injective μ := by
  constructor
  · rintro ⟨_, hcol, _⟩ n₁ n₂ hμ
    by_contra hne
    have hsum := hcol (μ n₁)
    have hsub :
        placementMatrix ℝ μ n₁ (μ n₁) + placementMatrix ℝ μ n₂ (μ n₁) ≤
          ∑ n : Fin N, placementMatrix ℝ μ n (μ n₁) := by
      have hpair :
          ∑ n ∈ ({n₁, n₂} : Finset (Fin N)), placementMatrix ℝ μ n (μ n₁) ≤
            ∑ n : Fin N, placementMatrix ℝ μ n (μ n₁) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        intro i _ _
        exact (isBinaryMatrix_placementMatrix ℝ μ).entry_nonneg i (μ n₁)
      rwa [Finset.sum_pair hne] at hpair
    have hval1 : placementMatrix ℝ μ n₁ (μ n₁) = 1 := by simp [placementMatrix_apply]
    have hval2 : placementMatrix ℝ μ n₂ (μ n₁) = 1 := by simp [placementMatrix_apply, hμ]
    linarith
  · intro hinj
    exact ⟨isBinaryMatrix_placementMatrix ℝ μ,
      placementMatrix_col_sum_le_one_of_injective hinj, placementMatrix_row_sum ℝ μ⟩

private lemma eq_zero_of_sum_le_one_of_eq_one {α : Type*} [Fintype α] {f : α → ℝ}
    (hf : ∀ a, f a = 0 ∨ f a = 1) (hsum : ∑ a : α, f a ≤ 1)
    {a b : α} (hab : a ≠ b) (ha : f a = 1) : f b = 0 := by
  classical
  rcases hf b with hb0 | hb1
  · exact hb0
  · exfalso
    have hpair : f a + f b ≤ ∑ x : α, f x := by
      have hle : ∑ x ∈ ({a, b} : Finset α), f x ≤ ∑ x : α, f x := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        intro x _ _
        rcases hf x with hx0 | hx1 <;> linarith
      rwa [Finset.sum_pair hab] at hle
    linarith

/-- If $\bm{\Phi}$ is a valid placement matrix and $[\bm{\Phi}]_{n, \tilde{n}} = 1$, then all other
entries in row $n$ vanish. -/
theorem IsPlacementMatrix.eq_zero_of_row_eq_one {N N₀ : ℕ} {Φ : Matrix (Fin N) (Fin N₀) ℝ}
    (hΦ : IsPlacementMatrix Φ) {n : Fin N} {n₀ n₀' : Fin N₀}
    (hne : n₀ ≠ n₀') (h1 : Φ n n₀ = 1) : Φ n n₀' = 0 :=
  eq_zero_of_sum_le_one_of_eq_one (hΦ.1 n) (le_of_eq (hΦ.2.2 n)) hne h1

/-- If $\bm{\Phi}$ is a valid placement matrix and $[\bm{\Phi}]_{n, \tilde{n}} = 1$, then all other
entries in column $\tilde{n}$ vanish. -/
theorem IsPlacementMatrix.eq_zero_of_col_eq_one {N N₀ : ℕ} {Φ : Matrix (Fin N) (Fin N₀) ℝ}
    (hΦ : IsPlacementMatrix Φ) {n n' : Fin N} {n₀ : Fin N₀}
    (hne : n ≠ n') (h1 : Φ n n₀ = 1) : Φ n' n₀ = 0 :=
  eq_zero_of_sum_le_one_of_eq_one (fun i ↦ hΦ.1 i n₀) (hΦ.2.1 n₀) hne h1

/-- Every valid binary antenna placement matrix $\bm{\Phi}$ arises from an injective position
selection mapping $\mu : \mathrm{Fin}\, N \to \mathrm{Fin}\, N_0$. -/
theorem isPlacementMatrix_iff_exists_injective {N N₀ : ℕ} (Φ : Matrix (Fin N) (Fin N₀) ℝ) :
    IsPlacementMatrix Φ ↔
      ∃ μ : Fin N → Fin N₀, Function.Injective μ ∧ Φ = placementMatrix ℝ μ := by
  constructor
  · intro hΦ
    have hex : ∀ n : Fin N, ∃ n₀ : Fin N₀, Φ n n₀ = 1 := by
      intro n
      by_contra hnone
      push Not at hnone
      have hrow0 : ∑ n₀ : Fin N₀, Φ n n₀ = 0 := by
        apply Finset.sum_eq_zero
        intro n₀ _
        rcases hΦ.1 n n₀ with h0 | h1
        · exact h0
        · exact False.elim (hnone n₀ h1)
      linarith [hΦ.2.2 n]
    choose μ hμ using hex
    have hΦ_eq : Φ = placementMatrix ℝ μ := by
      ext n n₀
      simp only [placementMatrix_apply]
      split_ifs with h
      · subst h; exact hμ n
      · exact hΦ.eq_zero_of_row_eq_one (Ne.symm h) (hμ n)
    refine ⟨μ, ?_, hΦ_eq⟩
    rw [← isPlacementMatrix_placementMatrix_iff_injective, ← hΦ_eq]
    exact hΦ
  · rintro ⟨μ, hinj, rfl⟩
    exact (isPlacementMatrix_placementMatrix_iff_injective μ).mpr hinj

/-- Each entry of the selection indicator vector $\bm{\chi} = \bm{\Phi}^{\sf T}\bm{1}_N$ of a valid
placement matrix belongs to $\{0, 1\}$. -/
theorem selectionVec_mem_zero_one {N N₀ : ℕ} {Φ : Matrix (Fin N) (Fin N₀) ℝ}
    (hΦ : IsPlacementMatrix Φ) (n₀ : Fin N₀) :
    selectionVec Φ n₀ = 0 ∨ selectionVec Φ n₀ = 1 := by
  by_cases hex : ∃ n : Fin N, Φ n n₀ = 1
  · right
    rcases hex with ⟨n, hn⟩
    rw [selectionVec_apply, Finset.sum_eq_single n]
    · exact hn
    · intro m _ hmn
      exact hΦ.eq_zero_of_col_eq_one (Ne.symm hmn) hn
    · intro hn_mem; exact False.elim (hn_mem (Finset.mem_univ n))
  · left
    push Not at hex
    rw [selectionVec_apply]
    apply Finset.sum_eq_zero
    intro n _
    rcases hΦ.1 n n₀ with h0 | h1
    · exact h0
    · exact False.elim (hex n h1)

/-- Each entry of the selection indicator vector $\bm{\chi}$ of a valid placement matrix is
non-negative. -/
theorem selectionVec_nonneg {N N₀ : ℕ} {Φ : Matrix (Fin N) (Fin N₀) ℝ}
    (hΦ : IsPlacementMatrix Φ) (n₀ : Fin N₀) : 0 ≤ selectionVec Φ n₀ := by
  rcases selectionVec_mem_zero_one hΦ n₀ with h0 | h1 <;> linarith

/-- Each entry of the selection indicator vector $\bm{\chi}$ of a valid placement matrix is at
most $1$. -/
theorem selectionVec_le_one {N N₀ : ℕ} {Φ : Matrix (Fin N) (Fin N₀) ℝ}
    (hΦ : IsPlacementMatrix Φ) (n₀ : Fin N₀) : selectionVec Φ n₀ ≤ 1 :=
  hΦ.2.1 n₀

/-- Each entry of the selection indicator vector $\bm{\chi}$ of a valid placement matrix is
idempotent under multiplication: $\chi_{\tilde{n}} \cdot \chi_{\tilde{n}} = \chi_{\tilde{n}}$. -/
theorem selectionVec_mul_self {N N₀ : ℕ} {Φ : Matrix (Fin N) (Fin N₀) ℝ}
    (hΦ : IsPlacementMatrix Φ) (n₀ : Fin N₀) :
    selectionVec Φ n₀ * selectionVec Φ n₀ = selectionVec Φ n₀ := by
  rcases selectionVec_mem_zero_one hΦ n₀ with h0 | h1
  · rw [h0, mul_zero]
  · rw [h1, mul_one]

/-- Each entry of the selection indicator vector $\bm{\chi}$ of a valid placement matrix satisfies
$\chi_{\tilde{n}}^2 = \chi_{\tilde{n}}$. -/
theorem selectionVec_sq {N N₀ : ℕ} {Φ : Matrix (Fin N) (Fin N₀) ℝ}
    (hΦ : IsPlacementMatrix Φ) (n₀ : Fin N₀) :
    selectionVec Φ n₀ ^ 2 = selectionVec Φ n₀ := by
  rw [sq, selectionVec_mul_self hΦ n₀]

/-- The entries of the selection indicator vector $\bm{\chi} = \bm{\Phi}^{\sf T}\bm{1}_N$ of a
valid placement matrix sum to the total number of subarrays $N$. -/
theorem sum_selectionVec_eq {N N₀ : ℕ} {Φ : Matrix (Fin N) (Fin N₀) ℝ}
    (hΦ : IsPlacementMatrix Φ) :
    ∑ n₀ : Fin N₀, selectionVec Φ n₀ = (N : ℝ) := by
  simp only [selectionVec_apply]
  rw [Finset.sum_comm]
  simp [hΦ.2.2]

/-- For any valid binary placement matrix $\bm{\Phi}$, the Gram matrix $\bm{\Phi}^{\sf T}\bm{\Phi}$
is the diagonal matrix $\mathrm{diag}(\bm{1}_N^{\sf T}\bm{\Phi})$ with diagonal entries given by
`selectionVec Φ`. -/
theorem transpose_mul_self_eq_diagonal_selectionVec {N N₀ : ℕ} {Φ : Matrix (Fin N) (Fin N₀) ℝ}
    (hΦ : IsPlacementMatrix Φ) :
    Φᵀ * Φ = Matrix.diagonal (selectionVec Φ) := by
  ext n₀ n₀'
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  simp only [Matrix.transpose_apply, selectionVec_apply]
  split_ifs with h
  · subst h
    refine Finset.sum_congr rfl fun n _ ↦ hΦ.1.entry_mul_self n n₀
  · apply Finset.sum_eq_zero
    intro n _
    rcases hΦ.1 n n₀ with h0 | h1
    · simp [h0]
    · simp [hΦ.eq_zero_of_row_eq_one h h1]

end XLMAModel

/-! ### Section II-B: Grid-based 3D user distribution model -/

section UserDistributionModel

/-- Three-dimensional cuboid user service region
$\mathcal{C}_{\mathrm{UE}} = [x_{\mathrm{UE}}^{\min}, x_{\mathrm{UE}}^{\max}] \times
[y_{\mathrm{UE}}^{\min}, y_{\mathrm{UE}}^{\max}] \times
[z_{\mathrm{UE}}^{\min}, z_{\mathrm{UE}}^{\max}] \subseteq \mathbb{R}^3$. -/
def ueRegion (xMin xMax yMin yMax zMin zMax : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {t | xMin ≤ t 0 ∧ t 0 ≤ xMax ∧ yMin ≤ t 1 ∧ t 1 ≤ yMax ∧ zMin ≤ t 2 ∧ t 2 ≤ zMax}

theorem ueRegion_def (xMin xMax yMin yMax zMin zMax : ℝ) :
    ueRegion xMin xMax yMin yMax zMin zMax =
      {t | xMin ≤ t 0 ∧ t 0 ≤ xMax ∧ yMin ≤ t 1 ∧ t 1 ≤ yMax ∧ zMin ≤ t 2 ∧ t 2 ≤ zMax} := rfl

@[simp, grind =]
theorem mem_ueRegion_iff (xMin xMax yMin yMax zMin zMax : ℝ) (t : EuclideanSpace ℝ (Fin 3)) :
    t ∈ ueRegion xMin xMax yMin yMax zMin zMax ↔
      xMin ≤ t 0 ∧ t 0 ≤ xMax ∧ yMin ≤ t 1 ∧ t 1 ≤ yMax ∧ zMin ≤ t 2 ∧ t 2 ≤ zMax := Iff.rfl

/-- Uniform discretization interval
$\Delta_{\mathrm{UE}}^x = (x_{\mathrm{UE}}^{\max} - x_{\mathrm{UE}}^{\min}) / K_x$
along the $x$-axis of the user region. -/
noncomputable def ueStepX (xMin xMax : ℝ) (Kx : ℕ) : ℝ := (xMax - xMin) / Kx

theorem ueStepX_def (xMin xMax : ℝ) (Kx : ℕ) : ueStepX xMin xMax Kx = (xMax - xMin) / Kx := rfl

/-- Uniform discretization interval
$\Delta_{\mathrm{UE}}^y = (y_{\mathrm{UE}}^{\max} - y_{\mathrm{UE}}^{\min}) / K_y$
along the $y$-axis of the user region. -/
noncomputable def ueStepY (yMin yMax : ℝ) (Ky : ℕ) : ℝ := (yMax - yMin) / Ky

theorem ueStepY_def (yMin yMax : ℝ) (Ky : ℕ) : ueStepY yMin yMax Ky = (yMax - yMin) / Ky := rfl

/-- Uniform discretization interval
$\Delta_{\mathrm{UE}}^z = (z_{\mathrm{UE}}^{\max} - z_{\mathrm{UE}}^{\min}) / K_z$
along the $z$-axis of the user region. -/
noncomputable def ueStepZ (zMin zMax : ℝ) (Kz : ℕ) : ℝ := (zMax - zMin) / Kz

theorem ueStepZ_def (zMin zMax : ℝ) (Kz : ℕ) : ueStepZ zMin zMax Kz = (zMax - zMin) / Kz := rfl

/-- Three-dimensional geometric center $\mathbf{t}_k \in \mathbb{R}^3$ of the user grid cell
indexed by the 3D grid triple `(kx, ky, kz) : Fin Kx × Fin Ky × Fin Kz`. -/
noncomputable def ueGridCenter3D (xMin xMax yMin yMax zMin zMax : ℝ) {Kx Ky Kz : ℕ}
    (kx : Fin Kx) (ky : Fin Ky) (kz : Fin Kz) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![xMin + ((kx : ℝ) + 1 / 2) * ueStepX xMin xMax Kx,
      yMin + ((ky : ℝ) + 1 / 2) * ueStepY yMin yMax Ky,
      zMin + ((kz : ℝ) + 1 / 2) * ueStepZ zMin zMax Kz]

theorem ueGridCenter3D_def (xMin xMax yMin yMax zMin zMax : ℝ) {Kx Ky Kz : ℕ}
    (kx : Fin Kx) (ky : Fin Ky) (kz : Fin Kz) :
    ueGridCenter3D xMin xMax yMin yMax zMin zMax kx ky kz =
      WithLp.toLp 2
        ![xMin + ((kx : ℝ) + 1 / 2) * ueStepX xMin xMax Kx,
          yMin + ((ky : ℝ) + 1 / 2) * ueStepY yMin yMax Ky,
          zMin + ((kz : ℝ) + 1 / 2) * ueStepZ zMin zMax Kz] := rfl

@[simp, grind =]
theorem ueGridCenter3D_zero (xMin xMax yMin yMax zMin zMax : ℝ) {Kx Ky Kz : ℕ}
    (kx : Fin Kx) (ky : Fin Ky) (kz : Fin Kz) :
    ueGridCenter3D xMin xMax yMin yMax zMin zMax kx ky kz 0 =
      xMin + ((kx : ℝ) + 1 / 2) * ueStepX xMin xMax Kx := rfl

@[simp, grind =]
theorem ueGridCenter3D_one (xMin xMax yMin yMax zMin zMax : ℝ) {Kx Ky Kz : ℕ}
    (kx : Fin Kx) (ky : Fin Ky) (kz : Fin Kz) :
    ueGridCenter3D xMin xMax yMin yMax zMin zMax kx ky kz 1 =
      yMin + ((ky : ℝ) + 1 / 2) * ueStepY yMin yMax Ky := rfl

@[simp, grind =]
theorem ueGridCenter3D_two (xMin xMax yMin yMax zMin zMax : ℝ) {Kx Ky Kz : ℕ}
    (kx : Fin Kx) (ky : Fin Ky) (kz : Fin Kz) :
    ueGridCenter3D xMin xMax yMin yMax zMin zMax kx ky kz 2 =
      zMin + ((kz : ℝ) + 1 / 2) * ueStepZ zMin zMax Kz := rfl

/-- Canonical column-major bijection between the linear grid index `Fin (Kx * Ky * Kz)` and the
3D grid triple `Fin Kx × Fin Ky × Fin Kz`, matching Section II-B (`MA_Placement.tex`, line 292):
$k = k_x + (k_y - 1) K_x + (k_z - 1) K_x K_y$ (0-indexed: `kx + ky * Kx + kz * (Kx * Ky)`). -/
def ueLinearEquiv (Kx Ky Kz : ℕ) : Fin (Kx * Ky * Kz) ≃ Fin Kx × Fin Ky × Fin Kz :=
  (maLinearEquiv (Kx * Ky) Kz).trans
    ((Equiv.prodCongrLeft fun _ ↦ maLinearEquiv Kx Ky).trans (Equiv.prodAssoc _ _ _))

theorem ueLinearEquiv_def (Kx Ky Kz : ℕ) :
    ueLinearEquiv Kx Ky Kz =
      (maLinearEquiv (Kx * Ky) Kz).trans
        ((Equiv.prodCongrLeft fun _ ↦ maLinearEquiv Kx Ky).trans (Equiv.prodAssoc _ _ _)) := rfl

/-- Column-major 3D linear index formula (`MA_Placement.tex`, line 292): the inverse of
`ueLinearEquiv Kx Ky Kz` sends `(kx, ky, kz)` to `kx + ky * Kx + kz * (Kx * Ky)`. -/
theorem ueLinearEquiv_symm_val {Kx Ky Kz : ℕ} (kx : Fin Kx) (ky : Fin Ky) (kz : Fin Kz) :
    ((ueLinearEquiv Kx Ky Kz).symm (kx, ky, kz)).val =
      kx.val + ky.val * Kx + kz.val * (Kx * Ky) := by
  simp only [ueLinearEquiv_def, Equiv.symm_trans_apply, Equiv.prodAssoc_symm_apply,
    Equiv.prodCongrLeft_symm, Equiv.prodCongrLeft_apply, Function.comp_apply,
    maLinearEquiv_symm_val]

/-- Three-dimensional geometric center $\mathbf{t}_k \in \mathbb{R}^3$ of the $k$-th user grid cell
indexed linearly by `k : Fin (Kx * Ky * Kz)`. -/
noncomputable def ueGridCenter (xMin xMax yMin yMax zMin zMax : ℝ) {Kx Ky Kz : ℕ}
    (k : Fin (Kx * Ky * Kz)) : EuclideanSpace ℝ (Fin 3) :=
  ueGridCenter3D xMin xMax yMin yMax zMin zMax (ueLinearEquiv Kx Ky Kz k).1
    (ueLinearEquiv Kx Ky Kz k).2.1 (ueLinearEquiv Kx Ky Kz k).2.2

theorem ueGridCenter_def (xMin xMax yMin yMax zMin zMax : ℝ) {Kx Ky Kz : ℕ}
    (k : Fin (Kx * Ky * Kz)) :
    ueGridCenter xMin xMax yMin yMax zMin zMax k =
      ueGridCenter3D xMin xMax yMin yMax zMin zMax (ueLinearEquiv Kx Ky Kz k).1
        (ueLinearEquiv Kx Ky Kz k).2.1 (ueLinearEquiv Kx Ky Kz k).2.2 := rfl

@[simp, grind =]
theorem ueGridCenter_zero (xMin xMax yMin yMax zMin zMax : ℝ) {Kx Ky Kz : ℕ}
    (k : Fin (Kx * Ky * Kz)) :
    ueGridCenter xMin xMax yMin yMax zMin zMax k 0 =
      xMin + (((ueLinearEquiv Kx Ky Kz k).1 : ℝ) + 1 / 2) * ueStepX xMin xMax Kx := rfl

@[simp, grind =]
theorem ueGridCenter_one (xMin xMax yMin yMax zMin zMax : ℝ) {Kx Ky Kz : ℕ}
    (k : Fin (Kx * Ky * Kz)) :
    ueGridCenter xMin xMax yMin yMax zMin zMax k 1 =
      yMin + (((ueLinearEquiv Kx Ky Kz k).2.1 : ℝ) + 1 / 2) * ueStepY yMin yMax Ky := rfl

@[simp, grind =]
theorem ueGridCenter_two (xMin xMax yMin yMax zMin zMax : ℝ) {Kx Ky Kz : ℕ}
    (k : Fin (Kx * Ky * Kz)) :
    ueGridCenter xMin xMax yMin yMax zMin zMax k 2 =
      zMin + (((ueLinearEquiv Kx Ky Kz k).2.2 : ℝ) + 1 / 2) * ueStepZ zMin zMax Kz := rfl

/-- Every 3D-indexed user grid center lies in the cuboid service region $\mathcal{C}_{\mathrm{UE}}$
whenever $x_{\mathrm{UE}}^{\min} \le x_{\mathrm{UE}}^{\max}$,
$y_{\mathrm{UE}}^{\min} \le y_{\mathrm{UE}}^{\max}$, and
$z_{\mathrm{UE}}^{\min} \le z_{\mathrm{UE}}^{\max}$. -/
theorem ueGridCenter3D_mem_ueRegion {xMin xMax yMin yMax zMin zMax : ℝ} {Kx Ky Kz : ℕ}
    (hx : xMin ≤ xMax) (hy : yMin ≤ yMax) (hz : zMin ≤ zMax)
    (kx : Fin Kx) (ky : Fin Ky) (kz : Fin Kz) :
    ueGridCenter3D xMin xMax yMin yMax zMin zMax kx ky kz ∈
      ueRegion xMin xMax yMin yMax zMin zMax := by
  simp only [mem_ueRegion_iff, ueGridCenter3D_zero, ueGridCenter3D_one, ueGridCenter3D_two,
    ueStepX_def, ueStepY_def, ueStepZ_def]
  exact ⟨(grid_coord_bounds hx kx).1, (grid_coord_bounds hx kx).2,
    (grid_coord_bounds hy ky).1, (grid_coord_bounds hy ky).2,
    (grid_coord_bounds hz kz).1, (grid_coord_bounds hz kz).2⟩

/-- Every linearly indexed user grid center $\mathbf{t}_k$ lies in $\mathcal{C}_{\mathrm{UE}}$
whenever $x_{\mathrm{UE}}^{\min} \le x_{\mathrm{UE}}^{\max}$,
$y_{\mathrm{UE}}^{\min} \le y_{\mathrm{UE}}^{\max}$, and
$z_{\mathrm{UE}}^{\min} \le z_{\mathrm{UE}}^{\max}$. -/
theorem ueGridCenter_mem_ueRegion {xMin xMax yMin yMax zMin zMax : ℝ} {Kx Ky Kz : ℕ}
    (hx : xMin ≤ xMax) (hy : yMin ≤ yMax) (hz : zMin ≤ zMax)
    (k : Fin (Kx * Ky * Kz)) :
    ueGridCenter xMin xMax yMin yMax zMin zMax k ∈
      ueRegion xMin xMax yMin yMax zMin zMax :=
  ueGridCenter3D_mem_ueRegion hx hy hz
    (ueLinearEquiv Kx Ky Kz k).1
    (ueLinearEquiv Kx Ky Kz k).2.1
    (ueLinearEquiv Kx Ky Kz k).2.2

/-- The Euclidean distance $\|\mathbf{t} - \mathbf{r}\|$ between any point
$\mathbf{r} \in \mathcal{C}_{\mathrm{MA}}$ (lying in the plane $x = 0$) and any point
$\mathbf{t} \in \mathcal{C}_{\mathrm{UE}}$ (lying in the half-space $x \ge x_{\mathrm{UE}}^{\min}$)
is at least $x_{\mathrm{UE}}^{\min}$. -/
theorem dist_ma_ue_ge_xMin {yMinM yMaxM zMinM zMaxM xMinU xMaxU yMinU yMaxU zMinU zMaxU : ℝ}
    {r t : EuclideanSpace ℝ (Fin 3)}
    (hr : r ∈ maRegion yMinM yMaxM zMinM zMaxM)
    (ht : t ∈ ueRegion xMinU xMaxU yMinU yMaxU zMinU zMaxU) :
    xMinU ≤ ‖t - r‖ := by
  have hr0 : r 0 = 0 := hr.1
  have ht0 : xMinU ≤ t 0 := ht.1
  have hcoord : ‖(t - r) 0‖ ≤ ‖t - r‖ := PiLp.norm_apply_le (t - r) 0
  have hval : (t - r) 0 = t 0 := by simp [hr0]
  rw [hval, Real.norm_eq_abs] at hcoord
  exact le_trans ht0 (le_trans (le_abs_self (t 0)) hcoord)

/-- When $x_{\mathrm{UE}}^{\min} > 0$, any user location $\mathbf{t} \in \mathcal{C}_{\mathrm{UE}}$
lies at strictly positive distance from any antenna location
$\mathbf{r} \in \mathcal{C}_{\mathrm{MA}}$, and in particular $\mathbf{t} \ne \mathbf{r}$. -/
theorem ma_ne_ue_of_xMin_pos {yMinM yMaxM zMinM zMaxM xMinU xMaxU yMinU yMaxU zMinU zMaxU : ℝ}
    {r t : EuclideanSpace ℝ (Fin 3)}
    (hr : r ∈ maRegion yMinM yMaxM zMinM zMaxM)
    (ht : t ∈ ueRegion xMinU xMaxU yMinU yMaxU zMinU zMaxU)
    (hxMin : 0 < xMinU) :
    0 < ‖t - r‖ ∧ t ≠ r := by
  have hpos : 0 < ‖t - r‖ := lt_of_lt_of_le hxMin (dist_ma_ue_ge_xMin hr ht)
  exact ⟨hpos, sub_ne_zero.mp (norm_pos_iff.mp hpos)⟩

/-- Expected number of active users $\bar{K} = \sum_{k=1}^K \rho_k$ over a typical resource block,
given the per-grid activation probabilities $\rho_k \in [0, 1]$. -/
def expectedActiveUsers {K : ℕ} (ρ : Fin K → ℝ) : ℝ := ∑ k : Fin K, ρ k

theorem expectedActiveUsers_def {K : ℕ} (ρ : Fin K → ℝ) :
    expectedActiveUsers ρ = ∑ k : Fin K, ρ k := rfl

/-- The expected number of active users $\bar{K}$ is non-negative whenever all grid activation
probabilities satisfy $\rho_k \ge 0$. -/
theorem expectedActiveUsers_nonneg {K : ℕ} {ρ : Fin K → ℝ} (hρ : ∀ k, 0 ≤ ρ k) :
    0 ≤ expectedActiveUsers ρ :=
  Finset.sum_nonneg fun k _ ↦ hρ k

/-- The expected number of active users $\bar{K}$ is at most the total number of grids $K$ whenever
all grid activation probabilities satisfy $\rho_k \le 1$. -/
theorem expectedActiveUsers_le {K : ℕ} {ρ : Fin K → ℝ} (hρ : ∀ k, ρ k ≤ 1) :
    expectedActiveUsers ρ ≤ (K : ℝ) := by
  calc
    expectedActiveUsers ρ = ∑ k : Fin K, ρ k := rfl
    _ ≤ ∑ _k : Fin K, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ hρ k
    _ = (K : ℝ) := by simp

end UserDistributionModel

end Papers.arxiv_2506_02735
