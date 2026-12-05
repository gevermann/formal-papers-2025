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

public import Papers.arxiv_2509_10180.VariationalReduction

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.MetricSpace.Bounded

/-! # First-Order Backward Euler Scheme and Shared Discrete Variational Calculus

This module formalizes Section 3.1 of Zhang and Wang (`arXiv:2509.10180v1`), establishing mass
conservation, conditional unique solvability, discrete energy dissipation, and whole-sequence
convergence to equilibrium via the real-analytic Łojasiewicz inequality for the fully discrete
first-order backward Euler scheme, together with shared linearity, polarization, Taylor remainder,
and Euler–Lagrange lemmas reused across Sections 3.2, 3.3, and 4.

## Main declarations

- `invNegLaplacian_add_of_mem`, `invNegLaplacian_sub_of_mem`, `invNegLaplacian_smul_of_mem`,
  `hMinus1Norm_sq_polarization`, `cellInner_sub_polarization`, `cellInner_gridConv_polarization`,
  `nonlocal_diff_quad_nonneg`, `HasBoundedSecondDeriv.abs_deriv_sub_le`,
  `HasBoundedSecondDeriv.abs_taylor_rem_le`, `continuous_hMinus1Norm_sq_fromReduced`,
  `laplacianH_shifted_grad_eq_zero_iff`: shared discrete calculus and variational helpers.
- `IsBackwardEulerStep`, `IsBackwardEulerSeq`, `IsBackwardEulerMatrixStep`,
  `isBackwardEulerMatrixStep_iff_step`: first-order backward Euler scheme Eq. (3.2) and matrix
  form Eq. (3.9).
- `IsBackwardEulerStep.mass_conservation`, `existsUnique_backwardEulerStep`,
  `IsBackwardEulerStep.energy_dissipation`, `exists_backwardEulerSeq`: Theorem 3.3 (`\label{the4}`)
  and infinite-trajectory existence producer.
- `backwardEulerSeq_tendsto_steadyState`: Theorem 3.4 (`\label{the2}`).

## Source correspondence

- Section 3.1, Eq. (3.2)–(3.15), Theorem 3.3 (`\label{the4}`), Theorem 3.4 (`\label{the2}`)
  (`NCHV3.tex`, lines 376–530).
-/

public section

namespace Papers.arxiv_2509_10180

noncomputable section

open scoped BigOperators Gradient Matrix
open Filter Topology

/-! ### Shared Linearity, Calculus, Polarization, and Variational Helpers -/

theorem cellInner_sub_left {N : ℕ} [NeZero N] (φ₁ φ₂ ψ : CellGrid N) :
    cellInner (φ₁ - φ₂) ψ = cellInner φ₁ ψ - cellInner φ₂ ψ := by
  rw [show φ₁ - φ₂ = φ₁ + (-φ₂) from sub_eq_add_neg _ _, cellInner_add_left, cellInner_neg_left,
    sub_eq_add_neg]

theorem cellInner_sub_right {N : ℕ} [NeZero N] (φ ψ₁ ψ₂ : CellGrid N) :
    cellInner φ (ψ₁ - ψ₂) = cellInner φ ψ₁ - cellInner φ ψ₂ := by
  rw [cellInner_comm, cellInner_sub_left, cellInner_comm ψ₁ φ, cellInner_comm ψ₂ φ]

theorem sub_mem_zeroMeanSubspace_of_mass_eq {N : ℕ} [NeZero N] {u v : CellGrid N}
    (hm : cellInner u (oneCellGrid N) = cellInner v (oneCellGrid N)) :
    u - v ∈ zeroMeanSubspace N := by
  rw [mem_zeroMeanSubspace_iff, cellInner_sub_left, hm, sub_self]

theorem fromReduced_zero_zero {N : ℕ} [NeZero N] :
    fromReduced (0 : CellGrid N) 0 = 0 := by
  funext p
  rw [fromReduced_apply_eq]
  simp [cellInner_def]

theorem fromReduced_zero_add {N : ℕ} [NeZero N]
    (v₁ v₂ : EuclideanSpace ℝ (Fin (reducedDim N))) :
    fromReduced (0 : CellGrid N) (v₁ + v₂) = fromReduced 0 v₁ + fromReduced 0 v₂ := by
  funext p
  simp [fromReduced_apply_eq, cellInner_def, map_add]

theorem fromReduced_zero_smul {N : ℕ} [NeZero N] (r : ℝ)
    (v : EuclideanSpace ℝ (Fin (reducedDim N))) :
    fromReduced (0 : CellGrid N) (r • v) = r • fromReduced 0 v := by
  funext p
  simp [fromReduced_apply_eq, cellInner_def, map_smul]

theorem fromReduced_zero_mem_zeroMeanSubspace {N : ℕ} [NeZero N]
    (v : EuclideanSpace ℝ (Fin (reducedDim N))) :
    fromReduced (0 : CellGrid N) v ∈ zeroMeanSubspace N := by
  rw [mem_zeroMeanSubspace_iff]
  have hm := cellInner_fromReduced_oneCellGrid (0 : CellGrid N) v
  simpa [cellInner_def] using hm

theorem fromReduced_sub_self {N : ℕ} [NeZero N] (u_ref : CellGrid N)
    (y : EuclideanSpace ℝ (Fin (reducedDim N))) :
    fromReduced u_ref y - u_ref = fromReduced 0 (y - toReduced u_ref) := by
  have hm_lhs : cellInner (fromReduced u_ref y - u_ref) (oneCellGrid N) =
      cellInner (0 : CellGrid N) (oneCellGrid N) := by
    rw [cellInner_sub_left, cellInner_fromReduced_oneCellGrid, sub_self]
    simp [cellInner_def]
  rw [← fromReduced_toReduced_of_mass_eq hm_lhs, toReduced_sub, toReduced_fromReduced]

theorem toReduced_oneCellGrid {N : ℕ} [NeZero N] :
    toReduced (oneCellGrid N) = 0 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hf : fromReduced (oneCellGrid N) 0 = oneCellGrid N := by
    funext p
    rw [fromReduced_apply_eq, map_zero, add_zero]
    have hc : cellInner (oneCellGrid N) (oneCellGrid N) = (N : ℝ) ^ 2 := by
      simp [cellInner_def, Fintype.card_prod, ZMod.card, sq]
    rw [hc, div_self (pow_ne_zero 2 hN), oneCellGrid_apply]
  calc toReduced (oneCellGrid N) = toReduced (fromReduced (oneCellGrid N) 0) := by rw [hf]
    _ = 0 := toReduced_fromReduced _ 0

theorem toReduced_zeroMeanProj {N : ℕ} [NeZero N] (u : CellGrid N) :
    toReduced (zeroMeanProj N u).1 = toReduced u := by
  have hrew : (zeroMeanProj N u).1 =
      u - (cellInner u (oneCellGrid N) / ((N : ℝ) ^ 2)) • oneCellGrid N := by
    funext p; simp
  rw [hrew, toReduced_sub, toReduced_smul, toReduced_oneCellGrid, smul_zero, sub_zero]

theorem ne_zero_toReduced_of_mem_zeroMeanSubspace {N : ℕ} [NeZero N] {ψ : CellGrid N}
    (hψ : ψ ∈ zeroMeanSubspace N) (hne : ψ ≠ 0) :
    toReduced ψ ≠ 0 := by
  intro h0
  have hm : cellInner ψ (oneCellGrid N) = cellInner (0 : CellGrid N) (oneCellGrid N) := by
    rw [mem_zeroMeanSubspace_iff.mp hψ]; simp [cellInner_def]
  have hψ0 := fromReduced_toReduced_of_mass_eq hm
  rw [h0, fromReduced_zero_zero] at hψ0
  exact hne hψ0.symm

theorem invNegLaplacian_zero {L : ℝ} (hL : 0 < L) {N : ℕ} [NeZero N] :
    invNegLaplacian L hL (0 : CellGrid N) = 0 :=
  (negLaplacian_eq_zero_iff_of_mem_zeroMeanSubspace hL
    (invNegLaplacian_mem_zeroMeanSubspace L hL 0)).mp
    (negLaplacian_invNegLaplacian_of_mem_zeroMeanSubspace L hL (Submodule.zero_mem _))

theorem invNegLaplacian_add_of_mem {L : ℝ} (hL : 0 < L) {N : ℕ} [NeZero N]
    {u v : CellGrid N} (hu : u ∈ zeroMeanSubspace N) (hv : v ∈ zeroMeanSubspace N) :
    invNegLaplacian L hL (u + v) = invNegLaplacian L hL u + invNegLaplacian L hL v := by
  refine sub_eq_zero.mp ((negLaplacian_eq_zero_iff_of_mem_zeroMeanSubspace hL
    (Submodule.sub_mem _ (invNegLaplacian_mem_zeroMeanSubspace L hL _)
      (Submodule.add_mem _ (invNegLaplacian_mem_zeroMeanSubspace L hL _)
        (invNegLaplacian_mem_zeroMeanSubspace L hL _)))).mp ?_)
  funext p
  have ha := congrFun (negLaplacian_invNegLaplacian_of_mem_zeroMeanSubspace L hL
    (Submodule.add_mem _ hu hv)) p
  have hb := congrFun (negLaplacian_invNegLaplacian_of_mem_zeroMeanSubspace L hL hu) p
  have hc := congrFun (negLaplacian_invNegLaplacian_of_mem_zeroMeanSubspace L hL hv) p
  simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, laplacianH_sub,
    laplacianH_add] at ha hb hc ⊢
  linarith

theorem invNegLaplacian_smul_of_mem {L : ℝ} (hL : 0 < L) {N : ℕ} [NeZero N] (c : ℝ)
    {u : CellGrid N} (hu : u ∈ zeroMeanSubspace N) :
    invNegLaplacian L hL (c • u) = c • invNegLaplacian L hL u := by
  refine sub_eq_zero.mp ((negLaplacian_eq_zero_iff_of_mem_zeroMeanSubspace hL
    (Submodule.sub_mem _ (invNegLaplacian_mem_zeroMeanSubspace L hL _)
      (Submodule.smul_mem _ c (invNegLaplacian_mem_zeroMeanSubspace L hL _)))).mp ?_)
  funext p
  have ha := congrFun (negLaplacian_invNegLaplacian_of_mem_zeroMeanSubspace L hL
    (Submodule.smul_mem _ c hu)) p
  have hb := congrFun (negLaplacian_invNegLaplacian_of_mem_zeroMeanSubspace L hL hu) p
  simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.zero_apply, laplacianH_sub,
    laplacianH_smul] at ha hb ⊢
  have hmul := congrArg (c * ·) hb
  linarith

theorem invNegLaplacian_sub_of_mem {L : ℝ} (hL : 0 < L) {N : ℕ} [NeZero N]
    {u v : CellGrid N} (hu : u ∈ zeroMeanSubspace N) (hv : v ∈ zeroMeanSubspace N) :
    invNegLaplacian L hL (u - v) = invNegLaplacian L hL u - invNegLaplacian L hL v := by
  have hrew : u - v = u + (-1 : ℝ) • v := by funext p; simp [sub_eq_add_neg]
  rw [hrew, invNegLaplacian_add_of_mem hL hu (Submodule.smul_mem _ (-1) hv),
    invNegLaplacian_smul_of_mem hL (-1) hv]
  funext p; simp [sub_eq_add_neg]

theorem hMinus1Norm_sq_polarization {L : ℝ} (hL : 0 < L) {N : ℕ} [NeZero N]
    {w₁ w₂ : CellGrid N} (hw₁ : w₁ ∈ zeroMeanSubspace N) (hw₂ : w₂ ∈ zeroMeanSubspace N) :
    2 * (gridStep L N ^ 2 * cellInner (invNegLaplacian L hL (w₁ - w₂)) w₁) =
      hMinus1Norm L hL w₁ ^ 2 - hMinus1Norm L hL w₂ ^ 2 +
        hMinus1Norm L hL (w₁ - w₂) ^ 2 := by
  have hsub : w₁ - w₂ ∈ zeroMeanSubspace N := Submodule.sub_mem _ hw₁ hw₂
  rw [hMinus1Norm_sq_of_mem_zeroMeanSubspace L hL hw₁,
    hMinus1Norm_sq_of_mem_zeroMeanSubspace L hL hw₂,
    hMinus1Norm_sq_of_mem_zeroMeanSubspace L hL hsub,
    invNegLaplacian_sub_of_mem hL hw₁ hw₂, cellInner_sub_left, cellInner_sub_left,
    cellInner_sub_right, cellInner_sub_right]
  have hsymm : cellInner (invNegLaplacian L hL w₂) w₁ = cellInner (invNegLaplacian L hL w₁) w₂ := by
    rw [cellInner_invNegLaplacian_symm L hL hw₂ hw₁, cellInner_comm]
  rw [hsymm]
  ring

theorem cellInner_sub_polarization {N : ℕ} [NeZero N] (u v : CellGrid N) :
    2 * cellInner u (u - v) = cellInner u u - cellInner v v + cellInner (u - v) (u - v) := by
  simp only [cellInner_def, Pi.sub_apply]
  have hpt : ∀ a b : ℝ, a * (a - b) = (1 / 2 : ℝ) * (a * a - b * b + (a - b) * (a - b)) :=
    fun _ _ ↦ by ring
  simp_rw [hpt, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

theorem gridConv_sub (L : ℝ) {N : ℕ} [NeZero N] (J : VertexGrid N) (u v : CellGrid N) :
    gridConv L J (u - v) = gridConv L J u - gridConv L J v := by
  funext p
  simp only [gridConv_apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem gridConv_add (L : ℝ) {N : ℕ} [NeZero N] (J : VertexGrid N) (u v : CellGrid N) :
    gridConv L J (u + v) = gridConv L J u + gridConv L J v := by
  funext p
  simp only [gridConv_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem gridConv_smul (L : ℝ) {N : ℕ} [NeZero N] (J : VertexGrid N) (c : ℝ) (u : CellGrid N) :
    gridConv L J (c • u) = c • gridConv L J u := by
  funext p
  simp only [gridConv_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem cellInner_gridConv_polarization (L : ℝ) {N : ℕ} [NeZero N] {J : VertexGrid N}
    (hJ_even : IsEvenVertex J) (u v : CellGrid N) :
    2 * cellInner (gridConv L J u) (u - v) =
      cellInner u (gridConv L J u) - cellInner v (gridConv L J v) +
        cellInner (u - v) (gridConv L J (u - v)) := by
  have hsymm : cellInner u (gridConv L J v) = cellInner v (gridConv L J u) := by
    rw [cellInner_comm, gridConv_inner_symm L hJ_even v u, cellInner_comm]
  rw [gridConv_sub, cellInner_sub_right, cellInner_sub_left, cellInner_sub_right,
    cellInner_sub_right, cellInner_comm (gridConv L J u) u, cellInner_comm (gridConv L J u) v,
    hsymm]
  ring

theorem nonlocal_diff_quad_nonneg (L : ℝ) {N : ℕ} [NeZero N] {J : VertexGrid N}
    (hJ_nn : ∀ q, 0 ≤ J q) (w : CellGrid N) :
    0 ≤ convOne L J * cellInner w w - cellInner w (gridConv L J w) := by
  have habs := abs_cellInner_gridConv_le L hJ_nn w w one_pos
  have h1 : (1 / 2 : ℝ) * cellInner w w + (1 / (2 * (1 : ℝ))) * cellInner w w = cellInner w w := by
    ring
  rw [h1] at habs
  linarith [le_of_abs_le habs]

theorem norm_sq_toReduced_le_cellInner {N : ℕ} [NeZero N] (w : CellGrid N) :
    ‖toReduced w‖ ^ 2 ≤ cellInner w w := by
  rw [norm_sq_toReduced]
  set m := cellInner w (oneCellGrid N) / ((N : ℝ) ^ 2)
  set z := (zeroMeanProj N w).1
  have hz : cellInner z (oneCellGrid N) = 0 := mem_zeroMeanSubspace_iff.mp (zeroMeanProj N w).2
  have hw : w = z + m • oneCellGrid N := by funext p; simp [z, m]
  have hexp : cellInner w w =
      cellInner z z + m ^ 2 * cellInner (oneCellGrid N) (oneCellGrid N) := by
    rw [hw, cellInner_add_left, cellInner_add_right, cellInner_add_right,
      cellInner_smul_right, cellInner_smul_left, cellInner_smul_left, cellInner_smul_right,
      cellInner_comm (oneCellGrid N) z, hz]
    ring
  rw [hexp]
  have hnn : 0 ≤ m ^ 2 * cellInner (oneCellGrid N) (oneCellGrid N) :=
    mul_nonneg (sq_nonneg m) (cellInner_self_nonneg _)
  linarith

theorem norm_toReduced_gridConv_le (L : ℝ) {N : ℕ} [NeZero N] {J : VertexGrid N}
    (hJ_nn : ∀ q, 0 ≤ J q) {δ : CellGrid N} (hδ : δ ∈ zeroMeanSubspace N) :
    ‖toReduced (gridConv L J δ)‖ ≤ (convOne L J + 1) * ‖toReduced δ‖ := by
  have hc1_nn : 0 ≤ convOne L J := by
    rw [convOne_def]
    exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun q _ ↦ hJ_nn q)
  set w := gridConv L J δ
  have hα_pos : 0 < 1 / (convOne L J + 1) := by positivity
  have habs := abs_cellInner_gridConv_le L hJ_nn w δ hα_pos
  have hself : cellInner w w ≤ |cellInner w (gridConv L J δ)| := le_abs_self (cellInner w w)
  have hrhs :
      convOne L J * ((1 / (convOne L J + 1) / 2) * cellInner w w +
        (1 / (2 * (1 / (convOne L J + 1)))) * cellInner δ δ) =
      (convOne L J / (2 * (convOne L J + 1))) * cellInner w w +
        (convOne L J * (convOne L J + 1) / 2) * cellInner δ δ := by
    field_simp [(by positivity : convOne L J + 1 ≠ 0)]
  rw [hrhs] at habs
  have hcoeff1 : convOne L J / (2 * (convOne L J + 1)) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity : 0 < 2 * (convOne L J + 1))]
    linarith
  have hw_le : cellInner w w ≤ (convOne L J + 1) ^ 2 * cellInner δ δ := by
    have hmul1 := mul_le_mul_of_nonneg_right hcoeff1 (cellInner_self_nonneg w)
    have h2 : convOne L J * (convOne L J + 1) ≤ (convOne L J + 1) ^ 2 := by nlinarith
    have hmul2 := mul_le_mul_of_nonneg_right h2 (cellInner_self_nonneg δ)
    linarith
  have hsq : ‖toReduced w‖ ^ 2 ≤ ((convOne L J + 1) * ‖toReduced δ‖) ^ 2 := by
    calc ‖toReduced w‖ ^ 2 ≤ cellInner w w := norm_sq_toReduced_le_cellInner w
      _ ≤ (convOne L J + 1) ^ 2 * cellInner δ δ := hw_le
      _ = ((convOne L J + 1) * ‖toReduced δ‖) ^ 2 := by
          rw [← norm_sq_toReduced_of_mem_zeroMeanSubspace hδ]; ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

theorem HasBoundedSecondDeriv.pos {f : ℝ → ℝ} {β : ℝ} (hf : HasBoundedSecondDeriv f β) :
    0 < β :=
  (hasBoundedSecondDeriv_iff.mp hf).1

theorem HasBoundedSecondDeriv.abs_deriv_sub_le {f : ℝ → ℝ} {β : ℝ}
    (hf : HasBoundedSecondDeriv f β) (a b : ℝ) :
    |deriv f a - deriv f b| ≤ β * |a - b| := by
  rcases hasBoundedSecondDeriv_iff.mp hf with ⟨_, hcd, hbnd⟩
  have hdiff1 : ContDiff ℝ 1 (deriv f) := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ∞) + 1 by rfl, contDiff_succ_iff_deriv] at hcd
    exact hcd.2.2
  have hd : ∀ x, HasDerivAt (deriv f) (deriv (deriv f) x) x := fun x ↦
    (hdiff1.differentiable one_ne_zero x).hasDerivAt
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope (deriv f) (deriv (deriv f)) hlt
      hdiff1.continuous.continuousOn (fun x _ ↦ hd x)
    have heq : deriv f b - deriv f a = deriv (deriv f) c * (b - a) :=
      (eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hslope |>.symm
    rw [abs_sub_comm, heq, abs_mul, abs_sub_comm]
    exact mul_le_mul_of_nonneg_right (hbnd c) (abs_nonneg _)
  · simp
  · obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope (deriv f) (deriv (deriv f)) hgt
      hdiff1.continuous.continuousOn (fun x _ ↦ hd x)
    have heq : deriv f a - deriv f b = deriv (deriv f) c * (a - b) :=
      (eq_div_iff (sub_ne_zero.mpr hgt.ne')).mp hslope |>.symm
    rw [heq, abs_mul]
    exact mul_le_mul_of_nonneg_right (hbnd c) (abs_nonneg _)

theorem HasBoundedSecondDeriv.abs_taylor_rem_le {f : ℝ → ℝ} {β : ℝ}
    (hf : HasBoundedSecondDeriv f β) (a b : ℝ) :
    |f a - f b - deriv f b * (a - b)| ≤ (β / 2) * (a - b) ^ 2 := by
  rcases hasBoundedSecondDeriv_iff.mp hf with ⟨_, hcd, _⟩
  have hdiff0 : Differentiable ℝ f := hcd.differentiable (by decide)
  let g : ℝ → ℝ := fun t ↦ f (b + t * (a - b)) - f b - t * (deriv f b * (a - b))
  let g' : ℝ → ℝ := fun t ↦ (deriv f (b + t * (a - b)) - deriv f b) * (a - b)
  have hgd : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦ by
    have hlin : HasDerivAt (fun s ↦ b + s * (a - b)) (a - b) t := by
      simpa using ((hasDerivAt_id t).mul_const (a - b)).const_add b
    have hcomp := (hdiff0 (b + t * (a - b))).hasDerivAt.comp t hlin
    have hsub := (hcomp.sub_const (f b)).sub ((hasDerivAt_id t).mul_const (deriv f b * (a - b)))
    exact hsub.congr_deriv (by simp [g']; ring)
  have hgc : ContinuousOn g (Set.Icc 0 1) :=
    (continuous_iff_continuousAt.mpr fun t ↦ (hgd t).continuousAt).continuousOn
  let q : ℝ → ℝ := fun t ↦ t ^ 2
  have hqd : ∀ t : ℝ, HasDerivAt q (2 * t) t := fun t ↦ by
    simpa using hasDerivAt_pow 2 t
  obtain ⟨c, hc, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope g g' zero_lt_one hgc
    (fun t _ ↦ hgd t) q (fun t ↦ 2 * t) (continuous_pow 2).continuousOn (fun t _ ↦ hqd t)
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 : g 1 = f a - f b - deriv f b * (a - b) := by simp [g]
  have hq01 : q 1 - q 0 = 1 := by simp [q]
  rw [hq01, one_mul, hg0, sub_zero, hg1] at hratio
  have habs_g' : |g' c| ≤ (2 * c) * ((β / 2) * (a - b) ^ 2) := by
    dsimp only [g']
    rw [abs_mul]
    have hlip := hf.abs_deriv_sub_le (b + c * (a - b)) b
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hc.1] at hlip
    calc |deriv f (b + c * (a - b)) - deriv f b| * |a - b|
        ≤ (β * (c * |a - b|)) * |a - b| := mul_le_mul_of_nonneg_right hlip (abs_nonneg _)
      _ = (2 * c) * ((β / 2) * |a - b| ^ 2) := by ring
      _ = (2 * c) * ((β / 2) * (a - b) ^ 2) := by rw [sq_abs]
  have hpos2c : 0 < 2 * c := by linarith [hc.1]
  have habs_eq : (2 * c) * |f a - f b - deriv f b * (a - b)| = |g' c| := by
    rw [hratio, abs_mul, abs_of_pos hpos2c, mul_comm]
  nlinarith

theorem continuous_hMinus1Norm_sq_fromReduced {L : ℝ} (hL : 0 < L) {N : ℕ} [NeZero N]
    (u_ref : CellGrid N) :
    Continuous (fun y : EuclideanSpace ℝ (Fin (reducedDim N)) ↦
      hMinus1Norm L hL (fromReduced u_ref y - u_ref) ^ 2) := by
  let Tlin : EuclideanSpace ℝ (Fin (reducedDim N)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (reducedDim N)) :=
    { toFun := fun v ↦ toReduced (invNegLaplacian L hL (fromReduced 0 v))
      map_add' := fun v₁ v₂ ↦ by
        rw [fromReduced_zero_add,
          invNegLaplacian_add_of_mem hL (fromReduced_zero_mem_zeroMeanSubspace v₁)
            (fromReduced_zero_mem_zeroMeanSubspace v₂), toReduced_add]
      map_smul' := fun r v ↦ by
        simp only [RingHom.id_apply]
        rw [fromReduced_zero_smul,
          invNegLaplacian_smul_of_mem hL r (fromReduced_zero_mem_zeroMeanSubspace v),
          toReduced_smul] }
  have heq_q : (fun y ↦ hMinus1Norm L hL (fromReduced u_ref y - u_ref) ^ 2) =
      fun y ↦ gridStep L N ^ 2 *
        inner ℝ (Tlin.toContinuousLinearMap (y - toReduced u_ref))
          (y - toReduced u_ref) := by
    funext y
    have hm0 := fromReduced_zero_mem_zeroMeanSubspace (y - toReduced u_ref)
    rw [fromReduced_sub_self, hMinus1Norm_sq_of_mem_zeroMeanSubspace L hL hm0]
    have hinner := inner_toReduced
      (invNegLaplacian L hL (fromReduced 0 (y - toReduced u_ref)))
      (fromReduced 0 (y - toReduced u_ref))
    rw [zeroMeanProj_eq_self (invNegLaplacian_mem_zeroMeanSubspace L hL _),
      zeroMeanProj_eq_self hm0, toReduced_fromReduced] at hinner
    change _ = gridStep L N ^ 2 *
      inner ℝ (toReduced (invNegLaplacian L hL (fromReduced 0 (y - toReduced u_ref))))
        (y - toReduced u_ref)
    rw [hinner]
  rw [heq_q]
  exact continuous_const.mul
    ((Tlin.toContinuousLinearMap.continuous.comp (continuous_id.sub continuous_const)).inner
      (continuous_id.sub continuous_const))

theorem hasDerivAt_hMinus1Norm_sq_shift {L : ℝ} (hL : 0 < L) {N : ℕ} [NeZero N]
    {u_ref z ψ : CellGrid N}
    (hz : z - u_ref ∈ zeroMeanSubspace N) (hψ : ψ ∈ zeroMeanSubspace N) :
    HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * hMinus1Norm L hL ((z + t • ψ) - u_ref) ^ 2)
      (gridStep L N ^ 2 * cellInner (invNegLaplacian L hL (z - u_ref)) ψ) 0 := by
  set w := z - u_ref
  have hpoly : (fun t : ℝ ↦ (1 / 2 : ℝ) * hMinus1Norm L hL ((z + t • ψ) - u_ref) ^ 2) =
      fun t : ℝ ↦ (1 / 2 : ℝ) * (gridStep L N ^ 2 * cellInner (invNegLaplacian L hL w) w) +
        t * (gridStep L N ^ 2 * cellInner (invNegLaplacian L hL w) ψ) +
        t ^ 2 * ((1 / 2 : ℝ) * (gridStep L N ^ 2 * cellInner (invNegLaplacian L hL ψ) ψ)) := by
    funext t
    have hrew : (z + t • ψ) - u_ref = w + t • ψ := by funext p; simp [w]; ring
    have hmem : w + t • ψ ∈ zeroMeanSubspace N :=
      Submodule.add_mem _ hz (Submodule.smul_mem _ t hψ)
    rw [hrew, hMinus1Norm_sq_of_mem_zeroMeanSubspace L hL hmem,
      invNegLaplacian_add_of_mem hL hz (Submodule.smul_mem _ t hψ),
      invNegLaplacian_smul_of_mem hL t hψ, cellInner_add_left, cellInner_add_right,
      cellInner_add_right, cellInner_smul_right, cellInner_smul_left, cellInner_smul_left,
      cellInner_smul_right]
    have hsymm : cellInner (invNegLaplacian L hL ψ) w = cellInner (invNegLaplacian L hL w) ψ := by
      rw [cellInner_invNegLaplacian_symm L hL hψ hz, cellInner_comm]
    rw [hsymm]
    ring
  rw [hpoly]
  have hd1 := (hasDerivAt_id (0 : ℝ)).mul_const
    (gridStep L N ^ 2 * cellInner (invNegLaplacian L hL w) ψ)
  have hd2 := (hasDerivAt_pow 2 (0 : ℝ)).mul_const
    ((1 / 2 : ℝ) * (gridStep L N ^ 2 * cellInner (invNegLaplacian L hL ψ) ψ))
  exact ((hasDerivAt_const (0 : ℝ) _).add hd1 |>.add hd2).congr_deriv (by simp)

theorem hasDerivAt_finset_sum_real {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ)
    (g' : ι → ℝ) (t₀ : ℝ) (hg : ∀ i ∈ s, HasDerivAt (g i) (g' i) t₀) :
    HasDerivAt (fun t ↦ ∑ i ∈ s, g i t) (∑ i ∈ s, g' i) t₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const t₀ (0 : ℝ)
  | insert a s ha ih =>
    have hrew : (fun t ↦ ∑ i ∈ insert a s, g i t) = fun t ↦ g a t + ∑ i ∈ s, g i t := by
      funext t; exact Finset.sum_insert ha
    rw [hrew, Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

theorem hasDerivAt_discreteEnergy_line (L ε : ℝ) {N : ℕ} [NeZero N] {J : VertexGrid N}
    (hJ_even : IsEvenVertex J) (z ψ : CellGrid N) :
    HasDerivAt (fun t : ℝ ↦ discreteEnergy L ε J (z + t • ψ))
      (gridStep L N ^ 2 * cellInner (chemPotential L ε J z) ψ) 0 := by
  have hdw : HasDerivAt
      (fun t : ℝ ↦ gridStep L N ^ 2 *
        cellInner (fun p ↦ doubleWell ((z + t • ψ) p)) (oneCellGrid N))
      (gridStep L N ^ 2 * ∑ p : ZMod N × ZMod N, (z p ^ 3 - z p) * ψ p) 0 := by
    have hrew : (fun t : ℝ ↦ gridStep L N ^ 2 *
        cellInner (fun p ↦ doubleWell ((z + t • ψ) p)) (oneCellGrid N)) =
        fun t : ℝ ↦ gridStep L N ^ 2 * ∑ p : ZMod N × ZMod N, doubleWell (z p + t * ψ p) := by
      funext t; simp only [cellInner_def, oneCellGrid_apply, mul_one, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
    rw [hrew]
    refine (hasDerivAt_finset_sum_real Finset.univ _ _ 0 fun p _ ↦ ?_).const_mul (gridStep L N ^ 2)
    have hlin : HasDerivAt (fun t : ℝ ↦ z p + t * ψ p) (ψ p) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (ψ p)).const_add (z p)
    have hd_pt := (hasDerivAt_doubleWell (z p + 0 * ψ p)).comp (0 : ℝ) hlin
    exact hd_pt.congr_deriv (by simp)
  have hquad : HasDerivAt
      (fun t : ℝ ↦ (ε ^ 2 * convOne L J / 2) * l2Norm L (z + t • ψ) ^ 2 -
        (ε ^ 2 / 2) * gridStep L N ^ 2 * cellInner (z + t • ψ) (gridConv L J (z + t • ψ)))
      (gridStep L N ^ 2 *
        ∑ p : ZMod N × ZMod N, (ε ^ 2 * convOne L J * z p - ε ^ 2 * gridConv L J z p) * ψ p) 0 := by
    have hpoly :
        (fun t : ℝ ↦ (ε ^ 2 * convOne L J / 2) * l2Norm L (z + t • ψ) ^ 2 -
          (ε ^ 2 / 2) * gridStep L N ^ 2 * cellInner (z + t • ψ) (gridConv L J (z + t • ψ))) =
        fun t : ℝ ↦
          ((ε ^ 2 * convOne L J / 2) * (gridStep L N ^ 2 * cellInner z z) -
            (ε ^ 2 / 2) * gridStep L N ^ 2 * cellInner z (gridConv L J z)) +
          t * (gridStep L N ^ 2 *
            (ε ^ 2 * convOne L J * cellInner z ψ - ε ^ 2 * cellInner (gridConv L J z) ψ)) +
          t ^ 2 * ((ε ^ 2 * convOne L J / 2) * (gridStep L N ^ 2 * cellInner ψ ψ) -
            (ε ^ 2 / 2) * gridStep L N ^ 2 * cellInner ψ (gridConv L J ψ)) := by
      funext t
      rw [l2Norm_sq, gridConv_add, gridConv_smul,
        cellInner_add_left, cellInner_add_right, cellInner_add_right,
        cellInner_smul_right, cellInner_smul_left, cellInner_smul_left, cellInner_smul_right,
        cellInner_add_left, cellInner_add_right, cellInner_add_right,
        cellInner_smul_right, cellInner_smul_left, cellInner_smul_left, cellInner_smul_right]
      have hsymm1 : cellInner ψ z = cellInner z ψ := cellInner_comm ψ z
      have hsymm2 : cellInner z (gridConv L J ψ) = cellInner (gridConv L J z) ψ :=
        (gridConv_inner_symm L hJ_even z ψ).trans (cellInner_comm _ _)
      have hsymm3 : cellInner ψ (gridConv L J z) = cellInner (gridConv L J z) ψ :=
        cellInner_comm _ _
      rw [hsymm1, hsymm2, hsymm3]
      ring
    rw [hpoly]
    have hd1 := (hasDerivAt_id (0 : ℝ)).mul_const
      (gridStep L N ^ 2 *
        (ε ^ 2 * convOne L J * cellInner z ψ - ε ^ 2 * cellInner (gridConv L J z) ψ))
    have hd2 := (hasDerivAt_pow 2 (0 : ℝ)).mul_const
      ((ε ^ 2 * convOne L J / 2) * (gridStep L N ^ 2 * cellInner ψ ψ) -
        (ε ^ 2 / 2) * gridStep L N ^ 2 * cellInner ψ (gridConv L J ψ))
    refine ((hasDerivAt_const (0 : ℝ) _).add hd1 |>.add hd2).congr_deriv ?_
    have hzero_term : ((2 : ℕ) : ℝ) * (0 : ℝ) ^ (2 - 1) *
        ((ε ^ 2 * convOne L J / 2) * (gridStep L N ^ 2 * cellInner ψ ψ) -
          (ε ^ 2 / 2) * gridStep L N ^ 2 * cellInner ψ (gridConv L J ψ)) = 0 := by ring
    rw [zero_add, one_mul, hzero_term, add_zero]
    congr 1
    simp only [cellInner_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  have htot := hdw.add hquad
  have hfn : (fun t : ℝ ↦ discreteEnergy L ε J (z + t • ψ)) =
      fun t : ℝ ↦ gridStep L N ^ 2 *
          cellInner (fun p ↦ doubleWell ((z + t • ψ) p)) (oneCellGrid N) +
        ((ε ^ 2 * convOne L J / 2) * l2Norm L (z + t • ψ) ^ 2 -
          (ε ^ 2 / 2) * gridStep L N ^ 2 * cellInner (z + t • ψ) (gridConv L J (z + t • ψ))) := by
    funext t; rw [discreteEnergy_def]; ring
  rw [hfn]
  refine htot.congr_deriv ?_
  rw [← mul_add, cellInner_def]
  congr 1
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ ↦ by simp only [chemPotential_apply]; ring

/-- General Euler–Lagrange equivalence connecting discrete elliptic steps
`c_step • (z - u_ref) - v_shift = Δ_h ω, ω = μ z` with criticality
`Δ_h (c_step • (-Δ_h)⁻¹(z - u_ref) - (-Δ_h)⁻¹ v_shift + μ z) = 0` on the mass hyperplane. -/
theorem laplacianH_shifted_grad_eq_zero_iff {L c_step : ℝ} (hL : 0 < L) (hc : 0 < c_step)
    {N : ℕ} [NeZero N] {u_ref v_shift : CellGrid N} (hv : v_shift ∈ zeroMeanSubspace N)
    (μ : CellGrid N → CellGrid N) (z ω : CellGrid N) :
    ((fun p ↦ c_step * (z p - u_ref p) - v_shift p) = laplacianH L ω ∧ ω = μ z) ↔
      (cellInner z (oneCellGrid N) = cellInner u_ref (oneCellGrid N) ∧
        laplacianH L (fun p ↦ c_step * invNegLaplacian L hL (z - u_ref) p -
          invNegLaplacian L hL v_shift p + μ z p) = 0 ∧
        ω = μ z) := by
  have hlap_one : ∀ φ : CellGrid N, cellInner (laplacianH L φ) (oneCellGrid N) = 0 := fun φ ↦ by
    have hmem := mem_zeroMeanSubspace_iff.mp (negLaplacian_mem_zeroMeanSubspace L φ)
    have hneg : (fun p ↦ -laplacianH L φ p) = -laplacianH L φ := rfl
    rw [hneg, cellInner_neg_left] at hmem
    linarith
  constructor
  · rintro ⟨hlap, rfl⟩
    have hdiff_zero : cellInner (z - u_ref) (oneCellGrid N) = 0 := by
      have h1 : cellInner (fun p ↦ c_step * (z p - u_ref p) - v_shift p) (oneCellGrid N) = 0 := by
        rw [hlap]; exact hlap_one (μ z)
      have hrew : (fun p ↦ c_step * (z p - u_ref p) - v_shift p) =
          c_step • (z - u_ref) - v_shift := rfl
      rw [hrew, cellInner_sub_left, cellInner_smul_left, mem_zeroMeanSubspace_iff.mp hv,
        sub_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_left hc.ne'
    have hmass : cellInner z (oneCellGrid N) = cellInner u_ref (oneCellGrid N) := by
      rw [cellInner_sub_left] at hdiff_zero; linarith
    have hz_mem : z - u_ref ∈ zeroMeanSubspace N := mem_zeroMeanSubspace_iff.mpr hdiff_zero
    refine ⟨hmass, ?_, rfl⟩
    funext p
    have ha := congrFun (negLaplacian_invNegLaplacian_of_mem_zeroMeanSubspace L hL hz_mem) p
    have hb := congrFun (negLaplacian_invNegLaplacian_of_mem_zeroMeanSubspace L hL hv) p
    have hc_eq := congrFun hlap p
    have hdecomp :
        (fun q ↦ c_step * invNegLaplacian L hL (z - u_ref) q -
          invNegLaplacian L hL v_shift q + μ z q) =
        (c_step • invNegLaplacian L hL (z - u_ref) - invNegLaplacian L hL v_shift) + μ z := rfl
    rw [hdecomp, laplacianH_add, laplacianH_sub, laplacianH_smul]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at ha hb hc_eq ⊢
    have hmul := congrArg (c_step * ·) ha
    linarith
  · rintro ⟨hmass, hgrad0, rfl⟩
    refine ⟨?_, rfl⟩
    have hz_mem : z - u_ref ∈ zeroMeanSubspace N := sub_mem_zeroMeanSubspace_of_mass_eq hmass
    funext p
    have ha := congrFun (negLaplacian_invNegLaplacian_of_mem_zeroMeanSubspace L hL hz_mem) p
    have hb := congrFun (negLaplacian_invNegLaplacian_of_mem_zeroMeanSubspace L hL hv) p
    have hc_eq := congrFun hgrad0 p
    have hdecomp :
        (fun q ↦ c_step * invNegLaplacian L hL (z - u_ref) q -
          invNegLaplacian L hL v_shift q + μ z q) =
        (c_step • invNegLaplacian L hL (z - u_ref) - invNegLaplacian L hL v_shift) + μ z := rfl
    rw [hdecomp, laplacianH_add, laplacianH_sub, laplacianH_smul] at hc_eq
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at ha hb hc_eq ⊢
    have hmul := congrArg (c_step * ·) ha
    linarith

theorem isBounded_range_toReduced_of_l2Norm_sq_le {L : ℝ} (hL : 0 < L) {N : ℕ} [NeZero N]
    {u : ℕ → CellGrid N} {B : ℝ} (hB : ∀ n : ℕ, l2Norm L (u n) ^ 2 ≤ B) :
    Bornology.IsBounded (Set.range fun n : ℕ ↦ toReduced (u n)) := by
  have hh_sq_pos : 0 < gridStep L N ^ 2 := sq_pos_of_pos (gridStep_pos hL N)
  refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr
    ⟨Real.sqrt (max B 0 / gridStep L N ^ 2), ?_⟩
  rintro _ ⟨n, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖toReduced (u n)‖ ^ 2 ≤ max B 0 / gridStep L N ^ 2 := by
    rw [le_div_iff₀ hh_sq_pos]
    calc ‖toReduced (u n)‖ ^ 2 * gridStep L N ^ 2
        ≤ cellInner (u n) (u n) * gridStep L N ^ 2 :=
          mul_le_mul_of_nonneg_right (norm_sq_toReduced_le_cellInner (u n)) hh_sq_pos.le
      _ = l2Norm L (u n) ^ 2 := by rw [l2Norm_sq]; ring
      _ ≤ max B 0 := le_trans (hB n) (le_max_left _ _)
  exact Real.le_sqrt_of_sq_le hsq

/-! ### Section 3.1: First-Order Backward Euler Scheme -/

/-- Single time step of the fully discrete first-order backward Euler scheme Eq. (3.2)
(`\label{eq-2}`). -/
def IsBackwardEulerStep (L τ ε : ℝ) {N : ℕ} [NeZero N] (J : VertexGrid N)
    (u_curr u_next ω_next : CellGrid N) : Prop :=
  (fun p ↦ (u_next p - u_curr p) / τ) = laplacianH L ω_next ∧
  ω_next = chemPotential L ε J u_next

@[simp]
theorem isBackwardEulerStep_iff (L τ ε : ℝ) {N : ℕ} [NeZero N] (J : VertexGrid N)
    (u_curr u_next ω_next : CellGrid N) :
    IsBackwardEulerStep L τ ε J u_curr u_next ω_next ↔
      (fun p ↦ (u_next p - u_curr p) / τ) = laplacianH L ω_next ∧
      ω_next = chemPotential L ε J u_next := by
  delta IsBackwardEulerStep; exact Iff.rfl

/-- Sequence $(u_h^n, \omega_h^n)_{n \ge 0}$ complying with the backward Euler scheme Eq. (3.2). -/
def IsBackwardEulerSeq (L τ ε : ℝ) {N : ℕ} [NeZero N] (J : VertexGrid N)
    (u ω : ℕ → CellGrid N) : Prop :=
  ∀ n : ℕ, IsBackwardEulerStep L τ ε J (u n) (u (n + 1)) (ω (n + 1))

@[simp]
theorem isBackwardEulerSeq_iff (L τ ε : ℝ) {N : ℕ} [NeZero N] (J : VertexGrid N)
    (u ω : ℕ → CellGrid N) :
    IsBackwardEulerSeq L τ ε J u ω ↔
      ∀ n : ℕ, IsBackwardEulerStep L τ ε J (u n) (u (n + 1)) (ω (n + 1)) := by
  delta IsBackwardEulerSeq; exact Iff.rfl

theorem IsBackwardEulerStep.lap_eq {L τ ε : ℝ} {N : ℕ} [NeZero N] {J : VertexGrid N}
    {u_curr u_next ω_next : CellGrid N}
    (hstep : IsBackwardEulerStep L τ ε J u_curr u_next ω_next) :
    (fun p ↦ (u_next p - u_curr p) / τ) = laplacianH L ω_next :=
  hstep.1

theorem IsBackwardEulerStep.pot_eq {L τ ε : ℝ} {N : ℕ} [NeZero N] {J : VertexGrid N}
    {u_curr u_next ω_next : CellGrid N}
    (hstep : IsBackwardEulerStep L τ ε J u_curr u_next ω_next) :
    ω_next = chemPotential L ε J u_next :=
  hstep.2

theorem IsBackwardEulerSeq.step {L τ ε : ℝ} {N : ℕ} [NeZero N] {J : VertexGrid N}
    {u ω : ℕ → CellGrid N} (hseq : IsBackwardEulerSeq L τ ε J u ω) (n : ℕ) :
    IsBackwardEulerStep L τ ε J (u n) (u (n + 1)) (ω (n + 1)) :=
  hseq n

/-- Matrix-form backward Euler step Eq. (3.9) (`\label{eq17}`) in $\mathbb{R}^{N^2}$ via `A_h` and
`A_J`. -/
def IsBackwardEulerMatrixStep (L τ ε : ℝ) {N : ℕ} [NeZero N] (J : VertexGrid N)
    (u_curr u_next ω_next : CellGrid N) : Prop :=
  (fun p ↦ (u_next p - u_curr p) / τ) = -(negLaplacianMatrix L N *ᵥ ω_next) ∧
  ω_next = (fun p ↦ u_next p ^ 3 - u_next p) + ε ^ 2 • (nonlocalMatrix L J *ᵥ u_next)

theorem isBackwardEulerMatrixStep_iff_step (L τ ε : ℝ) {N : ℕ} [NeZero N] (J : VertexGrid N)
    (u_curr u_next ω_next : CellGrid N) :
    IsBackwardEulerMatrixStep L τ ε J u_curr u_next ω_next ↔
      IsBackwardEulerStep L τ ε J u_curr u_next ω_next := by
  unfold IsBackwardEulerMatrixStep IsBackwardEulerStep
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨?_, ?_⟩
  · rw [h1]; funext p; simp [negLaplacianMatrix_mulVec_eq_neg_laplacianH]
  · rw [h2]; funext p
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, nonlocalMatrix_mulVec_eq,
      chemPotential_apply]
    ring
  · rw [h1]; funext p; simp [negLaplacianMatrix_mulVec_eq_neg_laplacianH]
  · rw [h2]; funext p
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, nonlocalMatrix_mulVec_eq,
      chemPotential_apply]
    ring

/-- Theorem 3.3 (mass conservation): every step of the backward Euler scheme conserves discrete
mass, $(u_h^{n+1} - u_h^n \| \mathbf{1}) = 0$. -/
theorem IsBackwardEulerStep.mass_conservation {L τ ε : ℝ} (hL : 0 < L) (hτ : 0 < τ)
    {N : ℕ} [NeZero N] {J : VertexGrid N} {u_curr u_next ω_next : CellGrid N}
    (hstep : IsBackwardEulerStep L τ ε J u_curr u_next ω_next) :
    cellInner (u_next - u_curr) (oneCellGrid N) = 0 ∧
    cellInner u_next (oneCellGrid N) = cellInner u_curr (oneCellGrid N) := by
  have hequiv := (laplacianH_shifted_grad_eq_zero_iff hL (one_div_pos.mpr hτ)
    (Submodule.zero_mem (zeroMeanSubspace N)) (chemPotential L ε J) u_next ω_next).mp
    ⟨by simpa [div_eq_inv_mul] using hstep.1, hstep.2⟩
  exact ⟨mem_zeroMeanSubspace_iff.mp (sub_mem_zeroMeanSubspace_of_mass_eq hequiv.1), hequiv.1⟩

theorem IsBackwardEulerSeq.mass_conservation {L τ ε : ℝ} (hL : 0 < L) (hτ : 0 < τ)
    {N : ℕ} [NeZero N] {J : VertexGrid N} {u ω : ℕ → CellGrid N}
    (hseq : IsBackwardEulerSeq L τ ε J u ω) (n : ℕ) :
    cellInner (u n) (oneCellGrid N) = cellInner (u 0) (oneCellGrid N) := by
  induction n with
  | zero => rfl
  | succ k ih => exact ((hseq k).mass_conservation hL hτ).2.trans ih

/-- Theorem 3.3 (`\label{the4}`, unique solvability and energy stability): when
$\tau \le \frac{2 \gamma_0}{C_J \varepsilon^4}$, the first-order backward Euler scheme Eq. (3.2) has
a unique solution $(u_h^{n+1}, \omega_h^{n+1})$ for every $u_h^n$, and satisfies the dissipation law
$\frac{1}{2\tau} \|u_h^{n+1} - u_h^n\|_{-1}^2 + E_h(u_h^{n+1}) \le E_h(u_h^n)$. -/
theorem existsUnique_backwardEulerStep {L τ ε C_J : ℝ} (hL : 0 < L) (hτ : 0 < τ) (hε : 0 < ε)
    (hCJ_pos : 0 < C_J) {N : ℕ} [NeZero N] {J : VertexGrid N}
    (hJ_nn : ∀ q, 0 ≤ J q) (hJ_even : IsEvenVertex J)
    (hCJ : ∀ (φ ψ : CellGrid N) (α : ℝ), 0 < α →
      -(2 * gridStep L N ^ 2 * cellInner (gridConv L J ψ) (laplacianH L φ)) ≤
        (C_J / α) * l2Norm L ψ ^ 2 + α * h1SemiNorm L φ ^ 2)
    (hτ_le : τ ≤ 2 * nonlocalGap L ε J / (C_J * ε ^ 4))
    (u_curr : CellGrid N) :
    ∃ (u_next ω_next : CellGrid N),
      IsBackwardEulerStep L τ ε J u_curr u_next ω_next ∧
      (1 / (2 * τ)) * hMinus1Norm L hL (u_next - u_curr) ^ 2 +
        discreteEnergy L ε J u_next ≤ discreteEnergy L ε J u_curr ∧
      discreteEnergy L ε J u_next ≤ discreteEnergy L ε J u_curr ∧
      (∀ u' ω' : CellGrid N,
        IsBackwardEulerStep L τ ε J u_curr u' ω' → u' = u_next ∧ ω' = ω_next) := by
  have hh_sq_pos : 0 < gridStep L N ^ 2 := sq_pos_of_pos (gridStep_pos hL N)
  have hinv0 : invNegLaplacian L hL (0 : CellGrid N) = 0 := invNegLaplacian_zero hL
  let G : CellGrid N → ℝ := fun z ↦
    (1 / (2 * τ)) * hMinus1Norm L hL (z - u_curr) ^ 2 + discreteEnergy L ε J z
  let gradG : CellGrid N → CellGrid N := fun z p ↦
    (1 / τ) * invNegLaplacian L hL (z - u_curr) p -
      invNegLaplacian L hL (0 : CellGrid N) p + chemPotential L ε J z p
  obtain ⟨c_min, _, _, hc_min, _, _, hspec⟩ := exists_invNegLaplacian_spectral_bounds hL N
  have hG_cont : Continuous (fun y : EuclideanSpace ℝ (Fin (reducedDim N)) ↦
      G (fromReduced u_curr y)) := by
    have h1 : Continuous (fun y ↦
        (1 / (2 * τ)) * hMinus1Norm L hL (fromReduced u_curr y - u_curr) ^ 2) :=
      continuous_const.mul (continuous_hMinus1Norm_sq_fromReduced hL u_curr)
    have h2 : Continuous (fun y ↦ discreteEnergy L ε J (fromReduced u_curr y)) := by
      have heq_e : (fun y ↦ discreteEnergy L ε J (fromReduced u_curr y)) =
          fun y ↦ gridStep L N ^ 2 * reducedEnergy L ε J u_curr y := by
        funext y
        rw [discreteEnergy_eq_gridStep_sq_mul_reducedEnergy L ε J
          (cellInner_fromReduced_oneCellGrid u_curr y), toReduced_fromReduced]
      rw [heq_e]
      exact continuous_const.mul
        (continuousOn_univ.mp (analyticOnNhd_reducedEnergy L ε J u_curr).continuousOn)
    exact h1.add h2
  have hG_coerc : ∃ α > (0 : ℝ), ∃ C : ℝ, ∀ y : EuclideanSpace ℝ (Fin (reducedDim N)),
      α * ‖y‖ ^ 2 - C ≤ G (fromReduced u_curr y) := by
    refine ⟨(1 / 2 : ℝ) * gridStep L N ^ 2, by positivity, (3 / 4 : ℝ) * L ^ 2, fun y ↦ ?_⟩
    have he := discreteEnergy_ge_half_l2Norm_sq L ε hJ_nn (fromReduced u_curr y)
    have hh1_nn : 0 ≤ (1 / (2 * τ)) * hMinus1Norm L hL (fromReduced u_curr y - u_curr) ^ 2 :=
      by positivity
    have hnorm : gridStep L N ^ 2 * ‖y‖ ^ 2 ≤ l2Norm L (fromReduced u_curr y) ^ 2 := by
      rw [l2Norm_sq]
      conv_lhs => rw [← toReduced_fromReduced u_curr y]
      exact mul_le_mul_of_nonneg_left (norm_sq_toReduced_le_cellInner _) hh_sq_pos.le
    dsimp only [G]
    linarith
  have hG_deriv : ∀ (z ψ : CellGrid N),
      cellInner z (oneCellGrid N) = cellInner u_curr (oneCellGrid N) →
      ψ ∈ zeroMeanSubspace N →
      HasDerivAt (fun t : ℝ ↦ G (z + t • ψ)) (gridStep L N ^ 2 * cellInner (gradG z) ψ) 0 := by
    intro z ψ hz hψ
    have hz_mem := sub_mem_zeroMeanSubspace_of_mass_eq hz
    have hd1 := (hasDerivAt_hMinus1Norm_sq_shift hL hz_mem hψ).const_mul (1 / τ)
    have hd2 := hasDerivAt_discreteEnergy_line L ε hJ_even z ψ
    have hfn : (fun t : ℝ ↦ G (z + t • ψ)) =
        fun t : ℝ ↦ (1 / τ) * ((1 / 2 : ℝ) * hMinus1Norm L hL ((z + t • ψ) - u_curr) ^ 2) +
          discreteEnergy L ε J (z + t • ψ) := by
      funext t; dsimp only [G]; ring
    rw [hfn]
    refine (hd1.add hd2).congr_deriv ?_
    dsimp only [gradG]
    simp only [hinv0, Pi.zero_apply, sub_zero, cellInner_def]
    rw [← mul_assoc, mul_comm (1 / τ) (gridStep L N ^ 2), mul_assoc, ← mul_add,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl fun p _ ↦ by ring
  have hG_mono : ∀ z₁ z₂ : CellGrid N,
      cellInner z₁ (oneCellGrid N) = cellInner u_curr (oneCellGrid N) →
      cellInner z₂ (oneCellGrid N) = cellInner u_curr (oneCellGrid N) →
      z₁ ≠ z₂ → 0 < cellInner (gradG z₁ - gradG z₂) (z₁ - z₂) := by
    intro z₁ z₂ hz₁ hz₂ hne
    set ψ := z₁ - z₂
    have hψ_mem : ψ ∈ zeroMeanSubspace N := sub_mem_zeroMeanSubspace_of_mass_eq (hz₁.trans hz₂.symm)
    have hto_ne : toReduced ψ ≠ 0 :=
      ne_zero_toReduced_of_mem_zeroMeanSubspace hψ_mem (sub_ne_zero.mpr hne)
    have hh1_pos : 0 < hMinus1Norm L hL ψ ^ 2 :=
      lt_of_lt_of_le (mul_pos hc_min (sq_pos_of_pos (norm_pos_iff.mpr hto_ne)))
        (hspec ψ hψ_mem).1
    have h_z1 := sub_mem_zeroMeanSubspace_of_mass_eq hz₁
    have h_z2 := sub_mem_zeroMeanSubspace_of_mass_eq hz₂
    have hinv_diff : invNegLaplacian L hL (z₁ - u_curr) - invNegLaplacian L hL (z₂ - u_curr) =
        invNegLaplacian L hL ψ := by
      rw [← invNegLaplacian_sub_of_mem hL h_z1 h_z2]; congr 1; funext p; simp [ψ]
    have hcubic_nn : 0 ≤ ∑ p : ZMod N × ZMod N, (z₁ p ^ 3 - z₂ p ^ 3) * ψ p := by
      refine Finset.sum_nonneg fun p _ ↦ ?_
      have hid : (z₁ p ^ 3 - z₂ p ^ 3) * (z₁ p - z₂ p) =
          (z₁ p - z₂ p) ^ 2 * ((z₁ p + z₂ p / 2) ^ 2 + (3 / 4 : ℝ) * z₂ p ^ 2) := by ring
      dsimp only [ψ, Pi.sub_apply]; rw [hid]; positivity
    have hconv_bnd := gridStep_sq_cellInner_gridConv_le hL hτ hε hCJ hψ_mem
    have hτ_gap : 0 ≤ nonlocalGap L ε J - C_J * τ * ε ^ 4 / 2 := by
      have hpos_den : 0 < C_J * ε ^ 4 := by positivity
      have hmul := (le_div_iff₀ hpos_den).mp hτ_le
      linarith
    have hexp : gridStep L N ^ 2 * cellInner (gradG z₁ - gradG z₂) ψ =
        (1 / τ) * hMinus1Norm L hL ψ ^ 2 +
        gridStep L N ^ 2 * (∑ p, (z₁ p ^ 3 - z₂ p ^ 3) * ψ p) +
        nonlocalGap L ε J * l2Norm L ψ ^ 2 -
        ε ^ 2 * (gridStep L N ^ 2 * cellInner (gridConv L J ψ) ψ) := by
      rw [hMinus1Norm_sq_of_mem_zeroMeanSubspace L hL hψ_mem, l2Norm_sq, nonlocalGap_def]
      have hconv_diff : gridConv L J z₁ - gridConv L J z₂ = gridConv L J ψ :=
        (gridConv_sub L J z₁ z₂).symm
      dsimp only [gradG]
      simp only [hinv0, Pi.zero_apply, sub_zero, chemPotential_apply, cellInner_def, Pi.sub_apply]
      have hsum_eq :
          ∑ p, ((1 / τ * invNegLaplacian L hL (z₁ - u_curr) p +
              (z₁ p ^ 3 - z₁ p + ε ^ 2 * convOne L J * z₁ p - ε ^ 2 * gridConv L J z₁ p)) -
            (1 / τ * invNegLaplacian L hL (z₂ - u_curr) p +
              (z₂ p ^ 3 - z₂ p + ε ^ 2 * convOne L J * z₂ p - ε ^ 2 * gridConv L J z₂ p))) * ψ p =
          (1 / τ) * (∑ p, invNegLaplacian L hL ψ p * ψ p) +
            (∑ p, (z₁ p ^ 3 - z₂ p ^ 3) * ψ p) +
            (ε ^ 2 * convOne L J - 1) * (∑ p, ψ p * ψ p) -
            ε ^ 2 * (∑ p, gridConv L J ψ p * ψ p) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have h1 : invNegLaplacian L hL (z₁ - u_curr) p - invNegLaplacian L hL (z₂ - u_curr) p =
            invNegLaplacian L hL ψ p := congrFun hinv_diff p
        have h2 : gridConv L J z₁ p - gridConv L J z₂ p = gridConv L J ψ p :=
          congrFun hconv_diff p
        have h3 : z₁ p - z₂ p = ψ p := rfl
        linear_combination ((1 / τ) * ψ p) * h1 - (ε ^ 2 * ψ p) * h2 +
          ((ε ^ 2 * convOne L J - 1) * ψ p) * h3
      rw [hsum_eq]; ring
    have hlow : (1 / (2 * τ)) * hMinus1Norm L hL ψ ^ 2 ≤
        gridStep L N ^ 2 * cellInner (gradG z₁ - gradG z₂) ψ := by
      have hmul_conv := mul_le_mul_of_nonneg_left hconv_bnd (sq_nonneg ε)
      have hgap_nn : 0 ≤ (nonlocalGap L ε J - C_J * τ * ε ^ 4 / 2) * l2Norm L ψ ^ 2 :=
        mul_nonneg hτ_gap (sq_nonneg _)
      rw [sub_mul] at hgap_nn
      have hcub_h : 0 ≤ gridStep L N ^ 2 * ∑ p, (z₁ p ^ 3 - z₂ p ^ 3) * ψ p :=
        mul_nonneg hh_sq_pos.le hcubic_nn
      have hcancel : ε ^ 2 * ((C_J * τ * ε ^ 2 / 2) * l2Norm L ψ ^ 2 +
          (1 / (2 * τ * ε ^ 2)) * hMinus1Norm L hL ψ ^ 2) =
          (C_J * τ * ε ^ 4 / 2) * l2Norm L ψ ^ 2 + (1 / (2 * τ)) * hMinus1Norm L hL ψ ^ 2 := by
        field_simp [hτ.ne', hε.ne']
      rw [hcancel] at hmul_conv
      have hhalf_τ : (1 / τ) * hMinus1Norm L hL ψ ^ 2 =
          2 * ((1 / (2 * τ)) * hMinus1Norm L hL ψ ^ 2) := by ring
      linarith
    have hpos_prod : 0 < gridStep L N ^ 2 * cellInner (gradG z₁ - gradG z₂) ψ :=
      lt_of_lt_of_le (by positivity) hlow
    nlinarith
  obtain ⟨u_next, hu_mass, hu_lap, hu_min, hu_uniq⟩ :=
    existsUnique_critical_of_coercive_monotone hL u_curr G gradG hG_cont hG_coerc hG_deriv hG_mono
  set ω_next := chemPotential L ε J u_next
  have hstep : IsBackwardEulerStep L τ ε J u_curr u_next ω_next := by
    have heq := (laplacianH_shifted_grad_eq_zero_iff hL (one_div_pos.mpr hτ)
      (Submodule.zero_mem (zeroMeanSubspace N)) (chemPotential L ε J) u_next ω_next).mpr
      ⟨hu_mass, hu_lap, rfl⟩
    exact ⟨by simpa [div_eq_inv_mul] using heq.1, heq.2⟩
  have hG_curr : G u_curr = discreteEnergy L ε J u_curr := by
    dsimp only [G]
    rw [sub_self, hMinus1Norm_def, hinv0]
    simp [cellInner_def]
  have hdiss : (1 / (2 * τ)) * hMinus1Norm L hL (u_next - u_curr) ^ 2 +
      discreteEnergy L ε J u_next ≤ discreteEnergy L ε J u_curr := by
    have hle := hu_min u_curr rfl
    rwa [hG_curr] at hle
  have he_le : discreteEnergy L ε J u_next ≤ discreteEnergy L ε J u_curr := by
    have hnn : 0 ≤ (1 / (2 * τ)) * hMinus1Norm L hL (u_next - u_curr) ^ 2 := by positivity
    linarith
  refine ⟨u_next, ω_next, hstep, hdiss, he_le, fun u' ω' h' ↦ ?_⟩
  have hcrit' := (laplacianH_shifted_grad_eq_zero_iff hL (one_div_pos.mpr hτ)
    (Submodule.zero_mem (zeroMeanSubspace N)) (chemPotential L ε J) u' ω').mp
    ⟨by simpa [div_eq_inv_mul] using h'.1, h'.2⟩
  have hu_eq : u' = u_next := hu_uniq u' hcrit'.1 hcrit'.2.1
  exact ⟨hu_eq, h'.2.trans (by rw [hu_eq])⟩

/-- Every step complying with `IsBackwardEulerStep` under Eq. (3.4) satisfies the energy
dissipation inequality Eq. (3.7). -/
theorem IsBackwardEulerStep.energy_dissipation {L τ ε C_J : ℝ} (hL : 0 < L) (hτ : 0 < τ)
    (hε : 0 < ε) (hCJ_pos : 0 < C_J) {N : ℕ} [NeZero N] {J : VertexGrid N}
    (hJ_nn : ∀ q, 0 ≤ J q) (hJ_even : IsEvenVertex J)
    (hCJ : ∀ (φ ψ : CellGrid N) (α : ℝ), 0 < α →
      -(2 * gridStep L N ^ 2 * cellInner (gridConv L J ψ) (laplacianH L φ)) ≤
        (C_J / α) * l2Norm L ψ ^ 2 + α * h1SemiNorm L φ ^ 2)
    (hτ_le : τ ≤ 2 * nonlocalGap L ε J / (C_J * ε ^ 4))
    {u_curr u_next ω_next : CellGrid N}
    (hstep : IsBackwardEulerStep L τ ε J u_curr u_next ω_next) :
    (1 / (2 * τ)) * hMinus1Norm L hL (u_next - u_curr) ^ 2 +
      discreteEnergy L ε J u_next ≤ discreteEnergy L ε J u_curr := by
  obtain ⟨u_ex, ω_ex, _, hdiss, _, huniq⟩ :=
    existsUnique_backwardEulerStep hL hτ hε hCJ_pos hJ_nn hJ_even hCJ hτ_le u_curr
  rcases huniq u_next ω_next hstep with ⟨rfl, rfl⟩
  exact hdiss

/-- Infinite-trajectory existence producer for `IsBackwardEulerSeq`. -/
theorem exists_backwardEulerSeq {L τ ε C_J : ℝ} (hL : 0 < L) (hτ : 0 < τ) (hε : 0 < ε)
    (hCJ_pos : 0 < C_J) {N : ℕ} [NeZero N] {J : VertexGrid N}
    (hJ_nn : ∀ q, 0 ≤ J q) (hJ_even : IsEvenVertex J)
    (hCJ : ∀ (φ ψ : CellGrid N) (α : ℝ), 0 < α →
      -(2 * gridStep L N ^ 2 * cellInner (gridConv L J ψ) (laplacianH L φ)) ≤
        (C_J / α) * l2Norm L ψ ^ 2 + α * h1SemiNorm L φ ^ 2)
    (hτ_le : τ ≤ 2 * nonlocalGap L ε J / (C_J * ε ^ 4))
    (u₀ : CellGrid N) :
    ∃ (u ω : ℕ → CellGrid N), u 0 = u₀ ∧ IsBackwardEulerSeq L τ ε J u ω := by
  have hex : ∀ v : CellGrid N, ∃ (u_next ω_next : CellGrid N),
      IsBackwardEulerStep L τ ε J v u_next ω_next := fun v ↦ by
    obtain ⟨u_next, ω_next, hstep, _⟩ :=
      existsUnique_backwardEulerStep hL hτ hε hCJ_pos hJ_nn hJ_even hCJ hτ_le v
    exact ⟨u_next, ω_next, hstep⟩
  choose nextU nextW hnext using hex
  let u : ℕ → CellGrid N := fun n ↦ Nat.rec u₀ (fun _ prev ↦ nextU prev) n
  let ω : ℕ → CellGrid N := fun n ↦
    match n with
    | 0 => chemPotential L ε J u₀
    | k + 1 => nextW (u k)
  exact ⟨u, ω, rfl, fun n ↦ hnext (u n)⟩

/-- Theorem 3.4 (`\label{the2}`): if $\tau \le \frac{2 \gamma_0}{C_J \varepsilon^4}$, every
sequence $(u_h^n, \omega_h^n)_{n \ge 0}$ complying with the backward Euler scheme Eq. (3.2)
converges to a steady state $(u_h^\infty, \omega_h^\infty)$ solving `IsSteadyState` Eq. (3.8) with
$\Delta_h \omega_h^\infty = 0$. -/
theorem backwardEulerSeq_tendsto_steadyState {L τ ε C_J : ℝ} (hL : 0 < L) (hτ : 0 < τ)
    (hε : 0 < ε) (hCJ_pos : 0 < C_J) {N : ℕ} [NeZero N] {J : VertexGrid N}
    (hJ_nn : ∀ q, 0 ≤ J q) (hJ_even : IsEvenVertex J)
    (hCJ : ∀ (φ ψ : CellGrid N) (α : ℝ), 0 < α →
      -(2 * gridStep L N ^ 2 * cellInner (gridConv L J ψ) (laplacianH L φ)) ≤
        (C_J / α) * l2Norm L ψ ^ 2 + α * h1SemiNorm L φ ^ 2)
    (hτ_le : τ ≤ 2 * nonlocalGap L ε J / (C_J * ε ^ 4))
    {u ω : ℕ → CellGrid N} (hseq : IsBackwardEulerSeq L τ ε J u ω) :
    ∃ (u_inf ω_inf : CellGrid N),
      Tendsto u atTop (𝓝 u_inf) ∧
      Tendsto ω atTop (𝓝 ω_inf) ∧
      IsSteadyState L ε J (u 0) u_inf ω_inf ∧
      laplacianH L ω_inf = 0 := by
  have hmass : ∀ n : ℕ, cellInner (u n) (oneCellGrid N) = cellInner (u 0) (oneCellGrid N) :=
    hseq.mass_conservation hL hτ
  have hdiss : ∀ n : ℕ, (1 / (2 * τ)) * hMinus1Norm L hL (u (n + 1) - u n) ^ 2 +
      discreteEnergy L ε J (u (n + 1)) ≤ discreteEnergy L ε J (u n) := fun n ↦
    (hseq n).energy_dissipation hL hτ hε hCJ_pos hJ_nn hJ_even hCJ hτ_le
  have he_le_0 : ∀ n : ℕ, discreteEnergy L ε J (u n) ≤ discreteEnergy L ε J (u 0) := by
    intro n; induction n with
    | zero => exact le_rfl
    | succ k ih =>
      have hnn : 0 ≤ (1 / (2 * τ)) * hMinus1Norm L hL (u (k + 1) - u k) ^ 2 := by positivity
      linarith [hdiss k]
  have hl2_bdd : ∀ n : ℕ,
      l2Norm L (u n) ^ 2 ≤ 2 * discreteEnergy L ε J (u 0) + (3 / 2 : ℝ) * L ^ 2 := fun n ↦ by
    linarith [discreteEnergy_ge_half_l2Norm_sq L ε hJ_nn (u n), he_le_0 n]
  set Y : ℕ → EuclideanSpace ℝ (Fin (reducedDim N)) := fun n ↦ toReduced (u n)
  have hY_bdd : Bornology.IsBounded (Set.range Y) :=
    isBounded_range_toReduced_of_l2Norm_sq_le hL hl2_bdd
  obtain ⟨c_min, _, C_inv, hc_min, _, hC_inv, hspec⟩ := exists_invNegLaplacian_spectral_bounds hL N
  have hh_sq_pos : 0 < gridStep L N ^ 2 := sq_pos_of_pos (gridStep_pos hL N)
  have hH1 : ∃ c₂ > (0 : ℝ), ∀ n : ℕ,
      reducedEnergy L ε J (u 0) (Y n) - reducedEnergy L ε J (u 0) (Y (n + 1)) ≥
        c₂ * ‖Y (n + 1) - Y n‖ ^ 2 := by
    refine ⟨c_min / (2 * τ * gridStep L N ^ 2), by positivity, fun n ↦ ?_⟩
    have hdiff_mem : u (n + 1) - u n ∈ zeroMeanSubspace N :=
      mem_zeroMeanSubspace_iff.mpr ((hseq n).mass_conservation hL hτ).1
    have h1 := hdiss n
    rw [discreteEnergy_eq_gridStep_sq_mul_reducedEnergy L ε J (hmass (n + 1)),
      discreteEnergy_eq_gridStep_sq_mul_reducedEnergy L ε J (hmass n)] at h1
    have h2 : c_min * ‖Y (n + 1) - Y n‖ ^ 2 ≤ hMinus1Norm L hL (u (n + 1) - u n) ^ 2 := by
      simpa only [Y, toReduced_sub] using (hspec (u (n + 1) - u n) hdiff_mem).1
    have hmul := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 / (2 * τ) by positivity)
    have hmul_eq : (1 / (2 * τ)) * (c_min * ‖Y (n + 1) - Y n‖ ^ 2) =
        (c_min / (2 * τ)) * ‖Y (n + 1) - Y n‖ ^ 2 := by ring
    rw [hmul_eq] at hmul
    have hdiv := (div_le_iff₀ hh_sq_pos).mpr (show
      (c_min / (2 * τ)) * ‖Y (n + 1) - Y n‖ ^ 2 ≤
        (reducedEnergy L ε J (u 0) (Y n) - reducedEnergy L ε J (u 0) (Y (n + 1))) *
          gridStep L N ^ 2 by dsimp only [Y] at h1 ⊢; linarith)
    calc reducedEnergy L ε J (u 0) (Y n) - reducedEnergy L ε J (u 0) (Y (n + 1))
        ≥ (c_min / (2 * τ)) * ‖Y (n + 1) - Y n‖ ^ 2 / gridStep L N ^ 2 := hdiv
      _ = (c_min / (2 * τ * gridStep L N ^ 2)) * ‖Y (n + 1) - Y n‖ ^ 2 := by ring
  have hH2 : ∃ c₃ > (0 : ℝ), ∀ n : ℕ,
      ‖gradient (reducedEnergy L ε J (u 0)) (Y (n + 1))‖ ≤ c₃ * ‖Y (n + 1) - Y n‖ := by
    refine ⟨C_inv / τ, by positivity, fun n ↦ ?_⟩
    have hdiff_mem : u (n + 1) - u n ∈ zeroMeanSubspace N :=
      mem_zeroMeanSubspace_iff.mpr ((hseq n).mass_conservation hL hτ).1
    rw [gradient_reducedEnergy L ε hJ_even (u 0) (Y (n + 1)),
      fromReduced_toReduced_of_mass_eq (hmass (n + 1)), ← (hseq n).2]
    have hproj_eq : (zeroMeanProj N (ω (n + 1))).1 =
        -(1 / τ) • invNegLaplacian L hL (u (n + 1) - u n) := by
      have hlap_eq : (fun p ↦ -laplacianH L (zeroMeanProj N (ω (n + 1))).1 p) =
          -(1 / τ) • (u (n + 1) - u n) := by
        rw [laplacianH_zeroMeanProj, ← (hseq n).1]
        funext p; simp [div_eq_inv_mul]
      rw [← invNegLaplacian_negLaplacian_of_mem_zeroMeanSubspace L hL
        (zeroMeanProj N (ω (n + 1))).2, hlap_eq,
        invNegLaplacian_smul_of_mem hL (-(1 / τ)) hdiff_mem]
    have hto_ω : toReduced (ω (n + 1)) =
        (-(1 / τ)) • toReduced (invNegLaplacian L hL (u (n + 1) - u n)) := by
      rw [← toReduced_zeroMeanProj (ω (n + 1)), hproj_eq, toReduced_smul]
    rw [hto_ω, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (one_div_pos.mpr hτ)]
    have hbnd := (hspec (u (n + 1) - u n) hdiff_mem).2.2
    rw [toReduced_sub] at hbnd
    calc (1 / τ) * ‖toReduced (invNegLaplacian L hL (u (n + 1) - u n))‖
        ≤ (1 / τ) * (C_inv * ‖Y (n + 1) - Y n‖) :=
          mul_le_mul_of_nonneg_left hbnd (by positivity)
      _ = (C_inv / τ) * ‖Y (n + 1) - Y n‖ := by ring
  obtain ⟨y_star, hy_lim⟩ := tendsto_of_analytic_gradient_descent
    (analyticOnNhd_reducedEnergy L ε J (u 0)) hY_bdd hH1 hH2
  set u_inf := fromReduced (u 0) y_star
  set ω_inf := chemPotential L ε J u_inf
  have hu_lim : Tendsto u atTop (𝓝 u_inf) := by
    have hcomp := (continuous_fromReduced (u 0)).tendsto y_star |>.comp hy_lim
    have heq : (fromReduced (u 0) ∘ Y) = u := funext fun n ↦
      fromReduced_toReduced_of_mass_eq (hmass n)
    rwa [heq] at hcomp
  have hchem_cont : Continuous (chemPotential L ε J) := by
    rw [continuous_pi_iff]
    intro p
    have hconv_cont : Continuous (fun v : CellGrid N ↦ gridConv L J v p) := by
      simp only [gridConv_apply]
      exact continuous_const.mul (continuous_finsetSum _ fun q _ ↦
        continuous_const.mul (continuous_apply _))
    have hpt : (fun v : CellGrid N ↦ chemPotential L ε J v p) =
        fun v ↦ (v p ^ 3 - v p) + ε ^ 2 * convOne L J * v p - ε ^ 2 * gridConv L J v p :=
      funext fun v ↦ chemPotential_apply L ε J v p
    rw [hpt]
    exact ((((continuous_apply p).pow 3).sub (continuous_apply p)).add
      (continuous_const.mul (continuous_apply p))).sub (continuous_const.mul hconv_cont)
  have hω_succ : Tendsto (fun n ↦ ω (n + 1)) atTop (𝓝 ω_inf) := by
    have heq : (fun n ↦ ω (n + 1)) = fun n ↦ chemPotential L ε J (u (n + 1)) :=
      funext fun n ↦ (hseq n).2
    rw [heq]
    exact (hchem_cont.tendsto u_inf).comp (hu_lim.comp (tendsto_add_atTop_nat 1))
  have hω_lim : Tendsto ω atTop (𝓝 ω_inf) := (tendsto_add_atTop_iff_nat 1).mp hω_succ
  have hlap_cont : Continuous (laplacianH L (N := N)) := by
    rw [continuous_pi_iff]
    intro p
    simp only [laplacianH_apply, diffX_apply, diffY_apply, gradX_apply, gradY_apply]
    fun_prop
  have hlap_zero : laplacianH L ω_inf = 0 := by
    have hlhs : Tendsto (fun n ↦ (fun p ↦ (u (n + 1) p - u n p) / τ)) atTop (𝓝 0) := by
      rw [tendsto_pi_nhds]
      intro p
      have h1 := (tendsto_pi_nhds.mp (hu_lim.comp (tendsto_add_atTop_nat 1)) p).sub
        (tendsto_pi_nhds.mp hu_lim p)
      rw [sub_self] at h1
      simpa [zero_div] using h1.div_const τ
    have hrhs : Tendsto (fun n ↦ laplacianH L (ω (n + 1))) atTop (𝓝 (laplacianH L ω_inf)) :=
      (hlap_cont.tendsto ω_inf).comp hω_succ
    have heq : (fun n ↦ laplacianH L (ω (n + 1))) =
        fun n ↦ (fun p ↦ (u (n + 1) p - u n p) / τ) := funext fun n ↦ ((hseq n).1).symm
    rw [heq] at hrhs
    exact tendsto_nhds_unique hrhs hlhs
  exact ⟨u_inf, ω_inf, hu_lim, hω_lim,
    (isSteadyState_iff L ε J (u 0) u_inf ω_inf).mpr
      ⟨cellInner_fromReduced_oneCellGrid (u 0) y_star, rfl⟩, hlap_zero⟩

end

end Papers.arxiv_2509_10180
