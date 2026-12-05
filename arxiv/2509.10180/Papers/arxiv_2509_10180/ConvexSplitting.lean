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

public import Papers.arxiv_2509_10180.BackwardEuler

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.MetricSpace.Bounded

/-! # First-Order Convex Splitting Scheme and Eq. (3.16) Decomposition

This module formalizes Section 3.2 of Zhang and Wang (`arXiv:2509.10180v1`), covering the discrete
convex splitting energy decomposition (together with the disproof of the unscaled
term in Eq. (3.20) and its $\varepsilon^2 h^2$-scaled repair), unconditional unique solvability,
mass conservation, unconditional discrete energy dissipation Eq. (3.18), and unconditional
whole-sequence convergence to equilibrium via the Łojasiewicz inequality.

## Main declarations

- `discreteEnergyConvex`, `discreteEnergyConcave`, `discreteEnergy_eq_convex_sub_concave`,
  `discreteEnergyConcaveUnscaled`, `not_discreteEnergy_eq_convex_sub_unscaledConcave`,
  `exists_convexSplitting_unscaled_counterexample`: discrete convex splitting decomposition,
  disproof of unscaled Eq. (3.20), non-vacuity witness, and scaled repair.
- `IsConvexSplittingStep`, `IsConvexSplittingSeq`, `IsConvexSplittingMatrixStep`,
  `isConvexSplittingMatrixStep_iff_step`: first-order convex splitting scheme Eq. (3.17) and matrix
  form Eq. (3.19).
- `IsConvexSplittingStep.mass_conservation`, `existsUnique_convexSplittingStep`,
  `exists_convexSplittingSeq`, `IsConvexSplittingStep.energy_dissipation`: Theorem 3.5
  (`\label{the6}`).
- `convexSplittingSeq_tendsto_steadyState`: Theorem 3.6 (`\label{the5}`).

## Source correspondence

- Section 3.2, Eq. (3.16)–(3.26), Theorem 3.5 (`\label{the6}`), Theorem 3.6 (`\label{the5}`)
  (`NCHV3.tex`, lines 533–618).

## Formalization notes

- Section 3.2, Eq. (3.20) (`NCHV3.tex`, line 551): writes $\frac{1}{2}(u_h \| J \circledast u_h)$
  instead of $\frac{\varepsilon^2}{2} h^2 (u_h \| [J \circledast u_h])$ in $E_{e,h}(u_h)$; disproved
  in `not_discreteEnergy_eq_convex_sub_unscaledConcave` with non-vacuity witness
  `exists_convexSplitting_unscaled_counterexample` and repaired in `discreteEnergyConcave` /
  `discreteEnergy_eq_convex_sub_concave`.
-/

public section

namespace Papers.arxiv_2509_10180

noncomputable section

open scoped BigOperators Gradient Matrix
open Filter Topology

/-! ### Discrete Convex Splitting Energy Decomposition and Eq. (3.16) Errata -/

/-- Convex part $E_{c,h}(u_h) = \frac{1}{4}\|u_h\|_4^4 + \frac{1}{4} L^2 +
\varepsilon^2 [J \circledast \mathbf{1}] \|u_h\|_2^2$ of the discrete energy in Eq. (3.16). -/
def discreteEnergyConvex (L ε : ℝ) {N : ℕ} [NeZero N] (J : VertexGrid N) (u : CellGrid N) : ℝ :=
  (1 / 4 : ℝ) * l4Norm L u ^ 4 + (1 / 4 : ℝ) * L ^ 2 +
    ε ^ 2 * convOne L J * l2Norm L u ^ 2

/-- Repaired concave part $E_{e,h}(u_h) = \frac{1}{2}\|u_h\|_2^2 +
\frac{\varepsilon^2 [J \circledast \mathbf{1}]}{2}\|u_h\|_2^2 +
\frac{\varepsilon^2}{2} h^2 (u_h \| [J \circledast u_h])$ of the discrete energy (supplying the
omitted $\varepsilon^2 h^2$ factor in `NCHV3.tex`, line 551). -/
def discreteEnergyConcave (L ε : ℝ) {N : ℕ} [NeZero N] (J : VertexGrid N) (u : CellGrid N) : ℝ :=
  (1 / 2 : ℝ) * l2Norm L u ^ 2 + (ε ^ 2 * convOne L J / 2) * l2Norm L u ^ 2 +
    (ε ^ 2 / 2) * gridStep L N ^ 2 * cellInner u (gridConv L J u)

/-- Exact discrete convex-splitting identity $E_h(u_h) = E_{c,h}(u_h) - E_{e,h}(u_h)$ for the
scaled concave functional `discreteEnergyConcave`. -/
theorem discreteEnergy_eq_convex_sub_concave (L ε : ℝ) {N : ℕ} [NeZero N] (J : VertexGrid N)
    (u : CellGrid N) :
    discreteEnergy L ε J u =
      discreteEnergyConvex L ε J u - discreteEnergyConcave L ε J u := by
  have hML : (N : ℝ) ^ 2 * gridStep L N ^ 2 = L ^ 2 := mul_gridStep_sq L N
  rw [discreteEnergy_def, discreteEnergyConvex, discreteEnergyConcave, l4Norm_pow_four, l2Norm_sq,
    ← hML]
  have hdw : gridStep L N ^ 2 * cellInner (fun p ↦ doubleWell (u p)) (oneCellGrid N) =
      (1 / 4 : ℝ) * (gridStep L N ^ 2 * ∑ p, u p ^ 4) -
        (1 / 2 : ℝ) * (gridStep L N ^ 2 * cellInner u u) +
        (1 / 4 : ℝ) * ((N : ℝ) ^ 2 * gridStep L N ^ 2) := by
    simp only [cellInner_def, doubleWell_apply, oneCellGrid_apply, mul_one]
    have hpt : ∀ p : ZMod N × ZMod N,
        (1 / 4 : ℝ) * (u p ^ 2 - 1) ^ 2 = (1 / 4 : ℝ) * u p ^ 4 - (1 / 2 : ℝ) * (u p * u p) +
          1 / 4 := fun _ ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul, Nat.cast_mul]
    ring
  rw [hdw]
  ring

/-- Literal unscaled formula $\frac{1}{2}\|u_h\|_2^2 +
\frac{\varepsilon^2 [J \circledast \mathbf{1}]}{2}\|u_h\|_2^2 +
\frac{1}{2}(u_h \| J \circledast u_h)$ printed on line 551 of `NCHV3.tex` (omitting
$\varepsilon^2 h^2$). -/
def discreteEnergyConcaveUnscaled (L ε : ℝ) {N : ℕ} [NeZero N] (J : VertexGrid N)
    (u : CellGrid N) : ℝ :=
  (1 / 2 : ℝ) * l2Norm L u ^ 2 + (ε ^ 2 * convOne L J / 2) * l2Norm L u ^ 2 +
    (1 / 2 : ℝ) * cellInner u (gridConv L J u)

/-- Disproof for the unscaled Eq. (3.20) (`NCHV3.tex`, line 551): whenever
$\varepsilon^2 h^2 \ne 1$ and $(u_h \| [J \circledast u_h]) \ne 0$, the literal unscaled expression
`discreteEnergyConcaveUnscaled` violates $E_h(u_h) = E_{c,h}(u_h) - E_{e,h}(u_h)$. -/
theorem not_discreteEnergy_eq_convex_sub_unscaledConcave {L ε : ℝ} {N : ℕ} [NeZero N]
    {J : VertexGrid N} {u : CellGrid N}
    (hscale : ε ^ 2 * gridStep L N ^ 2 ≠ 1)
    (hconv_ne : cellInner u (gridConv L J u) ≠ 0) :
    discreteEnergy L ε J u ≠
      discreteEnergyConvex L ε J u - discreteEnergyConcaveUnscaled L ε J u := by
  rw [discreteEnergy_eq_convex_sub_concave]
  intro heq
  have hdiff : discreteEnergyConcave L ε J u = discreteEnergyConcaveUnscaled L ε J u := by linarith
  unfold discreteEnergyConcave discreteEnergyConcaveUnscaled at hdiff
  have hmul : (ε ^ 2 * gridStep L N ^ 2 - 1) * cellInner u (gridConv L J u) = 0 := by linarith
  rcases mul_eq_zero.mp hmul with h1 | h2
  · exact hscale (sub_eq_zero.mp h1)
  · exact hconv_ne h2

/-- Concrete non-vacuity witness for `not_discreteEnergy_eq_convex_sub_unscaledConcave` on the
$3 \times 3$ periodic grid ($L = 1, \varepsilon = 1, h = 1/3$). -/
theorem exists_convexSplitting_unscaled_counterexample :
    ∃ (L ε : ℝ) (J : VertexGrid 3) (u : CellGrid 3),
      0 < L ∧ 0 < ε ∧ (∀ q, 0 < J q) ∧ IsEvenVertex J ∧
      discreteEnergy L ε J u ≠
        discreteEnergyConvex L ε J u - discreteEnergyConcaveUnscaled L ε J u := by
  refine ⟨1, 1, fun _ ↦ 1, oneCellGrid 3, one_pos, one_pos, fun _ ↦ one_pos,
    (isEvenVertex_iff (N := 3) (fun _ ↦ 1)).mpr (fun _ ↦ rfl), ?_⟩
  refine not_discreteEnergy_eq_convex_sub_unscaledConcave ?_ ?_
  · rw [gridStep_def]; norm_num
  · simp [cellInner_def, gridConv_apply, oneCellGrid_apply, gridStep_def, Fintype.card_prod,
      ZMod.card]

/-! ### Convex Splitting Scheme, Theorem 3.5, and Theorem 3.6 -/

/-- Single step of the first-order convex splitting scheme Eq. (3.17) (`\label{eq37}`). -/
def IsConvexSplittingStep (L τ ε : ℝ) {N : ℕ} [NeZero N] (J : VertexGrid N)
    (u_curr u_next ω_next : CellGrid N) : Prop :=
  (fun p ↦ (u_next p - u_curr p) / τ) = laplacianH L ω_next ∧
  ω_next = fun p ↦ u_next p ^ 3 + 2 * ε ^ 2 * convOne L J * u_next p -
    u_curr p - ε ^ 2 * convOne L J * u_curr p - ε ^ 2 * gridConv L J u_curr p

@[simp]
theorem isConvexSplittingStep_iff (L τ ε : ℝ) {N : ℕ} [NeZero N] (J : VertexGrid N)
    (u_curr u_next ω_next : CellGrid N) :
    IsConvexSplittingStep L τ ε J u_curr u_next ω_next ↔
      (fun p ↦ (u_next p - u_curr p) / τ) = laplacianH L ω_next ∧
      ω_next = fun p ↦ u_next p ^ 3 + 2 * ε ^ 2 * convOne L J * u_next p -
        u_curr p - ε ^ 2 * convOne L J * u_curr p - ε ^ 2 * gridConv L J u_curr p := by
  delta IsConvexSplittingStep; exact Iff.rfl

/-- Sequence $(u_h^n, \omega_h^n)_{n \ge 0}$ generated by the convex splitting scheme Eq. (3.17). -/
def IsConvexSplittingSeq (L τ ε : ℝ) {N : ℕ} [NeZero N] (J : VertexGrid N)
    (u ω : ℕ → CellGrid N) : Prop :=
  ∀ n : ℕ, IsConvexSplittingStep L τ ε J (u n) (u (n + 1)) (ω (n + 1))

@[simp]
theorem isConvexSplittingSeq_iff (L τ ε : ℝ) {N : ℕ} [NeZero N] (J : VertexGrid N)
    (u ω : ℕ → CellGrid N) :
    IsConvexSplittingSeq L τ ε J u ω ↔
      ∀ n : ℕ, IsConvexSplittingStep L τ ε J (u n) (u (n + 1)) (ω (n + 1)) := by
  delta IsConvexSplittingSeq; exact Iff.rfl

theorem IsConvexSplittingStep.lap_eq {L τ ε : ℝ} {N : ℕ} [NeZero N] {J : VertexGrid N}
    {u_curr u_next ω_next : CellGrid N}
    (hstep : IsConvexSplittingStep L τ ε J u_curr u_next ω_next) :
    (fun p ↦ (u_next p - u_curr p) / τ) = laplacianH L ω_next :=
  hstep.1

theorem IsConvexSplittingStep.pot_eq {L τ ε : ℝ} {N : ℕ} [NeZero N] {J : VertexGrid N}
    {u_curr u_next ω_next : CellGrid N}
    (hstep : IsConvexSplittingStep L τ ε J u_curr u_next ω_next) :
    ω_next = fun p ↦ u_next p ^ 3 + 2 * ε ^ 2 * convOne L J * u_next p -
      u_curr p - ε ^ 2 * convOne L J * u_curr p - ε ^ 2 * gridConv L J u_curr p :=
  hstep.2

theorem IsConvexSplittingSeq.step {L τ ε : ℝ} {N : ℕ} [NeZero N] {J : VertexGrid N}
    {u ω : ℕ → CellGrid N} (hseq : IsConvexSplittingSeq L τ ε J u ω) (n : ℕ) :
    IsConvexSplittingStep L τ ε J (u n) (u (n + 1)) (ω (n + 1)) :=
  hseq n

/-- Matrix-form convex splitting step Eq. (3.19) (`\label{eq38}`) with
$\gamma_2 = 2 \varepsilon^2 [J \circledast \mathbf{1}] + 1$. -/
def IsConvexSplittingMatrixStep (L τ ε : ℝ) {N : ℕ} [NeZero N] (J : VertexGrid N)
    (u_curr u_next ω_next : CellGrid N) : Prop :=
  (fun p ↦ (u_next p - u_curr p) / τ) = -(negLaplacianMatrix L N *ᵥ ω_next) ∧
  ω_next = (fun p ↦ u_next p ^ 3 - u_next p) + ε ^ 2 • (nonlocalMatrix L J *ᵥ u_curr) +
    (2 * ε ^ 2 * convOne L J + 1) • (u_next - u_curr)

theorem isConvexSplittingMatrixStep_iff_step (L τ ε : ℝ) {N : ℕ} [NeZero N] (J : VertexGrid N)
    (u_curr u_next ω_next : CellGrid N) :
    IsConvexSplittingMatrixStep L τ ε J u_curr u_next ω_next ↔
      IsConvexSplittingStep L τ ε J u_curr u_next ω_next := by
  unfold IsConvexSplittingMatrixStep IsConvexSplittingStep
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨?_, ?_⟩
  · rw [h1]; funext p; simp [negLaplacianMatrix_mulVec_eq_neg_laplacianH]
  · rw [h2]; funext p
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, nonlocalMatrix_mulVec_eq]
    ring
  · rw [h1]; funext p; simp [negLaplacianMatrix_mulVec_eq_neg_laplacianH]
  · rw [h2]; funext p
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, nonlocalMatrix_mulVec_eq]
    ring

theorem IsConvexSplittingStep.mass_conservation {L τ ε : ℝ} (hL : 0 < L) (hτ : 0 < τ)
    {N : ℕ} [NeZero N] {J : VertexGrid N} {u_curr u_next ω_next : CellGrid N}
    (hstep : IsConvexSplittingStep L τ ε J u_curr u_next ω_next) :
    cellInner (u_next - u_curr) (oneCellGrid N) = 0 ∧
    cellInner u_next (oneCellGrid N) = cellInner u_curr (oneCellGrid N) := by
  let μ : CellGrid N → CellGrid N := fun z p ↦
    z p ^ 3 + 2 * ε ^ 2 * convOne L J * z p -
      u_curr p - ε ^ 2 * convOne L J * u_curr p - ε ^ 2 * gridConv L J u_curr p
  have hequiv := (laplacianH_shifted_grad_eq_zero_iff hL (one_div_pos.mpr hτ)
    (Submodule.zero_mem (zeroMeanSubspace N)) μ u_next ω_next).mp
    ⟨by simpa [div_eq_inv_mul] using hstep.1, hstep.2⟩
  exact ⟨mem_zeroMeanSubspace_iff.mp (sub_mem_zeroMeanSubspace_of_mass_eq hequiv.1), hequiv.1⟩

theorem IsConvexSplittingSeq.mass_conservation {L τ ε : ℝ} (hL : 0 < L) (hτ : 0 < τ)
    {N : ℕ} [NeZero N] {J : VertexGrid N} {u ω : ℕ → CellGrid N}
    (hseq : IsConvexSplittingSeq L τ ε J u ω) (n : ℕ) :
    cellInner (u n) (oneCellGrid N) = cellInner (u 0) (oneCellGrid N) := by
  induction n with
  | zero => rfl
  | succ k ih => exact ((hseq k).mass_conservation hL hτ).2.trans ih

/-- Theorem 3.5 (`\label{the6}`, unconditional unique solvability): for every $\tau > 0$ and
nonnegative kernel $J \ge 0$, the first-order convex splitting scheme Eq. (3.17) has a unique
solution $(u_h^{n+1}, \omega_h^{n+1})$ for every $u_h^n$. -/
theorem existsUnique_convexSplittingStep {L τ ε : ℝ} (hL : 0 < L) (hτ : 0 < τ)
    {N : ℕ} [NeZero N] {J : VertexGrid N} (hJ_nn : ∀ q, 0 ≤ J q) (u_curr : CellGrid N) :
    ∃ (u_next ω_next : CellGrid N),
      IsConvexSplittingStep L τ ε J u_curr u_next ω_next ∧
      (∀ u' ω' : CellGrid N,
        IsConvexSplittingStep L τ ε J u_curr u' ω' → u' = u_next ∧ ω' = ω_next) := by
  have hh_sq_pos : 0 < gridStep L N ^ 2 := sq_pos_of_pos (gridStep_pos hL N)
  have hc1_nn : 0 ≤ convOne L J := by
    rw [convOne_def]; exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun q _ ↦ hJ_nn q)
  set f_lin : CellGrid N := fun p ↦
    u_curr p + ε ^ 2 * convOne L J * u_curr p + ε ^ 2 * gridConv L J u_curr p
  let μ : CellGrid N → CellGrid N := fun z p ↦
    z p ^ 3 + 2 * ε ^ 2 * convOne L J * z p - f_lin p
  let G : CellGrid N → ℝ := fun z ↦
    (1 / (2 * τ)) * hMinus1Norm L hL (z - u_curr) ^ 2 +
      gridStep L N ^ 2 * ∑ p : ZMod N × ZMod N,
        ((1 / 4 : ℝ) * z p ^ 4 + ε ^ 2 * convOne L J * z p ^ 2 - f_lin p * z p)
  have hinv0 : invNegLaplacian L hL (0 : CellGrid N) = 0 := invNegLaplacian_zero hL
  let gradG : CellGrid N → CellGrid N := fun z p ↦
    (1 / τ) * invNegLaplacian L hL (z - u_curr) p - invNegLaplacian L hL 0 p + μ z p
  obtain ⟨c_min, _, _, hc_min, _, _, hspec⟩ := exists_invNegLaplacian_spectral_bounds hL N
  have hG_cont : Continuous (fun y : EuclideanSpace ℝ (Fin (reducedDim N)) ↦
      G (fromReduced u_curr y)) := by
    have h1 : Continuous (fun y ↦
        (1 / (2 * τ)) * hMinus1Norm L hL (fromReduced u_curr y - u_curr) ^ 2) :=
      continuous_const.mul (continuous_hMinus1Norm_sq_fromReduced hL u_curr)
    have h2 : Continuous (fun y : EuclideanSpace ℝ (Fin (reducedDim N)) ↦
        gridStep L N ^ 2 * ∑ p : ZMod N × ZMod N,
          ((1 / 4 : ℝ) * fromReduced u_curr y p ^ 4 +
            ε ^ 2 * convOne L J * fromReduced u_curr y p ^ 2 -
            f_lin p * fromReduced u_curr y p)) := by
      refine continuous_const.mul (continuous_finsetSum _ fun p _ ↦ ?_)
      have hcp : Continuous (fun y ↦ fromReduced u_curr y p) :=
        (continuous_apply p).comp (continuous_fromReduced u_curr)
      exact ((continuous_const.mul (hcp.pow 4)).add
        (continuous_const.mul (hcp.pow 2))).sub (continuous_const.mul hcp)
    exact h1.add h2
  have hG_coerc : ∃ α > (0 : ℝ), ∃ C : ℝ, ∀ y : EuclideanSpace ℝ (Fin (reducedDim N)),
      α * ‖y‖ ^ 2 - C ≤ G (fromReduced u_curr y) := by
    set C₀ := gridStep L N ^ 2 * ∑ p : ZMod N × ZMod N, ((1 : ℝ) + f_lin p ^ 2 / 2)
    refine ⟨(1 / 2 : ℝ) * gridStep L N ^ 2, by positivity, C₀, fun y ↦ ?_⟩
    set z := fromReduced u_curr y
    have hpt : ∀ p : ZMod N × ZMod N,
        (1 / 2 : ℝ) * z p ^ 2 - (1 + f_lin p ^ 2 / 2) ≤
          (1 / 4 : ℝ) * z p ^ 4 + ε ^ 2 * convOne L J * z p ^ 2 - f_lin p * z p := fun p ↦ by
      have hsq1 : 0 ≤ (1 / 4 : ℝ) * (z p ^ 2 - 2) ^ 2 := by positivity
      have hsq2 : 0 ≤ (1 / 2 : ℝ) * (z p - f_lin p) ^ 2 := by positivity
      have hsq3 : 0 ≤ ε ^ 2 * convOne L J * z p ^ 2 := by positivity
      linarith
    have hsum := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) ↦ hpt p) hh_sq_pos.le
    rw [Finset.sum_sub_distrib, mul_sub] at hsum
    have hnorm : gridStep L N ^ 2 * ((1 / 2 : ℝ) * ‖y‖ ^ 2) ≤
        gridStep L N ^ 2 * ∑ p, (1 / 2 : ℝ) * z p ^ 2 := by
      rw [← Finset.mul_sum]
      have h1 : ∑ p, z p ^ 2 = cellInner z z := by simp [cellInner_def, sq]
      rw [h1]
      conv_lhs => rw [← toReduced_fromReduced u_curr y]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (norm_sq_toReduced_le_cellInner z) (by norm_num)) hh_sq_pos.le
    have hh1_nn : 0 ≤ (1 / (2 * τ)) * hMinus1Norm L hL (z - u_curr) ^ 2 := by positivity
    dsimp only [G, C₀]
    linarith
  have hG_deriv : ∀ (z ψ : CellGrid N),
      cellInner z (oneCellGrid N) = cellInner u_curr (oneCellGrid N) →
      ψ ∈ zeroMeanSubspace N →
      HasDerivAt (fun t : ℝ ↦ G (z + t • ψ)) (gridStep L N ^ 2 * cellInner (gradG z) ψ) 0 := by
    intro z ψ hz hψ
    have hz_mem := sub_mem_zeroMeanSubspace_of_mass_eq hz
    have hd1 := (hasDerivAt_hMinus1Norm_sq_shift hL hz_mem hψ).const_mul (1 / τ)
    have hd2 : HasDerivAt
        (fun t : ℝ ↦ gridStep L N ^ 2 * ∑ p,
          ((1 / 4 : ℝ) * (z + t • ψ) p ^ 4 + ε ^ 2 * convOne L J * (z + t • ψ) p ^ 2 -
            f_lin p * (z + t • ψ) p))
        (gridStep L N ^ 2 * ∑ p, μ z p * ψ p) 0 := by
      have hrew :
          (fun t : ℝ ↦ gridStep L N ^ 2 * ∑ p,
            ((1 / 4 : ℝ) * (z + t • ψ) p ^ 4 + ε ^ 2 * convOne L J * (z + t • ψ) p ^ 2 -
              f_lin p * (z + t • ψ) p)) =
          fun t : ℝ ↦ gridStep L N ^ 2 * ∑ p,
            ((1 / 4 : ℝ) * (z p + t * ψ p) ^ 4 + ε ^ 2 * convOne L J * (z p + t * ψ p) ^ 2 -
              f_lin p * (z p + t * ψ p)) := by
        funext t; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hrew]
      refine (hasDerivAt_finset_sum_real Finset.univ _ _ 0 fun p _ ↦ ?_).const_mul
        (gridStep L N ^ 2)
      have hlin : HasDerivAt (fun t : ℝ ↦ z p + t * ψ p) (ψ p) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (ψ p)).const_add (z p)
      have hp4 := (hasDerivAt_pow 4 (z p + 0 * ψ p)).comp (0 : ℝ) hlin |>.const_mul (1 / 4 : ℝ)
      have hp2 := (hasDerivAt_pow 2 (z p + 0 * ψ p)).comp (0 : ℝ) hlin |>.const_mul
        (ε ^ 2 * convOne L J)
      have hp1 := hlin.const_mul (f_lin p)
      exact ((hp4.add hp2).sub hp1).congr_deriv (by dsimp only [μ]; simp; ring)
    have hfn : (fun t : ℝ ↦ G (z + t • ψ)) =
        fun t : ℝ ↦ (1 / τ) * ((1 / 2 : ℝ) * hMinus1Norm L hL ((z + t • ψ) - u_curr) ^ 2) +
          gridStep L N ^ 2 * ∑ p, ((1 / 4 : ℝ) * (z + t • ψ) p ^ 4 +
            ε ^ 2 * convOne L J * (z + t • ψ) p ^ 2 - f_lin p * (z + t • ψ) p) := by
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
    have hloc_nn : 0 ≤ ∑ p : ZMod N × ZMod N, (μ z₁ p - μ z₂ p) * ψ p := by
      refine Finset.sum_nonneg fun p _ ↦ ?_
      have hid : (μ z₁ p - μ z₂ p) * (z₁ p - z₂ p) =
          (z₁ p - z₂ p) ^ 2 * ((z₁ p + z₂ p / 2) ^ 2 + (3 / 4 : ℝ) * z₂ p ^ 2 +
            2 * ε ^ 2 * convOne L J) := by dsimp only [μ]; ring
      dsimp only [ψ, Pi.sub_apply]; rw [hid]; positivity
    have hexp : gridStep L N ^ 2 * cellInner (gradG z₁ - gradG z₂) ψ =
        (1 / τ) * hMinus1Norm L hL ψ ^ 2 +
          gridStep L N ^ 2 * ∑ p, (μ z₁ p - μ z₂ p) * ψ p := by
      rw [hMinus1Norm_sq_of_mem_zeroMeanSubspace L hL hψ_mem]
      dsimp only [gradG]
      simp only [hinv0, Pi.zero_apply, sub_zero, cellInner_def, Pi.sub_apply]
      have hsum_eq : ∑ p, ((1 / τ * invNegLaplacian L hL (z₁ - u_curr) p + μ z₁ p) -
            (1 / τ * invNegLaplacian L hL (z₂ - u_curr) p + μ z₂ p)) * ψ p =
          (1 / τ) * (∑ p, invNegLaplacian L hL ψ p * ψ p) + ∑ p, (μ z₁ p - μ z₂ p) * ψ p := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have h1 : invNegLaplacian L hL (z₁ - u_curr) p - invNegLaplacian L hL (z₂ - u_curr) p =
            invNegLaplacian L hL ψ p := congrFun hinv_diff p
        linear_combination ((1 / τ) * ψ p) * h1
      rw [hsum_eq]; ring
    have hpos_prod : 0 < gridStep L N ^ 2 * cellInner (gradG z₁ - gradG z₂) ψ := by
      have h1 : 0 < (1 / τ) * hMinus1Norm L hL ψ ^ 2 := by positivity
      have h2 : 0 ≤ gridStep L N ^ 2 * ∑ p, (μ z₁ p - μ z₂ p) * ψ p :=
        mul_nonneg hh_sq_pos.le hloc_nn
      linarith
    nlinarith
  obtain ⟨u_next, hu_mass, hu_lap, _, hu_uniq⟩ :=
    existsUnique_critical_of_coercive_monotone hL u_curr G gradG hG_cont hG_coerc hG_deriv hG_mono
  set ω_next := μ u_next
  have hμ_eq : ∀ z : CellGrid N, μ z = fun p ↦ z p ^ 3 + 2 * ε ^ 2 * convOne L J * z p -
      u_curr p - ε ^ 2 * convOne L J * u_curr p - ε ^ 2 * gridConv L J u_curr p :=
    fun z ↦ by funext p; dsimp only [μ, f_lin]; ring
  have hstep : IsConvexSplittingStep L τ ε J u_curr u_next ω_next := by
    have heq := (laplacianH_shifted_grad_eq_zero_iff hL (one_div_pos.mpr hτ)
      (Submodule.zero_mem (zeroMeanSubspace N)) μ u_next ω_next).mpr ⟨hu_mass, hu_lap, rfl⟩
    exact ⟨by simpa [div_eq_inv_mul] using heq.1, heq.2.trans (hμ_eq u_next)⟩
  refine ⟨u_next, ω_next, hstep, fun u' ω' h' ↦ ?_⟩
  have hcrit' := (laplacianH_shifted_grad_eq_zero_iff hL (one_div_pos.mpr hτ)
    (Submodule.zero_mem (zeroMeanSubspace N)) μ u' ω').mp
    ⟨by simpa [div_eq_inv_mul] using h'.1, h'.2.trans (hμ_eq u').symm⟩
  have hu_eq : u' = u_next := hu_uniq u' hcrit'.1 hcrit'.2.1
  exact ⟨hu_eq, h'.2.trans (by rw [hu_eq, ← hμ_eq u_next])⟩

/-- Infinite-trajectory existence producer for `IsConvexSplittingSeq`. -/
theorem exists_convexSplittingSeq {L τ ε : ℝ} (hL : 0 < L) (hτ : 0 < τ)
    {N : ℕ} [NeZero N] {J : VertexGrid N} (hJ_nn : ∀ q, 0 ≤ J q) (u₀ : CellGrid N) :
    ∃ (u ω : ℕ → CellGrid N), u 0 = u₀ ∧ IsConvexSplittingSeq L τ ε J u ω := by
  have hex : ∀ v : CellGrid N, ∃ (u_next ω_next : CellGrid N),
      IsConvexSplittingStep L τ ε J v u_next ω_next := fun v ↦ by
    obtain ⟨u_next, ω_next, hstep, _⟩ := existsUnique_convexSplittingStep hL hτ hJ_nn v
    exact ⟨u_next, ω_next, hstep⟩
  choose nextU nextW hnext using hex
  let u : ℕ → CellGrid N := fun n ↦ Nat.rec u₀ (fun _ prev ↦ nextU prev) n
  let ω : ℕ → CellGrid N := fun n ↦
    match n with
    | 0 => chemPotential L ε J u₀
    | k + 1 => nextW (u k)
  exact ⟨u, ω, rfl, fun n ↦ hnext (u n)⟩

/-- Theorem 3.5 (Eq. (3.18), `\label{eq40}`): unconditional discrete energy dissipation law for the
first-order convex splitting scheme. -/
theorem IsConvexSplittingStep.energy_dissipation {L τ ε : ℝ} (hτ : 0 < τ)
    {N : ℕ} [NeZero N] {J : VertexGrid N} (hJ_nn : ∀ q, 0 ≤ J q) (hJ_even : IsEvenVertex J)
    {u_curr u_next ω_next : CellGrid N}
    (hstep : IsConvexSplittingStep L τ ε J u_curr u_next ω_next) :
    discreteEnergy L ε J u_next + τ * h1SemiNorm L ω_next ^ 2 +
      ε ^ 2 * convOne L J * l2Norm L (u_next - u_curr) ^ 2 ≤
        discreteEnergy L ε J u_curr := by
  set δ := u_next - u_curr
  have htest1 : gridStep L N ^ 2 * cellInner ω_next δ = -(τ * h1SemiNorm L ω_next ^ 2) := by
    have hδ : δ = τ • laplacianH L ω_next := by
      funext p
      have hp := congrFun hstep.1 p
      dsimp only [δ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linarith [(div_eq_iff hτ.ne').mp hp]
    rw [hδ, cellInner_smul_right, h1SemiNorm_sq, summation_by_parts_grad L ω_next ω_next]
    ring
  have hquartic : gridStep L N ^ 2 * cellInner (fun p ↦ doubleWell (u_next p)) (oneCellGrid N) -
      gridStep L N ^ 2 * cellInner (fun p ↦ doubleWell (u_curr p)) (oneCellGrid N) ≤
      gridStep L N ^ 2 * ∑ p : ZMod N × ZMod N, (u_next p ^ 3 - u_curr p) * δ p := by
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    simp only [cellInner_def, oneCellGrid_apply, mul_one, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    rw [doubleWell_apply, doubleWell_apply]
    have hid : (u_next p ^ 3 - u_curr p) * (u_next p - u_curr p) -
        ((1 / 4 : ℝ) * (u_next p ^ 2 - 1) ^ 2 - (1 / 4 : ℝ) * (u_curr p ^ 2 - 1) ^ 2) =
        (1 / 4 : ℝ) * (u_next p - u_curr p) ^ 2 *
          (2 * u_next p ^ 2 + (u_next p + u_curr p) ^ 2 + 2) := by ring
    have hnn : 0 ≤ (1 / 4 : ℝ) * (u_next p - u_curr p) ^ 2 *
        (2 * u_next p ^ 2 + (u_next p + u_curr p) ^ 2 + 2) := by positivity
    dsimp only [δ, Pi.sub_apply]
    linarith
  have hpol_l2 : cellInner (fun p ↦ 2 * u_next p - u_curr p) δ =
      (1 / 2 : ℝ) * cellInner u_next u_next - (1 / 2 : ℝ) * cellInner u_curr u_curr +
        (3 / 2 : ℝ) * cellInner δ δ := by
    simp only [cellInner_def, δ, Pi.sub_apply]
    have hpt : ∀ a b : ℝ, (2 * a - b) * (a - b) =
        (1 / 2 : ℝ) * (a * a) - (1 / 2 : ℝ) * (b * b) + (3 / 2 : ℝ) * ((a - b) * (a - b)) :=
      fun _ _ ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hpol_conv : cellInner u_next (gridConv L J u_next) -
      cellInner u_curr (gridConv L J u_curr) =
      2 * cellInner (gridConv L J u_curr) δ + cellInner δ (gridConv L J δ) := by
    have h1 := cellInner_gridConv_polarization L hJ_even u_curr u_next
    have hneg_δ : gridConv L J (u_curr - u_next) = -gridConv L J δ := by
      rw [show u_curr - u_next = (-1 : ℝ) • δ by funext p; simp [δ], gridConv_smul]
      funext p; simp
    have h2 : cellInner (u_curr - u_next) (gridConv L J (u_curr - u_next)) =
        cellInner δ (gridConv L J δ) := by
      rw [hneg_δ, show u_curr - u_next = -δ by funext p; simp [δ],
        cellInner_neg_left, cellInner_neg_right, neg_neg]
    have h3 : cellInner (gridConv L J u_curr) (u_curr - u_next) =
        -cellInner (gridConv L J u_curr) δ := by
      rw [show u_curr - u_next = -δ by funext p; simp [δ], cellInner_neg_right]
    linarith
  have hω_expand : gridStep L N ^ 2 * cellInner ω_next δ =
      gridStep L N ^ 2 * (∑ p, (u_next p ^ 3 - u_curr p) * δ p) +
        ε ^ 2 * convOne L J * (gridStep L N ^ 2 *
          cellInner (fun p ↦ 2 * u_next p - u_curr p) δ) -
        ε ^ 2 * gridStep L N ^ 2 * cellInner (gridConv L J u_curr) δ := by
    rw [hstep.2]
    simp only [cellInner_def, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by dsimp only [δ, Pi.sub_apply]; ring
  have hsum_quad_nn : 0 ≤ convOne L J * cellInner δ δ + cellInner δ (gridConv L J δ) := by
    have habs := abs_cellInner_gridConv_le L hJ_nn δ δ one_pos
    have h1 : (1 / 2 : ℝ) * cellInner δ δ + (1 / (2 * (1 : ℝ))) * cellInner δ δ =
        cellInner δ δ := by ring
    rw [h1] at habs
    linarith [neg_le_of_abs_le habs]
  have hmul_nl : 0 ≤ (ε ^ 2 / 2) * gridStep L N ^ 2 *
      (convOne L J * cellInner δ δ + cellInner δ (gridConv L J δ)) :=
    mul_nonneg (by positivity) hsum_quad_nn
  have halg :
      ((ε ^ 2 * convOne L J / 2) * (gridStep L N ^ 2 * cellInner u_next u_next) -
        (ε ^ 2 / 2) * gridStep L N ^ 2 * cellInner u_next (gridConv L J u_next)) -
      ((ε ^ 2 * convOne L J / 2) * (gridStep L N ^ 2 * cellInner u_curr u_curr) -
        (ε ^ 2 / 2) * gridStep L N ^ 2 * cellInner u_curr (gridConv L J u_curr)) +
      ε ^ 2 * convOne L J * (gridStep L N ^ 2 * cellInner δ δ) =
      (ε ^ 2 * convOne L J *
        (gridStep L N ^ 2 * cellInner (fun p ↦ 2 * u_next p - u_curr p) δ) -
        ε ^ 2 * gridStep L N ^ 2 * cellInner (gridConv L J u_curr) δ) -
      (ε ^ 2 / 2) * gridStep L N ^ 2 *
        (convOne L J * cellInner δ δ + cellInner δ (gridConv L J δ)) := by
    linear_combination (ε ^ 2 * convOne L J * gridStep L N ^ 2) * hpol_l2.symm -
      ((ε ^ 2 / 2) * gridStep L N ^ 2) * hpol_conv
  rw [discreteEnergy_def, discreteEnergy_def, l2Norm_sq, l2Norm_sq, l2Norm_sq]
  linarith

/-- Theorem 3.6 (`\label{the5}`): for any $\tau > 0$, every sequence $(u_h^n, \omega_h^n)_{n \ge 0}$
generated by the first-order convex splitting scheme Eq. (3.17) converges to a steady state
$(u_h^\infty, \omega_h^\infty)$ solving `IsSteadyState` Eq. (3.8) with
$\Delta_h \omega_h^\infty = 0$. -/
theorem convexSplittingSeq_tendsto_steadyState {L τ ε : ℝ} (hL : 0 < L) (hτ : 0 < τ)
    {N : ℕ} [NeZero N] {J : VertexGrid N} (hJ_nn : ∀ q, 0 ≤ J q) (hJ_even : IsEvenVertex J)
    {u ω : ℕ → CellGrid N} (hseq : IsConvexSplittingSeq L τ ε J u ω) :
    ∃ (u_inf ω_inf : CellGrid N),
      Tendsto u atTop (𝓝 u_inf) ∧
      Tendsto ω atTop (𝓝 ω_inf) ∧
      IsSteadyState L ε J (u 0) u_inf ω_inf ∧
      laplacianH L ω_inf = 0 := by
  have hmass : ∀ n : ℕ, cellInner (u n) (oneCellGrid N) = cellInner (u 0) (oneCellGrid N) :=
    hseq.mass_conservation hL hτ
  have hc1_nn : 0 ≤ convOne L J := by
    rw [convOne_def]; exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun q _ ↦ hJ_nn q)
  have hdiss : ∀ n : ℕ, discreteEnergy L ε J (u (n + 1)) + τ * h1SemiNorm L (ω (n + 1)) ^ 2 +
      ε ^ 2 * convOne L J * l2Norm L (u (n + 1) - u n) ^ 2 ≤ discreteEnergy L ε J (u n) :=
    fun n ↦ (hseq n).energy_dissipation hτ hJ_nn hJ_even
  have he_le_0 : ∀ n : ℕ, discreteEnergy L ε J (u n) ≤ discreteEnergy L ε J (u 0) := by
    intro n; induction n with
    | zero => exact le_rfl
    | succ k ih =>
      have hnn1 : 0 ≤ τ * h1SemiNorm L (ω (k + 1)) ^ 2 := by positivity
      have hnn2 : 0 ≤ ε ^ 2 * convOne L J * l2Norm L (u (k + 1) - u k) ^ 2 := by positivity
      linarith [hdiss k]
  have hl2_bdd : ∀ n : ℕ,
      l2Norm L (u n) ^ 2 ≤ 2 * discreteEnergy L ε J (u 0) + (3 / 2 : ℝ) * L ^ 2 := fun n ↦ by
    linarith [discreteEnergy_ge_half_l2Norm_sq L ε hJ_nn (u n), he_le_0 n]
  set Y : ℕ → EuclideanSpace ℝ (Fin (reducedDim N)) := fun n ↦ toReduced (u n)
  have hY_bdd : Bornology.IsBounded (Set.range Y) :=
    isBounded_range_toReduced_of_l2Norm_sq_le hL hl2_bdd
  obtain ⟨c_min, _, C_inv, hc_min, _, hC_inv, hspec⟩ := exists_invNegLaplacian_spectral_bounds hL N
  have hh_sq_pos : 0 < gridStep L N ^ 2 := sq_pos_of_pos (gridStep_pos hL N)
  have hω_proj : ∀ n : ℕ,
      (zeroMeanProj N (ω (n + 1))).1 = -(1 / τ) • invNegLaplacian L hL (u (n + 1) - u n) := by
    intro n
    have hdiff_mem : u (n + 1) - u n ∈ zeroMeanSubspace N :=
      mem_zeroMeanSubspace_iff.mpr ((hseq n).mass_conservation hL hτ).1
    have hlap_eq : (fun p ↦ -laplacianH L (zeroMeanProj N (ω (n + 1))).1 p) =
        -(1 / τ) • (u (n + 1) - u n) := by
      rw [laplacianH_zeroMeanProj, ← (hseq n).1]
      funext p; simp [div_eq_inv_mul]
    rw [← invNegLaplacian_negLaplacian_of_mem_zeroMeanSubspace L hL
      (zeroMeanProj N (ω (n + 1))).2, hlap_eq,
      invNegLaplacian_smul_of_mem hL (-(1 / τ)) hdiff_mem]
  have hh1_ω_eq : ∀ n : ℕ,
      τ * h1SemiNorm L (ω (n + 1)) ^ 2 = (1 / τ) * hMinus1Norm L hL (u (n + 1) - u n) ^ 2 := by
    intro n
    have hdiff_mem : u (n + 1) - u n ∈ zeroMeanSubspace N :=
      mem_zeroMeanSubspace_iff.mpr ((hseq n).mass_conservation hL hτ).1
    have hgrad_proj : h1SemiNorm L (ω (n + 1)) ^ 2 =
        h1SemiNorm L (zeroMeanProj N (ω (n + 1))).1 ^ 2 := by
      rw [h1SemiNorm_sq_eq_neg_laplacian, h1SemiNorm_sq_eq_neg_laplacian, laplacianH_zeroMeanProj,
        cellInner_comm, cellInner_zeroMeanProj_right _ (negLaplacian_mem_zeroMeanSubspace _ _),
        cellInner_comm]
    rw [hgrad_proj, hω_proj n, h1SemiNorm_sq,
      hMinus1Norm_sq_eq_h1SemiNorm_invNegLaplacian L hL hdiff_mem, h1SemiNorm_sq]
    have hsmul_grad : gradInner L (-(1 / τ) • invNegLaplacian L hL (u (n + 1) - u n))
        (-(1 / τ) • invNegLaplacian L hL (u (n + 1) - u n)) =
        (1 / τ ^ 2) * gradInner L (invNegLaplacian L hL (u (n + 1) - u n))
          (invNegLaplacian L hL (u (n + 1) - u n)) := by
      simp only [gradInner_def, edgeXInner_eq_sum, edgeYInner_eq_sum, gradX_apply, gradY_apply,
        Pi.smul_apply, smul_eq_mul]
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun p _ ↦ by ring
    rw [hsmul_grad]
    field_simp [hτ.ne']
  have hH1 : ∃ c₂ > (0 : ℝ), ∀ n : ℕ,
      reducedEnergy L ε J (u 0) (Y n) - reducedEnergy L ε J (u 0) (Y (n + 1)) ≥
        c₂ * ‖Y (n + 1) - Y n‖ ^ 2 := by
    refine ⟨c_min / (τ * gridStep L N ^ 2), by positivity, fun n ↦ ?_⟩
    have hdiff_mem : u (n + 1) - u n ∈ zeroMeanSubspace N :=
      mem_zeroMeanSubspace_iff.mpr ((hseq n).mass_conservation hL hτ).1
    have h1 := hdiss n
    rw [hh1_ω_eq n, discreteEnergy_eq_gridStep_sq_mul_reducedEnergy L ε J (hmass (n + 1)),
      discreteEnergy_eq_gridStep_sq_mul_reducedEnergy L ε J (hmass n)] at h1
    have hnn_extra : 0 ≤ ε ^ 2 * convOne L J * l2Norm L (u (n + 1) - u n) ^ 2 := by positivity
    have h2 : c_min * ‖Y (n + 1) - Y n‖ ^ 2 ≤ hMinus1Norm L hL (u (n + 1) - u n) ^ 2 := by
      simpa only [Y, toReduced_sub] using (hspec (u (n + 1) - u n) hdiff_mem).1
    have hmul := mul_le_mul_of_nonneg_left h2 (one_div_pos.mpr hτ).le
    have hmul_eq : (1 / τ) * (c_min * ‖Y (n + 1) - Y n‖ ^ 2) =
        (c_min / τ) * ‖Y (n + 1) - Y n‖ ^ 2 := by ring
    rw [hmul_eq] at hmul
    have hdiv := (div_le_iff₀ hh_sq_pos).mpr (show
      (c_min / τ) * ‖Y (n + 1) - Y n‖ ^ 2 ≤
        (reducedEnergy L ε J (u 0) (Y n) - reducedEnergy L ε J (u 0) (Y (n + 1))) *
          gridStep L N ^ 2 by dsimp only [Y] at h1 ⊢; linarith)
    calc reducedEnergy L ε J (u 0) (Y n) - reducedEnergy L ε J (u 0) (Y (n + 1))
        ≥ (c_min / τ) * ‖Y (n + 1) - Y n‖ ^ 2 / gridStep L N ^ 2 := hdiv
      _ = (c_min / (τ * gridStep L N ^ 2)) * ‖Y (n + 1) - Y n‖ ^ 2 := by ring
  have hH2 : ∃ c₃ > (0 : ℝ), ∀ n : ℕ,
      ‖gradient (reducedEnergy L ε J (u 0)) (Y (n + 1))‖ ≤ c₃ * ‖Y (n + 1) - Y n‖ := by
    set c₃ := C_inv / τ + (1 + ε ^ 2 * convOne L J) + ε ^ 2 * (convOne L J + 1)
    refine ⟨c₃, by positivity, fun n ↦ ?_⟩
    set δ := u (n + 1) - u n
    have hδ_mem : δ ∈ zeroMeanSubspace N :=
      mem_zeroMeanSubspace_iff.mpr ((hseq n).mass_conservation hL hτ).1
    rw [gradient_reducedEnergy L ε hJ_even (u 0) (Y (n + 1)),
      fromReduced_toReduced_of_mass_eq (hmass (n + 1))]
    have hchem_eq : chemPotential L ε J (u (n + 1)) =
        ω (n + 1) - (1 + ε ^ 2 * convOne L J) • δ - ε ^ 2 • gridConv L J δ := by
      rw [(hseq n).2]
      funext p
      have hc_sub := congrFun (gridConv_sub L J (u (n + 1)) (u n)) p
      dsimp only [δ] at hc_sub ⊢
      simp only [chemPotential_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hc_sub ⊢
      rw [hc_sub]; ring
    rw [hchem_eq, toReduced_sub, toReduced_sub, toReduced_smul, toReduced_smul]
    have hto_ω : toReduced (ω (n + 1)) = (-(1 / τ)) • toReduced (invNegLaplacian L hL δ) := by
      rw [← toReduced_zeroMeanProj (ω (n + 1)), hω_proj n, toReduced_smul]
    have hbnd1 : ‖toReduced (ω (n + 1))‖ ≤ (C_inv / τ) * ‖Y (n + 1) - Y n‖ := by
      rw [hto_ω, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (one_div_pos.mpr hτ)]
      have hb := (hspec δ hδ_mem).2.2
      have hY_sub : toReduced δ = Y (n + 1) - Y n := toReduced_sub _ _
      rw [hY_sub] at hb
      calc (1 / τ) * ‖toReduced (invNegLaplacian L hL δ)‖
          ≤ (1 / τ) * (C_inv * ‖Y (n + 1) - Y n‖) :=
            mul_le_mul_of_nonneg_left hb (by positivity)
        _ = (C_inv / τ) * ‖Y (n + 1) - Y n‖ := by ring
    have hbnd2 : ‖(1 + ε ^ 2 * convOne L J) • toReduced δ‖ =
        (1 + ε ^ 2 * convOne L J) * ‖Y (n + 1) - Y n‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), toReduced_sub]
    have hbnd3 : ‖ε ^ 2 • toReduced (gridConv L J δ)‖ ≤
        ε ^ 2 * (convOne L J + 1) * ‖Y (n + 1) - Y n‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ε)]
      have hc := norm_toReduced_gridConv_le L hJ_nn hδ_mem
      rw [toReduced_sub] at hc
      calc ε ^ 2 * ‖toReduced (gridConv L J δ)‖
          ≤ ε ^ 2 * ((convOne L J + 1) * ‖Y (n + 1) - Y n‖) :=
            mul_le_mul_of_nonneg_left hc (sq_nonneg ε)
        _ = ε ^ 2 * (convOne L J + 1) * ‖Y (n + 1) - Y n‖ := by ring
    have htri1 := norm_sub_le (toReduced (ω (n + 1)) - (1 + ε ^ 2 * convOne L J) • toReduced δ)
      (ε ^ 2 • toReduced (gridConv L J δ))
    have htri2 := norm_sub_le (toReduced (ω (n + 1))) ((1 + ε ^ 2 * convOne L J) • toReduced δ)
    dsimp only [c₃]
    linarith
  obtain ⟨y_star, hy_lim⟩ := tendsto_of_analytic_gradient_descent
    (analyticOnNhd_reducedEnergy L ε J (u 0)) hY_bdd hH1 hH2
  set u_inf := fromReduced (u 0) y_star
  set ω_inf := chemPotential L ε J u_inf
  have hu_lim : Tendsto u atTop (𝓝 u_inf) := by
    have hcomp := (continuous_fromReduced (u 0)).tendsto y_star |>.comp hy_lim
    have heq : (fromReduced (u 0) ∘ Y) = u := funext fun n ↦
      fromReduced_toReduced_of_mass_eq (hmass n)
    rwa [heq] at hcomp
  have hω_succ : Tendsto (fun n ↦ ω (n + 1)) atTop (𝓝 ω_inf) := by
    rw [tendsto_pi_nhds]
    intro p
    have heq : (fun n ↦ ω (n + 1) p) = fun n ↦
        u (n + 1) p ^ 3 + 2 * ε ^ 2 * convOne L J * u (n + 1) p -
          u n p - ε ^ 2 * convOne L J * u n p - ε ^ 2 * gridConv L J (u n) p :=
      funext fun n ↦ congrFun (hseq n).2 p
    rw [heq]
    have hu_succ := hu_lim.comp (tendsto_add_atTop_nat 1)
    have h1 := tendsto_pi_nhds.mp hu_succ p
    have h0 := tendsto_pi_nhds.mp hu_lim p
    have hconv_cont : Continuous (fun v : CellGrid N ↦ gridConv L J v p) := by
      simp only [gridConv_apply]
      exact continuous_const.mul (continuous_finsetSum _ fun q _ ↦
        continuous_const.mul (continuous_apply _))
    have hconv_lim := (hconv_cont.tendsto u_inf).comp hu_lim
    have htot := ((((h1.pow 3).add (h1.const_mul (2 * ε ^ 2 * convOne L J))).sub h0).sub
      (h0.const_mul (ε ^ 2 * convOne L J))).sub (hconv_lim.const_mul (ε ^ 2))
    have hlim_eq : u_inf p ^ 3 + 2 * ε ^ 2 * convOne L J * u_inf p -
        u_inf p - ε ^ 2 * convOne L J * u_inf p - ε ^ 2 * gridConv L J u_inf p = ω_inf p := by
      dsimp only [ω_inf]; rw [chemPotential_apply]; ring
    rwa [hlim_eq] at htot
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
