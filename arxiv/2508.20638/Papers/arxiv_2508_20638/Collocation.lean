module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ernesto Pimentel-García, Lucas O. Müller, Carlos Parés, "High-order fully well-balanced numerical
methods for one-dimensional blood flow with discontinuous properties, friction and gravity",
arXiv:2508.20638 (v1), https://arxiv.org/abs/2508.20638. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.TimeIntegration.GaussCollocation
public import PaperLib.NumericalAnalysis.TimeIntegration.SymmetricCollocation
public import PaperLib.NumericalAnalysis.TimeIntegration.VolumePreserving

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Fin.Rev

/-!
# Symmetric Gauss–Legendre Collocation ODE Solver for Steady-State Reconstruction

Gauss–Legendre collocation ODE solver across forward, backward, and cell-average stencils in
Pimentel-García, Müller, and Parés (`arXiv:2508.20638v1`, Sections 3.2, 3.3, and 3.5).
-/

@[expose] public section

namespace Papers.arxiv_2508_20638

section ReflectionSymmetry

private lemma shiftedLegendreReal_eval_one_sub (n : ℕ) (x : ℝ) :
    (Quadrature.shiftedLegendreReal n).eval (1 - x) =
      (-1 : ℝ) ^ n * (Quadrature.shiftedLegendreReal n).eval x :=
  Quadrature.shiftedLegendreReal_eval_one_sub n x

@[grind =] theorem gaussLegendreUnitNodes_rev (M : ℕ) (j : Fin (M + 1)) :
    Quadrature.gaussLegendreUnitNodes M (Fin.rev j) = 1 - Quadrature.gaussLegendreUnitNodes M j :=
  Quadrature.gaussLegendreUnitNodes_rev_eq M j

private lemma lagrangeBasis_gaussLegendreUnitNodes_eval_one_sub (M : ℕ) (r : Fin (M + 1))
    (τ : ℝ) :
    (Lagrange.basis Finset.univ (Quadrature.gaussLegendreUnitNodes M) (Fin.rev r)).eval (1 - τ) =
      (Lagrange.basis Finset.univ (Quadrature.gaussLegendreUnitNodes M) r).eval τ :=
  Quadrature.lagrangeBasis_gaussLegendreUnitNodes_eval_one_sub M r τ

@[grind =] theorem gaussCollocation_weights_rev (M : ℕ) (r : Fin (M + 1)) :
    (ButcherTableau.gaussCollocation M).weights (Fin.rev r) =
      (ButcherTableau.gaussCollocation M).weights r :=
  ButcherTableau.gaussCollocation_weights_rev M r

private lemma gaussCollocation_matrix_add_rev (M : ℕ) (m r : Fin (M + 1)) :
    (ButcherTableau.gaussCollocation M).matrix m r +
        (ButcherTableau.gaussCollocation M).matrix (Fin.rev m) (Fin.rev r) =
      (ButcherTableau.gaussCollocation M).weights r :=
  ButcherTableau.gaussCollocation_matrix_add_rev M m r

/-- Reflection symmetry of a Butcher tableau under stage reversal `Fin.rev`. -/
public abbrev IsReflectionSymmetricTableau {s : ℕ} (T : ButcherTableau s) : Prop :=
  ButcherTableau.IsReflectionSymmetric T
lemma isReflectionSymmetricTableau_def {s : ℕ} (T : ButcherTableau s) :
    IsReflectionSymmetricTableau T =
      ((∀ m : Fin s, T.nodes (Fin.rev m) = 1 - T.nodes m) ∧
        (∀ m : Fin s, T.weights (Fin.rev m) = T.weights m) ∧
        (∀ m j : Fin s, T.matrix m j + T.matrix (Fin.rev m) (Fin.rev j) = T.weights j)) :=
  ButcherTableau.isReflectionSymmetric_def T
@[grind =] lemma isReflectionSymmetricTableau_iff {s : ℕ} {T : ButcherTableau s} :
    IsReflectionSymmetricTableau T ↔
      (∀ m : Fin s, T.nodes (Fin.rev m) = 1 - T.nodes m) ∧
        (∀ m : Fin s, T.weights (Fin.rev m) = T.weights m) ∧
        (∀ m j : Fin s, T.matrix m j + T.matrix (Fin.rev m) (Fin.rev j) = T.weights j) :=
  ButcherTableau.isReflectionSymmetric_iff
theorem isReflectionSymmetricTableau_gaussCollocation (M : ℕ) :
    IsReflectionSymmetricTableau (ButcherTableau.gaussCollocation M) :=
  ButcherTableau.gaussCollocation_isReflectionSymmetric M
theorem isReflectionSymmetricTableau_implicitMidpointTableau :
    IsReflectionSymmetricTableau implicitMidpointTableau :=
  ButcherTableau.implicitMidpointTableau_isReflectionSymmetric
theorem isReflectionSymmetricTableau_gaussLegendreTwoTableau :
    IsReflectionSymmetricTableau gaussLegendreTwoTableau :=
  ButcherTableau.gaussLegendreTwoTableau_isReflectionSymmetric
private lemma gaussCollocation_one_eq_gaussLegendreTwoTableau :
    ButcherTableau.gaussCollocation 1 = gaussLegendreTwoTableau :=
  ButcherTableau.gaussCollocation_one_eq_gaussLegendreTwoTableau
private lemma half_le_rowSumNorm_gaussCollocation (M : ℕ) :
    1 / 2 ≤ (ButcherTableau.gaussCollocation M).rowSumNorm :=
  ButcherTableau.half_le_rowSumNorm_gaussCollocation M

end ReflectionSymmetry

section CollocationSteps

/-- Physical quadrature abscissa `xL + c_m * dx` inside cell `[xL, xL + dx]`. -/
public abbrev cellQuadNode {s : ℕ} (T : ButcherTableau s) (xL dx : ℝ) (m : Fin s) : ℝ :=
  NumericalAnalysis.cellQuadNode T xL dx m
lemma cellQuadNode_def {s : ℕ} (T : ButcherTableau s) (xL dx : ℝ) (m : Fin s) :
    cellQuadNode T xL dx m = xL + T.nodes m * dx := NumericalAnalysis.cellQuadNode_def T xL dx m
@[simp, grind =] lemma cellQuadNode_apply {s : ℕ} (T : ButcherTableau s) (xL dx : ℝ)
    (m : Fin s) : cellQuadNode T xL dx m = xL + T.nodes m * dx :=
  NumericalAnalysis.cellQuadNode_apply T xL dx m
theorem cellQuadNode_rev {s : ℕ} {T : ButcherTableau s}
    (hrev : ∀ m : Fin s, T.nodes (Fin.rev m) = 1 - T.nodes m) (xL dx : ℝ) (m : Fin s) :
    cellQuadNode T xL dx (Fin.rev m) = 2 * xL + dx - cellQuadNode T xL dx m :=
  NumericalAnalysis.cellQuadNode_rev hrev xL dx m

/-- Forward collocation step from `aLeft` across `[xL, xL + dx]` giving `(aStage, aRight)`. -/
public abbrev IsForwardCollocationStep {s : ℕ} (T : ButcherTableau s) (G : ℝ → ℝ → ℝ)
    (xL dx aLeft : ℝ) (aStage : Fin s → ℝ) (aRight : ℝ) : Prop :=
  NumericalAnalysis.IsForwardCollocationStep T G xL dx aLeft aStage aRight
lemma isForwardCollocationStep_def {s : ℕ} (T : ButcherTableau s) (G : ℝ → ℝ → ℝ)
    (xL dx aLeft : ℝ) (aStage : Fin s → ℝ) (aRight : ℝ) :
    IsForwardCollocationStep T G xL dx aLeft aStage aRight =
      ((∀ m : Fin s, aStage m = aLeft + dx * ∑ j : Fin s,
          T.matrix m j * G (cellQuadNode T xL dx j) (aStage j)) ∧
        aRight = aLeft + dx * ∑ m : Fin s, T.weights m * G (cellQuadNode T xL dx m) (aStage m)) :=
  NumericalAnalysis.isForwardCollocationStep_def T G xL dx aLeft aStage aRight
@[grind =] lemma isForwardCollocationStep_iff {s : ℕ} {T : ButcherTableau s}
    {G : ℝ → ℝ → ℝ} {xL dx aLeft : ℝ} {aStage : Fin s → ℝ} {aRight : ℝ} :
    IsForwardCollocationStep T G xL dx aLeft aStage aRight ↔
      (∀ m : Fin s, aStage m = aLeft + dx * ∑ j : Fin s,
          T.matrix m j * G (cellQuadNode T xL dx j) (aStage j)) ∧
        aRight = aLeft + dx * ∑ m : Fin s, T.weights m * G (cellQuadNode T xL dx m) (aStage m) :=
  NumericalAnalysis.isForwardCollocationStep_iff

/-- Backward collocation step from `aRight` across `[xL, xL + dx]` giving `(aLeft, aStage)`. -/
public abbrev IsBackwardCollocationStep {s : ℕ} (T : ButcherTableau s) (G : ℝ → ℝ → ℝ)
    (xL dx aLeft : ℝ) (aStage : Fin s → ℝ) (aRight : ℝ) : Prop :=
  NumericalAnalysis.IsBackwardCollocationStep T G xL dx aLeft aStage aRight
lemma isBackwardCollocationStep_def {s : ℕ} (T : ButcherTableau s) (G : ℝ → ℝ → ℝ)
    (xL dx aLeft : ℝ) (aStage : Fin s → ℝ) (aRight : ℝ) :
    IsBackwardCollocationStep T G xL dx aLeft aStage aRight =
      ((∀ m : Fin s, aStage m = aRight - dx * ∑ j : Fin s,
          T.matrix (Fin.rev m) (Fin.rev j) * G (cellQuadNode T xL dx j) (aStage j)) ∧
        aLeft = aRight - dx * ∑ m : Fin s, T.weights m * G (cellQuadNode T xL dx m) (aStage m)) :=
  NumericalAnalysis.isBackwardCollocationStep_def T G xL dx aLeft aStage aRight
@[grind =] lemma isBackwardCollocationStep_iff {s : ℕ} {T : ButcherTableau s}
    {G : ℝ → ℝ → ℝ} {xL dx aLeft : ℝ} {aStage : Fin s → ℝ} {aRight : ℝ} :
    IsBackwardCollocationStep T G xL dx aLeft aStage aRight ↔
      (∀ m : Fin s, aStage m = aRight - dx * ∑ j : Fin s,
          T.matrix (Fin.rev m) (Fin.rev j) * G (cellQuadNode T xL dx j) (aStage j)) ∧
        aLeft = aRight - dx * ∑ m : Fin s, T.weights m * G (cellQuadNode T xL dx m) (aStage m) :=
  NumericalAnalysis.isBackwardCollocationStep_iff

/-- Cell-average collocation step on `[xL, xL + dx]` matching quadrature average `aAvg`. -/
def IsAverageCollocationStep {s : ℕ} (T : ButcherTableau s) (G : ℝ → ℝ → ℝ)
    (xL dx aAvg aLeft : ℝ) (aStage : Fin s → ℝ) (aRight : ℝ) : Prop :=
  IsForwardCollocationStep T G xL dx aLeft aStage aRight ∧
    (∑ m : Fin s, T.weights m * aStage m) = aAvg
lemma isAverageCollocationStep_def {s : ℕ} (T : ButcherTableau s) (G : ℝ → ℝ → ℝ)
    (xL dx aAvg aLeft : ℝ) (aStage : Fin s → ℝ) (aRight : ℝ) :
    IsAverageCollocationStep T G xL dx aAvg aLeft aStage aRight =
      (IsForwardCollocationStep T G xL dx aLeft aStage aRight ∧
        (∑ m : Fin s, T.weights m * aStage m) = aAvg) := rfl
@[simp, grind =] lemma isAverageCollocationStep_iff {s : ℕ} {T : ButcherTableau s}
    {G : ℝ → ℝ → ℝ} {xL dx aAvg aLeft : ℝ} {aStage : Fin s → ℝ} {aRight : ℝ} :
    IsAverageCollocationStep T G xL dx aAvg aLeft aStage aRight ↔
      IsForwardCollocationStep T G xL dx aLeft aStage aRight ∧
        (∑ m : Fin s, T.weights m * aStage m) = aAvg := Iff.rfl

theorem isForwardCollocationStep_iff_stageSolutionNonauto {s : ℕ} (T : ButcherTableau s)
    (G : ℝ → ℝ → ℝ) (xL dx aLeft : ℝ) (aStage : Fin s → ℝ) (aRight : ℝ) :
    IsForwardCollocationStep T G xL dx aLeft aStage aRight ↔
      T.IsStageSolutionNonauto G xL dx aLeft aStage ∧
        aRight = T.stageOutNonauto G xL dx aLeft aStage :=
  NumericalAnalysis.isForwardCollocationStep_iff_stageSolutionNonauto T G xL dx aLeft aStage aRight

/-- **Forward–Backward Reversibility Theorem**: whenever `a_{mj} + a_{rev m, rev j} = b_j`,
`IsForwardCollocationStep` is equivalent to `IsBackwardCollocationStep`. -/
theorem isForwardCollocationStep_iff_isBackwardCollocationStep {s : ℕ} {T : ButcherTableau s}
    (hrev : ∀ m j : Fin s, T.matrix m j + T.matrix (Fin.rev m) (Fin.rev j) = T.weights j)
    (G : ℝ → ℝ → ℝ) (xL dx aLeft : ℝ) (aStage : Fin s → ℝ) (aRight : ℝ) :
    IsForwardCollocationStep T G xL dx aLeft aStage aRight ↔
      IsBackwardCollocationStep T G xL dx aLeft aStage aRight :=
  NumericalAnalysis.isForwardCollocationStep_iff_isBackwardCollocationStep
    hrev G xL dx aLeft aStage aRight
theorem IsReflectionSymmetricTableau.isForwardCollocationStep_iff_isBackwardCollocationStep
    {s : ℕ} {T : ButcherTableau s} (hT : IsReflectionSymmetricTableau T)
    (G : ℝ → ℝ → ℝ) (xL dx aLeft : ℝ) (aStage : Fin s → ℝ) (aRight : ℝ) :
    IsForwardCollocationStep T G xL dx aLeft aStage aRight ↔
      IsBackwardCollocationStep T G xL dx aLeft aStage aRight :=
  NumericalAnalysis.isForwardCollocationStep_iff_isBackwardCollocationStep_of_isReflectionSymmetric
    hT G xL dx aLeft aStage aRight
theorem isForwardCollocationStep_iff_isBackwardCollocationStep_gaussCollocation (M : ℕ)
    (G : ℝ → ℝ → ℝ) (xL dx aLeft : ℝ) (aStage : Fin (M + 1) → ℝ) (aRight : ℝ) :
    IsForwardCollocationStep (ButcherTableau.gaussCollocation M) G xL dx aLeft aStage aRight ↔
      IsBackwardCollocationStep (ButcherTableau.gaussCollocation M) G xL dx aLeft aStage aRight :=
  (isReflectionSymmetricTableau_gaussCollocation
    M).isForwardCollocationStep_iff_isBackwardCollocationStep G xL dx aLeft aStage aRight
theorem isForwardCollocationStep_iff_isBackwardCollocationStep_implicitMidpoint
    (G : ℝ → ℝ → ℝ) (xL dx aLeft : ℝ) (aStage : Fin 1 → ℝ) (aRight : ℝ) :
    IsForwardCollocationStep implicitMidpointTableau G xL dx aLeft aStage aRight ↔
      IsBackwardCollocationStep implicitMidpointTableau G xL dx aLeft aStage aRight :=
  isReflectionSymmetricTableau_implicitMidpointTableau
    |>.isForwardCollocationStep_iff_isBackwardCollocationStep G xL dx aLeft aStage aRight
theorem isForwardCollocationStep_iff_isBackwardCollocationStep_gaussLegendreTwo
    (G : ℝ → ℝ → ℝ) (xL dx aLeft : ℝ) (aStage : Fin 2 → ℝ) (aRight : ℝ) :
    IsForwardCollocationStep gaussLegendreTwoTableau G xL dx aLeft aStage aRight ↔
      IsBackwardCollocationStep gaussLegendreTwoTableau G xL dx aLeft aStage aRight :=
  isReflectionSymmetricTableau_gaussLegendreTwoTableau
    |>.isForwardCollocationStep_iff_isBackwardCollocationStep G xL dx aLeft aStage aRight
theorem isAverageCollocationStep_of_isForwardCollocationStep {s : ℕ} {T : ButcherTableau s}
    {G : ℝ → ℝ → ℝ} {xL dx aLeft : ℝ} {aStage : Fin s → ℝ} {aRight : ℝ}
    (hfwd : IsForwardCollocationStep T G xL dx aLeft aStage aRight) :
    IsAverageCollocationStep T G xL dx (∑ m : Fin s, T.weights m * aStage m)
      aLeft aStage aRight := ⟨hfwd, rfl⟩
theorem isAverageCollocationStep_of_isBackwardCollocationStep {s : ℕ} {T : ButcherTableau s}
    (hrev : ∀ m j : Fin s, T.matrix m j + T.matrix (Fin.rev m) (Fin.rev j) = T.weights j)
    {G : ℝ → ℝ → ℝ} {xL dx aLeft : ℝ} {aStage : Fin s → ℝ} {aRight : ℝ}
    (hbwd : IsBackwardCollocationStep T G xL dx aLeft aStage aRight) :
    IsAverageCollocationStep T G xL dx (∑ m : Fin s, T.weights m * aStage m)
      aLeft aStage aRight :=
  ⟨(isForwardCollocationStep_iff_isBackwardCollocationStep hrev G xL dx aLeft aStage aRight).mpr
    hbwd, rfl⟩

/-- Literal printed forward collocation step evaluating `G` at `cellQuadNode T xL dx m`. -/
def IsLiteralForwardCollocationStep {s : ℕ} (T : ButcherTableau s) (G : ℝ → ℝ → ℝ)
    (xL dx aLeft : ℝ) (aStage : Fin s → ℝ) (aRight : ℝ) : Prop :=
  (∀ m : Fin s,
    aStage m = aLeft + dx * ∑ j : Fin s, T.matrix m j * G (cellQuadNode T xL dx m) (aStage j)) ∧
    aRight = aLeft + dx * ∑ m : Fin s, T.weights m * G (cellQuadNode T xL dx m) (aStage m)
lemma isLiteralForwardCollocationStep_def {s : ℕ} (T : ButcherTableau s) (G : ℝ → ℝ → ℝ)
    (xL dx aLeft : ℝ) (aStage : Fin s → ℝ) (aRight : ℝ) :
    IsLiteralForwardCollocationStep T G xL dx aLeft aStage aRight =
      ((∀ m : Fin s, aStage m = aLeft + dx * ∑ j : Fin s,
          T.matrix m j * G (cellQuadNode T xL dx m) (aStage j)) ∧
        aRight = aLeft + dx * ∑ m : Fin s, T.weights m * G (cellQuadNode T xL dx m) (aStage m)) :=
  rfl
@[simp, grind =] lemma isLiteralForwardCollocationStep_iff {s : ℕ} {T : ButcherTableau s}
    {G : ℝ → ℝ → ℝ} {xL dx aLeft : ℝ} {aStage : Fin s → ℝ} {aRight : ℝ} :
    IsLiteralForwardCollocationStep T G xL dx aLeft aStage aRight ↔
      (∀ m : Fin s, aStage m = aLeft + dx * ∑ j : Fin s,
          T.matrix m j * G (cellQuadNode T xL dx m) (aStage j)) ∧
        aRight = aLeft + dx * ∑ m : Fin s, T.weights m * G (cellQuadNode T xL dx m) (aStage m) :=
  Iff.rfl

/-- Literal printed backward collocation step evaluating `G` at `cellQuadNode T xL dx m`. -/
def IsLiteralBackwardCollocationStep {s : ℕ} (T : ButcherTableau s) (G : ℝ → ℝ → ℝ)
    (xL dx aLeft : ℝ) (aStage : Fin s → ℝ) (aRight : ℝ) : Prop :=
  (∀ m : Fin s, aStage m = aRight - dx * ∑ j : Fin s,
      T.matrix (Fin.rev m) (Fin.rev j) * G (cellQuadNode T xL dx m) (aStage j)) ∧
    aLeft = aRight - dx * ∑ m : Fin s, T.weights m * G (cellQuadNode T xL dx m) (aStage m)
lemma isLiteralBackwardCollocationStep_def {s : ℕ} (T : ButcherTableau s) (G : ℝ → ℝ → ℝ)
    (xL dx aLeft : ℝ) (aStage : Fin s → ℝ) (aRight : ℝ) :
    IsLiteralBackwardCollocationStep T G xL dx aLeft aStage aRight =
      ((∀ m : Fin s, aStage m = aRight - dx * ∑ j : Fin s,
          T.matrix (Fin.rev m) (Fin.rev j) * G (cellQuadNode T xL dx m) (aStage j)) ∧
        aLeft = aRight - dx * ∑ m : Fin s, T.weights m * G (cellQuadNode T xL dx m) (aStage m)) :=
  rfl
@[simp, grind =] lemma isLiteralBackwardCollocationStep_iff {s : ℕ} {T : ButcherTableau s}
    {G : ℝ → ℝ → ℝ} {xL dx aLeft : ℝ} {aStage : Fin s → ℝ} {aRight : ℝ} :
    IsLiteralBackwardCollocationStep T G xL dx aLeft aStage aRight ↔
      (∀ m : Fin s, aStage m = aRight - dx * ∑ j : Fin s,
          T.matrix (Fin.rev m) (Fin.rev j) * G (cellQuadNode T xL dx m) (aStage j)) ∧
        aLeft = aRight - dx * ∑ m : Fin s, T.weights m * G (cellQuadNode T xL dx m) (aStage m) :=
  Iff.rfl

/-- **Non-reversibility of the literal `x_i^m` printed stage equations**. -/
theorem literal_collocation_not_reversible_gaussLegendreTwo {xL dx aLeft : ℝ} (hdx : 0 < dx) :
    ∃ aStageFwd aRight aStageBack aLeftBack,
      (IsLiteralForwardCollocationStep gaussLegendreTwoTableau (fun x _ ↦ x) xL dx aLeft
          aStageFwd aRight ∧
        ∀ aStage' aRight', IsLiteralForwardCollocationStep gaussLegendreTwoTableau (fun x _ ↦ x)
          xL dx aLeft aStage' aRight' → aStage' = aStageFwd ∧ aRight' = aRight) ∧
      (IsLiteralBackwardCollocationStep gaussLegendreTwoTableau (fun x _ ↦ x) xL dx aLeftBack
          aStageBack aRight ∧
        ∀ aStage' aLeft', IsLiteralBackwardCollocationStep gaussLegendreTwoTableau (fun x _ ↦ x)
          xL dx aLeft' aStage' aRight → aStage' = aStageBack ∧ aLeft' = aLeftBack) ∧
      aStageBack 0 - aStageFwd 0 = dx ^ 2 / (2 * Real.sqrt 3) ∧
      aStageBack 0 - aStageFwd 0 ≠ 0 ∧
      ¬ IsLiteralBackwardCollocationStep gaussLegendreTwoTableau (fun x _ ↦ x) xL dx aLeft
          aStageFwd aRight := by
  let T := gaussLegendreTwoTableau; let G : ℝ → ℝ → ℝ := fun x _ ↦ x
  let aStageFwd : Fin 2 → ℝ :=
    fun m ↦ aLeft + dx * ∑ j : Fin 2, T.matrix m j * cellQuadNode T xL dx m
  let aRight : ℝ := aLeft + dx * ∑ m : Fin 2, T.weights m * cellQuadNode T xL dx m
  let aStageBack : Fin 2 → ℝ := fun m ↦
    aRight - dx * ∑ j : Fin 2, T.matrix (Fin.rev m) (Fin.rev j) * cellQuadNode T xL dx m
  let aLeftBack : ℝ := aRight - dx * ∑ m : Fin 2, T.weights m * cellQuadNode T xL dx m
  have hfwd_uniq : ∀ aStage' aRight',
      IsLiteralForwardCollocationStep T G xL dx aLeft aStage' aRight' →
        aStage' = aStageFwd ∧ aRight' = aRight := fun _ _ ⟨hs, hr⟩ ↦
    ⟨funext hs, hr⟩
  have hbwd_uniq : ∀ aStage' aLeft',
      IsLiteralBackwardCollocationStep T G xL dx aLeft' aStage' aRight →
        aStage' = aStageBack ∧ aLeft' = aLeftBack := fun _ _ ⟨hs, hl⟩ ↦
    ⟨funext hs, hl⟩
  have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hgap : aStageBack 0 - aStageFwd 0 = dx ^ 2 / (2 * Real.sqrt 3) := by
    dsimp only [aStageBack, aStageFwd, aRight, T]
    simp only [Fin.sum_univ_two, Fin.isValue, show Fin.rev (0 : Fin 2) = 1 from rfl,
      show Fin.rev (1 : Fin 2) = 0 from rfl, cellQuadNode_apply,
      gaussLegendreTwoTableau_matrix_zero_zero, gaussLegendreTwoTableau_matrix_zero_one,
      gaussLegendreTwoTableau_matrix_one_zero, gaussLegendreTwoTableau_matrix_one_one,
      gaussLegendreTwoTableau_weights_apply, gaussLegendreTwoTableau_nodes_zero,
      gaussLegendreTwoTableau_nodes_one]
    field_simp [hpos.ne']; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
  have hgap_ne : aStageBack 0 - aStageFwd 0 ≠ 0 := by
    rw [hgap]; exact div_ne_zero (pow_ne_zero 2 hdx.ne') (by positivity)
  exact ⟨aStageFwd, aRight, aStageBack, aLeftBack, ⟨⟨fun _ ↦ rfl, rfl⟩, hfwd_uniq⟩,
    ⟨⟨fun _ ↦ rfl, rfl⟩, hbwd_uniq⟩, hgap, hgap_ne,
    fun hbad ↦ hgap_ne (by rw [(hbwd_uniq aStageFwd aLeft hbad).1, sub_self])⟩

end CollocationSteps

section ContractionTableaus

/-- Butcher tableau for backward collocation: `-a_{Fin.rev m, Fin.rev j}`, `-b_j`, `c_m`. -/
public abbrev backwardCollocationTableau {s : ℕ} (T : ButcherTableau s) : ButcherTableau s :=
  ButcherTableau.backwardCollocation T
lemma backwardCollocationTableau_def {s : ℕ} (T : ButcherTableau s) :
    backwardCollocationTableau T =
      ⟨Matrix.of fun m j ↦ -T.matrix (Fin.rev m) (Fin.rev j), fun j ↦ -T.weights j, T.nodes⟩ :=
  ButcherTableau.backwardCollocation_def T
@[simp, grind =] lemma backwardCollocationTableau_matrix_apply {s : ℕ} (T : ButcherTableau s)
    (m j : Fin s) :
    (backwardCollocationTableau T).matrix m j = -T.matrix (Fin.rev m) (Fin.rev j) :=
  ButcherTableau.backwardCollocation_matrix_apply T m j
@[simp, grind =] lemma backwardCollocationTableau_weights_apply {s : ℕ} (T : ButcherTableau s)
    (j : Fin s) : (backwardCollocationTableau T).weights j = -T.weights j :=
  ButcherTableau.backwardCollocation_weights_apply T j
@[simp, grind =] lemma backwardCollocationTableau_nodes_apply {s : ℕ} (T : ButcherTableau s)
    (m : Fin s) : (backwardCollocationTableau T).nodes m = T.nodes m :=
  ButcherTableau.backwardCollocation_nodes_apply T m
@[grind =] theorem rowSumNorm_backwardCollocationTableau {s : ℕ} (T : ButcherTableau s) :
    (backwardCollocationTableau T).rowSumNorm = T.rowSumNorm :=
  ButcherTableau.rowSumNorm_backwardCollocation T
theorem isBackwardCollocationStep_iff_stageSolutionNonauto {s : ℕ} (T : ButcherTableau s)
    (G : ℝ → ℝ → ℝ) (xL dx aLeft : ℝ) (aStage : Fin s → ℝ) (aRight : ℝ) :
    IsBackwardCollocationStep T G xL dx aLeft aStage aRight ↔
      (backwardCollocationTableau T).IsStageSolutionNonauto G xL dx aRight aStage ∧
        aLeft = (backwardCollocationTableau T).stageOutNonauto G xL dx aRight aStage :=
  NumericalAnalysis.isBackwardCollocationStep_iff_stageSolutionNonauto
    T G xL dx aLeft aStage aRight

/-- Average-shifted Butcher tableau with matrix `a_{mj} - ∑ k, b_k a_{kj}`. -/
def averageShiftedTableau {s : ℕ} (T : ButcherTableau s) : ButcherTableau s where
  matrix m j := T.matrix m j - ∑ k : Fin s, T.weights k * T.matrix k j
  weights := T.weights
  nodes := T.nodes
lemma averageShiftedTableau_def {s : ℕ} (T : ButcherTableau s) :
    averageShiftedTableau T =
      ⟨Matrix.of fun m j ↦ T.matrix m j - ∑ k : Fin s, T.weights k * T.matrix k j,
        T.weights, T.nodes⟩ := rfl
@[simp, grind =] lemma averageShiftedTableau_matrix_apply {s : ℕ} (T : ButcherTableau s)
    (m j : Fin s) : (averageShiftedTableau T).matrix m j =
      T.matrix m j - ∑ k : Fin s, T.weights k * T.matrix k j := rfl
@[simp, grind =] lemma averageShiftedTableau_weights_apply {s : ℕ} (T : ButcherTableau s)
    (j : Fin s) : (averageShiftedTableau T).weights j = T.weights j := rfl
@[simp, grind =] lemma averageShiftedTableau_nodes_apply {s : ℕ} (T : ButcherTableau s)
    (m : Fin s) : (averageShiftedTableau T).nodes m = T.nodes m := rfl

/-- Row-sum norm bound
`(averageShiftedTableau T).rowSumNorm ≤ (1 + T.weightNorm) * T.rowSumNorm`. -/
theorem rowSumNorm_averageShiftedTableau_le {s : ℕ} (T : ButcherTableau s) :
    (averageShiftedTableau T).rowSumNorm ≤ (1 + T.weightNorm) * T.rowSumNorm := by
  rw [ButcherTableau.rowSumNorm_def]
  have hnonneg : (0 : ℝ) ≤ (1 + T.weightNorm) * T.rowSumNorm :=
    mul_nonneg (add_nonneg zero_le_one T.weightNorm_nonneg) T.rowSumNorm_nonneg
  suffices hsup : (Finset.univ.sup fun m : Fin s ↦
      ∑ j : Fin s, ‖(averageShiftedTableau T).matrix m j‖₊) ≤
      ⟨(1 + T.weightNorm) * T.rowSumNorm, hnonneg⟩ from NNReal.coe_le_coe.mpr hsup
  refine Finset.sup_le fun m _ ↦ NNReal.coe_le_coe.mp ?_
  rw [NNReal.coe_sum]; simp only [coe_nnNorm, Real.norm_eq_abs, averageShiftedTableau_matrix_apply]
  calc ∑ j : Fin s, |T.matrix m j - ∑ k : Fin s, T.weights k * T.matrix k j|
      ≤ ∑ j : Fin s, (|T.matrix m j| + ∑ k : Fin s, |T.weights k| * |T.matrix k j|) :=
        Finset.sum_le_sum fun j _ ↦ (abs_sub _ _).trans (add_le_add le_rfl
          ((Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp_rw [abs_mul])))
    _ = (∑ j : Fin s, |T.matrix m j|) +
          ∑ k : Fin s, |T.weights k| * (∑ j : Fin s, |T.matrix k j|) := by
        rw [Finset.sum_add_distrib, Finset.sum_comm]
        exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm)
    _ ≤ T.rowSumNorm + ∑ k : Fin s, |T.weights k| * T.rowSumNorm :=
        add_le_add (T.sum_abs_matrix_le_rowSumNorm m) (Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_left (T.sum_abs_matrix_le_rowSumNorm k) (abs_nonneg _))
    _ = (1 + T.weightNorm) * T.rowSumNorm := by
        rw [← Finset.sum_mul, ButcherTableau.weightNorm_def]; ring

/-- Characterization of `IsAverageCollocationStep` for order-1 tableaus `T` via
`averageShiftedTableau T`. -/
theorem isAverageCollocationStep_iff_stageSolutionNonauto {s : ℕ} {T : ButcherTableau s}
    (hT1 : T.IsOrderOne) (G : ℝ → ℝ → ℝ) (xL dx aAvg aLeft : ℝ) (aStage : Fin s → ℝ)
    (aRight : ℝ) :
    IsAverageCollocationStep T G xL dx aAvg aLeft aStage aRight ↔
      (averageShiftedTableau T).IsStageSolutionNonauto G xL dx aAvg aStage ∧
        aLeft = aAvg - dx * ∑ j : Fin s,
          (∑ k : Fin s, T.weights k * T.matrix k j) * G (cellQuadNode T xL dx j) (aStage j) ∧
        aRight = aLeft + dx * ∑ m : Fin s,
          T.weights m * G (cellQuadNode T xL dx m) (aStage m) := by
  let S : Fin s → ℝ := fun j ↦ G (cellQuadNode T xL dx j) (aStage j)
  let α : Fin s → ℝ := fun j ↦ ∑ k : Fin s, T.weights k * T.matrix k j
  have hbw : (∑ k : Fin s, T.weights k) = 1 := (ButcherTableau.isOrderOne_iff).mp hT1
  have havg_sum : (∑ k : Fin s, T.weights k * (aLeft + dx * ∑ j : Fin s, T.matrix k j * S j)) =
      aLeft + dx * ∑ j : Fin s, α j * S j := by
    calc ∑ k : Fin s, T.weights k * (aLeft + dx * ∑ j : Fin s, T.matrix k j * S j)
        = (∑ k : Fin s, T.weights k * aLeft) +
            ∑ k : Fin s, ∑ j : Fin s, dx * ((T.weights k * T.matrix k j) * S j) := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      _ = aLeft + dx * ∑ j : Fin s, α j * S j := by
          rw [← Finset.sum_mul, hbw, one_mul, Finset.sum_comm]
          simp_rw [← Finset.mul_sum, α, Finset.sum_mul]
  have hsum_split : ∀ m : Fin s, dx * ∑ j : Fin s, (T.matrix m j - α j) * S j =
      (dx * ∑ j : Fin s, T.matrix m j * S j) - (dx * ∑ j : Fin s, α j * S j) := fun _ ↦ by
    simp_rw [sub_mul, Finset.sum_sub_distrib, mul_sub]
  have hstage_shift : ∀ m : Fin s,
      (averageShiftedTableau T).stageMapNonauto G xL dx aAvg aStage m =
        aAvg + dx * ∑ j : Fin s, (T.matrix m j - α j) * S j := fun m ↦ by
    rw [ButcherTableau.stageMapNonauto_apply]
    simp_rw [averageShiftedTableau_matrix_apply, averageShiftedTableau_nodes_apply, smul_eq_mul,
      mul_comm dx (T.nodes _), ← cellQuadNode_apply]; rfl
  rw [isAverageCollocationStep_iff, isForwardCollocationStep_iff,
    ButcherTableau.isStageSolutionNonauto_iff, funext_iff]
  constructor
  · rintro ⟨⟨hfwd, hright⟩, havg⟩
    have havg_eq : aAvg = aLeft + dx * ∑ j : Fin s, α j * S j := by
      rw [← havg, ← havg_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hfwd k]
    refine ⟨fun m ↦ ?_, by linarith, hright⟩
    rw [hstage_shift m, hsum_split m]; linarith [hfwd m]
  · rintro ⟨hsol, haLeft, hright⟩
    have hfwd : ∀ m : Fin s, aStage m = aLeft + dx * ∑ j : Fin s, T.matrix m j * S j := fun m ↦ by
      have hm := hsol m; rw [hstage_shift m, hsum_split m] at hm; linarith
    refine ⟨⟨hfwd, hright⟩, ?_⟩
    calc ∑ k : Fin s, T.weights k * aStage k
        = ∑ k : Fin s, T.weights k * (aLeft + dx * ∑ j : Fin s, T.matrix k j * S j) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [hfwd k]
      _ = aLeft + dx * ∑ j : Fin s, α j * S j := havg_sum
      _ = aAvg := by linarith

private lemma norm_stage_lip_of_abs {s : ℕ} (T : ButcherTableau s) {G : ℝ → ℝ → ℝ}
    {xL dx L : ℝ} (hG : ∀ j : Fin s, ∀ u v : ℝ,
      |G (cellQuadNode T xL dx j) u - G (cellQuadNode T xL dx j) v| ≤ L * |u - v|) :
    ∀ j : Fin s, ∀ u v : ℝ,
      ‖G (xL + dx * (averageShiftedTableau T).nodes j) u -
        G (xL + dx * (averageShiftedTableau T).nodes j) v‖ ≤ L * ‖u - v‖ := fun j u v ↦ by
  simpa only [averageShiftedTableau_nodes_apply, Real.norm_eq_abs, cellQuadNode_apply,
    mul_comm dx (T.nodes j)] using hG j u v

end ContractionTableaus

section ForwardSolvability
variable {s : ℕ} (T : ButcherTableau s) {G : ℝ → ℝ → ℝ} {xL dx L θ : ℝ}
  (hG : ∀ j : Fin s, ∀ u v : ℝ,
    |G (cellQuadNode T xL dx j) u - G (cellQuadNode T xL dx j) v| ≤ L * |u - v|)
  (hL : 0 ≤ L) (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hdx : |dx| * T.rowSumNorm * L ≤ θ)

/-- Unique forward collocation stage vector under `|dx| * T.rowSumNorm * L ≤ θ < 1`. -/
noncomputable def forwardCollocationStages (aLeft : ℝ) : Fin s → ℝ :=
  NumericalAnalysis.forwardCollocationStages T hG hL hθ hdx aLeft
lemma forwardCollocationStages_def (aLeft : ℝ) :
    forwardCollocationStages T hG hL hθ hdx aLeft =
      (T.contractingWith_stageMapNonauto (fun j u v ↦ by
          simpa only [Real.norm_eq_abs, cellQuadNode_apply, mul_comm dx (T.nodes j)] using hG j u v)
        hL hθ hdx aLeft).fixedPoint (T.stageMapNonauto G xL dx aLeft) := rfl
/-- Unique forward collocation right interface value induced by `forwardCollocationStages`. -/
noncomputable def forwardCollocationRight (aLeft : ℝ) : ℝ :=
  NumericalAnalysis.forwardCollocationRight T hG hL hθ hdx aLeft
lemma forwardCollocationRight_def (aLeft : ℝ) :
    forwardCollocationRight T hG hL hθ hdx aLeft =
      T.stageOutNonauto G xL dx aLeft (forwardCollocationStages T hG hL hθ hdx aLeft) := rfl
theorem isForwardCollocationStep_forwardCollocation (aLeft : ℝ) :
    IsForwardCollocationStep T G xL dx aLeft
      (forwardCollocationStages T hG hL hθ hdx aLeft)
      (forwardCollocationRight T hG hL hθ hdx aLeft) :=
  NumericalAnalysis.isForwardCollocationStep_forwardCollocation T hG hL hθ hdx aLeft
theorem eq_forwardCollocation_of_isForwardCollocationStep {aLeft : ℝ} {aStage : Fin s → ℝ}
    {aRight : ℝ} (hfwd : IsForwardCollocationStep T G xL dx aLeft aStage aRight) :
    aStage = forwardCollocationStages T hG hL hθ hdx aLeft ∧
      aRight = forwardCollocationRight T hG hL hθ hdx aLeft :=
  NumericalAnalysis.eq_forwardCollocation_of_isForwardCollocationStep T hG hL hθ hdx hfwd
include hG hL hθ hdx in
/-- **Existence and uniqueness (`∃!`) of forward collocation steps**. -/
theorem existsUnique_isForwardCollocationStep (aLeft : ℝ) :
    ∃! p : (Fin s → ℝ) × ℝ, IsForwardCollocationStep T G xL dx aLeft p.1 p.2 :=
  NumericalAnalysis.existsUnique_isForwardCollocationStep T hG hL hθ hdx aLeft

end ForwardSolvability

section BackwardSolvability
variable {s : ℕ} (T : ButcherTableau s) {G : ℝ → ℝ → ℝ} {xL dx L θ : ℝ}
  (hG : ∀ j : Fin s, ∀ u v : ℝ,
    |G (cellQuadNode T xL dx j) u - G (cellQuadNode T xL dx j) v| ≤ L * |u - v|)
  (hL : 0 ≤ L) (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hdx : |dx| * T.rowSumNorm * L ≤ θ)

/-- Unique backward collocation stage vector under `|dx| * T.rowSumNorm * L ≤ θ < 1`. -/
noncomputable def backwardCollocationStages (aRight : ℝ) : Fin s → ℝ :=
  NumericalAnalysis.backwardCollocationStages T hG hL hθ hdx aRight
lemma backwardCollocationStages_def (aRight : ℝ) :
    backwardCollocationStages T hG hL hθ hdx aRight =
      ((backwardCollocationTableau T).contractingWith_stageMapNonauto
        (fun j u v ↦ by
          simpa only [backwardCollocationTableau_nodes_apply, Real.norm_eq_abs, cellQuadNode_apply,
            mul_comm dx (T.nodes j)] using hG j u v)
        hL hθ (by rwa [rowSumNorm_backwardCollocationTableau]) aRight).fixedPoint
        ((backwardCollocationTableau T).stageMapNonauto G xL dx aRight) := rfl
/-- Unique backward collocation left interface value induced by `backwardCollocationStages`. -/
noncomputable def backwardCollocationLeft (aRight : ℝ) : ℝ :=
  NumericalAnalysis.backwardCollocationLeft T hG hL hθ hdx aRight
lemma backwardCollocationLeft_def (aRight : ℝ) :
    backwardCollocationLeft T hG hL hθ hdx aRight =
      (backwardCollocationTableau T).stageOutNonauto G xL dx aRight
        (backwardCollocationStages T hG hL hθ hdx aRight) := rfl
theorem isBackwardCollocationStep_backwardCollocation (aRight : ℝ) :
    IsBackwardCollocationStep T G xL dx
      (backwardCollocationLeft T hG hL hθ hdx aRight)
      (backwardCollocationStages T hG hL hθ hdx aRight) aRight :=
  NumericalAnalysis.isBackwardCollocationStep_backwardCollocation T hG hL hθ hdx aRight
theorem eq_backwardCollocation_of_isBackwardCollocationStep {aLeft : ℝ} {aStage : Fin s → ℝ}
    {aRight : ℝ} (hbwd : IsBackwardCollocationStep T G xL dx aLeft aStage aRight) :
    aLeft = backwardCollocationLeft T hG hL hθ hdx aRight ∧
      aStage = backwardCollocationStages T hG hL hθ hdx aRight :=
  NumericalAnalysis.eq_backwardCollocation_of_isBackwardCollocationStep T hG hL hθ hdx hbwd
include hG hL hθ hdx in
/-- **Existence and uniqueness (`∃!`) of backward collocation steps**. -/
theorem existsUnique_isBackwardCollocationStep (aRight : ℝ) :
    ∃! p : ℝ × (Fin s → ℝ), IsBackwardCollocationStep T G xL dx p.1 p.2 aRight :=
  NumericalAnalysis.existsUnique_isBackwardCollocationStep T hG hL hθ hdx aRight

end BackwardSolvability

section AverageSolvability
variable {s : ℕ} (T : ButcherTableau s) {G : ℝ → ℝ → ℝ} {xL dx L θ : ℝ}
  (hG : ∀ j : Fin s, ∀ u v : ℝ,
    |G (cellQuadNode T xL dx j) u - G (cellQuadNode T xL dx j) v| ≤ L * |u - v|)
  (hL : 0 ≤ L) (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
  (hdx : |dx| * (averageShiftedTableau T).rowSumNorm * L ≤ θ)

include hG hL hθ hdx in
/-- Unique cell-average collocation stage vector under
`|dx| * (averageShiftedTableau T).rowSumNorm * L ≤ θ < 1`. -/
noncomputable def averageCollocationStages (aAvg : ℝ) : Fin s → ℝ :=
  ((averageShiftedTableau T).contractingWith_stageMapNonauto
    (fun j u v ↦ by
      simpa only [averageShiftedTableau_nodes_apply, Real.norm_eq_abs, cellQuadNode_apply,
        mul_comm dx (T.nodes j)] using hG j u v)
    hL hθ hdx aAvg).fixedPoint ((averageShiftedTableau T).stageMapNonauto G xL dx aAvg)
lemma averageCollocationStages_def (aAvg : ℝ) :
    averageCollocationStages T hG hL hθ hdx aAvg =
      ((averageShiftedTableau T).contractingWith_stageMapNonauto
        (fun j u v ↦ by
          simpa only [averageShiftedTableau_nodes_apply, Real.norm_eq_abs, cellQuadNode_apply,
            mul_comm dx (T.nodes j)] using hG j u v)
        hL hθ hdx aAvg).fixedPoint ((averageShiftedTableau T).stageMapNonauto G xL dx aAvg) := rfl
/-- Unique cell-average collocation left interface value induced by `averageCollocationStages`. -/
noncomputable def averageCollocationLeft (aAvg : ℝ) : ℝ :=
  aAvg - dx * ∑ j : Fin s, (∑ k : Fin s, T.weights k * T.matrix k j) *
    G (cellQuadNode T xL dx j) (averageCollocationStages T hG hL hθ hdx aAvg j)
lemma averageCollocationLeft_def (aAvg : ℝ) :
    averageCollocationLeft T hG hL hθ hdx aAvg =
      aAvg - dx * ∑ j : Fin s, (∑ k : Fin s, T.weights k * T.matrix k j) *
        G (cellQuadNode T xL dx j) (averageCollocationStages T hG hL hθ hdx aAvg j) := rfl
/-- Unique cell-average collocation right interface value induced by `averageCollocationStages`. -/
noncomputable def averageCollocationRight (aAvg : ℝ) : ℝ :=
  averageCollocationLeft T hG hL hθ hdx aAvg +
    dx * ∑ m : Fin s, T.weights m *
      G (cellQuadNode T xL dx m) (averageCollocationStages T hG hL hθ hdx aAvg m)
lemma averageCollocationRight_def (aAvg : ℝ) :
    averageCollocationRight T hG hL hθ hdx aAvg =
      averageCollocationLeft T hG hL hθ hdx aAvg +
        dx * ∑ m : Fin s, T.weights m *
          G (cellQuadNode T xL dx m) (averageCollocationStages T hG hL hθ hdx aAvg m) := rfl

theorem isAverageCollocationStep_averageCollocation (hT1 : T.IsOrderOne) (aAvg : ℝ) :
    IsAverageCollocationStep T G xL dx aAvg (averageCollocationLeft T hG hL hθ hdx aAvg)
      (averageCollocationStages T hG hL hθ hdx aAvg)
      (averageCollocationRight T hG hL hθ hdx aAvg) :=
  (isAverageCollocationStep_iff_stageSolutionNonauto hT1 G xL dx aAvg _ _ _).mpr
    ⟨((averageShiftedTableau T).contractingWith_stageMapNonauto
      (norm_stage_lip_of_abs T hG) hL hθ hdx aAvg).fixedPoint_isFixedPt, rfl, rfl⟩

theorem eq_averageCollocation_of_isAverageCollocationStep (hT1 : T.IsOrderOne)
    {aAvg aLeft : ℝ} {aStage : Fin s → ℝ} {aRight : ℝ}
    (havg : IsAverageCollocationStep T G xL dx aAvg aLeft aStage aRight) :
    aLeft = averageCollocationLeft T hG hL hθ hdx aAvg ∧
      aStage = averageCollocationStages T hG hL hθ hdx aAvg ∧
      aRight = averageCollocationRight T hG hL hθ hdx aAvg := by
  rw [isAverageCollocationStep_iff_stageSolutionNonauto hT1] at havg
  have hst : aStage = averageCollocationStages T hG hL hθ hdx aAvg :=
    ((averageShiftedTableau T).contractingWith_stageMapNonauto
      (norm_stage_lip_of_abs T hG) hL hθ hdx aAvg).fixedPoint_unique havg.1
  have hleft : aLeft = averageCollocationLeft T hG hL hθ hdx aAvg := by
    rw [averageCollocationLeft_def, ← hst]; exact havg.2.1
  exact ⟨hleft, hst, by rw [averageCollocationRight_def, ← hleft, ← hst]; exact havg.2.2⟩

include hG hL hθ hdx in
/-- **Existence and uniqueness (`∃!`) of cell-average collocation steps**. -/
theorem existsUnique_isAverageCollocationStep (hT1 : T.IsOrderOne) (aAvg : ℝ) :
    ∃! p : ℝ × (Fin s → ℝ) × ℝ, IsAverageCollocationStep T G xL dx aAvg p.1 p.2.1 p.2.2 :=
  ⟨⟨averageCollocationLeft T hG hL hθ hdx aAvg, averageCollocationStages T hG hL hθ hdx aAvg,
      averageCollocationRight T hG hL hθ hdx aAvg⟩,
    isAverageCollocationStep_averageCollocation T hG hL hθ hdx hT1 aAvg, fun ⟨_, _, _⟩ hp ↦
    let ⟨h1, h2, h3⟩ := eq_averageCollocation_of_isAverageCollocationStep T hG hL hθ hdx hT1 hp
    Prod.ext h1 (Prod.ext h2 h3)⟩

end AverageSolvability

section GeneralAccuracy

variable {M : ℕ} {G : ℝ → ℝ → ℝ} {y : ℝ → ℝ} {xL dx B_stage L θ : ℝ}
  (hdx : 0 < dx) (hy : ContDiffOn ℝ (M + 2) y (Set.Icc xL (xL + dx)))
  (hode : ∀ x ∈ Set.Icc xL (xL + dx), HasDerivAt y (G x (y x)) x)
  (hB : ∀ s ∈ Set.Icc xL (xL + dx),
    |iteratedDerivWithin (M + 2) y (Set.Icc xL (xL + dx)) s| ≤ B_stage)
  (hG : ∀ j : Fin (M + 1), ∀ u v : ℝ,
    |G (cellQuadNode (ButcherTableau.gaussCollocation M) xL dx j) u -
      G (cellQuadNode (ButcherTableau.gaussCollocation M) xL dx j) v| ≤ L * |u - v|)
  (hL : 0 ≤ L) (hθ : θ < 1)

include hdx hy hode hB hG hL hθ in
/-- **Forward collocation stage accuracy bound** (`O(dx ^ (M + 2))`). -/
theorem norm_forwardCollocation_stage_sub_exact_le
    (hstep : dx * (ButcherTableau.gaussCollocation M).rowSumNorm * L ≤ θ)
    {aStage : Fin (M + 1) → ℝ} {aRight : ℝ}
    (hfwd : IsForwardCollocationStep (ButcherTableau.gaussCollocation M) G xL dx
      (y xL) aStage aRight) (m : Fin (M + 1)) :
    |aStage m - y (cellQuadNode (ButcherTableau.gaussCollocation M) xL dx m)| ≤
      (1 - θ)⁻¹ * (B_stage / ((M + 1).factorial : ℝ) * dx ^ (M + 2)) :=
  NumericalAnalysis.norm_forwardCollocation_stage_sub_exact_le
    hdx hy hode hB hG hL hθ hstep hfwd m

include hdx hy hode hB hG hL hθ in
/-- **Forward collocation right-endpoint superconvergence bound** (`O(dx ^ (M + 3))`). -/
theorem norm_forwardCollocation_right_sub_exact_le {B_quad : ℝ} (hdx1 : dx ≤ 1)
    (hy_quad : ContDiffOn ℝ (2 * M + 3) y (Set.Icc xL (xL + dx)))
    (hB_quad : ∀ s ∈ Set.Icc xL (xL + dx),
      |iteratedDerivWithin (2 * M + 3) y (Set.Icc xL (xL + dx)) s| ≤ B_quad)
    (hstep : dx * (ButcherTableau.gaussCollocation M).rowSumNorm * L ≤ θ)
    {aStage : Fin (M + 1) → ℝ} {aRight : ℝ}
    (hfwd : IsForwardCollocationStep (ButcherTableau.gaussCollocation M) G xL dx
      (y xL) aStage aRight) :
    |aRight - y (xL + dx)| ≤
      (2 * B_quad / ((2 * M + 2).factorial : ℝ) +
        L * (1 - θ)⁻¹ * (B_stage / ((M + 1).factorial : ℝ))) * dx ^ (M + 3) :=
  NumericalAnalysis.norm_forwardCollocation_right_sub_exact_le
    hdx hy hode hB hG hL hθ hdx1 hy_quad hB_quad hstep hfwd

include hdx hy hode hB hG hL hθ in
/-- **Backward collocation stage accuracy bound** (`O(dx ^ (M + 2))`). -/
theorem norm_backwardCollocation_stage_sub_exact_le
    (hstep : dx * (ButcherTableau.gaussCollocation M).rowSumNorm * L ≤ θ)
    {aLeft : ℝ} {aStage : Fin (M + 1) → ℝ}
    (hbwd : IsBackwardCollocationStep (ButcherTableau.gaussCollocation M) G xL dx
      aLeft aStage (y (xL + dx))) (m : Fin (M + 1)) :
    |aStage m - y (cellQuadNode (ButcherTableau.gaussCollocation M) xL dx m)| ≤
      (1 - θ)⁻¹ * (B_stage / ((M + 1).factorial : ℝ) * dx ^ (M + 2)) :=
  NumericalAnalysis.norm_backwardCollocation_stage_sub_exact_le
    hdx hy hode hB hG hL hθ hstep hbwd m

include hdx hy hode hB hG hL hθ in
/-- **Backward collocation left-endpoint superconvergence bound** (`O(dx ^ (M + 3))`). -/
theorem norm_backwardCollocation_left_sub_exact_le {B_quad : ℝ} (hdx1 : dx ≤ 1)
    (hy_quad : ContDiffOn ℝ (2 * M + 3) y (Set.Icc xL (xL + dx)))
    (hB_quad : ∀ s ∈ Set.Icc xL (xL + dx),
      |iteratedDerivWithin (2 * M + 3) y (Set.Icc xL (xL + dx)) s| ≤ B_quad)
    (hstep : dx * (ButcherTableau.gaussCollocation M).rowSumNorm * L ≤ θ)
    {aLeft : ℝ} {aStage : Fin (M + 1) → ℝ}
    (hbwd : IsBackwardCollocationStep (ButcherTableau.gaussCollocation M) G xL dx
      aLeft aStage (y (xL + dx))) :
    |aLeft - y xL| ≤
      (2 * B_quad / ((2 * M + 2).factorial : ℝ) +
        L * (1 - θ)⁻¹ * (B_stage / ((M + 1).factorial : ℝ))) * dx ^ (M + 3) :=
  NumericalAnalysis.norm_backwardCollocation_left_sub_exact_le
    hdx hy hode hB hG hL hθ hdx1 hy_quad hB_quad hstep hbwd

include hdx hy hode hB in
private lemma gaussCollocation_exact_defect_bound (m : Fin (M + 1)) :
    |(ButcherTableau.gaussCollocation M).stageMapNonauto G xL dx (y xL)
        (fun j ↦ y (cellQuadNode (ButcherTableau.gaussCollocation M) xL dx j)) m -
        y (cellQuadNode (ButcherTableau.gaussCollocation M) xL dx m)| ≤
      B_stage / ((M + 1).factorial : ℝ) * dx ^ (M + 2) := by
  have hd := ButcherTableau.norm_collocation_stage_defect_le
    (Quadrature.injective_gaussLegendreUnitNodes M) (Quadrature.gaussLegendreUnitNodes_mem_Icc M)
    hdx hy hode (fun s hs ↦ by simpa [Real.norm_eq_abs] using hB s hs) m
  simpa only [Real.norm_eq_abs, ← ButcherTableau.gaussCollocation_def, cellQuadNode_apply,
    ButcherTableau.gaussCollocation_nodes_apply,
    mul_comm (Quadrature.gaussLegendreUnitNodes M _) dx] using hd

private lemma gaussCollocation_exact_avg_eq (M : ℕ) (G : ℝ → ℝ → ℝ) (y : ℝ → ℝ) (xL dx : ℝ) :
    let T := ButcherTableau.gaussCollocation M
    let Yex : Fin (M + 1) → ℝ := fun j ↦ y (cellQuadNode T xL dx j)
    let defect : Fin (M + 1) → ℝ := fun k ↦ T.stageMapNonauto G xL dx (y xL) Yex k - Yex k
    (∀ k, Yex k = y xL + dx * ∑ j, T.matrix k j * G (cellQuadNode T xL dx j) (Yex j) -
        defect k) ∧
      (∑ k, T.weights k * Yex k = y xL + dx * ∑ j, (∑ k, T.weights k * T.matrix k j) *
        G (cellQuadNode T xL dx j) (Yex j) - ∑ k, T.weights k * defect k) := by
  intro T Yex defect
  have hY : ∀ k, Yex k =
      y xL + dx * ∑ j, T.matrix k j * G (cellQuadNode T xL dx j) (Yex j) - defect k := fun k ↦ by
    dsimp only [defect]; rw [ButcherTableau.stageMapNonauto_apply]
    simp_rw [smul_eq_mul, cellQuadNode_apply, mul_comm dx (T.nodes _)]; ring
  refine ⟨hY, ?_⟩
  have hT1 : (∑ k : Fin (M + 1), T.weights k) = 1 :=
    (ButcherTableau.isOrderOne_iff).mp (ButcherTableau.gaussCollocation_isOrderOne M)
  calc ∑ k, T.weights k * Yex k
      = ∑ k, T.weights k * (y xL + dx * ∑ j, T.matrix k j * G (cellQuadNode T xL dx j) (Yex j) -
          defect k) := Finset.sum_congr rfl fun k _ ↦ by rw [hY k]
    _ = (∑ k, T.weights k) * y xL + dx * ∑ k, ∑ j,
          T.weights k * T.matrix k j * G (cellQuadNode T xL dx j) (Yex j) -
          ∑ k, T.weights k * defect k := by
        simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.sum_mul, Finset.mul_sum]; congr 2
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = y xL + dx * ∑ j, (∑ k, T.weights k * T.matrix k j) *
          G (cellQuadNode T xL dx j) (Yex j) - ∑ k, T.weights k * defect k := by
        rw [hT1, one_mul, Finset.sum_comm]; simp_rw [← Finset.sum_mul]

include hdx hy hode hB hG hL hθ in
private lemma norm_averageCollocation_stage_pi_le
    (hstep : dx * (averageShiftedTableau (ButcherTableau.gaussCollocation M)).rowSumNorm * L ≤ θ)
    {aLeft : ℝ} {aStage : Fin (M + 1) → ℝ} {aRight : ℝ}
    (havg : IsAverageCollocationStep (ButcherTableau.gaussCollocation M) G xL dx
      (∑ m : Fin (M + 1), (ButcherTableau.gaussCollocation M).weights m *
        y (cellQuadNode (ButcherTableau.gaussCollocation M) xL dx m))
      aLeft aStage aRight) :
    ‖aStage - (fun j ↦ y (cellQuadNode (ButcherTableau.gaussCollocation M) xL dx j))‖ ≤
      (1 - θ)⁻¹ * (2 * B_stage / ((M + 1).factorial : ℝ) * dx ^ (M + 2)) := by
  let T := ButcherTableau.gaussCollocation M
  let Yex : Fin (M + 1) → ℝ := fun j ↦ y (cellQuadNode T xL dx j)
  let aAvg : ℝ := ∑ k : Fin (M + 1), T.weights k * Yex k
  let defect : Fin (M + 1) → ℝ := fun k ↦ T.stageMapNonauto G xL dx (y xL) Yex k - Yex k
  have hB0 : 0 ≤ B_stage := (abs_nonneg _).trans (hB xL (Set.left_mem_Icc.mpr (by linarith)))
  have hθ0 : 0 ≤ θ :=
    (mul_nonneg (mul_nonneg hdx.le (averageShiftedTableau T).rowSumNorm_nonneg) hL).trans hstep
  have hc := (averageShiftedTableau T).contractingWith_stageMapNonauto
    (norm_stage_lip_of_abs T hG) hL ⟨hθ0, hθ⟩ (by rwa [abs_of_pos hdx]) aAvg
  have hfix : (averageShiftedTableau T).stageMapNonauto G xL dx aAvg aStage = aStage :=
    ButcherTableau.isStageSolutionNonauto_iff.mp
      (((isAverageCollocationStep_iff_stageSolutionNonauto
        (ButcherTableau.gaussCollocation_isOrderOne M) G xL dx aAvg aLeft aStage aRight).mp
        havg).1)
  have hlip : ‖(averageShiftedTableau T).stageMapNonauto G xL dx aAvg aStage -
      (averageShiftedTableau T).stageMapNonauto G xL dx aAvg Yex‖ ≤ θ * ‖aStage - Yex‖ := by
    have hd := hc.2.dist_le_mul aStage Yex; rwa [dist_eq_norm, dist_eq_norm] at hd
  have hdef_k := gaussCollocation_exact_defect_bound hdx hy hode hB
  have hw_sum : (∑ k : Fin (M + 1), |T.weights k|) = 1 := by
    simpa only [ButcherTableau.weightNorm_def] using ButcherTableau.gaussCollocation_weightNorm M
  have hdef_shift : ‖(averageShiftedTableau T).stageMapNonauto G xL dx aAvg Yex - Yex‖ ≤
      2 * B_stage / ((M + 1).factorial : ℝ) * dx ^ (M + 2) := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun m ↦ ?_
    rw [Pi.sub_apply, Real.norm_eq_abs]
    have hid : (averageShiftedTableau T).stageMapNonauto G xL dx aAvg Yex m - Yex m =
        defect m - ∑ k, T.weights k * defect k := by
      obtain ⟨hYex, ha⟩ := gaussCollocation_exact_avg_eq M G y xL dx
      rw [ButcherTableau.stageMapNonauto_apply, show aAvg = ∑ k, T.weights k * Yex k from rfl, ha,
        smul_eq_mul]
      have hshift : (dx * ∑ j, (averageShiftedTableau T).matrix m j •
          G (xL + dx * (averageShiftedTableau T).nodes j) (Yex j)) =
          (dx * ∑ j, T.matrix m j * G (cellQuadNode T xL dx j) (Yex j)) -
            dx * ∑ j, (∑ k, T.weights k * T.matrix k j) * G (cellQuadNode T xL dx j) (Yex j) := by
        rw [← mul_sub, ← Finset.sum_sub_distrib]; congr 1
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [averageShiftedTableau_matrix_apply, averageShiftedTableau_nodes_apply, smul_eq_mul,
            mul_comm dx (T.nodes j), ← cellQuadNode_apply, sub_mul]
      rw [hshift]; linarith [hYex m]
    rw [hid]
    calc |defect m - ∑ k, T.weights k * defect k|
        ≤ |defect m| + ∑ k, |T.weights k| * |defect k| := (abs_sub _ _).trans
          (add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp_rw [abs_mul])))
      _ ≤ B_stage / ((M + 1).factorial : ℝ) * dx ^ (M + 2) +
            ∑ k, |T.weights k| * (B_stage / ((M + 1).factorial : ℝ) * dx ^ (M + 2)) :=
          add_le_add (hdef_k m) (Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_left (hdef_k k) (abs_nonneg _))
      _ = 2 * B_stage / ((M + 1).factorial : ℝ) * dx ^ (M + 2) := by
          rw [← Finset.sum_mul, hw_sum]; ring
  have hsplit : aStage - Yex =
      ((averageShiftedTableau T).stageMapNonauto G xL dx aAvg aStage -
        (averageShiftedTableau T).stageMapNonauto G xL dx aAvg Yex) +
      ((averageShiftedTableau T).stageMapNonauto G xL dx aAvg Yex - Yex) := by rw [hfix]; abel
  have htri := (hsplit ▸ norm_add_le _ _).trans (add_le_add hlip hdef_shift)
  rw [inv_mul_eq_div, le_div_iff₀ (sub_pos.mpr hθ)]; linarith

include hdx hy hode hB hG hL hθ in
/-- **Cell-average collocation stage accuracy bound** (`O(dx ^ (M + 2))`). -/
theorem norm_averageCollocation_stage_sub_exact_le
    (hstep : dx * (averageShiftedTableau (ButcherTableau.gaussCollocation M)).rowSumNorm * L ≤ θ)
    {aLeft : ℝ} {aStage : Fin (M + 1) → ℝ} {aRight : ℝ}
    (havg : IsAverageCollocationStep (ButcherTableau.gaussCollocation M) G xL dx
      (∑ m : Fin (M + 1), (ButcherTableau.gaussCollocation M).weights m *
        y (cellQuadNode (ButcherTableau.gaussCollocation M) xL dx m))
      aLeft aStage aRight) (m : Fin (M + 1)) :
    |aStage m - y (cellQuadNode (ButcherTableau.gaussCollocation M) xL dx m)| ≤
      (1 - θ)⁻¹ * (2 * B_stage / ((M + 1).factorial : ℝ) * dx ^ (M + 2)) :=
  (norm_le_pi_norm (aStage - fun j ↦ y (cellQuadNode (ButcherTableau.gaussCollocation M) xL dx j))
    m).trans (norm_averageCollocation_stage_pi_le hdx hy hode hB hG hL hθ hstep havg)

include hdx hy hode hB hG hL hθ in
/-- **Cell-average collocation left-endpoint accuracy bound** (`O(dx ^ (M + 2))`). -/
theorem norm_averageCollocation_left_sub_exact_le (hdx1 : dx ≤ 1)
    (hstep : dx * (averageShiftedTableau (ButcherTableau.gaussCollocation M)).rowSumNorm * L ≤ θ)
    {aLeft : ℝ} {aStage : Fin (M + 1) → ℝ} {aRight : ℝ}
    (havg : IsAverageCollocationStep (ButcherTableau.gaussCollocation M) G xL dx
      (∑ m : Fin (M + 1), (ButcherTableau.gaussCollocation M).weights m *
        y (cellQuadNode (ButcherTableau.gaussCollocation M) xL dx m))
      aLeft aStage aRight) :
    |aLeft - y xL| ≤
      (1 + 2 * (ButcherTableau.gaussCollocation M).rowSumNorm * L * (1 - θ)⁻¹) *
        (B_stage / ((M + 1).factorial : ℝ)) * dx ^ (M + 2) := by
  let T := ButcherTableau.gaussCollocation M
  let Yex : Fin (M + 1) → ℝ := fun j ↦ y (cellQuadNode T xL dx j)
  let aAvg : ℝ := ∑ k : Fin (M + 1), T.weights k * Yex k
  let defect : Fin (M + 1) → ℝ := fun k ↦ T.stageMapNonauto G xL dx (y xL) Yex k - Yex k
  have hB0 : 0 ≤ B_stage := (abs_nonneg _).trans (hB xL (Set.left_mem_Icc.mpr (by linarith)))
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ
  have hsol := ((isAverageCollocationStep_iff_stageSolutionNonauto
    (ButcherTableau.gaussCollocation_isOrderOne M) G xL dx aAvg aLeft aStage aRight).mp havg).2.1
  have haAvg := (gaussCollocation_exact_avg_eq M G y xL dx).2
  have hdiff : aLeft - y xL =
      (-dx * ∑ j, (∑ k, T.weights k * T.matrix k j) *
          (G (cellQuadNode T xL dx j) (aStage j) - G (cellQuadNode T xL dx j) (Yex j))) -
        ∑ k, T.weights k * defect k := by
    have hsol' : aLeft = aAvg - dx * ∑ j : Fin (M + 1),
        (∑ k : Fin (M + 1), T.weights k * T.matrix k j) *
          G (cellQuadNode T xL dx j) (aStage j) := hsol
    have haAvg' : (∑ k : Fin (M + 1), T.weights k * Yex k) =
        y xL + dx * ∑ j : Fin (M + 1), (∑ k : Fin (M + 1), T.weights k * T.matrix k j) *
          G (cellQuadNode T xL dx j) (Yex j) - ∑ k : Fin (M + 1), T.weights k * defect k := haAvg
    rw [hsol', show aAvg = ∑ k, T.weights k * Yex k from rfl, haAvg']
    simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
  have hst_pi := norm_averageCollocation_stage_pi_le hdx hy hode hB hG hL hθ hstep havg
  have hw_sum : (∑ k : Fin (M + 1), |T.weights k|) = 1 := by
    simpa only [ButcherTableau.weightNorm_def] using ButcherTableau.gaussCollocation_weightNorm M
  have halpha_sum : (∑ j, |∑ k, T.weights k * T.matrix k j|) ≤ T.rowSumNorm := by
    calc ∑ j, |∑ k, T.weights k * T.matrix k j|
        ≤ ∑ j, ∑ k, |T.weights k| * |T.matrix k j| :=
          Finset.sum_le_sum fun j _ ↦
            (Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp_rw [abs_mul])
      _ = ∑ k, |T.weights k| * ∑ j, |T.matrix k j| := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ k, |T.weights k| * T.rowSumNorm := Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_left (T.sum_abs_matrix_le_rowSumNorm k) (abs_nonneg _)
      _ = T.rowSumNorm := by rw [← Finset.sum_mul, hw_sum, one_mul]
  have hsum_lip : |∑ j, (∑ k, T.weights k * T.matrix k j) *
        (G (cellQuadNode T xL dx j) (aStage j) - G (cellQuadNode T xL dx j) (Yex j))| ≤
      T.rowSumNorm * (L * ‖aStage - Yex‖) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; simp_rw [abs_mul]
    calc ∑ j, |∑ k, T.weights k * T.matrix k j| *
            |G (cellQuadNode T xL dx j) (aStage j) - G (cellQuadNode T xL dx j) (Yex j)|
        ≤ ∑ j, |∑ k, T.weights k * T.matrix k j| * (L * ‖aStage - Yex‖) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
            ((hG j _ _).trans (mul_le_mul_of_nonneg_left
              (by simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (aStage -
                Yex) j)
              hL))
            (abs_nonneg _)
      _ ≤ T.rowSumNorm * (L * ‖aStage - Yex‖) := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right halpha_sum (mul_nonneg hL (norm_nonneg _))
  have hterm1 : |-dx * ∑ j, (∑ k, T.weights k * T.matrix k j) *
        (G (cellQuadNode T xL dx j) (aStage j) - G (cellQuadNode T xL dx j) (Yex j))| ≤
      (2 * T.rowSumNorm * L * (1 - θ)⁻¹) * (B_stage / ((M + 1).factorial : ℝ)) * dx ^ (M + 2) := by
    rw [abs_mul, abs_neg, abs_of_pos hdx]
    exact (mul_le_mul hdx1 (hsum_lip.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hst_pi hL) T.rowSumNorm_nonneg)) (by positivity)
      zero_le_one).trans_eq (by ring)
  have hterm2 : |∑ k, T.weights k * defect k| ≤
      B_stage / ((M + 1).factorial : ℝ) * dx ^ (M + 2) := by
    have hdef_k := gaussCollocation_exact_defect_bound hdx hy hode hB
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; simp_rw [abs_mul]
    exact (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hdef_k k)
      (abs_nonneg _)).trans_eq (by rw [← Finset.sum_mul, hw_sum, one_mul])
  rw [hdiff]; exact (abs_sub _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by ring))

include hdx hy hode hB hG hL hθ in
/-- **Cell-average collocation right-endpoint accuracy bound** (`O(dx ^ (M + 2))`). -/
theorem norm_averageCollocation_right_sub_exact_le (hdx1 : dx ≤ 1)
    (hstep : dx * (averageShiftedTableau (ButcherTableau.gaussCollocation M)).rowSumNorm * L ≤ θ)
    {aLeft : ℝ} {aStage : Fin (M + 1) → ℝ} {aRight : ℝ}
    (havg : IsAverageCollocationStep (ButcherTableau.gaussCollocation M) G xL dx
      (∑ m : Fin (M + 1), (ButcherTableau.gaussCollocation M).weights m *
        y (cellQuadNode (ButcherTableau.gaussCollocation M) xL dx m))
      aLeft aStage aRight) :
    |aRight - y (xL + dx)| ≤
      (3 + 2 * ((ButcherTableau.gaussCollocation M).rowSumNorm + 1) * L * (1 - θ)⁻¹) *
        (B_stage / ((M + 1).factorial : ℝ)) * dx ^ (M + 2) := by
  let T := ButcherTableau.gaussCollocation M
  let ξ := Quadrature.gaussLegendreUnitNodes M
  have hB0 : 0 ≤ B_stage := (abs_nonneg _).trans (hB xL (Set.left_mem_Icc.mpr (by linarith)))
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ
  have hleft := norm_averageCollocation_left_sub_exact_le hdx hy hode hB hG hL hθ hdx1 hstep havg
  have hst_pi := norm_averageCollocation_stage_pi_le hdx hy hode hB hG hL hθ hstep havg
  have hfwd := ((isAverageCollocationStep_iff_stageSolutionNonauto
    (ButcherTableau.gaussCollocation_isOrderOne M) G xL dx _ aLeft aStage aRight).mp havg).2.2
  have hout_diff : aRight - y (xL + dx) =
      (aLeft - y xL) + (T.stageOutNonauto G xL dx (y xL) aStage - y (xL + dx)) := by
    rw [hfwd, ButcherTableau.stageOutNonauto_apply]
    simp_rw [smul_eq_mul, cellQuadNode_apply, mul_comm dx (T.nodes _)]; ring
  have hQ_deg : (Quadrature.interpolatoryUnitRule ξ).IsExactOfDegree M := by
    rw [← Quadrature.gaussLegendreUnitRule_def]
    exact (Quadrature.isExactOfDegree_gaussLegendreUnitRule M).mono (by omega)
  have hout_bound := ButcherTableau.norm_collocation_stageOut_sub_exact_le
    (Quadrature.gaussLegendreUnitNodes_mem_Icc M) hQ_deg hdx hy hode
    (fun s hs ↦ by simpa [Real.norm_eq_abs] using hB s hs) (norm_stage_lip_of_abs _ hG) hL aStage
  have hwn1 : (Quadrature.interpolatoryUnitRule ξ).weightNorm = 1 := by
    rw [← Quadrature.gaussLegendreUnitRule_def]; exact Quadrature.weightNorm_gaussLegendreUnitRule M
  rw [← ButcherTableau.gaussCollocation_def, Real.norm_eq_abs, hwn1,
    ButcherTableau.gaussCollocation_weightNorm M] at hout_bound
  have hout_bound2 : |T.stageOutNonauto G xL dx (y xL) aStage - y (xL + dx)| ≤
      (2 + 2 * L * (1 - θ)⁻¹) * (B_stage / ((M + 1).factorial : ℝ)) * dx ^ (M + 2) := by
    have hst_pi' : ‖aStage - fun j ↦ y (xL + dx * Quadrature.gaussLegendreUnitNodes M j)‖ ≤
        (1 - θ)⁻¹ * (2 * B_stage / ((M + 1).factorial : ℝ) * dx ^ (M + 2)) := by
      simpa only [cellQuadNode_apply, ButcherTableau.gaussCollocation_nodes_apply,
        mul_comm (Quadrature.gaussLegendreUnitNodes M _) dx] using hst_pi
    have hstage_term : dx * 1 * L *
        ‖aStage - fun j ↦ y (xL + dx * Quadrature.gaussLegendreUnitNodes M j)‖ ≤
        (2 * L * (1 - θ)⁻¹) * (B_stage / ((M + 1).factorial : ℝ)) * dx ^ (M + 2) :=
      (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdx1 zero_le_one) hL)
        hst_pi' (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hq_sim : (1 + (1 : ℝ)) * B_stage / ((M + 1).factorial : ℝ) * dx ^ (M + 2) =
        2 * (B_stage / ((M + 1).factorial : ℝ)) * dx ^ (M + 2) := by ring
    exact (hout_bound.trans (add_le_add (le_of_eq hq_sim) hstage_term)).trans_eq (by ring)
  rw [hout_diff]; exact (abs_add_le _ _).trans ((add_le_add hleft hout_bound2).trans_eq (by ring))

include hdx hy hode hB hG hL hθ in
/-- **Combined cell-average collocation accuracy theorem** (`O(dx ^ (M + 2))` at `aLeft`,
`aStage m`, and `aRight`). -/
theorem norm_averageCollocation_sub_exact_le (hdx1 : dx ≤ 1)
    (hstep : dx * (averageShiftedTableau (ButcherTableau.gaussCollocation M)).rowSumNorm * L ≤ θ)
    {aLeft : ℝ} {aStage : Fin (M + 1) → ℝ} {aRight : ℝ}
    (havg : IsAverageCollocationStep (ButcherTableau.gaussCollocation M) G xL dx
      (∑ m : Fin (M + 1), (ButcherTableau.gaussCollocation M).weights m *
        y (cellQuadNode (ButcherTableau.gaussCollocation M) xL dx m))
      aLeft aStage aRight) :
    |aLeft - y xL| ≤
        (1 + 2 * (ButcherTableau.gaussCollocation M).rowSumNorm * L * (1 - θ)⁻¹) *
          (B_stage / ((M + 1).factorial : ℝ)) * dx ^ (M + 2) ∧
      (∀ m : Fin (M + 1),
        |aStage m - y (cellQuadNode (ButcherTableau.gaussCollocation M) xL dx m)| ≤
          (1 - θ)⁻¹ * (2 * B_stage / ((M + 1).factorial : ℝ) * dx ^ (M + 2))) ∧
      |aRight - y (xL + dx)| ≤
        (3 + 2 * ((ButcherTableau.gaussCollocation M).rowSumNorm + 1) * L * (1 - θ)⁻¹) *
          (B_stage / ((M + 1).factorial : ℝ)) * dx ^ (M + 2) :=
  ⟨norm_averageCollocation_left_sub_exact_le hdx hy hode hB hG hL hθ hdx1 hstep havg,
    norm_averageCollocation_stage_sub_exact_le hdx hy hode hB hG hL hθ hstep havg,
    norm_averageCollocation_right_sub_exact_le hdx hy hode hB hG hL hθ hdx1 hstep havg⟩

end GeneralAccuracy

section LowOrderAccuracy

private lemma gaussLegendreTwoTableau_rowSumNorm :
    gaussLegendreTwoTableau.rowSumNorm = 1 / 2 + Real.sqrt 3 / 6 := by
  have hlt : (1 / 4 : ℝ) < Real.sqrt 3 / 6 := by
    linarith [Real.lt_sqrt_of_sq_lt (by norm_num : (3 / 2 : ℝ) ^ 2 < 3)]
  have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  let r : NNReal := ⟨1 / 2 + Real.sqrt 3 / 6, by positivity⟩
  rw [ButcherTableau.rowSumNorm_def]
  suffices hsup : (Finset.univ.sup fun i : Fin 2 ↦
      ∑ j : Fin 2, ‖gaussLegendreTwoTableau.matrix i j‖₊) = r by rw [hsup]; rfl
  refine le_antisymm (Finset.sup_le fun i _ ↦ NNReal.coe_le_coe.mp ?_)
    (NNReal.coe_le_coe.mp ?_)
  · rw [NNReal.coe_sum, Fin.sum_univ_two]; change _ ≤ 1 / 2 + Real.sqrt 3 / 6
    simp only [coe_nnNorm, Real.norm_eq_abs]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, gaussLegendreTwoTableau_matrix_zero_zero,
      gaussLegendreTwoTableau_matrix_zero_one, gaussLegendreTwoTableau_matrix_one_zero,
      gaussLegendreTwoTableau_matrix_one_one]
    · rw [abs_of_pos (by norm_num), abs_of_neg (sub_neg.mpr hlt)]; linarith
    · rw [abs_of_pos (by positivity), abs_of_pos (by norm_num)]; linarith
  · have hle := NNReal.coe_le_coe.mpr (Finset.le_sup
      (f := fun i : Fin 2 ↦ ∑ j : Fin 2, ‖gaussLegendreTwoTableau.matrix i j‖₊)
      (Finset.mem_univ (1 : Fin 2)))
    rw [NNReal.coe_sum, Fin.sum_univ_two] at hle
    simp only [coe_nnNorm, Real.norm_eq_abs, gaussLegendreTwoTableau_matrix_one_zero,
      gaussLegendreTwoTableau_matrix_one_one,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / 4 + Real.sqrt 3 / 6),
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at hle
    change 1 / 2 + Real.sqrt 3 / 6 ≤ _; linarith

/-- Local `O(dx ^ 3)` right-endpoint error bound for `M = 0` (`implicitMidpointTableau`). -/
theorem norm_forwardCollocation_zero_right_sub_exact_le {G : ℝ → ℝ → ℝ} {y : ℝ → ℝ}
    {xL dx B_stage B_quad L θ : ℝ} (hdx : 0 < dx) (hdx1 : dx ≤ 1)
    (hy : ContDiffOn ℝ 3 y (Set.Icc xL (xL + dx)))
    (hode : ∀ x ∈ Set.Icc xL (xL + dx), HasDerivAt y (G x (y x)) x)
    (hB_stage : ∀ s ∈ Set.Icc xL (xL + dx),
      |iteratedDerivWithin 2 y (Set.Icc xL (xL + dx)) s| ≤ B_stage)
    (hB_quad : ∀ s ∈ Set.Icc xL (xL + dx),
      |iteratedDerivWithin 3 y (Set.Icc xL (xL + dx)) s| ≤ B_quad)
    (hG : ∀ j : Fin 1, ∀ u v : ℝ,
      |G (cellQuadNode (ButcherTableau.gaussCollocation 0) xL dx j) u -
        G (cellQuadNode (ButcherTableau.gaussCollocation 0) xL dx j) v| ≤ L * |u - v|)
    (hL : 0 ≤ L) (hθ : θ < 1) (hstep : dx * (ButcherTableau.gaussCollocation 0).rowSumNorm * L ≤ θ)
    {aStage : Fin 1 → ℝ} {aRight : ℝ}
    (hfwd : IsForwardCollocationStep (ButcherTableau.gaussCollocation 0) G xL dx
      (y xL) aStage aRight) :
    |aRight - y (xL + dx)| ≤ (B_quad + L * (1 - θ)⁻¹ * B_stage) * dx ^ 3 := by
  have h := norm_forwardCollocation_right_sub_exact_le (M := 0) hdx
    (hy.of_le (by norm_num)) hode hB_stage hG hL hθ hdx1 hy hB_quad hstep hfwd
  norm_num at h; exact h

/-- Local `O(dx ^ 3)` left-endpoint error bound for `M = 0` (`implicitMidpointTableau`). -/
theorem norm_backwardCollocation_zero_left_sub_exact_le {G : ℝ → ℝ → ℝ} {y : ℝ → ℝ}
    {xL dx B_stage B_quad L θ : ℝ} (hdx : 0 < dx) (hdx1 : dx ≤ 1)
    (hy : ContDiffOn ℝ 3 y (Set.Icc xL (xL + dx)))
    (hode : ∀ x ∈ Set.Icc xL (xL + dx), HasDerivAt y (G x (y x)) x)
    (hB_stage : ∀ s ∈ Set.Icc xL (xL + dx),
      |iteratedDerivWithin 2 y (Set.Icc xL (xL + dx)) s| ≤ B_stage)
    (hB_quad : ∀ s ∈ Set.Icc xL (xL + dx),
      |iteratedDerivWithin 3 y (Set.Icc xL (xL + dx)) s| ≤ B_quad)
    (hG : ∀ j : Fin 1, ∀ u v : ℝ,
      |G (cellQuadNode (ButcherTableau.gaussCollocation 0) xL dx j) u -
        G (cellQuadNode (ButcherTableau.gaussCollocation 0) xL dx j) v| ≤ L * |u - v|)
    (hL : 0 ≤ L) (hθ : θ < 1) (hstep : dx * (ButcherTableau.gaussCollocation 0).rowSumNorm * L ≤ θ)
    {aLeft : ℝ} {aStage : Fin 1 → ℝ}
    (hbwd : IsBackwardCollocationStep (ButcherTableau.gaussCollocation 0) G xL dx
      aLeft aStage (y (xL + dx))) :
    |aLeft - y xL| ≤ (B_quad + L * (1 - θ)⁻¹ * B_stage) * dx ^ 3 := by
  have h := norm_backwardCollocation_left_sub_exact_le (M := 0) hdx
    (hy.of_le (by norm_num)) hode hB_stage hG hL hθ hdx1 hy hB_quad hstep hbwd
  norm_num at h; exact h

/-- Local `O(dx ^ 2)` cell-average collocation error bound for `M = 0`
(`implicitMidpointTableau`). -/
theorem norm_averageCollocation_zero_sub_exact_le {G : ℝ → ℝ → ℝ} {y : ℝ → ℝ}
    {xL dx B_stage L θ : ℝ} (hdx : 0 < dx) (hdx1 : dx ≤ 1)
    (hy : ContDiffOn ℝ 2 y (Set.Icc xL (xL + dx)))
    (hode : ∀ x ∈ Set.Icc xL (xL + dx), HasDerivAt y (G x (y x)) x)
    (hB_stage : ∀ s ∈ Set.Icc xL (xL + dx),
      |iteratedDerivWithin 2 y (Set.Icc xL (xL + dx)) s| ≤ B_stage)
    (hG : ∀ j : Fin 1, ∀ u v : ℝ,
      |G (cellQuadNode (ButcherTableau.gaussCollocation 0) xL dx j) u -
        G (cellQuadNode (ButcherTableau.gaussCollocation 0) xL dx j) v| ≤ L * |u - v|)
    (hL : 0 ≤ L) (hθ : θ < 1)
    (hstep : dx * (averageShiftedTableau (ButcherTableau.gaussCollocation 0)).rowSumNorm * L ≤ θ)
    {aLeft : ℝ} {aStage : Fin 1 → ℝ} {aRight : ℝ}
    (havg : IsAverageCollocationStep (ButcherTableau.gaussCollocation 0) G xL dx
      (∑ m : Fin 1, (ButcherTableau.gaussCollocation 0).weights m *
        y (cellQuadNode (ButcherTableau.gaussCollocation 0) xL dx m))
      aLeft aStage aRight) :
    |aLeft - y xL| ≤ (1 + L * (1 - θ)⁻¹) * B_stage * dx ^ 2 ∧
      (∀ m : Fin 1,
        |aStage m - y (cellQuadNode (ButcherTableau.gaussCollocation 0) xL dx m)| ≤
          (1 - θ)⁻¹ * (2 * B_stage * dx ^ 2)) ∧
      |aRight - y (xL + dx)| ≤ (3 + 3 * L * (1 - θ)⁻¹) * B_stage * dx ^ 2 := by
  have h := norm_averageCollocation_sub_exact_le (M := 0) hdx hy hode hB_stage hG hL hθ hdx1 hstep
    havg
  have hr : (ButcherTableau.gaussCollocation 0).rowSumNorm = 1 / 2 := by
    rw [ButcherTableau.gaussCollocation_zero_eq_implicitMidpoint,
      implicitMidpointTableau_rowSumNorm]
  have hfac1 : ((1 : ℕ).factorial : ℝ) = 1 := by norm_num
  rw [hr, hfac1] at h
  exact ⟨h.1.trans_eq (by ring), fun m ↦ (h.2.1 m).trans_eq (by ring), h.2.2.trans_eq (by ring)⟩

/-- Local `O(dx ^ 4)` right-endpoint error bound for `M = 1` (`gaussLegendreTwoTableau`). -/
theorem norm_forwardCollocation_one_right_sub_exact_le {G : ℝ → ℝ → ℝ} {y : ℝ → ℝ}
    {xL dx B_stage B_quad L θ : ℝ} (hdx : 0 < dx) (hdx1 : dx ≤ 1)
    (hy : ContDiffOn ℝ 5 y (Set.Icc xL (xL + dx)))
    (hode : ∀ x ∈ Set.Icc xL (xL + dx), HasDerivAt y (G x (y x)) x)
    (hB_stage : ∀ s ∈ Set.Icc xL (xL + dx),
      |iteratedDerivWithin 3 y (Set.Icc xL (xL + dx)) s| ≤ B_stage)
    (hB_quad : ∀ s ∈ Set.Icc xL (xL + dx),
      |iteratedDerivWithin 5 y (Set.Icc xL (xL + dx)) s| ≤ B_quad)
    (hG : ∀ j : Fin 2, ∀ u v : ℝ,
      |G (cellQuadNode (ButcherTableau.gaussCollocation 1) xL dx j) u -
        G (cellQuadNode (ButcherTableau.gaussCollocation 1) xL dx j) v| ≤ L * |u - v|)
    (hL : 0 ≤ L) (hθ : θ < 1) (hstep : dx * (ButcherTableau.gaussCollocation 1).rowSumNorm * L ≤ θ)
    {aStage : Fin 2 → ℝ} {aRight : ℝ}
    (hfwd : IsForwardCollocationStep (ButcherTableau.gaussCollocation 1) G xL dx
      (y xL) aStage aRight) :
    |aRight - y (xL + dx)| ≤ (B_quad / 12 + L * (1 - θ)⁻¹ * (B_stage / 2)) * dx ^ 4 := by
  have h := norm_forwardCollocation_right_sub_exact_le (M := 1) hdx
    (hy.of_le (by norm_num)) hode hB_stage hG hL hθ hdx1 hy hB_quad hstep hfwd
  have hfac2 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
  have hfac4 : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num
  norm_num [hfac2, hfac4] at h; linarith

/-- Local `O(dx ^ 4)` left-endpoint error bound for `M = 1` (`gaussLegendreTwoTableau`). -/
theorem norm_backwardCollocation_one_left_sub_exact_le {G : ℝ → ℝ → ℝ} {y : ℝ → ℝ}
    {xL dx B_stage B_quad L θ : ℝ} (hdx : 0 < dx) (hdx1 : dx ≤ 1)
    (hy : ContDiffOn ℝ 5 y (Set.Icc xL (xL + dx)))
    (hode : ∀ x ∈ Set.Icc xL (xL + dx), HasDerivAt y (G x (y x)) x)
    (hB_stage : ∀ s ∈ Set.Icc xL (xL + dx),
      |iteratedDerivWithin 3 y (Set.Icc xL (xL + dx)) s| ≤ B_stage)
    (hB_quad : ∀ s ∈ Set.Icc xL (xL + dx),
      |iteratedDerivWithin 5 y (Set.Icc xL (xL + dx)) s| ≤ B_quad)
    (hG : ∀ j : Fin 2, ∀ u v : ℝ,
      |G (cellQuadNode (ButcherTableau.gaussCollocation 1) xL dx j) u -
        G (cellQuadNode (ButcherTableau.gaussCollocation 1) xL dx j) v| ≤ L * |u - v|)
    (hL : 0 ≤ L) (hθ : θ < 1) (hstep : dx * (ButcherTableau.gaussCollocation 1).rowSumNorm * L ≤ θ)
    {aLeft : ℝ} {aStage : Fin 2 → ℝ}
    (hbwd : IsBackwardCollocationStep (ButcherTableau.gaussCollocation 1) G xL dx
      aLeft aStage (y (xL + dx))) :
    |aLeft - y xL| ≤ (B_quad / 12 + L * (1 - θ)⁻¹ * (B_stage / 2)) * dx ^ 4 := by
  have h := norm_backwardCollocation_left_sub_exact_le (M := 1) hdx
    (hy.of_le (by norm_num)) hode hB_stage hG hL hθ hdx1 hy hB_quad hstep hbwd
  have hfac2 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
  have hfac4 : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num
  norm_num [hfac2, hfac4] at h; linarith

/-- Local `O(dx ^ 3)` cell-average collocation error bound for `M = 1`
(`gaussLegendreTwoTableau`). -/
theorem norm_averageCollocation_one_sub_exact_le {G : ℝ → ℝ → ℝ} {y : ℝ → ℝ}
    {xL dx B_stage L θ : ℝ} (hdx : 0 < dx) (hdx1 : dx ≤ 1)
    (hy : ContDiffOn ℝ 3 y (Set.Icc xL (xL + dx)))
    (hode : ∀ x ∈ Set.Icc xL (xL + dx), HasDerivAt y (G x (y x)) x)
    (hB_stage : ∀ s ∈ Set.Icc xL (xL + dx),
      |iteratedDerivWithin 3 y (Set.Icc xL (xL + dx)) s| ≤ B_stage)
    (hG : ∀ j : Fin 2, ∀ u v : ℝ,
      |G (cellQuadNode (ButcherTableau.gaussCollocation 1) xL dx j) u -
        G (cellQuadNode (ButcherTableau.gaussCollocation 1) xL dx j) v| ≤ L * |u - v|)
    (hL : 0 ≤ L) (hθ : θ < 1)
    (hstep : dx * (averageShiftedTableau (ButcherTableau.gaussCollocation 1)).rowSumNorm * L ≤ θ)
    {aLeft : ℝ} {aStage : Fin 2 → ℝ} {aRight : ℝ}
    (havg : IsAverageCollocationStep (ButcherTableau.gaussCollocation 1) G xL dx
      (∑ m : Fin 2, (ButcherTableau.gaussCollocation 1).weights m *
        y (cellQuadNode (ButcherTableau.gaussCollocation 1) xL dx m))
      aLeft aStage aRight) :
    |aLeft - y xL| ≤
        (1 + (1 + Real.sqrt 3 / 3) * L * (1 - θ)⁻¹) * (B_stage / 2) * dx ^ 3 ∧
      (∀ m : Fin 2,
        |aStage m - y (cellQuadNode (ButcherTableau.gaussCollocation 1) xL dx m)| ≤
          (1 - θ)⁻¹ * (B_stage * dx ^ 3)) ∧
      |aRight - y (xL + dx)| ≤
        (3 + (3 + Real.sqrt 3 / 3) * L * (1 - θ)⁻¹) * (B_stage / 2) * dx ^ 3 := by
  have h := norm_averageCollocation_sub_exact_le (M := 1) hdx hy hode hB_stage hG hL hθ hdx1 hstep
    havg
  have hr : (ButcherTableau.gaussCollocation 1).rowSumNorm = 1 / 2 + Real.sqrt 3 / 6 := by
    rw [gaussCollocation_one_eq_gaussLegendreTwoTableau, gaussLegendreTwoTableau_rowSumNorm]
  have hfac2 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
  rw [hr, hfac2] at h
  exact ⟨h.1.trans_eq (by ring), fun m ↦ (h.2.1 m).trans_eq (by ring), h.2.2.trans_eq (by ring)⟩

end LowOrderAccuracy

end Papers.arxiv_2508_20638
