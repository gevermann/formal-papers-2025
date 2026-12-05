module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shalmali Bandyopadhyay, Thomas Lewis, Dustin Nichols, "Numerical Approximation and Bifurcation
Results for an Elliptic Problem with Superlinear Subcritical Nonlinearity on the Boundary",
arXiv:2509.08990, https://arxiv.org/abs/2509.08990v1. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2509_08990.Problem
public import Papers.arxiv_2509_08990.SingleEigenvalue
public import Papers.arxiv_2509_08990.SystemEigenvalue

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit 1D Finite-Difference Algebraic Systems and Benchmark Nonlinearities

This module formalizes the explicit one-dimensional nonlinear algebraic systems
$F : \mathbb{R}^M \to \mathbb{R}^M$ (single equation) and $F : \mathbb{R}^{2M} \to \mathbb{R}^{2M}$
(coupled system) on the uniform discretization `unitIntervalGrid M hM` of $(0, 1)$, proves their
exact equivalences with the general $N$-dimensional grid solution predicates `IsSingleFDSolution`
and `IsCoupledFDSolution` at $N = 1$, establishes discrete convexity and boundary-maximum
properties of nonnegative solutions, proves symmetric-system diagonal preservation when $g = f$,
and verifies the superlinear subcritical growth condition $\mathrm{(H)}_\infty$ and principal
eigenvalue links for the paper's benchmark nonlinearities.

## Main declarations

* `Papers.arxiv_2509_08990.step1D`, `node1DEquiv`, `isInterior_unitIntervalGrid_iff`,
  `isSmoothBoundary_unitIntervalGrid_iff`, `isActive_unitIntervalGrid`: 1D step width
  $h = 1 / (M - 1)$, equivalence `(unitIntervalGrid M hM).Node ≃ Fin M`, and node classifications
  on $(0, 1)$ (showing every 1D node is active).
* `Papers.arxiv_2509_08990.singleResidual1D`, `singleResidual1D_zero`,
  `singleResidual1D_last`, `singleResidual1D_interior`,
  `singleResidual1D_eq_zero_iff_isSingleFDSolution`: explicit single-equation residual map
  $F : \mathbb{R}^M \to \mathbb{R}^M$ and its exact equivalence with `IsSingleFDSolution`.
* `Papers.arxiv_2509_08990.singleResidual1D_secondDiff_eq`,
  `singleResidual1D_discrete_convex`, `singleResidual1D_le_max_boundary`: discrete convexity
  $u_{i-1} - 2 u_i + u_{i+1} = h^2 u_i \ge 0$ and boundary maximum property of nonnegative
  solutions.
* `Papers.arxiv_2509_08990.concatVec`, `leftHalf`, `rightHalf`, `concatEquiv`,
  `coupledResidual1D`, `coupledResidual1D_eq_zero_iff_isCoupledFDSolution`,
  `coupledResidual1D_concatVec_self`, `coupledResidual1D_concatVec_self_eq_zero_iff`,
  `coupledResidual1D_le_max_boundary_left`, `coupledResidual1D_le_max_boundary_right`:
  vector concatenation `(Fin M → ℝ) × (Fin M → ℝ) ≃ (Fin (2 * M) → ℝ)`, explicit coupled-system
  residual map $F : \mathbb{R}^{2M} \to \mathbb{R}^{2M}$, exact equivalence with
  `IsCoupledFDSolution`, symmetric-system diagonal preservation when $g = f$, componentwise
  discrete convexity, and boundary maximum bounds.
* `Papers.arxiv_2509_08990.systemPrincipalEig_eq_steklovEig1D_div_sqrt`,
  `systemPrincipalEig_self`, `systemPhi_self`, `systemPsi_self`,
  `not_exists_isNontrivialSystemEigenpair_of_mul_eq_zero`,
  `satisfiesGrowthInfty_sq`, `satisfiesGrowthInfty_two_mul_add_sq`,
  `satisfiesGrowthInfty_id_add_sq`, `satisfiesGrowthInfty_cubic_benchmark`,
  `benchmark_two_mul_add_sq`, `benchmark_id_add_sq`, `benchmark_cubic`,
  `benchmark_system_sq_sq`, `benchmark_system_id_add_sq_and_sq`,
  `benchmark_system_cubic_and_id_add_sq`: verification of $\mathrm{(H)}_\infty$, nonnegativity,
  derivatives at $0$, and principal eigenvalues/eigenfunctions for all benchmark nonlinearities.

## Source correspondence

`3-main-arXiv.tex`:
* Section 3.2 (lines 638–652): 1D single-equation algebraic system $F : \mathbb{R}^M \to
  \mathbb{R}^M$ (`singleResidual1D`, `singleResidual1D_eq_zero_iff_isSingleFDSolution`).
* Section 3.3 (lines 658–711, Figures 1–3): concave-up shape and boundary maxima of nonnegative
  solutions (`singleResidual1D_discrete_convex`, `singleResidual1D_le_max_boundary`) and single
  equation benchmarks $f(s) = s^2$, $2s + s^2$, $0.1 s - 0.1 s^2 + s^3$.
* Section 4.2 (lines 948–968): 1D concatenated vector $\vec{w} \in \mathbb{R}^{2M}$ and coupled
  algebraic system $F : \mathbb{R}^{2M} \to \mathbb{R}^{2M}$ (`concatVec`, `concatEquiv`,
  `coupledResidual1D`, `coupledResidual1D_eq_zero_iff_isCoupledFDSolution`).
* Section 4.3 (lines 973–1061, Figures 4–8): symmetric diagonal solutions when $f = g$
  (`coupledResidual1D_concatVec_self_eq_zero_iff`) and coupled-system benchmark nonlinearities.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_08990

section Node1D

/-- Uniform mesh width $h = 1 / (M - 1)$ for an $M$-node discretization of the unit interval
$(0, 1)$. -/
noncomputable def step1D (M : ℕ) : ℝ :=
  1 / ((M : ℝ) - 1)

lemma step1D_def (M : ℕ) : step1D M = 1 / ((M : ℝ) - 1) := rfl

/-- For $M \ge 4$, the uniform 1D mesh width `step1D M` is strictly positive. -/
lemma step1D_pos {M : ℕ} (hM : 4 ≤ M) : 0 < step1D M := by
  rw [step1D_def]
  have hM' : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  exact div_pos zero_lt_one (by linarith)

/-- For $M \ge 4$, the uniform 1D mesh width `step1D M` is nonzero. -/
lemma step1D_ne_zero {M : ℕ} (hM : 4 ≤ M) : step1D M ≠ 0 :=
  (step1D_pos hM).ne'

/-- On `unitIntervalGrid M hM`, the coordinate step size equals `step1D M`. -/
lemma unitIntervalGrid_step_eq_step1D (M : ℕ) (hM : 4 ≤ M) (i : Fin 1) :
    (unitIntervalGrid M hM).step i = step1D M := by
  rw [unitIntervalGrid_step, step1D_def]

/-- Canonical equivalence between the multi-index node type `(unitIntervalGrid M hM).Node` and
`Fin M`. -/
def node1DEquiv (M : ℕ) (hM : 4 ≤ M) : (unitIntervalGrid M hM).Node ≃ Fin M where
  toFun α := α 0
  invFun i _ := i
  left_inv α := funext fun j ↦ by rw [Fin.eq_zero j]
  right_inv _ := rfl

@[simp, grind =]
lemma node1DEquiv_apply (M : ℕ) (hM : 4 ≤ M) (α : (unitIntervalGrid M hM).Node) :
    node1DEquiv M hM α = α 0 := rfl

@[simp, grind =]
lemma node1DEquiv_symm_apply (M : ℕ) (hM : 4 ≤ M) (i : Fin M) (j : Fin 1) :
    (node1DEquiv M hM).symm i j = i := rfl

/-- Under `node1DEquiv`, shifting forward on `unitIntervalGrid M hM` increments the index by `1`. -/
lemma node1DEquiv_shiftPos (M : ℕ) (hM : 4 ≤ M) (α : (unitIntervalGrid M hM).Node)
    (h : (α 0 : ℕ) + 1 < (unitIntervalGrid M hM).m 0) :
    node1DEquiv M hM ((unitIntervalGrid M hM).shiftPos α 0 h) =
      ⟨(α 0 : ℕ) + 1, h⟩ := by
  apply Fin.ext
  simp only [node1DEquiv_apply, RectGrid.shiftPos_apply_same]

/-- Under `node1DEquiv`, shifting backward on `unitIntervalGrid M hM` decrements the index by
`1`. -/
lemma node1DEquiv_shiftNeg (M : ℕ) (hM : 4 ≤ M) (α : (unitIntervalGrid M hM).Node)
    (h : 0 < (α 0 : ℕ)) :
    node1DEquiv M hM ((unitIntervalGrid M hM).shiftNeg α 0 h) =
      ⟨(α 0 : ℕ) - 1, Nat.lt_trans (Nat.sub_lt h Nat.one_pos) (α 0).isLt⟩ := by
  apply Fin.ext
  simp only [node1DEquiv_apply, RectGrid.shiftNeg_apply_same]

/-- A node `α` of `unitIntervalGrid M hM` is interior if and only if
`0 < (α 0 : ℕ) ∧ (α 0 : ℕ) + 1 < M`. -/
lemma isInterior_unitIntervalGrid_iff (M : ℕ) (hM : 4 ≤ M) (α : (unitIntervalGrid M hM).Node) :
    (unitIntervalGrid M hM).IsInterior α ↔ 0 < (α 0 : ℕ) ∧ (α 0 : ℕ) + 1 < M := by
  rw [RectGrid.isInterior_iff]
  have hm : (unitIntervalGrid M hM).m 0 = M := unitIntervalGrid_m M hM 0
  constructor
  · intro h
    have h0 := h 0
    omega
  · intro h i
    rw [Fin.eq_zero i]
    omega

/-- A node `α` of `unitIntervalGrid M hM` lies on the smooth boundary if and only if
`(α 0 : ℕ) = 0 ∨ (α 0 : ℕ) + 1 = M`. -/
lemma isSmoothBoundary_unitIntervalGrid_iff (M : ℕ) (hM : 4 ≤ M)
    (α : (unitIntervalGrid M hM).Node) :
    (unitIntervalGrid M hM).IsSmoothBoundary α ↔ (α 0 : ℕ) = 0 ∨ (α 0 : ℕ) + 1 = M := by
  rw [RectGrid.isSmoothBoundary_iff_isBoundary_of_one, RectGrid.isBoundary_iff]
  have hm : (unitIntervalGrid M hM).m 0 = M := unitIntervalGrid_m M hM 0
  constructor
  · rintro ⟨i, hi⟩
    rw [Fin.eq_zero i] at hi
    omega
  · intro h
    exact ⟨0, by omega⟩

/-- Every node of the 1D grid `unitIntervalGrid M hM` is active (there are no corners in 1D). -/
lemma isActive_unitIntervalGrid (M : ℕ) (hM : 4 ≤ M) (α : (unitIntervalGrid M hM).Node) :
    (unitIntervalGrid M hM).IsActive α := by
  rw [RectGrid.isActive_iff, RectGrid.isSmoothBoundary_iff_isBoundary_of_one,
    RectGrid.isBoundary_iff_not_isInterior]
  exact Classical.em _

end Node1D

section SingleEquation1D

/-- Explicit 1D single-equation finite-difference residual map $F : \mathbb{R}^M \to \mathbb{R}^M$
on $(0, 1)$ with step size $h = 1 / (M - 1)$:
* $F_0(u) = (u_0 - u_1) / h - \lambda f(u_0)$,
* $F_i(u) = -(1 / h^2) u_{i-1} + (2 / h^2 + 1) u_i - (1 / h^2) u_{i+1}$ for $0 < i < M - 1$,
* $F_{M-1}(u) = (u_{M-1} - u_{M-2}) / h - \lambda f(u_{M-1})$. -/
noncomputable def singleResidual1D (M : ℕ) (hM : 4 ≤ M) (lam : ℝ) (f : ℝ → ℝ)
    (u : Fin M → ℝ) (i : Fin M) : ℝ :=
  let h := step1D M
  if h0 : (i : ℕ) = 0 then
    (u ⟨0, by omega⟩ - u ⟨1, by omega⟩) / h - lam * f (u ⟨0, by omega⟩)
  else if hlast : (i : ℕ) + 1 = M then
    (u ⟨M - 1, by omega⟩ - u ⟨M - 2, by omega⟩) / h - lam * f (u ⟨M - 1, by omega⟩)
  else
    -(1 / h ^ 2) * u ⟨(i : ℕ) - 1, by omega⟩ +
      (2 / h ^ 2 + 1) * u i -
      (1 / h ^ 2) * u ⟨(i : ℕ) + 1, by omega⟩

lemma singleResidual1D_def (M : ℕ) (hM : 4 ≤ M) (lam : ℝ) (f : ℝ → ℝ)
    (u : Fin M → ℝ) (i : Fin M) :
    singleResidual1D M hM lam f u i =
      let h := step1D M
      if h0 : (i : ℕ) = 0 then
        (u ⟨0, by omega⟩ - u ⟨1, by omega⟩) / h - lam * f (u ⟨0, by omega⟩)
      else if hlast : (i : ℕ) + 1 = M then
        (u ⟨M - 1, by omega⟩ - u ⟨M - 2, by omega⟩) / h - lam * f (u ⟨M - 1, by omega⟩)
      else
        -(1 / h ^ 2) * u ⟨(i : ℕ) - 1, by omega⟩ +
          (2 / h ^ 2 + 1) * u i -
          (1 / h ^ 2) * u ⟨(i : ℕ) + 1, by omega⟩ := rfl

/-- Evaluation of `singleResidual1D` at the left boundary node `0`. -/
lemma singleResidual1D_zero (M : ℕ) (hM : 4 ≤ M) (lam : ℝ) (f : ℝ → ℝ) (u : Fin M → ℝ) :
    singleResidual1D M hM lam f u ⟨0, by omega⟩ =
      (u ⟨0, by omega⟩ - u ⟨1, by omega⟩) / step1D M - lam * f (u ⟨0, by omega⟩) := by
  simp [singleResidual1D_def]

/-- Evaluation of `singleResidual1D` at the right boundary node `M - 1`. -/
lemma singleResidual1D_last (M : ℕ) (hM : 4 ≤ M) (lam : ℝ) (f : ℝ → ℝ) (u : Fin M → ℝ) :
    singleResidual1D M hM lam f u ⟨M - 1, by omega⟩ =
      (u ⟨M - 1, by omega⟩ - u ⟨M - 2, by omega⟩) / step1D M -
        lam * f (u ⟨M - 1, by omega⟩) := by
  have hne : M - 1 ≠ 0 := by omega
  have hlast : M - 1 + 1 = M := by omega
  simp [singleResidual1D_def, hne, hlast]

/-- Evaluation of `singleResidual1D` at any interior node `0 < i` with `i + 1 < M`. -/
lemma singleResidual1D_interior (M : ℕ) (hM : 4 ≤ M) (lam : ℝ) (f : ℝ → ℝ) (u : Fin M → ℝ)
    {i : Fin M} (hi0 : 0 < (i : ℕ)) (hiM : (i : ℕ) + 1 < M) :
    singleResidual1D M hM lam f u i =
      -(1 / step1D M ^ 2) * u ⟨(i : ℕ) - 1, by omega⟩ +
        (2 / step1D M ^ 2 + 1) * u i -
        (1 / step1D M ^ 2) * u ⟨(i : ℕ) + 1, hiM⟩ := by
  have hne0 : (i : ℕ) ≠ 0 := by omega
  have hneM : (i : ℕ) + 1 ≠ M := by omega
  simp [singleResidual1D_def, hne0, hneM]

private lemma unitIntervalGrid_neg_laplacian_add (M : ℕ) (hM : 4 ≤ M) (u : Fin M → ℝ)
    {α : (unitIntervalGrid M hM).Node} (hα : (unitIntervalGrid M hM).IsInterior α) :
    -(unitIntervalGrid M hM).laplacian (u ∘ node1DEquiv M hM) α +
        (u ∘ node1DEquiv M hM) α =
      -(1 / step1D M ^ 2) * u ⟨(node1DEquiv M hM α : ℕ) - 1, by
          have := (isInterior_unitIntervalGrid_iff M hM α).mp hα; omega⟩ +
        (2 / step1D M ^ 2 + 1) * u (node1DEquiv M hM α) -
        (1 / step1D M ^ 2) * u ⟨(node1DEquiv M hM α : ℕ) + 1,
          ((isInterior_unitIntervalGrid_iff M hM α).mp hα).2⟩ := by
  rw [(unitIntervalGrid M hM).laplacian_of_isInterior _ hα, Fin.sum_univ_one]
  simp only [Function.comp_apply, unitIntervalGrid_step_eq_step1D]
  rw [node1DEquiv_shiftPos, node1DEquiv_shiftNeg]
  have hp : (⟨(α 0 : ℕ) + 1, (hα 0).2⟩ : Fin M) =
      ⟨(node1DEquiv M hM α : ℕ) + 1, ((isInterior_unitIntervalGrid_iff M hM α).mp hα).2⟩ := rfl
  have hn : (⟨(α 0 : ℕ) - 1, Nat.lt_trans (Nat.sub_lt (hα 0).1 Nat.one_pos) (α 0).isLt⟩ : Fin M) =
      ⟨(node1DEquiv M hM α : ℕ) - 1, by
        have := (isInterior_unitIntervalGrid_iff M hM α).mp hα; omega⟩ := rfl
  rw [hp, hn]
  ring

private lemma unitIntervalGrid_normalDeriv_left (M : ℕ) (hM : 4 ≤ M) (u : Fin M → ℝ)
    {α : (unitIntervalGrid M hM).Node} (hα : (unitIntervalGrid M hM).IsSmoothBoundary α)
    (h0 : (α 0 : ℕ) = 0) :
    (unitIntervalGrid M hM).normalDeriv (u ∘ node1DEquiv M hM) α =
      (u ⟨0, by omega⟩ - u ⟨1, by omega⟩) / step1D M := by
  rw [(unitIntervalGrid M hM).normalDeriv_eq_sub_div_step_left _ hα h0]
  simp only [Function.comp_apply, unitIntervalGrid_step_eq_step1D]
  rw [node1DEquiv_shiftPos]
  have hα0 : node1DEquiv M hM α = ⟨0, by omega⟩ := Fin.ext h0
  have hα1 : (⟨(α 0 : ℕ) + 1, (unitIntervalGrid M hM).succ_lt_m_of_eq_zero h0⟩ : Fin M) =
      ⟨1, by omega⟩ := Fin.ext (by dsimp only; omega)
  rw [hα0, hα1]

private lemma unitIntervalGrid_normalDeriv_right (M : ℕ) (hM : 4 ≤ M) (u : Fin M → ℝ)
    {α : (unitIntervalGrid M hM).Node} (hα : (unitIntervalGrid M hM).IsSmoothBoundary α)
    (hlast : (α 0 : ℕ) + 1 = M) :
    (unitIntervalGrid M hM).normalDeriv (u ∘ node1DEquiv M hM) α =
      (u ⟨M - 1, by omega⟩ - u ⟨M - 2, by omega⟩) / step1D M := by
  have hm : (unitIntervalGrid M hM).m 0 = M := unitIntervalGrid_m M hM 0
  have hlast' : (α 0 : ℕ) + 1 = (unitIntervalGrid M hM).m 0 := by omega
  rw [(unitIntervalGrid M hM).normalDeriv_eq_sub_div_step_right _ hα hlast']
  simp only [Function.comp_apply, unitIntervalGrid_step_eq_step1D]
  rw [node1DEquiv_shiftNeg]
  have hαM : node1DEquiv M hM α = ⟨M - 1, by omega⟩ :=
    Fin.ext (by simp only [node1DEquiv_apply]; omega)
  have hαM2 : (⟨(α 0 : ℕ) - 1,
      Nat.lt_trans (Nat.sub_lt ((unitIntervalGrid M hM).pos_of_succ_eq_m hlast') Nat.one_pos)
        (α 0).isLt⟩ : Fin M) = ⟨M - 2, by omega⟩ := Fin.ext (by dsimp only; omega)
  rw [hαM, hαM2]

/-- At every interior node `α` of `unitIntervalGrid M hM`, the 1D residual `singleResidual1D`
equals the discrete elliptic operator `-Δ_h u_h + u_h`. -/
lemma singleResidual1D_eq_neg_laplacian_add_of_isInterior (M : ℕ) (hM : 4 ≤ M) (lam : ℝ)
    (f : ℝ → ℝ) (u : Fin M → ℝ) {α : (unitIntervalGrid M hM).Node}
    (hα : (unitIntervalGrid M hM).IsInterior α) :
    singleResidual1D M hM lam f u (node1DEquiv M hM α) =
      -(unitIntervalGrid M hM).laplacian (u ∘ node1DEquiv M hM) α +
        (u ∘ node1DEquiv M hM) α := by
  obtain ⟨hi0, hiM⟩ := (isInterior_unitIntervalGrid_iff M hM α).mp hα
  rw [singleResidual1D_interior M hM lam f u (i := node1DEquiv M hM α) hi0 hiM,
    unitIntervalGrid_neg_laplacian_add M hM u hα]

/-- At every smooth boundary node `α` of `unitIntervalGrid M hM`, the 1D residual
`singleResidual1D` equals the discrete boundary operator `∇_h^* u_h · n̂ - λ f(u_h)`. -/
lemma singleResidual1D_eq_normalDeriv_sub_of_isSmoothBoundary (M : ℕ) (hM : 4 ≤ M) (lam : ℝ)
    (f : ℝ → ℝ) (u : Fin M → ℝ) {α : (unitIntervalGrid M hM).Node}
    (hα : (unitIntervalGrid M hM).IsSmoothBoundary α) :
    singleResidual1D M hM lam f u (node1DEquiv M hM α) =
      (unitIntervalGrid M hM).normalDeriv (u ∘ node1DEquiv M hM) α -
        lam * f ((u ∘ node1DEquiv M hM) α) := by
  rcases (isSmoothBoundary_unitIntervalGrid_iff M hM α).mp hα with h0 | hlast
  · have hα0 : node1DEquiv M hM α = ⟨0, by omega⟩ := Fin.ext h0
    rw [unitIntervalGrid_normalDeriv_left M hM u hα h0, Function.comp_apply, hα0,
      singleResidual1D_zero]
  · have hαM : node1DEquiv M hM α = ⟨M - 1, by omega⟩ :=
      Fin.ext (by simp only [node1DEquiv_apply]; omega)
    rw [unitIntervalGrid_normalDeriv_right M hM u hα hlast, Function.comp_apply, hαM,
      singleResidual1D_last]

/-- Exact equivalence between the explicit 1D nonlinear algebraic system $F(\vec{u}) = \vec{0}$
and the general $N$-dimensional finite-difference formulation `IsSingleFDSolution` specialized to
`unitIntervalGrid M hM`. -/
theorem singleResidual1D_eq_zero_iff_isSingleFDSolution (M : ℕ) (hM : 4 ≤ M) (lam : ℝ)
    (f : ℝ → ℝ) (u : Fin M → ℝ) :
    singleResidual1D M hM lam f u = 0 ↔
      IsSingleFDSolution (unitIntervalGrid M hM) lam f (u ∘ node1DEquiv M hM) := by
  rw [isSingleFDSolution_iff]
  constructor
  · intro hF
    refine ⟨fun α hα ↦ ?_, fun α hα ↦ ?_⟩
    · rw [← singleResidual1D_eq_neg_laplacian_add_of_isInterior M hM lam f u hα]
      exact congrFun hF (node1DEquiv M hM α)
    · rw [← singleResidual1D_eq_normalDeriv_sub_of_isSmoothBoundary M hM lam f u hα]
      exact congrFun hF (node1DEquiv M hM α)
  · rintro ⟨hint, hbdry⟩
    funext i
    rw [Pi.zero_apply]
    set α : (unitIntervalGrid M hM).Node := (node1DEquiv M hM).symm i
    have hi : node1DEquiv M hM α = i := (node1DEquiv M hM).apply_symm_apply i
    rw [← hi]
    rcases isActive_unitIntervalGrid M hM α with hα | hα
    · rw [singleResidual1D_eq_neg_laplacian_add_of_isInterior M hM lam f u hα]
      exact hint α hα
    · rw [singleResidual1D_eq_normalDeriv_sub_of_isSmoothBoundary M hM lam f u hα]
      exact hbdry α hα

private lemma secondDiff_eq_step_sq_mul_of_interior_eq {M : ℕ} (hM : 4 ≤ M) {u : Fin M → ℝ}
    {i : Fin M} (hi0 : 0 < (i : ℕ)) (hiM : (i : ℕ) + 1 < M)
    (heq : -(1 / step1D M ^ 2) * u ⟨(i : ℕ) - 1, by omega⟩ +
      (2 / step1D M ^ 2 + 1) * u i -
      (1 / step1D M ^ 2) * u ⟨(i : ℕ) + 1, hiM⟩ = 0) :
    u ⟨(i : ℕ) - 1, by omega⟩ - 2 * u i + u ⟨(i : ℕ) + 1, hiM⟩ = step1D M ^ 2 * u i := by
  have hh : step1D M ≠ 0 := step1D_ne_zero hM
  have hmul : step1D M ^ 2 *
      (-(1 / step1D M ^ 2) * u ⟨(i : ℕ) - 1, by omega⟩ +
        (2 / step1D M ^ 2 + 1) * u i -
        (1 / step1D M ^ 2) * u ⟨(i : ℕ) + 1, hiM⟩) = 0 := by
    rw [heq, mul_zero]
  have hsimp :
      step1D M ^ 2 *
        (-(1 / step1D M ^ 2) * u ⟨(i : ℕ) - 1, by omega⟩ +
          (2 / step1D M ^ 2 + 1) * u i -
          (1 / step1D M ^ 2) * u ⟨(i : ℕ) + 1, hiM⟩) =
      -(u ⟨(i : ℕ) - 1, by omega⟩ - 2 * u i + u ⟨(i : ℕ) + 1, hiM⟩) +
        step1D M ^ 2 * u i := by
    field_simp [hh]
    ring
  linarith

private lemma le_max_boundary_of_discrete_convex {M : ℕ} (hM : 4 ≤ M) {u : Fin M → ℝ}
    (hconv : ∀ (i : Fin M) (hi0 : 0 < (i : ℕ)) (hiM : (i : ℕ) + 1 < M),
      0 ≤ u ⟨(i : ℕ) - 1, by omega⟩ - 2 * u i + u ⟨(i : ℕ) + 1, hiM⟩) :
    ∀ i : Fin M, u i ≤ max (u ⟨0, by omega⟩) (u ⟨M - 1, by omega⟩) := by
  classical
  have hne : (Finset.univ : Finset (Fin M)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let m : ℝ := Finset.univ.sup' hne u
  have hle_m : ∀ j : Fin M, u j ≤ m := fun j ↦ Finset.le_sup' u (Finset.mem_univ j)
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' hne u
  have hex : ∃ k : ℕ, ∃ hk : k < M, u ⟨k, hk⟩ = m := ⟨j₀.1, j₀.isLt, hj₀.symm⟩
  let k : ℕ := Nat.find hex
  obtain ⟨hk, huk⟩ := Nat.find_spec hex
  have hbdry : k = 0 ∨ k + 1 = M := by
    by_contra hnot
    push Not at hnot
    have hk0 : 0 < k := Nat.pos_of_ne_zero hnot.1
    have hkM : k + 1 < M := by omega
    have hlt_prev : u ⟨k - 1, by omega⟩ < m := by
      have hne_m : u ⟨k - 1, by omega⟩ ≠ m := fun hprev ↦
        Nat.find_min hex (show k - 1 < k by omega) ⟨by omega, hprev⟩
      exact lt_of_le_of_ne (hle_m ⟨k - 1, by omega⟩) hne_m
    have hle_next : u ⟨k + 1, hkM⟩ ≤ m := hle_m ⟨k + 1, hkM⟩
    have hc := hconv ⟨k, hk⟩ hk0 hkM
    dsimp only at hc
    linarith
  intro i
  rcases hbdry with hk0 | hkM
  · have h0 : u ⟨0, by omega⟩ = m := by
      convert huk using 2
      exact Fin.ext hk0.symm
    exact (hle_m i).trans (h0 ▸ le_max_left _ _)
  · have hlast : u ⟨M - 1, by omega⟩ = m := by
      convert huk using 2
      exact Fin.ext (by dsimp only; omega)
    exact (hle_m i).trans (hlast ▸ le_max_right _ _)

/-- Every solution of `singleResidual1D M hM lam f u = 0` satisfies the exact discrete second
difference identity $u_{i-1} - 2 u_i + u_{i+1} = h^2 u_i$ at each interior node $i$. -/
theorem singleResidual1D_secondDiff_eq {M : ℕ} (hM : 4 ≤ M) {lam : ℝ} {f : ℝ → ℝ}
    {u : Fin M → ℝ} (hu : singleResidual1D M hM lam f u = 0)
    {i : Fin M} (hi0 : 0 < (i : ℕ)) (hiM : (i : ℕ) + 1 < M) :
    u ⟨(i : ℕ) - 1, by omega⟩ - 2 * u i + u ⟨(i : ℕ) + 1, hiM⟩ = step1D M ^ 2 * u i := by
  have hi := congrFun hu i
  rw [Pi.zero_apply, singleResidual1D_interior M hM lam f u hi0 hiM] at hi
  exact secondDiff_eq_step_sq_mul_of_interior_eq hM hi0 hiM hi

/-- Every solution of `singleResidual1D M hM lam f u = 0` is discrete convex (concave up) at every
interior node `i` where `0 ≤ u i`: $u_{i-1} - 2 u_i + u_{i+1} \ge 0$ and
$u_i \le (u_{i-1} + u_{i+1}) / 2$. -/
theorem singleResidual1D_discrete_convex {M : ℕ} (hM : 4 ≤ M) {lam : ℝ} {f : ℝ → ℝ}
    {u : Fin M → ℝ} (hu : singleResidual1D M hM lam f u = 0)
    {i : Fin M} (hi0 : 0 < (i : ℕ)) (hiM : (i : ℕ) + 1 < M) (hnonneg : 0 ≤ u i) :
    0 ≤ u ⟨(i : ℕ) - 1, by omega⟩ - 2 * u i + u ⟨(i : ℕ) + 1, hiM⟩ ∧
      u i ≤ (u ⟨(i : ℕ) - 1, by omega⟩ + u ⟨(i : ℕ) + 1, hiM⟩) / 2 := by
  have heq := singleResidual1D_secondDiff_eq hM hu hi0 hiM
  have hsq : 0 ≤ step1D M ^ 2 * u i := mul_nonneg (sq_nonneg _) hnonneg
  exact ⟨by linarith, by linarith⟩

/-- Every nonnegative solution of `singleResidual1D M hM lam f u = 0` attains its maximum on the
boundary `{0, M - 1}`. -/
theorem singleResidual1D_le_max_boundary {M : ℕ} (hM : 4 ≤ M) {lam : ℝ} {f : ℝ → ℝ}
    {u : Fin M → ℝ} (hu : singleResidual1D M hM lam f u = 0) (hnonneg : ∀ j, 0 ≤ u j)
    (i : Fin M) :
    u i ≤ max (u ⟨0, by omega⟩) (u ⟨M - 1, by omega⟩) :=
  le_max_boundary_of_discrete_convex hM
    (fun j hj0 hjM ↦ (singleResidual1D_discrete_convex hM hu hj0 hjM (hnonneg j)).1) i

end SingleEquation1D

section CoupledSystem1D

/-- Concatenation of two vectors `u, v : Fin M → ℝ` into a vector `Fin (2 * M) → ℝ`, placing `u`
in indices `0, ..., M - 1` and `v` in indices `M, ..., 2 * M - 1`. -/
def concatVec {M : ℕ} (u v : Fin M → ℝ) (i : Fin (2 * M)) : ℝ :=
  if h : (i : ℕ) < M then u ⟨(i : ℕ), h⟩ else v ⟨(i : ℕ) - M, by omega⟩

lemma concatVec_def {M : ℕ} (u v : Fin M → ℝ) (i : Fin (2 * M)) :
    concatVec u v i =
      if h : (i : ℕ) < M then u ⟨(i : ℕ), h⟩ else v ⟨(i : ℕ) - M, by omega⟩ := rfl

/-- Evaluation of `concatVec u v` on the lower half `i < M`. -/
lemma concatVec_of_lt {M : ℕ} (u v : Fin M → ℝ) {i : Fin (2 * M)} (hi : (i : ℕ) < M) :
    concatVec u v i = u ⟨(i : ℕ), hi⟩ := by
  simp [concatVec_def, hi]

/-- Evaluation of `concatVec u v` on the upper half `M ≤ i`. -/
lemma concatVec_of_ge {M : ℕ} (u v : Fin M → ℝ) {i : Fin (2 * M)} (hi : M ≤ (i : ℕ)) :
    concatVec u v i = v ⟨(i : ℕ) - M, by omega⟩ := by
  have hnot : ¬ (i : ℕ) < M := by omega
  simp [concatVec_def, hnot]

/-- Left-half projection extracting the first `M` components of `w : Fin (2 * M) → ℝ`. -/
def leftHalf {M : ℕ} (w : Fin (2 * M) → ℝ) (i : Fin M) : ℝ :=
  w ⟨(i : ℕ), by omega⟩

lemma leftHalf_def {M : ℕ} (w : Fin (2 * M) → ℝ) (i : Fin M) :
    leftHalf w i = w ⟨(i : ℕ), by omega⟩ := rfl

/-- Right-half projection extracting the last `M` components of `w : Fin (2 * M) → ℝ`. -/
def rightHalf {M : ℕ} (w : Fin (2 * M) → ℝ) (i : Fin M) : ℝ :=
  w ⟨(i : ℕ) + M, by omega⟩

lemma rightHalf_def {M : ℕ} (w : Fin (2 * M) → ℝ) (i : Fin M) :
    rightHalf w i = w ⟨(i : ℕ) + M, by omega⟩ := rfl

@[simp, grind =]
lemma leftHalf_concatVec {M : ℕ} (u v : Fin M → ℝ) :
    leftHalf (concatVec u v) = u := by
  funext i
  rw [leftHalf_def, concatVec_of_lt u v i.isLt]

@[simp, grind =]
lemma rightHalf_concatVec {M : ℕ} (u v : Fin M → ℝ) :
    rightHalf (concatVec u v) = v := by
  funext i
  rw [rightHalf_def, concatVec_of_ge u v (by simp)]
  congr 1
  exact Fin.ext (by simp)

@[simp, grind =]
lemma concatVec_leftHalf_rightHalf {M : ℕ} (w : Fin (2 * M) → ℝ) :
    concatVec (leftHalf w) (rightHalf w) = w := by
  funext i
  by_cases hi : (i : ℕ) < M
  · rw [concatVec_of_lt _ _ hi, leftHalf_def]
  · rw [concatVec_of_ge _ _ (by omega), rightHalf_def]
    congr 1
    exact Fin.ext (by dsimp only; omega)

/-- A concatenated vector vanishes if and only if both halves vanish. -/
lemma concatVec_eq_zero_iff {M : ℕ} (u v : Fin M → ℝ) :
    concatVec u v = 0 ↔ u = 0 ∧ v = 0 := by
  constructor
  · intro h
    constructor
    · rw [← leftHalf_concatVec u v, h]
      rfl
    · rw [← rightHalf_concatVec u v, h]
      rfl
  · rintro ⟨rfl, rfl⟩
    funext i
    rw [concatVec_def, Pi.zero_apply]
    split_ifs <;> rfl

/-- Canonical equivalence `(Fin M → ℝ) × (Fin M → ℝ) ≃ (Fin (2 * M) → ℝ)` given by vector
concatenation and half projections. -/
def concatEquiv (M : ℕ) : (Fin M → ℝ) × (Fin M → ℝ) ≃ (Fin (2 * M) → ℝ) where
  toFun p := concatVec p.1 p.2
  invFun w := (leftHalf w, rightHalf w)
  left_inv p := Prod.ext (leftHalf_concatVec p.1 p.2) (rightHalf_concatVec p.1 p.2)
  right_inv w := concatVec_leftHalf_rightHalf w

@[simp, grind =]
lemma concatEquiv_apply (M : ℕ) (p : (Fin M → ℝ) × (Fin M → ℝ)) :
    concatEquiv M p = concatVec p.1 p.2 := rfl

@[simp, grind =]
lemma concatEquiv_symm_apply (M : ℕ) (w : Fin (2 * M) → ℝ) :
    (concatEquiv M).symm w = (leftHalf w, rightHalf w) := rfl

/-- Explicit 1D coupled-system finite-difference residual map
$F : \mathbb{R}^{2M} \to \mathbb{R}^{2M}$ on $(0, 1)$ with step size $h = 1 / (M - 1)$, where
`u = leftHalf w` and `v = rightHalf w`:
* $F_0(w) = (u_0 - u_1) / h - \lambda f(v_0)$,
* $F_i(w) = -(1 / h^2) u_{i-1} + (2 / h^2 + 1) u_i - (1 / h^2) u_{i+1}$ for $0 < i < M - 1$,
* $F_{M-1}(w) = (u_{M-1} - u_{M-2}) / h - \lambda f(v_{M-1})$,
* $F_M(w) = (v_0 - v_1) / h - \lambda g(u_0)$,
* $F_i(w) = -(1 / h^2) v_{i-1-M} + (2 / h^2 + 1) v_{i-M} - (1 / h^2) v_{i+1-M}$ for
  $M < i < 2M - 1$,
* $F_{2M-1}(w) = (v_{M-1} - v_{M-2}) / h - \lambda g(u_{M-1})$. -/
noncomputable def coupledResidual1D (M : ℕ) (hM : 4 ≤ M) (lam : ℝ) (f g : ℝ → ℝ)
    (w : Fin (2 * M) → ℝ) (i : Fin (2 * M)) : ℝ :=
  let u := leftHalf w
  let v := rightHalf w
  let h := step1D M
  if h0 : (i : ℕ) = 0 then
    (u ⟨0, by omega⟩ - u ⟨1, by omega⟩) / h - lam * f (v ⟨0, by omega⟩)
  else if hlt : (i : ℕ) + 1 < M then
    -(1 / h ^ 2) * u ⟨(i : ℕ) - 1, by omega⟩ +
      (2 / h ^ 2 + 1) * u ⟨(i : ℕ), by omega⟩ -
      (1 / h ^ 2) * u ⟨(i : ℕ) + 1, hlt⟩
  else if hM1 : (i : ℕ) + 1 = M then
    (u ⟨M - 1, by omega⟩ - u ⟨M - 2, by omega⟩) / h - lam * f (v ⟨M - 1, by omega⟩)
  else if hM0 : (i : ℕ) = M then
    (v ⟨0, by omega⟩ - v ⟨1, by omega⟩) / h - lam * g (u ⟨0, by omega⟩)
  else if hlt2 : (i : ℕ) + 1 < 2 * M then
    -(1 / h ^ 2) * v ⟨(i : ℕ) - 1 - M, by omega⟩ +
      (2 / h ^ 2 + 1) * v ⟨(i : ℕ) - M, by omega⟩ -
      (1 / h ^ 2) * v ⟨(i : ℕ) + 1 - M, by omega⟩
  else
    (v ⟨M - 1, by omega⟩ - v ⟨M - 2, by omega⟩) / h - lam * g (u ⟨M - 1, by omega⟩)

lemma coupledResidual1D_def (M : ℕ) (hM : 4 ≤ M) (lam : ℝ) (f g : ℝ → ℝ)
    (w : Fin (2 * M) → ℝ) (i : Fin (2 * M)) :
    coupledResidual1D M hM lam f g w i =
      let u := leftHalf w
      let v := rightHalf w
      let h := step1D M
      if h0 : (i : ℕ) = 0 then
        (u ⟨0, by omega⟩ - u ⟨1, by omega⟩) / h - lam * f (v ⟨0, by omega⟩)
      else if hlt : (i : ℕ) + 1 < M then
        -(1 / h ^ 2) * u ⟨(i : ℕ) - 1, by omega⟩ +
          (2 / h ^ 2 + 1) * u ⟨(i : ℕ), by omega⟩ -
          (1 / h ^ 2) * u ⟨(i : ℕ) + 1, hlt⟩
      else if hM1 : (i : ℕ) + 1 = M then
        (u ⟨M - 1, by omega⟩ - u ⟨M - 2, by omega⟩) / h - lam * f (v ⟨M - 1, by omega⟩)
      else if hM0 : (i : ℕ) = M then
        (v ⟨0, by omega⟩ - v ⟨1, by omega⟩) / h - lam * g (u ⟨0, by omega⟩)
      else if hlt2 : (i : ℕ) + 1 < 2 * M then
        -(1 / h ^ 2) * v ⟨(i : ℕ) - 1 - M, by omega⟩ +
          (2 / h ^ 2 + 1) * v ⟨(i : ℕ) - M, by omega⟩ -
          (1 / h ^ 2) * v ⟨(i : ℕ) + 1 - M, by omega⟩
      else
        (v ⟨M - 1, by omega⟩ - v ⟨M - 2, by omega⟩) / h - lam * g (u ⟨M - 1, by omega⟩) := rfl

/-- Evaluation of `coupledResidual1D` at index `0` (left boundary condition for `u`). -/
lemma coupledResidual1D_zero (M : ℕ) (hM : 4 ≤ M) (lam : ℝ) (f g : ℝ → ℝ)
    (w : Fin (2 * M) → ℝ) :
    coupledResidual1D M hM lam f g w ⟨0, by omega⟩ =
      (leftHalf w ⟨0, by omega⟩ - leftHalf w ⟨1, by omega⟩) / step1D M -
        lam * f (rightHalf w ⟨0, by omega⟩) := by
  simp [coupledResidual1D_def]

/-- Evaluation of `coupledResidual1D` at an interior index `0 < i` with `i + 1 < M` of the first
component `u`. -/
lemma coupledResidual1D_left_interior (M : ℕ) (hM : 4 ≤ M) (lam : ℝ) (f g : ℝ → ℝ)
    (w : Fin (2 * M) → ℝ) {i : Fin (2 * M)} (hi0 : 0 < (i : ℕ)) (hiM : (i : ℕ) + 1 < M) :
    coupledResidual1D M hM lam f g w i =
      -(1 / step1D M ^ 2) * leftHalf w ⟨(i : ℕ) - 1, by omega⟩ +
        (2 / step1D M ^ 2 + 1) * leftHalf w ⟨(i : ℕ), by omega⟩ -
        (1 / step1D M ^ 2) * leftHalf w ⟨(i : ℕ) + 1, hiM⟩ := by
  have hne0 : (i : ℕ) ≠ 0 := by omega
  simp [coupledResidual1D_def, hne0, hiM]

/-- Evaluation of `coupledResidual1D` at index `M - 1` (right boundary condition for `u`). -/
lemma coupledResidual1D_left_last (M : ℕ) (hM : 4 ≤ M) (lam : ℝ) (f g : ℝ → ℝ)
    (w : Fin (2 * M) → ℝ) :
    coupledResidual1D M hM lam f g w ⟨M - 1, by omega⟩ =
      (leftHalf w ⟨M - 1, by omega⟩ - leftHalf w ⟨M - 2, by omega⟩) / step1D M -
        lam * f (rightHalf w ⟨M - 1, by omega⟩) := by
  have h1 : M - 1 ≠ 0 := by omega
  have h3 : M - 1 + 1 = M := by omega
  simp [coupledResidual1D_def, h1, h3]

/-- Evaluation of `coupledResidual1D` at index `M` (left boundary condition for `v`). -/
lemma coupledResidual1D_mid (M : ℕ) (hM : 4 ≤ M) (lam : ℝ) (f g : ℝ → ℝ)
    (w : Fin (2 * M) → ℝ) :
    coupledResidual1D M hM lam f g w ⟨M, by omega⟩ =
      (rightHalf w ⟨0, by omega⟩ - rightHalf w ⟨1, by omega⟩) / step1D M -
        lam * g (leftHalf w ⟨0, by omega⟩) := by
  have h1 : M ≠ 0 := by omega
  have h2 : ¬ M + 1 < M := by omega
  simp [coupledResidual1D_def, h1, h2]

/-- Evaluation of `coupledResidual1D` at an interior index `M < i` with `i + 1 < 2 * M` of the
second component `v`. -/
lemma coupledResidual1D_right_interior (M : ℕ) (hM : 4 ≤ M) (lam : ℝ) (f g : ℝ → ℝ)
    (w : Fin (2 * M) → ℝ) {i : Fin (2 * M)} (hiM : M < (i : ℕ)) (hi2M : (i : ℕ) + 1 < 2 * M) :
    coupledResidual1D M hM lam f g w i =
      -(1 / step1D M ^ 2) * rightHalf w ⟨(i : ℕ) - 1 - M, by omega⟩ +
        (2 / step1D M ^ 2 + 1) * rightHalf w ⟨(i : ℕ) - M, by omega⟩ -
        (1 / step1D M ^ 2) * rightHalf w ⟨(i : ℕ) + 1 - M, by omega⟩ := by
  have h1 : (i : ℕ) ≠ 0 := by omega
  have h2 : ¬ (i : ℕ) + 1 < M := by omega
  have h3 : (i : ℕ) + 1 ≠ M := by omega
  have h4 : (i : ℕ) ≠ M := by omega
  simp [coupledResidual1D_def, h1, h2, h3, h4, hi2M]

/-- Evaluation of `coupledResidual1D` at index `2 * M - 1` (right boundary condition for `v`). -/
lemma coupledResidual1D_last (M : ℕ) (hM : 4 ≤ M) (lam : ℝ) (f g : ℝ → ℝ)
    (w : Fin (2 * M) → ℝ) :
    coupledResidual1D M hM lam f g w ⟨2 * M - 1, by omega⟩ =
      (rightHalf w ⟨M - 1, by omega⟩ - rightHalf w ⟨M - 2, by omega⟩) / step1D M -
        lam * g (leftHalf w ⟨M - 1, by omega⟩) := by
  have h1 : 2 * M - 1 ≠ 0 := by omega
  have h2 : ¬ 2 * M - 1 + 1 < M := by omega
  have h3 : 2 * M - 1 + 1 ≠ M := by omega
  have h4 : 2 * M - 1 ≠ M := by omega
  have h5 : ¬ 2 * M - 1 + 1 < 2 * M := by omega
  simp [coupledResidual1D_def, h1, h2, h3, h4, h5]

private lemma coupledResidual1D_left_of_isInterior (M : ℕ) (hM : 4 ≤ M) (lam : ℝ)
    (f g : ℝ → ℝ) (u v : Fin M → ℝ) {α : (unitIntervalGrid M hM).Node}
    (hα : (unitIntervalGrid M hM).IsInterior α) :
    coupledResidual1D M hM lam f g (concatVec u v)
        ⟨(node1DEquiv M hM α : ℕ), by omega⟩ =
      -(unitIntervalGrid M hM).laplacian (u ∘ node1DEquiv M hM) α +
        (u ∘ node1DEquiv M hM) α := by
  obtain ⟨hi0, hiM⟩ := (isInterior_unitIntervalGrid_iff M hM α).mp hα
  rw [coupledResidual1D_left_interior M hM lam f g (concatVec u v) hi0 hiM,
    leftHalf_concatVec, unitIntervalGrid_neg_laplacian_add M hM u hα]

private lemma coupledResidual1D_left_of_isSmoothBoundary (M : ℕ) (hM : 4 ≤ M) (lam : ℝ)
    (f g : ℝ → ℝ) (u v : Fin M → ℝ) {α : (unitIntervalGrid M hM).Node}
    (hα : (unitIntervalGrid M hM).IsSmoothBoundary α) :
    coupledResidual1D M hM lam f g (concatVec u v)
        ⟨(node1DEquiv M hM α : ℕ), by omega⟩ =
      (unitIntervalGrid M hM).normalDeriv (u ∘ node1DEquiv M hM) α -
        lam * f ((v ∘ node1DEquiv M hM) α) := by
  rcases (isSmoothBoundary_unitIntervalGrid_iff M hM α).mp hα with h0 | hlast
  · have hα0 : node1DEquiv M hM α = ⟨0, by omega⟩ := Fin.ext h0
    have hidx : (⟨(node1DEquiv M hM α : ℕ), by omega⟩ : Fin (2 * M)) = ⟨0, by omega⟩ :=
      Fin.ext h0
    rw [hidx, coupledResidual1D_zero, leftHalf_concatVec, rightHalf_concatVec,
      unitIntervalGrid_normalDeriv_left M hM u hα h0, Function.comp_apply, hα0]
  · have hαM : node1DEquiv M hM α = ⟨M - 1, by omega⟩ :=
      Fin.ext (by simp only [node1DEquiv_apply]; omega)
    have hidx : (⟨(node1DEquiv M hM α : ℕ), by omega⟩ : Fin (2 * M)) = ⟨M - 1, by omega⟩ :=
      Fin.ext (by simp only [node1DEquiv_apply]; omega)
    rw [hidx, coupledResidual1D_left_last, leftHalf_concatVec, rightHalf_concatVec,
      unitIntervalGrid_normalDeriv_right M hM u hα hlast, Function.comp_apply, hαM]

private lemma coupledResidual1D_right_of_isInterior (M : ℕ) (hM : 4 ≤ M) (lam : ℝ)
    (f g : ℝ → ℝ) (u v : Fin M → ℝ) {α : (unitIntervalGrid M hM).Node}
    (hα : (unitIntervalGrid M hM).IsInterior α) :
    coupledResidual1D M hM lam f g (concatVec u v)
        ⟨(node1DEquiv M hM α : ℕ) + M, by omega⟩ =
      -(unitIntervalGrid M hM).laplacian (v ∘ node1DEquiv M hM) α +
        (v ∘ node1DEquiv M hM) α := by
  obtain ⟨hi0, hiM⟩ := (isInterior_unitIntervalGrid_iff M hM α).mp hα
  have hval : (node1DEquiv M hM α : ℕ) = (α 0 : ℕ) := rfl
  rw [coupledResidual1D_right_interior M hM lam f g (concatVec u v)
      (by dsimp only; omega) (by dsimp only; omega),
    rightHalf_concatVec, unitIntervalGrid_neg_laplacian_add M hM v hα]
  have h1 : (⟨(node1DEquiv M hM α : ℕ) + M - 1 - M, by omega⟩ : Fin M) =
      ⟨(node1DEquiv M hM α : ℕ) - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
  have h2 : (⟨(node1DEquiv M hM α : ℕ) + M - M, by omega⟩ : Fin M) = node1DEquiv M hM α :=
    Fin.ext (by dsimp only; omega)
  have h3 : (⟨(node1DEquiv M hM α : ℕ) + M + 1 - M, by omega⟩ : Fin M) =
      ⟨(node1DEquiv M hM α : ℕ) + 1, hiM⟩ := Fin.ext (by dsimp only; omega)
  rw [h1, h2, h3]

private lemma coupledResidual1D_right_of_isSmoothBoundary (M : ℕ) (hM : 4 ≤ M) (lam : ℝ)
    (f g : ℝ → ℝ) (u v : Fin M → ℝ) {α : (unitIntervalGrid M hM).Node}
    (hα : (unitIntervalGrid M hM).IsSmoothBoundary α) :
    coupledResidual1D M hM lam f g (concatVec u v)
        ⟨(node1DEquiv M hM α : ℕ) + M, by omega⟩ =
      (unitIntervalGrid M hM).normalDeriv (v ∘ node1DEquiv M hM) α -
        lam * g ((u ∘ node1DEquiv M hM) α) := by
  rcases (isSmoothBoundary_unitIntervalGrid_iff M hM α).mp hα with h0 | hlast
  · have hα0 : node1DEquiv M hM α = ⟨0, by omega⟩ := Fin.ext h0
    have hidx : (⟨(node1DEquiv M hM α : ℕ) + M, by omega⟩ : Fin (2 * M)) = ⟨M, by omega⟩ :=
      Fin.ext (by simp only [node1DEquiv_apply]; omega)
    rw [hidx, coupledResidual1D_mid, leftHalf_concatVec, rightHalf_concatVec,
      unitIntervalGrid_normalDeriv_left M hM v hα h0, Function.comp_apply, hα0]
  · have hαM : node1DEquiv M hM α = ⟨M - 1, by omega⟩ :=
      Fin.ext (by simp only [node1DEquiv_apply]; omega)
    have hidx : (⟨(node1DEquiv M hM α : ℕ) + M, by omega⟩ : Fin (2 * M)) =
        ⟨2 * M - 1, by omega⟩ := Fin.ext (by simp only [node1DEquiv_apply]; omega)
    rw [hidx, coupledResidual1D_last, leftHalf_concatVec, rightHalf_concatVec,
      unitIntervalGrid_normalDeriv_right M hM v hα hlast, Function.comp_apply, hαM]

/-- Exact equivalence between the explicit 1D coupled nonlinear algebraic system
$F(\vec{w}) = \vec{0}$ on $\mathbb{R}^{2M}$ (with $\vec{w} = \mathrm{concatVec}(u, v)$) and the
general $N$-dimensional finite-difference formulation `IsCoupledFDSolution` specialized to
`unitIntervalGrid M hM`. -/
theorem coupledResidual1D_eq_zero_iff_isCoupledFDSolution (M : ℕ) (hM : 4 ≤ M) (lam : ℝ)
    (f g : ℝ → ℝ) (u v : Fin M → ℝ) :
    coupledResidual1D M hM lam f g (concatVec u v) = 0 ↔
      IsCoupledFDSolution (unitIntervalGrid M hM) lam f g
        (u ∘ node1DEquiv M hM) (v ∘ node1DEquiv M hM) := by
  rw [isCoupledFDSolution_iff]
  constructor
  · intro hF
    refine ⟨fun α hα ↦ ?_, fun α hα ↦ ?_, fun α hα ↦ ?_, fun α hα ↦ ?_⟩
    · rw [← coupledResidual1D_left_of_isInterior M hM lam f g u v hα]
      exact congrFun hF ⟨(node1DEquiv M hM α : ℕ), by omega⟩
    · rw [← coupledResidual1D_right_of_isInterior M hM lam f g u v hα]
      exact congrFun hF ⟨(node1DEquiv M hM α : ℕ) + M, by omega⟩
    · rw [← coupledResidual1D_left_of_isSmoothBoundary M hM lam f g u v hα]
      exact congrFun hF ⟨(node1DEquiv M hM α : ℕ), by omega⟩
    · rw [← coupledResidual1D_right_of_isSmoothBoundary M hM lam f g u v hα]
      exact congrFun hF ⟨(node1DEquiv M hM α : ℕ) + M, by omega⟩
  · rintro ⟨hintU, hintV, hbdryU, hbdryV⟩
    funext i
    rw [Pi.zero_apply]
    by_cases hi : (i : ℕ) < M
    · set α : (unitIntervalGrid M hM).Node := (node1DEquiv M hM).symm ⟨(i : ℕ), hi⟩
      have hidx : (⟨(node1DEquiv M hM α : ℕ), by omega⟩ : Fin (2 * M)) = i :=
        Fin.ext (by simp [α])
      rw [← hidx]
      rcases isActive_unitIntervalGrid M hM α with hα | hα
      · rw [coupledResidual1D_left_of_isInterior M hM lam f g u v hα]
        exact hintU α hα
      · rw [coupledResidual1D_left_of_isSmoothBoundary M hM lam f g u v hα]
        exact hbdryU α hα
    · set α : (unitIntervalGrid M hM).Node := (node1DEquiv M hM).symm ⟨(i : ℕ) - M, by omega⟩
      have hidx : (⟨(node1DEquiv M hM α : ℕ) + M, by omega⟩ : Fin (2 * M)) = i :=
        Fin.ext (by simp only [α, node1DEquiv_apply, node1DEquiv_symm_apply]; omega)
      rw [← hidx]
      rcases isActive_unitIntervalGrid M hM α with hα | hα
      · rw [coupledResidual1D_right_of_isInterior M hM lam f g u v hα]
        exact hintV α hα
      · rw [coupledResidual1D_right_of_isSmoothBoundary M hM lam f g u v hα]
        exact hbdryV α hα

/-- On the diagonal `concatVec u u` of a symmetric coupled system (`g = f`), the 1D coupled
residual splits identically as the concatenation of two copies of `singleResidual1D`. -/
theorem coupledResidual1D_concatVec_self (M : ℕ) (hM : 4 ≤ M) (lam : ℝ) (f : ℝ → ℝ)
    (u : Fin M → ℝ) :
    coupledResidual1D M hM lam f f (concatVec u u) =
      concatVec (singleResidual1D M hM lam f u) (singleResidual1D M hM lam f u) := by
  funext i
  by_cases hi : (i : ℕ) < M
  · rw [concatVec_of_lt _ _ hi]
    set α : (unitIntervalGrid M hM).Node := (node1DEquiv M hM).symm ⟨(i : ℕ), hi⟩
    have hαi : node1DEquiv M hM α = ⟨(i : ℕ), hi⟩ := (node1DEquiv M hM).apply_symm_apply _
    have hidx : (⟨(node1DEquiv M hM α : ℕ), by omega⟩ : Fin (2 * M)) = i :=
      Fin.ext (by simp [α])
    rw [← hαi, ← hidx]
    rcases isActive_unitIntervalGrid M hM α with hα | hα
    · rw [coupledResidual1D_left_of_isInterior M hM lam f f u u hα,
        singleResidual1D_eq_neg_laplacian_add_of_isInterior M hM lam f u hα]
    · rw [coupledResidual1D_left_of_isSmoothBoundary M hM lam f f u u hα,
        singleResidual1D_eq_normalDeriv_sub_of_isSmoothBoundary M hM lam f u hα]
  · rw [concatVec_of_ge _ _ (by omega)]
    set α : (unitIntervalGrid M hM).Node := (node1DEquiv M hM).symm ⟨(i : ℕ) - M, by omega⟩
    have hαi : node1DEquiv M hM α = ⟨(i : ℕ) - M, by omega⟩ :=
      (node1DEquiv M hM).apply_symm_apply _
    have hidx : (⟨(node1DEquiv M hM α : ℕ) + M, by omega⟩ : Fin (2 * M)) = i :=
      Fin.ext (by simp only [α, node1DEquiv_apply, node1DEquiv_symm_apply]; omega)
    rw [← hαi, ← hidx]
    rcases isActive_unitIntervalGrid M hM α with hα | hα
    · rw [coupledResidual1D_right_of_isInterior M hM lam f f u u hα,
        singleResidual1D_eq_neg_laplacian_add_of_isInterior M hM lam f u hα]
    · rw [coupledResidual1D_right_of_isSmoothBoundary M hM lam f f u u hα,
        singleResidual1D_eq_normalDeriv_sub_of_isSmoothBoundary M hM lam f u hα]

/-- Symmetric-system diagonal preservation: when `g = f`, a diagonal vector `concatVec u u` solves
`coupledResidual1D M hM lam f f (concatVec u u) = 0` if and only if `u` solves
`singleResidual1D M hM lam f u = 0`. -/
theorem coupledResidual1D_concatVec_self_eq_zero_iff (M : ℕ) (hM : 4 ≤ M) (lam : ℝ) (f : ℝ → ℝ)
    (u : Fin M → ℝ) :
    coupledResidual1D M hM lam f f (concatVec u u) = 0 ↔
      singleResidual1D M hM lam f u = 0 := by
  rw [coupledResidual1D_concatVec_self, concatVec_eq_zero_iff, and_self]

/-- Discrete convexity of the first component `u = leftHalf w` of any solution to
`coupledResidual1D M hM lam f g w = 0` at every interior node where `0 ≤ leftHalf w i`. -/
theorem coupledResidual1D_discrete_convex_left {M : ℕ} (hM : 4 ≤ M) {lam : ℝ} {f g : ℝ → ℝ}
    {w : Fin (2 * M) → ℝ} (hw : coupledResidual1D M hM lam f g w = 0)
    {i : Fin M} (hi0 : 0 < (i : ℕ)) (hiM : (i : ℕ) + 1 < M) (hnonneg : 0 ≤ leftHalf w i) :
    0 ≤ leftHalf w ⟨(i : ℕ) - 1, by omega⟩ - 2 * leftHalf w i +
        leftHalf w ⟨(i : ℕ) + 1, hiM⟩ := by
  have hi := congrFun hw ⟨(i : ℕ), by omega⟩
  rw [Pi.zero_apply, coupledResidual1D_left_interior M hM lam f g w hi0 hiM] at hi
  have heq := secondDiff_eq_step_sq_mul_of_interior_eq hM hi0 hiM hi
  have hsq : 0 ≤ step1D M ^ 2 * leftHalf w i := mul_nonneg (sq_nonneg _) hnonneg
  linarith

/-- Discrete convexity of the second component `v = rightHalf w` of any solution to
`coupledResidual1D M hM lam f g w = 0` at every interior node where `0 ≤ rightHalf w i`. -/
theorem coupledResidual1D_discrete_convex_right {M : ℕ} (hM : 4 ≤ M) {lam : ℝ} {f g : ℝ → ℝ}
    {w : Fin (2 * M) → ℝ} (hw : coupledResidual1D M hM lam f g w = 0)
    {i : Fin M} (hi0 : 0 < (i : ℕ)) (hiM : (i : ℕ) + 1 < M) (hnonneg : 0 ≤ rightHalf w i) :
    0 ≤ rightHalf w ⟨(i : ℕ) - 1, by omega⟩ - 2 * rightHalf w i +
        rightHalf w ⟨(i : ℕ) + 1, hiM⟩ := by
  have hi := congrFun hw ⟨(i : ℕ) + M, by omega⟩
  rw [Pi.zero_apply, coupledResidual1D_right_interior M hM lam f g w
    (by dsimp only; omega) (by dsimp only; omega)] at hi
  have h1 : (⟨(i : ℕ) + M - 1 - M, by omega⟩ : Fin M) = ⟨(i : ℕ) - 1, by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  have h2 : (⟨(i : ℕ) + M - M, by omega⟩ : Fin M) = i :=
    Fin.ext (by dsimp only; omega)
  have h3 : (⟨(i : ℕ) + M + 1 - M, by omega⟩ : Fin M) = ⟨(i : ℕ) + 1, hiM⟩ :=
    Fin.ext (by dsimp only; omega)
  rw [h1, h2, h3] at hi
  have heq := secondDiff_eq_step_sq_mul_of_interior_eq hM hi0 hiM hi
  have hsq : 0 ≤ step1D M ^ 2 * rightHalf w i := mul_nonneg (sq_nonneg _) hnonneg
  linarith

/-- For any solution of `coupledResidual1D M hM lam f g w = 0` whose first component
`u = leftHalf w` is nonnegative, `leftHalf w` attains its maximum on `{0, M - 1}`. -/
theorem coupledResidual1D_le_max_boundary_left {M : ℕ} (hM : 4 ≤ M) {lam : ℝ} {f g : ℝ → ℝ}
    {w : Fin (2 * M) → ℝ} (hw : coupledResidual1D M hM lam f g w = 0)
    (hnonneg : ∀ j, 0 ≤ leftHalf w j) (i : Fin M) :
    leftHalf w i ≤ max (leftHalf w ⟨0, by omega⟩) (leftHalf w ⟨M - 1, by omega⟩) :=
  le_max_boundary_of_discrete_convex hM
    (fun j hj0 hjM ↦ coupledResidual1D_discrete_convex_left hM hw hj0 hjM (hnonneg j)) i

/-- For any solution of `coupledResidual1D M hM lam f g w = 0` whose second component
`v = rightHalf w` is nonnegative, `rightHalf w` attains its maximum on `{0, M - 1}`. -/
theorem coupledResidual1D_le_max_boundary_right {M : ℕ} (hM : 4 ≤ M) {lam : ℝ} {f g : ℝ → ℝ}
    {w : Fin (2 * M) → ℝ} (hw : coupledResidual1D M hM lam f g w = 0)
    (hnonneg : ∀ j, 0 ≤ rightHalf w j) (i : Fin M) :
    rightHalf w i ≤ max (rightHalf w ⟨0, by omega⟩) (rightHalf w ⟨M - 1, by omega⟩) :=
  le_max_boundary_of_discrete_convex hM
    (fun j hj0 hjM ↦ coupledResidual1D_discrete_convex_right hM hw hj0 hjM (hnonneg j)) i

end CoupledSystem1D

section BenchmarkNonlinearities

/-- The coupled-system principal eigenvalue equals the first 1D Steklov eigenvalue divided by
$\sqrt{f'(0) g'(0)}$. -/
theorem systemPrincipalEig_eq_steklovEig1D_div_sqrt (fp0 gp0 : ℝ) :
    systemPrincipalEig fp0 gp0 = steklovEig1D / Real.sqrt (fp0 * gp0) := by
  rw [systemPrincipalEig_def, steklovEig1D_def]

/-- When $f'(0) = g'(0) > 0$, the coupled-system principal eigenvalue coincides with the
single-equation principal eigenvalue. -/
theorem systemPrincipalEig_self {fp0 : ℝ} (hfp : 0 < fp0) :
    systemPrincipalEig fp0 fp0 = singlePrincipalEig fp0 := by
  rw [systemPrincipalEig_eq_steklovEig1D_div_sqrt, singlePrincipalEig_def,
    Real.sqrt_mul_self hfp.le]

private lemma one_add_steklovEig1D_sq_div_two_mul_tanh :
    ((1 + steklovEig1D ^ 2) / 2) * Real.tanh 1 = steklovEig1D := by
  rw [steklovEig1D_def, Real.tanh_eq_sinh_div_cosh]
  have hs : Real.sinh 1 ≠ 0 := (Real.sinh_pos_iff.mpr zero_lt_one).ne'
  have hc : Real.cosh 1 ≠ 0 := (Real.cosh_pos 1).ne'
  have hcs := Real.cosh_sq_sub_sinh_sq 1
  field_simp [hs, hc]
  nlinarith [hcs]

/-- When $f'(0) = g'(0) > 0$, the first principal eigenfunction component `systemPhi` of the
coupled system coincides with `A * singleEigenfun x`. -/
theorem systemPhi_self {fp0 : ℝ} (hfp : 0 < fp0) (A x : ℝ) :
    systemPhi fp0 fp0 (systemPrincipalEig fp0 fp0) A x = A * singleEigenfun x := by
  have hlam : systemPrincipalEig fp0 fp0 * fp0 = steklovEig1D := by
    rw [systemPrincipalEig_self hfp, singlePrincipalEig_def, div_mul_cancel₀ _ hfp.ne']
  have hsq : systemPrincipalEig fp0 fp0 ^ 2 * fp0 * fp0 = steklovEig1D ^ 2 := by
    calc
      systemPrincipalEig fp0 fp0 ^ 2 * fp0 * fp0
          = (systemPrincipalEig fp0 fp0 * fp0) ^ 2 := by ring
      _ = steklovEig1D ^ 2 := by rw [hlam]
  rw [systemPhi_def, singleEigenfun_def, hsq]
  have hcoeff : (1 / 2) * (1 + steklovEig1D ^ 2) * Real.tanh 1 = steklovEig1D := by
    calc
      (1 / 2) * (1 + steklovEig1D ^ 2) * Real.tanh 1
          = ((1 + steklovEig1D ^ 2) / 2) * Real.tanh 1 := by ring
      _ = steklovEig1D := one_add_steklovEig1D_sq_div_two_mul_tanh
  rw [hcoeff]

/-- When $f'(0) = g'(0) > 0$, the second principal eigenfunction component `systemPsi` of the
coupled system coincides with `A * singleEigenfun x`. -/
theorem systemPsi_self {fp0 : ℝ} (hfp : 0 < fp0) (A x : ℝ) :
    systemPsi fp0 fp0 (systemPrincipalEig fp0 fp0) A x = A * singleEigenfun x := by
  have hlam : systemPrincipalEig fp0 fp0 * fp0 = steklovEig1D := by
    rw [systemPrincipalEig_self hfp, singlePrincipalEig_def, div_mul_cancel₀ _ hfp.ne']
  have hsq : systemPrincipalEig fp0 fp0 ^ 2 * fp0 * fp0 = steklovEig1D ^ 2 := by
    calc
      systemPrincipalEig fp0 fp0 ^ 2 * fp0 * fp0
          = (systemPrincipalEig fp0 fp0 * fp0) ^ 2 := by ring
      _ = steklovEig1D ^ 2 := by rw [hlam]
  rw [systemPsi_def, singleEigenfun_def, hsq]
  have hmul : 2 * systemPrincipalEig fp0 fp0 * fp0 = 2 * steklovEig1D := by
    linarith
  rw [hmul, hlam]
  have hstek_ne : steklovEig1D ≠ 0 := steklovEig1D_pos.ne'
  have hcoeff : ((1 + steklovEig1D ^ 2) / (2 * steklovEig1D)) * Real.tanh 1 = 1 := by
    calc
      ((1 + steklovEig1D ^ 2) / (2 * steklovEig1D)) * Real.tanh 1
          = (((1 + steklovEig1D ^ 2) / 2) * Real.tanh 1) / steklovEig1D := by ring
      _ = steklovEig1D / steklovEig1D := by rw [one_add_steklovEig1D_sq_div_two_mul_tanh]
      _ = 1 := div_self hstek_ne
  rw [hcoeff, one_mul]

/-- When $f'(0) g'(0) = 0$, the linearized 1D coupled system has no finite nontrivial eigenvalue. -/
theorem not_exists_isNontrivialSystemEigenpair_of_mul_eq_zero {fp0 gp0 : ℝ}
    (hzero : fp0 * gp0 = 0) (lam : ℝ) :
    ¬ ∃ φ ψ, IsNontrivialSystemEigenpair fp0 gp0 lam φ ψ := by
  rintro ⟨φ, ψ, heig, hnt⟩
  obtain ⟨hb1, hb2⟩ := heig.boundary_one_eq
  have hs : Real.sinh 1 ≠ 0 := (Real.sinh_pos_iff.mpr zero_lt_one).ne'
  have hφ0_ψ0 : φ 0 = 0 ∧ ψ 0 = 0 := by
    rcases mul_eq_zero.mp hzero with rfl | rfl
    · have hφ0 : φ 0 = 0 := by
        have h1 : φ 0 * Real.sinh 1 = 0 := by linarith
        exact (mul_eq_zero.mp h1).resolve_right hs
      have hψ0 : ψ 0 = 0 := by
        rw [hφ0] at hb2
        have h2 : ψ 0 * Real.sinh 1 = 0 := by linarith
        exact (mul_eq_zero.mp h2).resolve_right hs
      exact ⟨hφ0, hψ0⟩
    · have hψ0 : ψ 0 = 0 := by
        have h2 : ψ 0 * Real.sinh 1 = 0 := by linarith
        exact (mul_eq_zero.mp h2).resolve_right hs
      have hφ0 : φ 0 = 0 := by
        rw [hψ0] at hb1
        have h1 : φ 0 * Real.sinh 1 = 0 := by linarith
        exact (mul_eq_zero.mp h1).resolve_right hs
      exact ⟨hφ0, hψ0⟩
  rcases hnt with ⟨x, hx, hφx⟩ | ⟨x, hx, hψx⟩
  · exact hφx (by rw [heig.phi_eq hx, hφ0_ψ0.1, hφ0_ψ0.2]; ring)
  · exact hψx (by rw [heig.psi_eq hx, hφ0_ψ0.1, hφ0_ψ0.2]; ring)

private lemma isSubcriticalExp_one {p : ℝ} (hp : 1 < p) : IsSubcriticalExp 1 p :=
  ⟨le_rfl, hp, fun h ↦ absurd h (by omega)⟩

private lemma deriv_id_add_sq_zero : deriv (fun s : ℝ ↦ s + s ^ 2) 0 = 1 := by
  simp

private lemma deriv_two_mul_add_sq_zero : deriv (fun s : ℝ ↦ 2 * s + s ^ 2) 0 = 2 := by
  have h1 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)
  have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) 0 0 := by
    simpa using hasDerivAt_pow 2 (0 : ℝ)
  simpa using (h1.fun_add h2).deriv

private lemma deriv_cubic_benchmark_zero :
    deriv (fun s : ℝ ↦ (1 / 10 : ℝ) * s - (1 / 10 : ℝ) * s ^ 2 + s ^ 3) 0 = 1 / 10 := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (1 / 10 : ℝ) * s) (1 / 10) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (1 / 10 : ℝ)
  have h2 : HasDerivAt (fun s : ℝ ↦ (1 / 10 : ℝ) * s ^ 2) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_mul (1 / 10 : ℝ)
  have h3 : HasDerivAt (fun s : ℝ ↦ s ^ 3) 0 0 := by
    simpa using hasDerivAt_pow 3 (0 : ℝ)
  simpa using ((h1.fun_sub h2).fun_add h3).deriv

/-- The quadratic benchmark $f(s) = s^2$ satisfies the 1D growth hypothesis $\mathrm{(H)}_\infty$
with exponent $p = 2$ and asymptotic constant $b = 1$. -/
theorem satisfiesGrowthInfty_sq : SatisfiesGrowthInfty 1 (fun s : ℝ ↦ s ^ 2) 2 1 := by
  refine ⟨isSubcriticalExp_one (by norm_num), zero_lt_one, ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with s hs
  rw [Real.rpow_two]
  have hs2 : s ^ 2 ≠ 0 := (pow_pos hs 2).ne'
  exact (div_self hs2).symm

/-- The quadratic benchmark $f(s) = 2s + s^2$ satisfies the 1D growth hypothesis
$\mathrm{(H)}_\infty$ with exponent $p = 2$ and asymptotic constant $b = 1$. -/
theorem satisfiesGrowthInfty_two_mul_add_sq :
    SatisfiesGrowthInfty 1 (fun s : ℝ ↦ 2 * s + s ^ 2) 2 1 := by
  refine ⟨isSubcriticalExp_one (by norm_num), zero_lt_one, ?_⟩
  have hlim : Filter.Tendsto (fun s : ℝ ↦ 2 * s⁻¹ + 1) Filter.atTop (nhds (2 * 0 + 1)) :=
    (tendsto_inv_atTop_zero.const_mul 2).add tendsto_const_nhds
  rw [mul_zero, zero_add] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with s hs
  rw [Real.rpow_two]
  have hs_ne : s ≠ 0 := hs.ne'
  field_simp [hs_ne]

/-- The quadratic benchmark $f(s) = s + s^2$ satisfies the 1D growth hypothesis
$\mathrm{(H)}_\infty$ with exponent $p = 2$ and asymptotic constant $b = 1$. -/
theorem satisfiesGrowthInfty_id_add_sq :
    SatisfiesGrowthInfty 1 (fun s : ℝ ↦ s + s ^ 2) 2 1 := by
  refine ⟨isSubcriticalExp_one (by norm_num), zero_lt_one, ?_⟩
  have hlim : Filter.Tendsto (fun s : ℝ ↦ s⁻¹ + 1) Filter.atTop (nhds (0 + 1)) :=
    tendsto_inv_atTop_zero.add tendsto_const_nhds
  rw [zero_add] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with s hs
  rw [Real.rpow_two]
  have hs_ne : s ≠ 0 := hs.ne'
  field_simp [hs_ne]

/-- The cubic benchmark $f(s) = \frac{1}{10} s - \frac{1}{10} s^2 + s^3$ satisfies the 1D growth
hypothesis $\mathrm{(H)}_\infty$ with exponent $p = 3$ and asymptotic constant $b = 1$. -/
theorem satisfiesGrowthInfty_cubic_benchmark :
    SatisfiesGrowthInfty 1 (fun s : ℝ ↦ (1 / 10 : ℝ) * s - (1 / 10 : ℝ) * s ^ 2 + s ^ 3) 3 1 := by
  refine ⟨isSubcriticalExp_one (by norm_num), zero_lt_one, ?_⟩
  have hinv2 : Filter.Tendsto (fun s : ℝ ↦ (s⁻¹) ^ 2) Filter.atTop (nhds ((0 : ℝ) ^ 2)) :=
    tendsto_inv_atTop_zero.pow 2
  have hlim :
      Filter.Tendsto (fun s : ℝ ↦ (1 / 10 : ℝ) * (s⁻¹) ^ 2 - (1 / 10 : ℝ) * s⁻¹ + 1)
        Filter.atTop (nhds ((1 / 10 : ℝ) * (0 : ℝ) ^ 2 - (1 / 10 : ℝ) * 0 + 1)) :=
    ((hinv2.const_mul (1 / 10 : ℝ)).sub (tendsto_inv_atTop_zero.const_mul (1 / 10 : ℝ))).add
      tendsto_const_nhds
  have hval : (1 / 10 : ℝ) * (0 : ℝ) ^ 2 - (1 / 10 : ℝ) * 0 + 1 = 1 := by norm_num
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with s hs
  have hpow3 : s ^ (3 : ℝ) = s ^ (3 : ℕ) := by
    exact_mod_cast Real.rpow_natCast s 3
  rw [hpow3]
  have hs_ne : s ≠ 0 := hs.ne'
  field_simp [hs_ne]

/-- Complete verification for the benchmark nonlinearity $f(s) = 2s + s^2$: growth condition
$\mathrm{(H)}_\infty$ with $p = 2, b = 1$, $f(0) = 0$, nonnegativity on $[0, \infty)$,
$f'(0) = 2$, and least positive single-equation eigenvalue $\lambda_1 = \mu_1 / 2$. -/
theorem benchmark_two_mul_add_sq :
    let f : ℝ → ℝ := fun s ↦ 2 * s + s ^ 2
    SatisfiesGrowthInfty 1 f 2 1 ∧
      f 0 = 0 ∧
      (∀ s ≥ 0, 0 ≤ f s) ∧
      deriv f 0 = 2 ∧
      singlePrincipalEig (deriv f 0) = steklovEig1D / 2 ∧
      IsLeast {lam : ℝ | 0 < lam ∧ ∃ φ, IsNontrivialSingleEigenpair (deriv f 0) lam φ}
        (singlePrincipalEig (deriv f 0)) := by
  intro f
  have hder : deriv f 0 = 2 := deriv_two_mul_add_sq_zero
  refine ⟨satisfiesGrowthInfty_two_mul_add_sq, by simp [f],
    fun s hs ↦ by positivity, hder, ?_, ?_⟩
  · rw [hder, singlePrincipalEig_def]
  · rw [hder]
    exact isLeast_singlePrincipalEig (by norm_num)

/-- Complete verification for the benchmark nonlinearity $f(s) = s + s^2$: growth condition
$\mathrm{(H)}_\infty$ with $p = 2, b = 1$, $f(0) = 0$, nonnegativity on $[0, \infty)$,
$f'(0) = 1$, and principal eigenvalue $\lambda_1 = \mu_1$ for both the single equation and the
symmetric coupled system $f = g$. -/
theorem benchmark_id_add_sq :
    let f : ℝ → ℝ := fun s ↦ s + s ^ 2
    SatisfiesGrowthInfty 1 f 2 1 ∧
      f 0 = 0 ∧
      (∀ s ≥ 0, 0 ≤ f s) ∧
      deriv f 0 = 1 ∧
      singlePrincipalEig (deriv f 0) = steklovEig1D ∧
      systemPrincipalEig (deriv f 0) (deriv f 0) = steklovEig1D ∧
      IsLeast {lam : ℝ | 0 < lam ∧ ∃ φ ψ,
        IsNontrivialSystemEigenpair (deriv f 0) (deriv f 0) lam φ ψ}
        (systemPrincipalEig (deriv f 0) (deriv f 0)) := by
  intro f
  have hder : deriv f 0 = 1 := deriv_id_add_sq_zero
  refine ⟨satisfiesGrowthInfty_id_add_sq, by simp [f],
    fun s hs ↦ by positivity, hder, ?_, ?_, ?_⟩
  · rw [hder, singlePrincipalEig_def, div_one]
  · rw [hder, systemPrincipalEig_self zero_lt_one, singlePrincipalEig_def, div_one]
  · rw [hder]
    exact isLeast_systemPrincipalEig zero_lt_one zero_lt_one

/-- Complete verification for the benchmark cubic nonlinearity
$f(s) = \frac{1}{10} s - \frac{1}{10} s^2 + s^3$: growth condition $\mathrm{(H)}_\infty$ with
$p = 3, b = 1$, $f(0) = 0$, nonnegativity on $[0, \infty)$ via
$f(s) = s ((s - 1/20)^2 + 39/400)$, $f'(0) = 1 / 10$, and principal eigenvalue
$\lambda_1 = 10 \mu_1$ for both the single equation and the symmetric coupled system $f = g$. -/
theorem benchmark_cubic :
    let f : ℝ → ℝ := fun s ↦ (1 / 10 : ℝ) * s - (1 / 10 : ℝ) * s ^ 2 + s ^ 3
    SatisfiesGrowthInfty 1 f 3 1 ∧
      f 0 = 0 ∧
      (∀ s ≥ 0, 0 ≤ f s) ∧
      deriv f 0 = 1 / 10 ∧
      singlePrincipalEig (deriv f 0) = 10 * steklovEig1D ∧
      systemPrincipalEig (deriv f 0) (deriv f 0) = 10 * steklovEig1D ∧
      IsLeast {lam : ℝ | 0 < lam ∧ ∃ φ ψ,
        IsNontrivialSystemEigenpair (deriv f 0) (deriv f 0) lam φ ψ}
        (systemPrincipalEig (deriv f 0) (deriv f 0)) := by
  intro f
  have hder : deriv f 0 = 1 / 10 := deriv_cubic_benchmark_zero
  have hnonneg : ∀ s ≥ 0, 0 ≤ f s := fun s hs ↦ by
    have hfac : f s = s * ((s - 1 / 20) ^ 2 + 39 / 400) := by
      dsimp only [f]
      ring
    rw [hfac]
    have hquad : 0 ≤ (s - 1 / 20) ^ 2 + 39 / 400 := by positivity
    exact mul_nonneg hs hquad
  refine ⟨satisfiesGrowthInfty_cubic_benchmark, by simp [f], hnonneg, hder, ?_, ?_, ?_⟩
  · rw [hder, singlePrincipalEig_one_tenth_eq]
  · rw [hder, systemPrincipalEig_self (by norm_num), singlePrincipalEig_one_tenth_eq]
  · rw [hder]
    exact isLeast_systemPrincipalEig (by norm_num) (by norm_num)

/-- Coupled-system benchmark verification for $f(s) = g(s) = s^2$: both satisfy
$\mathrm{(H)}_\infty$, $f'(0) = g'(0) = 0$, and no finite nontrivial system eigenvalue exists. -/
theorem benchmark_system_sq_sq (lam : ℝ) :
    let f : ℝ → ℝ := fun s ↦ s ^ 2
    SatisfiesGrowthInfty 1 f 2 1 ∧
      deriv f 0 = 0 ∧
      ¬ ∃ φ ψ, IsNontrivialSystemEigenpair (deriv f 0) (deriv f 0) lam φ ψ := by
  intro f
  have hder : deriv f 0 = 0 := by simp [f]
  refine ⟨satisfiesGrowthInfty_sq, hder, ?_⟩
  rw [hder]
  exact not_exists_isNontrivialSystemEigenpair_of_mul_eq_zero (by norm_num) lam

/-- Coupled-system benchmark verification for $f(s) = s + s^2$ and $g(s) = s^2$: both satisfy
$\mathrm{(H)}_\infty$, $f'(0) = 1$, $g'(0) = 0$, and no finite nontrivial system eigenvalue
exists. -/
theorem benchmark_system_id_add_sq_and_sq (lam : ℝ) :
    let f : ℝ → ℝ := fun s ↦ s + s ^ 2
    let g : ℝ → ℝ := fun s ↦ s ^ 2
    SatisfiesGrowthInfty 1 f 2 1 ∧
      SatisfiesGrowthInfty 1 g 2 1 ∧
      deriv f 0 = 1 ∧
      deriv g 0 = 0 ∧
      ¬ ∃ φ ψ, IsNontrivialSystemEigenpair (deriv f 0) (deriv g 0) lam φ ψ := by
  intro f g
  have hf : deriv f 0 = 1 := deriv_id_add_sq_zero
  have hg : deriv g 0 = 0 := by simp [g]
  refine ⟨satisfiesGrowthInfty_id_add_sq, satisfiesGrowthInfty_sq, hf, hg, ?_⟩
  rw [hf, hg]
  exact not_exists_isNontrivialSystemEigenpair_of_mul_eq_zero (by norm_num) lam

/-- Coupled-system benchmark verification for $f(s) = \frac{1}{10} s - \frac{1}{10} s^2 + s^3$ and
$g(s) = s + s^2$: both satisfy $\mathrm{(H)}_\infty$, $f'(0) = 1 / 10$, $g'(0) = 1$, and the least
positive system eigenvalue is $\lambda_1 = \sqrt{10} \, \mu_1$. -/
theorem benchmark_system_cubic_and_id_add_sq :
    let f : ℝ → ℝ := fun s ↦ (1 / 10 : ℝ) * s - (1 / 10 : ℝ) * s ^ 2 + s ^ 3
    let g : ℝ → ℝ := fun s ↦ s + s ^ 2
    SatisfiesGrowthInfty 1 f 3 1 ∧
      SatisfiesGrowthInfty 1 g 2 1 ∧
      deriv f 0 = 1 / 10 ∧
      deriv g 0 = 1 ∧
      systemPrincipalEig (deriv f 0) (deriv g 0) = Real.sqrt 10 * steklovEig1D ∧
      IsLeast {lam : ℝ | 0 < lam ∧ ∃ φ ψ,
        IsNontrivialSystemEigenpair (deriv f 0) (deriv g 0) lam φ ψ}
        (Real.sqrt 10 * steklovEig1D) := by
  intro f g
  have hf : deriv f 0 = 1 / 10 := deriv_cubic_benchmark_zero
  have hg : deriv g 0 = 1 := deriv_id_add_sq_zero
  have heig : systemPrincipalEig (1 / 10) 1 = Real.sqrt 10 * steklovEig1D := by
    rw [systemPrincipalEig_eq_steklovEig1D_div_sqrt, mul_one, Real.sqrt_div zero_le_one,
      Real.sqrt_one, div_div_eq_mul_div, div_one, mul_comm]
  refine ⟨satisfiesGrowthInfty_cubic_benchmark, satisfiesGrowthInfty_id_add_sq, hf, hg, ?_, ?_⟩
  · rw [hf, hg, heig]
  · rw [hf, hg, ← heig]
    exact isLeast_systemPrincipalEig (by norm_num) zero_lt_one

end BenchmarkNonlinearities

end Papers.arxiv_2509_08990
