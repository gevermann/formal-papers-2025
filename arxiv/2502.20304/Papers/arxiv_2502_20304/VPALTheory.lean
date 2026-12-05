module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Michael Solomon, Rosemary Renaut,
   Matthias Chung, "Fast $\ell_1$-Regularized EEG Source Localization Using Variable
   Projection", arXiv:2502.20304 (v1), https://arxiv.org/abs/2502.20304v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.ADMM.Basic
public import PaperLib.Optimization.FirstOrder.VariableProjectionCG
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Variable-Projected Augmented Lagrangian Convergence Theory

Formalization of Algorithm 2 and the general convergence theory in
Section 3.2 of Solomon, Renaut, and Chung, *Fast $\ell_1$-Regularized
EEG Source Localization Using Variable Projection* (`arXiv:2502.20304v1`), together with a formal
counterexample documenting a sign discrepancy in the stated inner-loop update.

All definitions and theorems are verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- **Algorithm trajectories and multiplier update**: `VPALInnerTrajectory`,
  `vpalOuterMultiplierUpdate`, `vpalOuterMultiplierUpdate_def`, `vpalOuterMultiplierUpdate_apply`,
  `vpalOuterMultiplierUpdate_eq_admmDualUpdate`,
  `vpalOuterMultiplierUpdate_neg_eq_admmDualUpdate`.
- **Convergence assumptions and sublevel gradient bound**: `VPALAssumption1`,
  `vpalAssumption1_def`, `vpalAssumption1_iff`, `VPALAssumption2`, `vpalAssumption2_def`,
  `vpalAssumption2_iff`, `exists_grad_norm_bound_on_sublevel`.
- **Convergence lemmas and Theorem 1**: `vpal_lemma1_levelset`, `vpal_lemma2_increments`,
  `vpal_lemma3_dir_bounded`, `vpal_thm1_convergence`, `vpal_thm1_convex_global`,
  `vpal_thm1_strictConvex_full_convergence`.
- **Witnesses and sign counterexample**: `vpalInnerTrajectory_quadratic_witness`,
  `vpal_minus_sign_counterexample`.

## Source correspondence

Anchored to `mainarxiv.tex` ( and
):

-  (inner loop, lines 4–13): `VPALInnerTrajectory`.
-  (outer multiplier update, line 15): `vpalOuterMultiplierUpdate` and
  `vpalOuterMultiplierUpdate_eq_admmDualUpdate`.
- : `VPALAssumption1`.
- : `VPALAssumption2` and `exists_grad_norm_bound_on_sublevel`.
- : `vpal_lemma1_levelset`.
- : `vpal_lemma2_increments`.
- : `vpal_lemma3_dir_bounded`.
- : `vpal_thm1_convergence`, `vpal_thm1_convex_global`, and
  `vpal_thm1_strictConvex_full_convergence`.

## Formalization Notes

In `mainarxiv.tex` (`arXiv:2502.20304v1`), line 7 of
 (, repeated in the unnumbered display immediately following
Algorithm 2) writes the primary variable update as
$$\mathbf{x}^{(j+1)} = \mathbf{x}^{(j)} - \alpha^{(j)} \mathbf{s}^{(j)},$$
whereas  selects the step size $\alpha^{(j)} = \rho^m$ via the
nonmonotone Armijo sufficient-decrease condition
$$\varphi(\mathbf{x}^{(j)} + \alpha^{(j)} \mathbf{s}^{(j)}) \leq \varphi(\mathbf{x}^{(j)}) -
\delta \lVert \alpha^{(j)} \mathbf{s}^{(j)} \rVert^2 + \epsilon_j$$
along the descent direction $\mathbf{s}^{(0)} = -\mathbf{g}^{(0)}$. With the literal minus sign in
Algorithm 2 line 7, the step moves in the ascent direction $-\alpha^{(j)} \mathbf{s}^{(j)}$;
`vpal_minus_sign_counterexample` constructs a strictly convex quadratic instance on
$\mathbb{R} \times \mathbb{R}$ satisfying all standing hypotheses and Assumptions 1–2 for which
the literal minus-sign update leaves $\mathcal{L}_\epsilon(\mathbf{x}^0, \mathbf{y}^0)$ at $j = 1$
(refuting literal ) and admits no subsequence converging to any stationary
point (refuting literal ). Replacing `-` with `+` in the $\mathbf{x}$
update reconciles Algorithm 2 with , under which all convergence
results hold (`VPALInnerTrajectory`).
-/

public section

open Filter Set
open scoped Gradient InnerProductSpace NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2502_20304

/-! ### 1. Inner VPAL trajectory and outer Lagrange multiplier update -/

section AlgorithmDefs

/-- Inner nonlinear Polak–Ribière conjugate gradient trajectory for the variable-projected
augmented Lagrangian method using the descent update `x (j + 1) = x j + α j • s j`. -/
structure VPALInnerTrajectory {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    (φ : E₁ → E₂ → ℝ) (r : E₂ → ℝ) (Z : E₁ → E₂) (δ ρ ε : ℝ) where
  /-- Primary variable sequence `x^(j)`. -/
  x : ℕ → E₁
  /-- Conjugate gradient search direction sequence `s^(j)`. -/
  s : ℕ → E₁
  /-- Partial gradient sequence `g^(j) = ∇_x φ(x^(j), y^(j))`. -/
  g : ℕ → E₁
  /-- Auxiliary variable sequence `y^(j)`. -/
  y : ℕ → E₂
  /-- Step-size sequence `α^(j)`. -/
  α : ℕ → ℝ
  /-- Summable nonmonotone line-search tolerance sequence `ε_j`. -/
  epsSeq : ℕ → ℝ
  /-- Primary variable descent update `x (j + 1) = x j + α j • s j`. -/
  x_succ : ∀ j, x (j + 1) = x j + α j • s j
  /-- Exact auxiliary variable minimization at `x (j + 1)`. -/
  y_min : ∀ j, IsMinOn (fun y' ↦ Optimization.compositeObj φ r (x (j + 1)) y')
    Set.univ (y (j + 1))
  /-- Closed-form auxiliary variable evaluation `y (j + 1) = Z (x (j + 1))`. -/
  y_eq : ∀ j, y (j + 1) = Z (x (j + 1))
  /-- Partial gradient evaluation `g j = gradient (fun x' ↦ φ x' (y j)) (x j)`. -/
  g_eq : ∀ j, g j = gradient (fun x' ↦ φ x' (y j)) (x j)
  /-- Initial steepest-descent search direction `s 0 = -g 0`. -/
  s_zero : s 0 = -g 0
  /-- Polak–Ribière conjugate gradient search direction recurrence. -/
  s_succ : ∀ j, s (j + 1) =
    -g (j + 1) + Optimization.polakRibiereBeta (g j) (g (j + 1)) • s j
  /-- Backtracking nonmonotone Armijo step-size condition at each iteration. -/
  armijo : ∀ j, Optimization.IsBacktrackingNonmonotoneArmijo
    φ δ ρ (epsSeq j) (x j) (s j) (y j) (α j)
  /-- Strict positivity of the nonmonotone tolerances `epsSeq j`. -/
  eps_pos : ∀ j, 0 < epsSeq j
  /-- Summability of the nonmonotone tolerance sequence `epsSeq`. -/
  eps_sum : Summable epsSeq
  /-- Upper bound `∑' j, epsSeq j ≤ ε` on the total nonmonotone tolerance budget. -/
  eps_le : ∑' j, epsSeq j ≤ ε

/-- Outer Lagrange multiplier update `c + (eta ^ 2) • (Q x - R y - v)` of the variable-projected
augmented Lagrangian method. -/
@[expose] def vpalOuterMultiplierUpdate {H₁ H₂ H₃ : Type*}
    [AddCommGroup H₁] [Module ℝ H₁] [TopologicalSpace H₁]
    [AddCommGroup H₂] [Module ℝ H₂] [TopologicalSpace H₂]
    [AddCommGroup H₃] [Module ℝ H₃] [TopologicalSpace H₃]
    (Q : H₁ →L[ℝ] H₃) (R : H₂ →L[ℝ] H₃) (v : H₃) (eta : ℝ)
    (x : H₁) (y : H₂) (c : H₃) : H₃ :=
  c + (eta ^ 2) • (Q x - R y - v)

/-- Definitional unfolding of `vpalOuterMultiplierUpdate`. -/
theorem vpalOuterMultiplierUpdate_def {H₁ H₂ H₃ : Type*}
    [AddCommGroup H₁] [Module ℝ H₁] [TopologicalSpace H₁]
    [AddCommGroup H₂] [Module ℝ H₂] [TopologicalSpace H₂]
    [AddCommGroup H₃] [Module ℝ H₃] [TopologicalSpace H₃]
    (Q : H₁ →L[ℝ] H₃) (R : H₂ →L[ℝ] H₃) (v : H₃) (eta : ℝ)
    (x : H₁) (y : H₂) (c : H₃) :
    vpalOuterMultiplierUpdate Q R v eta x y c = c + (eta ^ 2) • (Q x - R y - v) := rfl

/-- Evaluation formula for `vpalOuterMultiplierUpdate`. -/
@[simp, grind =]
theorem vpalOuterMultiplierUpdate_apply {H₁ H₂ H₃ : Type*}
    [AddCommGroup H₁] [Module ℝ H₁] [TopologicalSpace H₁]
    [AddCommGroup H₂] [Module ℝ H₂] [TopologicalSpace H₂]
    [AddCommGroup H₃] [Module ℝ H₃] [TopologicalSpace H₃]
    (Q : H₁ →L[ℝ] H₃) (R : H₂ →L[ℝ] H₃) (v : H₃) (eta : ℝ)
    (x : H₁) (y : H₂) (c : H₃) :
    vpalOuterMultiplierUpdate Q R v eta x y c = c + (eta ^ 2) • (Q x - R y - v) := rfl

/-- Exact identification between `vpalOuterMultiplierUpdate` and `ADMM.admmDualUpdate` with
negated second linear operator `-R` and penalty parameter `eta ^ 2`. -/
theorem vpalOuterMultiplierUpdate_eq_admmDualUpdate {H₁ H₂ H₃ : Type*}
    [SeminormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [SeminormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [SeminormedAddCommGroup H₃] [InnerProductSpace ℝ H₃]
    (Q : H₁ →L[ℝ] H₃) (R : H₂ →L[ℝ] H₃) (v : H₃) (eta : ℝ)
    (x : H₁) (y : H₂) (c : H₃) :
    vpalOuterMultiplierUpdate Q R v eta x y c =
      ADMM.admmDualUpdate Q (-R) v (eta ^ 2) x y c := by
  rw [vpalOuterMultiplierUpdate_def, ADMM.admmDualUpdate_def]
  simp [sub_eq_add_neg, add_assoc]

/-- Re-indexed identification between `vpalOuterMultiplierUpdate Q (-R)` and
`ADMM.admmDualUpdate Q R`. -/
theorem vpalOuterMultiplierUpdate_neg_eq_admmDualUpdate {H₁ H₂ H₃ : Type*}
    [SeminormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [SeminormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [SeminormedAddCommGroup H₃] [InnerProductSpace ℝ H₃]
    (Q : H₁ →L[ℝ] H₃) (R : H₂ →L[ℝ] H₃) (v : H₃) (eta : ℝ)
    (x : H₁) (y : H₂) (c : H₃) :
    vpalOuterMultiplierUpdate Q (-R) v eta x y c =
      ADMM.admmDualUpdate Q R v (eta ^ 2) x y c := by
  rw [vpalOuterMultiplierUpdate_eq_admmDualUpdate, neg_neg]

end AlgorithmDefs

/-! ### 2. Sublevel boundedness, Lipschitz regularity, and gradient norm bound -/

section Assumptions

/-- Sublevel boundedness hypothesis for variable-projected nonmonotone conjugate gradient:
the `ε`-enlarged initial sublevel set `Optimization.varProjSublevel φ r x₀ y₀ ε` is bounded. -/
@[expose] def VPALAssumption1 {E₁ E₂ : Type*} [PseudoMetricSpace E₁] [PseudoMetricSpace E₂]
    (φ : E₁ → E₂ → ℝ) (r : E₂ → ℝ) (x₀ : E₁) (y₀ : E₂) (ε : ℝ) : Prop :=
  Bornology.IsBounded (Optimization.varProjSublevel φ r x₀ y₀ ε)

/-- Definitional unfolding of `VPALAssumption1`. -/
theorem vpalAssumption1_def {E₁ E₂ : Type*} [PseudoMetricSpace E₁] [PseudoMetricSpace E₂]
    (φ : E₁ → E₂ → ℝ) (r : E₂ → ℝ) (x₀ : E₁) (y₀ : E₂) (ε : ℝ) :
    VPALAssumption1 φ r x₀ y₀ ε =
      Bornology.IsBounded (Optimization.varProjSublevel φ r x₀ y₀ ε) := rfl

/-- Equivalence characterization of `VPALAssumption1`. -/
@[simp, grind =]
theorem vpalAssumption1_iff {E₁ E₂ : Type*} [PseudoMetricSpace E₁] [PseudoMetricSpace E₂]
    (φ : E₁ → E₂ → ℝ) (r : E₂ → ℝ) (x₀ : E₁) (y₀ : E₂) (ε : ℝ) :
    VPALAssumption1 φ r x₀ y₀ ε ↔
      Bornology.IsBounded (Optimization.varProjSublevel φ r x₀ y₀ ε) := Iff.rfl

/-- Local Lipschitz regularity hypothesis for variable-projected nonmonotone conjugate gradient:
there exists a neighborhood `N` containing `Optimization.varProjSublevel φ r x₀ y₀ ε` in its
interior such that `x' ↦ φ x' p.2` is differentiable on `N`, `(x, y) ↦ ∇_x φ(x, y)` is
Lipschitz continuous on `N`, and `Z` is Lipschitz continuous on `Prod.fst '' N`. -/
@[expose] def VPALAssumption2 {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [PseudoMetricSpace E₂]
    (φ : E₁ → E₂ → ℝ) (r : E₂ → ℝ) (Z : E₁ → E₂) (x₀ : E₁) (y₀ : E₂) (ε : ℝ) : Prop :=
  ∃ (N : Set (E₁ × E₂)) (Lg Lz : ℝ≥0),
    Optimization.varProjSublevel φ r x₀ y₀ ε ⊆ interior N ∧
    (∀ p ∈ N, DifferentiableAt ℝ (fun x' ↦ φ x' p.2) p.1) ∧
    LipschitzOnWith Lg (fun p : E₁ × E₂ ↦ gradient (fun x' ↦ φ x' p.2) p.1) N ∧
    LipschitzOnWith Lz Z (Prod.fst '' N)

/-- Definitional unfolding of `VPALAssumption2`. -/
theorem vpalAssumption2_def {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [PseudoMetricSpace E₂]
    (φ : E₁ → E₂ → ℝ) (r : E₂ → ℝ) (Z : E₁ → E₂) (x₀ : E₁) (y₀ : E₂) (ε : ℝ) :
    VPALAssumption2 φ r Z x₀ y₀ ε =
      (∃ (N : Set (E₁ × E₂)) (Lg Lz : ℝ≥0),
        Optimization.varProjSublevel φ r x₀ y₀ ε ⊆ interior N ∧
        (∀ p ∈ N, DifferentiableAt ℝ (fun x' ↦ φ x' p.2) p.1) ∧
        LipschitzOnWith Lg (fun p : E₁ × E₂ ↦ gradient (fun x' ↦ φ x' p.2) p.1) N ∧
        LipschitzOnWith Lz Z (Prod.fst '' N)) := rfl

/-- Equivalence characterization of `VPALAssumption2`. -/
@[simp, grind =]
theorem vpalAssumption2_iff {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [PseudoMetricSpace E₂]
    (φ : E₁ → E₂ → ℝ) (r : E₂ → ℝ) (Z : E₁ → E₂) (x₀ : E₁) (y₀ : E₂) (ε : ℝ) :
    VPALAssumption2 φ r Z x₀ y₀ ε ↔
      ∃ (N : Set (E₁ × E₂)) (Lg Lz : ℝ≥0),
        Optimization.varProjSublevel φ r x₀ y₀ ε ⊆ interior N ∧
        (∀ p ∈ N, DifferentiableAt ℝ (fun x' ↦ φ x' p.2) p.1) ∧
        LipschitzOnWith Lg (fun p : E₁ × E₂ ↦ gradient (fun x' ↦ φ x' p.2) p.1) N ∧
        LipschitzOnWith Lz Z (Prod.fst '' N) := Iff.rfl

/-- Uniform gradient norm bound on the sublevel set `Optimization.varProjSublevel φ r x₀ y₀ ε`
under `VPALAssumption1` and `VPALAssumption2` when `φ` is jointly continuous and `r` is
convex. -/
theorem exists_grad_norm_bound_on_sublevel {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {φ : E₁ → E₂ → ℝ} {r : E₂ → ℝ} {Z : E₁ → E₂} {x₀ : E₁} {y₀ : E₂} {ε : ℝ}
    (ha1 : VPALAssumption1 φ r x₀ y₀ ε) (ha2 : VPALAssumption2 φ r Z x₀ y₀ ε)
    (hφ : Continuous (Function.uncurry φ)) (hr : ConvexOn ℝ Set.univ r) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ p ∈ Optimization.varProjSublevel φ r x₀ y₀ ε,
        ‖gradient (fun x' ↦ φ x' p.2) p.1‖ ≤ M := by
  rw [vpalAssumption1_iff] at ha1
  obtain ⟨N, Lg, _, hsub, _, hgradLip, _⟩ := (vpalAssumption2_iff φ r Z x₀ y₀ ε).mp ha2
  by_cases hne : (Optimization.varProjSublevel φ r x₀ y₀ ε).Nonempty
  · have hcomp := Optimization.isCompact_varProjSublevel ha1 hφ hr
    obtain ⟨p₀, _, hp₀⟩ := hcomp.exists_isMaxOn hne
      (hgradLip.continuousOn.mono (hsub.trans interior_subset)).norm
    exact ⟨‖gradient (fun x' ↦ φ x' p₀.2) p₀.1‖, norm_nonneg _, fun p hp ↦ hp₀ hp⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact ⟨0, le_rfl, fun p hp ↦ by rw [hne] at hp; exact False.elim hp⟩

end Assumptions

/-! ### 3. Inner-loop convergence lemmas and global optimality theorems -/

section ConvergenceTheorems

/-- Sublevel invariance for any inner variable-projected conjugate gradient trajectory with
nonnegative Armijo parameter `0 ≤ δ`. -/
theorem vpal_lemma1_levelset {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    {φ : E₁ → E₂ → ℝ} {r : E₂ → ℝ} {Z : E₁ → E₂} {δ ρ ε : ℝ}
    (traj : VPALInnerTrajectory φ r Z δ ρ ε) (hδ : 0 ≤ δ) (j : ℕ) :
    (traj.x j, traj.y j) ∈ Optimization.varProjSublevel φ r (traj.x 0) (traj.y 0) ε :=
  (Optimization.varProj_iterate_mem_sublevelSet hδ traj.x_succ
    (fun k ↦ (traj.armijo k).isNonmonotoneArmijoStep) traj.y_min
    traj.eps_pos traj.eps_sum traj.eps_le).2.1 j

/-- Vanishing primary increments `traj.α j • traj.s j → 0` and auxiliary increments
`traj.y (j + 1) - traj.y j → 0` under `VPALAssumption1` and `VPALAssumption2`. -/
theorem vpal_lemma2_increments {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {φ : E₁ → E₂ → ℝ} {r : E₂ → ℝ} {Z : E₁ → E₂} {δ ρ ε : ℝ}
    (traj : VPALInnerTrajectory φ r Z δ ρ ε) (hδ : 0 < δ)
    (hφ : Continuous (Function.uncurry φ)) (hr : ConvexOn ℝ Set.univ r)
    (ha1 : VPALAssumption1 φ r (traj.x 0) (traj.y 0) ε)
    (ha2 : VPALAssumption2 φ r Z (traj.x 0) (traj.y 0) ε) :
    Filter.Tendsto (fun j ↦ traj.α j • traj.s j) Filter.atTop (𝓝 0) ∧
      Filter.Tendsto (fun j ↦ traj.y (j + 1) - traj.y j) Filter.atTop (𝓝 0) := by
  rw [vpalAssumption1_iff] at ha1
  obtain ⟨N, _, Lz, hsub, _, _, hZ⟩ := (vpalAssumption2_iff φ r Z (traj.x 0) (traj.y 0) ε).mp ha2
  have harm : ∀ j, Optimization.IsNonmonotoneArmijoStep φ δ ρ (traj.epsSeq j)
      (traj.x j) (traj.s j) (traj.y j) (traj.α j) :=
    fun j ↦ (traj.armijo j).isNonmonotoneArmijoStep
  exact ⟨Optimization.tendsto_step_smul_dir_zero hδ ha1 hφ hr traj.x_succ harm traj.y_min
      traj.eps_pos traj.eps_sum traj.eps_le,
    Optimization.tendsto_aux_sub_zero hδ ha1 hφ hr (hsub.trans interior_subset) hZ traj.x_succ
      harm traj.y_min traj.y_eq traj.eps_pos traj.eps_sum traj.eps_le⟩

/-- Decay of Polak–Ribière parameters `β_PR → 0` and uniform boundedness of search directions
`‖traj.s j‖ ≤ R` when gradient norms stay uniformly bounded away from zero. -/
theorem vpal_lemma3_dir_bounded {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {φ : E₁ → E₂ → ℝ} {r : E₂ → ℝ} {Z : E₁ → E₂} {δ ρ ε : ℝ}
    (traj : VPALInnerTrajectory φ r Z δ ρ ε) (hδ : 0 < δ)
    (hφ : Continuous (Function.uncurry φ)) (hr : ConvexOn ℝ Set.univ r)
    (ha1 : VPALAssumption1 φ r (traj.x 0) (traj.y 0) ε)
    (ha2 : VPALAssumption2 φ r Z (traj.x 0) (traj.y 0) ε)
    (hτ : ∃ τ : ℝ, 0 < τ ∧ ∀ j, τ ≤ ‖traj.g j‖) :
    Filter.Tendsto (fun j ↦ Optimization.polakRibiereBeta (traj.g j) (traj.g (j + 1)))
        Filter.atTop (𝓝 0) ∧
      ∃ R : ℝ, 0 < R ∧ ∀ j, ‖traj.s j‖ ≤ R := by
  rw [vpalAssumption1_iff] at ha1
  obtain ⟨N, Lg, Lz, hsub, _, hgradLip, hZ⟩ :=
    (vpalAssumption2_iff φ r Z (traj.x 0) (traj.y 0) ε).mp ha2
  obtain ⟨τ, hτ_pos, hτ_ge⟩ := hτ
  have harm : ∀ j, Optimization.IsNonmonotoneArmijoStep φ δ ρ (traj.epsSeq j)
      (traj.x j) (traj.s j) (traj.y j) (traj.α j) :=
    fun j ↦ (traj.armijo j).isNonmonotoneArmijoStep
  have hsubN := hsub.trans interior_subset
  exact ⟨Optimization.tendsto_polakRibiereBeta_zero_of_grad_norm_ge hδ hτ_pos ha1 hφ hr hsubN hZ
      hgradLip traj.x_succ harm traj.y_min traj.y_eq traj.g_eq hτ_ge traj.s_succ
      traj.eps_pos traj.eps_sum traj.eps_le,
    Optimization.exists_norm_dir_le_of_grad_norm_ge hδ hτ_pos ha1 hφ hr hsubN hZ hgradLip
      traj.x_succ harm traj.y_min traj.y_eq traj.g_eq hτ_ge traj.s_succ
      traj.eps_pos traj.eps_sum traj.eps_le⟩

/-- Global inner-loop convergence: `liminf ‖traj.g j‖ = 0` and existence of a convergent
subsequence `(traj.x (sub k), traj.y (sub k)) → (xHat, yHat)` in the initial sublevel set to a
variable-projection stationary point. -/
theorem vpal_thm1_convergence {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {φ : E₁ → E₂ → ℝ} {r : E₂ → ℝ} {Z : E₁ → E₂} {δ ρ ε : ℝ}
    (traj : VPALInnerTrajectory φ r Z δ ρ ε) (hδ : 0 < δ) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (hφ : Continuous (Function.uncurry φ)) (hr : ConvexOn ℝ Set.univ r)
    (ha1 : VPALAssumption1 φ r (traj.x 0) (traj.y 0) ε)
    (ha2 : VPALAssumption2 φ r Z (traj.x 0) (traj.y 0) ε) :
    Filter.liminf (fun j ↦ ‖traj.g j‖) Filter.atTop = 0 ∧
      ∃ (sub : ℕ → ℕ) (xHat : E₁) (yHat : E₂),
        StrictMono sub ∧
        (xHat, yHat) ∈ Optimization.varProjSublevel φ r (traj.x 0) (traj.y 0) ε ∧
        Filter.Tendsto (fun k ↦ (traj.x (sub k), traj.y (sub k))) Filter.atTop
          (𝓝 (xHat, yHat)) ∧
        Optimization.IsVarProjStationary φ r xHat yHat := by
  rw [vpalAssumption1_iff] at ha1
  obtain ⟨N, Lg, Lz, hsub, hdiff, hgradLip, hZ⟩ :=
    (vpalAssumption2_iff φ r Z (traj.x 0) (traj.y 0) ε).mp ha2
  exact ⟨Optimization.liminf_grad_norm_eq_zero_of_varProjPR hδ hρ₀ hρ₁ ha1 hφ hr hsub hdiff hZ
      hgradLip traj.x_succ traj.armijo traj.y_min traj.y_eq traj.g_eq traj.s_succ
      traj.eps_pos traj.eps_sum traj.eps_le,
    Optimization.exists_subseq_tendsto_isVarProjStationary hδ hρ₀ hρ₁ ha1 hφ hr hsub hdiff hZ
      hgradLip traj.x_succ traj.armijo traj.y_min traj.y_eq traj.g_eq traj.s_succ
      traj.eps_pos traj.eps_sum traj.eps_le⟩

/-- Global minimality of subsequence limits under joint convexity of `Function.uncurry φ` and
convexity of `r`. -/
theorem vpal_thm1_convex_global {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {φ : E₁ → E₂ → ℝ} {r : E₂ → ℝ} {Z : E₁ → E₂} {δ ρ ε : ℝ}
    (traj : VPALInnerTrajectory φ r Z δ ρ ε) (hδ : 0 < δ) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (hφ : ConvexOn ℝ Set.univ (Function.uncurry φ)) (hr : ConvexOn ℝ Set.univ r)
    (ha1 : VPALAssumption1 φ r (traj.x 0) (traj.y 0) ε)
    (ha2 : VPALAssumption2 φ r Z (traj.x 0) (traj.y 0) ε) :
    ∃ (sub : ℕ → ℕ) (xHat : E₁) (yHat : E₂),
      StrictMono sub ∧
      (xHat, yHat) ∈ Optimization.varProjSublevel φ r (traj.x 0) (traj.y 0) ε ∧
      Filter.Tendsto (fun k ↦ (traj.x (sub k), traj.y (sub k))) Filter.atTop
        (𝓝 (xHat, yHat)) ∧
      Optimization.IsVarProjStationary φ r xHat yHat ∧
      IsMinOn (fun p : E₁ × E₂ ↦ Optimization.compositeObj φ r p.1 p.2)
        Set.univ (xHat, yHat) := by
  obtain ⟨sub, xHat, yHat, hsub_mono, hpHat_mem, hpHat_lim, hstat⟩ :=
    (vpal_thm1_convergence traj hδ hρ₀ hρ₁ hφ.locallyLipschitz.continuous hr ha1 ha2).2
  obtain ⟨N, _, _, hsubN, hdiff, _, _⟩ :=
    (vpalAssumption2_iff φ r Z (traj.x 0) (traj.y 0) ε).mp ha2
  exact ⟨sub, xHat, yHat, hsub_mono, hpHat_mem, hpHat_lim, hstat,
    Optimization.isMinOn_of_isVarProjStationary hφ hr
      (hdiff (xHat, yHat) (hsubN.trans interior_subset hpHat_mem)) hstat⟩

/-- Full-sequence convergence `(traj.x j, traj.y j) → (xHat, yHat)` to the unique global
minimizer under joint strict convexity of `Function.uncurry φ` and convexity of `r`. -/
theorem vpal_thm1_strictConvex_full_convergence {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {φ : E₁ → E₂ → ℝ} {r : E₂ → ℝ} {Z : E₁ → E₂} {δ ρ ε : ℝ}
    (traj : VPALInnerTrajectory φ r Z δ ρ ε) (hδ : 0 < δ) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (hφ : StrictConvexOn ℝ Set.univ (Function.uncurry φ)) (hr : ConvexOn ℝ Set.univ r)
    (ha1 : VPALAssumption1 φ r (traj.x 0) (traj.y 0) ε)
    (ha2 : VPALAssumption2 φ r Z (traj.x 0) (traj.y 0) ε) :
    ∃ (xHat : E₁) (yHat : E₂),
      Optimization.IsVarProjStationary φ r xHat yHat ∧
      IsMinOn (fun p : E₁ × E₂ ↦ Optimization.compositeObj φ r p.1 p.2)
        Set.univ (xHat, yHat) ∧
      (∀ x' y', IsMinOn (fun p : E₁ × E₂ ↦ Optimization.compositeObj φ r p.1 p.2)
        Set.univ (x', y') → x' = xHat ∧ y' = yHat) ∧
      Filter.Tendsto (fun j ↦ (traj.x j, traj.y j)) Filter.atTop (𝓝 (xHat, yHat)) := by
  rw [vpalAssumption1_iff] at ha1
  obtain ⟨N, Lg, Lz, hsub, hdiff, hgradLip, hZ⟩ :=
    (vpalAssumption2_iff φ r Z (traj.x 0) (traj.y 0) ε).mp ha2
  exact Optimization.tendsto_unique_min_of_strictConvex hδ hρ₀ hρ₁ ha1 hφ hr hsub hdiff hZ
    hgradLip traj.x_succ traj.armijo traj.y_min traj.y_eq traj.g_eq traj.s_succ
    traj.eps_pos traj.eps_sum traj.eps_le

end ConvergenceTheorems

/-! ### 4. Quadratic model helpers and positive non-vacuity witness -/

section Witnesses

private lemma euclid1_norm_sq (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ ^ 2 = x 0 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]

private lemma euclid1_inner (x y : EuclideanSpace ℝ (Fin 1)) : ⟪x, y⟫_ℝ = x 0 * y 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial, mul_comm]

private lemma quadModel_hasGradientAt (x y : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt (fun x' ↦ (1 / 2 : ℝ) * ‖x'‖ ^ 2 + (1 / 2 : ℝ) * ‖x' - y‖ ^ 2)
      (2 • x - y) x := by
  rw [hasGradientAt_iff_tendsto]
  have heq : (fun x' : EuclideanSpace ℝ (Fin 1) ↦
      ‖x' - x‖⁻¹ * ‖((1 / 2 : ℝ) * ‖x'‖ ^ 2 + (1 / 2 : ℝ) * ‖x' - y‖ ^ 2) -
        ((1 / 2 : ℝ) * ‖x‖ ^ 2 + (1 / 2 : ℝ) * ‖x - y‖ ^ 2) -
        ⟪2 • x - y, x' - x⟫_ℝ‖) = fun x' ↦ ‖x' - x‖ := by
    ext x'
    have hdiff : ((1 / 2 : ℝ) * ‖x'‖ ^ 2 + (1 / 2 : ℝ) * ‖x' - y‖ ^ 2) -
        ((1 / 2 : ℝ) * ‖x‖ ^ 2 + (1 / 2 : ℝ) * ‖x - y‖ ^ 2) -
        ⟪2 • x - y, x' - x⟫_ℝ = ‖x' - x‖ ^ 2 := by
      have hnorm1 : ‖x'‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, x' - x⟫_ℝ + ‖x' - x‖ ^ 2 := by
        calc ‖x'‖ ^ 2 = ‖x + (x' - x)‖ ^ 2 := by rw [add_sub_cancel]
          _ = ‖x‖ ^ 2 + 2 * ⟪x, x' - x⟫_ℝ + ‖x' - x‖ ^ 2 := norm_add_sq_real x (x' - x)
      have hnorm2 : ‖x' - y‖ ^ 2 = ‖x - y‖ ^ 2 + 2 * ⟪x - y, x' - x⟫_ℝ + ‖x' - x‖ ^ 2 := by
        calc ‖x' - y‖ ^ 2 = ‖(x - y) + (x' - x)‖ ^ 2 := by
              rw [show (x - y) + (x' - x) = x' - y by abel]
          _ = ‖x - y‖ ^ 2 + 2 * ⟪x - y, x' - x⟫_ℝ + ‖x' - x‖ ^ 2 :=
              norm_add_sq_real (x - y) (x' - x)
      rw [hnorm1, hnorm2, two_smul, inner_sub_left, inner_sub_left, inner_add_left]
      ring
    rw [hdiff, Real.norm_of_nonneg (sq_nonneg _), sq, ← mul_assoc]
    rcases eq_or_ne ‖x' - x‖ 0 with h0 | hne
    · rw [h0, mul_zero]
    · rw [inv_mul_cancel₀ hne, one_mul]
  rw [heq]
  exact tendsto_norm_sub_self x

private lemma quadModel_gradient (x y : EuclideanSpace ℝ (Fin 1)) :
    gradient (fun x' ↦ (1 / 2 : ℝ) * ‖x'‖ ^ 2 + (1 / 2 : ℝ) * ‖x' - y‖ ^ 2) x = 2 • x - y :=
  (quadModel_hasGradientAt x y).gradient

private lemma quadModel_strictConvexOn :
    StrictConvexOn ℝ Set.univ
      (Function.uncurry fun x y : EuclideanSpace ℝ (Fin 1) ↦
        (1 / 2 : ℝ) * ‖x‖ ^ 2 + (1 / 2 : ℝ) * ‖x - y‖ ^ 2) := by
  refine ⟨convex_univ, fun p _ q _ hpq a b ha hb hab ↦ ?_⟩
  have hdiff_pos : 0 < (p.1 0 - q.1 0) ^ 2 + ((p.1 0 - p.2 0) - (q.1 0 - q.2 0)) ^ 2 := by
    by_cases h1 : p.1 0 = q.1 0
    · have h2 : p.2 0 ≠ q.2 0 := fun h ↦ hpq (Prod.ext
        (by ext i; fin_cases i; exact h1) (by ext i; fin_cases i; exact h))
      have hpos : 0 < ((p.1 0 - p.2 0) - (q.1 0 - q.2 0)) ^ 2 :=
        sq_pos_of_ne_zero (by intro h; apply h2; linarith)
      linarith [sq_nonneg (p.1 0 - q.1 0)]
    · have hpos : 0 < (p.1 0 - q.1 0) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h1)
      linarith [sq_nonneg ((p.1 0 - p.2 0) - (q.1 0 - q.2 0))]
  have ha1 : 1 - a = b := by linarith
  have hb1 : 1 - b = a := by linarith
  have hpos : 0 < (1 / 2 : ℝ) * a * b *
      ((p.1 0 - q.1 0) ^ 2 + ((p.1 0 - p.2 0) - (q.1 0 - q.2 0)) ^ 2) := by positivity
  dsimp only [Function.uncurry, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  rw [euclid1_norm_sq, euclid1_norm_sq, euclid1_norm_sq,
    euclid1_norm_sq, euclid1_norm_sq, euclid1_norm_sq]
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  have hid :
      a * ((1 / 2 : ℝ) * p.1 0 ^ 2 + (1 / 2 : ℝ) * (p.1 0 - p.2 0) ^ 2) +
        b * ((1 / 2 : ℝ) * q.1 0 ^ 2 + (1 / 2 : ℝ) * (q.1 0 - q.2 0) ^ 2) -
        ((1 / 2 : ℝ) * (a * p.1 0 + b * q.1 0) ^ 2 +
          (1 / 2 : ℝ) * ((a * p.1 0 + b * q.1 0) - (a * p.2 0 + b * q.2 0)) ^ 2) =
      (1 / 2 : ℝ) * a * b *
        ((p.1 0 - q.1 0) ^ 2 + ((p.1 0 - p.2 0) - (q.1 0 - q.2 0)) ^ 2) := by
    calc
      a * ((1 / 2 : ℝ) * p.1 0 ^ 2 + (1 / 2 : ℝ) * (p.1 0 - p.2 0) ^ 2) +
          b * ((1 / 2 : ℝ) * q.1 0 ^ 2 + (1 / 2 : ℝ) * (q.1 0 - q.2 0) ^ 2) -
          ((1 / 2 : ℝ) * (a * p.1 0 + b * q.1 0) ^ 2 +
            (1 / 2 : ℝ) * ((a * p.1 0 + b * q.1 0) - (a * p.2 0 + b * q.2 0)) ^ 2)
        = (1 / 2 : ℝ) * (a * (1 - a) * p.1 0 ^ 2 + b * (1 - b) * q.1 0 ^ 2 -
            2 * a * b * p.1 0 * q.1 0 +
            (a * (1 - a) * (p.1 0 - p.2 0) ^ 2 + b * (1 - b) * (q.1 0 - q.2 0) ^ 2 -
              2 * a * b * (p.1 0 - p.2 0) * (q.1 0 - q.2 0))) := by ring
      _ = (1 / 2 : ℝ) * a * b *
            ((p.1 0 - q.1 0) ^ 2 + ((p.1 0 - p.2 0) - (q.1 0 - q.2 0)) ^ 2) := by
          rw [ha1, hb1]; ring
  linarith

private lemma quadModel_y_isMinOn (x : EuclideanSpace ℝ (Fin 1)) :
    IsMinOn (fun y' ↦ Optimization.compositeObj
      (fun u v : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2 + (1 / 2 : ℝ) * ‖u - v‖ ^ 2)
      (fun _ ↦ 0) x y') Set.univ x := by
  intro y' _
  simp only [Optimization.compositeObj_def, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, add_zero]
  exact le_add_of_nonneg_right (by positivity)

private lemma quadModel_assumption1 :
    let E := EuclideanSpace ℝ (Fin 1)
    let φ : E → E → ℝ := fun x y ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 + (1 / 2 : ℝ) * ‖x - y‖ ^ 2
    let x₀ : E := WithLp.toLp 2 (fun _ ↦ 1)
    VPALAssumption1 φ (fun _ ↦ 0) x₀ x₀ 1 := by
  intro E φ x₀
  rw [vpalAssumption1_iff, Metric.isBounded_iff_subset_closedBall (0 : E × E)]
  refine ⟨4, fun p hp ↦ ?_⟩
  rw [Optimization.mem_varProjSublevel_iff] at hp
  have hx₀_sq : ‖x₀‖ ^ 2 = 1 := by rw [euclid1_norm_sq]; norm_num [x₀]
  have hle : (1 / 2 : ℝ) * ‖p.1‖ ^ 2 + (1 / 2 : ℝ) * ‖p.1 - p.2‖ ^ 2 ≤ 3 / 2 := by
    dsimp only [φ] at hp
    rw [sub_self, norm_zero, hx₀_sq] at hp
    linarith
  have hx_le : ‖p.1‖ ≤ 2 := by
    have hsq : ‖p.1‖ ^ 2 ≤ (2 : ℝ) ^ 2 := by nlinarith [sq_nonneg ‖p.1 - p.2‖]
    exact (abs_le_of_sq_le_sq' hsq (by norm_num)).2
  have hxy_le : ‖p.1 - p.2‖ ≤ 2 := by
    have hsq : ‖p.1 - p.2‖ ^ 2 ≤ (2 : ℝ) ^ 2 := by nlinarith [sq_nonneg ‖p.1‖]
    exact (abs_le_of_sq_le_sq' hsq (by norm_num)).2
  have hy_le : ‖p.2‖ ≤ 4 := calc
    ‖p.2‖ = ‖p.1 - (p.1 - p.2)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖p.1‖ + ‖p.1 - p.2‖ := norm_sub_le _ _
    _ ≤ 2 + 2 := add_le_add hx_le hxy_le
    _ = 4 := by norm_num
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
  exact max_le (by linarith) hy_le

private lemma quadModel_assumption2 :
    let E := EuclideanSpace ℝ (Fin 1)
    let φ : E → E → ℝ := fun x y ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 + (1 / 2 : ℝ) * ‖x - y‖ ^ 2
    let x₀ : E := WithLp.toLp 2 (fun _ ↦ 1)
    VPALAssumption2 φ (fun _ ↦ 0) (fun x ↦ x) x₀ x₀ 1 := by
  intro E φ x₀
  rw [vpalAssumption2_iff]
  refine ⟨Set.univ, 3, 1, by rw [interior_univ]; exact Set.subset_univ _,
    fun p _ ↦ (quadModel_hasGradientAt p.1 p.2).differentiableAt, ?_, ?_⟩
  · refine LipschitzOnWith.of_dist_le_mul fun p _ q _ ↦ ?_
    rw [quadModel_gradient p.1 p.2, quadModel_gradient q.1 q.2, dist_eq_norm, NNReal.coe_ofNat]
    have hrew : (2 • p.1 - p.2) - (2 • q.1 - q.2) =
        (2 : ℝ) • (p.1 - q.1) - (p.2 - q.2) := by
      rw [two_smul, two_smul, two_smul ℝ]; abel
    rw [hrew]
    calc ‖(2 : ℝ) • (p.1 - q.1) - (p.2 - q.2)‖
        ≤ ‖(2 : ℝ) • (p.1 - q.1)‖ + ‖p.2 - q.2‖ := norm_sub_le _ _
      _ = 2 * dist p.1 q.1 + dist p.2 q.2 := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num), dist_eq_norm, dist_eq_norm]
      _ ≤ 3 * max (dist p.1 q.1) (dist p.2 q.2) := by
          linarith [le_max_left (dist p.1 q.1) (dist p.2 q.2),
            le_max_right (dist p.1 q.1) (dist p.2 q.2)]
      _ = 3 * dist p q := by rw [Prod.dist_eq]
  · exact LipschitzOnWith.of_dist_le_mul fun x₁ _ x₂ _ ↦ by rw [NNReal.coe_one, one_mul]

private lemma quadModel_epsSeq_summable :
    Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + 2)) := by
  have heq : (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + 2)) = fun j : ℕ ↦ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ j := by
    ext j; ring
  rw [heq]
  exact summable_geometric_two.mul_left (1 / 4 : ℝ)

private lemma quadModel_epsSeq_tsum_le :
    (∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 2)) ≤ 1 := by
  have heq : (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + 2)) = fun j : ℕ ↦ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ j := by
    ext j; ring
  rw [heq, tsum_mul_left, tsum_geometric_two]
  norm_num

/-- Positive strictly convex witness on `EuclideanSpace ℝ (Fin 1)` instantiating
`VPALInnerTrajectory`, `VPALAssumption1`, `VPALAssumption2`, and
`vpal_thm1_strictConvex_full_convergence` with convergence to the unique minimizer `(0, 0)`. -/
theorem vpalInnerTrajectory_quadratic_witness :
    let E := EuclideanSpace ℝ (Fin 1)
    let φ : E → E → ℝ := fun x y ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 + (1 / 2 : ℝ) * ‖x - y‖ ^ 2
    let r : E → ℝ := fun _ ↦ 0
    let Z : E → E := fun x ↦ x
    let x₀ : E := WithLp.toLp 2 (fun _ ↦ 1)
    ∃ traj : VPALInnerTrajectory φ r Z (1 / 8) (1 / 2) 1,
      traj.x 0 = x₀ ∧
      traj.y 0 = x₀ ∧
      StrictConvexOn ℝ Set.univ (Function.uncurry φ) ∧
      ConvexOn ℝ Set.univ r ∧
      VPALAssumption1 φ r (traj.x 0) (traj.y 0) 1 ∧
      VPALAssumption2 φ r Z (traj.x 0) (traj.y 0) 1 ∧
      Optimization.IsVarProjStationary φ r 0 0 ∧
      Filter.Tendsto (fun j ↦ (traj.x j, traj.y j)) Filter.atTop (𝓝 ((0 : E), (0 : E))) := by
  intro E φ r Z x₀
  let traj : VPALInnerTrajectory φ r Z (1 / 8) (1 / 2) 1 :=
    { x := fun j ↦ if j = 0 then x₀ else 0
      s := fun j ↦ if j = 0 then -x₀ else 0
      g := fun j ↦ if j = 0 then x₀ else 0
      y := fun j ↦ if j = 0 then x₀ else 0
      α := fun _ ↦ 1
      epsSeq := fun j ↦ (1 / 2 : ℝ) ^ (j + 2)
      x_succ := fun j ↦ by
        cases j with
        | zero => simp [smul_neg]
        | succ k => simp
      y_min := fun _ ↦ quadModel_y_isMinOn 0
      y_eq := fun j ↦ by simp [Z]
      g_eq := fun j ↦ by
        cases j with
        | zero =>
          simp only [↓reduceIte]; dsimp only [φ]
          rw [quadModel_gradient x₀ x₀, two_smul, add_sub_cancel_right]
        | succ k =>
          simp only [Nat.succ_ne_zero, ↓reduceIte]; dsimp only [φ]
          rw [quadModel_gradient 0 0, smul_zero, sub_zero]
      s_zero := rfl
      s_succ := fun j ↦ by simp [Optimization.polakRibiereBeta_def]
      armijo := fun j ↦ by
        refine ⟨0, by simp, ?_, fun k hk ↦ False.elim (Nat.not_lt_zero k hk)⟩
        cases j with
        | zero =>
          have hx₀_sq : ‖x₀‖ ^ 2 = 1 := by rw [euclid1_norm_sq]; norm_num [x₀]
          dsimp only [φ]
          simp only [↓reduceIte, pow_zero, one_smul, smul_neg, add_neg_cancel, norm_zero, ne_eq,
            OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_sub, norm_neg,
            hx₀_sq, zero_add, sub_self, add_zero]
          norm_num
        | succ k =>
          dsimp only [φ]
          simp only [Nat.succ_ne_zero, ↓reduceIte, pow_zero, one_smul, add_zero, sub_self,
            norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
            zero_add]
          positivity
      eps_pos := fun j ↦ by positivity
      eps_sum := quadModel_epsSeq_summable
      eps_le := quadModel_epsSeq_tsum_le }
  have ha1 : VPALAssumption1 φ r (traj.x 0) (traj.y 0) 1 := quadModel_assumption1
  have ha2 : VPALAssumption2 φ r Z (traj.x 0) (traj.y 0) 1 := quadModel_assumption2
  have hr_cvx : ConvexOn ℝ Set.univ r := convexOn_const 0 convex_univ
  have hstat0 : Optimization.IsVarProjStationary φ r 0 0 := by
    rw [Optimization.isVarProjStationary_iff]
    refine ⟨by rw [quadModel_gradient 0 0, smul_zero, sub_zero], fun y' _ ↦ ?_⟩
    have hmin0 := quadModel_y_isMinOn 0 (Set.mem_univ y')
    rw [Set.mem_ofPred_eq] at hmin0 ⊢
    exact hmin0
  obtain ⟨xHat, yHat, _, _, huniq, hlim⟩ :=
    vpal_thm1_strictConvex_full_convergence traj (by norm_num) (by norm_num) (by norm_num)
      quadModel_strictConvexOn hr_cvx ha1 ha2
  have h0_min : IsMinOn (fun p : E × E ↦ Optimization.compositeObj φ r p.1 p.2)
      Set.univ ((0 : E), (0 : E)) := by
    rintro ⟨u, v⟩ _
    rw [Set.mem_ofPred_eq]
    dsimp only [Optimization.compositeObj_def, φ, r]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      sub_self, add_zero]
    have h1 : (0 : ℝ) ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 := by positivity
    have h2 : (0 : ℝ) ≤ (1 / 2 : ℝ) * ‖u - v‖ ^ 2 := by positivity
    linarith
  obtain ⟨hx_eq, hy_eq⟩ := huniq 0 0 h0_min
  rw [← hx_eq, ← hy_eq] at hlim
  exact ⟨traj, rfl, rfl, quadModel_strictConvexOn, hr_cvx, ha1, ha2, hstat0, hlim⟩

private noncomputable def chooseBacktrackAlpha
    (φ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
    (δ ρ epsJ : ℝ) (x s y : EuclideanSpace ℝ (Fin 1))
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (heps : 0 < epsJ)
    (hcont : Continuous (fun x' ↦ φ x' y)) : ℝ :=
  Classical.choose
    (Optimization.exists_backtrackingNonmonotoneArmijo φ δ ρ epsJ x s y hρ₀ hρ₁ heps hcont)

private lemma chooseBacktrackAlpha_spec
    (φ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
    (δ ρ epsJ : ℝ) (x s y : EuclideanSpace ℝ (Fin 1))
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (heps : 0 < epsJ)
    (hcont : Continuous (fun x' ↦ φ x' y)) :
    Optimization.IsBacktrackingNonmonotoneArmijo φ δ ρ epsJ x s y
        (chooseBacktrackAlpha φ δ ρ epsJ x s y hρ₀ hρ₁ heps hcont) ∧
      0 < chooseBacktrackAlpha φ δ ρ epsJ x s y hρ₀ hρ₁ heps hcont :=
  ⟨(Classical.choose_spec
      (Optimization.exists_backtrackingNonmonotoneArmijo
        φ δ ρ epsJ x s y hρ₀ hρ₁ heps hcont)).1,
    (Classical.choose_spec
      (Optimization.exists_backtrackingNonmonotoneArmijo
        φ δ ρ epsJ x s y hρ₀ hρ₁ heps hcont)).2.1⟩

private noncomputable def minusSignState
    (φ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 1)) (hcont : ∀ y, Continuous (fun x' ↦ φ x' y)) :
    ℕ → (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ×
      EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
  | 0 =>
    let g₀ := gradient (fun x' ↦ φ x' x₀) x₀
    (x₀, x₀, g₀, -g₀)
  | j + 1 =>
    let st := minusSignState φ x₀ hcont j
    let αj := chooseBacktrackAlpha φ (1 / 8) (1 / 2) ((1 / 2 : ℝ) ^ (j + 2))
      st.1 st.2.2.2 st.2.1 (by norm_num) (by norm_num) (by positivity) (hcont st.2.1)
    let xNext := st.1 - αj • st.2.2.2
    let yNext := xNext
    let gNext := gradient (fun x' ↦ φ x' yNext) xNext
    let sNext := -gNext + Optimization.polakRibiereBeta st.2.2.1 gNext • st.2.2.2
    (xNext, yNext, gNext, sNext)

/-- Formal counterexample refuting the literal minus-sign update `x (j + 1) = x j - α j • s j`
in Algorithm 2: on a strictly convex quadratic model on `EuclideanSpace ℝ (Fin 1)` satisfying
Assumptions 1–2 and backtracking nonmonotone Armijo step selection, the iterate `(x 1, y 1)` exits
the sublevel set and no subsequence converges to any stationary point. -/
theorem vpal_minus_sign_counterexample :
    let E := EuclideanSpace ℝ (Fin 1)
    let φ : E → E → ℝ := fun x y ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 + (1 / 2 : ℝ) * ‖x - y‖ ^ 2
    let r : E → ℝ := fun _ ↦ 0
    let Z : E → E := fun x ↦ x
    let δ : ℝ := 1 / 8
    let ρ : ℝ := 1 / 2
    let epsSeq : ℕ → ℝ := fun j ↦ (1 / 2 : ℝ) ^ (j + 2)
    let ε : ℝ := 1
    ∃ (x s g : ℕ → E) (y : ℕ → E) (α : ℕ → ℝ),
      x 0 = WithLp.toLp 2 (fun _ ↦ 1) ∧
      y 0 = WithLp.toLp 2 (fun _ ↦ 1) ∧
      StrictConvexOn ℝ Set.univ (Function.uncurry φ) ∧
      ConvexOn ℝ Set.univ r ∧
      VPALAssumption1 φ r (x 0) (y 0) ε ∧
      VPALAssumption2 φ r Z (x 0) (y 0) ε ∧
      (∀ j, x (j + 1) = x j - α j • s j) ∧
      (∀ j, Optimization.IsBacktrackingNonmonotoneArmijo
        φ δ ρ (epsSeq j) (x j) (s j) (y j) (α j)) ∧
      (∀ j, y (j + 1) = Z (x (j + 1))) ∧
      (∀ j, IsMinOn
        (fun y' ↦ Optimization.compositeObj φ r (x (j + 1)) y') Set.univ (y (j + 1))) ∧
      (∀ j, g j = gradient (fun x' ↦ φ x' (y j)) (x j)) ∧
      s 0 = -g 0 ∧
      (∀ j, s (j + 1) =
        -g (j + 1) + Optimization.polakRibiereBeta (g j) (g (j + 1)) • s j) ∧
      (∀ j, 0 < epsSeq j) ∧
      Summable epsSeq ∧
      ∑' j, epsSeq j ≤ ε ∧
      (x 1, y 1) ∉ Optimization.varProjSublevel φ r (x 0) (y 0) ε ∧
      ¬ ∃ (sub : ℕ → ℕ) (xHat : E) (yHat : E),
        StrictMono sub ∧
        Filter.Tendsto (fun k ↦ (x (sub k), y (sub k))) Filter.atTop (𝓝 (xHat, yHat)) ∧
        Optimization.IsVarProjStationary φ r xHat yHat := by
  intro E φ r Z δ ρ epsSeq ε
  have hcont : ∀ y : E, Continuous (fun x' ↦ φ x' y) := fun y ↦
    ((continuous_const.mul (continuous_norm.pow 2)).add
      (continuous_const.mul ((continuous_norm.comp (continuous_id.sub continuous_const)).pow 2)))
  let x₀ : E := WithLp.toLp 2 (fun _ ↦ 1)
  let st := minusSignState φ x₀ hcont
  let x : ℕ → E := fun j ↦ (st j).1
  let y : ℕ → E := fun j ↦ (st j).2.1
  let g : ℕ → E := fun j ↦ (st j).2.2.1
  let s : ℕ → E := fun j ↦ (st j).2.2.2
  let α : ℕ → ℝ := fun j ↦ chooseBacktrackAlpha φ δ ρ (epsSeq j) (x j) (s j) (y j)
    (by norm_num) (by norm_num) (by positivity) (hcont (y j))
  have harm : ∀ j, Optimization.IsBacktrackingNonmonotoneArmijo
      φ δ ρ (epsSeq j) (x j) (s j) (y j) (α j) := fun j ↦
    (chooseBacktrackAlpha_spec φ δ ρ (epsSeq j) (x j) (s j) (y j)
      (by norm_num) (by norm_num) (by positivity) (hcont (y j))).1
  have hα_pos : ∀ j, 0 < α j := fun j ↦
    (chooseBacktrackAlpha_spec φ δ ρ (epsSeq j) (x j) (s j) (y j)
      (by norm_num) (by norm_num) (by positivity) (hcont (y j))).2
  have hx_succ : ∀ j, x (j + 1) = x j - α j • s j := fun _ ↦ rfl
  have hy_succ : ∀ j, y (j + 1) = Z (x (j + 1)) := fun _ ↦ rfl
  have hg_eq : ∀ j, g j = gradient (fun x' ↦ φ x' (y j)) (x j) := fun j ↦ by
    cases j <;> rfl
  have hs_zero : s 0 = -g 0 := rfl
  have hs_succ : ∀ j, s (j + 1) =
      -g (j + 1) + Optimization.polakRibiereBeta (g j) (g (j + 1)) • s j := fun _ ↦ rfl
  have hg₀ : g 0 = x₀ := by
    rw [hg_eq 0, show x 0 = x₀ from rfl, show y 0 = x₀ from rfl,
      quadModel_gradient x₀ x₀, two_smul, add_sub_cancel_right]
  have hx₀_sq : ‖x₀‖ ^ 2 = 1 := by rw [euclid1_norm_sq]; norm_num [x₀]
  have hα₀ : α 0 = 1 := by
    obtain ⟨m, hm_eq, _, hm_min⟩ := (Optimization.isBacktrackingNonmonotoneArmijo_iff
      φ δ ρ (epsSeq 0) (x 0) (s 0) (y 0) (α 0)).mp (harm 0)
    have hm_zero : m = 0 := by
      by_contra hm_ne
      have hfail := hm_min 0 (Nat.pos_of_ne_zero hm_ne)
      have hs₀ : s 0 = -x₀ := by rw [hs_zero, hg₀]
      dsimp only [φ, δ, ρ, epsSeq] at hfail
      rw [show x 0 = x₀ from rfl, show y 0 = x₀ from rfl, hs₀] at hfail
      simp only [pow_zero, one_smul, smul_neg, add_neg_cancel, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_sub, norm_neg,
        hx₀_sq, zero_add, sub_self, add_zero] at hfail
      norm_num at hfail
    rw [hm_eq, hm_zero, pow_zero]
  have hnot_sublevel : (x 1, y 1) ∉ Optimization.varProjSublevel φ r (x 0) (y 0) ε := by
    rw [Optimization.mem_varProjSublevel_iff]
    have hx₁ : x 1 = (2 : ℝ) • x₀ := by
      rw [hx_succ 0, hα₀, one_smul, hs_zero, hg₀, show x 0 = x₀ from rfl, sub_neg_eq_add,
        ← two_smul ℝ]
    have hy₁ : y 1 = (2 : ℝ) • x₀ := by rw [hy_succ 0]; exact hx₁
    have h2x₀_sq : ‖(2 : ℝ) • x₀‖ ^ 2 = 4 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow, hx₀_sq]; norm_num
    dsimp only [φ, r, ε]
    rw [hx₁, hy₁, show x 0 = x₀ from rfl, show y 0 = x₀ from rfl]
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, add_zero, hx₀_sq, h2x₀_sq]
    norm_num
  have hinv : ∀ j, 1 ≤ (x j) 0 ∧ y j = x j ∧ (s j) 0 < 0 := fun j ↦ by
    induction j with
    | zero =>
      have hx₀_coord : x₀ 0 = 1 := rfl
      refine ⟨by rw [show x 0 = x₀ from rfl, hx₀_coord], rfl, ?_⟩
      rw [hs_zero, hg₀, PiLp.neg_apply, hx₀_coord]
      norm_num
    | succ k ih =>
      rcases ih with ⟨hx_ge, hy_eq, hs_neg⟩
      have hx_coord : (x (k + 1)) 0 = (x k) 0 - α k * (s k) 0 := by
        rw [hx_succ k, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      have hαs_neg : α k * (s k) 0 < 0 := mul_neg_of_pos_of_neg (hα_pos k) hs_neg
      have hx_gt : (x k) 0 < (x (k + 1)) 0 := by linarith
      have hx_succ_ge : 1 ≤ (x (k + 1)) 0 := by linarith
      have hy_succ_eq : y (k + 1) = x (k + 1) := hy_succ k
      have hgk : g k = x k := by
        rw [hg_eq k, hy_eq, quadModel_gradient (x k) (x k), two_smul, add_sub_cancel_right]
      have hgk1 : g (k + 1) = x (k + 1) := by
        rw [hg_eq (k + 1), hy_succ_eq, quadModel_gradient (x (k + 1)) (x (k + 1)),
          two_smul, add_sub_cancel_right]
      have hbeta_pos : 0 < Optimization.polakRibiereBeta (g k) (g (k + 1)) := by
        rw [Optimization.polakRibiereBeta_def, hgk, hgk1, euclid1_inner, euclid1_norm_sq,
          PiLp.sub_apply]
        have hx_pos : 0 < (x (k + 1)) 0 := by linarith
        have hdiff_pos : 0 < (x (k + 1)) 0 - (x k) 0 := sub_pos.mpr hx_gt
        have hden_pos : 0 < (x k) 0 ^ 2 := sq_pos_of_pos (by linarith)
        positivity
      have hs_succ_neg : (s (k + 1)) 0 < 0 := by
        rw [hs_succ k, hgk1, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
        have hprod_neg : Optimization.polakRibiereBeta (g k) (x (k + 1)) * (s k) 0 < 0 := by
          rw [← hgk1]; exact mul_neg_of_pos_of_neg hbeta_pos hs_neg
        linarith
      exact ⟨hx_succ_ge, hy_succ_eq, hs_succ_neg⟩
  have hno_stat : ¬ ∃ (sub : ℕ → ℕ) (xHat : E) (yHat : E),
      StrictMono sub ∧
      Filter.Tendsto (fun k ↦ (x (sub k), y (sub k))) Filter.atTop (𝓝 (xHat, yHat)) ∧
      Optimization.IsVarProjStationary φ r xHat yHat := by
    rintro ⟨sub, xHat, yHat, _, hlim, hstat⟩
    rw [Optimization.isVarProjStationary_iff] at hstat
    have hgrad_hat : 2 • xHat - yHat = 0 := by
      have h1 := hstat.1
      dsimp only [φ] at h1
      rwa [quadModel_gradient xHat yHat] at h1
    have hy_hat_min := hstat.2 (Set.mem_univ xHat)
    rw [Set.mem_ofPred_eq] at hy_hat_min
    dsimp only [φ, r] at hy_hat_min
    rw [sub_self, norm_zero] at hy_hat_min
    have hxy_zero : ‖xHat - yHat‖ ^ 2 ≤ 0 := by linarith
    have hx_eq_y : xHat = yHat := sub_eq_zero.mp (norm_eq_zero.mp
      (sq_eq_zero_iff.mp (le_antisymm hxy_zero (sq_nonneg _))))
    have hxHat_zero : xHat = 0 := by
      rw [← hx_eq_y, two_smul, add_sub_cancel_right] at hgrad_hat
      exact hgrad_hat
    have hx_lim : Filter.Tendsto (fun k ↦ x (sub k)) Filter.atTop (𝓝 0) := by
      rw [← hxHat_zero]
      exact continuous_fst.continuousAt.tendsto.comp hlim
    have hcoord_lim : Filter.Tendsto (fun k ↦ (x (sub k)) 0) Filter.atTop (𝓝 (0 : ℝ)) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_zero_iff_norm_tendsto_zero.mp hx_lim)
        (Eventually.of_forall fun k ↦ norm_nonneg _) (Eventually.of_forall fun k ↦ ?_)
      simpa using PiLp.norm_apply_le (x (sub k)) 0
    have h1_le_0 : (1 : ℝ) ≤ 0 :=
      ge_of_tendsto hcoord_lim (Eventually.of_forall fun k ↦ (hinv (sub k)).1)
    norm_num at h1_le_0
  exact ⟨x, s, g, y, α, rfl, rfl, quadModel_strictConvexOn, convexOn_const 0 convex_univ,
    quadModel_assumption1, quadModel_assumption2, hx_succ, harm, hy_succ,
    fun j ↦ quadModel_y_isMinOn (x (j + 1)), hg_eq, hs_zero, hs_succ,
    fun j ↦ by positivity, quadModel_epsSeq_summable, quadModel_epsSeq_tsum_le,
    hnot_sublevel, hno_stat⟩

end Witnesses

end Papers.arxiv_2502_20304

end
