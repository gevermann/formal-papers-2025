module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fanchen Meng, "The vanishing viscosity process
   for an eikonal equation in the radially symmetric setting", arXiv:2508.13230 (v1, 2025-08-17),
   https://arxiv.org/abs/2508.13230. Original paper copyright (c) 2025 Fanchen Meng, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Analysis.Viscosity.Semijet
public import PaperLib.Analysis.Viscosity.StationaryHJ
public import TauCeti.Analysis.Calculus.Gradient

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Comparison Principle and Uniqueness for Homogeneous-Dirichlet Eikonal Viscosity Solutions

This module formalizes Section 5 (up to the strictly positive uniqueness example) of Fanchen Meng,
*The vanishing viscosity process for an eikonal equation in the radially symmetric setting*
(`arXiv:2508.13230v1`), establishing the viscosity comparison principle and uniqueness theory for
the homogeneous-Dirichlet eikonal boundary value problem
$$
\begin{cases}
  \|Du(x)\| = f(x) & \text{in } U, \\
  u(x) = 0 & \text{on } \partial U,
\end{cases}
$$
on an open bounded subset $U$ of a finite-dimensional real inner product space $E$ with continuous
nonnegative right-hand side $f : E \to \mathbb{R}$.

## Main declarations

* `Papers.arxiv_2508_13230.IsDirichletEikonalSubsolution`,
  `Papers.arxiv_2508_13230.IsDirichletEikonalSupersolution`,
  `Papers.arxiv_2508_13230.IsDirichletEikonalSolution`: viscosity subsolutions, supersolutions,
  and solutions of the homogeneous-Dirichlet eikonal equation in
  $\mathrm{BUC}(U) \cap C(\overline{U})$, with unfolding lemmas, boundary vanishing
  `IsDirichletEikonalSolution.eq_zero_of_mem_frontier`, and positive-scaling invariance
  `IsDirichletEikonalSubsolution.const_mul`, `IsDirichletEikonalSupersolution.const_mul`,
  `IsDirichletEikonalSolution.const_mul`.
* `Papers.arxiv_2508_13230.norm_gradient_real_eq_abs_deriv`,
  `Papers.arxiv_2508_13230.buc_of_continuousOn_closure`,
  `Papers.arxiv_2508_13230.isDirichletEikonalSubsolution_iff_touchesFromAboveOn`,
  `Papers.arxiv_2508_13230.isDirichletEikonalSupersolution_iff_touchesFromBelowOn`,
  `Papers.arxiv_2508_13230.isDirichletEikonalSubsolution_iff_isStationaryHJSubsolutionOn`,
  `Papers.arxiv_2508_13230.isDirichletEikonalSupersolution_iff_isStationaryHJSupersolutionOn`,
  `Papers.arxiv_2508_13230.isDirichletEikonalSolution_iff_isStationaryHJSolutionOn`:
  one-dimensional gradient norm identity, bounded uniform continuity on bounded finite-dimensional
  domains, equivalence with pointwise $C^1$ touching test functions, and equivalence with
  `Viscosity.IsStationaryHJSubsolutionOn`, `Viscosity.IsStationaryHJSupersolutionOn`, and
  `Viscosity.IsStationaryHJSolutionOn`.
* `le_of_isDirichletEikonalSubsolution_of_isDirichletEikonalSupersolution`,
  `le_on_closure_of_isDirichletEikonalSubsolution_of_isDirichletEikonalSupersolution`, and
  `Papers.arxiv_2508_13230.le_of_isDirichletEikonalSolution`: doubling-of-variables comparison
  principle controlling $u \le v$ on $U$ (and $\overline{U}$) from $u \le v$ on
  $\{x \in U \mid f(x) = 0\}$.
* `Papers.arxiv_2508_13230.eqOn_of_isDirichletEikonalSolution`,
  `Papers.arxiv_2508_13230.eqOn_closure_of_isDirichletEikonalSolution`,
  `Papers.arxiv_2508_13230.eqOn_of_isDirichletEikonalSolution_of_pos`,
  `Papers.arxiv_2508_13230.eqOn_closure_of_isDirichletEikonalSolution_of_pos`,
  `Papers.arxiv_2508_13230.existsUnique_on_of_isDirichletEikonalSolution_of_pos`: uniqueness of
  viscosity solutions determined by the zero set $\{x \in U \mid f(x) = 0\}$, and unconditional
  uniqueness (and existence-implies-uniqueness) when $f > 0$ on $U$.
* `Papers.arxiv_2508_13230.example55Sol`, `Papers.arxiv_2508_13230.example55Sol_eq_one_sub_abs`,
  `Papers.arxiv_2508_13230.isDirichletEikonalSolution_example55Sol`,
  `Papers.arxiv_2508_13230.eqOn_example55Sol_of_isDirichletEikonalSolution`,
  `Papers.arxiv_2508_13230.eqOn_Icc_example55Sol_of_isDirichletEikonalSolution`,
  `Papers.arxiv_2508_13230.exists_unique_isDirichletEikonalSolution_example55`,
  `Papers.arxiv_2508_13230.isStationaryHJSolutionOn_example55_fin1`: the explicit
  tent solution $u(x) = 1 - |x|$ on $(-1, 1)$ for $f \equiv 1$, its uniqueness, and its
  stationary Hamilton–Jacobi bridge on `EuclideanSpace ℝ (Fin 1)`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2508.13230v1`, Section 5,
lines 521–665 and `figure_1.tex`):
* Definition 5.1 and `\label{eikonal2}`: `IsDirichletEikonalSubsolution`,
  `IsDirichletEikonalSupersolution`, `IsDirichletEikonalSolution`,
  `IsDirichletEikonalSolution.eq_zero_of_mem_frontier`, `buc_of_continuousOn_closure`,
  `isDirichletEikonalSubsolution_iff_touchesFromAboveOn`,
  `isDirichletEikonalSupersolution_iff_touchesFromBelowOn`,
  `isDirichletEikonalSubsolution_iff_isStationaryHJSubsolutionOn`,
  `isDirichletEikonalSupersolution_iff_isStationaryHJSupersolutionOn`,
  `isDirichletEikonalSolution_iff_isStationaryHJSolutionOn`.
* Theorem 5.2 and `\label{eikonal3}`: `IsDirichletEikonalSubsolution.const_mul`,
  `IsDirichletEikonalSupersolution.const_mul`, `IsDirichletEikonalSolution.const_mul`,
  `le_on_closure_of_isDirichletEikonalSubsolution_of_isDirichletEikonalSupersolution`,
  `le_of_isDirichletEikonalSubsolution_of_isDirichletEikonalSupersolution`,
  `le_of_isDirichletEikonalSolution`.
* Corollary 5.3: `eqOn_of_isDirichletEikonalSolution`,
  `eqOn_closure_of_isDirichletEikonalSolution`.
* Corollary 5.4: `eqOn_of_isDirichletEikonalSolution_of_pos`,
  `eqOn_closure_of_isDirichletEikonalSolution_of_pos`,
  `existsUnique_on_of_isDirichletEikonalSolution_of_pos`.
* Example 5.5, and Figure 5.1 (`figure_1.tex`): `example55Sol`,
  `example55Sol_eq_one_sub_abs`, `isDirichletEikonalSolution_example55Sol`,
  `eqOn_example55Sol_of_isDirichletEikonalSolution`,
  `eqOn_Icc_example55Sol_of_isDirichletEikonalSolution`,
  `exists_unique_isDirichletEikonalSolution_example55`,
  `isStationaryHJSolutionOn_example55_fin1`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_13230

open Bornology Filter InnerProductSpace Metric Set Topology TauCeti.PDE
open scoped Gradient

/-! ### Section 1: Homogeneous-Dirichlet Eikonal Viscosity Solutions -/

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Viscosity subsolution $u \in \mathrm{BUC}(U) \cap C(\overline{U})$ of the homogeneous-Dirichlet
eikonal boundary value problem $\|Du\| = f(x)$ in $U$, $u \le 0$ on $\partial U$: whenever
$\varphi \in C^1(U)$ and $u - \varphi$ has a local maximum on $U$ at $x_0 \in U$, one has
$\|\nabla \varphi(x_0)\| - f(x_0) \le 0$. -/
def IsDirichletEikonalSubsolution (U : Set E) (f u : E → ℝ) : Prop :=
  ContinuousOn u (closure U) ∧ UniformContinuousOn u U ∧ Bornology.IsBounded (u '' U) ∧
    (∀ x₀ ∈ U, ∀ φ : E → ℝ, ContDiffOn ℝ 1 φ U → IsLocalMaxOn (u - φ) U x₀ →
      ‖∇ φ x₀‖ - f x₀ ≤ 0) ∧
    ∀ x ∈ frontier U, u x ≤ 0

/-- Viscosity supersolution $u \in \mathrm{BUC}(U) \cap C(\overline{U})$ of the
homogeneous-Dirichlet eikonal boundary value problem $\|Du\| = f(x)$ in $U$, $u \ge 0$ on
$\partial U$: whenever $\psi \in C^1(U)$ and $u - \psi$ has a local minimum on $U$ at
$x_0 \in U$, one has $0 \le \|\nabla \psi(x_0)\| - f(x_0)$. -/
def IsDirichletEikonalSupersolution (U : Set E) (f u : E → ℝ) : Prop :=
  ContinuousOn u (closure U) ∧ UniformContinuousOn u U ∧ Bornology.IsBounded (u '' U) ∧
    (∀ x₀ ∈ U, ∀ ψ : E → ℝ, ContDiffOn ℝ 1 ψ U → IsLocalMinOn (u - ψ) U x₀ →
      0 ≤ ‖∇ ψ x₀‖ - f x₀) ∧
    ∀ x ∈ frontier U, 0 ≤ u x

/-- Viscosity solution of the homogeneous-Dirichlet eikonal boundary value problem $\|Du\| = f(x)$
in $U$, $u = 0$ on $\partial U$: simultaneously a viscosity subsolution and a viscosity
supersolution. -/
def IsDirichletEikonalSolution (U : Set E) (f u : E → ℝ) : Prop :=
  IsDirichletEikonalSubsolution U f u ∧ IsDirichletEikonalSupersolution U f u

/-- Definitional unfolding of `IsDirichletEikonalSubsolution`. -/
theorem isDirichletEikonalSubsolution_def (U : Set E) (f u : E → ℝ) :
    IsDirichletEikonalSubsolution U f u =
      (ContinuousOn u (closure U) ∧ UniformContinuousOn u U ∧ Bornology.IsBounded (u '' U) ∧
        (∀ x₀ ∈ U, ∀ φ : E → ℝ, ContDiffOn ℝ 1 φ U → IsLocalMaxOn (u - φ) U x₀ →
          ‖∇ φ x₀‖ - f x₀ ≤ 0) ∧
        ∀ x ∈ frontier U, u x ≤ 0) := by
  rw [IsDirichletEikonalSubsolution]

/-- Definitional unfolding of `IsDirichletEikonalSupersolution`. -/
theorem isDirichletEikonalSupersolution_def (U : Set E) (f u : E → ℝ) :
    IsDirichletEikonalSupersolution U f u =
      (ContinuousOn u (closure U) ∧ UniformContinuousOn u U ∧ Bornology.IsBounded (u '' U) ∧
        (∀ x₀ ∈ U, ∀ ψ : E → ℝ, ContDiffOn ℝ 1 ψ U → IsLocalMinOn (u - ψ) U x₀ →
          0 ≤ ‖∇ ψ x₀‖ - f x₀) ∧
        ∀ x ∈ frontier U, 0 ≤ u x) := by
  rw [IsDirichletEikonalSupersolution]

/-- Definitional unfolding of `IsDirichletEikonalSolution`. -/
theorem isDirichletEikonalSolution_def (U : Set E) (f u : E → ℝ) :
    IsDirichletEikonalSolution U f u =
      (IsDirichletEikonalSubsolution U f u ∧ IsDirichletEikonalSupersolution U f u) := by
  rw [IsDirichletEikonalSolution]

@[simp, grind =]
theorem isDirichletEikonalSubsolution_iff {U : Set E} {f u : E → ℝ} :
    IsDirichletEikonalSubsolution U f u ↔
      ContinuousOn u (closure U) ∧ UniformContinuousOn u U ∧ Bornology.IsBounded (u '' U) ∧
        (∀ x₀ ∈ U, ∀ φ : E → ℝ, ContDiffOn ℝ 1 φ U → IsLocalMaxOn (u - φ) U x₀ →
          ‖∇ φ x₀‖ - f x₀ ≤ 0) ∧
        ∀ x ∈ frontier U, u x ≤ 0 := by
  rw [isDirichletEikonalSubsolution_def]

@[simp, grind =]
theorem isDirichletEikonalSupersolution_iff {U : Set E} {f u : E → ℝ} :
    IsDirichletEikonalSupersolution U f u ↔
      ContinuousOn u (closure U) ∧ UniformContinuousOn u U ∧ Bornology.IsBounded (u '' U) ∧
        (∀ x₀ ∈ U, ∀ ψ : E → ℝ, ContDiffOn ℝ 1 ψ U → IsLocalMinOn (u - ψ) U x₀ →
          0 ≤ ‖∇ ψ x₀‖ - f x₀) ∧
        ∀ x ∈ frontier U, 0 ≤ u x := by
  rw [isDirichletEikonalSupersolution_def]

@[simp, grind =]
theorem isDirichletEikonalSolution_iff {U : Set E} {f u : E → ℝ} :
    IsDirichletEikonalSolution U f u ↔
      IsDirichletEikonalSubsolution U f u ∧ IsDirichletEikonalSupersolution U f u := by
  rw [isDirichletEikonalSolution_def]

/-- Every homogeneous-Dirichlet eikonal viscosity solution vanishes identically on `frontier U`. -/
theorem IsDirichletEikonalSolution.eq_zero_of_mem_frontier {U : Set E} {f u : E → ℝ}
    (hu : IsDirichletEikonalSolution U f u) :
    ∀ x ∈ frontier U, u x = 0 := fun x hx ↦
  le_antisymm (hu.1.2.2.2.2 x hx) (hu.2.2.2.2.2 x hx)

/-- Positive scaling of homogeneous-Dirichlet eikonal viscosity subsolutions: if `u` is a viscosity
subsolution for `f` and `0 < s`, then `s * u` is a viscosity subsolution for `s * f`. -/
theorem IsDirichletEikonalSubsolution.const_mul {U : Set E} {f u : E → ℝ}
    (hu : IsDirichletEikonalSubsolution U f u) {s : ℝ} (hs : 0 < s) :
    IsDirichletEikonalSubsolution U (fun x ↦ s * f x) (fun x ↦ s * u x) := by
  rcases hu with ⟨hu_cont, hu_uc, hu_bdd, hu_visc, hu_bdry⟩
  refine ⟨continuousOn_const.mul hu_cont,
    (uniformContinuous_id.const_smul s).comp_uniformContinuousOn hu_uc, ?_, ?_, ?_⟩
  · rw [Metric.isBounded_iff] at hu_bdd ⊢
    obtain ⟨C, hC⟩ := hu_bdd
    refine ⟨s * |C|, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    calc dist (s * u x) (s * u y) = s * dist (u x) (u y) := by
          rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hs]
      _ ≤ s * C := mul_le_mul_of_nonneg_left (hC ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩) hs.le
      _ ≤ s * |C| := mul_le_mul_of_nonneg_left (le_abs_self C) hs.le
  · intro x₀ hx₀ φ hφ hmax
    have hmax_inv : IsLocalMaxOn (u - s⁻¹ • φ) U x₀ := by
      refine Filter.Eventually.mono hmax fun y hy ↦ ?_
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hy ⊢
      have hmul := mul_le_mul_of_nonneg_left hy (inv_pos.mpr hs).le
      have h1 : s⁻¹ * (s * u y - φ y) = u y - s⁻¹ * φ y := by
        rw [mul_sub, inv_mul_cancel_left₀ hs.ne']
      have h2 : s⁻¹ * (s * u x₀ - φ x₀) = u x₀ - s⁻¹ * φ x₀ := by
        rw [mul_sub, inv_mul_cancel_left₀ hs.ne']
      linarith
    have htest := hu_visc x₀ hx₀ (s⁻¹ • φ) (hφ.const_smul s⁻¹) hmax_inv
    rw [TauCeti.gradient_const_smul, RCLike.conj_to_real, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hs)] at htest
    have hmul := mul_le_mul_of_nonneg_left htest hs.le
    have hcancel : s * (s⁻¹ * ‖∇ φ x₀‖ - f x₀) = ‖∇ φ x₀‖ - s * f x₀ := by
      rw [mul_sub, mul_inv_cancel_left₀ hs.ne']
    linarith
  · exact fun x hx ↦ mul_nonpos_of_nonneg_of_nonpos hs.le (hu_bdry x hx)

/-- Positive scaling of homogeneous-Dirichlet eikonal viscosity supersolutions: if `u` is a
viscosity supersolution for `f` and `0 < s`, then `s * u` is a viscosity supersolution for
`s * f`. -/
theorem IsDirichletEikonalSupersolution.const_mul {U : Set E} {f u : E → ℝ}
    (hu : IsDirichletEikonalSupersolution U f u) {s : ℝ} (hs : 0 < s) :
    IsDirichletEikonalSupersolution U (fun x ↦ s * f x) (fun x ↦ s * u x) := by
  rcases hu with ⟨hu_cont, hu_uc, hu_bdd, hu_visc, hu_bdry⟩
  refine ⟨continuousOn_const.mul hu_cont,
    (uniformContinuous_id.const_smul s).comp_uniformContinuousOn hu_uc, ?_, ?_, ?_⟩
  · rw [Metric.isBounded_iff] at hu_bdd ⊢
    obtain ⟨C, hC⟩ := hu_bdd
    refine ⟨s * |C|, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    calc dist (s * u x) (s * u y) = s * dist (u x) (u y) := by
          rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hs]
      _ ≤ s * C := mul_le_mul_of_nonneg_left (hC ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩) hs.le
      _ ≤ s * |C| := mul_le_mul_of_nonneg_left (le_abs_self C) hs.le
  · intro x₀ hx₀ ψ hψ hmin
    have hmin_inv : IsLocalMinOn (u - s⁻¹ • ψ) U x₀ := by
      refine Filter.Eventually.mono hmin fun y hy ↦ ?_
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hy ⊢
      have hmul := mul_le_mul_of_nonneg_left hy (inv_pos.mpr hs).le
      have h1 : s⁻¹ * (s * u x₀ - ψ x₀) = u x₀ - s⁻¹ * ψ x₀ := by
        rw [mul_sub, inv_mul_cancel_left₀ hs.ne']
      have h2 : s⁻¹ * (s * u y - ψ y) = u y - s⁻¹ * ψ y := by
        rw [mul_sub, inv_mul_cancel_left₀ hs.ne']
      linarith
    have htest := hu_visc x₀ hx₀ (s⁻¹ • ψ) (hψ.const_smul s⁻¹) hmin_inv
    rw [TauCeti.gradient_const_smul, RCLike.conj_to_real, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hs)] at htest
    have hmul := mul_le_mul_of_nonneg_left htest hs.le
    have hcancel : s * (s⁻¹ * ‖∇ ψ x₀‖ - f x₀) = ‖∇ ψ x₀‖ - s * f x₀ := by
      rw [mul_sub, mul_inv_cancel_left₀ hs.ne']
    linarith
  · exact fun x hx ↦ mul_nonneg hs.le (hu_bdry x hx)

/-- Positive scaling of homogeneous-Dirichlet eikonal viscosity solutions: if `u` is a viscosity
solution for `f` and `0 < s`, then `s * u` is a viscosity solution for `s * f`. -/
theorem IsDirichletEikonalSolution.const_mul {U : Set E} {f u : E → ℝ}
    (hu : IsDirichletEikonalSolution U f u) {s : ℝ} (hs : 0 < s) :
    IsDirichletEikonalSolution U (fun x ↦ s * f x) (fun x ↦ s * u x) :=
  ⟨hu.1.const_mul hs, hu.2.const_mul hs⟩

end Definitions

/-! ### Section 2: One-Dimensional Gradient Helper and Finite-Dimensional Touching Equivalence -/

/-- On `ℝ`, the norm of the gradient `∇ φ x` equals the absolute value `|deriv φ x|`. -/
theorem norm_gradient_real_eq_abs_deriv (φ : ℝ → ℝ) (x : ℝ) :
    ‖∇ φ x‖ = |deriv φ x| := by
  rw [gradient_eq_deriv', Real.norm_eq_abs]

/-- On a bounded subset `U` of a finite-dimensional real normed space, continuity of `u` on the
compact closure `closure U` automatically implies uniform continuity and boundedness of `u` on
`U`. -/
theorem buc_of_continuousOn_closure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {U : Set E} {u : E → ℝ}
    (hU_bdd : Bornology.IsBounded U) (hu : ContinuousOn u (closure U)) :
    UniformContinuousOn u U ∧ Bornology.IsBounded (u '' U) := by
  have hK : IsCompact (closure U) := isCompact_of_isClosed_isBounded isClosed_closure hU_bdd.closure
  exact ⟨(hK.uniformContinuousOn_of_continuous hu).mono subset_closure,
    (hK.image_of_continuousOn hu).isBounded.subset (Set.image_mono subset_closure)⟩

section TouchingEquivalence

private lemma exists_contDiff_eq_nhds_of_contDiffAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {φ : E → ℝ} {x₀ : E} (hφ : ContDiffAt ℝ 1 φ x₀) :
    ∃ ψ : E → ℝ, ContDiff ℝ 1 ψ ∧ ψ =ᶠ[𝓝 x₀] φ := by
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff.mp (hφ.eventually (by simp))
  let χ : ContDiffBump x₀ :=
    { rIn := R / 3
      rOut := R / 2
      rIn_pos := by linarith
      rIn_lt_rOut := by linarith }
  refine ⟨fun y ↦ χ y * φ y, contDiff_iff_contDiffAt.mpr fun y ↦ ?_, ?_⟩
  · by_cases hy : dist y x₀ < R
    · exact χ.contDiffAt.mul (hball hy)
    · have hmem : y ∈ (Metric.closedBall x₀ (R / 2))ᶜ := by
        rw [Set.mem_compl_iff, Metric.mem_closedBall, not_le]
        linarith
      have hzero : (fun z ↦ χ z * φ z) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hmem] with z hz
        rw [Set.mem_compl_iff, Metric.mem_closedBall, not_le] at hz
        rw [χ.zero_of_le_dist hz.le, zero_mul]
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hzero
  · filter_upwards [χ.eventuallyEq_one] with y hy
    simp [hy]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- On an open bounded subset `U` of a finite-dimensional real inner product space,
`IsDirichletEikonalSubsolution U f u` is equivalent to continuity on `closure U`, the viscosity
subsolution inequality for pointwise $C^1$ test functions touching from above on `U`, and
`u ≤ 0` on `frontier U`. -/
theorem isDirichletEikonalSubsolution_iff_touchesFromAboveOn {U : Set E} {f u : E → ℝ}
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U) :
    IsDirichletEikonalSubsolution U f u ↔
      ContinuousOn u (closure U) ∧
        (∀ x₀ ∈ U, ∀ φ : E → ℝ, ContDiffAt ℝ 1 φ x₀ → TouchesFromAboveOn U u φ x₀ →
          ‖∇ φ x₀‖ - f x₀ ≤ 0) ∧
        ∀ x ∈ frontier U, u x ≤ 0 := by
  rw [isDirichletEikonalSubsolution_iff]
  constructor
  · rintro ⟨hu_cont, -, -, hu_visc, hu_bdry⟩
    refine ⟨hu_cont, fun x₀ hx₀ φ hφ ht ↦ ?_, hu_bdry⟩
    rw [touchesFromAboveOn_iff] at ht
    obtain ⟨ψ, hψ_cd, hψ_eq⟩ := exists_contDiff_eq_nhds_of_contDiffAt hφ
    have hψ_nhdsU : ψ =ᶠ[𝓝[U] x₀] φ := hψ_eq.filter_mono nhdsWithin_le_nhds
    have hψ_x₀ : ψ x₀ = φ x₀ := hψ_eq.eq_of_nhds
    have hmax : IsLocalMaxOn (u - ψ) U x₀ := by
      filter_upwards [ht.2.2, hψ_nhdsU] with y hy hψy
      simp only [Pi.sub_apply, hψy, hψ_x₀, ht.2.1, sub_self, sub_nonpos]
      exact hy
    have hgrad : ∇ ψ x₀ = ∇ φ x₀ := hψ_eq.gradient_eq
    rw [← hgrad]
    exact hu_visc x₀ hx₀ ψ hψ_cd.contDiffOn hmax
  · rintro ⟨hu_cont, hu_touch, hu_bdry⟩
    obtain ⟨hu_uc, hu_bdd⟩ := buc_of_continuousOn_closure hU_bdd hu_cont
    refine ⟨hu_cont, hu_uc, hu_bdd, fun x₀ hx₀ φ hφ hmax ↦ ?_, hu_bdry⟩
    let φ' : E → ℝ := fun y ↦ φ y + (u x₀ - φ x₀)
    have hφ_at : ContDiffAt ℝ 1 φ x₀ := hφ.contDiffAt (hU_open.mem_nhds hx₀)
    have hφ'_at : ContDiffAt ℝ 1 φ' x₀ := hφ_at.add contDiffAt_const
    have ht : TouchesFromAboveOn U u φ' x₀ := by
      rw [touchesFromAboveOn_iff]
      refine ⟨hx₀, by simp [φ'], Filter.Eventually.mono hmax fun y hy ↦ ?_⟩
      simp only [Pi.sub_apply] at hy
      dsimp only [φ']
      linarith
    have hgrad : ∇ φ' x₀ = ∇ φ x₀ := by
      change ∇ (φ + fun _ ↦ u x₀ - φ x₀) x₀ = ∇ φ x₀
      rw [TauCeti.gradient_add (hφ_at.differentiableAt one_ne_zero) (differentiableAt_const _),
        gradient_fun_const, add_zero]
    rw [← hgrad]
    exact hu_touch x₀ hx₀ φ' hφ'_at ht

/-- On an open bounded subset `U` of a finite-dimensional real inner product space,
`IsDirichletEikonalSupersolution U f u` is equivalent to continuity on `closure U`, the viscosity
supersolution inequality for pointwise $C^1$ test functions touching from below on `U`, and
`0 ≤ u` on `frontier U`. -/
theorem isDirichletEikonalSupersolution_iff_touchesFromBelowOn {U : Set E} {f u : E → ℝ}
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U) :
    IsDirichletEikonalSupersolution U f u ↔
      ContinuousOn u (closure U) ∧
        (∀ x₀ ∈ U, ∀ ψ : E → ℝ, ContDiffAt ℝ 1 ψ x₀ → TouchesFromBelowOn U u ψ x₀ →
          0 ≤ ‖∇ ψ x₀‖ - f x₀) ∧
        ∀ x ∈ frontier U, 0 ≤ u x := by
  rw [isDirichletEikonalSupersolution_iff]
  constructor
  · rintro ⟨hu_cont, -, -, hu_visc, hu_bdry⟩
    refine ⟨hu_cont, fun x₀ hx₀ ψ hψ ht ↦ ?_, hu_bdry⟩
    rw [touchesFromBelowOn_iff] at ht
    obtain ⟨ξ, hξ_cd, hξ_eq⟩ := exists_contDiff_eq_nhds_of_contDiffAt hψ
    have hξ_nhdsU : ξ =ᶠ[𝓝[U] x₀] ψ := hξ_eq.filter_mono nhdsWithin_le_nhds
    have hξ_x₀ : ξ x₀ = ψ x₀ := hξ_eq.eq_of_nhds
    have hmin : IsLocalMinOn (u - ξ) U x₀ := by
      filter_upwards [ht.2.2, hξ_nhdsU] with y hy hξy
      simp only [Pi.sub_apply, hξy, hξ_x₀, ht.2.1, sub_self, sub_nonneg]
      exact hy
    have hgrad : ∇ ξ x₀ = ∇ ψ x₀ := hξ_eq.gradient_eq
    rw [← hgrad]
    exact hu_visc x₀ hx₀ ξ hξ_cd.contDiffOn hmin
  · rintro ⟨hu_cont, hu_touch, hu_bdry⟩
    obtain ⟨hu_uc, hu_bdd⟩ := buc_of_continuousOn_closure hU_bdd hu_cont
    refine ⟨hu_cont, hu_uc, hu_bdd, fun x₀ hx₀ ψ hψ hmin ↦ ?_, hu_bdry⟩
    let ψ' : E → ℝ := fun y ↦ ψ y + (u x₀ - ψ x₀)
    have hψ_at : ContDiffAt ℝ 1 ψ x₀ := hψ.contDiffAt (hU_open.mem_nhds hx₀)
    have hψ'_at : ContDiffAt ℝ 1 ψ' x₀ := hψ_at.add contDiffAt_const
    have ht : TouchesFromBelowOn U u ψ' x₀ := by
      rw [touchesFromBelowOn_iff]
      refine ⟨hx₀, by simp [ψ'], Filter.Eventually.mono hmin fun y hy ↦ ?_⟩
      simp only [Pi.sub_apply] at hy
      dsimp only [ψ']
      linarith
    have hgrad : ∇ ψ' x₀ = ∇ ψ x₀ := by
      change ∇ (ψ + fun _ ↦ u x₀ - ψ x₀) x₀ = ∇ ψ x₀
      rw [TauCeti.gradient_add (hψ_at.differentiableAt one_ne_zero) (differentiableAt_const _),
        gradient_fun_const, add_zero]
    rw [← hgrad]
    exact hu_touch x₀ hx₀ ψ' hψ'_at ht

/-- On an open bounded subset `U` of a finite-dimensional real inner product space,
`IsDirichletEikonalSubsolution U f u` is equivalent to continuity on `closure U`, being a
stationary Hamilton–Jacobi viscosity subsolution of `‖∇u(x)‖ - f(x) = 0` on `U`, and
`u ≤ 0` on `frontier U`. -/
theorem isDirichletEikonalSubsolution_iff_isStationaryHJSubsolutionOn
    {U : Set E} {f u : E → ℝ}
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U) :
    IsDirichletEikonalSubsolution U f u ↔
      ContinuousOn u (closure U) ∧
        Viscosity.IsStationaryHJSubsolutionOn (fun x p ↦ ‖p‖ - f x) U u ∧
        ∀ x ∈ frontier U, u x ≤ 0 := by
  rw [isDirichletEikonalSubsolution_iff_touchesFromAboveOn hU_open hU_bdd,
    Viscosity.isStationaryHJSubsolutionOn_iff]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ⟨fun h x₀ φ hφ ht ↦ ?_,
    fun h x₀ _ φ hφ ht ↦ h x₀ φ hφ ht⟩
  exact h x₀ (touchesFromAboveOn_iff.mp ht).1 φ hφ ht

/-- On an open bounded subset `U` of a finite-dimensional real inner product space,
`IsDirichletEikonalSupersolution U f u` is equivalent to continuity on `closure U`, being a
stationary Hamilton–Jacobi viscosity supersolution of `‖∇u(x)‖ - f(x) = 0` on `U`, and
`0 ≤ u` on `frontier U`. -/
theorem isDirichletEikonalSupersolution_iff_isStationaryHJSupersolutionOn
    {U : Set E} {f u : E → ℝ}
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U) :
    IsDirichletEikonalSupersolution U f u ↔
      ContinuousOn u (closure U) ∧
        Viscosity.IsStationaryHJSupersolutionOn (fun x p ↦ ‖p‖ - f x) U u ∧
        ∀ x ∈ frontier U, 0 ≤ u x := by
  rw [isDirichletEikonalSupersolution_iff_touchesFromBelowOn hU_open hU_bdd,
    Viscosity.isStationaryHJSupersolutionOn_iff]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ⟨fun h x₀ ψ hψ ht ↦ ?_,
    fun h x₀ _ ψ hψ ht ↦ h x₀ ψ hψ ht⟩
  exact h x₀ (touchesFromBelowOn_iff.mp ht).1 ψ hψ ht

/-- On an open bounded subset `U` of a finite-dimensional real inner product space,
`IsDirichletEikonalSolution U f u` is equivalent to continuity on `closure U`, being a
stationary Hamilton–Jacobi viscosity solution of `‖∇u(x)‖ - f(x) = 0` on `U`, and
`u = 0` on `frontier U`. -/
theorem isDirichletEikonalSolution_iff_isStationaryHJSolutionOn
    {U : Set E} {f u : E → ℝ}
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U) :
    IsDirichletEikonalSolution U f u ↔
      ContinuousOn u (closure U) ∧
        Viscosity.IsStationaryHJSolutionOn (fun x p ↦ ‖p‖ - f x) U u ∧
        ∀ x ∈ frontier U, u x = 0 := by
  rw [isDirichletEikonalSolution_iff,
    isDirichletEikonalSubsolution_iff_isStationaryHJSubsolutionOn hU_open hU_bdd,
    isDirichletEikonalSupersolution_iff_isStationaryHJSupersolutionOn hU_open hU_bdd,
    Viscosity.isStationaryHJSolutionOn_iff]
  constructor
  · rintro ⟨⟨hu_cont, hu_sub, hu_le⟩, ⟨-, hu_sup, hu_ge⟩⟩
    exact ⟨hu_cont, ⟨hu_sub, hu_sup⟩, fun x hx ↦ le_antisymm (hu_le x hx) (hu_ge x hx)⟩
  · rintro ⟨hu_cont, ⟨hu_sub, hu_sup⟩, hu_eq⟩
    exact ⟨⟨hu_cont, hu_sub, fun x hx ↦ (hu_eq x hx).le⟩,
      ⟨hu_cont, hu_sup, fun x hx ↦ (hu_eq x hx).ge⟩⟩

end TouchingEquivalence

/-! ### Section 3: Doubling-of-Variables Comparison Principle and Uniqueness -/

section ComparisonAndUniqueness

private lemma contDiff_norm_sub_sq_div {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (y₀ : E) (a : ℝ) :
    ContDiff ℝ ⊤ (fun x : E ↦ ‖x - y₀‖ ^ 2 / (2 * a)) := by
  have hsub : ContDiff ℝ ⊤ (fun x : E ↦ x - y₀) := contDiff_id.sub contDiff_const
  rw [show (fun x : E ↦ ‖x - y₀‖ ^ 2 / (2 * a)) = fun x : E ↦ ⟪x - y₀, x - y₀⟫_ℝ / (2 * a) from
    funext fun x ↦ by rw [real_inner_self_eq_norm_sq]]
  exact (hsub.inner ℝ hsub).div_const (2 * a)

private lemma contDiff_neg_norm_sub_sq_div {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x₀ : E) (a : ℝ) :
    ContDiff ℝ ⊤ (fun y : E ↦ -(‖x₀ - y‖ ^ 2 / (2 * a))) := by
  rw [show (fun y : E ↦ -(‖x₀ - y‖ ^ 2 / (2 * a))) = fun y : E ↦ -(‖y - x₀‖ ^ 2 / (2 * a)) from
    funext fun y ↦ by simp [norm_sub_rev]]
  exact (contDiff_norm_sub_sq_div x₀ a).neg

private lemma norm_gradient_norm_sub_sq_div {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (y₀ x : E) {a : ℝ} (ha : 0 < a) :
    ‖∇ (fun z : E ↦ ‖z - y₀‖ ^ 2 / (2 * a)) x‖ = ‖x - y₀‖ / a := by
  have heq : (fun z : E ↦ ‖z - y₀‖ ^ 2 / (2 * a)) = (2 * a)⁻¹ • fun z : E ↦ ‖z - y₀‖ ^ 2 := by
    ext z; simp [div_eq_inv_mul]
  rw [heq, TauCeti.gradient_const_smul, RCLike.conj_to_real, TauCeti.gradient_norm_sq_sub,
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (by positivity)), abs_of_pos two_pos]
  field_simp

private lemma norm_gradient_neg_norm_sub_sq_div {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (x₀ y : E) {a : ℝ} (ha : 0 < a) :
    ‖∇ (fun z : E ↦ -(‖x₀ - z‖ ^ 2 / (2 * a))) y‖ = ‖x₀ - y‖ / a := by
  have heq : (fun z : E ↦ -(‖x₀ - z‖ ^ 2 / (2 * a))) = -(fun z : E ↦ ‖z - x₀‖ ^ 2 / (2 * a)) := by
    ext z; simp [norm_sub_rev]
  rw [heq, TauCeti.gradient_neg, norm_neg, norm_gradient_norm_sub_sq_div x₀ y ha,
    norm_sub_rev y x₀]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma scaled_subsolution_le_add_eps {U : Set E} {f u v : E → ℝ}
    (hU_open : IsOpen U) (hK : IsCompact (closure U))
    (hf_cont : ContinuousOn f U) (hf_nonneg : ∀ x ∈ U, 0 ≤ f x)
    (hu : IsDirichletEikonalSubsolution U f u) (hv : IsDirichletEikonalSupersolution U f v)
    (hA : ∀ x ∈ {x ∈ U | f x = 0}, u x ≤ v x)
    {M Mv ε s : ℝ} (hM : ∀ x ∈ closure U, |u x| ≤ M) (hMv : ∀ y ∈ closure U, |v y| ≤ Mv)
    (hε : 0 < ε) (hs0 : 0 < s) (hs1 : s < 1)
    (hs_close : ∀ x ∈ closure U, (s - 1) * u x ≤ ε / 2) :
    ∀ x ∈ closure U, s * u x ≤ v x + ε := by
  intro x_star hx_star
  by_contra hlt
  push Not at hlt
  set σ : ℝ := s * u x_star - (v x_star + ε)
  have hσ : 0 < σ := sub_pos.mpr hlt
  let α : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hα_pos : ∀ k : ℕ, 0 < α k := fun k ↦ by dsimp [α]; positivity
  let Ψ : ℕ → E × E → ℝ := fun k p ↦ s * u p.1 - (v p.2 + ε) - ‖p.1 - p.2‖ ^ 2 / (2 * α k)
  have hΨ_cont : ∀ k : ℕ, ContinuousOn (Ψ k) (closure U ×ˢ closure U) := fun k ↦ by
    refine ((continuousOn_const.mul
        (hu.1.comp continuousOn_fst fun p (hp : p ∈ closure U ×ˢ closure U) ↦ hp.1)).sub
      ((hv.1.comp continuousOn_snd
        fun p (hp : p ∈ closure U ×ˢ closure U) ↦ hp.2).add continuousOn_const)).sub ?_
    exact (((continuous_fst.sub continuous_snd).norm.pow 2).div_const (2 * α k)).continuousOn
  choose pq hpq_mem hpq_max using fun k : ℕ ↦
    (hK.prod hK).exists_isMaxOn ⟨(x_star, x_star), hx_star, hx_star⟩ (hΨ_cont k)
  let xk : ℕ → E := fun k ↦ (pq k).1
  let yk : ℕ → E := fun k ↦ (pq k).2
  have hxk_mem : ∀ k : ℕ, xk k ∈ closure U := fun k ↦ (hpq_mem k).1
  have hyk_mem : ∀ k : ℕ, yk k ∈ closure U := fun k ↦ (hpq_mem k).2
  have hbase : ∀ k : ℕ,
      σ + ‖xk k - yk k‖ ^ 2 / (2 * α k) ≤ s * u (xk k) - (v (yk k) + ε) := fun k ↦ by
    have hm : Ψ k (x_star, x_star) ≤ Ψ k (pq k) := hpq_max k ⟨hx_star, hx_star⟩
    have h0 : Ψ k (x_star, x_star) = σ := by simp [Ψ, σ]
    dsimp only [Ψ, xk, yk] at hm ⊢
    linarith
  have hM_nonneg : 0 ≤ M := (abs_nonneg (u x_star)).trans (hM x_star hx_star)
  have hMv_nonneg : 0 ≤ Mv := (abs_nonneg (v x_star)).trans (hMv x_star hx_star)
  have hnorm_sq_le : ∀ k : ℕ, ‖xk k - yk k‖ ^ 2 ≤ 2 * (M + Mv) * α k := fun k ↦ by
    have hu_le : s * u (xk k) ≤ M := by
      calc s * u (xk k) ≤ s * |u (xk k)| := mul_le_mul_of_nonneg_left (le_abs_self _) hs0.le
        _ ≤ 1 * M := mul_le_mul hs1.le (hM _ (hxk_mem k)) (abs_nonneg _) zero_le_one
        _ = M := one_mul M
    have hv_le : -v (yk k) ≤ Mv := (neg_le_abs _).trans (hMv _ (hyk_mem k))
    have hdiv : ‖xk k - yk k‖ ^ 2 / (2 * α k) ≤ M + Mv := by linarith [hbase k]
    have h2α : 0 < 2 * α k := by positivity
    exact (div_le_iff₀ h2α).mp hdiv |>.trans_eq (by ring)
  have hα_lim : Tendsto α atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hdiff_norm_lim : Tendsto (fun k ↦ ‖xk k - yk k‖) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ 2 * (M + Mv) * α k) atTop (𝓝 0) := by
      simpa using hα_lim.const_mul (2 * (M + Mv))
    have hsqrt : Tendsto (fun k ↦ √(2 * (M + Mv) * α k)) atTop (𝓝 0) := by
      have hcomp := (Real.continuous_sqrt.tendsto 0).comp h1
      rwa [Real.sqrt_zero] at hcomp
    exact squeeze_zero (fun k ↦ norm_nonneg _)
      (fun k ↦ by
        rw [← Real.sqrt_sq (norm_nonneg (xk k - yk k))]
        exact Real.sqrt_le_sqrt (hnorm_sq_le k))
      hsqrt
  have hdiff_lim : Tendsto (fun k ↦ xk k - yk k) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hdiff_norm_lim
  obtain ⟨x_hat, hx_hat_K, φ, hφ_mono, hxk_lim⟩ := hK.tendsto_subseq hxk_mem
  have hyk_lim : Tendsto (yk ∘ φ) atTop (𝓝 x_hat) := by
    have heq : yk ∘ φ = fun k ↦ xk (φ k) - (xk (φ k) - yk (φ k)) := by
      ext k; simp
    rw [heq, ← sub_zero x_hat]
    exact hxk_lim.sub (hdiff_lim.comp hφ_mono.tendsto_atTop)
  have hu_lim : Tendsto (fun k ↦ u (xk (φ k))) atTop (𝓝 (u x_hat)) :=
    (hu.1 x_hat hx_hat_K).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxk_lim
        (.of_forall fun k ↦ hxk_mem (φ k)))
  have hv_lim : Tendsto (fun k ↦ v (yk (φ k))) atTop (𝓝 (v x_hat)) :=
    (hv.1 x_hat hx_hat_K).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hyk_lim
        (.of_forall fun k ↦ hyk_mem (φ k)))
  have hσ_hat : σ ≤ s * u x_hat - (v x_hat + ε) := by
    refine ge_of_tendsto ((hu_lim.const_mul s).sub (hv_lim.add tendsto_const_nhds))
      (.of_forall fun k ↦ ?_)
    have hnonneg : 0 ≤ ‖xk (φ k) - yk (φ k)‖ ^ 2 / (2 * α (φ k)) :=
      div_nonneg (sq_nonneg _) (mul_pos two_pos (hα_pos (φ k))).le
    linarith [hbase (φ k)]
  have hx_hat_not_fr : x_hat ∉ frontier U := fun hfr ↦ by
    have hu0 : s * u x_hat ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs0.le (hu.2.2.2.2 x_hat hfr)
    have hv0 : 0 ≤ v x_hat := hv.2.2.2.2 x_hat hfr
    linarith
  have hx_hat_U : x_hat ∈ U := by
    rw [← hU_open.interior_eq]
    by_contra hni
    exact hx_hat_not_fr ⟨hx_hat_K, hni⟩
  have hf_pos : 0 < f x_hat := by
    refine (hf_nonneg x_hat hx_hat_U).lt_of_ne' fun hf0 ↦ ?_
    have hle_uv : u x_hat ≤ v x_hat := hA x_hat ⟨hx_hat_U, hf0⟩
    have hsc := hs_close x_hat hx_hat_K
    linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((hxk_lim.eventually (hU_open.mem_nhds hx_hat_U)).and
      (hyk_lim.eventually (hU_open.mem_nhds hx_hat_U)))
  have hus : IsDirichletEikonalSubsolution U (fun x ↦ s * f x) (fun x ↦ s * u x) :=
    hu.const_mul hs0
  have hstep : ∀ k ≥ N, f (yk (φ k)) ≤ s * f (xk (φ k)) := fun k hk ↦ by
    obtain ⟨hx_in_U, hy_in_U⟩ := hN k hk
    set a : ℝ := α (φ k)
    have ha : 0 < a := hα_pos (φ k)
    let φ_sub : E → ℝ := fun x ↦ ‖x - yk (φ k)‖ ^ 2 / (2 * a)
    have hmax_sub : IsLocalMaxOn ((fun x ↦ s * u x) - φ_sub) U (xk (φ k)) := by
      refine Filter.eventually_of_mem self_mem_nhdsWithin fun x hxU ↦ ?_
      have hm : Ψ (φ k) (x, yk (φ k)) ≤ Ψ (φ k) (pq (φ k)) :=
        hpq_max (φ k) ⟨subset_closure hxU, hyk_mem (φ k)⟩
      dsimp only [Ψ, xk, yk, φ_sub, a] at hm ⊢
      simp only [Pi.sub_apply]
      linarith
    have hsub_ineq := hus.2.2.2.1 (xk (φ k)) hx_in_U φ_sub
      ((contDiff_norm_sub_sq_div (yk (φ k)) a).of_le le_top).contDiffOn hmax_sub
    rw [norm_gradient_norm_sub_sq_div (yk (φ k)) (xk (φ k)) ha] at hsub_ineq
    let ψ_sup : E → ℝ := fun y ↦ -(‖xk (φ k) - y‖ ^ 2 / (2 * a))
    have hmin_sup : IsLocalMinOn (v - ψ_sup) U (yk (φ k)) := by
      refine Filter.eventually_of_mem self_mem_nhdsWithin fun y hyU ↦ ?_
      have hm : Ψ (φ k) (xk (φ k), y) ≤ Ψ (φ k) (pq (φ k)) :=
        hpq_max (φ k) ⟨hxk_mem (φ k), subset_closure hyU⟩
      dsimp only [Ψ, xk, yk, ψ_sup, a] at hm ⊢
      simp only [Pi.sub_apply]
      linarith
    have hsup_ineq := hv.2.2.2.1 (yk (φ k)) hy_in_U ψ_sup
      ((contDiff_neg_norm_sub_sq_div (xk (φ k)) a).of_le le_top).contDiffOn hmin_sup
    rw [norm_gradient_neg_norm_sub_sq_div (xk (φ k)) (yk (φ k)) ha] at hsup_ineq
    linarith
  have hf_at : ContinuousAt f x_hat := hf_cont.continuousAt (hU_open.mem_nhds hx_hat_U)
  have hf_lim_y : Tendsto (fun k ↦ f (yk (φ k))) atTop (𝓝 (f x_hat)) :=
    hf_at.tendsto.comp hyk_lim
  have hf_lim_x : Tendsto (fun k ↦ s * f (xk (φ k))) atTop (𝓝 (s * f x_hat)) :=
    (hf_at.tendsto.comp hxk_lim).const_mul s
  have hle_lim : f x_hat ≤ s * f x_hat :=
    le_of_tendsto_of_tendsto hf_lim_y hf_lim_x (eventually_atTop.mpr ⟨N, hstep⟩)
  linarith [mul_lt_of_lt_one_left hf_pos hs1]

/-- **Comparison principle on `closure U` for homogeneous-Dirichlet eikonal subsolutions and
supersolutions**: if `U` is open and bounded, `f` is continuous and nonnegative on `U`, `u` is a
viscosity subsolution, `v` is a viscosity supersolution, and `u ≤ v` on `{x ∈ U | f x = 0}`, then
`u ≤ v` on `closure U`. -/
theorem le_on_closure_of_isDirichletEikonalSubsolution_of_isDirichletEikonalSupersolution
    {U : Set E} {f u v : E → ℝ}
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hf_cont : ContinuousOn f U) (hf_nonneg : ∀ x ∈ U, 0 ≤ f x)
    (hu : IsDirichletEikonalSubsolution U f u) (hv : IsDirichletEikonalSupersolution U f v)
    (hA : ∀ x ∈ {x ∈ U | f x = 0}, u x ≤ v x) :
    ∀ x ∈ closure U, u x ≤ v x := by
  rcases U.eq_empty_or_nonempty with rfl | hU_ne
  · simp
  have hK : IsCompact (closure U) := isCompact_of_isClosed_isBounded isClosed_closure hU_bdd.closure
  obtain ⟨xM, hxM_mem, hxM_max⟩ := hK.exists_isMaxOn hU_ne.closure hu.1.norm
  obtain ⟨yM, hyM_mem, hyM_max⟩ := hK.exists_isMaxOn hU_ne.closure hv.1.norm
  set M : ℝ := ‖u xM‖
  set Mv : ℝ := ‖v yM‖
  have hM : ∀ x ∈ closure U, |u x| ≤ M := fun x hx ↦ by
    simpa [Real.norm_eq_abs, M] using hxM_max hx
  have hMv : ∀ y ∈ closure U, |v y| ≤ Mv := fun y hy ↦ by
    simpa [Real.norm_eq_abs, Mv] using hyM_max hy
  have hM_nonneg : 0 ≤ M := norm_nonneg (u xM)
  intro x₀ hx₀
  by_contra hlt
  push Not at hlt
  set ε : ℝ := (u x₀ - v x₀) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  set s : ℝ := max (1 / 2 : ℝ) (1 - ε / (4 * (M + 1)))
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hs1 : s < 1 := by
    refine max_lt (by norm_num) ?_
    have hpos : 0 < ε / (4 * (M + 1)) := by positivity
    linarith
  have hs_err : ∀ x ∈ closure U, |(s - 1) * u x| ≤ ε / 2 := fun x hx ↦ by
    have h1ms : 1 - s ≤ ε / (4 * (M + 1)) := by
      have hle : 1 - ε / (4 * (M + 1)) ≤ s := le_max_right _ _
      linarith
    rw [abs_mul, abs_of_neg (sub_neg.mpr hs1), neg_sub]
    calc (1 - s) * |u x| ≤ (1 - s) * (M + 1) :=
          mul_le_mul_of_nonneg_left ((hM x hx).trans (by linarith)) (sub_nonneg.mpr hs1.le)
      _ ≤ (ε / (4 * (M + 1))) * (M + 1) :=
          mul_le_mul_of_nonneg_right h1ms (by positivity)
      _ = ε / 4 := by
          have hne : M + 1 ≠ 0 := by positivity
          field_simp
      _ ≤ ε / 2 := by linarith
  have hs_close : ∀ x ∈ closure U, (s - 1) * u x ≤ ε / 2 := fun x hx ↦
    (le_abs_self _).trans (hs_err x hx)
  have hle_s := scaled_subsolution_le_add_eps hU_open hK hf_cont hf_nonneg hu hv hA hM hMv
    hε hs0 hs1 hs_close x₀ hx₀
  have herr_x₀ : (1 - s) * u x₀ ≤ ε / 2 := by
    have h := (neg_abs_le ((s - 1) * u x₀))
    linarith [hs_err x₀ hx₀]
  dsimp [ε] at hle_s herr_x₀
  linarith

/-- **Comparison principle on `U` for homogeneous-Dirichlet eikonal subsolutions and
supersolutions**: if `U` is open and bounded, `f` is continuous and nonnegative on `U`, `u` is a
viscosity subsolution, `v` is a viscosity supersolution, and `u ≤ v` on `{x ∈ U | f x = 0}`, then
`u ≤ v` on `U`. -/
theorem le_of_isDirichletEikonalSubsolution_of_isDirichletEikonalSupersolution
    {U : Set E} {f u v : E → ℝ}
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hf_cont : ContinuousOn f U) (hf_nonneg : ∀ x ∈ U, 0 ≤ f x)
    (hu : IsDirichletEikonalSubsolution U f u) (hv : IsDirichletEikonalSupersolution U f v)
    (hA : ∀ x ∈ {x ∈ U | f x = 0}, u x ≤ v x) :
    ∀ x ∈ U, u x ≤ v x := fun x hx ↦
  le_on_closure_of_isDirichletEikonalSubsolution_of_isDirichletEikonalSupersolution
    hU_open hU_bdd hf_cont hf_nonneg hu hv hA x (subset_closure hx)

/-- **Comparison principle for homogeneous-Dirichlet eikonal viscosity solutions**: if `U` is open
and bounded, `f` is continuous and nonnegative on `U`, and `u` and `v` are two viscosity solutions
with `u ≤ v` on `{x ∈ U | f x = 0}`, then `u ≤ v` in `U`. -/
theorem le_of_isDirichletEikonalSolution
    {U : Set E} {f u v : E → ℝ}
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hf_cont : ContinuousOn f U) (hf_nonneg : ∀ x ∈ U, 0 ≤ f x)
    (hu : IsDirichletEikonalSolution U f u) (hv : IsDirichletEikonalSolution U f v)
    (hA : ∀ x ∈ {x ∈ U | f x = 0}, u x ≤ v x) :
    ∀ x ∈ U, u x ≤ v x :=
  le_of_isDirichletEikonalSubsolution_of_isDirichletEikonalSupersolution
    hU_open hU_bdd hf_cont hf_nonneg hu.1 hv.2 hA

/-- Two homogeneous-Dirichlet eikonal viscosity solutions on an open bounded domain `U` with
continuous nonnegative right-hand side `f` that agree on `{x ∈ U | f x = 0}` agree on
`closure U`. -/
theorem eqOn_closure_of_isDirichletEikonalSolution
    {U : Set E} {f u v : E → ℝ}
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hf_cont : ContinuousOn f U) (hf_nonneg : ∀ x ∈ U, 0 ≤ f x)
    (hu : IsDirichletEikonalSolution U f u) (hv : IsDirichletEikonalSolution U f v)
    (hA : ∀ x ∈ {x ∈ U | f x = 0}, u x = v x) :
    Set.EqOn u v (closure U) := fun x hx ↦
  le_antisymm
    (le_on_closure_of_isDirichletEikonalSubsolution_of_isDirichletEikonalSupersolution
      hU_open hU_bdd hf_cont hf_nonneg hu.1 hv.2 (fun y hy ↦ (hA y hy).le) x hx)
    (le_on_closure_of_isDirichletEikonalSubsolution_of_isDirichletEikonalSupersolution
      hU_open hU_bdd hf_cont hf_nonneg hv.1 hu.2 (fun y hy ↦ (hA y hy).ge) x hx)

/-- Two homogeneous-Dirichlet eikonal viscosity solutions on an open bounded domain `U` with
continuous nonnegative right-hand side `f` that agree on `{x ∈ U | f x = 0}` agree on `U`. -/
theorem eqOn_of_isDirichletEikonalSolution
    {U : Set E} {f u v : E → ℝ}
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hf_cont : ContinuousOn f U) (hf_nonneg : ∀ x ∈ U, 0 ≤ f x)
    (hu : IsDirichletEikonalSolution U f u) (hv : IsDirichletEikonalSolution U f v)
    (hA : ∀ x ∈ {x ∈ U | f x = 0}, u x = v x) :
    Set.EqOn u v U :=
  (eqOn_closure_of_isDirichletEikonalSolution hU_open hU_bdd hf_cont hf_nonneg hu hv hA).mono
    subset_closure

/-- For strictly positive continuous `f` on an open bounded domain `U`, any two
homogeneous-Dirichlet eikonal viscosity solutions coincide on `closure U`. -/
theorem eqOn_closure_of_isDirichletEikonalSolution_of_pos
    {U : Set E} {f u v : E → ℝ}
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hf_cont : ContinuousOn f U) (hf_pos : ∀ x ∈ U, 0 < f x)
    (hu : IsDirichletEikonalSolution U f u) (hv : IsDirichletEikonalSolution U f v) :
    Set.EqOn u v (closure U) :=
  eqOn_closure_of_isDirichletEikonalSolution hU_open hU_bdd hf_cont
    (fun x hx ↦ (hf_pos x hx).le) hu hv
    (fun x hx ↦ absurd hx.2 (hf_pos x hx.1).ne')

/-- For strictly positive continuous `f` on an open bounded domain `U`, any two
homogeneous-Dirichlet eikonal viscosity solutions coincide on `U`. -/
theorem eqOn_of_isDirichletEikonalSolution_of_pos
    {U : Set E} {f u v : E → ℝ}
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hf_cont : ContinuousOn f U) (hf_pos : ∀ x ∈ U, 0 < f x)
    (hu : IsDirichletEikonalSolution U f u) (hv : IsDirichletEikonalSolution U f v) :
    Set.EqOn u v U :=
  (eqOn_closure_of_isDirichletEikonalSolution_of_pos hU_open hU_bdd hf_cont hf_pos hu hv).mono
    subset_closure

/-- Existence-implies-uniqueness on `closure U` for homogeneous-Dirichlet eikonal viscosity
solutions when `f` is continuous and strictly positive on `U`. -/
theorem existsUnique_on_of_isDirichletEikonalSolution_of_pos
    {U : Set E} {f : E → ℝ}
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hf_cont : ContinuousOn f U) (hf_pos : ∀ x ∈ U, 0 < f x)
    (hex : ∃ u, IsDirichletEikonalSolution U f u) :
    ∃ u, IsDirichletEikonalSolution U f u ∧
      ∀ v, IsDirichletEikonalSolution U f v → Set.EqOn v u (closure U) := by
  obtain ⟨u, hu⟩ := hex
  exact ⟨u, hu, fun v hv ↦
    eqOn_closure_of_isDirichletEikonalSolution_of_pos hU_open hU_bdd hf_cont hf_pos hv hu⟩

end ComparisonAndUniqueness

/-! ### Section 4: Explicit One-Dimensional Tent Solution on `(-1, 1)` for `f = 1` -/

section Example55

/-- Piecewise-linear tent profile `u(x) = -x + 1` for `0 ≤ x` and `u(x) = x + 1` for `x < 0`,
solving `|u'| = 1` on `(-1, 1)` with `u(-1) = u(1) = 0`. -/
def example55Sol (x : ℝ) : ℝ :=
  if 0 ≤ x then -x + 1 else x + 1

/-- Definitional unfolding of `example55Sol`. -/
theorem example55Sol_def (x : ℝ) :
    example55Sol x = if 0 ≤ x then -x + 1 else x + 1 := by
  rw [example55Sol]

@[simp, grind =]
theorem example55Sol_eq_one_sub_abs (x : ℝ) :
    example55Sol x = 1 - |x| := by
  rw [example55Sol_def]
  split_ifs with h
  · rw [abs_of_nonneg h]; ring
  · rw [abs_of_neg (not_le.mp h)]; ring

private lemma example55Sol_continuous : Continuous example55Sol := by
  rw [show example55Sol = fun x : ℝ ↦ 1 - |x| from funext example55Sol_eq_one_sub_abs]
  exact continuous_const.sub continuous_abs

private lemma example55Sol_eq_zero_of_mem_frontier {x : ℝ}
    (hx : x ∈ frontier (Set.Ioo (-1 : ℝ) 1)) : example55Sol x = 0 := by
  rw [frontier_Ioo (by norm_num : (-1 : ℝ) < 1)] at hx
  rcases hx with rfl | rfl <;> simp

/-- The tent profile `example55Sol` is the viscosity solution of the homogeneous-Dirichlet eikonal
problem `|u'| = 1` on `(-1, 1)` with `u(-1) = u(1) = 0`. -/
theorem isDirichletEikonalSolution_example55Sol :
    IsDirichletEikonalSolution (Set.Ioo (-1 : ℝ) 1) (fun _ ↦ 1) example55Sol := by
  rw [isDirichletEikonalSolution_iff,
    isDirichletEikonalSubsolution_iff_touchesFromAboveOn isOpen_Ioo (Metric.isBounded_Ioo (-1) 1),
    isDirichletEikonalSupersolution_iff_touchesFromBelowOn isOpen_Ioo (Metric.isBounded_Ioo (-1) 1)]
  refine ⟨⟨example55Sol_continuous.continuousOn, ?_, fun x hx ↦
      (example55Sol_eq_zero_of_mem_frontier hx).le⟩,
    ⟨example55Sol_continuous.continuousOn, ?_, fun x hx ↦
      (example55Sol_eq_zero_of_mem_frontier hx).ge⟩⟩
  · intro x₀ hx₀ φ hφ ht
    rw [norm_gradient_real_eq_abs_deriv]
    rw [touchesFromAboveOn_iff] at ht
    rcases ht with ⟨-, hx₀_eq, hle_ev⟩
    rw [nhdsWithin_eq_nhds.mpr (isOpen_Ioo.mem_nhds hx₀)] at hle_ev
    simp only [example55Sol_eq_one_sub_abs] at hx₀_eq hle_ev
    have hd : HasDerivAt φ (deriv φ x₀) x₀ := (hφ.differentiableAt one_ne_zero).hasDerivAt
    have hshift : Tendsto (fun t : ℝ ↦ x₀ + t) (𝓝 0) (𝓝 x₀) := by
      have hc : Continuous (fun t : ℝ ↦ x₀ + t) := by fun_prop
      have h := hc.tendsto 0
      rwa [add_zero] at h
    have hge_neg_one : -1 ≤ deriv φ x₀ := by
      refine ge_of_tendsto hd.tendsto_slope_zero_right ?_
      filter_upwards [(hshift.mono_left nhdsWithin_le_nhds).eventually hle_ev,
        self_mem_nhdsWithin] with t ht_le ht_pos
      have ht0 : (0 : ℝ) < t := ht_pos
      have habs : |x₀ + t| - |x₀| ≤ t := by
        calc |x₀ + t| - |x₀| ≤ |(x₀ + t) - x₀| := abs_sub_abs_le_abs_sub (x₀ + t) x₀
          _ = |t| := by ring_nf
          _ = t := abs_of_pos ht0
      have hdiff : -t ≤ φ (x₀ + t) - φ x₀ := by linarith
      have hmul := mul_le_mul_of_nonneg_left hdiff (inv_pos.mpr ht0).le
      have hcancel : t⁻¹ * (-t) = -1 := by field_simp [ht0.ne']
      simp only [smul_eq_mul]
      linarith
    have hle_one : deriv φ x₀ ≤ 1 := by
      refine le_of_tendsto hd.tendsto_slope_zero_left ?_
      filter_upwards [(hshift.mono_left nhdsWithin_le_nhds).eventually hle_ev,
        self_mem_nhdsWithin] with t ht_le ht_neg
      have ht0 : t < (0 : ℝ) := ht_neg
      have habs : |x₀ + t| - |x₀| ≤ -t := by
        calc |x₀ + t| - |x₀| ≤ |(x₀ + t) - x₀| := abs_sub_abs_le_abs_sub (x₀ + t) x₀
          _ = |t| := by ring_nf
          _ = -t := abs_of_neg ht0
      have hdiff : t ≤ φ (x₀ + t) - φ x₀ := by linarith
      have hmul := mul_le_mul_of_nonpos_left hdiff (inv_lt_zero.mpr ht0).le
      have hcancel : t⁻¹ * t = 1 := inv_mul_cancel₀ ht0.ne
      simp only [smul_eq_mul]
      linarith
    linarith [abs_le.mpr ⟨hge_neg_one, hle_one⟩]
  · intro x₀ hx₀ ψ hψ ht
    rw [norm_gradient_real_eq_abs_deriv]
    rw [touchesFromBelowOn_iff] at ht
    rcases ht with ⟨-, hx₀_eq, hle_ev⟩
    rw [nhdsWithin_eq_nhds.mpr (isOpen_Ioo.mem_nhds hx₀)] at hle_ev
    simp only [example55Sol_eq_one_sub_abs] at hx₀_eq hle_ev
    have hd : HasDerivAt ψ (deriv ψ x₀) x₀ := (hψ.differentiableAt one_ne_zero).hasDerivAt
    rcases lt_trichotomy x₀ 0 with hx₀_neg | rfl | hx₀_pos
    · have hmin : IsLocalMin (fun y : ℝ ↦ (1 + y) - ψ y) x₀ := by
        filter_upwards [hle_ev, isOpen_Iio.mem_nhds hx₀_neg] with y hy hy_neg
        have hy_abs : |y| = -y := abs_of_neg hy_neg
        have hx₀_abs : |x₀| = -x₀ := abs_of_neg hx₀_neg
        linarith
      have hd_sub : HasDerivAt (fun y : ℝ ↦ (1 + y) - ψ y) (1 - deriv ψ x₀) x₀ :=
        ((hasDerivAt_id x₀).const_add 1).sub hd
      have h0 : 1 - deriv ψ x₀ = 0 := hmin.hasDerivAt_eq_zero hd_sub
      have h1 : deriv ψ x₀ = 1 := by linarith
      simp [h1]
    · exfalso
      simp only [abs_zero, sub_zero] at hx₀_eq
      have hshift0 : Tendsto (fun t : ℝ ↦ (0 : ℝ) + t) (𝓝 0) (𝓝 0) := by
        have hc0 : Continuous (fun t : ℝ ↦ (0 : ℝ) + t) := by fun_prop
        have h := hc0.tendsto 0
        rwa [add_zero] at h
      have hle_neg_one : deriv ψ 0 ≤ -1 := by
        refine le_of_tendsto hd.tendsto_slope_zero_right ?_
        filter_upwards [(hshift0.mono_left nhdsWithin_le_nhds).eventually hle_ev,
          self_mem_nhdsWithin] with t ht_le ht_pos
        have ht0 : (0 : ℝ) < t := ht_pos
        have ht_abs : |0 + t| = t := by simp [abs_of_pos ht0]
        have hdiff : ψ (0 + t) - ψ 0 ≤ -t := by linarith
        have hmul := mul_le_mul_of_nonneg_left hdiff (inv_pos.mpr ht0).le
        have hcancel : t⁻¹ * (-t) = -1 := by field_simp [ht0.ne']
        simp only [smul_eq_mul]
        linarith
      have hge_one : 1 ≤ deriv ψ 0 := by
        refine ge_of_tendsto hd.tendsto_slope_zero_left ?_
        filter_upwards [(hshift0.mono_left nhdsWithin_le_nhds).eventually hle_ev,
          self_mem_nhdsWithin] with t ht_le ht_neg
        have ht0 : t < (0 : ℝ) := ht_neg
        have ht_abs : |0 + t| = -t := by simp [abs_of_neg ht0]
        have hdiff : ψ (0 + t) - ψ 0 ≤ t := by linarith
        have hmul := mul_le_mul_of_nonpos_left hdiff (inv_lt_zero.mpr ht0).le
        have hcancel : t⁻¹ * t = 1 := inv_mul_cancel₀ ht0.ne
        simp only [smul_eq_mul]
        linarith
      linarith
    · have hmin : IsLocalMin (fun y : ℝ ↦ (1 - y) - ψ y) x₀ := by
        filter_upwards [hle_ev, isOpen_Ioi.mem_nhds hx₀_pos] with y hy hy_pos
        have hy_abs : |y| = y := abs_of_pos hy_pos
        have hx₀_abs : |x₀| = x₀ := abs_of_pos hx₀_pos
        linarith
      have hd_sub : HasDerivAt (fun y : ℝ ↦ (1 - y) - ψ y) (-1 - deriv ψ x₀) x₀ := by
        have h := ((hasDerivAt_id x₀).neg.const_add 1).sub hd
        exact h.congr_of_eventuallyEq (.of_forall fun y ↦ by simp [sub_eq_add_neg])
      have h0 : -1 - deriv ψ x₀ = 0 := hmin.hasDerivAt_eq_zero hd_sub
      have h1 : deriv ψ x₀ = -1 := by linarith
      simp [h1]

/-- Any homogeneous-Dirichlet eikonal viscosity solution of `|v'| = 1` on `(-1, 1)` with zero
boundary values coincides with `example55Sol` on `[-1, 1]`. -/
theorem eqOn_Icc_example55Sol_of_isDirichletEikonalSolution {v : ℝ → ℝ}
    (hv : IsDirichletEikonalSolution (Set.Ioo (-1 : ℝ) 1) (fun _ ↦ 1) v) :
    Set.EqOn v example55Sol (Set.Icc (-1 : ℝ) 1) := by
  rw [← closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
  exact eqOn_closure_of_isDirichletEikonalSolution_of_pos isOpen_Ioo (Metric.isBounded_Ioo (-1) 1)
    continuousOn_const (fun _ _ ↦ one_pos) hv isDirichletEikonalSolution_example55Sol

/-- Any homogeneous-Dirichlet eikonal viscosity solution of `|v'| = 1` on `(-1, 1)` with zero
boundary values coincides with `example55Sol` on `(-1, 1)`. -/
theorem eqOn_example55Sol_of_isDirichletEikonalSolution {v : ℝ → ℝ}
    (hv : IsDirichletEikonalSolution (Set.Ioo (-1 : ℝ) 1) (fun _ ↦ 1) v) :
    Set.EqOn v example55Sol (Set.Ioo (-1 : ℝ) 1) :=
  (eqOn_Icc_example55Sol_of_isDirichletEikonalSolution hv).mono Set.Ioo_subset_Icc_self

/-- Existence and uniqueness of the homogeneous-Dirichlet eikonal viscosity solution
`u(x) = 1 - |x|` of `|u'| = 1` on `(-1, 1)` with `u(-1) = u(1) = 0`. -/
theorem exists_unique_isDirichletEikonalSolution_example55 :
    ∃ u : ℝ → ℝ,
      IsDirichletEikonalSolution (Set.Ioo (-1 : ℝ) 1) (fun _ ↦ 1) u ∧
        (∀ x ∈ Set.Ioo (-1 : ℝ) 1, u x = 1 - |x|) ∧
        ∀ v, IsDirichletEikonalSolution (Set.Ioo (-1 : ℝ) 1) (fun _ ↦ 1) v →
          Set.EqOn v u (Set.Ioo (-1 : ℝ) 1) :=
  ⟨example55Sol, isDirichletEikonalSolution_example55Sol,
    fun x _ ↦ example55Sol_eq_one_sub_abs x,
    fun _ hv ↦ eqOn_example55Sol_of_isDirichletEikonalSolution hv⟩

/-- Bridge identifying the Example 5.5 tent profile `x ↦ example55Sol (x 0)` on
`EuclideanSpace ℝ (Fin 1)` with the stationary Hamilton–Jacobi viscosity solution
`Viscosity.isStationaryHJSolutionOn_eikonalCone_fin1` on `Metric.ball 0 1`. -/
theorem isStationaryHJSolutionOn_example55_fin1 :
    Viscosity.IsStationaryHJSolutionOn
      (fun (_ : EuclideanSpace ℝ (Fin 1)) p ↦ ‖p‖ - 1)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1)
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ example55Sol (x 0)) := by
  refine Viscosity.isStationaryHJSolutionOn_eikonalCone_fin1.congr
    (fun _ _ _ ↦ rfl) fun x _ ↦ ?_
  rw [example55Sol_eq_one_sub_abs, EuclideanSpace.norm_eq]
  simp [Real.sqrt_sq_eq_abs]

end Example55

end Papers.arxiv_2508_13230
