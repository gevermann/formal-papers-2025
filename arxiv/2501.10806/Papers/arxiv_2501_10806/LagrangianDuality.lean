module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Chandak, "Nonexpansive Mappings
   in Two-Time-Scale Stochastic Approximation: Finite-Time Analysis", arXiv:2501.10806,
   https://arxiv.org/abs/2501.10806, DOI: https://doi.org/10.1137/25m1725000. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FormalizedPaper.FirmlyNonexpansive
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import PaperLib.Optimization.FirstOrder.StrongSmooth
import PaperLib.Optimization.Conic.Duality
import PaperLib.Optimization.NonlinearProgramming.LagrangeNewton.KKTEnvelope
import PaperLib.Optimization.Minimax.DanskinEnvelope
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Lagrangian Strong Monotonicity, Cocoercivity, and Slater Dual Existence

Unconstrained strong monotonicity under surjective linear constraints, constrained cocoercivity in
both division-free and positive-norm forms, closed convex sublevel feasibility, and Slater dual
multiplier existence proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_10806.existsUnique_unconstrainedLagrangianMaximizer`,
  `Papers.arxiv_2501_10806.isStronglyMonotoneOperator_neg_comp_unconstrained_of_rightInverse`,
  `Papers.arxiv_2501_10806.exists_isStronglyMonotoneOperator_neg_comp_unconstrained`
* `Papers.arxiv_2501_10806.existsUnique_constrainedLagrangianMaximizer`,
  `Papers.arxiv_2501_10806.mul_norm_sub_sq_le_opNorm_sq_mul_inner_neg_comp`,
  `Papers.arxiv_2501_10806.isCocoercive_neg_comp_constrained`,
  `Papers.arxiv_2501_10806.isCocoercive_sub_comp_constrained`
* `Papers.arxiv_2501_10806.isClosed_convex_sublevel_and_subset_interior`,
  `Papers.arxiv_2501_10806.exists_lagrangian_dual_of_slater`

## Source correspondence

* `\label{lemma:Lagrangian}` and `\label{coro:Lagrangian}` in
  `article_arXiv.tex`, Section `\label{sec:applications}` and
  Appendix `\label{app:applications-proof}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Metric Set Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2501_10806

/-! ### 3. Lagrangian Strong Monotonicity, Cocoercivity, and Slater Dual Existence -/

section LagrangianOperators

variable {E₁ E₂ : Type*}
variable [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
variable [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]

/-- Subtracting a continuous linear functional `x ↦ ⟪A.adjoint lam, x⟫_ℝ` preserves
`ρ`-strong concavity on any subset `X`. -/
private lemma strongConcaveOn_sub_inner_adjoint {X : Set E₁} {H₀ : E₁ → ℝ} {ρ : ℝ}
    (hconc : StrongConcaveOn X ρ H₀) (A : E₁ →L[ℝ] E₂) (lam : E₂) :
    StrongConcaveOn X ρ (fun x ↦ H₀ x - ⟪A.adjoint lam, x⟫_ℝ) := by
  refine ⟨hconc.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h := hconc.2 hx hy ha hb hab
  have hlin : ⟪A.adjoint lam, a • x + b • y⟫_ℝ =
      a * ⟪A.adjoint lam, x⟫_ℝ + b * ⟪A.adjoint lam, y⟫_ℝ := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  simp only [smul_eq_mul] at h ⊢
  rw [hlin]
  linarith

/-- Fréchet derivative of `x ↦ H₀ x - ⟪A.adjoint lam, x⟫_ℝ` is
`innerSL ℝ (g₀ x - A.adjoint lam)`. -/
private lemma hasFDerivAt_sub_inner_adjoint {H₀ : E₁ → ℝ} {g₀ : E₁ → E₁}
    (hd : ∀ x, HasFDerivAt H₀ (innerSL ℝ (g₀ x)) x) (A : E₁ →L[ℝ] E₂) (lam : E₂) (x : E₁) :
    HasFDerivAt (fun z ↦ H₀ z - ⟪A.adjoint lam, z⟫_ℝ) (innerSL ℝ (g₀ x - A.adjoint lam)) x := by
  have hsub := (hd x).sub (innerSL ℝ (A.adjoint lam)).hasFDerivAt
  refine hsub.congr_fderiv ?_
  ext v
  simp only [sub_apply, innerSL_apply_apply, inner_sub_left]

/-- **Unconstrained Lagrangian primal maximizer existence and uniqueness**: if `H₀` is
`ρ`-strongly concave (`0 < ρ`) on `Set.univ` with gradient `g₀`, then for every multiplier
`lam : E₂` there exists a unique `xStar : E₁` such that `g₀ xStar = A.adjoint lam`. -/
theorem existsUnique_unconstrainedLagrangianMaximizer {H₀ : E₁ → ℝ} {g₀ : E₁ → E₁} {ρ : ℝ}
    (hρ : 0 < ρ) (hconc : StrongConcaveOn univ ρ H₀)
    (hd : ∀ x, HasFDerivAt H₀ (innerSL ℝ (g₀ x)) x) (A : E₁ →L[ℝ] E₂) (lam : E₂) :
    ∃! xStar : E₁, g₀ xStar = A.adjoint lam := by
  have hsc := strongConcaveOn_sub_inner_adjoint hconc A lam
  have hderiv := hasFDerivAt_sub_inner_adjoint hd A lam
  have hcont : ContinuousOn (fun x ↦ H₀ x - ⟪A.adjoint lam, x⟫_ℝ) univ :=
    (continuous_iff_continuousAt.mpr fun x ↦ (hderiv x).continuousAt).continuousOn
  have hconcave : ConcaveOn ℝ univ (fun x ↦ H₀ x - ⟪A.adjoint lam, x⟫_ℝ) :=
    strongConcaveOn_zero.mp (hsc.mono hρ.le)
  obtain ⟨xStar, ⟨-, hmax⟩, huniq⟩ :=
    Optimization.existsUnique_isMaxOn_of_strongConcaveOn univ_nonempty isClosed_univ hcont hsc hρ
  have hiff : ∀ x : E₁, IsMaxOn (fun z ↦ H₀ z - ⟪A.adjoint lam, z⟫_ℝ) univ x ↔
      g₀ x = A.adjoint lam := fun x ↦ by
    rw [Optimization.isMaxOn_univ_iff_grad_eq_zero_of_concaveOn hconcave (hderiv x), sub_eq_zero]
  exact ⟨xStar, (hiff xStar).mp hmax, fun x hx ↦ huniq x ⟨mem_univ x, (hiff x).mpr hx⟩⟩

/-- **Lagrangian strong monotonicity without projection (exact right-inverse constant)**:
on a nontrivial `E₂`, for a continuous linear right inverse `R : E₂ →L[ℝ] E₁` of `A`
(`A ∘L R = id`), we have `0 < ‖R‖` and `lam ↦ -(A (xStar lam))` is `(ρ / (L * ‖R‖) ^ 2)`-strongly
monotone. -/
theorem isStronglyMonotoneOperator_neg_comp_unconstrained_of_rightInverse [Nontrivial E₂]
    {H₀ : E₁ → ℝ} {g₀ : E₁ → E₁} {ρ L : ℝ} (hρ : 0 < ρ) (hL : 0 < L)
    (hconc : StrongConcaveOn univ ρ H₀)
    (hsmooth : TauCeti.HasLipschitzGrad L H₀ g₀)
    {A : E₁ →L[ℝ] E₂} {R : E₂ →L[ℝ] E₁} (hR : A.comp R = ContinuousLinearMap.id ℝ E₂)
    {xStar : E₂ → E₁} (hxStar : ∀ lam, g₀ (xStar lam) = A.adjoint lam) :
    0 < ‖R‖ ∧
      IsStronglyMonotoneOperator (ρ / (L * ‖R‖) ^ 2) (fun lam : E₂ ↦ -(A (xStar lam))) := by
  have hR_pos : 0 < ‖R‖ := by
    obtain ⟨y, hy⟩ := exists_ne (0 : E₂)
    have hRy_ne : R y ≠ 0 := by
      intro h0
      have h1 := DFunLike.congr_fun hR y
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, h0, map_zero] at h1
      exact hy h1.symm
    have hle := R.le_opNorm y
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hRy_pos : 0 < ‖R y‖ := norm_pos_iff.mpr hRy_ne
    nlinarith
  refine ⟨hR_pos, fun lam₁ lam₂ ↦ ?_⟩
  have hmono : ρ * ‖xStar lam₁ - xStar lam₂‖ ^ 2 ≤
      ⟪-(A (xStar lam₁)) - (-(A (xStar lam₂))), lam₁ - lam₂⟫_ℝ := by
    have ham := Optimization.mul_norm_sub_sq_le_neg_inner_sub_of_strongConcaveOn hconc
      (mem_univ (xStar lam₂)) (mem_univ (xStar lam₁))
      (hsmooth.hasFDerivAt (xStar lam₂)) (hsmooth.hasFDerivAt (xStar lam₁))
    have hinner : -⟪g₀ (xStar lam₁) - g₀ (xStar lam₂), xStar lam₁ - xStar lam₂⟫_ℝ =
        ⟪-(A (xStar lam₁)) - (-(A (xStar lam₂))), lam₁ - lam₂⟫_ℝ := by
      rw [hxStar lam₁, hxStar lam₂, ← map_sub, ContinuousLinearMap.adjoint_inner_left,
        map_sub, real_inner_comm]
      have hneg : -(A (xStar lam₁)) - -(A (xStar lam₂)) = -(A (xStar lam₁) - A (xStar lam₂)) := by
        abel
      rw [hneg, inner_neg_left]
    linarith
  have hlam_le : ‖lam₁ - lam₂‖ ≤ L * ‖R‖ * ‖xStar lam₁ - xStar lam₂‖ := by
    have hinner_eq : ∀ v : E₁, ⟪g₀ (xStar lam₁) - g₀ (xStar lam₂), v⟫_ℝ =
        ⟪lam₁ - lam₂, A v⟫_ℝ := fun v ↦ by
      rw [hxStar lam₁, hxStar lam₂, ← map_sub, ContinuousLinearMap.adjoint_inner_left]
    have hR_bound : ‖lam₁ - lam₂‖ ≤ ‖R‖ * ‖g₀ (xStar lam₁) - g₀ (xStar lam₂)‖ :=
      PaperLib.Optimization.norm_le_opNorm_mul_of_inner_eq hR hinner_eq
    calc ‖lam₁ - lam₂‖
        ≤ ‖R‖ * ‖g₀ (xStar lam₁) - g₀ (xStar lam₂)‖ := hR_bound
      _ ≤ ‖R‖ * (L * ‖xStar lam₁ - xStar lam₂‖) :=
          mul_le_mul_of_nonneg_left (hsmooth.lipschitz _ _) hR_pos.le
      _ = L * ‖R‖ * ‖xStar lam₁ - xStar lam₂‖ := by ring
  have hlam_sq : ‖lam₁ - lam₂‖ ^ 2 ≤ (L * ‖R‖) ^ 2 * ‖xStar lam₁ - xStar lam₂‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hlam_le 2
    rwa [mul_pow] at hsq
  have hdiv : ‖lam₁ - lam₂‖ ^ 2 / (L * ‖R‖) ^ 2 ≤ ‖xStar lam₁ - xStar lam₂‖ ^ 2 :=
    (div_le_iff₀ (sq_pos_of_pos (mul_pos hL hR_pos))).mpr (by linarith)
  calc ρ / (L * ‖R‖) ^ 2 * ‖lam₁ - lam₂‖ ^ 2
      = ρ * (‖lam₁ - lam₂‖ ^ 2 / (L * ‖R‖) ^ 2) := by ring
    _ ≤ ρ * ‖xStar lam₁ - xStar lam₂‖ ^ 2 := mul_le_mul_of_nonneg_left hdiv hρ.le
    _ ≤ ⟪-(A (xStar lam₁)) - (-(A (xStar lam₂))), lam₁ - lam₂⟫_ℝ := hmono

/-- **Lagrangian strong monotonicity without projection**: if `H₀` is `ρ`-strongly concave
(`0 < ρ`) and `L`-smooth (`0 < L`) on `Set.univ`, `A : E₁ →L[ℝ] E₂` is surjective, and `xStar`
solves `g₀ (xStar lam) = A.adjoint lam` for all `lam`, then there exists `c > 0` such that
`lam ↦ -(A (xStar lam))` is `c`-strongly monotone. -/
theorem exists_isStronglyMonotoneOperator_neg_comp_unconstrained
    {H₀ : E₁ → ℝ} {g₀ : E₁ → E₁} {ρ L : ℝ} (hρ : 0 < ρ) (hL : 0 < L)
    (hconc : StrongConcaveOn univ ρ H₀)
    (hsmooth : TauCeti.HasLipschitzGrad L H₀ g₀)
    {A : E₁ →L[ℝ] E₂} (hA_surj : Function.Surjective A)
    {xStar : E₂ → E₁} (hxStar : ∀ lam, g₀ (xStar lam) = A.adjoint lam) :
    ∃ c : ℝ, 0 < c ∧ IsStronglyMonotoneOperator c (fun lam : E₂ ↦ -(A (xStar lam))) := by
  by_cases hsub : Subsingleton E₂
  · refine ⟨1, zero_lt_one, fun lam₁ lam₂ ↦ ?_⟩
    rw [Subsingleton.elim lam₁ lam₂]
    simp
  · have : Nontrivial E₂ := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨R, hR, -⟩ :=
      PaperLib.Optimization.exists_continuousLinearMap_rightInverse_of_surjective hA_surj
    obtain ⟨hR_pos, hsm⟩ :=
      isStronglyMonotoneOperator_neg_comp_unconstrained_of_rightInverse hρ hL hconc hsmooth hR
        hxStar
    exact ⟨ρ / (L * ‖R‖) ^ 2, by positivity, hsm⟩

/-- **Constrained Lagrangian primal maximizer existence, uniqueness, and variational /
projected fixed-point equivalence**: for a nonempty closed convex set `X`, `ρ`-strongly concave
(`0 < ρ`) Fréchet differentiable `H₀`, and any `lam : E₂`, there exists a unique `xHat ∈ X`
maximizing `x ↦ H₀ x - ⟪A.adjoint lam, x⟫_ℝ` on `X`, equivalently characterized by the variational
inequality `∀ x ∈ X, ⟪x - xHat, g₀ xHat - A.adjoint lam⟫_ℝ ≤ 0` or the projected fixed-point
equation `P_X (xHat + c • (g₀ xHat - A.adjoint lam)) = xHat` for any `c > 0`. -/
theorem existsUnique_constrainedLagrangianMaximizer {X : Set E₁} (hX_ne : X.Nonempty)
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    {H₀ : E₁ → ℝ} {g₀ : E₁ → E₁} {ρ : ℝ} (hρ : 0 < ρ)
    (hconc : StrongConcaveOn X ρ H₀)
    (hd : ∀ x, HasFDerivAt H₀ (innerSL ℝ (g₀ x)) x) (A : E₁ →L[ℝ] E₂) (lam : E₂) :
    ∃! xHat : E₁,
      xHat ∈ X ∧
        (∀ x ∈ X, ⟪x - xHat, g₀ xHat - A.adjoint lam⟫_ℝ ≤ 0) ∧
        (∀ c : ℝ, 0 < c →
          GameTheory.hilbertProjection X hX_ne hX_closed.isComplete hX_conv
            (xHat + c • (g₀ xHat - A.adjoint lam)) = xHat) := by
  have hsc := strongConcaveOn_sub_inner_adjoint hconc A lam
  have hderiv := hasFDerivAt_sub_inner_adjoint hd A lam
  have hcont : ContinuousOn (fun x ↦ H₀ x - ⟪A.adjoint lam, x⟫_ℝ) X :=
    (continuous_iff_continuousAt.mpr fun x ↦ (hderiv x).continuousAt).continuousOn
  have hconcave : ConcaveOn ℝ X (fun x ↦ H₀ x - ⟪A.adjoint lam, x⟫_ℝ) :=
    strongConcaveOn_zero.mp (hsc.mono hρ.le)
  obtain ⟨xHat, ⟨hxHat_mem, hxHat_max⟩, huniq⟩ :=
    Optimization.existsUnique_isMaxOn_of_strongConcaveOn hX_ne hX_closed hcont hsc hρ
  have hvi : ∀ x ∈ X, ⟪x - xHat, g₀ xHat - A.adjoint lam⟫_ℝ ≤ 0 := fun x hx ↦ by
    rw [real_inner_comm]
    exact Optimization.inner_sub_nonpos_of_isMaxOn hX_conv hxHat_max hxHat_mem (hderiv xHat) x hx
  have hproj : ∀ c : ℝ, 0 < c →
      GameTheory.hilbertProjection X hX_ne hX_closed.isComplete hX_conv
        (xHat + c • (g₀ xHat - A.adjoint lam)) = xHat := by
    intro c hc
    have hvi_sol : GameTheory.IsVariationalInequalitySol X (fun z ↦ -(g₀ z - A.adjoint lam)) xHat :=
      ⟨hxHat_mem, fun x hx ↦ by
        rw [inner_neg_left, neg_nonneg, real_inner_comm]
        exact hvi x hx⟩
    have hfp := (GameTheory.isVariationalInequalitySol_iff_hilbertProjection_eq
      hX_ne hX_closed.isComplete hX_conv hc).mp hvi_sol
    simpa only [smul_neg, sub_neg_eq_add] using hfp
  refine ⟨xHat, ⟨hxHat_mem, hvi, hproj⟩, fun u ⟨huX, hu_vi, _⟩ ↦ ?_⟩
  have hu_max : IsMaxOn (fun x ↦ H₀ x - ⟪A.adjoint lam, x⟫_ℝ) X u := by
    rw [Optimization.isMaxOn_iff_variational_of_concaveOn hconcave huX (hderiv u)]
    intro x hx
    rw [real_inner_comm]
    exact hu_vi x hx
  exact huniq u ⟨huX, hu_max⟩

/-- **Division-free constrained Lagrangian cocoercivity** (valid for every `A : E₁ →L[ℝ] E₂`,
including `A = 0`): if `xHat lam ∈ X` satisfies the constrained variational inequality
`∀ x ∈ X, ⟪x - xHat lam, g₀ (xHat lam) - A.adjoint lam⟫_ℝ ≤ 0`, then
`ρ * ‖A (xHat lam₁) - A (xHat lam₂)‖ ^ 2 ≤
‖A‖ ^ 2 * ⟪-(A (xHat lam₁)) - (-(A (xHat lam₂))), lam₁ - lam₂⟫_ℝ`. -/
theorem mul_norm_sub_sq_le_opNorm_sq_mul_inner_neg_comp {X : Set E₁}
    {H₀ : E₁ → ℝ} {g₀ : E₁ → E₁} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hconc : StrongConcaveOn X ρ H₀)
    (hd : ∀ x, HasFDerivAt H₀ (innerSL ℝ (g₀ x)) x) (A : E₁ →L[ℝ] E₂)
    {xHat : E₂ → E₁} (hxHat_mem : ∀ lam, xHat lam ∈ X)
    (hxHat_vi : ∀ lam, ∀ x ∈ X, ⟪x - xHat lam, g₀ (xHat lam) - A.adjoint lam⟫_ℝ ≤ 0)
    (lam₁ lam₂ : E₂) :
    ρ * ‖A (xHat lam₁) - A (xHat lam₂)‖ ^ 2 ≤
      ‖A‖ ^ 2 * ⟪-(A (xHat lam₁)) - (-(A (xHat lam₂))), lam₁ - lam₂⟫_ℝ := by
  have h1 := hxHat_vi lam₂ (xHat lam₁) (hxHat_mem lam₁)
  have h2 := hxHat_vi lam₁ (xHat lam₂) (hxHat_mem lam₂)
  have hrev : xHat lam₂ - xHat lam₁ = -(xHat lam₁ - xHat lam₂) := by abel
  rw [hrev, inner_neg_left] at h2
  have hcomb : -⟪xHat lam₁ - xHat lam₂, g₀ (xHat lam₁) - g₀ (xHat lam₂)⟫_ℝ ≤
      -⟪xHat lam₁ - xHat lam₂, A.adjoint lam₁ - A.adjoint lam₂⟫_ℝ := by
    rw [inner_sub_right] at h1 h2
    rw [inner_sub_right, inner_sub_right]
    linarith
  have ham := Optimization.mul_norm_sub_sq_le_neg_inner_sub_of_strongConcaveOn hconc
    (hxHat_mem lam₂) (hxHat_mem lam₁) (hd (xHat lam₂)) (hd (xHat lam₁))
  rw [real_inner_comm (g₀ (xHat lam₁) - g₀ (xHat lam₂)) (xHat lam₁ - xHat lam₂)] at hcomb
  have hadj : -⟪xHat lam₁ - xHat lam₂, A.adjoint lam₁ - A.adjoint lam₂⟫_ℝ =
      ⟪-(A (xHat lam₁)) - (-(A (xHat lam₂))), lam₁ - lam₂⟫_ℝ := by
    rw [← map_sub, ContinuousLinearMap.adjoint_inner_right, map_sub]
    have hneg : -(A (xHat lam₁)) - -(A (xHat lam₂)) = -(A (xHat lam₁) - A (xHat lam₂)) := by abel
    rw [hneg, inner_neg_left]
  have hmono : ρ * ‖xHat lam₁ - xHat lam₂‖ ^ 2 ≤
      ⟪-(A (xHat lam₁)) - (-(A (xHat lam₂))), lam₁ - lam₂⟫_ℝ := by
    linarith
  have hAnorm : ‖A (xHat lam₁) - A (xHat lam₂)‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖xHat lam₁ - xHat lam₂‖ ^ 2 := by
    rw [← map_sub, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm _) 2
  calc ρ * ‖A (xHat lam₁) - A (xHat lam₂)‖ ^ 2
      ≤ ρ * (‖A‖ ^ 2 * ‖xHat lam₁ - xHat lam₂‖ ^ 2) := mul_le_mul_of_nonneg_left hAnorm hρ
    _ = ‖A‖ ^ 2 * (ρ * ‖xHat lam₁ - xHat lam₂‖ ^ 2) := by ring
    _ ≤ ‖A‖ ^ 2 * ⟪-(A (xHat lam₁)) - (-(A (xHat lam₂))), lam₁ - lam₂⟫_ℝ :=
        mul_le_mul_of_nonneg_left hmono (sq_nonneg _)

/-- **Constrained Lagrangian cocoercivity**: for `A ≠ 0`, `lam ↦ -(A (xHat lam))` is
`(ρ / ‖A‖ ^ 2)`-cocoercive. -/
theorem isCocoercive_neg_comp_constrained {X : Set E₁}
    {H₀ : E₁ → ℝ} {g₀ : E₁ → E₁} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hconc : StrongConcaveOn X ρ H₀)
    (hd : ∀ x, HasFDerivAt H₀ (innerSL ℝ (g₀ x)) x) {A : E₁ →L[ℝ] E₂} (hA : A ≠ 0)
    {xHat : E₂ → E₁} (hxHat_mem : ∀ lam, xHat lam ∈ X)
    (hxHat_vi : ∀ lam, ∀ x ∈ X, ⟪x - xHat lam, g₀ (xHat lam) - A.adjoint lam⟫_ℝ ≤ 0) :
    IsCocoercive (ρ / ‖A‖ ^ 2) (fun lam : E₂ ↦ -(A (xHat lam))) := by
  have hA2_pos : 0 < ‖A‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hA)
  intro lam₁ lam₂
  have h := mul_norm_sub_sq_le_opNorm_sq_mul_inner_neg_comp hρ hconc hd A hxHat_mem hxHat_vi
    lam₁ lam₂
  have hnorm : ‖-(A (xHat lam₁)) - -(A (xHat lam₂))‖ = ‖A (xHat lam₁) - A (xHat lam₂)‖ := by
    rw [show -(A (xHat lam₁)) - -(A (xHat lam₂)) = -(A (xHat lam₁) - A (xHat lam₂)) by abel,
      norm_neg]
  rw [hnorm, div_mul_eq_mul_div, div_le_iff₀ hA2_pos]
  linarith

/-- **Shifted constrained Lagrangian cocoercivity**: for `A ≠ 0` and any `b₀ : E₂`,
`lam ↦ b₀ - A (xHat lam)` is `(ρ / ‖A‖ ^ 2)`-cocoercive. -/
theorem isCocoercive_sub_comp_constrained {X : Set E₁}
    {H₀ : E₁ → ℝ} {g₀ : E₁ → E₁} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hconc : StrongConcaveOn X ρ H₀)
    (hd : ∀ x, HasFDerivAt H₀ (innerSL ℝ (g₀ x)) x) {A : E₁ →L[ℝ] E₂} (hA : A ≠ 0)
    {xHat : E₂ → E₁} (hxHat_mem : ∀ lam, xHat lam ∈ X)
    (hxHat_vi : ∀ lam, ∀ x ∈ X, ⟪x - xHat lam, g₀ (xHat lam) - A.adjoint lam⟫_ℝ ≤ 0)
    (b₀ : E₂) :
    IsCocoercive (ρ / ‖A‖ ^ 2) (fun lam : E₂ ↦ b₀ - A (xHat lam)) := by
  have hcoc := isCocoercive_neg_comp_constrained hρ hconc hd hA hxHat_mem hxHat_vi
  intro lam₁ lam₂
  have hsub : (b₀ - A (xHat lam₁)) - (b₀ - A (xHat lam₂)) =
      -(A (xHat lam₁)) - -(A (xHat lam₂)) := by abel
  rw [hsub]
  exact hcoc lam₁ lam₂

end LagrangianOperators

/-! ### 4. Sublevel Feasibility and Slater Dual Multiplier Existence -/

section SublevelFeasibility

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]

/-- A finite intersection of nonpositive sublevel sets `X = {x | ∀ i : Fin m, H_i i x ≤ 0}` of
continuous convex functions is closed and convex, and the strict sublevel set
`{x | ∀ i : Fin m, H_i i x < 0}` lies inside `interior X`. -/
theorem isClosed_convex_sublevel_and_subset_interior {m : ℕ} {H : Fin m → E₁ → ℝ}
    (hcont : ∀ i, Continuous (H i)) (hconv : ∀ i, ConvexOn ℝ univ (H i)) :
    IsClosed {x : E₁ | ∀ i, H i x ≤ 0} ∧
      Convex ℝ {x : E₁ | ∀ i, H i x ≤ 0} ∧
      {x : E₁ | ∀ i, H i x < 0} ⊆ interior {x : E₁ | ∀ i, H i x ≤ 0} := by
  have hX_eq : {x : E₁ | ∀ i, H i x ≤ 0} = ⋂ i, {x : E₁ | H i x ≤ 0} := by
    ext x
    simp
  have hclosed : IsClosed {x : E₁ | ∀ i, H i x ≤ 0} := by
    rw [hX_eq]
    exact isClosed_iInter fun i ↦ isClosed_le (hcont i) continuous_const
  have hconvex : Convex ℝ {x : E₁ | ∀ i, H i x ≤ 0} := by
    rw [hX_eq]
    refine convex_iInter fun i ↦ ?_
    simpa only [mem_univ, true_and] using (hconv i).convex_le 0
  have hopen : IsOpen {x : E₁ | ∀ i, H i x < 0} := by
    have heq : {x : E₁ | ∀ i, H i x < 0} = ⋂ i, {x : E₁ | H i x < 0} := by
      ext x
      simp
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt (hcont i) continuous_const
  have hsub : {x : E₁ | ∀ i, H i x < 0} ⊆ {x : E₁ | ∀ i, H i x ≤ 0} := fun x hx i ↦ (hx i).le
  exact ⟨hclosed, hconvex, interior_maximal hsub hopen⟩

end SublevelFeasibility

section SlaterDualExistence

variable {E₁ E₂ : Type*}
variable [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
variable [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]

/-- **Slater dual multiplier existence**: suppose `E₂` is finite-dimensional,
`X : Set E₁` is closed and convex, `H₀` is continuous and `ρ`-strongly concave (`0 < ρ`) on `X`,
`A : E₁ →L[ℝ] E₂`, `b₀ : E₂`, and there exists a Slater point `x₀ ∈ interior X` with `A x₀ = b₀`.
If `xHat : E₂ → E₁` selects the maximizer of `x ↦ H₀ x - ⟪A.adjoint lam, x⟫_ℝ` on `X` for each
`lam : E₂`, then there exists a Lagrange multiplier `lamStar : E₂` such that
`A (xHat lamStar) = b₀`. -/
theorem exists_lagrangian_dual_of_slater [FiniteDimensional ℝ E₂]
    {X : Set E₁} (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    {H₀ : E₁ → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hcont : ContinuousOn H₀ X) (hconc : StrongConcaveOn X ρ H₀)
    (A : E₁ →L[ℝ] E₂) (b₀ : E₂)
    {x₀ : E₁} (hx₀_int : x₀ ∈ interior X) (hx₀_eq : A x₀ = b₀)
    {xHat : E₂ → E₁}
    (hxHat_mem : ∀ lam, xHat lam ∈ X)
    (hxHat_max : ∀ lam, IsMaxOn (fun x ↦ H₀ x - ⟪A.adjoint lam, x⟫_ℝ) X (xHat lam)) :
    ∃ lamStar : E₂, A (xHat lamStar) = b₀ := by
  let F : Set E₁ := X ∩ {x : E₁ | A x = b₀}
  have hx₀_X : x₀ ∈ X := interior_subset hx₀_int
  have hF_ne : F.Nonempty := ⟨x₀, hx₀_X, hx₀_eq⟩
  have hF_closed : IsClosed F := hX_closed.inter (isClosed_eq A.continuous continuous_const)
  have hF_conv : Convex ℝ F := by
    refine hX_conv.inter ?_
    intro x hx y hy a b _ _ hab
    change A (a • x + b • y) = b₀
    rw [map_add, map_smul, map_smul, hx, hy, ← add_smul, hab, one_smul]
  have hconc_F : StrongConcaveOn F ρ H₀ := by
    refine ⟨hF_conv, fun x hx y hy a b ha hb hab ↦ hconc.2 hx.1 hy.1 ha hb hab⟩
  have hcont_F : ContinuousOn H₀ F := hcont.mono Set.inter_subset_left
  obtain ⟨xStar, ⟨hxStar_F, hxStar_max⟩, -⟩ :=
    Optimization.existsUnique_isMaxOn_of_strongConcaveOn hF_ne hF_closed hcont_F hconc_F hρ
  have hxStar_X : xStar ∈ X := hxStar_F.1
  have hxStar_eq : A xStar = b₀ := hxStar_F.2
  let R : Submodule ℝ E₂ := LinearMap.range A.toLinearMap
  let H := WithLp 2 (ℝ × R)
  have hH_fd : FiniteDimensional ℝ H :=
    (WithLp.linearEquiv 2 ℝ (ℝ × R)).symm.finiteDimensional
  let W : Set H :=
    {p : H | ∃ x ∈ X, H₀ xStar - H₀ x < (WithLp.ofLp p).1 ∧
      ((WithLp.ofLp p).2 : E₂) = A (x - x₀)}
  have hW_ne : W.Nonempty := by
    refine ⟨WithLp.toLp 2 ((1 : ℝ), (0 : R)), xStar, hxStar_X, ?_, ?_⟩
    · simp only [sub_self, zero_lt_one]
    · simp only [ZeroMemClass.coe_zero, map_sub, hxStar_eq, hx₀_eq, sub_self]
  have hW_zero : (0 : H) ∉ W := by
    rintro ⟨x, hxX, hlt, heq⟩
    have hAx : A x = b₀ := by
      simp only [WithLp.ofLp_zero, Prod.snd_zero, ZeroMemClass.coe_zero, map_sub] at heq
      have : A x - A x₀ = 0 := heq.symm
      rw [sub_eq_zero.mp this, hx₀_eq]
    have hle : H₀ x ≤ H₀ xStar := hxStar_max ⟨hxX, hAx⟩
    simp only [WithLp.ofLp_zero, Prod.fst_zero] at hlt
    linarith
  have hW_conv : Convex ℝ W := by
    have hH₀_conc : ConcaveOn ℝ X H₀ := strongConcaveOn_zero.mp (hconc.mono hρ.le)
    rintro p₁ ⟨x₁, hx₁, ht₁, hA₁⟩ p₂ ⟨x₂, hx₂, ht₂, hA₂⟩ a b ha hb hab
    refine ⟨a • x₁ + b • x₂, hX_conv hx₁ hx₂ ha hb hab, ?_, ?_⟩
    · have hconc_ab : a * H₀ x₁ + b * H₀ x₂ ≤ H₀ (a • x₁ + b • x₂) := by
        simpa only [smul_eq_mul] using hH₀_conc.2 hx₁ hx₂ ha hb hab
      have hlin : a * (H₀ xStar - H₀ x₁) + b * (H₀ xStar - H₀ x₂) <
          a * (WithLp.ofLp p₁).1 + b * (WithLp.ofLp p₂).1 := by
        rcases eq_or_lt_of_le ha with rfl | ha'
        · rw [zero_add] at hab
          subst hab
          simpa using ht₂
        · rcases eq_or_lt_of_le hb with rfl | hb'
          · rw [add_zero] at hab
            subst hab
            simpa using ht₁
          · exact add_lt_add (mul_lt_mul_of_pos_left ht₁ ha') (mul_lt_mul_of_pos_left ht₂ hb')
      have hfst : (WithLp.ofLp (a • p₁ + b • p₂)).1 =
          a * (WithLp.ofLp p₁).1 + b * (WithLp.ofLp p₂).1 := by
        change a * (WithLp.ofLp p₁).1 + b * (WithLp.ofLp p₂).1 = _
        rfl
      rw [hfst]
      have hcomb : H₀ xStar - (a * H₀ x₁ + b * H₀ x₂) =
          a * (H₀ xStar - H₀ x₁) + b * (H₀ xStar - H₀ x₂) := by
        calc H₀ xStar - (a * H₀ x₁ + b * H₀ x₂)
            = (a + b) * H₀ xStar - (a * H₀ x₁ + b * H₀ x₂) := by rw [hab, one_mul]
          _ = a * (H₀ xStar - H₀ x₁) + b * (H₀ xStar - H₀ x₂) := by ring
      linarith
    · have hsnd : ((WithLp.ofLp (a • p₁ + b • p₂)).2 : E₂) =
          a • ((WithLp.ofLp p₁).2 : E₂) + b • ((WithLp.ofLp p₂).2 : E₂) := by
        change ((a • (WithLp.ofLp p₁).2 + b • (WithLp.ofLp p₂).2 : R) : E₂) = _
        simp only [Submodule.coe_add, Submodule.coe_smul_of_tower]
      rw [hsnd, hA₁, hA₂, map_sub, map_sub, map_sub, map_add, map_smul, map_smul, smul_sub,
        smul_sub]
      calc a • A x₁ - a • A x₀ + (b • A x₂ - b • A x₀)
          = a • A x₁ + b • A x₂ - (a + b) • A x₀ := by rw [add_smul]; abel
        _ = a • A x₁ + b • A x₂ - A x₀ := by rw [hab, one_smul]
  obtain ⟨w, hw_ne, hw_nonneg⟩ := Convex.exists_ne_zero_forall_inner_nonneg hW_conv hW_ne hW_zero
  let μ : ℝ := (WithLp.ofLp w).1
  let v : R := (WithLp.ofLp w).2
  have hineq : ∀ x ∈ X, ∀ t : ℝ, H₀ xStar - H₀ x < t →
      0 ≤ μ * t + ⟪(v : E₂), A (x - x₀)⟫_ℝ := by
    intro x hx t ht
    let p : H := WithLp.toLp 2 (t, ⟨A (x - x₀), x - x₀, rfl⟩)
    have hpW : p ∈ W := ⟨x, hx, ht, rfl⟩
    have hinner := hw_nonneg p hpW
    rw [WithLp.prod_inner_apply] at hinner
    have hinner' : 0 ≤ ⟪μ, t⟫_ℝ + ⟪(v : E₂), A (x - x₀)⟫_ℝ := hinner
    rwa [RCLike.inner_apply, conj_trivial, mul_comm] at hinner'
  have hμ_nonneg : 0 ≤ μ := by
    by_contra hlt
    push Not at hlt
    have h := hineq xStar hxStar_X 1 (by simp)
    rw [map_sub, hxStar_eq, hx₀_eq, sub_self, inner_zero_right, add_zero, mul_one] at h
    linarith
  have hlag : ∀ x ∈ X, 0 ≤ μ * (H₀ xStar - H₀ x) + ⟪(v : E₂), A (x - x₀)⟫_ℝ := by
    intro x hx
    by_contra hlt
    push Not at hlt
    let s : ℝ := -(μ * (H₀ xStar - H₀ x) + ⟪(v : E₂), A (x - x₀)⟫_ℝ)
    have hs_pos : 0 < s := by linarith
    let ε : ℝ := s / (2 * (μ + 1))
    have hε_pos : 0 < ε := by positivity
    have h := hineq x hx (H₀ xStar - H₀ x + ε) (by linarith)
    have hmul : μ * ε < s := by
      have hμ1 : 0 < μ + 1 := by positivity
      have h1 : μ * ε ≤ (μ + 1) * ε := mul_le_mul_of_nonneg_right (by linarith) hε_pos.le
      have h2 : (μ + 1) * ε = s / 2 := by
        dsimp only [ε]
        have hne : μ + 1 ≠ 0 := hμ1.ne'
        field_simp
      linarith
    dsimp only [s] at hmul
    linarith
  have hμ_pos : 0 < μ := by
    rcases eq_or_lt_of_le hμ_nonneg with hμ0 | hμpos
    · exfalso
      have hv_ne : (v : E₂) ≠ 0 := by
        intro hv0
        apply hw_ne
        apply WithLp.ofLp_injective 2
        ext
        · exact hμ0.symm
        · exact hv0
      obtain ⟨u, hu⟩ := v.2
      change A u = (v : E₂) at hu
      have hu_ne : u ≠ 0 := fun hu0 ↦ hv_ne (by rw [← hu, hu0, map_zero])
      obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀_int)
      let t : ℝ := r / (2 * ‖u‖)
      have ht_pos : 0 < t := div_pos hr_pos (mul_pos two_pos (norm_pos_iff.mpr hu_ne))
      let x : E₁ := x₀ - t • u
      have hx_mem : x ∈ X := by
        refine hr_ball ?_
        rw [Metric.mem_ball, dist_eq_norm, show x - x₀ = -(t • u) by dsimp only [x]; abel,
          norm_neg, norm_smul, Real.norm_of_nonneg ht_pos.le]
        have hu_norm_ne : ‖u‖ ≠ 0 := (norm_pos_iff.mpr hu_ne).ne'
        have htu : t * ‖u‖ = r / 2 := by
          dsimp only [t]
          field_simp
        linarith
      have h := hlag x hx_mem
      rw [← hμ0, zero_mul, zero_add, show x - x₀ = -(t • u) by dsimp only [x]; abel,
        map_neg, map_smul, hu, inner_neg_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq] at h
      have hv_sq_pos : 0 < ‖(v : E₂)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
      nlinarith
    · exact hμpos
  let lamStar : E₂ := (1 / μ) • (v : E₂)
  have hxStar_max_lam : IsMaxOn (fun x ↦ H₀ x - ⟪A.adjoint lamStar, x⟫_ℝ) X xStar := by
    intro x hx
    have h := hlag x hx
    have hdiv : 0 ≤ (H₀ xStar - H₀ x) + ⟪lamStar, A (x - x₀)⟫_ℝ := by
      have hscale := mul_nonneg (inv_nonneg.mpr hμ_pos.le) h
      rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hμ_pos.ne', one_mul] at hscale
      have hlam_eq : lamStar = μ⁻¹ • (v : E₂) := by simp [lamStar]
      rw [hlam_eq, real_inner_smul_left]
      exact hscale
    have hadj : ⟪lamStar, A (x - x₀)⟫_ℝ =
        ⟪A.adjoint lamStar, x⟫_ℝ - ⟪A.adjoint lamStar, xStar⟫_ℝ := by
      rw [map_sub, hx₀_eq, ← hxStar_eq, ← map_sub, ← ContinuousLinearMap.adjoint_inner_left,
        inner_sub_right]
    rw [hadj] at hdiv
    change H₀ x - ⟪A.adjoint lamStar, x⟫_ℝ ≤ H₀ xStar - ⟪A.adjoint lamStar, xStar⟫_ℝ
    linarith
  have hsc_lam := strongConcaveOn_sub_inner_adjoint hconc A lamStar
  have hgrow := Optimization.half_mul_norm_sub_sq_le_sub_of_isMaxOn_strongConcaveOn hsc_lam
    hxStar_max_lam hxStar_X (hxHat_mem lamStar)
  have hle : H₀ xStar - ⟪A.adjoint lamStar, xStar⟫_ℝ ≤
      H₀ (xHat lamStar) - ⟪A.adjoint lamStar, xHat lamStar⟫_ℝ :=
    hxHat_max lamStar hxStar_X
  have hsq : ‖xHat lamStar - xStar‖ ^ 2 ≤ 0 := by nlinarith
  have hxHat_eq : xHat lamStar = xStar :=
    sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (xHat lamStar - xStar)]))
  exact ⟨lamStar, by rw [hxHat_eq, hxStar_eq]⟩

end SlaterDualExistence

end Papers.arxiv_2501_10806
