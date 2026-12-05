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

public import Papers.arxiv_2501_10806.LagrangianDuality
public import Papers.arxiv_2501_10806.Projected

import PaperLib.Optimization.FirstOrder.StrongSmooth
import PaperLib.Optimization.Minimax.DanskinEnvelope
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Two-Time-Scale Lagrangian Optimization

Formalization of Subsection 5.3 and Appendix D.3–D.4 of Chandak:

1. **Sublevel constraints & primal maximizers** (`sublevelConstraintSet`,
   `lagrangianUnconstrainedMaximizer`, `lagrangianConstrainedMaximizer`): solution maps `x*(λ)`
   and `xHat(λ)` with uniqueness, variational inequality, projected fixed-point equation,
   `(‖A‖ / ρ)`-Lipschitz stability, and continuity.
2. **Lemma 5.6 (`lemma_lagrangian`)**: strong monotonicity of `λ ↦ -A (x*(λ))` and cocoercivity
   of `λ ↦ -A (xHat(λ))` under Assumption `\ref{assu:Lagrangian}` and `Function.Surjective A`.
3. **Corollary 5.7 (`lagrangian_convergence`, `corollary_lagrangian_optimal_66`,
   `corollary_lagrangian`)**: using division-free dual scale `t = 2 * ρ / (‖A‖ ^ 2 + 1) > 0`
   and primal scale `s = ρ / (max L ρ) ^ 2 > 0`, establishes `O(1 / (k + 1)^(1/2))` fast tracking,
   `O(1 / (k + 1)^(1/4 - ε))` constraint residual decay, `‖x_k - xHat(λ_k)‖ → 0` a.s.,
   `A x_k → b₀` a.s., and almost-sure convergence of `(x_k, λ_k)` to an optimal primal-dual pair.
4. **Nontrivial witness (`exists_nontrivial_lagrangian_convergent`)**: verification on `E₁ = E₂ = ℝ`
   with box constraint `x ^ 2 - 1 ≤ 0`, `x = 0`, infeasible start `x 0 = 3 ∉ [-1, 1]`, and
   Rademacher noise.

## Source correspondence

* `\label{subsec:lagrangian}`, `\label{coro:Lagrangian}`
  (`article_arXiv.tex`, lines 381–423 and 1175–1211).

## Formalization Notes

* In Appendix D.4 (line 1209), the source rescales the slow step by `2 * ρ / ‖A‖ ^ 2`, which
  divides by zero when `A = 0`; we use `lagrangianSlowScale ρ A = 2 * ρ / (‖A‖ ^ 2 + 1) > 0`, and
  `max L ρ > 0` in place of `L` in `lagrangianFastScale ρ L = ρ / (max L ρ) ^ 2`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2501_10806

/-! ### 1. Sublevel Constraint Sets and Primal Maximizer Selections -/

section SublevelConstraints

variable {E₁ : Type*}

/-- Finite intersection `{x : E₁ | ∀ i : Fin m, H i x ≤ 0}` of nonpositive sublevel sets. -/
@[expose] def sublevelConstraintSet {m : ℕ} (H : Fin m → E₁ → ℝ) : Set E₁ :=
  {x : E₁ | ∀ i, H i x ≤ 0}

/-- Definitional equality for `sublevelConstraintSet`. -/
theorem sublevelConstraintSet_def {m : ℕ} (H : Fin m → E₁ → ℝ) :
    sublevelConstraintSet H = {x : E₁ | ∀ i, H i x ≤ 0} := rfl

/-- Membership characterization for `sublevelConstraintSet`. -/
@[simp, grind =]
theorem mem_sublevelConstraintSet_iff {m : ℕ} {H : Fin m → E₁ → ℝ} {x : E₁} :
    x ∈ sublevelConstraintSet H ↔ ∀ i, H i x ≤ 0 := Iff.rfl

/-- Strict Slater feasibility implies nonemptiness of `sublevelConstraintSet H`. -/
theorem nonempty_sublevelConstraintSet_of_slater {m : ℕ} {H : Fin m → E₁ → ℝ}
    (hslater : ∃ x₀ : E₁, ∀ i, H i x₀ < 0) : (sublevelConstraintSet H).Nonempty :=
  let ⟨x₀, hx₀⟩ := hslater; ⟨x₀, fun i ↦ (hx₀ i).le⟩

/-- Closedness of `sublevelConstraintSet H` when each `H i` is continuous. -/
theorem isClosed_sublevelConstraintSet [TopologicalSpace E₁] {m : ℕ} {H : Fin m → E₁ → ℝ}
    (hcont : ∀ i, Continuous (H i)) : IsClosed (sublevelConstraintSet H) := by
  rw [sublevelConstraintSet_def, Set.ofPred_forall]
  exact isClosed_iInter fun i ↦ isClosed_le (hcont i) continuous_const

variable [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]

/-- Restriction of global `StrongConcaveOn Set.univ ρ H₀` to a convex subset `X`. -/
theorem strongConcaveOn_of_univ {X : Set E₁} {H₀ : E₁ → ℝ} {ρ : ℝ}
    (hX_conv : Convex ℝ X) (hconc : StrongConcaveOn Set.univ ρ H₀) : StrongConcaveOn X ρ H₀ :=
  ⟨hX_conv, fun x _ y _ _ _ ha hb hab ↦ hconc.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab⟩

/-- Convexity of `sublevelConstraintSet H` when each `H i` is convex on `Set.univ`. -/
theorem convex_sublevelConstraintSet {m : ℕ} {H : Fin m → E₁ → ℝ}
    (hconv : ∀ i, ConvexOn ℝ Set.univ (H i)) : Convex ℝ (sublevelConstraintSet H) := by
  have heq : sublevelConstraintSet H = ⋂ i, {x : E₁ | x ∈ Set.univ ∧ H i x ≤ 0} := by ext x; simp
  rw [heq]; exact convex_iInter fun i ↦ (hconv i).convex_le 0

/-- Strict sublevel points lie inside `interior (sublevelConstraintSet H)`. -/
theorem subset_interior_sublevelConstraintSet {m : ℕ} {H : Fin m → E₁ → ℝ}
    (hcont : ∀ i, Continuous (H i)) (hconv : ∀ i, ConvexOn ℝ Set.univ (H i)) :
    {x : E₁ | ∀ i, H i x < 0} ⊆ interior (sublevelConstraintSet H) :=
  (isClosed_convex_sublevel_and_subset_interior hcont hconv).2.2

end SublevelConstraints

section UnconstrainedMaximizer

variable {E₁ E₂ : Type*}
variable [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
variable [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
variable {H₀ : E₁ → ℝ} {g₀ : E₁ → E₁} {ρ : ℝ} (hρ : 0 < ρ)
  (hconc : StrongConcaveOn Set.univ ρ H₀) (hd : ∀ x, HasFDerivAt H₀ (innerSL ℝ (g₀ x)) x)
  (A : E₁ →L[ℝ] E₂)

/-- Unique unconstrained Lagrangian primal maximizer `x*(λ)` solving `g₀ (x*(λ)) = A.adjoint λ`. -/
@[expose] def lagrangianUnconstrainedMaximizer (lam : E₂) : E₁ :=
  (existsUnique_unconstrainedLagrangianMaximizer hρ hconc hd A lam).choose

/-- Definitional unfolding of `lagrangianUnconstrainedMaximizer`. -/
theorem lagrangianUnconstrainedMaximizer_def (lam : E₂) :
    lagrangianUnconstrainedMaximizer hρ hconc hd A lam =
      (existsUnique_unconstrainedLagrangianMaximizer hρ hconc hd A lam).choose := rfl

/-- Stationarity equation `g₀ (x*(λ)) = A.adjoint λ` for `lagrangianUnconstrainedMaximizer`. -/
theorem lagrangianUnconstrainedMaximizer_eq (lam : E₂) :
    g₀ (lagrangianUnconstrainedMaximizer hρ hconc hd A lam) = A.adjoint lam :=
  (existsUnique_unconstrainedLagrangianMaximizer hρ hconc hd A lam).choose_spec.1

/-- Uniqueness of the unconstrained Lagrangian primal maximizer `g₀ x = A.adjoint λ`. -/
theorem lagrangianUnconstrainedMaximizer_unique {lam : E₂} {x : E₁} (hx : g₀ x = A.adjoint lam) :
    x = lagrangianUnconstrainedMaximizer hρ hconc hd A lam :=
  (existsUnique_unconstrainedLagrangianMaximizer hρ hconc hd A lam).choose_spec.2 x hx

end UnconstrainedMaximizer

section ConstrainedMaximizer

variable {E₁ E₂ : Type*}
variable [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
variable [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
variable {X : Set E₁} (hX_ne : X.Nonempty) (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
  {H₀ : E₁ → ℝ} {g₀ : E₁ → E₁} {ρ : ℝ} (hρ : 0 < ρ) (hconc : StrongConcaveOn X ρ H₀)
  (hd : ∀ x, HasFDerivAt H₀ (innerSL ℝ (g₀ x)) x) (A : E₁ →L[ℝ] E₂)

/-- Unique constrained Lagrangian primal maximizer `xHat(λ) ∈ X` maximizing
`x ↦ H₀ x - ⟪A.adjoint λ, x⟫_ℝ` on `X`. -/
@[expose] def lagrangianConstrainedMaximizer (lam : E₂) : E₁ :=
  (existsUnique_constrainedLagrangianMaximizer hX_ne hX_closed hX_conv hρ hconc hd A lam).choose

local notation "xHat" => lagrangianConstrainedMaximizer hX_ne hX_closed hX_conv hρ hconc hd A

/-- Definitional unfolding of `lagrangianConstrainedMaximizer`. -/
theorem lagrangianConstrainedMaximizer_def (lam : E₂) :
    lagrangianConstrainedMaximizer hX_ne hX_closed hX_conv hρ hconc hd A lam =
      (existsUnique_constrainedLagrangianMaximizer hX_ne hX_closed hX_conv hρ hconc hd A
        lam).choose := rfl

/-- Feasibility `xHat(λ) ∈ X` for `lagrangianConstrainedMaximizer`. -/
theorem lagrangianConstrainedMaximizer_mem (lam : E₂) :
    lagrangianConstrainedMaximizer hX_ne hX_closed hX_conv hρ hconc hd A lam ∈ X :=
  (existsUnique_constrainedLagrangianMaximizer hX_ne hX_closed hX_conv hρ hconc hd A
    lam).choose_spec.1.1

/-- Variational inequality `∀ x ∈ X, ⟪x - xHat(λ), g₀ (xHat(λ)) - A.adjoint λ⟫_ℝ ≤ 0`. -/
theorem lagrangianConstrainedMaximizer_vi (lam : E₂) :
    ∀ x ∈ X, ⟪x - lagrangianConstrainedMaximizer hX_ne hX_closed hX_conv hρ hconc hd A lam,
      g₀ (lagrangianConstrainedMaximizer hX_ne hX_closed hX_conv hρ hconc hd A lam) -
        A.adjoint lam⟫_ℝ ≤ 0 :=
  (existsUnique_constrainedLagrangianMaximizer hX_ne hX_closed hX_conv hρ hconc hd A
    lam).choose_spec.1.2.1

/-- Projected fixed-point equation `P_X (xHat(λ) + c • (g₀ (xHat(λ)) - A.adjoint λ)) = xHat(λ)`. -/
theorem lagrangianConstrainedMaximizer_proj_eq (lam : E₂) {c : ℝ} (hc : 0 < c) :
    GameTheory.hilbertProjection X hX_ne hX_closed.isComplete hX_conv
        (lagrangianConstrainedMaximizer hX_ne hX_closed hX_conv hρ hconc hd A lam +
          c • (g₀ (lagrangianConstrainedMaximizer hX_ne hX_closed hX_conv hρ hconc hd A lam) -
            A.adjoint lam)) =
      lagrangianConstrainedMaximizer hX_ne hX_closed hX_conv hρ hconc hd A lam :=
  (existsUnique_constrainedLagrangianMaximizer hX_ne hX_closed hX_conv hρ hconc hd A
    lam).choose_spec.1.2.2 c hc

/-- Optimality of `lagrangianConstrainedMaximizer` for `x ↦ H₀ x - ⟪A.adjoint λ, x⟫_ℝ` on `X`. -/
theorem lagrangianConstrainedMaximizer_isMaxOn (lam : E₂) :
    IsMaxOn (fun x ↦ H₀ x - ⟪A.adjoint lam, x⟫_ℝ) X
      (lagrangianConstrainedMaximizer hX_ne hX_closed hX_conv hρ hconc hd A lam) := by
  have hconcave : ConcaveOn ℝ X (fun x ↦ H₀ x - ⟪A.adjoint lam, x⟫_ℝ) :=
    ⟨hX_conv, fun x hx y hy a b ha hb hab ↦ by
      have h := (strongConcaveOn_zero.mp (hconc.mono hρ.le)).2 hx hy ha hb hab
      simp only [inner_add_right, real_inner_smul_right, smul_eq_mul] at h ⊢; linarith⟩
  have hderiv : HasFDerivAt (fun x ↦ H₀ x - ⟪A.adjoint lam, x⟫_ℝ)
      (innerSL ℝ (g₀ (xHat lam) - A.adjoint lam)) (xHat lam) :=
    ((hd _).sub (innerSL ℝ (A.adjoint lam)).hasFDerivAt).congr_fderiv
      (by ext v; simp only [sub_apply, innerSL_apply_apply, inner_sub_left])
  rw [Optimization.isMaxOn_iff_variational_of_concaveOn hconcave
    (lagrangianConstrainedMaximizer_mem hX_ne hX_closed hX_conv hρ hconc hd A lam) hderiv]
  exact fun x hx ↦ by
    rw [real_inner_comm]
    exact lagrangianConstrainedMaximizer_vi hX_ne hX_closed hX_conv hρ hconc hd A lam x hx

/-- Uniqueness of the constrained Lagrangian primal maximizer. -/
theorem lagrangianConstrainedMaximizer_unique {lam : E₂} {x : E₁} (hxX : x ∈ X)
    (hx_vi : ∀ z ∈ X, ⟪z - x, g₀ x - A.adjoint lam⟫_ℝ ≤ 0) :
    x = lagrangianConstrainedMaximizer hX_ne hX_closed hX_conv hρ hconc hd A lam := by
  refine (existsUnique_constrainedLagrangianMaximizer hX_ne hX_closed hX_conv hρ hconc hd A
    lam).choose_spec.2 x ⟨hxX, hx_vi, fun c hc ↦ ?_⟩
  have hfp := (GameTheory.isVariationalInequalitySol_iff_hilbertProjection_eq
    hX_ne hX_closed.isComplete hX_conv (G := fun _ ↦ -(g₀ x - A.adjoint lam)) hc).mp
      ⟨hxX, fun z hz ↦ by rw [inner_neg_left, neg_nonneg, real_inner_comm]; exact hx_vi z hz⟩
  simpa only [smul_neg, sub_neg_eq_add] using hfp

/-- `(‖A‖ / ρ)`-Lipschitz stability of `lagrangianConstrainedMaximizer`. -/
theorem norm_lagrangianConstrainedMaximizer_sub_le (lam₁ lam₂ : E₂) :
    ‖lagrangianConstrainedMaximizer hX_ne hX_closed hX_conv hρ hconc hd A lam₁ -
        lagrangianConstrainedMaximizer hX_ne hX_closed hX_conv hρ hconc hd A lam₂‖ ≤
      (‖A‖ / ρ) * ‖lam₁ - lam₂‖ := by
  have hu₁ := lagrangianConstrainedMaximizer_mem hX_ne hX_closed hX_conv hρ hconc hd A lam₁
  have hu₂ := lagrangianConstrainedMaximizer_mem hX_ne hX_closed hX_conv hρ hconc hd A lam₂
  have h1 : ⟪xHat lam₁ - xHat lam₂, g₀ (xHat lam₂)⟫_ℝ -
      ⟪xHat lam₁ - xHat lam₂, A.adjoint lam₂⟫_ℝ ≤ 0 := by
    simpa only [inner_sub_right] using
      lagrangianConstrainedMaximizer_vi hX_ne hX_closed hX_conv hρ hconc hd A lam₂ _ hu₁
  have h2 : -(⟪xHat lam₁ - xHat lam₂, g₀ (xHat lam₁)⟫_ℝ -
      ⟪xHat lam₁ - xHat lam₂, A.adjoint lam₁⟫_ℝ) ≤ 0 := by
    have h := lagrangianConstrainedMaximizer_vi hX_ne hX_closed hX_conv hρ hconc hd A lam₁ _ hu₂
    rw [show xHat lam₂ - xHat lam₁ = -(xHat lam₁ - xHat lam₂) by abel,
      inner_neg_left, inner_sub_right] at h; exact h
  have ham : ρ * ‖xHat lam₁ - xHat lam₂‖ ^ 2 ≤
      -(⟪xHat lam₁ - xHat lam₂, g₀ (xHat lam₁)⟫_ℝ -
        ⟪xHat lam₁ - xHat lam₂, g₀ (xHat lam₂)⟫_ℝ) := by
    rw [← inner_sub_right, real_inner_comm]
    exact Optimization.mul_norm_sub_sq_le_neg_inner_sub_of_strongConcaveOn hconc
      hu₂ hu₁ (hd _) (hd _)
  have hadj : -⟪xHat lam₁ - xHat lam₂, A.adjoint lam₁⟫_ℝ +
      ⟪xHat lam₁ - xHat lam₂, A.adjoint lam₂⟫_ℝ =
      ⟪-(A (xHat lam₁)) - -(A (xHat lam₂)), lam₁ - lam₂⟫_ℝ := by
    have hsub : -⟪xHat lam₁ - xHat lam₂, A.adjoint lam₁⟫_ℝ +
        ⟪xHat lam₁ - xHat lam₂, A.adjoint lam₂⟫_ℝ =
        -⟪xHat lam₁ - xHat lam₂, A.adjoint (lam₁ - lam₂)⟫_ℝ := by
      rw [map_sub, inner_sub_right]; ring
    rw [hsub, ContinuousLinearMap.adjoint_inner_right, map_sub,
      show -(A (xHat lam₁)) - -(A (xHat lam₂)) = -(A (xHat lam₁) - A (xHat lam₂)) by abel,
      inner_neg_left]
  have hcs : ⟪-(A (xHat lam₁)) - -(A (xHat lam₂)), lam₁ - lam₂⟫_ℝ ≤
      ‖A‖ * ‖xHat lam₁ - xHat lam₂‖ * ‖lam₁ - lam₂‖ := by
    calc ⟪-(A (xHat lam₁)) - -(A (xHat lam₂)), lam₁ - lam₂⟫_ℝ
          ≤ ‖-(A (xHat lam₁)) - -(A (xHat lam₂))‖ * ‖lam₁ - lam₂‖ := real_inner_le_norm _ _
      _ ≤ (‖A‖ * ‖xHat lam₁ - xHat lam₂‖) * ‖lam₁ - lam₂‖ := by
          rw [show -(A (xHat lam₁)) - -(A (xHat lam₂)) = -(A (xHat lam₁) - A (xHat lam₂)) by abel,
            norm_neg, ← map_sub]
          exact mul_le_mul_of_nonneg_right (A.le_opNorm _) (norm_nonneg _)
      _ = ‖A‖ * ‖xHat lam₁ - xHat lam₂‖ * ‖lam₁ - lam₂‖ := by ring
  by_cases hu : xHat lam₁ = xHat lam₂
  · rw [hu, sub_self, norm_zero]; positivity
  · have hlin : ρ * ‖xHat lam₁ - xHat lam₂‖ ≤ ‖A‖ * ‖lam₁ - lam₂‖ :=
      le_of_mul_le_mul_right (by nlinarith) (norm_sub_pos_iff.mpr hu)
    calc ‖xHat lam₁ - xHat lam₂‖ ≤ (‖A‖ * ‖lam₁ - lam₂‖) / ρ := (le_div_iff₀ hρ).mpr (by linarith)
      _ = (‖A‖ / ρ) * ‖lam₁ - lam₂‖ := by ring

/-- Continuity of `lagrangianConstrainedMaximizer` with respect to `λ`. -/
theorem continuous_lagrangianConstrainedMaximizer :
    Continuous (lagrangianConstrainedMaximizer hX_ne hX_closed hX_conv hρ hconc hd A) :=
  (LipschitzWith.of_dist_le_mul (K := ⟨‖A‖ / ρ, div_nonneg (norm_nonneg A) hρ.le⟩)
    fun lam₁ lam₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      exact norm_lagrangianConstrainedMaximizer_sub_le hX_ne hX_closed hX_conv hρ hconc hd A
        lam₁ lam₂).continuous

end ConstrainedMaximizer

/-! ### 2. Lemma 5.6 and Reformulation Scales -/

section LagrangianLemma

variable {E₁ E₂ : Type*}
variable [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
variable [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]

/-- **Lemma 5.6**: under Assumption `\ref{assu:Lagrangian}` and full
row rank `Function.Surjective A`, `λ ↦ -A (x*(λ))` is strongly monotone and `λ ↦ -A (xHat(λ))`
is cocoercive. -/
theorem lemma_lagrangian
    {H₀ : E₁ → ℝ} {g₀ : E₁ → E₁} {ρ L : ℝ} (hρ : 0 < ρ)
    (hconc : StrongConcaveOn Set.univ ρ H₀) (hsmooth : TauCeti.HasLipschitzGrad L H₀ g₀)
    {m : ℕ} {H : Fin m → E₁ → ℝ} (hH_cont : ∀ i, Continuous (H i))
    (hH_conv : ∀ i, ConvexOn ℝ Set.univ (H i)) {A : E₁ →L[ℝ] E₂} {b₀ : E₂}
    (hslater : ∃ x₀ : E₁, (∀ i, H i x₀ < 0) ∧ A x₀ = b₀) (hA_surj : Function.Surjective A) :
    let hX_ne := nonempty_sublevelConstraintSet_of_slater (let ⟨x₀, hx₀, _⟩ := hslater; ⟨x₀, hx₀⟩)
    let hX_closed := isClosed_sublevelConstraintSet hH_cont
    let hX_conv := convex_sublevelConstraintSet hH_conv
    (∃ c₁ : ℝ, 0 < c₁ ∧ IsStronglyMonotoneOperator c₁
      (fun lam : E₂ ↦ -(A (lagrangianUnconstrainedMaximizer hρ hconc hsmooth.hasFDerivAt A
        lam)))) ∧
    (∃ c₂ : ℝ, 0 < c₂ ∧ IsCocoercive c₂
      (fun lam : E₂ ↦ -(A (lagrangianConstrainedMaximizer hX_ne hX_closed hX_conv hρ
        (strongConcaveOn_of_univ hX_conv hconc) hsmooth.hasFDerivAt A lam)))) := by
  intro hX_ne hX_closed hX_conv
  refine ⟨exists_isStronglyMonotoneOperator_neg_comp_unconstrained hρ
      (lt_of_lt_of_le hρ (le_max_right L ρ)) hconc (hsmooth.mono (le_max_left L ρ)) hA_surj
      (lagrangianUnconstrainedMaximizer_eq hρ hconc hsmooth.hasFDerivAt A), ?_⟩
  by_cases hA0 : A = 0
  · exact ⟨1, zero_lt_one, fun lam₁ lam₂ ↦ by simp [hA0]⟩
  · exact ⟨ρ / ‖A‖ ^ 2, div_pos hρ (sq_pos_of_pos (norm_pos_iff.mpr hA0)),
      isCocoercive_neg_comp_constrained hρ.le (strongConcaveOn_of_univ hX_conv hconc)
        hsmooth.hasFDerivAt hA0
        (lagrangianConstrainedMaximizer_mem hX_ne hX_closed hX_conv hρ
          (strongConcaveOn_of_univ hX_conv hconc) hsmooth.hasFDerivAt A)
        (lagrangianConstrainedMaximizer_vi hX_ne hX_closed hX_conv hρ
          (strongConcaveOn_of_univ hX_conv hconc) hsmooth.hasFDerivAt A)⟩

end LagrangianLemma

section LagrangianScales

/-- Primal step-size rescaling factor `s = ρ / (max L ρ) ^ 2 > 0`. -/
@[expose] def lagrangianFastScale (ρ L : ℝ) : ℝ := ρ / (max L ρ) ^ 2

/-- Definitional equality for `lagrangianFastScale`. -/
theorem lagrangianFastScale_def (ρ L : ℝ) : lagrangianFastScale ρ L = ρ / (max L ρ) ^ 2 := rfl

/-- Division-free dual step-size rescaling factor `t = 2 * ρ / (‖A‖ ^ 2 + 1) > 0`. -/
@[expose] def lagrangianSlowScale {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] (ρ : ℝ) (A : E₁ →L[ℝ] E₂) : ℝ :=
  2 * ρ / (‖A‖ ^ 2 + 1)

/-- Definitional equality for `lagrangianSlowScale`. -/
theorem lagrangianSlowScale_def {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] (ρ : ℝ) (A : E₁ →L[ℝ] E₂) :
    lagrangianSlowScale ρ A = 2 * ρ / (‖A‖ ^ 2 + 1) := rfl

/-- Contraction factor `μ = √(1 - ρ ^ 2 / (max L ρ) ^ 2) ∈ [0, 1)` of the fast primal step. -/
@[expose] def lagrangianContractionFactor (ρ L : ℝ) : ℝ :=
  Real.sqrt (1 - ρ ^ 2 / (max L ρ) ^ 2)

/-- Definitional equality for `lagrangianContractionFactor`. -/
theorem lagrangianContractionFactor_def (ρ L : ℝ) :
    lagrangianContractionFactor ρ L = Real.sqrt (1 - ρ ^ 2 / (max L ρ) ^ 2) := rfl

/-- Joint Lipschitz constant `1 + (s + t) * ‖A‖ + s * L` of the coupled Lagrangian maps. -/
@[expose] def lagrangianJointLipschitz {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] (ρ L : ℝ) (A : E₁ →L[ℝ] E₂) : ℝ :=
  1 + (lagrangianFastScale ρ L + lagrangianSlowScale ρ A) * ‖A‖ + lagrangianFastScale ρ L * L

/-- Definitional equality for `lagrangianJointLipschitz`. -/
theorem lagrangianJointLipschitz_def {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] (ρ L : ℝ) (A : E₁ →L[ℝ] E₂) :
    lagrangianJointLipschitz ρ L A =
      1 + (lagrangianFastScale ρ L + lagrangianSlowScale ρ A) * ‖A‖ +
        lagrangianFastScale ρ L * L := rfl

private lemma lagrangianFastScale_pos {ρ : ℝ} (hρ : 0 < ρ) (L : ℝ) :
    0 < lagrangianFastScale ρ L := by
  have : 0 < max L ρ := lt_of_lt_of_le hρ (le_max_right L ρ)
  rw [lagrangianFastScale_def]; positivity

private lemma lagrangianSlowScale_pos {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {ρ : ℝ} (hρ : 0 < ρ) (A : E₁ →L[ℝ] E₂) :
    0 < lagrangianSlowScale ρ A := by rw [lagrangianSlowScale_def]; positivity

private lemma lagrangian_fast_contraction {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    {H₀ : E₁ → ℝ} {g₀ : E₁ → E₁} {ρ L : ℝ} (hρ : 0 < ρ)
    (hconc : StrongConcaveOn Set.univ ρ H₀) (hsmooth : TauCeti.HasLipschitzGrad L H₀ g₀)
    (A : E₁ →L[ℝ] E₂) :
    0 ≤ lagrangianContractionFactor ρ L ∧ lagrangianContractionFactor ρ L < 1 ∧
      ∀ x₁ x₂ : E₁, ∀ lam : E₂,
        ‖(x₁ + lagrangianFastScale ρ L • (g₀ x₁ - A.adjoint lam)) -
            (x₂ + lagrangianFastScale ρ L • (g₀ x₂ - A.adjoint lam))‖ ≤
          lagrangianContractionFactor ρ L * ‖x₁ - x₂‖ := by
  obtain ⟨hμ0, hμ1, hcontr⟩ := contraction_of_isStronglyMonotoneOperator_of_lipschitz hρ
    (lt_of_lt_of_le hρ (le_max_right L ρ)) (le_max_right L ρ)
    (fun x₁ x₂ ↦ TauCeti.mul_norm_sq_le_inner_grad_sub_of_strongConvexOn
      (Optimization.strongConcaveOn_iff_strongConvexOn_neg.mp hconc)
      hsmooth.neg.hasFDerivAt x₁ x₂)
    (fun x₁ x₂ ↦ (hsmooth.mono (le_max_left L ρ)).neg.lipschitz x₁ x₂)
  refine ⟨hμ0, hμ1, fun x₁ x₂ lam ↦ ?_⟩
  rw [show (x₁ + lagrangianFastScale ρ L • (g₀ x₁ - A.adjoint lam)) -
      (x₂ + lagrangianFastScale ρ L • (g₀ x₂ - A.adjoint lam)) =
      (x₁ - (ρ / (max L ρ) ^ 2) • ((-g₀) x₁)) - (x₂ - (ρ / (max L ρ) ^ 2) • ((-g₀) x₂)) by
        dsimp only [Pi.neg_apply]
        rw [lagrangianFastScale_def, smul_sub, smul_sub, smul_neg, smul_neg]; abel,
    lagrangianContractionFactor_def]
  exact hcontr x₁ x₂

private lemma lagrangian_joint_lipschitz_and_growth {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    {H₀ : E₁ → ℝ} {g₀ : E₁ → E₁} {ρ L : ℝ} (hρ : 0 < ρ)
    (hsmooth : TauCeti.HasLipschitzGrad L H₀ g₀) (A : E₁ →L[ℝ] E₂) (b₀ : E₂) :
    let f : E₁ → E₂ → E₁ := fun x lam ↦ x + lagrangianFastScale ρ L • (g₀ x - A.adjoint lam)
    let g : E₁ → E₂ → E₂ := fun x lam ↦ lam + lagrangianSlowScale ρ A • (A x - b₀)
    let L_fg := lagrangianJointLipschitz ρ L A
    let c₁ := lagrangianFastScale ρ L * ‖g₀ 0‖ + lagrangianSlowScale ρ A * ‖b₀‖ + L_fg
    (∀ x₁ x₂ lam₁ lam₂,
      ‖f x₁ lam₁ - f x₂ lam₂‖ + ‖g x₁ lam₁ - g x₂ lam₂‖ ≤ L_fg * (‖x₁ - x₂‖ + ‖lam₁ - lam₂‖)) ∧
    (∀ x lam, ‖f x lam‖ + ‖g x lam‖ ≤ c₁ * (1 + ‖x‖ + ‖lam‖)) := by
  intro f g L_fg c₁
  have hs := lagrangianFastScale_pos hρ L; have ht := lagrangianSlowScale_pos hρ A
  have hL_fg_pos : 0 < L_fg := by
    have := hsmooth.nonneg; dsimp only [L_fg]; rw [lagrangianJointLipschitz_def]; positivity
  have hlip : ∀ x₁ x₂ lam₁ lam₂,
      ‖f x₁ lam₁ - f x₂ lam₂‖ + ‖g x₁ lam₁ - g x₂ lam₂‖ ≤ L_fg * (‖x₁ - x₂‖ + ‖lam₁ - lam₂‖) := by
    intro x₁ x₂ lam₁ lam₂
    have hf_le : ‖f x₁ lam₁ - f x₂ lam₂‖ ≤ (1 + lagrangianFastScale ρ L * L) * ‖x₁ - x₂‖ +
        (lagrangianFastScale ρ L * ‖A‖) * ‖lam₁ - lam₂‖ := by
      rw [show f x₁ lam₁ - f x₂ lam₂ = ((x₁ - x₂) + lagrangianFastScale ρ L • (g₀ x₁ - g₀ x₂)) +
        -(lagrangianFastScale ρ L • A.adjoint (lam₁ - lam₂)) by
          dsimp only [f]; simp only [sub_eq_add_neg, smul_add, smul_neg, map_add, map_neg]; abel]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · have h1 := norm_add_le (x₁ - x₂) (lagrangianFastScale ρ L • (g₀ x₁ - g₀ x₂))
        have h2 := mul_le_mul_of_nonneg_left (hsmooth.lipschitz x₁ x₂) hs.le
        rw [norm_smul, Real.norm_of_nonneg hs.le] at h1; linarith
      · rw [norm_neg, norm_smul, Real.norm_of_nonneg hs.le]
        have h1 := mul_le_mul_of_nonneg_left (A.adjoint.le_opNorm (lam₁ - lam₂)) hs.le
        rw [ContinuousLinearMap.adjoint.norm_map A] at h1; linarith
    have hg_le : ‖g x₁ lam₁ - g x₂ lam₂‖ ≤
        (lagrangianSlowScale ρ A * ‖A‖) * ‖x₁ - x₂‖ + ‖lam₁ - lam₂‖ := by
      rw [show g x₁ lam₁ - g x₂ lam₂ = (lam₁ - lam₂) + lagrangianSlowScale ρ A • A (x₁ - x₂) by
        dsimp only [g]; simp only [sub_eq_add_neg, smul_add, smul_neg, map_add, map_neg]; abel]
      have h1 := norm_add_le (lam₁ - lam₂) (lagrangianSlowScale ρ A • A (x₁ - x₂))
      have h2 := mul_le_mul_of_nonneg_left (A.le_opNorm (x₁ - x₂)) ht.le
      rw [norm_smul, Real.norm_of_nonneg ht.le] at h1; linarith
    have hnn : 0 ≤ (lagrangianFastScale ρ L * ‖A‖) * ‖x₁ - x₂‖ +
        (lagrangianSlowScale ρ A * ‖A‖ + lagrangianFastScale ρ L * L) * ‖lam₁ - lam₂‖ := by
      have := hsmooth.nonneg; positivity
    have hsum := add_le_add hf_le hg_le
    dsimp only [L_fg]; rw [lagrangianJointLipschitz_def]; linarith
  refine ⟨hlip, fun x lam ↦ ?_⟩
  have h0 := hlip x 0 lam 0; rw [sub_zero, sub_zero] at h0
  have hf_tri : ‖f x lam‖ ≤ ‖f x lam - f 0 0‖ + ‖f 0 0‖ := by
    simpa only [sub_add_cancel] using norm_add_le (f x lam - f 0 0) (f 0 0)
  have hg_tri : ‖g x lam‖ ≤ ‖g x lam - g 0 0‖ + ‖g 0 0‖ := by
    simpa only [sub_add_cancel] using norm_add_le (g x lam - g 0 0) (g 0 0)
  have hf0 : ‖f 0 0‖ = lagrangianFastScale ρ L * ‖g₀ 0‖ := by
    dsimp only [f]; rw [map_zero, sub_zero, zero_add, norm_smul, Real.norm_of_nonneg hs.le]
  have hg0 : ‖g 0 0‖ = lagrangianSlowScale ρ A * ‖b₀‖ := by
    dsimp only [g]
    rw [map_zero, zero_sub, smul_neg, zero_add, norm_neg, norm_smul, Real.norm_of_nonneg ht.le]
  have h1 := le_mul_of_one_le_right
    (show 0 ≤ lagrangianFastScale ρ L * ‖g₀ 0‖ + lagrangianSlowScale ρ A * ‖b₀‖ by positivity)
    (show 1 ≤ 1 + ‖x‖ + ‖lam‖ by linarith [norm_nonneg x, norm_nonneg lam])
  have h2 := mul_le_mul_of_nonneg_left
    (show ‖x‖ + ‖lam‖ ≤ 1 + ‖x‖ + ‖lam‖ by linarith) hL_fg_pos.le
  dsimp only [c₁]; linarith

private lemma lagrangian_dual_nonexpansive {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    {X : Set E₁} (hX_ne : X.Nonempty) (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    {H₀ : E₁ → ℝ} {g₀ : E₁ → E₁} {ρ : ℝ} (hρ : 0 < ρ) (hconc : StrongConcaveOn X ρ H₀)
    (hd : ∀ x, HasFDerivAt H₀ (innerSL ℝ (g₀ x)) x) (A : E₁ →L[ℝ] E₂) (b₀ : E₂)
    (lam₁ lam₂ : E₂) :
    let xHat := lagrangianConstrainedMaximizer hX_ne hX_closed hX_conv hρ hconc hd A
    let g : E₁ → E₂ → E₂ := fun x lam ↦ lam + lagrangianSlowScale ρ A • (A x - b₀)
    ‖g (xHat lam₁) lam₁ - g (xHat lam₂) lam₂‖ ≤ ‖lam₁ - lam₂‖ := by
  intro xHat g
  let c_co : ℝ := ρ / (‖A‖ ^ 2 + 1)
  have hcoc : IsCocoercive c_co (fun lam : E₂ ↦ b₀ - A (xHat lam)) := by
    by_cases hA0 : A = 0
    · intro u₁ u₂; simp [hA0]
    · have hc_le : c_co ≤ ρ / ‖A‖ ^ 2 :=
        div_le_div_of_nonneg_left hρ.le (sq_pos_of_pos (norm_pos_iff.mpr hA0)) (by linarith)
      have hcoc0 := isCocoercive_sub_comp_constrained hρ.le hconc hd hA0
        (lagrangianConstrainedMaximizer_mem hX_ne hX_closed hX_conv hρ hconc hd A)
        (lagrangianConstrainedMaximizer_vi hX_ne hX_closed hX_conv hρ hconc hd A) b₀
      exact fun u₁ u₂ ↦ (mul_le_mul_of_nonneg_right hc_le (sq_nonneg _)).trans (hcoc0 u₁ u₂)
  have hrew : ∀ lam : E₂, g (xHat lam) lam = lam - (2 * c_co) • (b₀ - A (xHat lam)) := fun lam ↦ by
    dsimp only [g, c_co]
    rw [lagrangianSlowScale_def, show 2 * ρ / (‖A‖ ^ 2 + 1) = 2 * (ρ / (‖A‖ ^ 2 + 1)) by ring,
      show b₀ - A (xHat lam) = -(A (xHat lam) - b₀) by abel, smul_neg, sub_neg_eq_add]
  rw [hrew lam₁, hrew lam₂]
  exact nonexpansive_of_isCocoercive (by dsimp only [c_co]; positivity) hcoc lam₁ lam₂

end LagrangianScales

/-! ### 3. Convergence of Two-Time-Scale Lagrangian SA -/

section LagrangianCorollary

variable {Ω E₁ E₂ : Type*} {mΩ : MeasurableSpace Ω}
variable [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
variable [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]

private lemma lagrangian_ae_primal_dual
    {P : Measure Ω} {X : Set E₁} (hX_ne : X.Nonempty) (hX_closed : IsClosed X)
    (hX_conv : Convex ℝ X) {H₀ : E₁ → ℝ} {g₀ : E₁ → E₁} {ρ L : ℝ} (hρ : 0 < ρ)
    (hconc : StrongConcaveOn Set.univ ρ H₀) (hsmooth : TauCeti.HasLipschitzGrad L H₀ g₀)
    (A : E₁ →L[ℝ] E₂) (b₀ : E₂) {x : ℕ → Ω → E₁} {lam : ℕ → Ω → E₂} :
    let xHat := lagrangianConstrainedMaximizer hX_ne hX_closed hX_conv hρ
      (strongConcaveOn_of_univ hX_conv hconc) hsmooth.hasFDerivAt A
    (∀ᵐ ω ∂P, Tendsto (fun k ↦ ‖x k ω - xHat (lam k ω)‖) atTop (𝓝 0)) →
    (∀ᵐ ω ∂P, ∃ lamStar : E₂,
      lamStar + lagrangianSlowScale ρ A • (A (xHat lamStar) - b₀) = lamStar ∧
      Tendsto (fun k ↦ lam k ω) atTop (𝓝 lamStar)) →
    (∀ᵐ ω ∂P, Tendsto (fun k ↦ A (x k ω)) atTop (𝓝 b₀)) ∧
    (∀ᵐ ω ∂P, ∃ lamStar : E₂,
      A (xHat lamStar) = b₀ ∧ IsMaxOn H₀ (X ∩ {z : E₁ | A z = b₀}) (xHat lamStar) ∧
      Tendsto (fun k ↦ x k ω) atTop (𝓝 (xHat lamStar)) ∧
      Tendsto (fun k ↦ lam k ω) atTop (𝓝 lamStar)) := by
  intro xHat hfast_ae hlam_ae
  have ht_pos := lagrangianSlowScale_pos hρ A
  have hae : ∀ᵐ ω ∂P, ∃ lamStar : E₂,
      A (xHat lamStar) = b₀ ∧ IsMaxOn H₀ (X ∩ {z : E₁ | A z = b₀}) (xHat lamStar) ∧
      Tendsto (fun k ↦ x k ω) atTop (𝓝 (xHat lamStar)) ∧
      Tendsto (fun k ↦ lam k ω) atTop (𝓝 lamStar) := by
    filter_upwards [hfast_ae, hlam_ae] with ω hfast ⟨lamStar, hfp, hlam⟩
    have hAxStar : A (xHat lamStar) = b₀ :=
      sub_eq_zero.mp ((smul_eq_zero.mp (add_eq_left.mp hfp)).resolve_left ht_pos.ne')
    have hopt : IsMaxOn H₀ (X ∩ {z : E₁ | A z = b₀}) (xHat lamStar) := fun z ⟨hzX, hzA⟩ ↦ by
      have hmax := lagrangianConstrainedMaximizer_isMaxOn hX_ne hX_closed hX_conv hρ
        (strongConcaveOn_of_univ hX_conv hconc) hsmooth.hasFDerivAt A lamStar hzX
      have hadj : ⟪A.adjoint lamStar, z⟫_ℝ = ⟪A.adjoint lamStar, xHat lamStar⟫_ℝ := by
        rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
          hzA, hAxStar]
      change H₀ z - ⟪A.adjoint lamStar, z⟫_ℝ ≤
        H₀ (xHat lamStar) - ⟪A.adjoint lamStar, xHat lamStar⟫_ℝ at hmax
      change H₀ z ≤ H₀ (xHat lamStar); linarith
    have hx_lim : Tendsto (fun k ↦ x k ω) atTop (𝓝 (xHat lamStar)) := by
      convert (tendsto_zero_iff_norm_tendsto_zero.mpr hfast).add
        (((continuous_lagrangianConstrainedMaximizer hX_ne hX_closed hX_conv hρ
          (strongConcaveOn_of_univ hX_conv hconc) hsmooth.hasFDerivAt A).tendsto
            lamStar).comp hlam) using 1
      · ext k; exact (sub_add_cancel _ _).symm
      · rw [zero_add]
    exact ⟨lamStar, hAxStar, hopt, hx_lim, hlam⟩
  refine ⟨?_, hae⟩
  filter_upwards [hae] with ω ⟨lamStar, hAxStar, _, hx_lim, _⟩
  exact hAxStar ▸ (A.continuous.tendsto (xHat lamStar)).comp hx_lim

private lemma lagrangian_constraint_residual_bound
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Set E₁} (hX_ne : X.Nonempty) (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    {H₀ : E₁ → ℝ} {g₀ : E₁ → E₁} {ρ L a b C₁' C₂_raw : ℝ} (hρ : 0 < ρ)
    (hconc : StrongConcaveOn Set.univ ρ H₀) (hsmooth : TauCeti.HasLipschitzGrad L H₀ g₀)
    (A : E₁ →L[ℝ] E₂) (b₀ : E₂) (hC₁' : 0 < C₁') (h1ba : 1 - b ≤ a)
    {x : ℕ → Ω → E₁} {lam : ℕ → Ω → E₂} (hx_L2 : ∀ k, MemLp (x k) 2 P)
    (hlam_L2 : ∀ k, MemLp (lam k) 2 P) :
    let xHat := lagrangianConstrainedMaximizer hX_ne hX_closed hX_conv hρ
      (strongConcaveOn_of_univ hX_conv hconc) hsmooth.hasFDerivAt A
    let t := lagrangianSlowScale ρ A
    (∀ k, ∫ ω, ‖x k ω - xHat (lam k ω)‖ ^ 2 ∂P ≤ C₁' / ((k : ℝ) + 1) ^ a) →
    (∀ k, ∫ ω, ‖(lam k ω + t • (A (xHat (lam k ω)) - b₀)) - lam k ω‖ ^ 2 ∂P ≤
      C₂_raw / ((k : ℝ) + 1) ^ (1 - b)) →
    ∀ k : ℕ, ∫ ω, ‖A (x k ω) - b₀‖ ^ 2 ∂P ≤
      (2 * ‖A‖ ^ 2 * C₁' + 2 * (C₂_raw / t ^ 2)) / ((k : ℝ) + 1) ^ (1 - b) := by
  intro xHat t hbd1_raw hbd2_raw k
  have ht_pos : 0 < t := lagrangianSlowScale_pos hρ A
  have hxHat_sub_lip :
      LipschitzWith ⟨‖A‖ / ρ, div_nonneg (norm_nonneg A) hρ.le⟩ (fun u ↦ xHat u - xHat 0) :=
    LipschitzWith.of_dist_le_mul (K := ⟨‖A‖ / ρ, div_nonneg (norm_nonneg A) hρ.le⟩)
      fun u₁ u₂ ↦ by
        rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_right]
        exact norm_lagrangianConstrainedMaximizer_sub_le hX_ne hX_closed hX_conv hρ
          (strongConcaveOn_of_univ hX_conv hconc) hsmooth.hasFDerivAt A u₁ u₂
  have hxHat_lam_L2 : MemLp (fun ω ↦ xHat (lam k ω)) 2 P := by
    convert (hxHat_sub_lip.comp_memLp (sub_self _) (hlam_L2 k)).add (memLp_const (xHat 0)) using 1
    ext ω; simp
  have hfast_int : Integrable (fun ω ↦ ‖x k ω - xHat (lam k ω)‖ ^ 2) P :=
    ((hx_L2 k).sub hxHat_lam_L2).integrable_norm_pow (by norm_num)
  have hcomp : MemLp (fun ω ↦ t • (A (xHat (lam k ω)) - b₀)) 2 P :=
    (((A.lipschitzWith.comp_memLp (map_zero A) hxHat_lam_L2).sub (memLp_const b₀)).const_smul t)
  have hsaddle_int : Integrable (fun ω ↦ ‖A (xHat (lam k ω)) - b₀‖ ^ 2) P := by
    have h0 : Integrable (fun ω ↦ t ^ 2 * ‖A (xHat (lam k ω)) - b₀‖ ^ 2) P := by
      convert hcomp.integrable_norm_pow (by norm_num) using 2 with ω
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow]
    convert h0.const_mul (t ^ 2)⁻¹ using 2 with ω
    rw [inv_mul_cancel_left₀ (sq_pos_of_pos ht_pos).ne']
  have hpt : ∀ ω, ‖A (x k ω) - b₀‖ ^ 2 ≤
      (2 * ‖A‖ ^ 2) * ‖x k ω - xHat (lam k ω)‖ ^ 2 + 2 * ‖A (xHat (lam k ω)) - b₀‖ ^ 2 := fun ω ↦ by
    have htri : ‖A (x k ω) - b₀‖ ≤ ‖A‖ * ‖x k ω - xHat (lam k ω)‖ + ‖A (xHat (lam k ω)) - b₀‖ := by
      rw [show A (x k ω) - b₀ = A (x k ω - xHat (lam k ω)) + (A (xHat (lam k ω)) - b₀) by
        rw [map_sub]; abel]
      exact (norm_add_le _ _).trans (add_le_add (A.le_opNorm _) le_rfl)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖A‖ * ‖x k ω - xHat (lam k ω)‖ - ‖A (xHat (lam k ω)) - b₀‖)]
  have hint_le : ∫ ω, ‖A (x k ω) - b₀‖ ^ 2 ∂P ≤
      (2 * ‖A‖ ^ 2) * ∫ ω, ‖x k ω - xHat (lam k ω)‖ ^ 2 ∂P +
        2 * ∫ ω, ‖A (xHat (lam k ω)) - b₀‖ ^ 2 ∂P := by
    have h := integral_mono (((A.lipschitzWith.comp_memLp (map_zero A) (hx_L2 k)).sub
      (memLp_const b₀)).integrable_norm_pow (by norm_num))
      ((hfast_int.const_mul (2 * ‖A‖ ^ 2)).add (hsaddle_int.const_mul 2)) hpt
    dsimp only [Function.comp_apply, Pi.sub_apply, Pi.add_apply] at h
    rwa [integral_add (hfast_int.const_mul _) (hsaddle_int.const_mul _),
      integral_const_mul, integral_const_mul] at h
  have hbd1 : ∫ ω, ‖x k ω - xHat (lam k ω)‖ ^ 2 ∂P ≤ C₁' / ((k : ℝ) + 1) ^ (1 - b) :=
    (hbd1_raw k).trans (div_le_div_of_nonneg_left hC₁'.le (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) k]) h1ba))
  have hbd2 : ∫ ω, ‖A (xHat (lam k ω)) - b₀‖ ^ 2 ∂P ≤
      (C₂_raw / t ^ 2) / ((k : ℝ) + 1) ^ (1 - b) := by
    have hraw := hbd2_raw k
    have hres_eq : ∀ ω, ‖(lam k ω + t • (A (xHat (lam k ω)) - b₀)) - lam k ω‖ ^ 2 =
        t ^ 2 * ‖A (xHat (lam k ω)) - b₀‖ ^ 2 := fun ω ↦ by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow]
    simp_rw [hres_eq, integral_const_mul] at hraw
    calc ∫ ω, ‖A (xHat (lam k ω)) - b₀‖ ^ 2 ∂P
        = (t ^ 2)⁻¹ * (t ^ 2 * ∫ ω, ‖A (xHat (lam k ω)) - b₀‖ ^ 2 ∂P) := by
            field_simp [ht_pos.ne']
      _ ≤ (t ^ 2)⁻¹ * (C₂_raw / ((k : ℝ) + 1) ^ (1 - b)) :=
            mul_le_mul_of_nonneg_left hraw (by positivity)
      _ = (C₂_raw / t ^ 2) / ((k : ℝ) + 1) ^ (1 - b) := by ring
  have hbd1_mul := mul_le_mul_of_nonneg_left hbd1 (show 0 ≤ 2 * ‖A‖ ^ 2 by positivity)
  calc ∫ ω, ‖A (x k ω) - b₀‖ ^ 2 ∂P
      ≤ (2 * ‖A‖ ^ 2) * (C₁' / ((k : ℝ) + 1) ^ (1 - b)) +
          2 * ((C₂_raw / t ^ 2) / ((k : ℝ) + 1) ^ (1 - b)) := by linarith
    _ = (2 * ‖A‖ ^ 2 * C₁' + 2 * (C₂_raw / t ^ 2)) / ((k : ℝ) + 1) ^ (1 - b) := by ring

/-- General convergence theorem for two-time-scale Lagrangian stochastic approximation
`\eqref{iter-Lagrangian}` on an arbitrary nonempty closed convex set `X` with Slater point
`x₀ ∈ interior X` satisfying `A x₀ = b₀`. Here `E₁` generalizes the source paper's `ℝ^{d₁}` to an
arbitrary real Hilbert space, while `[FiniteDimensional ℝ E₂]` generalizes the multiplier space
`ℝ^{d₂}` (finite-dimensional `E₂` is required for Slater dual attainment). -/
theorem lagrangian_convergence [FiniteDimensional ℝ E₂]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : Set E₁} (hX_ne : X.Nonempty) (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    {H₀ : E₁ → ℝ} {g₀ : E₁ → E₁} {ρ L c₂ : ℝ} (hρ : 0 < ρ)
    (hconc : StrongConcaveOn Set.univ ρ H₀) (hsmooth : TauCeti.HasLipschitzGrad L H₀ g₀)
    (A : E₁ →L[ℝ] E₂) (b₀ : E₂) {x₀ : E₁} (hx₀_int : x₀ ∈ interior X) (hx₀_eq : A x₀ = b₀)
    {x : ℕ → Ω → E₁} {lam : ℕ → Ω → E₂} {M : ℕ → Ω → E₁} {α β a b K₁ : ℝ}
    (hstep : IsMainStepSize (α / lagrangianFastScale ρ L) (β / lagrangianSlowScale ρ A) a b K₁)
    (hβα : 2 * (lagrangianJointLipschitz ρ L A) ^ 2 * (β / lagrangianSlowScale ρ A) ≤
      (1 - lagrangianContractionFactor ρ L) * (α / lagrangianFastScale ρ L))
    (hK₁_ge :
      max ((2 * a / ((1 - lagrangianContractionFactor ρ L) * (α / lagrangianFastScale ρ L))) ^
          (1 / (1 - a)))
        ((2 * b / (β / lagrangianSlowScale ρ A)) ^ (1 / (1 - b))) ≤ K₁)
    (hx_meas0 : StronglyMeasurable[ℱ 0] (x 0)) (hx_L2_0 : MemLp (x 0) 2 P)
    (hlam_meas0 : StronglyMeasurable[ℱ 0] (lam 0)) (hlam_L2_0 : MemLp (lam 0) 2 P)
    (hx_rec : ∀ k ω, x (k + 1) ω = GameTheory.hilbertProjection X hX_ne hX_closed.isComplete
      hX_conv (x k ω + polyStepSize α K₁ a k • (g₀ (x k ω) - A.adjoint (lam k ω) + M k ω)))
    (hlam_rec : ∀ k ω, lam (k + 1) ω = lam k ω + polyStepSize β K₁ b k • (A (x k ω) - b₀))
    (hM_md : IsMartingaleDifference M ℱ P) (hM_L2 : ∀ k, MemLp (M k) 2 P)
    (hvar : ∀ k, P[fun ω ↦ ‖M k ω‖ ^ 2 | ℱ k] ≤ᵐ[P]
      fun ω ↦ c₂ * (1 + ‖x k ω‖ ^ 2 + ‖lam k ω‖ ^ 2)) :
    let xHat := lagrangianConstrainedMaximizer hX_ne hX_closed hX_conv hρ
      (strongConcaveOn_of_univ hX_conv hconc) hsmooth.hasFDerivAt A
    (∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ k : ℕ,
      ∫ ω, ‖x k ω - xHat (lam k ω)‖ ^ 2 ∂P ≤ C₁ / ((k : ℝ) + 1) ^ a ∧
      ∫ ω, ‖A (x k ω) - b₀‖ ^ 2 ∂P ≤ C₂ / ((k : ℝ) + 1) ^ (1 - b)) ∧
    (∀ᵐ ω ∂P, Tendsto (fun k ↦ ‖x k ω - xHat (lam k ω)‖) atTop (𝓝 0)) ∧
    (∀ᵐ ω ∂P, Tendsto (fun k ↦ A (x k ω)) atTop (𝓝 b₀)) ∧
    (∀ᵐ ω ∂P, ∃ lamStar : E₂,
      A (xHat lamStar) = b₀ ∧ IsMaxOn H₀ (X ∩ {z : E₁ | A z = b₀}) (xHat lamStar) ∧
      Tendsto (fun k ↦ x k ω) atTop (𝓝 (xHat lamStar)) ∧
      Tendsto (fun k ↦ lam k ω) atTop (𝓝 lamStar)) := by
  intro xHat
  let s := lagrangianFastScale ρ L; let t := lagrangianSlowScale ρ A
  have hs_pos : 0 < s := lagrangianFastScale_pos hρ L
  have ht_pos : 0 < t := lagrangianSlowScale_pos hρ A
  obtain ⟨hμ0, hμ1, hμ_contr⟩ := lagrangian_fast_contraction hρ hconc hsmooth A
  let f : E₁ → E₂ → E₁ := fun z u ↦ z + s • (g₀ z - A.adjoint u)
  let g : E₁ → E₂ → E₂ := fun z u ↦ u + t • (A z - b₀)
  obtain ⟨hL_fg, hc₁_fg⟩ := lagrangian_joint_lipschitz_and_growth hρ hsmooth A b₀
  have hxHat_eq_fp : ∀ u : E₂,
      xHat u = projFixedPointMap X hX_ne hX_closed hX_conv f hμ0 hμ1 hμ_contr u := fun u ↦
    projFixedPointMap_unique X hX_ne hX_closed hX_conv f hμ0 hμ1 hμ_contr
      (lagrangianConstrainedMaximizer_proj_eq hX_ne hX_closed hX_conv hρ
        (strongConcaveOn_of_univ hX_conv hconc) hsmooth.hasFDerivAt A u hs_pos)
  have hh_nonexp : ∀ u₁ u₂ : E₂,
      ‖g (projFixedPointMap X hX_ne hX_closed hX_conv f hμ0 hμ1 hμ_contr u₁) u₁ -
        g (projFixedPointMap X hX_ne hX_closed hX_conv f hμ0 hμ1 hμ_contr u₂) u₂‖ ≤
        ‖u₁ - u₂‖ := fun u₁ u₂ ↦ by
    rw [← hxHat_eq_fp u₁, ← hxHat_eq_fp u₂]
    exact lagrangian_dual_nonexpansive hX_ne hX_closed hX_conv hρ
      (strongConcaveOn_of_univ hX_conv hconc) hsmooth.hasFDerivAt A b₀ u₁ u₂
  obtain ⟨lam₀, hlam₀_eq⟩ := exists_lagrangian_dual_of_slater hX_closed hX_conv hρ
    hsmooth.continuous.continuousOn (strongConcaveOn_of_univ hX_conv hconc) A b₀ hx₀_int hx₀_eq
    (lagrangianConstrainedMaximizer_mem hX_ne hX_closed hX_conv hρ
      (strongConcaveOn_of_univ hX_conv hconc) hsmooth.hasFDerivAt A)
    (lagrangianConstrainedMaximizer_isMaxOn hX_ne hX_closed hX_conv hρ
      (strongConcaveOn_of_univ hX_conv hconc) hsmooth.hasFDerivAt A)
  have hY_ne : ∃ lamStar : E₂,
      g (projFixedPointMap X hX_ne hX_closed hX_conv f hμ0 hμ1 hμ_contr lamStar) lamStar =
        lamStar :=
    ⟨lam₀, by
      rw [← hxHat_eq_fp lam₀]; dsimp only [g]; rw [hlam₀_eq, sub_self, smul_zero, add_zero]⟩
  let M_f : ℕ → Ω → E₁ := fun k ω ↦ s • M k ω; let M_g : ℕ → Ω → E₂ := 0
  have hx_rec' : ∀ k ω, x (k + 1) ω = GameTheory.hilbertProjection X hX_ne hX_closed.isComplete
      hX_conv (x k ω + polyStepSize (α / s) K₁ a k •
        (f (x k ω) (lam k ω) - x k ω + M_f k ω)) := fun k ω ↦ by
    rw [hx_rec k ω]; congr 1; dsimp only [f, M_f]
    rw [polyStepSize_apply, polyStepSize_apply, add_sub_cancel_left, ← smul_add, smul_smul]
    congr 1; field_simp [hs_pos.ne']
  have hlam_rec' : ∀ k ω, lam (k + 1) ω = lam k ω +
      polyStepSize (β / t) K₁ b k • (g (x k ω) (lam k ω) - lam k ω + M_g k ω) := fun k ω ↦ by
    rw [hlam_rec k ω]; congr 1
    simp [g, M_g, polyStepSize_apply, smul_smul]; congr 1; field_simp [ht_pos.ne']
  have hvar' : ∀ k, P[fun ω ↦ ‖M_f k ω‖ ^ 2 + ‖M_g k ω‖ ^ 2 | ℱ k] ≤ᵐ[P]
      fun ω ↦ (s ^ 2 * c₂) * (1 + ‖x k ω‖ ^ 2 + ‖lam k ω‖ ^ 2) := fun k ↦ by
    have hfun : (fun ω ↦ ‖M_f k ω‖ ^ 2 + ‖M_g k ω‖ ^ 2) = fun ω ↦ s ^ 2 • ‖M k ω‖ ^ 2 := by
      ext ω; simp [M_f, M_g, norm_smul, Real.norm_of_nonneg hs_pos.le, mul_pow]
    rw [hfun]
    filter_upwards [condExp_smul (s ^ 2) (fun ω ↦ ‖M k ω‖ ^ 2) (ℱ k), hvar k] with ω hsmul hω
    change P[s ^ 2 • fun ω ↦ ‖M k ω‖ ^ 2 | ℱ k] ω ≤ _
    rw [hsmul, Pi.smul_apply, smul_eq_mul]; nlinarith [sq_nonneg s]
  obtain ⟨⟨C₁', C₂_raw, hC₁', hC₂_raw, hbd_raw⟩, hfast_ae, hlam_ae, _⟩ :=
    theorem_main_projected hX_ne hX_closed hX_conv hμ0 hμ1 hμ_contr
      hL_fg hc₁_fg hh_nonexp hY_ne hstep hβα hx_meas0 hx_L2_0
      hlam_meas0 hlam_L2_0 hx_rec' hlam_rec' (hM_md.const_smul s) (isMartingaleDifference_zero ℱ P)
      (fun k ↦ (hM_L2 k).const_smul s) (fun _ ↦ MemLp.zero) hvar' hK₁_ge
  obtain ⟨_, _, hx_L2, hlam_L2⟩ := twoTimeScale_stronglyAdapted_and_memLp
    (GameTheory.hilbertProjection_mem X hX_ne hX_closed.isComplete hX_conv)
    (fun z _ hw ↦
      GameTheory.inner_hilbertProjection_le_zero hX_ne hX_closed.isComplete hX_conv z hw)
    hL_fg hc₁_fg hx_meas0 hx_L2_0 hlam_meas0 hlam_L2_0 hx_rec' hlam_rec'
    (hM_md.const_smul s) (isMartingaleDifference_zero ℱ P)
    (fun k ↦ (hM_L2 k).const_smul s) (fun _ ↦ MemLp.zero)
  dsimp only [f, s] at hxHat_eq_fp
  have hbd1' : ∀ k, ∫ ω, ‖x k ω - xHat (lam k ω)‖ ^ 2 ∂P ≤ C₁' / ((k : ℝ) + 1) ^ a := fun k ↦ by
    simpa only [hxHat_eq_fp] using (hbd_raw k).1
  have hbd2' : ∀ k, ∫ ω, ‖(lam k ω + t • (A (xHat (lam k ω)) - b₀)) - lam k ω‖ ^ 2 ∂P ≤
      C₂_raw / ((k : ℝ) + 1) ^ (1 - b) := fun k ↦ by
    dsimp only [t]; simpa only [← hxHat_eq_fp] using (hbd_raw k).2
  have hC₂_pos : 0 < 2 * ‖A‖ ^ 2 * C₁' + 2 * (C₂_raw / t ^ 2) := by
    have : 0 < C₂_raw / t ^ 2 := div_pos hC₂_raw (sq_pos_of_pos ht_pos); positivity
  have hfast_ae' : ∀ᵐ ω ∂P, Tendsto (fun k ↦ ‖x k ω - xHat (lam k ω)‖) atTop (𝓝 0) := by
    filter_upwards [hfast_ae] with ω hω; simpa only [hxHat_eq_fp] using hω
  have hlam_ae' : ∀ᵐ ω ∂P, ∃ lamStar : E₂,
      lamStar + lagrangianSlowScale ρ A • (A (xHat lamStar) - b₀) = lamStar ∧
      Tendsto (fun k ↦ lam k ω) atTop (𝓝 lamStar) := by
    filter_upwards [hlam_ae] with ω ⟨lamStar, hfp, hlam⟩
    exact ⟨lamStar, by simpa only [← hxHat_eq_fp] using hfp, hlam⟩
  obtain ⟨hfeas_ae, hopt_ae⟩ :=
    lagrangian_ae_primal_dual hX_ne hX_closed hX_conv hρ hconc hsmooth A b₀ hfast_ae' hlam_ae'
  refine ⟨⟨C₁', _, hC₁', hC₂_pos, fun k ↦ ⟨hbd1' k, lagrangian_constraint_residual_bound
    hX_ne hX_closed hX_conv hρ hconc hsmooth A b₀ hC₁'
    (by linarith [hstep.half_lt_a, hstep.a_lt_b])
    hx_L2 hlam_L2 hbd1' hbd2' k⟩⟩, hfast_ae', hfeas_ae, hopt_ae⟩

/-- Optimal-rate specialization of `lagrangian_convergence` on `X = sublevelConstraintSet H` with
exponents `a = 1 / 2 + (66 / 100) * ε` and `b = 3 / 4 + ε` (`0 < ε < 1 / 4`). Here `E₁`
generalizes the source paper's `ℝ^{d₁}` to an arbitrary real Hilbert space, while
`[FiniteDimensional ℝ E₂]` generalizes the multiplier space `ℝ^{d₂}` (required for Slater dual
attainment). -/
theorem corollary_lagrangian_optimal_66 [FiniteDimensional ℝ E₂]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {H₀ : E₁ → ℝ} {g₀ : E₁ → E₁} {ρ L c₂ : ℝ} (hρ : 0 < ρ)
    (hconc : StrongConcaveOn Set.univ ρ H₀) (hsmooth : TauCeti.HasLipschitzGrad L H₀ g₀)
    {m : ℕ} {H : Fin m → E₁ → ℝ} (hH_cont : ∀ i, Continuous (H i))
    (hH_conv : ∀ i, ConvexOn ℝ Set.univ (H i)) {A : E₁ →L[ℝ] E₂} {b₀ : E₂}
    (hslater : ∃ x₀ : E₁, (∀ i, H i x₀ < 0) ∧ A x₀ = b₀)
    {x : ℕ → Ω → E₁} {lam : ℕ → Ω → E₂} {M : ℕ → Ω → E₁}
    {ε α β K₁ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4)
    (hα0 : 0 < α) (hα1 : α / lagrangianFastScale ρ L ≤ 1 / 2)
    (hβ0 : 0 < β) (hβ1 : β / lagrangianSlowScale ρ A ≤ 1 / 2)
    (hβ2α3 : (β / lagrangianSlowScale ρ A) ^ 2 ≤ (α / lagrangianFastScale ρ L) ^ 3)
    (hK₁ : 1 ≤ K₁)
    (hβα : 2 * (lagrangianJointLipschitz ρ L A) ^ 2 * (β / lagrangianSlowScale ρ A) ≤
      (1 - lagrangianContractionFactor ρ L) * (α / lagrangianFastScale ρ L))
    (hK₁_ge :
      max ((2 * (1 / 2 + (66 / 100) * ε) /
            ((1 - lagrangianContractionFactor ρ L) * (α / lagrangianFastScale ρ L))) ^
          (1 / (1 - (1 / 2 + (66 / 100) * ε))))
        ((2 * (3 / 4 + ε) / (β / lagrangianSlowScale ρ A)) ^
          (1 / (1 - (3 / 4 + ε)))) ≤ K₁)
    (hx_meas0 : StronglyMeasurable[ℱ 0] (x 0)) (hx_L2_0 : MemLp (x 0) 2 P)
    (hlam_meas0 : StronglyMeasurable[ℱ 0] (lam 0)) (hlam_L2_0 : MemLp (lam 0) 2 P)
    (hx_rec : ∀ k ω, x (k + 1) ω = GameTheory.hilbertProjection (sublevelConstraintSet H)
      (nonempty_sublevelConstraintSet_of_slater (let ⟨x₀, hx₀, _⟩ := hslater; ⟨x₀, hx₀⟩))
      (isClosed_sublevelConstraintSet hH_cont).isComplete (convex_sublevelConstraintSet hH_conv)
      (x k ω + polyStepSize α K₁ (1 / 2 + (66 / 100) * ε) k •
        (g₀ (x k ω) - A.adjoint (lam k ω) + M k ω)))
    (hlam_rec : ∀ k ω, lam (k + 1) ω = lam k ω +
      polyStepSize β K₁ (3 / 4 + ε) k • (A (x k ω) - b₀))
    (hM_md : IsMartingaleDifference M ℱ P) (hM_L2 : ∀ k, MemLp (M k) 2 P)
    (hvar : ∀ k, P[fun ω ↦ ‖M k ω‖ ^ 2 | ℱ k] ≤ᵐ[P]
      fun ω ↦ c₂ * (1 + ‖x k ω‖ ^ 2 + ‖lam k ω‖ ^ 2)) :
    let hX_ne := nonempty_sublevelConstraintSet_of_slater (let ⟨x₀, hx₀, _⟩ := hslater; ⟨x₀, hx₀⟩)
    let hX_closed := isClosed_sublevelConstraintSet hH_cont
    let hX_conv := convex_sublevelConstraintSet hH_conv
    let xHat := lagrangianConstrainedMaximizer hX_ne hX_closed hX_conv hρ
      (strongConcaveOn_of_univ hX_conv hconc) hsmooth.hasFDerivAt A
    (∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ k : ℕ,
      ∫ ω, ‖x k ω - xHat (lam k ω)‖ ^ 2 ∂P ≤ C₁ / ((k : ℝ) + 1) ^ (1 / 2 : ℝ) ∧
      ∫ ω, ‖A (x k ω) - b₀‖ ^ 2 ∂P ≤ C₂ / ((k : ℝ) + 1) ^ (1 / 4 - ε)) ∧
    (∀ᵐ ω ∂P, Tendsto (fun k ↦ ‖x k ω - xHat (lam k ω)‖) atTop (𝓝 0)) ∧
    (∀ᵐ ω ∂P, Tendsto (fun k ↦ A (x k ω)) atTop (𝓝 b₀)) ∧
    (∀ᵐ ω ∂P, ∃ lamStar : E₂,
      A (xHat lamStar) = b₀ ∧
      IsMaxOn H₀ (sublevelConstraintSet H ∩ {z : E₁ | A z = b₀}) (xHat lamStar) ∧
      Tendsto (fun k ↦ x k ω) atTop (𝓝 (xHat lamStar)) ∧
      Tendsto (fun k ↦ lam k ω) atTop (𝓝 lamStar)) := by
  intro hX_ne hX_closed hX_conv xHat
  obtain ⟨x₀, hx₀_lt, hx₀_eq⟩ := hslater
  obtain ⟨⟨C₁, C₂, hC₁, hC₂, hbd⟩, hfast_ae, hfeas_ae, hopt_ae⟩ :=
    lagrangian_convergence hX_ne hX_closed hX_conv hρ hconc hsmooth A b₀
      (subset_interior_sublevelConstraintSet hH_cont hH_conv hx₀_lt) hx₀_eq
      (isMainStepSize_optimal_66 hε0 hε1 (div_pos hα0 (lagrangianFastScale_pos hρ L)) hα1
        (div_pos hβ0 (lagrangianSlowScale_pos hρ A)) hβ1 hβ2α3 hK₁)
      hβα hK₁_ge hx_meas0 hx_L2_0 hlam_meas0 hlam_L2_0 hx_rec hlam_rec hM_md hM_L2 hvar
  refine ⟨⟨C₁, C₂, hC₁, hC₂, fun k ↦ ⟨rate_half_le_of_le hC₁.le (by linarith)
    (fun j ↦ (hbd j).1) k, ?_⟩⟩, hfast_ae, hfeas_ae, hopt_ae⟩
  simpa only [show 1 - (3 / 4 + ε) = 1 / 4 - ε by ring] using (hbd k).2

end LagrangianCorollary

/-- **Corollary 5.7**: under Assumption `\ref{assu:Lagrangian}`, for any
`0 < ε < 1 / 4`, there exist step-size parameters `α > 0`, `β > 0`, and `K₁ ≥ 1` (independent of
`(Ω, ℱ, P, m, H, b₀, x 0, λ 0, M, c₂)`) achieving `𝔼[‖x_k - xHat(λ_k)‖^2] ≤ C₁ / (k + 1)^(1/2)`,
`𝔼[‖A x_k - b₀‖^2] ≤ C₂ / (k + 1)^(1/4 - ε)`, `‖x_k - xHat(λ_k)‖ → 0` a.s., `A x_k → b₀` a.s.,
and almost-sure convergence of `(x_k, λ_k)` to an optimal primal-dual solution. Here `E₁`
generalizes the source paper's `ℝ^{d₁}` to an arbitrary real Hilbert space, while
`[FiniteDimensional ℝ E₂]` generalizes the multiplier space `ℝ^{d₂}` (required for Slater dual
attainment). -/
theorem corollary_lagrangian
    (E₁ E₂ : Type*) [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂] [FiniteDimensional ℝ E₂]
    {H₀ : E₁ → ℝ} {g₀ : E₁ → E₁} {ρ L : ℝ} (hρ : 0 < ρ)
    (hconc : StrongConcaveOn Set.univ ρ H₀) (hsmooth : TauCeti.HasLipschitzGrad L H₀ g₀)
    (A : E₁ →L[ℝ] E₂) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    ∃ α β K₁ : ℝ, 0 < α ∧ 0 < β ∧ 1 ≤ K₁ ∧
      ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
        {P : Measure Ω} [IsProbabilityMeasure P]
        {m : ℕ} {H : Fin m → E₁ → ℝ} {b₀ : E₂} {c₂ : ℝ}
        {x : ℕ → Ω → E₁} {lam : ℕ → Ω → E₂} {M : ℕ → Ω → E₁},
        (hH_cont : ∀ i, Continuous (H i)) → (hH_conv : ∀ i, ConvexOn ℝ Set.univ (H i)) →
        (hslater : ∃ x₀ : E₁, (∀ i, H i x₀ < 0) ∧ A x₀ = b₀) →
        StronglyMeasurable[ℱ 0] (x 0) → MemLp (x 0) 2 P →
        StronglyMeasurable[ℱ 0] (lam 0) → MemLp (lam 0) 2 P →
        (∀ k ω, x (k + 1) ω = GameTheory.hilbertProjection (sublevelConstraintSet H)
          (nonempty_sublevelConstraintSet_of_slater (let ⟨x₀, hx₀, _⟩ := hslater; ⟨x₀, hx₀⟩))
          (isClosed_sublevelConstraintSet hH_cont).isComplete (convex_sublevelConstraintSet hH_conv)
          (x k ω + polyStepSize α K₁ (1 / 2 + (66 / 100) * ε) k •
            (g₀ (x k ω) - A.adjoint (lam k ω) + M k ω))) →
        (∀ k ω, lam (k + 1) ω = lam k ω + polyStepSize β K₁ (3 / 4 + ε) k • (A (x k ω) - b₀)) →
        IsMartingaleDifference M ℱ P → (∀ k, MemLp (M k) 2 P) →
        (∀ k, P[fun ω ↦ ‖M k ω‖ ^ 2 | ℱ k] ≤ᵐ[P]
          fun ω ↦ c₂ * (1 + ‖x k ω‖ ^ 2 + ‖lam k ω‖ ^ 2)) →
        let hX_ne := nonempty_sublevelConstraintSet_of_slater
          (let ⟨x₀, hx₀, _⟩ := hslater; ⟨x₀, hx₀⟩)
        let hX_closed := isClosed_sublevelConstraintSet hH_cont
        let hX_conv := convex_sublevelConstraintSet hH_conv
        let xHat := lagrangianConstrainedMaximizer hX_ne hX_closed hX_conv hρ
          (strongConcaveOn_of_univ hX_conv hconc) hsmooth.hasFDerivAt A
        (∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ k : ℕ,
          ∫ ω, ‖x k ω - xHat (lam k ω)‖ ^ 2 ∂P ≤ C₁ / ((k : ℝ) + 1) ^ (1 / 2 : ℝ) ∧
          ∫ ω, ‖A (x k ω) - b₀‖ ^ 2 ∂P ≤ C₂ / ((k : ℝ) + 1) ^ (1 / 4 - ε)) ∧
        (∀ᵐ ω ∂P, Tendsto (fun k ↦ ‖x k ω - xHat (lam k ω)‖) atTop (𝓝 0)) ∧
        (∀ᵐ ω ∂P, Tendsto (fun k ↦ A (x k ω)) atTop (𝓝 b₀)) ∧
        (∀ᵐ ω ∂P, ∃ lamStar : E₂,
          A (xHat lamStar) = b₀ ∧
          IsMaxOn H₀ (sublevelConstraintSet H ∩ {z : E₁ | A z = b₀}) (xHat lamStar) ∧
          Tendsto (fun k ↦ x k ω) atTop (𝓝 (xHat lamStar)) ∧
          Tendsto (fun k ↦ lam k ω) atTop (𝓝 lamStar)) := by
  let s := lagrangianFastScale ρ L; let t := lagrangianSlowScale ρ A
  let μ := lagrangianContractionFactor ρ L; let L_fg := lagrangianJointLipschitz ρ L A
  have hs_pos : 0 < s := lagrangianFastScale_pos hρ L
  have ht_pos : 0 < t := lagrangianSlowScale_pos hρ A
  have hL_fg_pos : 0 < L_fg := by
    have := hsmooth.nonneg; dsimp only [L_fg]; rw [lagrangianJointLipschitz_def]; positivity
  obtain ⟨_, hμ1, _⟩ := lagrangian_fast_contraction hρ hconc hsmooth A
  have h1μ_pos : 0 < 1 - μ := sub_pos.mpr hμ1
  let α' : ℝ := 1 / 2; let β' : ℝ := min (1 / 8) (((1 - μ) * α') / (2 * L_fg ^ 2))
  have hβ'_pos : 0 < β' := lt_min (by norm_num) (div_pos (by positivity) (by positivity))
  let a : ℝ := 1 / 2 + (66 / 100) * ε; let b : ℝ := 3 / 4 + ε
  let K₁ : ℝ := max 1
    (max ((2 * a / ((1 - μ) * α')) ^ (1 / (1 - a))) ((2 * b / β') ^ (1 / (1 - b))))
  refine ⟨s * α', t * β', K₁, mul_pos hs_pos (by norm_num), mul_pos ht_pos hβ'_pos,
    le_max_left _ _, ?_⟩
  intro Ω mΩ ℱ P _ m H b₀ c₂ x lam M hH_cont hH_conv hslater hx_m hx_2 hlam_m hlam_2
    hx_rec hlam_rec hM_md hM_2 hvar
  have hα_div : (s * α') / s = α' := mul_div_cancel_left₀ α' hs_pos.ne'
  have hβ_div : (t * β') / t = β' := mul_div_cancel_left₀ β' ht_pos.ne'
  refine corollary_lagrangian_optimal_66 hρ hconc hsmooth hH_cont hH_conv hslater hε0 hε1
    (mul_pos hs_pos (by norm_num)) (by rw [hα_div]) (mul_pos ht_pos hβ'_pos)
    (by rw [hβ_div]; linarith [min_le_left (1 / 8 : ℝ) (((1 - μ) * α') / (2 * L_fg ^ 2))])
    ?_ (le_max_left _ _) ?_ ?_ hx_m hx_2 hlam_m hlam_2 hx_rec hlam_rec hM_md hM_2 hvar
  · rw [hα_div, hβ_div]
    have hsq : β' ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := pow_le_pow_left₀ hβ'_pos.le (min_le_left _ _) 2
    dsimp only [α']; linarith [show (1 / 8 : ℝ) ^ 2 ≤ (1 / 2 : ℝ) ^ 3 by norm_num]
  · rw [hα_div, hβ_div]; exact (le_div_iff₀' (by positivity)).mp (min_le_right _ _)
  · rw [hα_div, hβ_div]; exact le_max_right _ _

/-! ### 4. Nontrivial Non-Vacuity Witness -/

section Witness

private def lagFairCoinFiltration : Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq | 0 => ⊥ | _ + 1 => ⊤
  mono' i j hij := by cases i with | zero => exact bot_le | succ _ => cases j <;> [omega; rfl]
  le' _ _ _ := trivial

private def lagFairCoinMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_lagFairCoinMeasure :
    IsProbabilityMeasure lagFairCoinMeasure where
  measure_univ := by simp [lagFairCoinMeasure, ENNReal.inv_two_add_inv_two]

private def lagRademacherNoise : ℕ → Bool → ℝ
  | 0, false => -1 | 0, true => 1 | _ + 1, _ => 0

private def lagWitnessSeq (X : Set ℝ) (hX_ne : X.Nonempty)
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X) (α β K₁ a b : ℝ) : ℕ → Bool → ℝ × ℝ
  | 0, _ => (3, 1)
  | k + 1, ω =>
    let xlam := lagWitnessSeq X hX_ne hX_closed hX_conv α β K₁ a b k ω
    (GameTheory.hilbertProjection X hX_ne hX_closed.isComplete hX_conv
        (xlam.1 + polyStepSize α K₁ a k * (-xlam.1 - xlam.2 + lagRademacherNoise k ω)),
     xlam.2 + polyStepSize β K₁ b k * xlam.1)

/-- Non-vacuity witness for `corollary_lagrangian` on `E₁ = E₂ = ℝ` with `H₀(x) = -(1/2) * x ^ 2`,
box constraint `x ^ 2 - 1 ≤ 0`, linear constraint `x = 0`, `x 0 = 3 ∉ [-1, 1]`, and Rademacher
noise. -/
theorem exists_nontrivial_lagrangian_convergent :
    ∃ (P : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (H : Fin 1 → ℝ → ℝ) (M : ℕ → Bool → ℝ) (x lam : ℕ → Bool → ℝ)
      (xHat : ℝ → ℝ) (C₁ C₂ : ℝ),
      IsProbabilityMeasure P ∧ IsMartingaleDifference M ℱ P ∧ M ≠ 0 ∧
      x 0 true ∉ sublevelConstraintSet H ∧ lam 0 true = 1 ∧ 0 < C₁ ∧ 0 < C₂ ∧
      (∀ k : ℕ,
        ∫ ω, ‖x k ω - xHat (lam k ω)‖ ^ 2 ∂P ≤ C₁ / ((k : ℝ) + 1) ^ (1 / 2 : ℝ) ∧
        ∫ ω, ‖x k ω‖ ^ 2 ∂P ≤ C₂ / ((k : ℝ) + 1) ^ (1 / 8 : ℝ)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun k ↦ ‖x k ω - xHat (lam k ω)‖) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun k ↦ x k ω) atTop (𝓝 0)) := by
  let : IsProbabilityMeasure lagFairCoinMeasure := isProbabilityMeasure_lagFairCoinMeasure
  let H₀ : ℝ → ℝ := fun z ↦ -(1 / 2 : ℝ) * ‖z‖ ^ 2
  have hconc : StrongConcaveOn Set.univ (1 : ℝ) H₀ := Optimization.strongConcaveOn_neg_half_norm_sq
  have hsmooth : TauCeti.HasLipschitzGrad (1 : ℝ) H₀ (fun z ↦ -z) := by
    have h := (TauCeti.hasLipschitzGrad_half_norm_sq (E := ℝ)).neg
    have heq : -(fun z : ℝ ↦ ‖z‖ ^ 2 / 2) = H₀ := by ext z; dsimp only [H₀, Pi.neg_apply]; ring
    rwa [heq] at h
  let A : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  obtain ⟨α, β, K₁, _, _, _, hcoro⟩ :=
    corollary_lagrangian ℝ ℝ (by norm_num : (0 : ℝ) < 1) hconc hsmooth A
      (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num : (1 / 8 : ℝ) < 1 / 4)
  let H : Fin 1 → ℝ → ℝ := fun _ z ↦ z ^ 2 - 1
  have hH_cont : ∀ i : Fin 1, Continuous (H i) := fun _ ↦ (continuous_pow 2).sub continuous_const
  have hH_conv : ∀ i : Fin 1, ConvexOn ℝ Set.univ (H i) := fun _ ↦
    ⟨convex_univ, fun u _ v _ p q hp hq hpq ↦ by
      have h := (Even.convexOn_pow (by decide : Even 2)).2
        (Set.mem_univ u) (Set.mem_univ v) hp hq hpq
      simp only [smul_eq_mul] at h ⊢; linarith⟩
  have hslater : ∃ x₀ : ℝ, (∀ i : Fin 1, H i x₀ < 0) ∧ A x₀ = 0 := ⟨0, fun _ ↦ by simp [H], rfl⟩
  let hX_ne := nonempty_sublevelConstraintSet_of_slater (let ⟨x₀, hx₀, _⟩ := hslater; ⟨x₀, hx₀⟩)
  let hX_closed := isClosed_sublevelConstraintSet hH_cont
  let hX_conv := convex_sublevelConstraintSet hH_conv
  let seq := lagWitnessSeq (sublevelConstraintSet H) hX_ne hX_closed hX_conv α β K₁
    (1 / 2 + (66 / 100) * (1 / 8)) (3 / 4 + (1 / 8 : ℝ))
  let x : ℕ → Bool → ℝ := fun k ω ↦ (seq k ω).1
  let lam : ℕ → Bool → ℝ := fun k ω ↦ (seq k ω).2
  have hM_md :
      IsMartingaleDifference lagRademacherNoise lagFairCoinFiltration lagFairCoinMeasure := by
    rw [isMartingaleDifference_iff]
    refine ⟨fun _ ↦ (@Measurable.of_discrete Bool ℝ ⊤ _ _ _).stronglyMeasurable,
      fun _ ↦ Integrable.of_finite, fun n ↦ ?_⟩
    cases n with
    | zero =>
      change lagFairCoinMeasure[lagRademacherNoise 0 | ⊥] =ᵐ[lagFairCoinMeasure] 0
      rw [condExp_bot]; exact ae_of_all _ fun _ ↦ by
        rw [lagFairCoinMeasure, integral_add_measure
            (Integrable.smul_measure Integrable.of_finite (by simp))
            (Integrable.smul_measure Integrable.of_finite (by simp)),
          integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
        simp only [lagRademacherNoise, Pi.zero_apply]; norm_num [ENNReal.toReal_inv, smul_eq_mul]
    | succ k => rw [show lagRademacherNoise (k + 1) = 0 by ext; rfl, condExp_zero]
  have hM_var : ∀ k : ℕ, lagFairCoinMeasure[fun ω ↦ ‖lagRademacherNoise k ω‖ ^ 2 |
      lagFairCoinFiltration k] ≤ᵐ[lagFairCoinMeasure]
      fun ω ↦ (1 : ℝ) * (1 + ‖x k ω‖ ^ 2 + ‖lam k ω‖ ^ 2) := fun k ↦ by
    have hpt : (fun ω ↦ ‖lagRademacherNoise k ω‖ ^ 2) ≤ fun _ ↦ (1 : ℝ) := fun ω ↦ by
      cases k with
      | zero => cases ω <;> norm_num [lagRademacherNoise]
      | succ _ => norm_num [lagRademacherNoise]
    filter_upwards [condExp_mono Integrable.of_finite Integrable.of_finite (ae_of_all _ hpt)]
      with ω hω
    rw [condExp_const (lagFairCoinFiltration.le k) (1 : ℝ)] at hω
    linarith [sq_nonneg ‖x k ω‖, sq_nonneg ‖lam k ω‖]
  have hadj : ∀ u : ℝ, A.adjoint u = u := fun u ↦
    ext_inner_right ℝ fun v ↦ by rw [ContinuousLinearMap.adjoint_inner_left]; rfl
  obtain ⟨⟨C₁, C₂, hC₁, hC₂, hbd⟩, hfast_ae, hfeas_ae, _⟩ :=
    hcoro (P := lagFairCoinMeasure) (ℱ := lagFairCoinFiltration) (b₀ := 0) (c₂ := 1)
      hH_cont hH_conv hslater
      (stronglyMeasurable_const : StronglyMeasurable[lagFairCoinFiltration 0] (x 0))
      (memLp_const 3)
      (stronglyMeasurable_const : StronglyMeasurable[lagFairCoinFiltration 0] (lam 0))
      (memLp_const 1)
      (fun k ω ↦ by simp only [x, lam, seq, lagWitnessSeq, hadj]; rfl)
      (fun k ω ↦ by
        simp only [x, lam, seq, lagWitnessSeq, A, ContinuousLinearMap.id_apply, sub_zero]; rfl)
      hM_md (fun _ ↦ MemLp.of_discrete) hM_var
  rw [show (1 / 4 : ℝ) - (1 / 8 : ℝ) = 1 / 8 by norm_num] at hbd
  refine ⟨lagFairCoinMeasure, lagFairCoinFiltration, H, lagRademacherNoise, x, lam,
    lagrangianConstrainedMaximizer hX_ne hX_closed hX_conv (by norm_num)
      (strongConcaveOn_of_univ hX_conv hconc) hsmooth.hasFDerivAt A,
    C₁, C₂, isProbabilityMeasure_lagFairCoinMeasure, hM_md,
    fun h0 ↦ by have h := congr_fun (congr_fun h0 0) true; simp [lagRademacherNoise] at h,
    fun hx0 ↦ by simp [x, seq, lagWitnessSeq, H] at hx0,
    rfl, hC₁, hC₂, ?_, hfast_ae, ?_⟩
  · simpa only [A, ContinuousLinearMap.id_apply, sub_zero] using hbd
  · simpa only [A, ContinuousLinearMap.id_apply] using hfeas_ae

end Witness

end Papers.arxiv_2501_10806
