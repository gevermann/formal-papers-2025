module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qichao Cao, Shangzhi Zeng, Jin Zhang, "A
   Single-Loop Gradient Algorithm for Pessimistic Bilevel Optimization via Smooth
   Approximation", arXiv:2509.26240, https://arxiv.org/abs/2509.26240. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_26240.SaddlePoint

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.AffineMap

/-!
# Minimax Reformulation, Differentiability, and Gradient Smoothness of `φ_{ρ,σ}`

Constrained minimax reformulation of the pessimistic value function `φ(x)`, Lipschitz stability
of the saddle point `u*_{ρ,σ}(x)` in `x`, Fréchet differentiability and explicit gradient formula
for the smooth approximation `φ_{ρ,σ}(x)` (Theorem 2.1), and Lipschitz smoothness of `∇ φ_{ρ,σ}`
(Lemma B.4) from `arXiv:2509.26240`.

## Main declarations

- `constrainedInnerMax`, `pboValue_eq_constrainedMinimax`: Equivalent constrained minimax
  reformulation `φ(x) = min_{z ∈ Y} max_{y ∈ Y : f(x, y) ≤ f(x, z)} F(x, y)` (Eq. (2) and
  Appendix A.1).
- `norm_uStar_sub_le`, `continuousOn_uStar`: Lipschitz continuity `‖u*(x') - u*(x)‖ ≤
  ((L_F + 2 ρ L_f) / min σ μ) ‖x' - x‖` on `X` (Lemma B.2).
- `gradSmoothPhi`, `smoothPhiLipConst`: Explicit gradient vector
  `∇_x F(x, y*_{ρ,σ}(x)) - ρ ∇_x f(x, y*_{ρ,σ}(x)) + ρ ∇_x f(x, z*_{ρ,σ}(x))` and gradient
  Lipschitz constant `L_{φ_{ρ,σ}}`.
- `hasFDerivWithinAt_smoothPhi`, `hasFDerivAt_smoothPhi_of_mem_nhds`,
  `hasGradientAt_smoothPhi_of_mem_nhds`, `differentiableWithinAt_smoothPhi`,
  `continuousOn_gradSmoothPhi`: Differentiability and continuous gradient formula for `φ_{ρ,σ}`
  (Theorem 2.1).
- `norm_gradSmoothPhi_sub_le`, `smoothPhi_sub_le_inner_add_sq`: `L_{φ_{ρ,σ}}`-Lipschitz
  continuity of `∇ φ_{ρ,σ}` on `X` (Lemma B.4) and the smooth descent inequality on convex `X`.

## Source correspondence

- `neurips_2025.tex` lines 205, 226–233.
- `appendix.tex` lines 163–230,
  687–736, 792–814, 910–913.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_26240

open Set Filter Topology Optimization GameTheory
open scoped InnerProductSpace

section MinimaxReformulation

variable {E₁ E₂ : Type*}

/-- Inner constrained maximization value
`max_{y ∈ Y} { F(x, y) | f(x, y) ≤ f(x, z) }` appearing in Eq. `\eqref{constrainedminimax}`. -/
noncomputable def constrainedInnerMax (F f : E₁ → E₂ → ℝ) (Y : Set E₂) (x : E₁) (z : E₂) : ℝ :=
  sSup ((F x) '' {y ∈ Y | f x y ≤ f x z})

theorem constrainedInnerMax_def (F f : E₁ → E₂ → ℝ) (Y : Set E₂) (x : E₁) (z : E₂) :
    constrainedInnerMax F f Y x z = sSup ((F x) '' {y ∈ Y | f x y ≤ f x z}) := rfl

end MinimaxReformulation

section SmoothConstDefs

/-- The gradient Lipschitz constant
`L_{φ_{ρ,σ}} = (L_F + 2 ρ L_f) (L_F + 2 ρ L_f + min σ μ) / min σ μ` from Lemma B.4. -/
noncomputable def smoothPhiLipConst (L_F L_f ρ σ μ : ℝ) : ℝ :=
  (L_F + 2 * ρ * L_f) * (L_F + 2 * ρ * L_f + min σ μ) / min σ μ

theorem smoothPhiLipConst_def (L_F L_f ρ σ μ : ℝ) :
    smoothPhiLipConst L_F L_f ρ σ μ =
      (L_F + 2 * ρ * L_f) * (L_F + 2 * ρ * L_f + min σ μ) / min σ μ := rfl

end SmoothConstDefs

section SmoothnessAndGradient

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
variable [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]

/-- Equivalent constrained minimax reformulation of `φ(x)` (Eq. `\eqref{constrainedminimax}` and
Appendix A.1 Lemma): for every `x ∈ X`,
`φ(x) = inf_{z ∈ Y} sup_{y ∈ Y : f(x, y) ≤ f(x, z)} F(x, y)`, and the outer minimum over `z ∈ Y`
is attained at `z = y*(x)`. -/
theorem pboValue_eq_constrainedMinimax {X : Set E₁} {Y : Set E₂} {F f : E₁ → E₂ → ℝ}
    {L_F L_f μ : ℝ} (hY_cl : IsClosed Y) (hF : IsUpperPboObjective X Y F L_F μ)
    (hf : IsLowerPboObjective X Y f L_f) {x : E₁} (hx : x ∈ X) :
    pboValue F f Y x = sInf ((constrainedInnerMax F f Y x) '' Y) ∧
      IsMinOn (constrainedInnerMax F f Y x) Y (upperOpt F f Y x) := by
  set y₀ := upperOpt F f Y x
  have hy₀_sol : y₀ ∈ lowerSolSet f Y x := upperOpt_mem_lowerSolSet hY_cl hF hf hx
  have hy₀_Y : y₀ ∈ Y := hy₀_sol.1
  have hφ_eq : pboValue F f Y x = F x y₀ := pboValue_eq_eval_upperOpt hY_cl hF hf hx
  have hF_cont : Continuous (F x) :=
    (continuous_uncurryLp hF.contDiff).comp
      ((WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.continuous.comp
        (continuous_const.prodMk continuous_id))
  have hbdd_F : BddAbove ((F x) '' Y) :=
    Optimization.bddAbove_image_of_strongConcaveOn hF_cont.continuousOn
      (hF.strongConcave x hx) hF.mu_pos
  have hle_z : ∀ z ∈ Y, pboValue F f Y x ≤ constrainedInnerMax F f Y x z := by
    intro z hz
    rw [hφ_eq, constrainedInnerMax_def]
    have hy₀_mem : y₀ ∈ {y ∈ Y | f x y ≤ f x z} := ⟨hy₀_Y, hy₀_sol.2 hz⟩
    have hbdd_sub : BddAbove ((F x) '' {y ∈ Y | f x y ≤ f x z}) :=
      hbdd_F.mono (image_mono fun _ hy ↦ hy.1)
    exact le_csSup hbdd_sub ⟨y₀, hy₀_mem, rfl⟩
  have heq_y₀ : constrainedInnerMax F f Y x y₀ = pboValue F f Y x := by
    rw [constrainedInnerMax_def, pboValue_def]
    congr 2
    ext y
    simp only [Set.mem_ofPred_eq, mem_lowerSolSet_iff, IsMinOn, IsMinFilter, eventually_principal]
    constructor
    · intro ⟨hy, hle⟩
      exact ⟨hy, fun z hz ↦ hle.trans (hy₀_sol.2 hz)⟩
    · intro ⟨hy, hmin⟩
      exact ⟨hy, hmin y₀ hy₀_Y⟩
  have hmin : IsMinOn (constrainedInnerMax F f Y x) Y y₀ := by
    intro z hz
    dsimp only
    rw [heq_y₀]
    exact hle_z z hz
  refine ⟨?_, hmin⟩
  apply le_antisymm
  · exact le_csInf ⟨constrainedInnerMax F f Y x y₀, y₀, hy₀_Y, rfl⟩
      (by rintro _ ⟨z, hz, rfl⟩; exact hle_z z hz)
  · have hbdd_inf : BddBelow ((constrainedInnerMax F f Y x) '' Y) :=
      ⟨pboValue F f Y x, by rintro _ ⟨z, hz, rfl⟩; exact hle_z z hz⟩
    calc sInf ((constrainedInnerMax F f Y x) '' Y)
        ≤ constrainedInnerMax F f Y x y₀ := csInf_le hbdd_inf ⟨y₀, hy₀_Y, rfl⟩
      _ = pboValue F f Y x := heq_y₀

/-- Operator Lipschitz bound in `x` (Appendix equation `\eqref{lem_b2_eq2}`): for `x, x' ∈ X` and
`u ∈ Y × Y`, `‖T_{ρ,σ}(x', u) - T_{ρ,σ}(x, u)‖ ≤ (L_F + 2 ρ L_f) ‖x' - x‖`. -/
theorem norm_saddleOp_sub_left_le {X : Set E₁} {Y : Set E₂} {F f : E₁ → E₂ → ℝ}
    {L_F L_f μ : ℝ} (hF : IsUpperPboObjective X Y F L_F μ) (hf : IsLowerPboObjective X Y f L_f)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (σ : ℝ) {x x' : E₁} (hx : x ∈ X) (hx' : x' ∈ X)
    {u : WithLp 2 (E₂ × E₂)} (hu : u ∈ prodSetLp Y Y) :
    ‖saddleOp F f ρ σ x' u - saddleOp F f ρ σ x u‖ ≤ (L_F + 2 * ρ * L_f) * ‖x' - x‖ := by
  have hfst_eq : (saddleOp F f ρ σ x' u - saddleOp F f ρ σ x u).fst =
      -(gradY F x' u.fst - gradY F x u.fst) + ρ • (gradY f x' u.fst - gradY f x u.fst) := by
    change (-gradY F x' u.fst + ρ • gradY f x' u.fst + σ • u.snd) -
      (-gradY F x u.fst + ρ • gradY f x u.fst + σ • u.snd) = _
    module
  have hsnd_eq : (saddleOp F f ρ σ x' u - saddleOp F f ρ σ x u).snd =
      ρ • (gradY f x' u.snd - gradY f x u.snd) := by
    change (ρ • gradY f x' u.snd + σ • (u.snd - u.fst)) -
      (ρ • gradY f x u.snd + σ • (u.snd - u.fst)) = _
    module
  have h1 := norm_gradY_sub_le_left hF.contDiff hF.grad_lip hx' hx hu.1
  have h2 := norm_gradY_sub_le_left hf.contDiff hf.grad_lip hx' hx hu.1
  have h3 := norm_gradY_sub_le_left hf.contDiff hf.grad_lip hx' hx hu.2
  have hfst_norm : ‖(saddleOp F f ρ σ x' u - saddleOp F f ρ σ x u).fst‖ ≤
      (L_F + ρ * L_f) * ‖x' - x‖ := by
    rw [hfst_eq]
    calc ‖-(gradY F x' u.fst - gradY F x u.fst) + ρ • (gradY f x' u.fst - gradY f x u.fst)‖
        ≤ ‖-(gradY F x' u.fst - gradY F x u.fst)‖ +
            ‖ρ • (gradY f x' u.fst - gradY f x u.fst)‖ := norm_add_le _ _
      _ = ‖gradY F x' u.fst - gradY F x u.fst‖ +
            ρ * ‖gradY f x' u.fst - gradY f x u.fst‖ := by
          rw [norm_neg, norm_smul, Real.norm_of_nonneg hρ]
      _ ≤ L_F * ‖x' - x‖ + ρ * (L_f * ‖x' - x‖) := by nlinarith
      _ = (L_F + ρ * L_f) * ‖x' - x‖ := by ring
  have hsnd_norm : ‖(saddleOp F f ρ σ x' u - saddleOp F f ρ σ x u).snd‖ ≤
      (ρ * L_f) * ‖x' - x‖ := by
    rw [hsnd_eq, norm_smul, Real.norm_of_nonneg hρ]
    nlinarith
  have het : saddleOp F f ρ σ x' u - saddleOp F f ρ σ x u =
      WithLp.toLp 2 ((saddleOp F f ρ σ x' u - saddleOp F f ρ σ x u).fst,
        (saddleOp F f ρ σ x' u - saddleOp F f ρ σ x u).snd) := rfl
  rw [het]
  calc ‖WithLp.toLp 2 ((saddleOp F f ρ σ x' u - saddleOp F f ρ σ x u).fst,
          (saddleOp F f ρ σ x' u - saddleOp F f ρ σ x u).snd)‖
      ≤ ‖(saddleOp F f ρ σ x' u - saddleOp F f ρ σ x u).fst‖ +
          ‖(saddleOp F f ρ σ x' u - saddleOp F f ρ σ x u).snd‖ := norm_toLp_prod_le _ _
    _ ≤ (L_F + ρ * L_f) * ‖x' - x‖ + (ρ * L_f) * ‖x' - x‖ := add_le_add hfst_norm hsnd_norm
    _ = (L_F + 2 * ρ * L_f) * ‖x' - x‖ := by ring

/-- Lipschitz continuity of the saddle point `u*_{ρ,σ}(x)` in `x ∈ X` (Appendix Lemma B.2):
`‖u*_{ρ,σ}(x') - u*_{ρ,σ}(x)‖ ≤ ((L_F + 2 ρ L_f) / min σ μ) ‖x' - x‖`. -/
theorem norm_uStar_sub_le {X : Set E₁} {Y : Set E₂} {F f : E₁ → E₂ → ℝ}
    {L_F L_f μ : ℝ} (hY_cl : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hF : IsUpperPboObjective X Y F L_F μ) (hf : IsLowerPboObjective X Y f L_f)
    {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) {x x' : E₁} (hx : x ∈ X) (hx' : x' ∈ X) :
    ‖uStar F f Y ρ σ x' - uStar F f Y ρ σ x‖ ≤
      ((L_F + 2 * ρ * L_f) / min σ μ) * ‖x' - x‖ := by
  set u := uStar F f Y ρ σ x
  set u' := uStar F f Y ρ σ x'
  set σBar := min σ μ
  have hσBar : 0 < σBar := lt_min hσ hF.mu_pos
  have hvi := isVariationalInequalitySol_uStar hY_cl hY_conv hF hf hρ hσ hx
  have hvi' := isVariationalInequalitySol_uStar hY_cl hY_conv hF hf hρ hσ hx'
  have hmono := isStronglyMonotoneOperatorOn_saddleOp hF hf hρ.le σ hx u' hvi'.1 u hvi.1
  have hopt1 : 0 ≤ ⟪saddleOp F f ρ σ x u, u' - u⟫_ℝ := hvi.2 u' hvi'.1
  have hopt2 : 0 ≤ ⟪saddleOp F f ρ σ x' u', u - u'⟫_ℝ := hvi'.2 u hvi.1
  have hopt2' : ⟪saddleOp F f ρ σ x' u', u' - u⟫_ℝ ≤ 0 := by
    have hneg : u - u' = -(u' - u) := by abel
    rw [hneg, inner_neg_right] at hopt2
    linarith
  have hinner : σBar * ‖u' - u‖ ^ 2 ≤
      ⟪saddleOp F f ρ σ x u' - saddleOp F f ρ σ x' u', u' - u⟫_ℝ := by
    have hsplit : ⟪saddleOp F f ρ σ x u' - saddleOp F f ρ σ x u, u' - u⟫_ℝ =
        ⟪saddleOp F f ρ σ x u' - saddleOp F f ρ σ x' u', u' - u⟫_ℝ +
          ⟪saddleOp F f ρ σ x' u', u' - u⟫_ℝ - ⟪saddleOp F f ρ σ x u, u' - u⟫_ℝ := by
      rw [inner_sub_left, inner_sub_left]
      ring
    linarith
  have hcs : ⟪saddleOp F f ρ σ x u' - saddleOp F f ρ σ x' u', u' - u⟫_ℝ ≤
      ‖saddleOp F f ρ σ x' u' - saddleOp F f ρ σ x u'‖ * ‖u' - u‖ := by
    calc ⟪saddleOp F f ρ σ x u' - saddleOp F f ρ σ x' u', u' - u⟫_ℝ
        ≤ ‖saddleOp F f ρ σ x u' - saddleOp F f ρ σ x' u'‖ * ‖u' - u‖ :=
          real_inner_le_norm _ _
      _ = ‖saddleOp F f ρ σ x' u' - saddleOp F f ρ σ x u'‖ * ‖u' - u‖ := by
          rw [norm_sub_rev]
  have hlip := norm_saddleOp_sub_left_le hF hf hρ.le σ hx hx' hvi'.1
  have hprod : σBar * ‖u' - u‖ ^ 2 ≤ ((L_F + 2 * ρ * L_f) * ‖x' - x‖) * ‖u' - u‖ := by
    calc σBar * ‖u' - u‖ ^ 2
        ≤ ‖saddleOp F f ρ σ x' u' - saddleOp F f ρ σ x u'‖ * ‖u' - u‖ := hinner.trans hcs
      _ ≤ ((L_F + 2 * ρ * L_f) * ‖x' - x‖) * ‖u' - u‖ :=
          mul_le_mul_of_nonneg_right hlip (norm_nonneg _)
  have hlin : σBar * ‖u' - u‖ ≤ (L_F + 2 * ρ * L_f) * ‖x' - x‖ := by
    by_cases h0 : ‖u' - u‖ = 0
    · rw [h0, mul_zero]
      exact mul_nonneg (by nlinarith [hF.L_nonneg, hf.L_nonneg, hρ.le]) (norm_nonneg _)
    · have hpos : 0 < ‖u' - u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hprod' : (σBar * ‖u' - u‖) * ‖u' - u‖ ≤
          ((L_F + 2 * ρ * L_f) * ‖x' - x‖) * ‖u' - u‖ := by
        linarith
      exact le_of_mul_le_mul_right hprod' hpos
  rw [div_mul_eq_mul_div, le_div_iff₀ hσBar, mul_comm]
  exact hlin

/-- Continuity of `uStar F f Y ρ σ` on `X`. -/
theorem continuousOn_uStar {X : Set E₁} {Y : Set E₂} {F f : E₁ → E₂ → ℝ}
    {L_F L_f μ : ℝ} (hY_cl : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hF : IsUpperPboObjective X Y F L_F μ) (hf : IsLowerPboObjective X Y f L_f)
    {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) :
    ContinuousOn (uStar F f Y ρ σ) X := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  set C := (L_F + 2 * ρ * L_f) / min σ μ
  have hσBar : 0 < min σ μ := lt_min hσ hF.mu_pos
  have hC_nn : 0 ≤ C :=
    div_nonneg (by nlinarith [hF.L_nonneg, hf.L_nonneg, hρ.le]) hσBar.le
  refine ⟨ε / (C + 1), div_pos hε (by linarith), fun x' hx' hdist ↦ ?_⟩
  rw [dist_eq_norm] at hdist ⊢
  calc ‖uStar F f Y ρ σ x' - uStar F f Y ρ σ x‖
      ≤ C * ‖x' - x‖ := norm_uStar_sub_le hY_cl hY_conv hF hf hρ hσ hx hx'
    _ ≤ (C + 1) * ‖x' - x‖ := by nlinarith [norm_nonneg (x' - x)]
    _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hdist (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

/-- Partial `x`-gradient vector of `ψ_{ρ,σ}(x, y, z)`. -/
private noncomputable def gradRegPsiX (F f : E₁ → E₂ → ℝ) (ρ : ℝ) (x : E₁) (y z : E₂) : E₁ :=
  gradX F x y - ρ • gradX f x y + ρ • gradX f x z

/-- Explicit gradient expression for `φ_{ρ,σ}(x)` (Eq. `\eqref{gradient_phi}`):
`∇_x F(x, y*_{ρ,σ}(x)) - ρ ∇_x f(x, y*_{ρ,σ}(x)) + ρ ∇_x f(x, z*_{ρ,σ}(x))`. -/
noncomputable def gradSmoothPhi (F f : E₁ → E₂ → ℝ) (Y : Set E₂) (ρ σ : ℝ) (x : E₁) : E₁ :=
  gradX F x (yStar F f Y ρ σ x) - ρ • gradX f x (yStar F f Y ρ σ x) +
    ρ • gradX f x (zStar F f Y ρ σ x)

omit [CompleteSpace E₂] in
theorem gradSmoothPhi_def (F f : E₁ → E₂ → ℝ) (Y : Set E₂) (ρ σ : ℝ) (x : E₁) :
    gradSmoothPhi F f Y ρ σ x =
      gradX F x (yStar F f Y ρ σ x) - ρ • gradX f x (yStar F f Y ρ σ x) +
        ρ • gradX f x (zStar F f Y ρ σ x) := rfl

/-- Lipschitz bound on `gradRegPsiX` across `(x, y, z) ∈ X × Y × Y`. -/
theorem norm_gradRegPsiX_sub_le {X : Set E₁} {Y : Set E₂} {F f : E₁ → E₂ → ℝ}
    {L_F L_f μ : ℝ} (hF : IsUpperPboObjective X Y F L_F μ) (hf : IsLowerPboObjective X Y f L_f)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {x₁ x₂ : E₁} {y₁ y₂ z₁ z₂ : E₂}
    (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X) (hy₁ : y₁ ∈ Y) (hy₂ : y₂ ∈ Y) (hz₁ : z₁ ∈ Y) (hz₂ : z₂ ∈ Y) :
    ‖(gradX F x₁ y₁ - ρ • gradX f x₁ y₁ + ρ • gradX f x₁ z₁) -
        (gradX F x₂ y₂ - ρ • gradX f x₂ y₂ + ρ • gradX f x₂ z₂)‖ ≤
      (L_F + ρ * L_f) * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) + ρ * L_f * (‖x₁ - x₂‖ + ‖z₁ - z₂‖) := by
  have hrew : (gradX F x₁ y₁ - ρ • gradX f x₁ y₁ + ρ • gradX f x₁ z₁) -
      (gradX F x₂ y₂ - ρ • gradX f x₂ y₂ + ρ • gradX f x₂ z₂) =
      (gradX F x₁ y₁ - gradX F x₂ y₂) - ρ • (gradX f x₁ y₁ - gradX f x₂ y₂) +
        ρ • (gradX f x₁ z₁ - gradX f x₂ z₂) := by
    module
  rw [hrew]
  have h1 := norm_gradX_sub_le_add hF.L_nonneg hF.contDiff hF.grad_lip hx₁ hx₂ hy₁ hy₂
  have h2 := norm_gradX_sub_le_add hf.L_nonneg hf.contDiff hf.grad_lip hx₁ hx₂ hy₁ hy₂
  have h3 := norm_gradX_sub_le_add hf.L_nonneg hf.contDiff hf.grad_lip hx₁ hx₂ hz₁ hz₂
  calc ‖(gradX F x₁ y₁ - gradX F x₂ y₂) - ρ • (gradX f x₁ y₁ - gradX f x₂ y₂) +
          ρ • (gradX f x₁ z₁ - gradX f x₂ z₂)‖
      ≤ ‖(gradX F x₁ y₁ - gradX F x₂ y₂) - ρ • (gradX f x₁ y₁ - gradX f x₂ y₂)‖ +
          ‖ρ • (gradX f x₁ z₁ - gradX f x₂ z₂)‖ := norm_add_le _ _
    _ ≤ ‖gradX F x₁ y₁ - gradX F x₂ y₂‖ + ‖ρ • (gradX f x₁ y₁ - gradX f x₂ y₂)‖ +
          ‖ρ • (gradX f x₁ z₁ - gradX f x₂ z₂)‖ := by
        linarith [norm_sub_le (gradX F x₁ y₁ - gradX F x₂ y₂) (ρ • (gradX f x₁ y₁ - gradX f x₂ y₂))]
    _ = ‖gradX F x₁ y₁ - gradX F x₂ y₂‖ + ρ * ‖gradX f x₁ y₁ - gradX f x₂ y₂‖ +
          ρ * ‖gradX f x₁ z₁ - gradX f x₂ z₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hρ]
    _ ≤ L_F * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) + ρ * (L_f * (‖x₁ - x₂‖ + ‖y₁ - y₂‖)) +
          ρ * (L_f * (‖x₁ - x₂‖ + ‖z₁ - z₂‖)) := by nlinarith
    _ = (L_F + ρ * L_f) * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) + ρ * L_f * (‖x₁ - x₂‖ + ‖z₁ - z₂‖) := by ring

/-- Lipschitz continuity of `gradSmoothPhi` on `X` (Appendix Lemma B.4):
`‖∇ φ_{ρ,σ}(x') - ∇ φ_{ρ,σ}(x)‖ ≤ L_{φ_{ρ,σ}} ‖x' - x‖`. -/
theorem norm_gradSmoothPhi_sub_le {X : Set E₁} {Y : Set E₂} {F f : E₁ → E₂ → ℝ}
    {L_F L_f μ : ℝ} (hY_cl : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hF : IsUpperPboObjective X Y F L_F μ) (hf : IsLowerPboObjective X Y f L_f)
    {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) {x x' : E₁} (hx : x ∈ X) (hx' : x' ∈ X) :
    ‖gradSmoothPhi F f Y ρ σ x' - gradSmoothPhi F f Y ρ σ x‖ ≤
      smoothPhiLipConst L_F L_f ρ σ μ * ‖x' - x‖ := by
  have hσBar : 0 < min σ μ := lt_min hσ hF.mu_pos
  have hy : yStar F f Y ρ σ x ∈ Y := yStar_mem hY_cl hY_conv hF hf hρ hσ hx
  have hz : zStar F f Y ρ σ x ∈ Y := zStar_mem hY_cl hY_conv hF hf hρ hσ hx
  have hy' : yStar F f Y ρ σ x' ∈ Y := yStar_mem hY_cl hY_conv hF hf hρ hσ hx'
  have hz' : zStar F f Y ρ σ x' ∈ Y := zStar_mem hY_cl hY_conv hF hf hρ hσ hx'
  have hb := norm_gradRegPsiX_sub_le hF hf hρ.le hx' hx hy' hy hz' hz
  have hu := norm_uStar_sub_le hY_cl hY_conv hF hf hρ hσ hx hx'
  have hy_le : ‖yStar F f Y ρ σ x' - yStar F f Y ρ σ x‖ ≤
      ‖uStar F f Y ρ σ x' - uStar F f Y ρ σ x‖ :=
    norm_fst_le_norm_lp (uStar F f Y ρ σ x' - uStar F f Y ρ σ x)
  have hz_le : ‖zStar F f Y ρ σ x' - zStar F f Y ρ σ x‖ ≤
      ‖uStar F f Y ρ σ x' - uStar F f Y ρ σ x‖ :=
    norm_snd_le_norm_lp (uStar F f Y ρ σ x' - uStar F f Y ρ σ x)
  have hLF : 0 ≤ L_F + ρ * L_f := by nlinarith [hF.L_nonneg, hf.L_nonneg, hρ.le]
  have hLf : 0 ≤ ρ * L_f := mul_nonneg hρ.le hf.L_nonneg
  have hLx : 0 ≤ L_F + 2 * ρ * L_f := by linarith
  calc ‖gradSmoothPhi F f Y ρ σ x' - gradSmoothPhi F f Y ρ σ x‖
      ≤ (L_F + ρ * L_f) * (‖x' - x‖ + ‖yStar F f Y ρ σ x' - yStar F f Y ρ σ x‖) +
          ρ * L_f * (‖x' - x‖ + ‖zStar F f Y ρ σ x' - zStar F f Y ρ σ x‖) := hb
    _ ≤ (L_F + ρ * L_f) * (‖x' - x‖ + ‖uStar F f Y ρ σ x' - uStar F f Y ρ σ x‖) +
          ρ * L_f * (‖x' - x‖ + ‖uStar F f Y ρ σ x' - uStar F f Y ρ σ x‖) := by nlinarith
    _ = (L_F + 2 * ρ * L_f) * (‖x' - x‖ + ‖uStar F f Y ρ σ x' - uStar F f Y ρ σ x‖) := by ring
    _ ≤ (L_F + 2 * ρ * L_f) * (‖x' - x‖ + ((L_F + 2 * ρ * L_f) / min σ μ) * ‖x' - x‖) :=
        mul_le_mul_of_nonneg_left (add_le_add (le_refl ‖x' - x‖) hu) hLx
    _ = smoothPhiLipConst L_F L_f ρ σ μ * ‖x' - x‖ := by
        rw [smoothPhiLipConst_def]
        have hne : min σ μ ≠ 0 := hσBar.ne'
        field_simp
        ring

/-- Continuity of `gradSmoothPhi` on `X`. -/
theorem continuousOn_gradSmoothPhi {X : Set E₁} {Y : Set E₂} {F f : E₁ → E₂ → ℝ}
    {L_F L_f μ : ℝ} (hY_cl : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hF : IsUpperPboObjective X Y F L_F μ) (hf : IsLowerPboObjective X Y f L_f)
    {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) :
    ContinuousOn (gradSmoothPhi F f Y ρ σ) X := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  set L := smoothPhiLipConst L_F L_f ρ σ μ
  have hσBar : 0 < min σ μ := lt_min hσ hF.mu_pos
  have hL_nn : 0 ≤ L := by
    dsimp only [L]
    rw [smoothPhiLipConst_def]
    exact div_nonneg (mul_nonneg (by nlinarith [hF.L_nonneg, hf.L_nonneg, hρ.le])
      (by nlinarith [hF.L_nonneg, hf.L_nonneg, hρ.le, hσBar.le])) hσBar.le
  refine ⟨ε / (L + 1), div_pos hε (by linarith), fun x' hx' hdist ↦ ?_⟩
  rw [dist_eq_norm] at hdist ⊢
  calc ‖gradSmoothPhi F f Y ρ σ x' - gradSmoothPhi F f Y ρ σ x‖
      ≤ L * ‖x' - x‖ := norm_gradSmoothPhi_sub_le hY_cl hY_conv hF hf hρ hσ hx hx'
    _ ≤ (L + 1) * ‖x' - x‖ := by nlinarith [norm_nonneg (x' - x)]
    _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hdist (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

/-- Fixed-`(y, z)` mean-value upper bound for `x' ↦ regPsi F f ρ σ x' y z` along a segment. -/
private lemma regPsi_sub_le_inner_add_err {F f : E₁ → E₂ → ℝ}
    (hF : ContDiff ℝ 1 (uncurryLp F)) (hf : ContDiff ℝ 1 (uncurryLp f))
    (ρ σ C : ℝ) (x₀ x₁ : E₁) (y z : E₂) (g₀ : E₁)
    (hlip : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖gradRegPsiX F f ρ (AffineMap.lineMap (k := ℝ) x₀ x₁ t) y z - g₀‖ ≤ C) :
    regPsi F f ρ σ x₁ y z - regPsi F f ρ σ x₀ y z ≤
      ⟪g₀, x₁ - x₀⟫_ℝ + C * ‖x₁ - x₀‖ := by
  let γ : ℝ → ℝ := fun t ↦ regPsi F f ρ σ (AffineMap.lineMap (k := ℝ) x₀ x₁ t) y z
  let B : ℝ → ℝ := fun t ↦ regPsi F f ρ σ x₀ y z + t * (⟪g₀, x₁ - x₀⟫_ℝ + C * ‖x₁ - x₀‖)
  have hγ : ∀ t : ℝ, HasDerivAt γ
      ⟪gradRegPsiX F f ρ (AffineMap.lineMap (k := ℝ) x₀ x₁ t) y z, x₁ - x₀⟫_ℝ t := fun t ↦
    HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (F := E₁) (E := ℝ) t
      (hasFDerivAt_regPsi_x hF hf ρ σ _ y z) AffineMap.hasDerivAt_lineMap
  have hB : ∀ t : ℝ, HasDerivAt B (⟪g₀, x₁ - x₀⟫_ℝ + C * ‖x₁ - x₀‖) t := fun t ↦ by
    have hid := (hasDerivAt_id' t).mul_const (⟪g₀, x₁ - x₀⟫_ℝ + C * ‖x₁ - x₀‖)
    rw [one_mul] at hid
    exact hid.const_add (regPsi F f ρ σ x₀ y z)
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1,
      ⟪gradRegPsiX F f ρ (AffineMap.lineMap (k := ℝ) x₀ x₁ t) y z, x₁ - x₀⟫_ℝ ≤
        ⟪g₀, x₁ - x₀⟫_ℝ + C * ‖x₁ - x₀‖ := by
    intro t ht
    have hcs := real_inner_le_norm
      (gradRegPsiX F f ρ (AffineMap.lineMap (k := ℝ) x₀ x₁ t) y z - g₀) (x₁ - x₀)
    rw [inner_sub_left] at hcs
    have hl := hlip t (Ico_subset_Icc_self ht)
    have hmul := mul_le_mul_of_nonneg_right hl (norm_nonneg (x₁ - x₀))
    linarith
  have hle := image_le_of_deriv_right_le_deriv_boundary
    (fun t _ ↦ (hγ t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hγ t).hasDerivWithinAt) (by simp [γ, B])
    (fun t _ ↦ (hB t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hB t).hasDerivWithinAt) hbound (right_mem_Icc.2 zero_le_one)
  have hγ1 : γ 1 = regPsi F f ρ σ x₁ y z := by simp [γ]
  have hB1 : B 1 = regPsi F f ρ σ x₀ y z + ⟪g₀, x₁ - x₀⟫_ℝ + C * ‖x₁ - x₀‖ := by
    simp [B]; ring
  linarith

/-- Fréchet differentiability of `φ_{ρ,σ}` within a convex set `X` with explicit gradient
`gradSmoothPhi` (Theorem 2.1). -/
theorem hasFDerivWithinAt_smoothPhi {X : Set E₁} {Y : Set E₂} {F f : E₁ → E₂ → ℝ}
    {L_F L_f μ : ℝ} (hX_conv : Convex ℝ X) (hY_cl : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hF : IsUpperPboObjective X Y F L_F μ) (hf : IsLowerPboObjective X Y f L_f)
    {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) {x : E₁} (hx : x ∈ X) :
    HasFDerivWithinAt (smoothPhi F f Y ρ σ)
      (innerSL ℝ (gradSmoothPhi F f Y ρ σ x)) X x := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  set Lx := L_F + 2 * ρ * L_f with hLx_def
  set σBar := min σ μ
  set K := Lx * (1 + Lx / σBar)
  have hσBar : 0 < σBar := lt_min hσ hF.mu_pos
  have hLF_nn : 0 ≤ L_F + ρ * L_f := by nlinarith [hF.L_nonneg, hf.L_nonneg, hρ.le]
  have hρLf_nn : 0 ≤ ρ * L_f := mul_nonneg hρ.le hf.L_nonneg
  have hLx_nn : 0 ≤ Lx := by linarith
  have hK_nn : 0 ≤ K := mul_nonneg hLx_nn (by positivity)
  set δ := ε / (K + 1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  have hnhds : Metric.ball x δ ∈ 𝓝[X] x := nhdsWithin_le_nhds (Metric.ball_mem_nhds x hδ)
  filter_upwards [self_mem_nhdsWithin, hnhds] with x' hx' hx'_ball
  rw [Metric.mem_ball, dist_eq_norm] at hx'_ball
  have hK_lt : K * ‖x' - x‖ ≤ ε := by
    calc K * ‖x' - x‖
        ≤ (K + 1) * ‖x' - x‖ := by nlinarith [norm_nonneg (x' - x)]
      _ ≤ (K + 1) * δ := mul_le_mul_of_nonneg_left hx'_ball.le (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  set y₀ := yStar F f Y ρ σ x
  set z₀ := zStar F f Y ρ σ x
  set y₁ := yStar F f Y ρ σ x'
  set z₁ := zStar F f Y ρ σ x'
  have hy₀ : y₀ ∈ Y := yStar_mem hY_cl hY_conv hF hf hρ hσ hx
  have hz₀ : z₀ ∈ Y := zStar_mem hY_cl hY_conv hF hf hρ hσ hx
  have hy₁ : y₁ ∈ Y := yStar_mem hY_cl hY_conv hF hf hρ hσ hx'
  have hz₁ : z₁ ∈ Y := zStar_mem hY_cl hY_conv hF hf hρ hσ hx'
  have hφ₀ := smoothPhi_eq_eval_saddlePoint hY_cl hY_conv hF hf hρ hσ hx
  have hφ₁ := smoothPhi_eq_eval_saddlePoint hY_cl hY_conv hF hf hρ hσ hx'
  have hu_lip := norm_uStar_sub_le hY_cl hY_conv hF hf hρ hσ hx hx'
  have hy_diff : ‖y₁ - y₀‖ ≤ (Lx / σBar) * ‖x' - x‖ :=
    (norm_fst_le_norm_lp (uStar F f Y ρ σ x' - uStar F f Y ρ σ x)).trans hu_lip
  have hz_diff : ‖z₁ - z₀‖ ≤ (Lx / σBar) * ‖x' - x‖ :=
    (norm_snd_le_norm_lp (uStar F f Y ρ σ x' - uStar F f Y ρ σ x)).trans hu_lip
  -- Upper bound via (y₁, z₀)
  have hup_sad1 : smoothPhi F f Y ρ σ x' ≤ regPsi F f ρ σ x' y₁ z₀ := by
    rw [hφ₁]; exact saddlePoint_le_regPsi hY_cl hY_conv hF hf hρ hσ hx' hz₀
  have hup_sad0 : regPsi F f ρ σ x y₁ z₀ ≤ smoothPhi F f Y ρ σ x := by
    rw [hφ₀]; exact regPsi_le_saddlePoint hY_cl hY_conv hF hf hρ hσ hx hy₁
  have hseg1 := hX_conv.mapsTo_lineMap hx hx'
  have hlip_up : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖gradRegPsiX F f ρ (AffineMap.lineMap (k := ℝ) x x' t) y₁ z₀ -
          gradSmoothPhi F f Y ρ σ x‖ ≤ ε := by
    intro t ht
    have hxt : AffineMap.lineMap (k := ℝ) x x' t ∈ X := hseg1 ht
    have hsub : AffineMap.lineMap (k := ℝ) x x' t - x = t • (x' - x) := by
      rw [AffineMap.lineMap_apply_module', add_sub_cancel_right]
    have hb := norm_gradRegPsiX_sub_le hF hf hρ.le hxt hx hy₁ hy₀ hz₀ hz₀
    rw [hsub, norm_smul, Real.norm_of_nonneg ht.1, sub_self, norm_zero, add_zero] at hb
    have ht_le : t * ‖x' - x‖ ≤ ‖x' - x‖ := by nlinarith [ht.2, norm_nonneg (x' - x)]
    calc ‖gradRegPsiX F f ρ (AffineMap.lineMap (k := ℝ) x x' t) y₁ z₀ -
            gradSmoothPhi F f Y ρ σ x‖
        ≤ (L_F + ρ * L_f) * (t * ‖x' - x‖ + ‖y₁ - y₀‖) + ρ * L_f * (t * ‖x' - x‖) := hb
      _ ≤ (L_F + ρ * L_f) * (‖x' - x‖ + (Lx / σBar) * ‖x' - x‖) +
            ρ * L_f * ‖x' - x‖ := by
          nlinarith [hLF_nn, hρLf_nn, hy_diff, ht_le]
      _ ≤ Lx * (1 + Lx / σBar) * ‖x' - x‖ := by
          have hterm : 0 ≤ (ρ * L_f) * ((Lx / σBar) * ‖x' - x‖) :=
            mul_nonneg hρLf_nn (mul_nonneg (div_nonneg hLx_nn hσBar.le) (norm_nonneg (x' - x)))
          have hid : Lx * (1 + Lx / σBar) * ‖x' - x‖ =
              (L_F + ρ * L_f) * (‖x' - x‖ + (Lx / σBar) * ‖x' - x‖) + ρ * L_f * ‖x' - x‖ +
                (ρ * L_f) * ((Lx / σBar) * ‖x' - x‖) := by
            rw [hLx_def]; ring
          linarith
      _ = K * ‖x' - x‖ := rfl
      _ ≤ ε := hK_lt
  have hmvt_up := regPsi_sub_le_inner_add_err hF.contDiff hf.contDiff ρ σ ε x x' y₁ z₀
    (gradSmoothPhi F f Y ρ σ x) hlip_up
  have hupper : smoothPhi F f Y ρ σ x' - smoothPhi F f Y ρ σ x -
      ⟪gradSmoothPhi F f Y ρ σ x, x' - x⟫_ℝ ≤ ε * ‖x' - x‖ := by linarith
  -- Lower bound via (y₀, z₁): regPsi x y₀ z₁ - regPsi x' y₀ z₁ ≤ ⟨g₀, x - x'⟩ + ε ‖x - x'‖
  have hlow_sad0 : smoothPhi F f Y ρ σ x ≤ regPsi F f ρ σ x y₀ z₁ := by
    rw [hφ₀]; exact saddlePoint_le_regPsi hY_cl hY_conv hF hf hρ hσ hx hz₁
  have hlow_sad1 : regPsi F f ρ σ x' y₀ z₁ ≤ smoothPhi F f Y ρ σ x' := by
    rw [hφ₁]; exact regPsi_le_saddlePoint hY_cl hY_conv hF hf hρ hσ hx' hy₀
  have hseg2 := hX_conv.mapsTo_lineMap hx' hx
  have hlip_low : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖gradRegPsiX F f ρ (AffineMap.lineMap (k := ℝ) x' x t) y₀ z₁ -
          gradSmoothPhi F f Y ρ σ x‖ ≤ ε := by
    intro t ht
    have hxt : AffineMap.lineMap (k := ℝ) x' x t ∈ X := hseg2 ht
    have hsub : AffineMap.lineMap (k := ℝ) x' x t - x = (1 - t) • (x' - x) := by
      rw [AffineMap.lineMap_apply_module']
      module
    have hb := norm_gradRegPsiX_sub_le hF hf hρ.le hxt hx hy₀ hy₀ hz₁ hz₀
    rw [hsub, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
      sub_self, norm_zero, add_zero] at hb
    have ht_le : (1 - t) * ‖x' - x‖ ≤ ‖x' - x‖ := by nlinarith [ht.1, norm_nonneg (x' - x)]
    calc ‖gradRegPsiX F f ρ (AffineMap.lineMap (k := ℝ) x' x t) y₀ z₁ -
            gradSmoothPhi F f Y ρ σ x‖
        ≤ (L_F + ρ * L_f) * ((1 - t) * ‖x' - x‖) +
            ρ * L_f * ((1 - t) * ‖x' - x‖ + ‖z₁ - z₀‖) := hb
      _ ≤ (L_F + ρ * L_f) * ‖x' - x‖ +
            ρ * L_f * (‖x' - x‖ + (Lx / σBar) * ‖x' - x‖) := by
          nlinarith [hLF_nn, hρLf_nn, hz_diff, ht_le]
      _ ≤ Lx * (1 + Lx / σBar) * ‖x' - x‖ := by
          have hterm : 0 ≤ (L_F + ρ * L_f) * ((Lx / σBar) * ‖x' - x‖) :=
            mul_nonneg hLF_nn (mul_nonneg (div_nonneg hLx_nn hσBar.le) (norm_nonneg (x' - x)))
          have hid : Lx * (1 + Lx / σBar) * ‖x' - x‖ =
              (L_F + ρ * L_f) * ‖x' - x‖ + ρ * L_f * (‖x' - x‖ + (Lx / σBar) * ‖x' - x‖) +
                (L_F + ρ * L_f) * ((Lx / σBar) * ‖x' - x‖) := by
            rw [hLx_def]; ring
          linarith
      _ = K * ‖x' - x‖ := rfl
      _ ≤ ε := hK_lt
  have hmvt_low := regPsi_sub_le_inner_add_err hF.contDiff hf.contDiff ρ σ ε x' x y₀ z₁
    (gradSmoothPhi F f Y ρ σ x) hlip_low
  have hlower : -(ε * ‖x' - x‖) ≤ smoothPhi F f Y ρ σ x' - smoothPhi F f Y ρ σ x -
      ⟪gradSmoothPhi F f Y ρ σ x, x' - x⟫_ℝ := by
    have hneg : x - x' = -(x' - x) := by abel
    rw [hneg, inner_neg_right, norm_neg] at hmvt_low
    linarith
  rw [innerSL_apply_apply, Real.norm_eq_abs]
  exact abs_le.mpr ⟨hlower, hupper⟩

/-- Differentiability within `X` of `φ_{ρ,σ}` (Theorem 2.1). -/
theorem differentiableWithinAt_smoothPhi {X : Set E₁} {Y : Set E₂} {F f : E₁ → E₂ → ℝ}
    {L_F L_f μ : ℝ} (hX_conv : Convex ℝ X) (hY_cl : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hF : IsUpperPboObjective X Y F L_F μ) (hf : IsLowerPboObjective X Y f L_f)
    {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) {x : E₁} (hx : x ∈ X) :
    DifferentiableWithinAt ℝ (smoothPhi F f Y ρ σ) X x :=
  (hasFDerivWithinAt_smoothPhi hX_conv hY_cl hY_conv hF hf hρ hσ hx).differentiableWithinAt

/-- Unconstrained Fréchet derivative of `φ_{ρ,σ}` at interior points `X ∈ 𝓝 x` (in particular
when `X = Set.univ`), matching Theorem 2.1. -/
theorem hasFDerivAt_smoothPhi_of_mem_nhds {X : Set E₁} {Y : Set E₂} {F f : E₁ → E₂ → ℝ}
    {L_F L_f μ : ℝ} (hX_conv : Convex ℝ X) (hY_cl : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hF : IsUpperPboObjective X Y F L_F μ) (hf : IsLowerPboObjective X Y f L_f)
    {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) {x : E₁} (hX_nhds : X ∈ 𝓝 x) :
    HasFDerivAt (smoothPhi F f Y ρ σ) (innerSL ℝ (gradSmoothPhi F f Y ρ σ x)) x :=
  (hasFDerivWithinAt_smoothPhi hX_conv hY_cl hY_conv hF hf hρ hσ
    (mem_of_mem_nhds hX_nhds)).hasFDerivAt hX_nhds

/-- `HasGradientAt` form of Theorem 2.1 at interior points `X ∈ 𝓝 x`. -/
theorem hasGradientAt_smoothPhi_of_mem_nhds {X : Set E₁} {Y : Set E₂} {F f : E₁ → E₂ → ℝ}
    {L_F L_f μ : ℝ} (hX_conv : Convex ℝ X) (hY_cl : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hF : IsUpperPboObjective X Y F L_F μ) (hf : IsLowerPboObjective X Y f L_f)
    {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) {x : E₁} (hX_nhds : X ∈ 𝓝 x) :
    HasGradientAt (smoothPhi F f Y ρ σ) (gradSmoothPhi F f Y ρ σ x) x :=
  (Optimization.hasGradientAt_iff_hasFDerivAt_innerSL).mpr
    (hasFDerivAt_smoothPhi_of_mem_nhds hX_conv hY_cl hY_conv hF hf hρ hσ hX_nhds)

/-- Smooth quadratic descent inequality on convex `X` (Appendix equation `\eqref{lem_b7_eq1}`):
for `x, x' ∈ X`,
`φ_{ρ,σ}(x') - φ_{ρ,σ}(x) ≤ ⟪∇ φ_{ρ,σ}(x), x' - x⟫ + (L_{φ_{ρ,σ}} / 2) ‖x' - x‖²`. -/
theorem smoothPhi_sub_le_inner_add_sq {X : Set E₁} {Y : Set E₂} {F f : E₁ → E₂ → ℝ}
    {L_F L_f μ : ℝ} (hX_conv : Convex ℝ X) (hY_cl : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hF : IsUpperPboObjective X Y F L_F μ) (hf : IsLowerPboObjective X Y f L_f)
    {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) {x x' : E₁} (hx : x ∈ X) (hx' : x' ∈ X) :
    smoothPhi F f Y ρ σ x' - smoothPhi F f Y ρ σ x ≤
      ⟪gradSmoothPhi F f Y ρ σ x, x' - x⟫_ℝ +
        (smoothPhiLipConst L_F L_f ρ σ μ / 2) * ‖x' - x‖ ^ 2 := by
  set L := smoothPhiLipConst L_F L_f ρ σ μ
  let γ : ℝ → ℝ := smoothPhi F f Y ρ σ ∘ AffineMap.lineMap (k := ℝ) x x'
  let B : ℝ → ℝ := fun t ↦ smoothPhi F f Y ρ σ x +
    t * ⟪gradSmoothPhi F f Y ρ σ x, x' - x⟫_ℝ + L * ‖x' - x‖ ^ 2 * (t * t / 2)
  have hseg := hX_conv.mapsTo_lineMap hx hx'
  have hγ_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt γ
        ⟪gradSmoothPhi F f Y ρ σ (AffineMap.lineMap (k := ℝ) x x' t), x' - x⟫_ℝ
        (Icc 0 1) t := by
    intro t ht
    have hfd := hasFDerivWithinAt_smoothPhi hX_conv hY_cl hY_conv hF hf hρ hσ (hseg ht)
    have hlin : HasDerivWithinAt (AffineMap.lineMap (k := ℝ) x x') (x' - x) (Icc 0 1) t :=
      AffineMap.hasDerivAt_lineMap.hasDerivWithinAt
    exact HasFDerivWithinAt.comp_hasDerivWithinAt (𝕜 := ℝ) (F := E₁) (E := ℝ) t hfd hlin hseg
  have hγ_deriv_Ici : ∀ t ∈ Ico (0 : ℝ) 1,
      HasDerivWithinAt γ
        ⟪gradSmoothPhi F f Y ρ σ (AffineMap.lineMap (k := ℝ) x x' t), x' - x⟫_ℝ
        (Ici t) t := by
    intro t ht
    have hmem : Icc (0 : ℝ) 1 ∈ 𝓝[Ici t] t :=
      Filter.mem_of_superset
        (Filter.inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds ht.2)) self_mem_nhdsWithin)
        (fun u hu ↦ ⟨ht.1.trans hu.2, le_of_lt hu.1⟩)
    exact (hγ_deriv t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin hmem
  have hB : ∀ t : ℝ, HasDerivAt B
      (⟪gradSmoothPhi F f Y ρ σ x, x' - x⟫_ℝ + L * ‖x' - x‖ ^ 2 * t) t := fun t ↦ by
    have hid := (hasDerivAt_id' t).mul_const ⟪gradSmoothPhi F f Y ρ σ x, x' - x⟫_ℝ
    rw [one_mul] at hid
    have hcm := ((HasDerivAt.mul (hasDerivAt_id' t) (hasDerivAt_id' t)).div_const 2).const_mul
      (L * ‖x' - x‖ ^ 2)
    rw [show L * ‖x' - x‖ ^ 2 * ((1 * t + t * 1) / 2) = L * ‖x' - x‖ ^ 2 * t by ring] at hcm
    exact (hid.const_add (smoothPhi F f Y ρ σ x)).add hcm
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1,
      ⟪gradSmoothPhi F f Y ρ σ (AffineMap.lineMap (k := ℝ) x x' t), x' - x⟫_ℝ ≤
        ⟪gradSmoothPhi F f Y ρ σ x, x' - x⟫_ℝ + L * ‖x' - x‖ ^ 2 * t := by
    intro t ht
    have hcs := real_inner_le_norm
      (gradSmoothPhi F f Y ρ σ (AffineMap.lineMap (k := ℝ) x x' t) -
        gradSmoothPhi F f Y ρ σ x) (x' - x)
    rw [inner_sub_left] at hcs
    have hlip := norm_gradSmoothPhi_sub_le hY_cl hY_conv hF hf hρ hσ hx
      (hseg (Ico_subset_Icc_self ht))
    have hsub : AffineMap.lineMap (k := ℝ) x x' t - x = t • (x' - x) := by
      rw [AffineMap.lineMap_apply_module', add_sub_cancel_right]
    rw [hsub, norm_smul, Real.norm_of_nonneg ht.1] at hlip
    nlinarith [mul_le_mul_of_nonneg_right hlip (norm_nonneg (x' - x))]
  have hle := image_le_of_deriv_right_le_deriv_boundary
    (fun t ht ↦ (hγ_deriv t ht).continuousWithinAt)
    hγ_deriv_Ici (by simp [γ, B])
    (fun t _ ↦ (hB t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hB t).hasDerivWithinAt) hbound (right_mem_Icc.2 zero_le_one)
  have hγ1 : γ 1 = smoothPhi F f Y ρ σ x' := by simp [γ]
  have hB1 : B 1 = smoothPhi F f Y ρ σ x + ⟪gradSmoothPhi F f Y ρ σ x, x' - x⟫_ℝ +
      (L / 2) * ‖x' - x‖ ^ 2 := by simp [B]; ring
  linarith

end SmoothnessAndGradient

end Papers.arxiv_2509_26240
