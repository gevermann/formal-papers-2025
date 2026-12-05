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

public import PaperLib.Optimization.GameTheory.ZeroSum
public import PaperLib.Optimization.Minimax.SaddleOperator
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Order.SaddlePoint

import PaperLib.Optimization.Minimax.DanskinEnvelope
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Pessimistic Bilevel Optimization: Standing Assumptions and Core Definitions

Standing assumptions, value functions, regularized minimax objective, and partial-gradient
calculus for the pessimistic bilevel optimization (PBO) problem from Cao, Zeng, and Zhang,
*A Single-Loop Gradient Algorithm for Pessimistic Bilevel Optimization via Smooth Approximation*
(`arXiv:2509.26240`).

## Main declarations

- `IsUpperPboObjective`, `IsLowerPboObjective`: Standing Assumptions 1 and 2 on `F` and `f`.
- `lowerSolSet`, `pboValue`, `upperOpt`: Lower-level solution map `S(x)`, pessimistic value
  function `φ(x)`, and unique upper-level maximizer `y*(x)`.
- `regPsi`, `smoothPhi`: Regularized minimax objective `ψ_{ρ,σ}(x, y, z)` and smoothed value
  function `φ_{ρ,σ}(x)`.
- `saddleOp`, `uStar`, `yStar`, `zStar`: Saddle-point gradient operator
  `T_{ρ,σ}(x, y, z) = (-∇_y ψ, ∇_z ψ)` and saddle-point selector `(y*_{ρ,σ}(x), z*_{ρ,σ}(x))`.

## Source correspondence

- `neurips_2025.tex` lines 111, 141, 189–194, 215–221.
- `appendix.tex` lines 638–641.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_26240

open Set Filter Topology Optimization GameTheory
open scoped InnerProductSpace

section BareDefs

variable {E₁ E₂ : Type*}

/-- Uncurry a two-variable objective `g : E₁ → E₂ → ℝ` onto the `L²` product space
`WithLp 2 (E₁ × E₂)`. -/
def uncurryLp (g : E₁ → E₂ → ℝ) (p : WithLp 2 (E₁ × E₂)) : ℝ :=
  g p.fst p.snd

@[simp]
theorem uncurryLp_apply (g : E₁ → E₂ → ℝ) (p : WithLp 2 (E₁ × E₂)) :
    uncurryLp g p = g p.fst p.snd := rfl

@[simp]
theorem uncurryLp_toLp (g : E₁ → E₂ → ℝ) (x : E₁) (y : E₂) :
    uncurryLp g (WithLp.toLp 2 (x, y)) = g x y := rfl

/-- The lower-level solution set `S(x) = argmin_{y' ∈ Y} f(x, y')`. -/
def lowerSolSet (f : E₁ → E₂ → ℝ) (Y : Set E₂) (x : E₁) : Set E₂ :=
  {y ∈ Y | IsMinOn (f x) Y y}

theorem lowerSolSet_def (f : E₁ → E₂ → ℝ) (Y : Set E₂) (x : E₁) :
    lowerSolSet f Y x = {y ∈ Y | IsMinOn (f x) Y y} := rfl

@[simp]
theorem mem_lowerSolSet_iff {f : E₁ → E₂ → ℝ} {Y : Set E₂} {x : E₁} {y : E₂} :
    y ∈ lowerSolSet f Y x ↔ y ∈ Y ∧ IsMinOn (f x) Y y := Iff.rfl

theorem lowerSolSet_subset (f : E₁ → E₂ → ℝ) (Y : Set E₂) (x : E₁) :
    lowerSolSet f Y x ⊆ Y := fun _ hy ↦ hy.1

/-- The pessimistic bilevel value function `φ(x) = sup { F(x, y) | y ∈ S(x) }`. -/
noncomputable def pboValue (F f : E₁ → E₂ → ℝ) (Y : Set E₂) (x : E₁) : ℝ :=
  sSup ((F x) '' lowerSolSet f Y x)

theorem pboValue_def (F f : E₁ → E₂ → ℝ) (Y : Set E₂) (x : E₁) :
    pboValue F f Y x = sSup ((F x) '' lowerSolSet f Y x) := rfl

end BareDefs

section ZeroDefs

variable {E₁ E₂ : Type*} [Zero E₂]

/-- The upper-level maximizer `y*(x) = argmax_{y ∈ S(x)} F(x, y)` (defaulting to `0` when no
maximizer exists). -/
noncomputable def upperOpt (F f : E₁ → E₂ → ℝ) (Y : Set E₂) (x : E₁) : E₂ :=
  @dite E₂ (∃ y, y ∈ lowerSolSet f Y x ∧ IsMaxOn (F x) (lowerSolSet f Y x) y)
    (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0)

theorem upperOpt_def (F f : E₁ → E₂ → ℝ) (Y : Set E₂) (x : E₁) :
    upperOpt F f Y x =
      @dite E₂ (∃ y, y ∈ lowerSolSet f Y x ∧ IsMaxOn (F x) (lowerSolSet f Y x) y)
        (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0) := rfl

end ZeroDefs

section InnerDefs

variable {E₁ : Type*} {E₂ : Type*} [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

/-- The regularized minimax objective
`ψ_{ρ,σ}(x, y, z) = F(x, y) - ρ (f(x, y) - f(x, z)) + (σ / 2) ‖z‖² - σ ⟪y, z⟫`. -/
noncomputable def regPsi (F f : E₁ → E₂ → ℝ) (ρ σ : ℝ) (x : E₁) (y z : E₂) : ℝ :=
  F x y - ρ * (f x y - f x z) + (σ / 2) * ‖z‖ ^ 2 - σ * ⟪y, z⟫_ℝ

theorem regPsi_def (F f : E₁ → E₂ → ℝ) (ρ σ : ℝ) (x : E₁) (y z : E₂) :
    regPsi F f ρ σ x y z =
      F x y - ρ * (f x y - f x z) + (σ / 2) * ‖z‖ ^ 2 - σ * ⟪y, z⟫_ℝ := rfl

/-- Equivalent completed-square form of `regPsi`:
`ψ_{ρ,σ}(x, y, z) = F(x, y) - ρ (f(x, y) - f(x, z)) + (σ / 2) ‖z - y‖² - (σ / 2) ‖y‖²`. -/
theorem regPsi_eq_sub_sq (F f : E₁ → E₂ → ℝ) (ρ σ : ℝ) (x : E₁) (y z : E₂) :
    regPsi F f ρ σ x y z =
      F x y - ρ * (f x y - f x z) + (σ / 2) * ‖z - y‖ ^ 2 - (σ / 2) * ‖y‖ ^ 2 := by
  unfold regPsi
  rw [norm_sub_sq_real, real_inner_comm z y]
  ring

/-- The smoothed pessimistic value function
`φ_{ρ,σ}(x) = inf_{z ∈ Y} sup_{y ∈ Y} ψ_{ρ,σ}(x, y, z)`. -/
noncomputable def smoothPhi (F f : E₁ → E₂ → ℝ) (Y : Set E₂) (ρ σ : ℝ) (x : E₁) : ℝ :=
  GameTheory.minimaxValue Y Y (fun z y ↦ regPsi F f ρ σ x y z)

theorem smoothPhi_def (F f : E₁ → E₂ → ℝ) (Y : Set E₂) (ρ σ : ℝ) (x : E₁) :
    smoothPhi F f Y ρ σ x = GameTheory.minimaxValue Y Y (fun z y ↦ regPsi F f ρ σ x y z) := rfl

/-- The saddle point `u*_{ρ,σ}(x) = (y*_{ρ,σ}(x), z*_{ρ,σ}(x)) ∈ Y × Y` of the minimax problem
`min_{z ∈ Y} max_{y ∈ Y} ψ_{ρ,σ}(x, y, z)` (defaulting to `0` when none exists). -/
noncomputable def uStar (F f : E₁ → E₂ → ℝ) (Y : Set E₂) (ρ σ : ℝ) (x : E₁) :
    WithLp 2 (E₂ × E₂) :=
  @dite (WithLp 2 (E₂ × E₂))
    (∃ u : WithLp 2 (E₂ × E₂), u ∈ prodSetLp Y Y ∧
      IsSaddlePointOn Y Y (fun z y ↦ regPsi F f ρ σ x y z) u.snd u.fst)
    (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0)

theorem uStar_def (F f : E₁ → E₂ → ℝ) (Y : Set E₂) (ρ σ : ℝ) (x : E₁) :
    uStar F f Y ρ σ x =
      @dite (WithLp 2 (E₂ × E₂))
        (∃ u : WithLp 2 (E₂ × E₂), u ∈ prodSetLp Y Y ∧
          IsSaddlePointOn Y Y (fun z y ↦ regPsi F f ρ σ x y z) u.snd u.fst)
        (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0) := rfl

/-- The `y`-component `y*_{ρ,σ}(x)` of the saddle point `u*_{ρ,σ}(x)`. -/
noncomputable def yStar (F f : E₁ → E₂ → ℝ) (Y : Set E₂) (ρ σ : ℝ) (x : E₁) : E₂ :=
  (uStar F f Y ρ σ x).fst

theorem yStar_def (F f : E₁ → E₂ → ℝ) (Y : Set E₂) (ρ σ : ℝ) (x : E₁) :
    yStar F f Y ρ σ x = (uStar F f Y ρ σ x).fst := rfl

/-- The `z`-component `z*_{ρ,σ}(x)` of the saddle point `u*_{ρ,σ}(x)`. -/
noncomputable def zStar (F f : E₁ → E₂ → ℝ) (Y : Set E₂) (ρ σ : ℝ) (x : E₁) : E₂ :=
  (uStar F f Y ρ σ x).snd

theorem zStar_def (F f : E₁ → E₂ → ℝ) (Y : Set E₂) (ρ σ : ℝ) (x : E₁) :
    zStar F f Y ρ σ x = (uStar F f Y ρ σ x).snd := rfl

@[simp]
theorem uStar_fst (F f : E₁ → E₂ → ℝ) (Y : Set E₂) (ρ σ : ℝ) (x : E₁) :
    (uStar F f Y ρ σ x).fst = yStar F f Y ρ σ x := rfl

@[simp]
theorem uStar_snd (F f : E₁ → E₂ → ℝ) (Y : Set E₂) (ρ σ : ℝ) (x : E₁) :
    (uStar F f Y ρ σ x).snd = zStar F f Y ρ σ x := rfl

theorem uStar_eq_toLp (F f : E₁ → E₂ → ℝ) (Y : Set E₂) (ρ σ : ℝ) (x : E₁) :
    uStar F f Y ρ σ x = WithLp.toLp 2 (yStar F f Y ρ σ x, zStar F f Y ρ σ x) := rfl

end InnerDefs

section GradDefs

variable {E₁ E₂ : Type*}

/-- Partial gradient of `g : E₁ → E₂ → ℝ` with respect to the first variable `x ∈ E₁`. -/
noncomputable def gradX [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    (g : E₁ → E₂ → ℝ) (x : E₁) (y : E₂) : E₁ :=
  gradient (fun x' ↦ g x' y) x

/-- Partial gradient of `g : E₁ → E₂ → ℝ` with respect to the second variable `y ∈ E₂`. -/
noncomputable def gradY [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    (g : E₁ → E₂ → ℝ) (x : E₁) (y : E₂) : E₂ :=
  gradient (g x) y

theorem gradX_def [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    (g : E₁ → E₂ → ℝ) (x : E₁) (y : E₂) :
    gradX g x y = gradient (fun x' ↦ g x' y) x := rfl

theorem gradY_def [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    (g : E₁ → E₂ → ℝ) (x : E₁) (y : E₂) :
    gradY g x y = gradient (g x) y := rfl

/-- The saddle-point gradient operator
`T_{ρ,σ}(x, (y, z)) = (-∇_y ψ_{ρ,σ}(x, y, z), ∇_z ψ_{ρ,σ}(x, y, z))` on `WithLp 2 (E₂ × E₂)`. -/
noncomputable def saddleOp [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    (F f : E₁ → E₂ → ℝ) (ρ σ : ℝ) (x : E₁) (u : WithLp 2 (E₂ × E₂)) : WithLp 2 (E₂ × E₂) :=
  WithLp.toLp 2
    (-gradY F x u.fst + ρ • gradY f x u.fst + σ • u.snd,
      ρ • gradY f x u.snd + σ • (u.snd - u.fst))

@[simp]
theorem saddleOp_fst [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    (F f : E₁ → E₂ → ℝ) (ρ σ : ℝ) (x : E₁) (u : WithLp 2 (E₂ × E₂)) :
    (saddleOp F f ρ σ x u).fst = -gradY F x u.fst + ρ • gradY f x u.fst + σ • u.snd := rfl

@[simp]
theorem saddleOp_snd [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    (F f : E₁ → E₂ → ℝ) (ρ σ : ℝ) (x : E₁) (u : WithLp 2 (E₂ × E₂)) :
    (saddleOp F f ρ σ x u).snd = ρ • gradY f x u.snd + σ • (u.snd - u.fst) := rfl

/-- Standing Assumption 1 on the upper-level objective `F`: `F` is `C¹` on `E₁ × E₂`, its
gradient is `L_F`-Lipschitz on `X × Y`, and `F(x, ·)` is `μ`-strongly concave on `Y` for every
`x ∈ X` with `μ > 0`. -/
structure IsUpperPboObjective [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    (X : Set E₁) (Y : Set E₂) (F : E₁ → E₂ → ℝ) (L_F μ : ℝ) : Prop where
  /-- Nonnegativity of the gradient Lipschitz constant `L_F`. -/
  L_nonneg : 0 ≤ L_F
  /-- Positivity of the strong concavity modulus `μ`. -/
  mu_pos : 0 < μ
  /-- Continuous differentiability of `F` on `E₁ × E₂`. -/
  contDiff : ContDiff ℝ 1 (uncurryLp F)
  /-- Lipschitz continuity of `∇ F` on `X × Y` in the `L²` product norm. -/
  grad_lip : ∀ p ∈ prodSetLp X Y, ∀ q ∈ prodSetLp X Y,
    ‖gradient (uncurryLp F) p - gradient (uncurryLp F) q‖ ≤ L_F * ‖p - q‖
  /-- `μ`-strong concavity of `F(x, ·)` on `Y` for each `x ∈ X`. -/
  strongConcave : ∀ x ∈ X, StrongConcaveOn Y μ (F x)

/-- Standing Assumption 2 on the lower-level objective `f`: `f` is `C¹` on `E₁ × E₂`, its
gradient is `L_f`-Lipschitz on `X × Y`, `f(x, ·)` is convex on `Y` for every `x ∈ X`, `S(x)` is
nonempty for every `x ∈ X`, and every bounded `B ⊆ X` admits a bounded set `D` meeting `S(x)`
for all `x ∈ B`. -/
structure IsLowerPboObjective [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    (X : Set E₁) (Y : Set E₂) (f : E₁ → E₂ → ℝ) (L_f : ℝ) : Prop where
  /-- Nonnegativity of the gradient Lipschitz constant `L_f`. -/
  L_nonneg : 0 ≤ L_f
  /-- Continuous differentiability of `f` on `E₁ × E₂`. -/
  contDiff : ContDiff ℝ 1 (uncurryLp f)
  /-- Lipschitz continuity of `∇ f` on `X × Y` in the `L²` product norm. -/
  grad_lip : ∀ p ∈ prodSetLp X Y, ∀ q ∈ prodSetLp X Y,
    ‖gradient (uncurryLp f) p - gradient (uncurryLp f) q‖ ≤ L_f * ‖p - q‖
  /-- Convexity of `f(x, ·)` on `Y` for each `x ∈ X`. -/
  convexOn : ∀ x ∈ X, ConvexOn ℝ Y (f x)
  /-- Nonemptiness of the lower-level solution set `S(x)` for each `x ∈ X`. -/
  sol_nonempty : ∀ x ∈ X, (lowerSolSet f Y x).Nonempty
  /-- Uniform bounded selection property of `S(x)` over bounded subsets `B ⊆ X`. -/
  sol_bdd_intersect : ∀ B ⊆ X, Bornology.IsBounded B →
    ∃ D : Set E₂, Bornology.IsBounded D ∧ ∀ x ∈ B, (lowerSolSet f Y x ∩ D).Nonempty

end GradDefs

section LpNormHelpers

/-- `L²` product norm bound in terms of component norms: `‖(a, b)‖ ≤ ‖a‖ + ‖b‖`. -/
theorem norm_toLp_prod_le {U V : Type*} [NormedAddCommGroup U] [NormedAddCommGroup V]
    (a : U) (b : V) :
    ‖WithLp.toLp 2 (a, b)‖ ≤ ‖a‖ + ‖b‖ := by
  have hsq : ‖WithLp.toLp 2 (a, b)‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    rfl
  have hle : ‖WithLp.toLp 2 (a, b)‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := by
    rw [hsq]
    nlinarith [norm_nonneg a, norm_nonneg b]
  nlinarith [norm_nonneg (WithLp.toLp 2 (a, b)), norm_nonneg a, norm_nonneg b]

/-- First component norm bound for `WithLp 2 (U × V)`. -/
theorem norm_fst_le_norm_lp {U V : Type*} [NormedAddCommGroup U] [NormedAddCommGroup V]
    (p : WithLp 2 (U × V)) :
    ‖p.fst‖ ≤ ‖p‖ := by
  have hsq : ‖p‖ ^ 2 = ‖p.fst‖ ^ 2 + ‖p.snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 p
  nlinarith [norm_nonneg p, norm_nonneg p.fst, norm_nonneg p.snd]

/-- Second component norm bound for `WithLp 2 (U × V)`. -/
theorem norm_snd_le_norm_lp {U V : Type*} [NormedAddCommGroup U] [NormedAddCommGroup V]
    (p : WithLp 2 (U × V)) :
    ‖p.snd‖ ≤ ‖p‖ := by
  have hsq : ‖p‖ ^ 2 = ‖p.fst‖ ^ 2 + ‖p.snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 p
  nlinarith [norm_nonneg p, norm_nonneg p.fst, norm_nonneg p.snd]

end LpNormHelpers

section CalculusNoComplete

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
variable [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

private def inlLp (y : E₂) (x : E₁) : WithLp 2 (E₁ × E₂) :=
  WithLp.toLp 2 (x, y)

private def inrLp (x : E₁) (y : E₂) : WithLp 2 (E₁ × E₂) :=
  WithLp.toLp 2 (x, y)

private def inlCLM : E₁ →L[ℝ] WithLp 2 (E₁ × E₂) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ E₁ E₂)

private def inrCLM : E₂ →L[ℝ] WithLp 2 (E₁ × E₂) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ E₁ E₂)

private lemma hasFDerivAt_inlLp (x : E₁) (y : E₂) :
    HasFDerivAt (inlLp (E₁ := E₁) y) inlCLM x := by
  have h1 : HasFDerivAt (fun x' : E₁ ↦ (x', y)) (ContinuousLinearMap.inl ℝ E₁ E₂) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)
  exact ((WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.toContinuousLinearMap.hasFDerivAt).comp
    x h1

private lemma hasFDerivAt_inrLp (x : E₁) (y : E₂) :
    HasFDerivAt (inrLp (E₂ := E₂) x) inrCLM y := by
  have h1 : HasFDerivAt (fun y' : E₂ ↦ (x, y')) (ContinuousLinearMap.inr ℝ E₁ E₂) y :=
    (hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)
  exact ((WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.toContinuousLinearMap.hasFDerivAt).comp
    y h1

/-- Continuity of `uncurryLp g` when `uncurryLp g` is `C¹`. -/
theorem continuous_uncurryLp {g : E₁ → E₂ → ℝ} (hg : ContDiff ℝ 1 (uncurryLp g)) :
    Continuous (uncurryLp g) := hg.continuous

end CalculusNoComplete

section CalculusHelpers

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
variable [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]

/-- If `uncurryLp g` is `C¹`, it has Fréchet derivative `innerSL ℝ (gradient (uncurryLp g) p)` at
every point `p`. -/
theorem hasFDerivAt_uncurryLp {g : E₁ → E₂ → ℝ} (hg : ContDiff ℝ 1 (uncurryLp g))
    (p : WithLp 2 (E₁ × E₂)) :
    HasFDerivAt (uncurryLp g) (innerSL ℝ (gradient (uncurryLp g) p)) p :=
  (hg.differentiable one_ne_zero p).hasGradientAt.hasFDerivAt

/-- Continuity of `gradient (uncurryLp g)` when `uncurryLp g` is `C¹`. -/
theorem continuous_gradient_uncurryLp {g : E₁ → E₂ → ℝ} (hg : ContDiff ℝ 1 (uncurryLp g)) :
    Continuous (gradient (uncurryLp g)) := by
  have hfd : Continuous (fderiv ℝ (uncurryLp g)) := hg.continuous_fderiv one_ne_zero
  let dualInv := (InnerProductSpace.toDual ℝ (WithLp 2 (E₁ × E₂))).symm
  have heq : gradient (uncurryLp g) = fun p ↦ dualInv (fderiv ℝ (uncurryLp g) p) := by
    ext p; rfl
  rw [heq]
  exact dualInv.continuous.comp hfd

/-- First-variable Fréchet derivative of a `C¹` bivariate function `g`, expressed via the first
coordinate of `gradient (uncurryLp g)`. -/
theorem hasFDerivAt_fst_of_contDiff {g : E₁ → E₂ → ℝ} (hg : ContDiff ℝ 1 (uncurryLp g))
    (x : E₁) (y : E₂) :
    HasFDerivAt (fun x' ↦ g x' y)
      (innerSL ℝ (gradient (uncurryLp g) (WithLp.toLp 2 (x, y))).fst) x := by
  have hcomp : HasFDerivAt ((uncurryLp g) ∘ inlLp (E₁ := E₁) y)
      ((innerSL ℝ (gradient (uncurryLp g) (WithLp.toLp 2 (x, y)))).comp inlCLM) x :=
    HasFDerivAt.comp x (hasFDerivAt_uncurryLp hg (WithLp.toLp 2 (x, y))) (hasFDerivAt_inlLp x y)
  have hcomp' : HasFDerivAt (fun x' ↦ g x' y)
      ((innerSL ℝ (gradient (uncurryLp g) (WithLp.toLp 2 (x, y)))).comp inlCLM) x := hcomp
  refine hcomp'.congr_fderiv ?_
  ext v
  change ⟪gradient (uncurryLp g) (WithLp.toLp 2 (x, y)), WithLp.toLp 2 (v, 0)⟫_ℝ =
    ⟪(gradient (uncurryLp g) (WithLp.toLp 2 (x, y))).fst, v⟫_ℝ
  rw [WithLp.prod_inner_apply]
  simp

/-- Second-variable Fréchet derivative of a `C¹` bivariate function `g`, expressed via the second
coordinate of `gradient (uncurryLp g)`. -/
theorem hasFDerivAt_snd_of_contDiff {g : E₁ → E₂ → ℝ} (hg : ContDiff ℝ 1 (uncurryLp g))
    (x : E₁) (y : E₂) :
    HasFDerivAt (g x)
      (innerSL ℝ (gradient (uncurryLp g) (WithLp.toLp 2 (x, y))).snd) y := by
  have hcomp : HasFDerivAt ((uncurryLp g) ∘ inrLp (E₂ := E₂) x)
      ((innerSL ℝ (gradient (uncurryLp g) (WithLp.toLp 2 (x, y)))).comp inrCLM) y :=
    HasFDerivAt.comp y (hasFDerivAt_uncurryLp hg (WithLp.toLp 2 (x, y))) (hasFDerivAt_inrLp x y)
  have hcomp' : HasFDerivAt (g x)
      ((innerSL ℝ (gradient (uncurryLp g) (WithLp.toLp 2 (x, y)))).comp inrCLM) y := hcomp
  refine hcomp'.congr_fderiv ?_
  ext v
  change ⟪gradient (uncurryLp g) (WithLp.toLp 2 (x, y)), WithLp.toLp 2 (0, v)⟫_ℝ =
    ⟪(gradient (uncurryLp g) (WithLp.toLp 2 (x, y))).snd, v⟫_ℝ
  rw [WithLp.prod_inner_apply]
  simp

/-- `gradX g x y` agrees with the first component of `gradient (uncurryLp g) (x, y)`. -/
theorem gradX_eq_fst {g : E₁ → E₂ → ℝ} (hg : ContDiff ℝ 1 (uncurryLp g)) (x : E₁) (y : E₂) :
    gradX g x y = (gradient (uncurryLp g) (WithLp.toLp 2 (x, y))).fst := by
  have h1 : HasGradientAt (fun x' ↦ g x' y)
      (gradient (uncurryLp g) (WithLp.toLp 2 (x, y))).fst x :=
    (Optimization.hasGradientAt_iff_hasFDerivAt_innerSL).mpr (hasFDerivAt_fst_of_contDiff hg x y)
  rw [gradX_def]
  exact h1.gradient

/-- `gradY g x y` agrees with the second component of `gradient (uncurryLp g) (x, y)`. -/
theorem gradY_eq_snd {g : E₁ → E₂ → ℝ} (hg : ContDiff ℝ 1 (uncurryLp g)) (x : E₁) (y : E₂) :
    gradY g x y = (gradient (uncurryLp g) (WithLp.toLp 2 (x, y))).snd := by
  have h1 : HasGradientAt (g x)
      (gradient (uncurryLp g) (WithLp.toLp 2 (x, y))).snd y :=
    (Optimization.hasGradientAt_iff_hasFDerivAt_innerSL).mpr (hasFDerivAt_snd_of_contDiff hg x y)
  rw [gradY_def]
  exact h1.gradient

/-- Fréchet differentiability of `x' ↦ g x' y` with gradient `gradX g x y`. -/
theorem hasFDerivAt_gradX {g : E₁ → E₂ → ℝ} (hg : ContDiff ℝ 1 (uncurryLp g)) (x : E₁) (y : E₂) :
    HasFDerivAt (fun x' ↦ g x' y) (innerSL ℝ (gradX g x y)) x := by
  rw [gradX_eq_fst hg]
  exact hasFDerivAt_fst_of_contDiff hg x y

/-- Fréchet differentiability of `y' ↦ g x y'` with gradient `gradY g x y`. -/
theorem hasFDerivAt_gradY {g : E₁ → E₂ → ℝ} (hg : ContDiff ℝ 1 (uncurryLp g)) (x : E₁) (y : E₂) :
    HasFDerivAt (g x) (innerSL ℝ (gradY g x y)) y := by
  rw [gradY_eq_snd hg]
  exact hasFDerivAt_snd_of_contDiff hg x y

/-- Joint continuity of `(x, y) ↦ gradX g x y` on `WithLp 2 (E₁ × E₂)`. -/
theorem continuous_gradX_uncurry {g : E₁ → E₂ → ℝ} (hg : ContDiff ℝ 1 (uncurryLp g)) :
    Continuous (fun p : WithLp 2 (E₁ × E₂) ↦ gradX g p.fst p.snd) := by
  have heq : (fun p : WithLp 2 (E₁ × E₂) ↦ gradX g p.fst p.snd) =
      fun p ↦ (gradient (uncurryLp g) p).fst := by
    ext p
    exact gradX_eq_fst hg p.fst p.snd
  rw [heq]
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).continuous.fst.comp
    (continuous_gradient_uncurryLp hg)

/-- Joint continuity of `(x, y) ↦ gradY g x y` on `WithLp 2 (E₁ × E₂)`. -/
theorem continuous_gradY_uncurry {g : E₁ → E₂ → ℝ} (hg : ContDiff ℝ 1 (uncurryLp g)) :
    Continuous (fun p : WithLp 2 (E₁ × E₂) ↦ gradY g p.fst p.snd) := by
  have heq : (fun p : WithLp 2 (E₁ × E₂) ↦ gradY g p.fst p.snd) =
      fun p ↦ (gradient (uncurryLp g) p).snd := by
    ext p
    exact gradY_eq_snd hg p.fst p.snd
  rw [heq]
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).continuous.snd.comp
    (continuous_gradient_uncurryLp hg)

/-- Lipschitz bound on `gradX` inherited from the joint gradient Lipschitz bound. -/
theorem norm_gradX_sub_le {X : Set E₁} {Y : Set E₂} {g : E₁ → E₂ → ℝ} {L : ℝ}
    (hg : ContDiff ℝ 1 (uncurryLp g))
    (hlip : ∀ p ∈ prodSetLp X Y, ∀ q ∈ prodSetLp X Y,
      ‖gradient (uncurryLp g) p - gradient (uncurryLp g) q‖ ≤ L * ‖p - q‖)
    {x₁ x₂ : E₁} {y₁ y₂ : E₂} (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X) (hy₁ : y₁ ∈ Y) (hy₂ : y₂ ∈ Y) :
    ‖gradX g x₁ y₁ - gradX g x₂ y₂‖ ≤ L * ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖ := by
  rw [gradX_eq_fst hg, gradX_eq_fst hg]
  have hp : WithLp.toLp 2 (x₁, y₁) ∈ prodSetLp X Y := ⟨hx₁, hy₁⟩
  have hq : WithLp.toLp 2 (x₂, y₂) ∈ prodSetLp X Y := ⟨hx₂, hy₂⟩
  have hsub : (gradient (uncurryLp g) (WithLp.toLp 2 (x₁, y₁))).fst -
      (gradient (uncurryLp g) (WithLp.toLp 2 (x₂, y₂))).fst =
      (gradient (uncurryLp g) (WithLp.toLp 2 (x₁, y₁)) -
        gradient (uncurryLp g) (WithLp.toLp 2 (x₂, y₂))).fst := rfl
  rw [hsub]
  calc ‖(gradient (uncurryLp g) (WithLp.toLp 2 (x₁, y₁)) -
          gradient (uncurryLp g) (WithLp.toLp 2 (x₂, y₂))).fst‖
      ≤ ‖gradient (uncurryLp g) (WithLp.toLp 2 (x₁, y₁)) -
          gradient (uncurryLp g) (WithLp.toLp 2 (x₂, y₂))‖ := norm_fst_le_norm_lp _
    _ ≤ L * ‖WithLp.toLp 2 (x₁, y₁) - WithLp.toLp 2 (x₂, y₂)‖ := hlip _ hp _ hq
    _ = L * ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖ := rfl

/-- Lipschitz bound on `gradY` inherited from the joint gradient Lipschitz bound. -/
theorem norm_gradY_sub_le {X : Set E₁} {Y : Set E₂} {g : E₁ → E₂ → ℝ} {L : ℝ}
    (hg : ContDiff ℝ 1 (uncurryLp g))
    (hlip : ∀ p ∈ prodSetLp X Y, ∀ q ∈ prodSetLp X Y,
      ‖gradient (uncurryLp g) p - gradient (uncurryLp g) q‖ ≤ L * ‖p - q‖)
    {x₁ x₂ : E₁} {y₁ y₂ : E₂} (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X) (hy₁ : y₁ ∈ Y) (hy₂ : y₂ ∈ Y) :
    ‖gradY g x₁ y₁ - gradY g x₂ y₂‖ ≤ L * ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖ := by
  rw [gradY_eq_snd hg, gradY_eq_snd hg]
  have hp : WithLp.toLp 2 (x₁, y₁) ∈ prodSetLp X Y := ⟨hx₁, hy₁⟩
  have hq : WithLp.toLp 2 (x₂, y₂) ∈ prodSetLp X Y := ⟨hx₂, hy₂⟩
  have hsub : (gradient (uncurryLp g) (WithLp.toLp 2 (x₁, y₁))).snd -
      (gradient (uncurryLp g) (WithLp.toLp 2 (x₂, y₂))).snd =
      (gradient (uncurryLp g) (WithLp.toLp 2 (x₁, y₁)) -
        gradient (uncurryLp g) (WithLp.toLp 2 (x₂, y₂))).snd := rfl
  rw [hsub]
  calc ‖(gradient (uncurryLp g) (WithLp.toLp 2 (x₁, y₁)) -
          gradient (uncurryLp g) (WithLp.toLp 2 (x₂, y₂))).snd‖
      ≤ ‖gradient (uncurryLp g) (WithLp.toLp 2 (x₁, y₁)) -
          gradient (uncurryLp g) (WithLp.toLp 2 (x₂, y₂))‖ := norm_snd_le_norm_lp _
    _ ≤ L * ‖WithLp.toLp 2 (x₁, y₁) - WithLp.toLp 2 (x₂, y₂)‖ := hlip _ hp _ hq
    _ = L * ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖ := rfl

/-- Lipschitz bound on `gradX` with sum of coordinate norms. -/
theorem norm_gradX_sub_le_add {X : Set E₁} {Y : Set E₂} {g : E₁ → E₂ → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hg : ContDiff ℝ 1 (uncurryLp g))
    (hlip : ∀ p ∈ prodSetLp X Y, ∀ q ∈ prodSetLp X Y,
      ‖gradient (uncurryLp g) p - gradient (uncurryLp g) q‖ ≤ L * ‖p - q‖)
    {x₁ x₂ : E₁} {y₁ y₂ : E₂} (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X) (hy₁ : y₁ ∈ Y) (hy₂ : y₂ ∈ Y) :
    ‖gradX g x₁ y₁ - gradX g x₂ y₂‖ ≤ L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) :=
  (norm_gradX_sub_le hg hlip hx₁ hx₂ hy₁ hy₂).trans
    (mul_le_mul_of_nonneg_left (norm_toLp_prod_le _ _) hL)

/-- Lipschitz bound on `gradY` with fixed `x`. -/
theorem norm_gradY_sub_le_right {X : Set E₁} {Y : Set E₂} {g : E₁ → E₂ → ℝ} {L : ℝ}
    (hg : ContDiff ℝ 1 (uncurryLp g))
    (hlip : ∀ p ∈ prodSetLp X Y, ∀ q ∈ prodSetLp X Y,
      ‖gradient (uncurryLp g) p - gradient (uncurryLp g) q‖ ≤ L * ‖p - q‖)
    {x : E₁} {y₁ y₂ : E₂} (hx : x ∈ X) (hy₁ : y₁ ∈ Y) (hy₂ : y₂ ∈ Y) :
    ‖gradY g x y₁ - gradY g x y₂‖ ≤ L * ‖y₁ - y₂‖ := by
  have h := norm_gradY_sub_le hg hlip hx hx hy₁ hy₂
  have hnorm : ‖WithLp.toLp 2 (x - x, y₁ - y₂)‖ = ‖y₁ - y₂‖ := by
    have hsq : ‖WithLp.toLp 2 (x - x, y₁ - y₂)‖ ^ 2 = ‖y₁ - y₂‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp
    nlinarith [norm_nonneg (WithLp.toLp 2 (x - x, y₁ - y₂)), norm_nonneg (y₁ - y₂)]
  rwa [hnorm] at h

/-- Lipschitz bound on `gradY` with fixed `y`. -/
theorem norm_gradY_sub_le_left {X : Set E₁} {Y : Set E₂} {g : E₁ → E₂ → ℝ} {L : ℝ}
    (hg : ContDiff ℝ 1 (uncurryLp g))
    (hlip : ∀ p ∈ prodSetLp X Y, ∀ q ∈ prodSetLp X Y,
      ‖gradient (uncurryLp g) p - gradient (uncurryLp g) q‖ ≤ L * ‖p - q‖)
    {x₁ x₂ : E₁} {y : E₂} (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X) (hy : y ∈ Y) :
    ‖gradY g x₁ y - gradY g x₂ y‖ ≤ L * ‖x₁ - x₂‖ := by
  have h := norm_gradY_sub_le hg hlip hx₁ hx₂ hy hy
  have hnorm : ‖WithLp.toLp 2 (x₁ - x₂, y - y)‖ = ‖x₁ - x₂‖ := by
    have hsq : ‖WithLp.toLp 2 (x₁ - x₂, y - y)‖ ^ 2 = ‖x₁ - x₂‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp
    nlinarith [norm_nonneg (WithLp.toLp 2 (x₁ - x₂, y - y)), norm_nonneg (x₁ - x₂)]
  rwa [hnorm] at h

/-- Partial Fréchet derivative of `regPsi` with respect to `x`. -/
theorem hasFDerivAt_regPsi_x {F f : E₁ → E₂ → ℝ} (hF : ContDiff ℝ 1 (uncurryLp F))
    (hf : ContDiff ℝ 1 (uncurryLp f)) (ρ σ : ℝ) (x : E₁) (y z : E₂) :
    HasFDerivAt (fun x' ↦ regPsi F f ρ σ x' y z)
      (innerSL ℝ (gradX F x y - ρ • gradX f x y + ρ • gradX f x z)) x := by
  have h1 := hasFDerivAt_gradX hF x y
  have h2 : HasFDerivAt (fun x' ↦ ρ * (f x' y - f x' z))
      (ρ • (innerSL ℝ (gradX f x y) - innerSL ℝ (gradX f x z))) x :=
    ((hasFDerivAt_gradX hf x y).sub (hasFDerivAt_gradX hf x z)).const_mul ρ
  have hc1 : HasFDerivAt (fun _ : E₁ ↦ (σ / 2) * ‖z‖ ^ 2) (0 : E₁ →L[ℝ] ℝ) x :=
    hasFDerivAt_const ((σ / 2) * ‖z‖ ^ 2) x
  have hc2 : HasFDerivAt (fun _ : E₁ ↦ σ * inner ℝ y z) (0 : E₁ →L[ℝ] ℝ) x :=
    hasFDerivAt_const (σ * inner ℝ y z) x
  have h3 : HasFDerivAt (fun x' ↦ regPsi F f ρ σ x' y z)
      (innerSL ℝ (gradX F x y) - ρ • (innerSL ℝ (gradX f x y) - innerSL ℝ (gradX f x z)) +
        (0 : E₁ →L[ℝ] ℝ) - (0 : E₁ →L[ℝ] ℝ)) x :=
    ((h1.sub h2).add hc1).sub hc2
  refine h3.congr_fderiv ?_
  ext v
  simp only [sub_apply, add_apply, smul_apply, zero_apply, innerSL_apply_apply,
    inner_add_left, inner_sub_left, real_inner_smul_left, smul_eq_mul]
  ring

/-- Partial Fréchet derivative of `regPsi` with respect to `y`. -/
theorem hasFDerivAt_regPsi_y {F f : E₁ → E₂ → ℝ} (hF : ContDiff ℝ 1 (uncurryLp F))
    (hf : ContDiff ℝ 1 (uncurryLp f)) (ρ σ : ℝ) (x : E₁) (y z : E₂) :
    HasFDerivAt (fun y' ↦ regPsi F f ρ σ x y' z)
      (innerSL ℝ (gradY F x y - ρ • gradY f x y - σ • z)) y := by
  have h1 := hasFDerivAt_gradY hF x y
  have hcz : HasFDerivAt (fun _ : E₂ ↦ f x z) (0 : E₂ →L[ℝ] ℝ) y :=
    hasFDerivAt_const (f x z) y
  have h2 : HasFDerivAt (fun y' ↦ ρ * (f x y' - f x z))
      (ρ • (innerSL ℝ (gradY f x y) - (0 : E₂ →L[ℝ] ℝ))) y :=
    ((hasFDerivAt_gradY hf x y).sub hcz).const_mul ρ
  have h3 : HasFDerivAt (fun y' : E₂ ↦ σ * inner ℝ y' z) (σ • innerSL ℝ z) y := by
    have hi : HasFDerivAt (fun y' : E₂ ↦ inner ℝ y' z) (innerSL ℝ z) y := by
      have h0 : HasFDerivAt (fun y' : E₂ ↦ inner ℝ z y') (innerSL ℝ z) y :=
        (innerSL ℝ z).hasFDerivAt
      exact h0.congr_of_eventuallyEq (Eventually.of_forall fun y' ↦ real_inner_comm z y')
    exact hi.const_mul σ
  have hc : HasFDerivAt (fun _ : E₂ ↦ (σ / 2) * ‖z‖ ^ 2) (0 : E₂ →L[ℝ] ℝ) y :=
    hasFDerivAt_const ((σ / 2) * ‖z‖ ^ 2) y
  have h4 : HasFDerivAt (fun y' ↦ regPsi F f ρ σ x y' z)
      (innerSL ℝ (gradY F x y) - ρ • (innerSL ℝ (gradY f x y) - (0 : E₂ →L[ℝ] ℝ)) +
        (0 : E₂ →L[ℝ] ℝ) - σ • innerSL ℝ z) y :=
    ((h1.sub h2).add hc).sub h3
  refine h4.congr_fderiv ?_
  ext v
  simp only [sub_apply, add_apply, smul_apply, zero_apply, innerSL_apply_apply,
    inner_sub_left, real_inner_smul_left, smul_eq_mul]
  ring

/-- Partial Fréchet derivative of `regPsi` with respect to `z`. -/
theorem hasFDerivAt_regPsi_z {F f : E₁ → E₂ → ℝ} (hf : ContDiff ℝ 1 (uncurryLp f))
    (ρ σ : ℝ) (x : E₁) (y z : E₂) :
    HasFDerivAt (fun z' ↦ regPsi F f ρ σ x y z')
      (innerSL ℝ (ρ • gradY f x z + σ • (z - y))) z := by
  have hcy : HasFDerivAt (fun _ : E₂ ↦ f x y) (0 : E₂ →L[ℝ] ℝ) z :=
    hasFDerivAt_const (f x y) z
  have h1 : HasFDerivAt (fun z' ↦ ρ * (f x y - f x z'))
      (ρ • ((0 : E₂ →L[ℝ] ℝ) - innerSL ℝ (gradY f x z))) z :=
    (hcy.sub (hasFDerivAt_gradY hf x z)).const_mul ρ
  have hnorm : HasFDerivAt (fun z' : E₂ ↦ (σ / 2) * ‖z'‖ ^ 2) (innerSL ℝ (σ • z)) z := by
    have hsq := ((hasStrictFDerivAt_norm_sq z).hasFDerivAt).const_mul (σ / 2)
    refine hsq.congr_fderiv ?_
    ext v
    simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left, nsmul_eq_mul, smul_eq_mul]
    ring
  have hlin : HasFDerivAt (fun z' : E₂ ↦ σ * inner ℝ y z') (σ • innerSL ℝ y) z :=
    ((innerSL ℝ y).hasFDerivAt (x := z)).const_mul σ
  have hc : HasFDerivAt (fun _ : E₂ ↦ F x y) (0 : E₂ →L[ℝ] ℝ) z := hasFDerivAt_const (F x y) z
  have htot : HasFDerivAt (fun z' ↦ regPsi F f ρ σ x y z')
      ((0 : E₂ →L[ℝ] ℝ) - ρ • ((0 : E₂ →L[ℝ] ℝ) - innerSL ℝ (gradY f x z)) +
        innerSL ℝ (σ • z) - σ • innerSL ℝ y) z :=
    ((hc.sub h1).add hnorm).sub hlin
  refine htot.congr_fderiv ?_
  ext v
  simp only [sub_apply, add_apply, smul_apply, zero_apply, innerSL_apply_apply,
    inner_add_left, inner_sub_left, real_inner_smul_left, smul_eq_mul]
  ring

end CalculusHelpers

end Papers.arxiv_2509_26240
