module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenyi Li, Zichen Wang, Yifan Bai, Yunxi
   Duan, Yuqing Gao, Pengfei Hao, Zaiwen Wen, "Formalization of Algorithms for Optimization with
   Block Structures", arXiv:2503.18806, https://arxiv.org/abs/2503.18806. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_18806.Subdifferential
public import PaperLib.Optimization.ADMM.Basic
public import PaperLib.Optimization.FirstOrder.BregmanIteration

import PaperLib.Optimization.VariationalAnalysis.LojasiewiczExponent
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Alternating Direction Method of Multipliers (ADMM)

This module formalizes Section 5 of *Formalization of Algorithms for Optimization with Block
Structures* (`arXiv:2503.18806`), defining the composite constrained convex optimization problem,
the augmented Lagrangian, the ADMM iterative scheme, convex KKT optimality conditions, existence
of KKT pairs via Hahn–Banach separation on the constraint subspace, descent of the Lyapunov
error potential `ADMM.phi` for all `0 < τ < (1 + √5) / 2`, global convergence under injective
constraint maps, and an explicit nonsmooth coupled joint non-vacuity witness under standard Lean
axioms.

## Main Definitions

- `Papers.arxiv_2503_18806.OptProblem`, `OptProblem.augmentedLagrangian`
- `Papers.arxiv_2503_18806.ADMM`, `ConvexKKT`
- `Papers.arxiv_2503_18806.ADMM.e₁`, `ADMM.e₂`, `ADMM.ey`, `ADMM.u`, `ADMM.v`,
  `ADMM.psi`, `ADMM.phi`

## Main Results

- `Papers.arxiv_2503_18806.mem_hilbertSubdiff_iff_mem_limitingSubdiff_of_convex`
- `Papers.arxiv_2503_18806.OptProblem.exists_convexKKT`
- `Papers.arxiv_2503_18806.ADMM.u_mem_hilbertSubdiff`, `ADMM.v_mem_hilbertSubdiff`,
  `ADMM.phi_isDescending`
- `Papers.arxiv_2503_18806.admm_convergence`
- `Papers.arxiv_2503_18806.exists_nontrivial_admm_example`
-/

public section

namespace Papers.arxiv_2503_18806

open Filter Set
open scoped InnerProductSpace RealInnerProductSpace Topology

/-! ### Composite Optimization Problem and Augmented Lagrangian -/

/-- Two-block constrained convex optimization problem
`min {f₁ x₁ + f₂ x₂ | A₁ x₁ + A₂ x₂ = b}` on finite-dimensional real inner product spaces. -/
structure OptProblem (E₁ E₂ F : Type*) [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [FiniteDimensional ℝ E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    [FiniteDimensional ℝ E₂] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] where
  /-- First block objective function. -/
  f₁ : E₁ → ℝ
  /-- Second block objective function. -/
  f₂ : E₂ → ℝ
  /-- First linear constraint operator. -/
  A₁ : E₁ →L[ℝ] F
  /-- Second linear constraint operator. -/
  A₂ : E₂ →L[ℝ] F
  /-- Right-hand side vector in the coupling constraint `A₁ x₁ + A₂ x₂ = b`. -/
  b : F
  /-- Lower semicontinuity of `f₁`. -/
  lscf₁ : LowerSemicontinuous f₁
  /-- Lower semicontinuity of `f₂`. -/
  lscf₂ : LowerSemicontinuous f₂
  /-- Global convexity of `f₁`. -/
  cf₁ : ConvexOn ℝ Set.univ f₁
  /-- Global convexity of `f₂`. -/
  cf₂ : ConvexOn ℝ Set.univ f₂
  /-- Existence of a constrained minimizer on `{p | A₁ p.1 + A₂ p.2 = b}`. -/
  nonempty : ∃ x₁ x₂, A₁ x₁ + A₂ x₂ = b ∧
    IsMinOn (fun p : E₁ × E₂ ↦ f₁ p.1 + f₂ p.2)
      {p : E₁ × E₂ | A₁ p.1 + A₂ p.2 = b} (x₁, x₂)

section Problem

variable {E₁ E₂ F : Type*}
variable [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
variable [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Augmented Lagrangian of `opt : OptProblem E₁ E₂ F` with penalty parameter `ρ`. -/
noncomputable def OptProblem.augmentedLagrangian (opt : OptProblem E₁ E₂ F) (ρ : ℝ)
    (x₁ : E₁) (x₂ : E₂) (y : F) : ℝ :=
  opt.f₁ x₁ + opt.f₂ x₂ + ⟪y, opt.A₁ x₁ + opt.A₂ x₂ - opt.b⟫_ℝ +
    ρ / 2 * ‖opt.A₁ x₁ + opt.A₂ x₂ - opt.b‖ ^ 2

/-- Definitional unfolding of `OptProblem.augmentedLagrangian`. -/
theorem OptProblem.augmentedLagrangian_def (opt : OptProblem E₁ E₂ F) (ρ : ℝ) :
    opt.augmentedLagrangian ρ = fun x₁ x₂ y ↦
      opt.f₁ x₁ + opt.f₂ x₂ + ⟪y, opt.A₁ x₁ + opt.A₂ x₂ - opt.b⟫_ℝ +
        ρ / 2 * ‖opt.A₁ x₁ + opt.A₂ x₂ - opt.b‖ ^ 2 := by rfl

/-- Evaluation formula for `OptProblem.augmentedLagrangian`. -/
@[simp]
theorem OptProblem.augmentedLagrangian_apply (opt : OptProblem E₁ E₂ F) (ρ : ℝ)
    (x₁ : E₁) (x₂ : E₂) (y : F) :
    opt.augmentedLagrangian ρ x₁ x₂ y =
      opt.f₁ x₁ + opt.f₂ x₂ + ⟪y, opt.A₁ x₁ + opt.A₂ x₂ - opt.b⟫_ℝ +
        ρ / 2 * ‖opt.A₁ x₁ + opt.A₂ x₂ - opt.b‖ ^ 2 := by rfl

/-- Canonical bridge between `OptProblem.augmentedLagrangian` and
`_root_.ADMM.admmAugLagrangian`. -/
theorem OptProblem.coe_augmentedLagrangian_eq_admmAugLagrangian (opt : OptProblem E₁ E₂ F)
    (ρ : ℝ) (x₁ : E₁) (x₂ : E₂) (y : F) :
    (opt.augmentedLagrangian ρ x₁ x₂ y : EReal) =
      _root_.ADMM.admmAugLagrangian (fun u ↦ (opt.f₁ u : EReal)) (fun v ↦ (opt.f₂ v : EReal))
        opt.A₁ opt.A₂ opt.b ρ x₁ x₂ y := by
  rw [OptProblem.augmentedLagrangian_apply, _root_.ADMM.admmAugLagrangian_eq]
  simp only [← EReal.coe_add, add_assoc]

end Problem

/-! ### Alternating Direction Method of Multipliers Update Scheme -/

/-- Two-block Alternating Direction Method of Multipliers (ADMM) iteration scheme on
`OptProblem E₁ E₂ F` with unique subproblem minimizers and dual step size
`0 < τ < (1 + √5) / 2`. -/
structure ADMM (E₁ E₂ F : Type*) [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [FiniteDimensional ℝ E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    [FiniteDimensional ℝ E₂] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] extends OptProblem E₁ E₂ F where
  /-- Primal iterate sequence for the first block. -/
  x₁ : ℕ → E₁
  /-- Primal iterate sequence for the second block. -/
  x₂ : ℕ → E₂
  /-- Dual multiplier iterate sequence. -/
  y : ℕ → F
  /-- Augmented Lagrangian penalty parameter. -/
  ρ : ℝ
  /-- Dual step size parameter. -/
  τ : ℝ
  /-- Positivity of the penalty parameter `ρ`. -/
  hrho : 0 < ρ
  /-- Golden-ratio step-size range `0 < τ < (1 + √5) / 2`. -/
  htau : 0 < τ ∧ τ < (1 + Real.sqrt 5) / 2
  /-- Optimality of `x₁ (k + 1)` for the first augmented-Lagrangian subproblem. -/
  iterx₁ : ∀ k, IsMinOn (fun u ↦ toOptProblem.augmentedLagrangian ρ u (x₂ k) (y k))
    Set.univ (x₁ (k + 1))
  /-- Uniqueness of the first-block subproblem minimizer `x₁ (k + 1)`. -/
  uiterx₁ : ∀ k u, IsMinOn (fun u' ↦ toOptProblem.augmentedLagrangian ρ u' (x₂ k) (y k))
    Set.univ u → u = x₁ (k + 1)
  /-- Optimality of `x₂ (k + 1)` for the second augmented-Lagrangian subproblem. -/
  iterx₂ : ∀ k, IsMinOn (fun v ↦ toOptProblem.augmentedLagrangian ρ (x₁ (k + 1)) v (y k))
    Set.univ (x₂ (k + 1))
  /-- Uniqueness of the second-block subproblem minimizer `x₂ (k + 1)`. -/
  uiterx₂ : ∀ k v, IsMinOn (fun v' ↦ toOptProblem.augmentedLagrangian ρ (x₁ (k + 1)) v' (y k))
    Set.univ v → v = x₂ (k + 1)
  /-- Dual multiplier update `y (k + 1) = y k + (τ * ρ) • (A₁ (x₁ (k + 1)) + A₂ (x₂ (k + 1)) - b)`.
  -/
  itery : ∀ k, y (k + 1) = y k + (τ * ρ) • (A₁ (x₁ (k + 1)) + A₂ (x₂ (k + 1)) - b)

section SchemeBridge

variable {E₁ E₂ F : Type*}
variable [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
variable [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Every `x₁`-update of `alg : ADMM E₁ E₂ F` satisfies `_root_.ADMM.IsAdmmXMin`. -/
theorem ADMM.iterx₁_isAdmmXMin (alg : ADMM E₁ E₂ F) (k : ℕ) :
    _root_.ADMM.IsAdmmXMin alg.f₁ alg.A₁ alg.A₂ alg.b alg.ρ
      (alg.x₂ k) (alg.y k) (alg.x₁ (k + 1)) := by
  rw [_root_.ADMM.isAdmmXMin_iff]
  intro u
  have hmin := (isMinOn_univ_iff.mp (alg.iterx₁ k)) u
  simp only [OptProblem.augmentedLagrangian_apply] at hmin
  have hsp : ∀ w : E₁, ⟪alg.y k, alg.A₁ w + alg.A₂ (alg.x₂ k) - alg.b⟫_ℝ =
      ⟪alg.y k, alg.A₁ w⟫_ℝ + ⟪alg.y k, alg.A₂ (alg.x₂ k) - alg.b⟫_ℝ := fun w ↦ by
    rw [show alg.A₁ w + alg.A₂ (alg.x₂ k) - alg.b =
      alg.A₁ w + (alg.A₂ (alg.x₂ k) - alg.b) by abel, inner_add_right]
  rw [hsp (alg.x₁ (k + 1)), hsp u] at hmin; linarith

/-- Every `x₂`-update of `alg : ADMM E₁ E₂ F` satisfies `_root_.ADMM.IsAdmmXMin` for the
second block. -/
theorem ADMM.iterx₂_isAdmmXMin (alg : ADMM E₁ E₂ F) (k : ℕ) :
    _root_.ADMM.IsAdmmXMin alg.f₂ alg.A₂ alg.A₁ alg.b alg.ρ
      (alg.x₁ (k + 1)) (alg.y k) (alg.x₂ (k + 1)) := by
  rw [_root_.ADMM.isAdmmXMin_iff]
  intro v
  have hmin := (isMinOn_univ_iff.mp (alg.iterx₂ k)) v
  simp only [OptProblem.augmentedLagrangian_apply] at hmin
  have hsp : ∀ w : E₂, ⟪alg.y k, alg.A₁ (alg.x₁ (k + 1)) + alg.A₂ w - alg.b⟫_ℝ =
      ⟪alg.y k, alg.A₂ w⟫_ℝ + ⟪alg.y k, alg.A₁ (alg.x₁ (k + 1)) - alg.b⟫_ℝ := fun w ↦ by
    rw [show alg.A₁ (alg.x₁ (k + 1)) + alg.A₂ w - alg.b =
      alg.A₂ w + (alg.A₁ (alg.x₁ (k + 1)) - alg.b) by abel, inner_add_right]
  rw [hsp (alg.x₂ (k + 1)), hsp v] at hmin
  rw [add_comm (alg.A₂ (alg.x₂ (k + 1))) _, add_comm (alg.A₂ v) _]; linarith

/-- Every dual update of `alg : ADMM E₁ E₂ F` coincides with `_root_.ADMM.admmDualUpdate`. -/
theorem ADMM.itery_eq_admmDualUpdate (alg : ADMM E₁ E₂ F) (k : ℕ) :
    alg.y (k + 1) = _root_.ADMM.admmDualUpdate alg.A₁ alg.A₂ alg.b (alg.τ * alg.ρ)
      (alg.x₁ (k + 1)) (alg.x₂ (k + 1)) (alg.y k) := by
  rw [_root_.ADMM.admmDualUpdate_def]; exact alg.itery k

end SchemeBridge

/-! ### Convex KKT Conditions, Subdifferential Bridge, and KKT Existence -/

/-- Karush–Kuhn–Tucker optimality conditions for `opt : OptProblem E₁ E₂ F`. -/
structure ConvexKKT {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [FiniteDimensional ℝ E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    [FiniteDimensional ℝ E₂] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (x₁ : E₁) (x₂ : E₂) (y : F) (opt : OptProblem E₁ E₂ F) : Prop where
  /-- First-block dual inclusion `-(A₁* y) ∈ ∂f₁(x₁)`. -/
  subgrad₁ : -(ContinuousLinearMap.adjoint opt.A₁) y ∈ Optimization.hilbertSubdiff opt.f₁ x₁
  /-- Second-block dual inclusion `-(A₂* y) ∈ ∂f₂(x₂)`. -/
  subgrad₂ : -(ContinuousLinearMap.adjoint opt.A₂) y ∈ Optimization.hilbertSubdiff opt.f₂ x₂
  /-- Primal feasibility `A₁ x₁ + A₂ x₂ = b`. -/
  eq : opt.A₁ x₁ + opt.A₂ x₂ = opt.b

private lemma convex_epigraph_coe_real {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    Convex ℝ {p : E × ℝ | (f p.1 : EReal) ≤ (p.2 : EReal)} := by
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq, EReal.coe_le_coe_iff, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_add, Prod.snd_add, smul_eq_mul] at hp hq ⊢
  calc f (a • p.1 + b • q.1)
      ≤ a • f p.1 + b • f q.1 := hf.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
    _ ≤ a * p.2 + b * q.2 :=
      add_le_add (mul_le_mul_of_nonneg_left hp ha) (mul_le_mul_of_nonneg_left hq hb)

/-- On a real Hilbert space, for a finite-valued convex function `f : E → ℝ`, the convex
subdifferential `Optimization.hilbertSubdiff f x` coincides with `limitingSubdiff f x`. -/
theorem mem_hilbertSubdiff_iff_mem_limitingSubdiff_of_convex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {x u : E} :
    u ∈ Optimization.hilbertSubdiff f x ↔ u ∈ limitingSubdiff f x := by
  rw [Optimization.hilbertSubdiff_def, mem_limitingSubdiff_iff_toDual,
    VariationalAnalysis.toDual_mem_limitingSubdiff_iff_mem_subdifferential
      (convex_epigraph_coe_real hf)]

section KKTExistence

variable {E₁ E₂ F : Type*}
variable [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
variable [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Every `opt : OptProblem E₁ E₂ F` admits a convex KKT triple `(x₁, x₂, y)` via
finite-dimensional Hahn–Banach separation on the range of `A₁.coprod A₂`. -/
theorem OptProblem.exists_convexKKT (opt : OptProblem E₁ E₂ F) :
    ∃ x₁ x₂ y, ConvexKKT x₁ x₂ y opt := by
  obtain ⟨x₁Star, x₂Star, hfeas, hmin⟩ := opt.nonempty
  let M : E₁ × E₂ →ₗ[ℝ] F := opt.A₁.toLinearMap.coprod opt.A₂.toLinearMap
  let L : Submodule ℝ F := LinearMap.range M
  let B := Module.Basis.ofVectorSpace ℝ L
  choose pre hpre using fun i : Module.Basis.ofVectorSpaceIndex ℝ L ↦
    LinearMap.mem_range.mp (B i).2
  let s : L →ₗ[ℝ] E₁ × E₂ := B.constr ℝ pre
  have hs_sec : ∀ v : L, opt.A₁ (s v).1 + opt.A₂ (s v).2 = (v : F) := fun v ↦ by
    have hcomp : M.comp s = L.subtype := B.ext fun i ↦ by
      simp only [LinearMap.comp_apply, s, Module.Basis.constr_basis, Submodule.coe_subtype]
      exact hpre i
    simpa [M, LinearMap.comp_apply] using LinearMap.congr_fun hcomp v
  have hs_cont : Continuous s := s.continuous_of_finiteDimensional
  have hf₁_cont : Continuous opt.f₁ := continuousOn_univ.mp (opt.cf₁.continuousOn isOpen_univ)
  have hf₂_cont : Continuous opt.f₂ := continuousOn_univ.mp (opt.cf₂.continuousOn isOpen_univ)
  let K : Set (L × ℝ) :=
    {p | ∃ u₁ u₂, opt.A₁ u₁ + opt.A₂ u₂ - opt.b = (p.1 : F) ∧ opt.f₁ u₁ + opt.f₂ u₂ < p.2}
  have hK_conv : Convex ℝ K := by
    rintro ⟨v₁, t₁⟩ ⟨u₁, u₂, huv₁, hlt₁⟩ ⟨w₁, w₂⟩ ⟨z₁, z₂, hwz₂, hlt₂⟩ a b ha hb hab
    refine ⟨a • u₁ + b • z₁, a • u₂ + b • z₂, ?_, ?_⟩
    · have huv₁' : (v₁ : F) = opt.A₁ u₁ + opt.A₂ u₂ - opt.b := huv₁.symm
      have hwz₂' : (w₁ : F) = opt.A₁ z₁ + opt.A₂ z₂ - opt.b := hwz₂.symm
      have hb_eq : opt.b = a • opt.b + b • opt.b := by rw [← add_smul, hab, one_smul]
      simp only [Prod.fst_add, Prod.smul_fst, SetLike.val_smul, Submodule.coe_add, huv₁', hwz₂']
      calc opt.A₁ (a • u₁ + b • z₁) + opt.A₂ (a • u₂ + b • z₂) - opt.b
          = (a • opt.A₁ u₁ + b • opt.A₁ z₁) + (a • opt.A₂ u₂ + b • opt.A₂ z₂) -
              (a • opt.b + b • opt.b) := by
            conv_lhs => rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul, hb_eq]
        _ = a • (opt.A₁ u₁ + opt.A₂ u₂ - opt.b) + b • (opt.A₁ z₁ + opt.A₂ z₂ - opt.b) := by
            simp only [smul_sub, smul_add]; abel
    · have hc₁ := opt.cf₁.2 (Set.mem_univ u₁) (Set.mem_univ z₁) ha hb hab
      have hc₂ := opt.cf₂.2 (Set.mem_univ u₂) (Set.mem_univ z₂) ha hb hab
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hc₁ hc₂ hlt₁ hlt₂ ⊢
      by_cases ha0 : a = 0
      · have hb1 : b = 1 := by linarith
        subst ha0 hb1; linarith
      · have hlt_a := mul_lt_mul_of_pos_left hlt₁ (lt_of_le_of_ne ha (Ne.symm ha0))
        have hle_b := mul_le_mul_of_nonneg_left hlt₂.le hb
        linarith
  have hK_open : IsOpen K := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨v₀, t₀⟩ ⟨u₁, u₂, huv₀, hlt₀⟩
    let g : L × ℝ → ℝ := fun p ↦
      p.2 - (opt.f₁ (u₁ + (s (p.1 - v₀)).1) + opt.f₂ (u₂ + (s (p.1 - v₀)).2))
    have hg_cont : Continuous g := continuous_snd.sub
      ((hf₁_cont.comp (continuous_const.add
        (continuous_fst.comp (hs_cont.comp (continuous_fst.sub continuous_const))))).add
      (hf₂_cont.comp (continuous_const.add
        (continuous_snd.comp (hs_cont.comp (continuous_fst.sub continuous_const))))))
    have hg_pos : (0 : ℝ) < g (v₀, t₀) := by
      simp only [g, sub_self, map_zero, Prod.fst_zero, Prod.snd_zero, add_zero]; linarith
    refine Filter.mem_of_superset ((isOpen_Ioi.preimage hg_cont).mem_nhds hg_pos) ?_
    rintro ⟨v, t⟩ hvt
    refine ⟨u₁ + (s (v - v₀)).1, u₂ + (s (v - v₀)).2, ?_, ?_⟩
    · simp only [map_add]
      rw [show (opt.A₁ u₁ + opt.A₁ (s (v - v₀)).1) + (opt.A₂ u₂ + opt.A₂ (s (v - v₀)).2) -
          opt.b = (opt.A₁ u₁ + opt.A₂ u₂ - opt.b) +
            (opt.A₁ (s (v - v₀)).1 + opt.A₂ (s (v - v₀)).2) by abel,
        huv₀, hs_sec (v - v₀), Submodule.coe_sub]; abel
    · simp only [Set.mem_preimage, Set.mem_Ioi, g] at hvt; linarith
  let p₀ : L × ℝ := (0, opt.f₁ x₁Star + opt.f₂ x₂Star)
  have hp₀ : p₀ ∉ K := by
    rintro ⟨u₁, u₂, hu, hlt⟩
    have hu' : (u₁, u₂) ∈ {p : E₁ × E₂ | opt.A₁ p.1 + opt.A₂ p.2 = opt.b} := by
      simpa only [Set.mem_ofPred_eq, p₀, ZeroMemClass.coe_zero, sub_eq_zero] using hu
    have hle : opt.f₁ x₁Star + opt.f₂ x₂Star ≤ opt.f₁ u₁ + opt.f₂ u₂ := hmin hu'
    exact absurd hlt (not_lt_of_ge hle)
  obtain ⟨φ, hφ⟩ := geometric_hahn_banach_open_point hK_conv hK_open hp₀
  have hφ_one : φ (0, 1) < 0 := by
    have hsep := hφ ((0 : L), opt.f₁ x₁Star + opt.f₂ x₂Star + 1)
      ⟨x₁Star, x₂Star, by simp [hfeas], by linarith⟩
    rw [show ((0 : L), opt.f₁ x₁Star + opt.f₂ x₂Star + 1) = p₀ + (0, 1) by ext <;> simp [p₀],
      map_add] at hsep
    linarith
  let c : ℝ := -φ (0, 1)
  have hc : 0 < c := neg_pos.mpr hφ_one
  let φ₁ : StrongDual ℝ L := φ.comp ((ContinuousLinearMap.id ℝ L).prod 0)
  have hφ_split : ∀ (v : L) (t : ℝ), φ (v, t) = φ₁ v - c * t := fun v t ↦ by
    have hvt : (v, t) = ((ContinuousLinearMap.id ℝ L).prod 0) v + t • ((0 : L), (1 : ℝ)) := by
      ext <;> simp
    conv_lhs => rw [hvt]
    rw [map_add, map_smul, smul_eq_mul]
    simp only [φ₁, ContinuousLinearMap.comp_apply, c]; ring
  have h_memL : ∀ u₁ u₂, opt.A₁ u₁ + opt.A₂ u₂ - opt.b ∈ L := fun u₁ u₂ ↦
    ⟨(u₁ - x₁Star, u₂ - x₂Star), by
      rw [← hfeas]; simp only [M, LinearMap.coprod_apply, ContinuousLinearMap.coe_coe, map_sub]
      abel⟩
  have h_ineq : ∀ u₁ u₂,
      opt.f₁ x₁Star + opt.f₂ x₂Star + c⁻¹ * φ₁ ⟨opt.A₁ u₁ + opt.A₂ u₂ - opt.b, h_memL u₁ u₂⟩ ≤
      opt.f₁ u₁ + opt.f₂ u₂ := fun u₁ u₂ ↦ by
    let vL : L := ⟨opt.A₁ u₁ + opt.A₂ u₂ - opt.b, h_memL u₁ u₂⟩
    have hle : φ₁ vL - c * (opt.f₁ u₁ + opt.f₂ u₂) ≤
        -c * (opt.f₁ x₁Star + opt.f₂ x₂Star) := by
      by_contra hgt; push Not at hgt
      let ε : ℝ := (φ₁ vL - c * (opt.f₁ u₁ + opt.f₂ u₂) +
        c * (opt.f₁ x₁Star + opt.f₂ x₂Star)) / (2 * c)
      have hε : 0 < ε := div_pos (by linarith) (by positivity)
      have hsep := hφ (vL, opt.f₁ u₁ + opt.f₂ u₂ + ε) ⟨u₁, u₂, rfl, by linarith⟩
      rw [hφ_split vL _, hφ_split 0 _] at hsep
      simp only [map_zero, zero_sub] at hsep
      have hcε : c * ε = (φ₁ vL - c * (opt.f₁ u₁ + opt.f₂ u₂) +
          c * (opt.f₁ x₁Star + opt.f₂ x₂Star)) / 2 := by dsimp only [ε]; field_simp [hc.ne']
      linarith
    have hmul : c * (opt.f₁ x₁Star + opt.f₂ x₂Star + c⁻¹ * φ₁ vL) ≤
        c * (opt.f₁ u₁ + opt.f₂ u₂) := by
      have hcc : c * (c⁻¹ * φ₁ vL) = φ₁ vL := by field_simp [hc.ne']
      linarith
    exact (mul_le_mul_iff_of_pos_left hc).1 hmul
  have : CompleteSpace L := FiniteDimensional.completeSpace ℝ L
  let y₀ : L := (InnerProductSpace.toDual ℝ L).symm (-(c⁻¹ • φ₁))
  have hy_pair : ∀ (v : F) (hv : v ∈ L), ⟪(y₀ : F), v⟫_ℝ = -(c⁻¹ * φ₁ ⟨v, hv⟩) := fun v hv ↦ by
    change ⟪y₀, (⟨v, hv⟩ : L)⟫_ℝ = _
    rw [← InnerProductSpace.toDual_apply_apply, (InnerProductSpace.toDual ℝ L).apply_symm_apply]
    simp
  refine ⟨x₁Star, x₂Star, (y₀ : F), ⟨?_, ?_, hfeas⟩⟩
  · rw [Optimization.mem_hilbertSubdiff_iff]; intro u₁
    have hu := h_ineq u₁ x₂Star
    have heq : opt.A₁ (u₁ - x₁Star) = opt.A₁ u₁ + opt.A₂ x₂Star - opt.b := by
      rw [← hfeas, map_sub]; abel
    have hL : opt.A₁ (u₁ - x₁Star) ∈ L := heq ▸ h_memL u₁ x₂Star
    have hy₀ := hy_pair _ hL
    have hcoe : (⟨opt.A₁ (u₁ - x₁Star), hL⟩ : L) =
        ⟨opt.A₁ u₁ + opt.A₂ x₂Star - opt.b, h_memL u₁ x₂Star⟩ := by
      apply Subtype.ext; exact heq
    rw [hcoe] at hy₀
    rw [inner_neg_left, ContinuousLinearMap.adjoint_inner_left, hy₀]; linarith
  · rw [Optimization.mem_hilbertSubdiff_iff]; intro u₂
    have hu := h_ineq x₁Star u₂
    have heq : opt.A₂ (u₂ - x₂Star) = opt.A₁ x₁Star + opt.A₂ u₂ - opt.b := by
      rw [← hfeas, map_sub]; abel
    have hL : opt.A₂ (u₂ - x₂Star) ∈ L := heq ▸ h_memL x₁Star u₂
    have hy₀ := hy_pair _ hL
    have hcoe : (⟨opt.A₂ (u₂ - x₂Star), hL⟩ : L) =
        ⟨opt.A₁ x₁Star + opt.A₂ u₂ - opt.b, h_memL x₁Star u₂⟩ := by
      apply Subtype.ext; exact heq
    rw [hcoe] at hy₀
    rw [inner_neg_left, ContinuousLinearMap.adjoint_inner_left, hy₀]; linarith

end KKTExistence

/-! ### Error Iterates, Subgradient Certificates, and Descent of `ADMM.phi` -/

section ConvergenceAux

variable {E₁ E₂ F : Type*}
variable [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
variable [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Primal error sequence `e₁^k = x₁^k - x₁*` for block 1. -/
def ADMM.e₁ (alg : ADMM E₁ E₂ F) (x₁Star : E₁) (k : ℕ) : E₁ := alg.x₁ k - x₁Star

/-- Definitional unfolding of `ADMM.e₁`. -/
theorem ADMM.e₁_def (alg : ADMM E₁ E₂ F) (x₁Star : E₁) :
    alg.e₁ x₁Star = fun k ↦ alg.x₁ k - x₁Star := by rfl

/-- Evaluation formula for `ADMM.e₁`. -/
@[simp]
theorem ADMM.e₁_apply (alg : ADMM E₁ E₂ F) (x₁Star : E₁) (k : ℕ) :
    alg.e₁ x₁Star k = alg.x₁ k - x₁Star := by rfl

/-- Primal error sequence `e₂^k = x₂^k - x₂*` for block 2. -/
def ADMM.e₂ (alg : ADMM E₁ E₂ F) (x₂Star : E₂) (k : ℕ) : E₂ := alg.x₂ k - x₂Star

/-- Definitional unfolding of `ADMM.e₂`. -/
theorem ADMM.e₂_def (alg : ADMM E₁ E₂ F) (x₂Star : E₂) :
    alg.e₂ x₂Star = fun k ↦ alg.x₂ k - x₂Star := by rfl

/-- Evaluation formula for `ADMM.e₂`. -/
@[simp]
theorem ADMM.e₂_apply (alg : ADMM E₁ E₂ F) (x₂Star : E₂) (k : ℕ) :
    alg.e₂ x₂Star k = alg.x₂ k - x₂Star := by rfl

/-- Dual error sequence `e_y^k = y^k - y*`. -/
def ADMM.ey (alg : ADMM E₁ E₂ F) (yStar : F) (k : ℕ) : F := alg.y k - yStar

/-- Definitional unfolding of `ADMM.ey`. -/
theorem ADMM.ey_def (alg : ADMM E₁ E₂ F) (yStar : F) :
    alg.ey yStar = fun k ↦ alg.y k - yStar := by rfl

/-- Evaluation formula for `ADMM.ey`. -/
@[simp]
theorem ADMM.ey_apply (alg : ADMM E₁ E₂ F) (yStar : F) (k : ℕ) :
    alg.ey yStar k = alg.y k - yStar := by rfl

/-- Subgradient certificate `u^k ∈ ∂f₁(x₁^k)` associated with the `x₁`-subproblem. -/
noncomputable def ADMM.u (alg : ADMM E₁ E₂ F) (k : ℕ) : E₁ :=
  -(ContinuousLinearMap.adjoint alg.A₁)
    (alg.y k + ((1 - alg.τ) * alg.ρ) • (alg.A₁ (alg.x₁ k) + alg.A₂ (alg.x₂ k) - alg.b) +
      alg.ρ • alg.A₂ (alg.x₂ (k - 1) - alg.x₂ k))

/-- Definitional unfolding of `ADMM.u`. -/
theorem ADMM.u_def (alg : ADMM E₁ E₂ F) :
    alg.u = fun k ↦ -(ContinuousLinearMap.adjoint alg.A₁)
      (alg.y k + ((1 - alg.τ) * alg.ρ) • (alg.A₁ (alg.x₁ k) + alg.A₂ (alg.x₂ k) - alg.b) +
        alg.ρ • alg.A₂ (alg.x₂ (k - 1) - alg.x₂ k)) := by rfl

/-- Evaluation formula for `ADMM.u`. -/
@[simp]
theorem ADMM.u_apply (alg : ADMM E₁ E₂ F) (k : ℕ) :
    alg.u k = -(ContinuousLinearMap.adjoint alg.A₁)
      (alg.y k + ((1 - alg.τ) * alg.ρ) • (alg.A₁ (alg.x₁ k) + alg.A₂ (alg.x₂ k) - alg.b) +
        alg.ρ • alg.A₂ (alg.x₂ (k - 1) - alg.x₂ k)) := by rfl

/-- Subgradient certificate `v^k ∈ ∂f₂(x₂^k)` associated with the `x₂`-subproblem. -/
noncomputable def ADMM.v (alg : ADMM E₁ E₂ F) (k : ℕ) : E₂ :=
  -(ContinuousLinearMap.adjoint alg.A₂)
    (alg.y k + ((1 - alg.τ) * alg.ρ) • (alg.A₁ (alg.x₁ k) + alg.A₂ (alg.x₂ k) - alg.b))

/-- Definitional unfolding of `ADMM.v`. -/
theorem ADMM.v_def (alg : ADMM E₁ E₂ F) :
    alg.v = fun k ↦ -(ContinuousLinearMap.adjoint alg.A₂)
      (alg.y k + ((1 - alg.τ) * alg.ρ) • (alg.A₁ (alg.x₁ k) + alg.A₂ (alg.x₂ k) - alg.b)) := by
  rfl

/-- Evaluation formula for `ADMM.v`. -/
@[simp]
theorem ADMM.v_apply (alg : ADMM E₁ E₂ F) (k : ℕ) :
    alg.v k = -(ContinuousLinearMap.adjoint alg.A₂)
      (alg.y k + ((1 - alg.τ) * alg.ρ) • (alg.A₁ (alg.x₁ k) + alg.A₂ (alg.x₂ k) - alg.b)) := by
  rfl

/-- Error representation of `ADMM.u` whenever `A₁ x₁* + A₂ x₂* = b`. -/
theorem ADMM.u_eq_error (alg : ADMM E₁ E₂ F) {x₁Star : E₁} {x₂Star : E₂}
    (hfeas : alg.A₁ x₁Star + alg.A₂ x₂Star = alg.b) (k : ℕ) :
    alg.u k = -(ContinuousLinearMap.adjoint alg.A₁)
      (alg.y k + ((1 - alg.τ) * alg.ρ) •
        (alg.A₁ (alg.e₁ x₁Star k) + alg.A₂ (alg.e₂ x₂Star k)) +
        alg.ρ • alg.A₂ (alg.x₂ (k - 1) - alg.x₂ k)) := by
  rw [ADMM.u_apply, show alg.A₁ (alg.e₁ x₁Star k) + alg.A₂ (alg.e₂ x₂Star k) =
    alg.A₁ (alg.x₁ k) + alg.A₂ (alg.x₂ k) - alg.b by
      simp only [ADMM.e₁_apply, ADMM.e₂_apply, map_sub, ← hfeas]; abel]

/-- Error representation of `ADMM.v` whenever `A₁ x₁* + A₂ x₂* = b`. -/
theorem ADMM.v_eq_error (alg : ADMM E₁ E₂ F) {x₁Star : E₁} {x₂Star : E₂}
    (hfeas : alg.A₁ x₁Star + alg.A₂ x₂Star = alg.b) (k : ℕ) :
    alg.v k = -(ContinuousLinearMap.adjoint alg.A₂)
      (alg.y k + ((1 - alg.τ) * alg.ρ) •
        (alg.A₁ (alg.e₁ x₁Star k) + alg.A₂ (alg.e₂ x₂Star k))) := by
  rw [ADMM.v_apply, show alg.A₁ (alg.e₁ x₁Star k) + alg.A₂ (alg.e₂ x₂Star k) =
    alg.A₁ (alg.x₁ k) + alg.A₂ (alg.x₂ k) - alg.b by
      simp only [ADMM.e₁_apply, ADMM.e₂_apply, map_sub, ← hfeas]; abel]

/-- Auxiliary error energy `Ψ_k = (1 / (τ ρ)) ‖e_y^k‖^2 + ρ ‖A₂ e₂^k‖^2`. -/
noncomputable def ADMM.psi (alg : ADMM E₁ E₂ F) (x₂Star : E₂) (yStar : F) (k : ℕ) : ℝ :=
  1 / (alg.τ * alg.ρ) * ‖alg.ey yStar k‖ ^ 2 + alg.ρ * ‖alg.A₂ (alg.e₂ x₂Star k)‖ ^ 2

/-- Definitional unfolding of `ADMM.psi`. -/
theorem ADMM.psi_def (alg : ADMM E₁ E₂ F) (x₂Star : E₂) (yStar : F) :
    alg.psi x₂Star yStar = fun k ↦
      1 / (alg.τ * alg.ρ) * ‖alg.ey yStar k‖ ^ 2 +
        alg.ρ * ‖alg.A₂ (alg.e₂ x₂Star k)‖ ^ 2 := by rfl

/-- Evaluation formula for `ADMM.psi`. -/
@[simp]
theorem ADMM.psi_apply (alg : ADMM E₁ E₂ F) (x₂Star : E₂) (yStar : F) (k : ℕ) :
    alg.psi x₂Star yStar k =
      1 / (alg.τ * alg.ρ) * ‖alg.ey yStar k‖ ^ 2 +
        alg.ρ * ‖alg.A₂ (alg.e₂ x₂Star k)‖ ^ 2 := by rfl

/-- Lyapunov potential `Φ_k = Ψ_k + max (1 - τ) (1 - τ⁻¹) ρ ‖A₁ e₁^k + A₂ e₂^k‖^2`. -/
noncomputable def ADMM.phi (alg : ADMM E₁ E₂ F) (x₁Star : E₁) (x₂Star : E₂) (yStar : F)
    (k : ℕ) : ℝ :=
  alg.psi x₂Star yStar k +
    max (1 - alg.τ) (1 - alg.τ⁻¹) * alg.ρ *
      ‖alg.A₁ (alg.e₁ x₁Star k) + alg.A₂ (alg.e₂ x₂Star k)‖ ^ 2

/-- Definitional unfolding of `ADMM.phi`. -/
theorem ADMM.phi_def (alg : ADMM E₁ E₂ F) (x₁Star : E₁) (x₂Star : E₂) (yStar : F) :
    alg.phi x₁Star x₂Star yStar = fun k ↦
      alg.psi x₂Star yStar k +
        max (1 - alg.τ) (1 - alg.τ⁻¹) * alg.ρ *
          ‖alg.A₁ (alg.e₁ x₁Star k) + alg.A₂ (alg.e₂ x₂Star k)‖ ^ 2 := by rfl

/-- Evaluation formula for `ADMM.phi`. -/
@[simp]
theorem ADMM.phi_apply (alg : ADMM E₁ E₂ F) (x₁Star : E₁) (x₂Star : E₂) (yStar : F)
    (k : ℕ) :
    alg.phi x₁Star x₂Star yStar k =
      alg.psi x₂Star yStar k +
        max (1 - alg.τ) (1 - alg.τ⁻¹) * alg.ρ *
          ‖alg.A₁ (alg.e₁ x₁Star k) + alg.A₂ (alg.e₂ x₂Star k)‖ ^ 2 := by rfl

/-- For every `k ≥ 1`, `alg.u k ∈ Optimization.hilbertSubdiff alg.f₁ (alg.x₁ k)`. -/
theorem ADMM.u_mem_hilbertSubdiff (alg : ADMM E₁ E₂ F) {k : ℕ} (hk : 1 ≤ k) :
    alg.u k ∈ Optimization.hilbertSubdiff alg.f₁ (alg.x₁ k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hmin := (_root_.ADMM.isAdmmXMin_iff_mem_hilbertSubdiff alg.hrho alg.cf₁
    (alg.x₂ m) (alg.y m) (alg.x₁ (m + 1))).mp (alg.iterx₁_isAdmmXMin m)
  have hsub : alg.A₁.adjoint
      (-(alg.y m) - alg.ρ • (alg.A₁ (alg.x₁ (m + 1)) + alg.A₂ (alg.x₂ m) - alg.b)) =
      alg.u (m + 1) := by
    rw [ADMM.u_apply, ← map_neg]; congr 1
    rw [alg.itery m, Nat.add_sub_cancel, map_sub]
    simp only [smul_add, smul_sub]; module
  rwa [hsub] at hmin

/-- For every `k ≥ 1`, `alg.v k ∈ Optimization.hilbertSubdiff alg.f₂ (alg.x₂ k)`. -/
theorem ADMM.v_mem_hilbertSubdiff (alg : ADMM E₁ E₂ F) {k : ℕ} (hk : 1 ≤ k) :
    alg.v k ∈ Optimization.hilbertSubdiff alg.f₂ (alg.x₂ k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hmin := (_root_.ADMM.isAdmmXMin_iff_mem_hilbertSubdiff alg.hrho alg.cf₂
    (alg.x₁ (m + 1)) (alg.y m) (alg.x₂ (m + 1))).mp (alg.iterx₂_isAdmmXMin m)
  have hsub : alg.A₂.adjoint
      (-(alg.y m) - alg.ρ • (alg.A₂ (alg.x₂ (m + 1)) + alg.A₁ (alg.x₁ (m + 1)) - alg.b)) =
      alg.v (m + 1) := by
    rw [ADMM.v_apply, ← map_neg]; congr 1
    rw [alg.itery m]
    simp only [smul_add, smul_sub]; module
  rwa [hsub] at hmin

/-- For every `k ≥ 1`, `alg.u k ∈ limitingSubdiff alg.f₁ (alg.x₁ k)`. -/
theorem ADMM.u_mem_limitingSubdiff (alg : ADMM E₁ E₂ F) {k : ℕ} (hk : 1 ≤ k) :
    alg.u k ∈ limitingSubdiff alg.f₁ (alg.x₁ k) :=
  (mem_hilbertSubdiff_iff_mem_limitingSubdiff_of_convex alg.cf₁).mp (alg.u_mem_hilbertSubdiff hk)

/-- For every `k ≥ 1`, `alg.v k ∈ limitingSubdiff alg.f₂ (alg.x₂ k)`. -/
theorem ADMM.v_mem_limitingSubdiff (alg : ADMM E₁ E₂ F) {k : ℕ} (hk : 1 ≤ k) :
    alg.v k ∈ limitingSubdiff alg.f₂ (alg.x₂ k) :=
  (mem_hilbertSubdiff_iff_mem_limitingSubdiff_of_convex alg.cf₂).mp (alg.v_mem_hilbertSubdiff hk)

private lemma ADMM.psi_step_bound (alg : ADMM E₁ E₂ F) {x₁Star : E₁} {x₂Star : E₂}
    {yStar : F} (hkkt : ConvexKKT x₁Star x₂Star yStar alg.toOptProblem) (n : ℕ+) :
    (2 - alg.τ) * alg.ρ *
        ‖alg.A₁ (alg.e₁ x₁Star (n + 1)) + alg.A₂ (alg.e₂ x₂Star (n + 1))‖ ^ 2 +
      alg.ρ * ‖alg.A₂ (alg.x₂ n - alg.x₂ (n + 1))‖ ^ 2 -
      2 * (alg.ρ * ⟪alg.A₂ (alg.x₂ (n + 1) - alg.x₂ n),
        alg.A₁ (alg.e₁ x₁Star (n + 1)) + alg.A₂ (alg.e₂ x₂Star (n + 1))⟫_ℝ) ≤
      alg.psi x₂Star yStar n - alg.psi x₂Star yStar (n + 1) := by
  let k : ℕ := n
  let r : F := alg.A₁ (alg.e₁ x₁Star (k + 1)) + alg.A₂ (alg.e₂ x₂Star (k + 1))
  let δ : F := alg.A₂ (alg.x₂ k - alg.x₂ (k + 1))
  have hr_eq : r = alg.A₁ (alg.x₁ (k + 1)) + alg.A₂ (alg.x₂ (k + 1)) - alg.b := by
    simp only [r, ADMM.e₁_apply, ADMM.e₂_apply, map_sub, ← hkkt.eq]; abel
  have hmono₁ : 0 ≤ ⟪alg.u (k + 1) - (-(ContinuousLinearMap.adjoint alg.A₁) yStar),
      alg.e₁ x₁Star (k + 1)⟫_ℝ :=
    Optimization.inner_sub_nonneg_of_mem_hilbertSubdiff hkkt.subgrad₁
      (alg.u_mem_hilbertSubdiff (Nat.succ_pos k))
  have hmono₂ : 0 ≤ ⟪alg.v (k + 1) - (-(ContinuousLinearMap.adjoint alg.A₂) yStar),
      alg.e₂ x₂Star (k + 1)⟫_ℝ :=
    Optimization.inner_sub_nonneg_of_mem_hilbertSubdiff hkkt.subgrad₂
      (alg.v_mem_hilbertSubdiff (Nat.succ_pos k))
  have hsub₁ : ∀ a b : F, -(alg.A₁.adjoint a) - -(alg.A₁.adjoint b) =
      -(alg.A₁.adjoint (a - b)) := fun a b ↦ by rw [map_sub]; abel
  have hsub₂ : ∀ a b : F, -(alg.A₂.adjoint a) - -(alg.A₂.adjoint b) =
      -(alg.A₂.adjoint (a - b)) := fun a b ↦ by rw [map_sub]; abel
  have hu_diff : alg.u (k + 1) - (-(ContinuousLinearMap.adjoint alg.A₁) yStar) =
      -(ContinuousLinearMap.adjoint alg.A₁)
        (alg.ey yStar (k + 1) + ((1 - alg.τ) * alg.ρ) • r + alg.ρ • δ) := by
    rw [ADMM.u_eq_error alg hkkt.eq (k + 1), hsub₁]
    congr 2; simp only [ADMM.ey_apply, Nat.add_sub_cancel, r, δ]; abel
  have hv_diff : alg.v (k + 1) - (-(ContinuousLinearMap.adjoint alg.A₂) yStar) =
      -(ContinuousLinearMap.adjoint alg.A₂)
        (alg.ey yStar (k + 1) + ((1 - alg.τ) * alg.ρ) • r) := by
    rw [ADMM.v_eq_error alg hkkt.eq (k + 1), hsub₂]
    congr 2; simp only [ADMM.ey_apply, r]; abel
  rw [hu_diff, inner_neg_left, ContinuousLinearMap.adjoint_inner_left] at hmono₁
  rw [hv_diff, inner_neg_left, ContinuousLinearMap.adjoint_inner_left] at hmono₂
  have hrr : ⟪r, alg.A₁ (alg.e₁ x₁Star (k + 1))⟫_ℝ +
      ⟪r, alg.A₂ (alg.e₂ x₂Star (k + 1))⟫_ℝ = ‖r‖ ^ 2 := by
    rw [← inner_add_right, ← real_inner_self_eq_norm_sq]
  have hey : ⟪alg.ey yStar (k + 1), alg.A₁ (alg.e₁ x₁Star (k + 1))⟫_ℝ +
      ⟪alg.ey yStar (k + 1), alg.A₂ (alg.e₂ x₂Star (k + 1))⟫_ℝ =
      ⟪alg.ey yStar (k + 1), r⟫_ℝ := by rw [← inner_add_right]
  have hA₁_eq : alg.A₁ (alg.e₁ x₁Star (k + 1)) = r - alg.A₂ (alg.e₂ x₂Star (k + 1)) := by
    dsimp only [r]; abel
  simp only [inner_add_left, real_inner_smul_left] at hmono₁ hmono₂
  have hδA : ⟪δ, alg.A₁ (alg.e₁ x₁Star (k + 1))⟫_ℝ =
      ⟪δ, r⟫_ℝ - ⟪δ, alg.A₂ (alg.e₂ x₂Star (k + 1))⟫_ℝ := by
    rw [hA₁_eq, inner_sub_right]
  have hsum_nonneg : 0 ≤ -(⟪alg.ey yStar (k + 1), r⟫_ℝ + ((1 - alg.τ) * alg.ρ) * ‖r‖ ^ 2 +
      alg.ρ * (⟪δ, r⟫_ℝ - ⟪δ, alg.A₂ (alg.e₂ x₂Star (k + 1))⟫_ℝ)) := by
    linear_combination hmono₁ + hmono₂ - hey - ((1 - alg.τ) * alg.ρ) * hrr - alg.ρ * hδA
  have hey_sq : ‖alg.ey yStar k‖ ^ 2 - ‖alg.ey yStar (k + 1)‖ ^ 2 =
      -2 * (alg.τ * alg.ρ) * ⟪alg.ey yStar (k + 1), r⟫_ℝ +
        (alg.τ * alg.ρ) ^ 2 * ‖r‖ ^ 2 := by
    have heyk : alg.ey yStar k = alg.ey yStar (k + 1) - (alg.τ * alg.ρ) • r := by
      simp only [ADMM.ey_apply, alg.itery k, hr_eq]; abel
    rw [heyk, norm_sub_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg (mul_pos alg.htau.1 alg.hrho).le]; ring
  have he₂_sq : ‖alg.A₂ (alg.e₂ x₂Star k)‖ ^ 2 - ‖alg.A₂ (alg.e₂ x₂Star (k + 1))‖ ^ 2 =
      2 * ⟪δ, alg.A₂ (alg.e₂ x₂Star (k + 1))⟫_ℝ + ‖δ‖ ^ 2 := by
    have he₂k : alg.A₂ (alg.e₂ x₂Star k) = alg.A₂ (alg.e₂ x₂Star (k + 1)) + δ := by
      simp only [δ, ADMM.e₂_apply, map_sub]; abel
    rw [he₂k, norm_add_sq_real, real_inner_comm (alg.A₂ (alg.e₂ x₂Star (k + 1))) δ]; ring
  have hM : ⟪alg.A₂ (alg.x₂ (k + 1) - alg.x₂ k), r⟫_ℝ = -⟪δ, r⟫_ℝ := by
    rw [show alg.A₂ (alg.x₂ (k + 1) - alg.x₂ k) = -δ by simp only [δ, map_sub]; abel,
      inner_neg_left]
  have hdiv : 1 / (alg.τ * alg.ρ) * (‖alg.ey yStar k‖ ^ 2 - ‖alg.ey yStar (k + 1)‖ ^ 2) =
      -2 * ⟪alg.ey yStar (k + 1), r⟫_ℝ + alg.τ * alg.ρ * ‖r‖ ^ 2 := by
    rw [hey_sq]; field_simp [alg.htau.1.ne', alg.hrho.ne']
  have hsum' : 0 ≤ -⟪alg.ey yStar (k + 1), r⟫_ℝ - (1 - alg.τ) * alg.ρ * ‖r‖ ^ 2 -
      alg.ρ * ⟪δ, r⟫_ℝ + alg.ρ * ⟪δ, alg.A₂ (alg.e₂ x₂Star (k + 1))⟫_ℝ := by
    linear_combination hsum_nonneg
  have hdiff : alg.psi x₂Star yStar k - alg.psi x₂Star yStar (k + 1) =
      -2 * ⟪alg.ey yStar (k + 1), r⟫_ℝ + alg.τ * alg.ρ * ‖r‖ ^ 2 +
        2 * alg.ρ * ⟪δ, alg.A₂ (alg.e₂ x₂Star (k + 1))⟫_ℝ + alg.ρ * ‖δ‖ ^ 2 := by
    simp only [ADMM.psi_apply]
    linear_combination hdiv + alg.ρ * he₂_sq
  have hrhs : (2 - alg.τ) * alg.ρ * ‖r‖ ^ 2 + alg.ρ * ‖δ‖ ^ 2 -
      2 * (alg.ρ * ⟪alg.A₂ (alg.x₂ (k + 1) - alg.x₂ k), r⟫_ℝ) =
      (alg.τ * alg.ρ * ‖r‖ ^ 2 + alg.ρ * ‖δ‖ ^ 2) +
        2 * ((1 - alg.τ) * alg.ρ * ‖r‖ ^ 2 + alg.ρ * ⟪δ, r⟫_ℝ) := by
    rw [hM]; ring
  rw [hdiff, hrhs]; linarith [hsum']

private lemma ADMM.cross_term_bound (alg : ADMM E₁ E₂ F) {x₁Star : E₁} {x₂Star : E₂}
    (hfeas : alg.A₁ x₁Star + alg.A₂ x₂Star = alg.b) (n : ℕ+) :
    alg.ρ * ⟪alg.A₂ (alg.x₂ (n + 1) - alg.x₂ n),
        alg.A₁ (alg.e₁ x₁Star (n + 1)) + alg.A₂ (alg.e₂ x₂Star (n + 1))⟫_ℝ ≤
      (1 - alg.τ) * alg.ρ *
        ⟪alg.A₁ (alg.e₁ x₁Star n) + alg.A₂ (alg.e₂ x₂Star n),
          alg.A₂ (alg.x₂ (n + 1) - alg.x₂ n)⟫_ℝ := by
  let k : ℕ := n
  let r₀ : F := alg.A₁ (alg.e₁ x₁Star k) + alg.A₂ (alg.e₂ x₂Star k)
  let r₁ : F := alg.A₁ (alg.e₁ x₁Star (k + 1)) + alg.A₂ (alg.e₂ x₂Star (k + 1))
  have hr₁_eq : alg.A₁ (alg.x₁ (k + 1)) + alg.A₂ (alg.x₂ (k + 1)) - alg.b = r₁ := by
    simp only [r₁, ADMM.e₁_apply, ADMM.e₂_apply, map_sub, ← hfeas]; abel
  have hmono : 0 ≤ ⟪alg.v (k + 1) - alg.v k, alg.x₂ (k + 1) - alg.x₂ k⟫_ℝ :=
    Optimization.inner_sub_nonneg_of_mem_hilbertSubdiff
      (alg.v_mem_hilbertSubdiff n.pos) (alg.v_mem_hilbertSubdiff (Nat.succ_pos k))
  have hsub₂ : ∀ a b : F, -(alg.A₂.adjoint a) - -(alg.A₂.adjoint b) =
      -(alg.A₂.adjoint (a - b)) := fun a b ↦ by rw [map_sub]; abel
  have hv_diff : alg.v (k + 1) - alg.v k =
      -(ContinuousLinearMap.adjoint alg.A₂) (alg.ρ • r₁ - ((1 - alg.τ) * alg.ρ) • r₀) := by
    rw [ADMM.v_eq_error alg hfeas (k + 1), ADMM.v_eq_error alg hfeas k, hsub₂]
    congr 2
    rw [alg.itery k, hr₁_eq]
    change (alg.y k + (alg.τ * alg.ρ) • r₁ + ((1 - alg.τ) * alg.ρ) • r₁) -
        (alg.y k + ((1 - alg.τ) * alg.ρ) • r₀) = alg.ρ • r₁ - ((1 - alg.τ) * alg.ρ) • r₀
    module
  rw [hv_diff, inner_neg_left, ContinuousLinearMap.adjoint_inner_left, inner_sub_left,
    real_inner_smul_left, real_inner_smul_left] at hmono
  have hcomm : ⟪r₁, alg.A₂ (alg.x₂ (k + 1) - alg.x₂ k)⟫_ℝ =
      ⟪alg.A₂ (alg.x₂ (k + 1) - alg.x₂ k), r₁⟫_ℝ := real_inner_comm _ _
  rw [hcomm] at hmono
  change alg.ρ * ⟪alg.A₂ (alg.x₂ (k + 1) - alg.x₂ k), r₁⟫_ℝ ≤
    (1 - alg.τ) * alg.ρ * ⟪r₀, alg.A₂ (alg.x₂ (k + 1) - alg.x₂ k)⟫_ℝ
  linarith

/-- **Lemma 20 (`phi_isDescending`)**: descent inequality for `ADMM.phi` across all
`0 < τ < (1 + √5) / 2`, including `τ < 1`, `τ = 1`, and `1 < τ`. -/
theorem ADMM.phi_isDescending (alg : ADMM E₁ E₂ F) {x₁Star : E₁} {x₂Star : E₂} {yStar : F}
    (hkkt : ConvexKKT x₁Star x₂Star yStar alg.toOptProblem) (n : ℕ+) :
    min alg.τ (1 + alg.τ - alg.τ ^ 2) * alg.ρ * ‖alg.A₂ (alg.x₂ n - alg.x₂ (n + 1))‖ ^ 2 +
      min 1 (1 + 1 / alg.τ - alg.τ) * alg.ρ *
        ‖alg.A₁ (alg.e₁ x₁Star (n + 1)) + alg.A₂ (alg.e₂ x₂Star (n + 1))‖ ^ 2 ≤
      alg.phi x₁Star x₂Star yStar n - alg.phi x₁Star x₂Star yStar (n + 1) := by
  let k : ℕ := n
  let r₀ : F := alg.A₁ (alg.e₁ x₁Star k) + alg.A₂ (alg.e₂ x₂Star k)
  let r₁ : F := alg.A₁ (alg.e₁ x₁Star (k + 1)) + alg.A₂ (alg.e₂ x₂Star (k + 1))
  let δ : F := alg.A₂ (alg.x₂ k - alg.x₂ (k + 1))
  have hδ_neg : alg.A₂ (alg.x₂ (k + 1) - alg.x₂ k) = -δ := by simp only [δ, map_sub]; abel
  have hpsi : (2 - alg.τ) * alg.ρ * ‖r₁‖ ^ 2 + alg.ρ * ‖δ‖ ^ 2 -
      2 * (alg.ρ * ⟪-δ, r₁⟫_ℝ) ≤ alg.psi x₂Star yStar k - alg.psi x₂Star yStar (k + 1) := by
    have h := ADMM.psi_step_bound alg hkkt n
    change (2 - alg.τ) * alg.ρ * ‖r₁‖ ^ 2 + alg.ρ * ‖δ‖ ^ 2 -
        2 * (alg.ρ * ⟪alg.A₂ (alg.x₂ (k + 1) - alg.x₂ k), r₁⟫_ℝ) ≤
      alg.psi x₂Star yStar k - alg.psi x₂Star yStar (k + 1) at h
    rwa [hδ_neg] at h
  have hcross : alg.ρ * ⟪-δ, r₁⟫_ℝ ≤ (1 - alg.τ) * alg.ρ * ⟪r₀, -δ⟫_ℝ := by
    have h := ADMM.cross_term_bound alg hkkt.eq n
    change alg.ρ * ⟪alg.A₂ (alg.x₂ (k + 1) - alg.x₂ k), r₁⟫_ℝ ≤
      (1 - alg.τ) * alg.ρ * ⟪r₀, alg.A₂ (alg.x₂ (k + 1) - alg.x₂ k)⟫_ℝ at h
    rwa [hδ_neg] at h
  have hτ_pos : 0 < alg.τ := alg.htau.1
  have hρ_pos : 0 < alg.ρ := alg.hrho
  simp only [ADMM.phi_apply]
  change min alg.τ (1 + alg.τ - alg.τ ^ 2) * alg.ρ * ‖δ‖ ^ 2 +
      min 1 (1 + 1 / alg.τ - alg.τ) * alg.ρ * ‖r₁‖ ^ 2 ≤
    (alg.psi x₂Star yStar k + max (1 - alg.τ) (1 - alg.τ⁻¹) * alg.ρ * ‖r₀‖ ^ 2) -
      (alg.psi x₂Star yStar (k + 1) + max (1 - alg.τ) (1 - alg.τ⁻¹) * alg.ρ * ‖r₁‖ ^ 2)
  rcases le_or_gt alg.τ 1 with hτ_le | hτ_gt
  · have hτ_sq : alg.τ ^ 2 ≤ 1 := by nlinarith
    have hinv : 1 ≤ alg.τ⁻¹ := (one_le_inv₀ hτ_pos).mpr hτ_le
    rw [min_eq_left (by linarith), min_eq_left (by rw [one_div]; linarith),
      max_eq_left (by linarith)]
    have hcs : 2 * ⟪r₀, -δ⟫_ℝ ≤ ‖r₀‖ ^ 2 + ‖δ‖ ^ 2 := by
      have hsq := sq_nonneg ‖r₀ - (-δ)‖; rw [norm_sub_sq_real, norm_neg] at hsq; linarith
    have h2 := mul_le_mul_of_nonneg_left hcs (mul_nonneg (sub_nonneg.mpr hτ_le) hρ_pos.le)
    linarith
  · have hinv : alg.τ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hτ_gt
    rw [min_eq_right (by nlinarith), min_eq_right (by rw [one_div]; linarith),
      max_eq_right (by linarith), one_div]
    have hcs : 2 * ⟪r₀, δ⟫_ℝ ≤ alg.τ⁻¹ * ‖r₀‖ ^ 2 + alg.τ * ‖δ‖ ^ 2 := by
      have hsq := sq_nonneg ‖r₀ - alg.τ • δ‖
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul,
        Real.norm_of_nonneg hτ_pos.le, mul_pow] at hsq
      have hdiv := div_nonneg hsq hτ_pos.le
      have hid : (‖r₀‖ ^ 2 - 2 * (alg.τ * ⟪r₀, δ⟫_ℝ) + alg.τ ^ 2 * ‖δ‖ ^ 2) / alg.τ =
          alg.τ⁻¹ * ‖r₀‖ ^ 2 - 2 * ⟪r₀, δ⟫_ℝ + alg.τ * ‖δ‖ ^ 2 := by field_simp [hτ_pos.ne']
      linarith
    have h2 := mul_le_mul_of_nonneg_left hcs (mul_nonneg (sub_nonneg.mpr hτ_gt.le) hρ_pos.le)
    have hneg_in : (1 - alg.τ) * alg.ρ * ⟪r₀, -δ⟫_ℝ = (alg.τ - 1) * alg.ρ * ⟪r₀, δ⟫_ℝ := by
      rw [inner_neg_right]; ring
    have hc₁ : (alg.τ - 1) * alg.ρ * (alg.τ⁻¹ * ‖r₀‖ ^ 2) =
        (1 - alg.τ⁻¹) * alg.ρ * ‖r₀‖ ^ 2 := by field_simp [hτ_pos.ne']
    have hc₂ : (alg.τ - 1) * alg.ρ * (alg.τ * ‖δ‖ ^ 2) =
        (alg.τ ^ 2 - alg.τ) * alg.ρ * ‖δ‖ ^ 2 := by ring
    linarith

private lemma tau_poly_pos {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < (1 + Real.sqrt 5) / 2) :
    0 < 1 + τ - τ ^ 2 := by
  by_cases h : 2 * τ - 1 ≤ 0
  · nlinarith [mul_pos hτ0 (sub_pos.mpr (show τ < 1 by linarith))]
  · push Not at h
    have hsq : (2 * τ - 1) ^ 2 < (Real.sqrt 5) ^ 2 :=
      sq_lt_sq' (by linarith [Real.sqrt_nonneg 5]) (by linarith)
    rw [Real.sq_sqrt (by norm_num)] at hsq; linarith

private lemma tau_div_pos {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < (1 + Real.sqrt 5) / 2) :
    0 < 1 + 1 / τ - τ := by
  have hp := tau_poly_pos hτ0 hτ1
  have hdiv : 0 < (1 + τ - τ ^ 2) / τ := div_pos hp hτ0
  have heq : (1 + τ - τ ^ 2) / τ = 1 + 1 / τ - τ := by field_simp [hτ0.ne']; ring
  linarith

private lemma ADMM.phi_nonneg (alg : ADMM E₁ E₂ F) (x₁Star : E₁) (x₂Star : E₂) (yStar : F)
    (k : ℕ) : 0 ≤ alg.phi x₁Star x₂Star yStar k := by
  have hmax : 0 ≤ max (1 - alg.τ) (1 - alg.τ⁻¹) := by
    rcases le_or_gt alg.τ 1 with h | h
    · exact le_trans (sub_nonneg.mpr h) (le_max_left _ _)
    · exact le_trans (sub_nonneg.mpr (inv_lt_one_of_one_lt₀ h).le) (le_max_right _ _)
  have hτρ : 0 ≤ 1 / (alg.τ * alg.ρ) := (div_pos one_pos (mul_pos alg.htau.1 alg.hrho)).le
  have hρ : 0 ≤ alg.ρ := alg.hrho.le
  simp only [ADMM.phi_apply, ADMM.psi_apply]; positivity

private lemma ADMM.phi_antitone_ge_one (alg : ADMM E₁ E₂ F) {x₁Star : E₁} {x₂Star : E₂}
    {yStar : F} (hkkt : ConvexKKT x₁Star x₂Star yStar alg.toOptProblem)
    {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    alg.phi x₁Star x₂Star yStar n ≤ alg.phi x₁Star x₂Star yStar m := by
  have hstep : ∀ k : ℕ, 1 ≤ k →
      alg.phi x₁Star x₂Star yStar (k + 1) ≤ alg.phi x₁Star x₂Star yStar k := fun k hk ↦ by
    have hd := alg.phi_isDescending hkkt ⟨k, hk⟩
    simp only [PNat.mk_coe] at hd
    have hc₁ : 0 ≤ min alg.τ (1 + alg.τ - alg.τ ^ 2) * alg.ρ :=
      mul_nonneg (le_min alg.htau.1.le (tau_poly_pos alg.htau.1 alg.htau.2).le) alg.hrho.le
    have hc₂ : 0 ≤ min 1 (1 + 1 / alg.τ - alg.τ) * alg.ρ :=
      mul_nonneg (le_min zero_le_one (tau_div_pos alg.htau.1 alg.htau.2).le) alg.hrho.le
    have hnn := add_nonneg (mul_nonneg hc₁ (sq_nonneg ‖alg.A₂ (alg.x₂ k - alg.x₂ (k + 1))‖))
      (mul_nonneg hc₂
        (sq_nonneg ‖alg.A₁ (alg.e₁ x₁Star (k + 1)) + alg.A₂ (alg.e₂ x₂Star (k + 1))‖))
    linarith
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction d with
  | zero => simp
  | succ d ih =>
    exact (hstep (m + d) (le_trans hm (Nat.le_add_right m d))).trans (ih (Nat.le_add_right m d))

end ConvergenceAux

private lemma injective_norm_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →L[ℝ] F) (hA : Function.Injective A) :
    ∃ c > (0 : ℝ), ∀ x : E, c * ‖x‖ ≤ ‖A x‖ := by
  obtain ⟨K, hK_pos, hanti⟩ := A.toLinearMap.injective_iff_antilipschitz.mp hA
  refine ⟨(K : ℝ)⁻¹, inv_pos.mpr hK_pos, fun x ↦ ?_⟩
  have hbound := ZeroHomClass.bound_of_antilipschitz A.toLinearMap hanti x
  rw [← mul_le_mul_iff_of_pos_left (show (0 : ℝ) < K from hK_pos)]
  calc (K : ℝ) * ((K : ℝ)⁻¹ * ‖x‖) = ‖x‖ := by
        field_simp [(show (K : ℝ) ≠ 0 from ne_of_gt hK_pos)]
    _ ≤ (K : ℝ) * ‖A x‖ := hbound

/-! ### Global Convergence Theorem and Nonsmooth Witness -/

section MainTheorem

variable {E₁ E₂ F : Type*}
variable [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
variable [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Main ADMM Convergence Theorem**: under injective linear operators `alg.A₁` and `alg.A₂`
and dual step size `0 < τ < (1 + √5) / 2`, the ADMM sequence `(alg.x₁, alg.x₂, alg.y)`
converges to a `ConvexKKT` triple `(x₁*, x₂*, y*)` of `alg.toOptProblem`. -/
theorem admm_convergence (alg : ADMM E₁ E₂ F)
    (hA₁ : Function.Injective alg.A₁) (hA₂ : Function.Injective alg.A₂) :
    ∃ x₁Star x₂Star yStar,
      ConvexKKT x₁Star x₂Star yStar alg.toOptProblem ∧
      Tendsto alg.x₁ atTop (𝓝 x₁Star) ∧
      Tendsto alg.x₂ atTop (𝓝 x₂Star) ∧
      Tendsto alg.y atTop (𝓝 yStar) := by
  obtain ⟨x₁₀, x₂₀, y₀, hkkt₀⟩ := alg.toOptProblem.exists_convexKKT
  have hτ_pos := alg.htau.1
  have hρ_pos := alg.hrho
  let c₁ : ℝ := min alg.τ (1 + alg.τ - alg.τ ^ 2) * alg.ρ
  let c₂ : ℝ := min 1 (1 + 1 / alg.τ - alg.τ) * alg.ρ
  have hc₁ : 0 < c₁ := mul_pos (lt_min hτ_pos (tau_poly_pos hτ_pos alg.htau.2)) hρ_pos
  have hc₂ : 0 < c₂ := mul_pos (lt_min zero_lt_one (tau_div_pos hτ_pos alg.htau.2)) hρ_pos
  let res : ℕ → F := fun k ↦ alg.A₁ (alg.x₁ k) + alg.A₂ (alg.x₂ k) - alg.b
  have hres_err : ∀ {a₁ : E₁} {a₂ : E₂}, alg.A₁ a₁ + alg.A₂ a₂ = alg.b →
      ∀ k, alg.A₁ (alg.e₁ a₁ k) + alg.A₂ (alg.e₂ a₂ k) = res k := fun {a₁ a₂} hab k ↦ by
    simp only [res, ADMM.e₁_apply, ADMM.e₂_apply, map_sub, ← hab]; abel
  have hsum_bd : ∀ N : ℕ,
      ∑ k ∈ Finset.range N,
        (c₁ * ‖alg.A₂ (alg.x₂ (k + 1) - alg.x₂ (k + 2))‖ ^ 2 + c₂ * ‖res (k + 2)‖ ^ 2) ≤
      alg.phi x₁₀ x₂₀ y₀ 1 := fun N ↦ by
    have htele : ∑ k ∈ Finset.range N,
          (alg.phi x₁₀ x₂₀ y₀ (k + 1) - alg.phi x₁₀ x₂₀ y₀ (k + 2)) =
        alg.phi x₁₀ x₂₀ y₀ 1 - alg.phi x₁₀ x₂₀ y₀ (N + 1) := by
      induction N with
      | zero => simp
      | succ N ih => rw [Finset.sum_range_succ, ih]; ring
    calc _ ≤ ∑ k ∈ Finset.range N,
            (alg.phi x₁₀ x₂₀ y₀ (k + 1) - alg.phi x₁₀ x₂₀ y₀ (k + 2)) :=
          Finset.sum_le_sum fun k _ ↦ by
            have hd := alg.phi_isDescending hkkt₀ ⟨k + 1, Nat.succ_pos k⟩
            simp only [PNat.mk_coe] at hd
            rwa [hres_err hkkt₀.eq (k + 2)] at hd
      _ = alg.phi x₁₀ x₂₀ y₀ 1 - alg.phi x₁₀ x₂₀ y₀ (N + 1) := htele
      _ ≤ alg.phi x₁₀ x₂₀ y₀ 1 := sub_le_self _ (alg.phi_nonneg x₁₀ x₂₀ y₀ (N + 1))
  have hlim_sum := (summable_of_sum_range_le
    (fun k ↦ add_nonneg (mul_nonneg hc₁.le (sq_nonneg _)) (mul_nonneg hc₂.le (sq_nonneg _)))
    hsum_bd).tendsto_atTop_zero
  have hA₂_diff_sq : Tendsto (fun k ↦ ‖alg.A₂ (alg.x₂ (k + 1) - alg.x₂ (k + 2))‖ ^ 2)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [zero_div] using hlim_sum.div_const c₁) (fun _ ↦ sq_nonneg _) fun k ↦ ?_
    rw [le_div_iff₀ hc₁, mul_comm]; exact le_add_of_nonneg_right (mul_nonneg hc₂.le (sq_nonneg _))
  have hres_sq : Tendsto (fun k ↦ ‖res (k + 2)‖ ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [zero_div] using hlim_sum.div_const c₂) (fun _ ↦ sq_nonneg _) fun k ↦ ?_
    rw [le_div_iff₀ hc₂, mul_comm]; exact le_add_of_nonneg_left (mul_nonneg hc₁.le (sq_nonneg _))
  have hres_zero : Tendsto res atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 2, tendsto_zero_iff_norm_tendsto_zero]
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hres_sq
  obtain ⟨m₁, hm₁_pos, hm₁⟩ := injective_norm_bound alg.A₁ hA₁
  obtain ⟨m₂, hm₂_pos, hm₂⟩ := injective_norm_bound alg.A₂ hA₂
  have hx₂_diff_zero : Tendsto (fun k ↦ alg.x₂ (k - 1) - alg.x₂ k) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 2, tendsto_zero_iff_norm_tendsto_zero]
    have hA₂_norm : Tendsto (fun k ↦ ‖alg.A₂ (alg.x₂ (k + 1) - alg.x₂ (k + 2))‖) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hA₂_diff_sq
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [zero_div] using hA₂_norm.div_const m₂) (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    rw [show k + 2 - 1 = k + 1 by omega, le_div_iff₀ hm₂_pos, mul_comm]; exact hm₂ _
  let M₀ : ℝ := max (alg.phi x₁₀ x₂₀ y₀ 0) (alg.phi x₁₀ x₂₀ y₀ 1)
  have hphi_bdd : ∀ k, alg.phi x₁₀ x₂₀ y₀ k ≤ M₀ := fun k ↦ by
    rcases k with _ | k
    · exact le_max_left _ _
    · exact (alg.phi_antitone_ge_one hkkt₀ (by omega) (by omega)).trans (le_max_right _ _)
  have hmax_nn : 0 ≤ max (1 - alg.τ) (1 - alg.τ⁻¹) := by
    rcases le_or_gt alg.τ 1 with h | h
    · exact le_trans (sub_nonneg.mpr h) (le_max_left _ _)
    · exact le_trans (sub_nonneg.mpr (inv_lt_one_of_one_lt₀ h).le) (le_max_right _ _)
  have hphi_terms_le : ∀ (a₁ : E₁) (a₂ : E₂) (ay : F) (k : ℕ),
      1 / (alg.τ * alg.ρ) * ‖alg.y k - ay‖ ^ 2 ≤ alg.phi a₁ a₂ ay k ∧
      alg.ρ * ‖alg.A₂ (alg.x₂ k - a₂)‖ ^ 2 ≤ alg.phi a₁ a₂ ay k := fun a₁ a₂ ay k ↦ by
    rw [ADMM.phi_apply, ADMM.psi_apply, ADMM.ey_apply, ADMM.e₂_apply]
    have h1 : 0 ≤ 1 / (alg.τ * alg.ρ) * ‖alg.y k - ay‖ ^ 2 :=
      mul_nonneg (div_nonneg zero_le_one (mul_pos hτ_pos hρ_pos).le) (sq_nonneg _)
    have h2 : 0 ≤ alg.ρ * ‖alg.A₂ (alg.x₂ k - a₂)‖ ^ 2 := mul_nonneg hρ_pos.le (sq_nonneg _)
    have h3 : 0 ≤ max (1 - alg.τ) (1 - alg.τ⁻¹) * alg.ρ *
        ‖alg.A₁ (alg.e₁ a₁ k) + alg.A₂ (alg.x₂ k - a₂)‖ ^ 2 :=
      mul_nonneg (mul_nonneg hmax_nn hρ_pos.le) (sq_nonneg _)
    exact ⟨by linarith, by linarith⟩
  have hy_bdd : ∃ Ry : ℝ, ∀ k, ‖alg.y k‖ ≤ Ry := by
    refine ⟨‖y₀‖ + Real.sqrt (alg.τ * alg.ρ * M₀), fun k ↦ ?_⟩
    have hτρ := mul_pos hτ_pos hρ_pos
    have hsq : ‖alg.y k - y₀‖ ^ 2 ≤ alg.τ * alg.ρ * M₀ := by
      have hm := mul_le_mul_of_nonneg_left
        ((hphi_terms_le x₁₀ x₂₀ y₀ k).1.trans (hphi_bdd k)) hτρ.le
      rwa [one_div, ← mul_assoc, mul_inv_cancel₀ hτρ.ne', one_mul] at hm
    have hnorm := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (norm_nonneg _)] at hnorm
    exact (norm_le_norm_sub_add (alg.y k) y₀).trans (by linarith)
  have hx₂_bdd : ∃ R₂ : ℝ, ∀ k, ‖alg.x₂ k‖ ≤ R₂ := by
    refine ⟨‖x₂₀‖ + Real.sqrt (M₀ / alg.ρ) / m₂, fun k ↦ ?_⟩
    have hnorm := Real.sqrt_le_sqrt ((le_div_iff₀' hρ_pos).mpr
      ((hphi_terms_le x₁₀ x₂₀ y₀ k).2.trans (hphi_bdd k)))
    rw [Real.sqrt_sq (norm_nonneg _)] at hnorm
    have hdiff : ‖alg.x₂ k - x₂₀‖ ≤ Real.sqrt (M₀ / alg.ρ) / m₂ :=
      (le_div_iff₀' hm₂_pos).mpr ((hm₂ _).trans hnorm)
    exact (norm_le_norm_sub_add (alg.x₂ k) x₂₀).trans (by linarith)
  obtain ⟨Ry, hRy⟩ := hy_bdd
  obtain ⟨R₂, hR₂⟩ := hx₂_bdd
  have hres_bdd : ∃ Rr : ℝ, ∀ k, ‖res k‖ ≤ Rr := by
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp (tendsto_zero_iff_norm_tendsto_zero.mp hres_zero)
      1 zero_lt_one
    let R0 : ℝ := (Finset.range (K + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos K)⟩
      (fun k ↦ ‖res k‖)
    refine ⟨max 1 R0, fun k ↦ ?_⟩
    by_cases hk : k < K
    · exact le_trans (Finset.le_sup' (fun k ↦ ‖res k‖)
        (Finset.mem_range.mpr (Nat.lt_succ_of_lt hk))) (le_max_right _ _)
    · push Not at hk
      have h1 := hK k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
      exact le_trans h1.le (le_max_left _ _)
  obtain ⟨Rr, hRr⟩ := hres_bdd
  have hx₁_bdd : ∃ R₁ : ℝ, ∀ k, ‖alg.x₁ k‖ ≤ R₁ := by
    refine ⟨(Rr + ‖alg.A₂‖ * R₂ + ‖alg.b‖) / m₁, fun k ↦ ?_⟩
    have hnorm : ‖alg.A₁ (alg.x₁ k)‖ ≤ Rr + ‖alg.A₂‖ * R₂ + ‖alg.b‖ := by
      rw [show alg.A₁ (alg.x₁ k) = res k - alg.A₂ (alg.x₂ k) + alg.b by simp only [res]; abel]
      have hA₂_le := (alg.A₂.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hR₂ k) (norm_nonneg _))
      calc ‖res k - alg.A₂ (alg.x₂ k) + alg.b‖
          ≤ ‖res k‖ + ‖alg.A₂ (alg.x₂ k)‖ + ‖alg.b‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
        _ ≤ Rr + ‖alg.A₂‖ * R₂ + ‖alg.b‖ := by linarith [hRr k]
    exact (le_div_iff₀' hm₁_pos).mpr ((hm₁ _).trans hnorm)
  obtain ⟨R₁, hR₁⟩ := hx₁_bdd
  let z : ℕ → E₁ × E₂ × F := fun k ↦ (alg.x₁ k, alg.x₂ k, alg.y k)
  let R : ℝ := max R₁ (max R₂ Ry)
  have hz_mem : ∀ k, z k ∈ Metric.closedBall (0 : E₁ × E₂ × F) R := fun k ↦ by
    dsimp only [z]
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Prod.norm_def]
    exact max_le_max (hR₁ k) (max_le_max (hR₂ k) (hRy k))
  obtain ⟨⟨x₁'', x₂'', y''⟩, _, φ, hφ_mono, hz_lim⟩ :=
    (isCompact_closedBall (0 : E₁ × E₂ × F) R).tendsto_subseq hz_mem
  have hψ_top := hφ_mono.tendsto_atTop.comp (tendsto_add_atTop_nat 1)
  have hx₁_sub : Tendsto (fun k ↦ alg.x₁ (φ (k + 1))) atTop (𝓝 x₁'') :=
    (continuous_fst.continuousAt.tendsto.comp hz_lim).comp (tendsto_add_atTop_nat 1)
  have hx₂_sub : Tendsto (fun k ↦ alg.x₂ (φ (k + 1))) atTop (𝓝 x₂'') :=
    ((continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hz_lim).comp
      (tendsto_add_atTop_nat 1)
  have hy_sub : Tendsto (fun k ↦ alg.y (φ (k + 1))) atTop (𝓝 y'') :=
    ((continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hz_lim).comp
      (tendsto_add_atTop_nat 1)
  have hres_sub := hres_zero.comp hψ_top
  have hkkt_eq : alg.A₁ x₁'' + alg.A₂ x₂'' = alg.b := by
    have hres_lim : Tendsto (fun k ↦ res (φ (k + 1))) atTop
        (𝓝 (alg.A₁ x₁'' + alg.A₂ x₂'' - alg.b)) :=
      (((alg.A₁.continuous.tendsto x₁'').comp hx₁_sub).add
        ((alg.A₂.continuous.tendsto x₂'').comp hx₂_sub)).sub tendsto_const_nhds
    exact sub_eq_zero.mp (tendsto_nhds_unique hres_lim hres_sub)
  have hu_sub : Tendsto (fun k ↦ alg.u (φ (k + 1))) atTop
      (𝓝 (-(ContinuousLinearMap.adjoint alg.A₁) y'')) := by
    have hinner := (hy_sub.add
        ((tendsto_const_nhds (x := (1 - alg.τ) * alg.ρ)).smul hres_sub)).add
      ((tendsto_const_nhds (x := alg.ρ)).smul
        ((alg.A₂.continuous.tendsto 0).comp (hx₂_diff_zero.comp hψ_top)))
    rw [map_zero, smul_zero, smul_zero, add_zero, add_zero] at hinner
    exact ((ContinuousLinearMap.adjoint alg.A₁).continuous.neg.tendsto y'').comp hinner
  have hv_sub : Tendsto (fun k ↦ alg.v (φ (k + 1))) atTop
      (𝓝 (-(ContinuousLinearMap.adjoint alg.A₂) y'')) := by
    have hinner := hy_sub.add ((tendsto_const_nhds (x := (1 - alg.τ) * alg.ρ)).smul hres_sub)
    rw [smul_zero, add_zero] at hinner
    exact ((ContinuousLinearMap.adjoint alg.A₂).continuous.neg.tendsto y'').comp hinner
  have hkkt_sg₁ : -(ContinuousLinearMap.adjoint alg.A₁) y'' ∈
      Optimization.hilbertSubdiff alg.f₁ x₁'' := by
    have hf₁_cont : Continuous alg.f₁ := continuousOn_univ.mp (alg.cf₁.continuousOn isOpen_univ)
    rw [Optimization.mem_hilbertSubdiff_iff]; intro w
    exact le_of_tendsto (((hf₁_cont.tendsto x₁'').comp hx₁_sub).add
      (hu_sub.inner (tendsto_const_nhds.sub hx₁_sub))) (Eventually.of_forall fun k ↦
        Optimization.mem_hilbertSubdiff_iff.mp (alg.u_mem_hilbertSubdiff
          (Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (hφ_mono (Nat.lt_succ_self k))))) w)
  have hkkt_sg₂ : -(ContinuousLinearMap.adjoint alg.A₂) y'' ∈
      Optimization.hilbertSubdiff alg.f₂ x₂'' := by
    have hf₂_cont : Continuous alg.f₂ := continuousOn_univ.mp (alg.cf₂.continuousOn isOpen_univ)
    rw [Optimization.mem_hilbertSubdiff_iff]; intro w
    exact le_of_tendsto (((hf₂_cont.tendsto x₂'').comp hx₂_sub).add
      (hv_sub.inner (tendsto_const_nhds.sub hx₂_sub))) (Eventually.of_forall fun k ↦
        Optimization.mem_hilbertSubdiff_iff.mp (alg.v_mem_hilbertSubdiff
          (Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (hφ_mono (Nat.lt_succ_self k))))) w)
  have hkkt'' : ConvexKKT x₁'' x₂'' y'' alg.toOptProblem := ⟨hkkt_sg₁, hkkt_sg₂, hkkt_eq⟩
  have hphi''_sub : Tendsto (fun k ↦ alg.phi x₁'' x₂'' y'' (φ (k + 1))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ ‖alg.y (φ (k + 1)) - y''‖ ^ 2) atTop (𝓝 0) := by
      simpa only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow] using (hy_sub.sub (tendsto_const_nhds (x := y''))).norm.pow 2
    have h2sub : Tendsto (fun k ↦ alg.A₂ (alg.x₂ (φ (k + 1)) - x₂'')) atTop (𝓝 0) := by
      have hdiff : Tendsto (fun k ↦ alg.x₂ (φ (k + 1)) - x₂'') atTop (𝓝 0) := by
        simpa only [sub_self] using hx₂_sub.sub (tendsto_const_nhds (x := x₂''))
      simpa only [Function.comp_def, map_zero] using (alg.A₂.continuous.tendsto 0).comp hdiff
    have h2 : Tendsto (fun k ↦ ‖alg.A₂ (alg.x₂ (φ (k + 1)) - x₂'')‖ ^ 2) atTop (𝓝 0) := by
      simpa only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
        h2sub.norm.pow 2
    have h3 : Tendsto (fun k ↦ ‖res (φ (k + 1))‖ ^ 2) atTop (𝓝 0) := by
      simpa only [Function.comp_def, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow] using hres_sub.norm.pow 2
    have hlim := ((h1.const_mul (1 / (alg.τ * alg.ρ))).add (h2.const_mul alg.ρ)).add
      (h3.const_mul (max (1 - alg.τ) (1 - alg.τ⁻¹) * alg.ρ))
    simp only [mul_zero, add_zero] at hlim
    refine hlim.congr fun k ↦ ?_
    simp only [ADMM.phi_apply, ADMM.psi_apply, ADMM.ey_apply]
    rw [hres_err hkkt_eq (φ (k + 1)), ADMM.e₂_apply]
  have hphi''_zero : Tendsto (alg.phi x₁'' x₂'' y'') atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hphi''_sub ε hε
    refine ⟨φ (K + 1), fun m hm ↦ ?_⟩
    have hφ_ge : 1 ≤ φ (K + 1) := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _)
      (hφ_mono (Nat.lt_succ_self K)))
    have hK_bd := hK K le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (alg.phi_nonneg x₁'' x₂'' y'' (φ (K + 1)))] at hK_bd
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (alg.phi_nonneg x₁'' x₂'' y'' m)]
    exact (alg.phi_antitone_ge_one hkkt'' hφ_ge hm).trans_lt hK_bd
  have hy_lim : Tendsto alg.y atTop (𝓝 y'') := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq : Tendsto (fun k ↦ ‖alg.y k - y''‖ ^ 2) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa only [zero_mul] using hphi''_zero.mul_const (alg.τ * alg.ρ))
        (fun _ ↦ sq_nonneg _) fun k ↦ ?_
      have hτρ := mul_pos hτ_pos hρ_pos
      calc ‖alg.y k - y''‖ ^ 2
          = (alg.τ * alg.ρ) * (1 / (alg.τ * alg.ρ) * ‖alg.y k - y''‖ ^ 2) := by
            field_simp [hτρ.ne']
        _ ≤ (alg.τ * alg.ρ) * alg.phi x₁'' x₂'' y'' k :=
            mul_le_mul_of_nonneg_left (hphi_terms_le x₁'' x₂'' y'' k).1 hτρ.le
        _ = alg.phi x₁'' x₂'' y'' k * (alg.τ * alg.ρ) := mul_comm _ _
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hsq
  have hA₂_lim : Tendsto (fun k ↦ alg.A₂ (alg.x₂ k - x₂'')) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsq : Tendsto (fun k ↦ ‖alg.A₂ (alg.x₂ k - x₂'')‖ ^ 2) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa only [zero_div] using hphi''_zero.div_const alg.ρ)
        (fun _ ↦ sq_nonneg _) fun k ↦ ?_
      rw [le_div_iff₀' hρ_pos]; exact (hphi_terms_le x₁'' x₂'' y'' k).2
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hsq
  have hx₂_lim : Tendsto alg.x₂ atTop (𝓝 x₂'') := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [zero_div] using
        (tendsto_zero_iff_norm_tendsto_zero.mp hA₂_lim).div_const m₂)
      (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    rw [le_div_iff₀ hm₂_pos, mul_comm]; exact hm₂ _
  have hA₁_lim : Tendsto (fun k ↦ alg.A₁ (alg.x₁ k - x₁'')) atTop (𝓝 0) := by
    have heq : (fun k ↦ alg.A₁ (alg.x₁ k - x₁'')) = fun k ↦ res k - alg.A₂ (alg.x₂ k - x₂'') := by
      funext k; simp only [res, map_sub, ← hkkt_eq]; abel
    rw [heq]; simpa only [sub_self] using hres_zero.sub hA₂_lim
  have hx₁_lim : Tendsto alg.x₁ atTop (𝓝 x₁'') := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [zero_div] using
        (tendsto_zero_iff_norm_tendsto_zero.mp hA₁_lim).div_const m₁)
      (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    rw [le_div_iff₀ hm₁_pos, mul_comm]; exact hm₁ _
  exact ⟨x₁'', x₂'', y'', hkkt'', hx₁_lim, hx₂_lim, hy_lim⟩

end MainTheorem

/-! ### Nonsmooth Coupled Joint Non-Vacuity Witness -/

section Witness

private noncomputable def witnessX₁ (z lam : ℝ) : ℝ :=
  let c := z + 1 - lam
  if 1 < c then (c - 1) / 3 else if c < -1 then (c + 1) / 3 else 0

private noncomputable def witnessX₂ (x lam : ℝ) : ℝ := (x + lam - 1) / 3

private noncomputable def witnessSeq : ℕ → ℝ × ℝ × ℝ
  | 0 => (0, 2, 0)
  | k + 1 =>
    let xNext := witnessX₁ (witnessSeq k).2.1 (witnessSeq k).2.2
    let zNext := witnessX₂ xNext (witnessSeq k).2.2
    let lamNext := (witnessSeq k).2.2 + (xNext - zNext - 1)
    (xNext, zNext, lamNext)

private lemma witness_x₁_opt (z lam u : ℝ) :
    ((witnessX₁ z lam) ^ 2 + |witnessX₁ z lam| + z ^ 2 + (witnessX₁ z lam - z - 1) * lam +
        (1 / 2) * (witnessX₁ z lam - z - 1) ^ 2) + (3 / 2) * (u - witnessX₁ z lam) ^ 2 ≤
      u ^ 2 + |u| + z ^ 2 + (u - z - 1) * lam + (1 / 2) * (u - z - 1) ^ 2 := by
  let c := z + 1 - lam
  change ((witnessX₁ z lam) ^ 2 + |witnessX₁ z lam| + z ^ 2 + (witnessX₁ z lam - z - 1) * lam +
      (1 / 2) * (witnessX₁ z lam - z - 1) ^ 2) + (3 / 2) * (u - witnessX₁ z lam) ^ 2 ≤ _
  by_cases h1 : 1 < c
  · have hx : witnessX₁ z lam = (c - 1) / 3 := by
      dsimp only [witnessX₁]; exact ite_eq_left_iff.mpr fun h ↦ absurd h1 h
    rw [hx, abs_of_pos (by linarith)]
    have hid : (u ^ 2 + |u| + z ^ 2 + (u - z - 1) * lam + (1 / 2) * (u - z - 1) ^ 2) -
        (((c - 1) / 3) ^ 2 + (c - 1) / 3 + z ^ 2 + ((c - 1) / 3 - z - 1) * lam +
          (1 / 2) * ((c - 1) / 3 - z - 1) ^ 2) =
        (3 / 2) * (u - (c - 1) / 3) ^ 2 + (|u| - u) := by dsimp only [c]; ring
    linarith [le_abs_self u]
  · by_cases h2 : c < -1
    · have hx : witnessX₁ z lam = (c + 1) / 3 := by
        simp only [witnessX₁, c, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
          ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
      rw [hx, abs_of_neg (by linarith)]
      have hid : (u ^ 2 + |u| + z ^ 2 + (u - z - 1) * lam + (1 / 2) * (u - z - 1) ^ 2) -
          (((c + 1) / 3) ^ 2 + -((c + 1) / 3) + z ^ 2 + ((c + 1) / 3 - z - 1) * lam +
            (1 / 2) * ((c + 1) / 3 - z - 1) ^ 2) =
          (3 / 2) * (u - (c + 1) / 3) ^ 2 + (|u| + u) := by dsimp only [c]; ring
      linarith [neg_le_abs u]
    · have hx : witnessX₁ z lam = 0 := by
        simp only [witnessX₁, c, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
          ite_eq_right_iff.mpr fun h ↦ absurd h h2]
      have hcb : |c| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hcu : c * u ≤ |u| := by
        calc c * u ≤ |c * u| := le_abs_self _
          _ = |c| * |u| := abs_mul c u
          _ ≤ 1 * |u| := mul_le_mul_of_nonneg_right hcb (abs_nonneg u)
          _ = |u| := one_mul _
      rw [hx]
      have hid : (u ^ 2 + |u| + z ^ 2 + (u - z - 1) * lam + (1 / 2) * (u - z - 1) ^ 2) -
          ((0 : ℝ) ^ 2 + |(0 : ℝ)| + z ^ 2 + (0 - z - 1) * lam +
            (1 / 2) * (0 - z - 1) ^ 2) =
          (3 / 2) * (u - 0) ^ 2 + (|u| - c * u) := by dsimp only [c]; norm_num; ring
      linarith

private lemma witness_x₁_min (z lam u : ℝ) :
    (witnessX₁ z lam) ^ 2 + |witnessX₁ z lam| + z ^ 2 + (witnessX₁ z lam - z - 1) * lam +
        (1 / 2) * (witnessX₁ z lam - z - 1) ^ 2 ≤
      u ^ 2 + |u| + z ^ 2 + (u - z - 1) * lam + (1 / 2) * (u - z - 1) ^ 2 := by
  have hopt := witness_x₁_opt z lam u
  have hsq : 0 ≤ (3 / 2 : ℝ) * (u - witnessX₁ z lam) ^ 2 := by positivity
  linarith

private lemma witness_x₁_unique (z lam u : ℝ) :
    u ^ 2 + |u| + z ^ 2 + (u - z - 1) * lam + (1 / 2) * (u - z - 1) ^ 2 ≤
      (witnessX₁ z lam) ^ 2 + |witnessX₁ z lam| + z ^ 2 + (witnessX₁ z lam - z - 1) * lam +
        (1 / 2) * (witnessX₁ z lam - z - 1) ^ 2 →
    u = witnessX₁ z lam := by
  intro h
  have hopt := witness_x₁_opt z lam u
  have hsq : (u - witnessX₁ z lam) ^ 2 = 0 := by nlinarith [sq_nonneg (u - witnessX₁ z lam)]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)

private lemma witness_x₂_opt (x lam v : ℝ) :
    (x ^ 2 + |x| + (witnessX₂ x lam) ^ 2 + (x - witnessX₂ x lam - 1) * lam +
        (1 / 2) * (x - witnessX₂ x lam - 1) ^ 2) + (3 / 2) * (v - witnessX₂ x lam) ^ 2 =
      x ^ 2 + |x| + v ^ 2 + (x - v - 1) * lam + (1 / 2) * (x - v - 1) ^ 2 := by
  dsimp only [witnessX₂]; ring

private lemma witness_x₂_min (x lam v : ℝ) :
    x ^ 2 + |x| + (witnessX₂ x lam) ^ 2 + (x - witnessX₂ x lam - 1) * lam +
        (1 / 2) * (x - witnessX₂ x lam - 1) ^ 2 ≤
      x ^ 2 + |x| + v ^ 2 + (x - v - 1) * lam + (1 / 2) * (x - v - 1) ^ 2 := by
  have hopt := witness_x₂_opt x lam v
  have hsq : 0 ≤ (3 / 2 : ℝ) * (v - witnessX₂ x lam) ^ 2 := by positivity
  linarith

private lemma witness_x₂_unique (x lam v : ℝ) :
    x ^ 2 + |x| + v ^ 2 + (x - v - 1) * lam + (1 / 2) * (x - v - 1) ^ 2 ≤
      x ^ 2 + |x| + (witnessX₂ x lam) ^ 2 + (x - witnessX₂ x lam - 1) * lam +
        (1 / 2) * (x - witnessX₂ x lam - 1) ^ 2 →
    v = witnessX₂ x lam := by
  intro h
  have hopt := witness_x₂_opt x lam v
  have hsq : (v - witnessX₂ x lam) ^ 2 = 0 := by nlinarith [sq_nonneg (v - witnessX₂ x lam)]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- **Joint non-vacuity witness**: constructs an explicit nonsmooth coupled `ADMM ℝ ℝ ℝ`
instance (`f₁ x = x ^ 2 + |x|`, `f₂ y = y ^ 2`, `A₁ = id`, `A₂ = -id`, `b = 1`, `ρ = 1`,
`τ = 1`) satisfying `Function.Injective alg.A₁`, `Function.Injective alg.A₂`, and nonconstant
iterates (`x₁ 0 = 0`, `x₁ 1 ≠ x₁ 0`). -/
theorem exists_nontrivial_admm_example :
    ∃ alg : ADMM ℝ ℝ ℝ,
      alg.f₁ = (fun x ↦ x ^ 2 + |x|) ∧
      alg.f₂ = (fun y ↦ y ^ 2) ∧
      alg.A₁ = ContinuousLinearMap.id ℝ ℝ ∧
      alg.A₂ = -ContinuousLinearMap.id ℝ ℝ ∧
      alg.b = 1 ∧
      alg.ρ = 1 ∧
      alg.τ = 1 ∧
      Function.Injective alg.A₁ ∧
      Function.Injective alg.A₂ ∧
      alg.x₁ 0 = 0 ∧
      alg.x₁ 1 ≠ alg.x₁ 0 := by
  have hcf₁ : ConvexOn ℝ Set.univ (fun x : ℝ ↦ x ^ 2 + |x|) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hsq : (a * x + b * y) ^ 2 ≤ a * x ^ 2 + b * y ^ 2 := by
      nlinarith [sq_nonneg (x - y), mul_nonneg ha hb]
    have habs : |a * x + b * y| ≤ a * |x| + b * |y| := by
      calc |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
        _ = |a| * |x| + |b| * |y| := by rw [abs_mul, abs_mul]
        _ = a * |x| + b * |y| := by rw [abs_of_nonneg ha, abs_of_nonneg hb]
    linarith
  have hcf₂ : ConvexOn ℝ Set.univ (fun y : ℝ ↦ y ^ 2) :=
    ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
      simp only [smul_eq_mul]; nlinarith [sq_nonneg (x - y), mul_nonneg ha hb]⟩
  have hne : ∃ x₁ x₂ : ℝ,
      (ContinuousLinearMap.id ℝ ℝ) x₁ + (-ContinuousLinearMap.id ℝ ℝ) x₂ = 1 ∧
      IsMinOn (fun p : ℝ × ℝ ↦ (p.1 ^ 2 + |p.1|) + p.2 ^ 2)
        {p : ℝ × ℝ | (ContinuousLinearMap.id ℝ ℝ) p.1 +
          (-ContinuousLinearMap.id ℝ ℝ) p.2 = 1} (x₁, x₂) := by
    refine ⟨1 / 4, -3 / 4, by simp; norm_num, fun ⟨u, v⟩ huv ↦ ?_⟩
    simp only [Set.mem_ofPred_eq, neg_apply, ContinuousLinearMap.id_apply] at huv
    rw [show v = u - 1 by linarith]
    norm_num [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    nlinarith [le_abs_self u, sq_nonneg (u - 1 / 4)]
  have htau : (0 : ℝ) < 1 ∧ (1 : ℝ) < (1 + Real.sqrt 5) / 2 := by
    refine ⟨one_pos, ?_⟩
    have hsqrt : (1 : ℝ) < Real.sqrt 5 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    linarith
  let alg : ADMM ℝ ℝ ℝ :=
    { f₁ := fun x ↦ x ^ 2 + |x|
      f₂ := fun y ↦ y ^ 2
      A₁ := ContinuousLinearMap.id ℝ ℝ
      A₂ := -ContinuousLinearMap.id ℝ ℝ
      b := 1
      lscf₁ := (by fun_prop : Continuous fun x : ℝ ↦ x ^ 2 + |x|).lowerSemicontinuous
      lscf₂ := (by fun_prop : Continuous fun y : ℝ ↦ y ^ 2).lowerSemicontinuous
      cf₁ := hcf₁
      cf₂ := hcf₂
      nonempty := hne
      x₁ := fun k ↦ (witnessSeq k).1
      x₂ := fun k ↦ (witnessSeq k).2.1
      y := fun k ↦ (witnessSeq k).2.2
      ρ := 1
      τ := 1
      hrho := one_pos
      htau := htau
      iterx₁ := fun k ↦ by
        rw [isMinOn_univ_iff]; intro u
        simp only [OptProblem.augmentedLagrangian_apply, neg_apply,
          ContinuousLinearMap.id_apply, RCLike.inner_apply, conj_trivial,
          Real.norm_eq_abs, sq_abs, ← sub_eq_add_neg]
        exact witness_x₁_min (witnessSeq k).2.1 (witnessSeq k).2.2 u
      uiterx₁ := fun k u hu ↦ by
        have hmin := (isMinOn_univ_iff.mp hu) (witnessSeq (k + 1)).1
        simp only [OptProblem.augmentedLagrangian_apply, neg_apply,
          ContinuousLinearMap.id_apply, RCLike.inner_apply, conj_trivial,
          Real.norm_eq_abs, sq_abs, ← sub_eq_add_neg] at hmin
        exact witness_x₁_unique (witnessSeq k).2.1 (witnessSeq k).2.2 u hmin
      iterx₂ := fun k ↦ by
        rw [isMinOn_univ_iff]; intro v
        simp only [OptProblem.augmentedLagrangian_apply, neg_apply,
          ContinuousLinearMap.id_apply, RCLike.inner_apply, conj_trivial,
          Real.norm_eq_abs, sq_abs, ← sub_eq_add_neg]
        exact witness_x₂_min (witnessSeq (k + 1)).1 (witnessSeq k).2.2 v
      uiterx₂ := fun k v hv ↦ by
        have hmin := (isMinOn_univ_iff.mp hv) (witnessSeq (k + 1)).2.1
        simp only [OptProblem.augmentedLagrangian_apply, neg_apply,
          ContinuousLinearMap.id_apply, RCLike.inner_apply, conj_trivial,
          Real.norm_eq_abs, sq_abs, ← sub_eq_add_neg] at hmin
        exact witness_x₂_unique (witnessSeq (k + 1)).1 (witnessSeq k).2.2 v hmin
      itery := fun k ↦ by
        simp only [neg_apply, ContinuousLinearMap.id_apply, one_mul, smul_eq_mul]
        dsimp only [witnessSeq]; ring }
  refine ⟨alg, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, rfl, ?_⟩
  · exact Function.injective_id
  · exact neg_injective
  · dsimp only [alg, witnessSeq, witnessX₁]; norm_num

end Witness

end Papers.arxiv_2503_18806
